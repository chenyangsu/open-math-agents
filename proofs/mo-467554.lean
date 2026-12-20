import OMAStatements.S_mo_467554

/-!
Complete proof of `OMA.S_mo_467554.main`.
-/

namespace OMA.S_mo_467554_Proof

open OMA.S_mo_467554 AlgebraicTopology CategoryTheory

noncomputable section

/-! ### Part 1: Punctured generalized cusps localize to `ℂ[z, z⁻¹]` -/

private lemma part1_cusp_localization (k : ℕ) :
    letI : Algebra (cuspSubalgebra k) (LaurentPolynomial ℂ) :=
      (cuspToLaurent k).toRingHom.toAlgebra
    IsLocalization.Away (cuspGen k) (LaurentPolynomial ℂ) := by
  let : Algebra (cuspSubalgebra k) (LaurentPolynomial ℂ) :=
    (cuspToLaurent k).toRingHom.toAlgebra
  refine
    { map_units := ?_
      surj := ?_
      exists_of_eq := ?_ }
  · rintro ⟨_, m, rfl⟩
    have hval : algebraMap (cuspSubalgebra k) (LaurentPolynomial ℂ) (cuspGen k) =
        LaurentPolynomial.T ((k + 1 : ℕ) : ℤ) := by
      change Polynomial.toLaurent (Polynomial.X ^ (k + 1) : Polynomial ℂ) = _
      exact Polynomial.toLaurent_X_pow (k + 1)
    rw [map_pow, hval]
    exact (isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.T (-((k + 1 : ℕ) : ℤ)), by
      rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]⟩).pow m
  · intro y
    -- Choose `m : ℕ` so that every exponent of `y * T (m * (k + 1))` is `> k`.
    let m : ℕ := y.coeff.support.sup (fun i => Int.toNat (k + 1 - i))
    let q : Polynomial ℂ :=
      y.coeff.sum fun i c =>
        Polynomial.monomial (Int.toNat (i + (m * (k + 1) : ℕ))) c
    have hq_mem : q ∈ cuspSubalgebra k := by
      intro d hd
      change (y.coeff.sum fun i c =>
        Polynomial.monomial (Int.toNat (i + (m * (k + 1) : ℕ))) c).coeff d ≠ 0 at hd
      rw [Finsupp.sum, Polynomial.finsetSum_coeff] at hd
      obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [Polynomial.coeff_monomial] at hne
      split_ifs at hne with h
      · have hle : Int.toNat (k + 1 - i) ≤ m :=
          Finset.le_sup (f := fun j => Int.toNat (k + 1 - j)) hi
        have hpos : (k : ℤ) < i + (m * (k + 1) : ℕ) := by
          have hk : (k + 1 : ℤ) - i ≤ (m : ℤ) := by omega
          have hm : (m : ℤ) ≤ (m * (k + 1) : ℕ) := by
            have : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
            exact_mod_cast this
          omega
        exact Or.inr (by omega)
      · exact absurd rfl hne
    refine ⟨⟨⟨q, hq_mem⟩, ⟨(cuspGen k) ^ m, ⟨m, rfl⟩⟩⟩, ?_⟩
    have hgen : algebraMap (cuspSubalgebra k) (LaurentPolynomial ℂ) ((cuspGen k) ^ m) =
        LaurentPolynomial.T ((m * (k + 1) : ℕ) : ℤ) := by
      change Polynomial.toLaurent ((Polynomial.X ^ (k + 1) : Polynomial ℂ) ^ m) = _
      rw [← pow_mul, mul_comm (k + 1) m, Polynomial.toLaurent_X_pow]
    change y * algebraMap (cuspSubalgebra k) (LaurentPolynomial ℂ) ((cuspGen k) ^ m) =
      Polynomial.toLaurent q
    rw [hgen]
    have hy : y = y.coeff.sum fun i c => LaurentPolynomial.C c * LaurentPolynomial.T i := by
      ext n
      rw [Finsupp.sum, AddMonoidAlgebra.coeff_sum]
      simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
      rw [Finset.sum_apply']
      by_cases hn : n ∈ y.coeff.support
      · rw [Finset.sum_eq_single n]
        · simp
        · intro b _ hbn; simp [hbn]
        · intro h; exact absurd hn h
      · rw [Finset.sum_eq_zero]
        · exact Finsupp.notMem_support_iff.mp hn
        · intro b hb
          have hbn : b ≠ n := fun h => hn (h ▸ hb)
          simp [hbn]
    conv_lhs => rw [hy]
    dsimp only [q]
    rw [Finsupp.sum, Finset.sum_mul, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, ← LaurentPolynomial.T_add, Polynomial.toLaurent_C_mul_T]
    have hle : Int.toNat (k + 1 - i) ≤ m :=
      Finset.le_sup (f := fun j => Int.toNat (k + 1 - j)) hi
    have hnonneg : 0 ≤ i + ((m * (k + 1) : ℕ) : ℤ) := by
      have hk : (k + 1 : ℤ) - i ≤ (m : ℤ) := by omega
      have hm : (m : ℤ) ≤ (m * (k + 1) : ℕ) := by
        have : m ≤ m * (k + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos k)
        exact_mod_cast this
      omega
    rw [Int.toNat_of_nonneg hnonneg]
  · intro x y hxy
    have hinj : Function.Injective (Polynomial.toLaurent (R := ℂ)) :=
      LaurentPolynomial.leftInverse_trunc_toLaurent.injective
    have hEq : x = y := Subtype.ext (hinj hxy)
    subst hEq
    exact ⟨⟨1, ⟨0, pow_zero _⟩⟩, rfl⟩

/-! ### Part 2a: Base change `z = s^6` trivializes `y^2 = x^3 + z` -/

private lemma part2a_base_change :
    ∃ e : EllipticBaseChangeRing ≃ₐ[LaurentPolynomial ℂ]
        TensorProduct ℂ (LaurentPolynomial ℂ) EllipticFiberOne,
      e bcX = TensorProduct.tmul ℂ (LaurentPolynomial.T 2) fibX ∧
      e bcY = TensorProduct.tmul ℂ (LaurentPolynomial.T 3) fibY := by
  have hfibRel : fibY ^ 2 - fibX ^ 3 - 1 = 0 := by
    have hmem : (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - 1 : MvPolynomial (Fin 2) ℂ) ∈
        Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - 1} :
          Set (MvPolynomial (Fin 2) ℂ)) :=
      Ideal.subset_span (Set.mem_singleton _)
    have hq := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_sub, map_sub, map_pow, map_pow, map_one] at hq
    exact hq
  have hbcRel : bcY ^ 2 - bcX ^ 3 -
      algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing (LaurentPolynomial.T 6) = 0 := by
    have hmem : (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
        MvPolynomial.C (LaurentPolynomial.T 6) :
          MvPolynomial (Fin 2) (LaurentPolynomial ℂ)) ∈
        Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
          MvPolynomial.C (LaurentPolynomial.T 6)} :
            Set (MvPolynomial (Fin 2) (LaurentPolynomial ℂ))) :=
      Ideal.subset_span (Set.mem_singleton _)
    have hq := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    rw [map_sub, map_sub, map_pow, map_pow] at hq
    exact hq
  let toMv : MvPolynomial (Fin 2) (LaurentPolynomial ℂ) →ₐ[LaurentPolynomial ℂ]
      TensorProduct ℂ (LaurentPolynomial ℂ) EllipticFiberOne :=
    MvPolynomial.aeval ![TensorProduct.tmul ℂ (LaurentPolynomial.T 2 : LaurentPolynomial ℂ) fibX,
      TensorProduct.tmul ℂ (LaurentPolynomial.T 3 : LaurentPolynomial ℂ) fibY]
  have htoKer : ∀ p ∈ Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
      MvPolynomial.C (LaurentPolynomial.T 6)} :
        Set (MvPolynomial (Fin 2) (LaurentPolynomial ℂ))),
      toMv p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    suffices h0 : toMv (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
        MvPolynomial.C (LaurentPolynomial.T 6)) = 0 by
      rw [h0]
      exact MulZeroClass.zero_mul (toMv q)
    change toMv.toRingHom (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
        MvPolynomial.C (LaurentPolynomial.T 6)) = 0
    rw [map_sub, map_sub, map_pow, map_pow]
    change (toMv (MvPolynomial.X 1)) ^ 2 - (toMv (MvPolynomial.X 0)) ^ 3 -
        toMv (MvPolynomial.C (LaurentPolynomial.T 6)) = 0
    simp only [toMv, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero, MvPolynomial.aeval_C]
    change (TensorProduct.tmul ℂ (LaurentPolynomial.T 3 : LaurentPolynomial ℂ) fibY) ^ 2 -
      (TensorProduct.tmul ℂ (LaurentPolynomial.T 2 : LaurentPolynomial ℂ) fibX) ^ 3 -
      TensorProduct.tmul ℂ (LaurentPolynomial.T 6 : LaurentPolynomial ℂ) (1 : EllipticFiberOne) = 0
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
      LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
    have h32 : ((2 : ℕ) : ℤ) * 3 = 6 := by norm_num
    have h23 : ((3 : ℕ) : ℤ) * 2 = 6 := by norm_num
    rw [h32, h23, ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, hfibRel,
      TensorProduct.tmul_zero]
  let fwd : EllipticBaseChangeRing →ₐ[LaurentPolynomial ℂ]
      TensorProduct ℂ (LaurentPolynomial ℂ) EllipticFiberOne :=
    Ideal.Quotient.liftₐ _ toMv htoKer
  have hfwdX : fwd bcX = TensorProduct.tmul ℂ (LaurentPolynomial.T 2) fibX := by
    change toMv (MvPolynomial.X 0) = _
    simp [toMv]
  have hfwdY : fwd bcY = TensorProduct.tmul ℂ (LaurentPolynomial.T 3) fibY := by
    change toMv (MvPolynomial.X 1) = _
    simp [toMv]
  let fibToBC0 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] EllipticBaseChangeRing :=
    MvPolynomial.aeval
      ![algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-2) : LaurentPolynomial ℂ) * bcX,
        algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ) * bcY]
  have hfibKer : ∀ p ∈ Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - 1} :
      Set (MvPolynomial (Fin 2) ℂ)), fibToBC0 p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    suffices h0 : fibToBC0 (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - 1) = 0 by
      rw [h0, zero_mul]
    rw [map_sub, map_sub, map_pow, map_pow, map_one]
    simp only [fibToBC0, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hT3 : (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
        (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ)) ^ 2 =
        algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-6) : LaurentPolynomial ℂ) := by
      rw [← map_pow, LaurentPolynomial.T_pow]
      norm_num
    have hT2 : (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
        (LaurentPolynomial.T (-2) : LaurentPolynomial ℂ)) ^ 3 =
        algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-6) : LaurentPolynomial ℂ) := by
      rw [← map_pow, LaurentPolynomial.T_pow]
      norm_num
    have h6 : algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-6) : LaurentPolynomial ℂ) *
        algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T 6 : LaurentPolynomial ℂ) = 1 := by
      rw [← map_mul, ← LaurentPolynomial.T_add]
      norm_num
    have hmul2 : (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
        (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ) * bcY) ^ 2 =
        (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ)) ^ 2 * bcY ^ 2 := by ring
    have hmul3 : (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
        (LaurentPolynomial.T (-2) : LaurentPolynomial ℂ) * bcX) ^ 3 =
        (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-2) : LaurentPolynomial ℂ)) ^ 3 * bcX ^ 3 := by ring
    rw [hmul2, hmul3, hT3, hT2]
    calc algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
            (LaurentPolynomial.T (-6) : LaurentPolynomial ℂ) * bcY ^ 2 -
          algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
            (LaurentPolynomial.T (-6) : LaurentPolynomial ℂ) * bcX ^ 3 - 1
        = algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
            (LaurentPolynomial.T (-6) : LaurentPolynomial ℂ) *
          (bcY ^ 2 - bcX ^ 3 - algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
            (LaurentPolynomial.T 6 : LaurentPolynomial ℂ)) := by
          linear_combination h6
      _ = 0 := by rw [hbcRel, mul_zero]
  let fibToBC : EllipticFiberOne →ₐ[ℂ] EllipticBaseChangeRing :=
    Ideal.Quotient.liftₐ _ fibToBC0 hfibKer
  have hfibX : fibToBC fibX = algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
      (LaurentPolynomial.T (-2) : LaurentPolynomial ℂ) * bcX := by
    change fibToBC0 (MvPolynomial.X 0) = _
    simp [fibToBC0]
  have hfibY : fibToBC fibY = algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
      (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ) * bcY := by
    change fibToBC0 (MvPolynomial.X 1) = _
    simp [fibToBC0]
  let bwdC : TensorProduct ℂ (LaurentPolynomial ℂ) EllipticFiberOne →ₐ[ℂ]
      EllipticBaseChangeRing :=
    Algebra.TensorProduct.lift (IsScalarTower.toAlgHom ℂ (LaurentPolynomial ℂ) EllipticBaseChangeRing)
      fibToBC (fun _ _ => by simp only [Commute, SemiconjBy]; ring)
  let bwd : TensorProduct ℂ (LaurentPolynomial ℂ) EllipticFiberOne →ₐ[LaurentPolynomial ℂ]
      EllipticBaseChangeRing :=
    { toRingHom := bwdC.toRingHom
      commutes' := fun r => by
        change bwdC (TensorProduct.tmul ℂ r 1) =
          algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing r
        simp [bwdC] }
  have hbf : bwd.comp fwd = AlgHom.id (LaurentPolynomial ℂ) EllipticBaseChangeRing := by
    apply Ideal.Quotient.algHom_ext (LaurentPolynomial ℂ)
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨v, hv⟩
      interval_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl
    · change bwd (fwd bcX) = bcX
      rw [hfwdX]
      change bwdC (TensorProduct.tmul ℂ (LaurentPolynomial.T 2) fibX) = bcX
      rw [Algebra.TensorProduct.lift_tmul, hfibX]
      change algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing (LaurentPolynomial.T 2) *
        (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-2)) * bcX) = bcX
      rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
      norm_num
    · change bwd (fwd bcY) = bcY
      rw [hfwdY]
      change bwdC (TensorProduct.tmul ℂ (LaurentPolynomial.T 3) fibY) = bcY
      rw [Algebra.TensorProduct.lift_tmul, hfibY]
      change algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing (LaurentPolynomial.T 3) *
        (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
          (LaurentPolynomial.T (-3)) * bcY) = bcY
      rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
      norm_num
  have hfb : fwd.comp bwd =
      AlgHom.id (LaurentPolynomial ℂ) (TensorProduct ℂ (LaurentPolynomial ℂ) EllipticFiberOne) := by
    have hC : (fwd.restrictScalars ℂ).comp bwdC =
        AlgHom.id ℂ (TensorProduct ℂ (LaurentPolynomial ℂ) EllipticFiberOne) := by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro r
        change fwd (bwdC (TensorProduct.tmul ℂ r (1 : EllipticFiberOne))) =
          TensorProduct.tmul ℂ r (1 : EllipticFiberOne)
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        exact AlgHom.commutes fwd r
      · apply Ideal.Quotient.algHom_ext ℂ
        apply MvPolynomial.algHom_ext
        intro i
        have hi : i = 0 ∨ i = 1 := by
          rcases i with ⟨v, hv⟩
          interval_cases v
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hi with rfl | rfl
        · change fwd (bwdC (TensorProduct.tmul ℂ (1 : LaurentPolynomial ℂ) fibX)) =
            TensorProduct.tmul ℂ (1 : LaurentPolynomial ℂ) fibX
          have hfc : fwd (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
              (LaurentPolynomial.T (-2))) =
              TensorProduct.tmul ℂ (LaurentPolynomial.T (-2) : LaurentPolynomial ℂ)
                (1 : EllipticFiberOne) := by
            rw [fwd.commutes]
            exact Algebra.TensorProduct.includeLeft_apply (R := ℂ) (S := ℂ)
              (A := LaurentPolynomial ℂ) (B := EllipticFiberOne) _
          rw [Algebra.TensorProduct.lift_tmul, hfibX, map_one, one_mul, map_mul, hfc, hfwdX,
            Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add, one_mul]
          norm_num
        · change fwd (bwdC (TensorProduct.tmul ℂ (1 : LaurentPolynomial ℂ) fibY)) =
            TensorProduct.tmul ℂ (1 : LaurentPolynomial ℂ) fibY
          have hfc : fwd (algebraMap (LaurentPolynomial ℂ) EllipticBaseChangeRing
              (LaurentPolynomial.T (-3))) =
              TensorProduct.tmul ℂ (LaurentPolynomial.T (-3) : LaurentPolynomial ℂ)
                (1 : EllipticFiberOne) := by
            rw [fwd.commutes]
            exact Algebra.TensorProduct.includeLeft_apply (R := ℂ) (S := ℂ)
              (A := LaurentPolynomial ℂ) (B := EllipticFiberOne) _
          rw [Algebra.TensorProduct.lift_tmul, hfibY, map_one, one_mul, map_mul, hfc, hfwdY,
            Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add, one_mul]
          norm_num
    exact AlgHom.ext fun y => AlgHom.congr_fun hC y
  exact ⟨AlgEquiv.ofAlgHom fwd bwd hfb hbf, hfwdX, hfwdY⟩

/-! ### Part 2c & Part 4: Analytic Picard-Fuchs ODE, order-6 non-permutation monodromy, and non-uniqueness -/

private lemma zeta6_pow_six : zeta6 ^ 6 = 1 := by
  rw [zeta6, ← Complex.exp_nat_mul]
  have h : ((6 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / 6) = 2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma zeta6_pow_ne_one {k : ℕ} (hk0 : 0 < k) (hk6 : k < 6) : zeta6 ^ k ≠ 1 := by
  intro h
  rw [zeta6, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  rcases h with ⟨m, hm⟩
  have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have heq : ((k : ℂ) / 6) * (2 * ↑Real.pi * Complex.I) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    calc ((k : ℂ) / 6) * (2 * ↑Real.pi * Complex.I)
        = (k : ℂ) * (2 * ↑Real.pi * Complex.I / 6) := by ring
      _ = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
  have hkm : (k : ℂ) / 6 = (m : ℂ) := mul_right_cancel₀ hpi heq
  have hkm' : (k : ℂ) = 6 * (m : ℂ) := by
    calc (k : ℂ) = ((k : ℂ) / 6) * 6 := by ring
      _ = (m : ℂ) * 6 := by rw [hkm]
      _ = 6 * (m : ℂ) := by ring
  have hkz : (k : ℤ) = 6 * m := by exact_mod_cast hkm'
  omega

private lemma ellipticMonodromy_pow (k : ℕ) :
    ellipticMonodromy ^ k = Matrix.diagonal ![(zeta6⁻¹) ^ k, zeta6 ^ k] := by
  rw [ellipticMonodromy, Matrix.diagonal_pow]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma orderOf_ellipticMonodromy : orderOf ellipticMonodromy = 6 := by
  rw [orderOf_eq_iff (by norm_num : 0 < 6)]
  refine ⟨?_, ?_⟩
  · rw [ellipticMonodromy_pow, inv_pow, zeta6_pow_six, inv_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro m hm6 hm0 hpow
    have h11 : (ellipticMonodromy ^ m) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 :=
      congrFun (congrFun hpow 1) 1
    rw [ellipticMonodromy_pow] at h11
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.one_apply_eq] at h11
    exact zeta6_pow_ne_one hm0 hm6 h11

private lemma ellipticMonodromy_not_conj_perm (σ : Equiv.Perm (Fin 2))
    (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * ellipticMonodromy *
      (g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) ≠ σ.permMatrix ℂ := by
  intro hconj
  have hσ2 : σ * σ = 1 := by
    clear hconj g
    revert σ
    decide
  have hP2 : (σ.permMatrix ℂ) ^ 2 = 1 := by
    rw [sq, ← Matrix.permMatrix_mul, hσ2, Matrix.permMatrix_one]
  have hM2 : ellipticMonodromy ^ 2 = 1 := by
    have hg1' : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      exact congrArg Units.val (inv_mul_cancel g)
    have hginv : (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) :=
      Matrix.inv_eq_left_inv hg1'
    have hg1 : (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [hginv]; exact hg1'
    have hsq : ((g : Matrix (Fin 2) (Fin 2) ℂ) * ellipticMonodromy *
        (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) ^ 2 = 1 := by
      rw [hconj, hP2]
    have hsq' : (g : Matrix (Fin 2) (Fin 2) ℂ) * ellipticMonodromy ^ 2 *
        (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ = 1 := by
      rw [sq] at hsq ⊢
      calc (g : Matrix (Fin 2) (Fin 2) ℂ) * (ellipticMonodromy * ellipticMonodromy) *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹
          = (g : Matrix (Fin 2) (Fin 2) ℂ) * ellipticMonodromy *
            ((g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * (g : Matrix (Fin 2) (Fin 2) ℂ)) *
            ellipticMonodromy * (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ := by
            rw [hg1, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (g : Matrix (Fin 2) (Fin 2) ℂ) * ellipticMonodromy *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
            ((g : Matrix (Fin 2) (Fin 2) ℂ) * ellipticMonodromy *
            (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) := by
            simp [Matrix.mul_assoc]
        _ = 1 := hsq
    calc ellipticMonodromy ^ 2
        = (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ *
          ((g : Matrix (Fin 2) (Fin 2) ℂ) * ellipticMonodromy ^ 2 *
          (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹) * (g : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [← Matrix.mul_assoc, hg1, Matrix.one_mul]
          rw [Matrix.mul_assoc, hg1, Matrix.mul_one]
      _ = (g : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hsq']
      _ = 1 := by rw [Matrix.mul_one, hg1]
  have h11 : (ellipticMonodromy ^ 2) 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 :=
    congrFun (congrFun hM2 1) 1
  rw [ellipticMonodromy_pow] at h11
  simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.one_apply_eq] at h11
  exact zeta6_pow_ne_one (by norm_num) (by norm_num) h11

private lemma part2c_analytic_ode (U : Set ℂ) (s : ℂ → ℂ) (c₁ c₂ : ℂ) (hU : IsOpen U)
    (hs : ∀ z ∈ U, z ≠ 0 ∧ s z ≠ 0 ∧ s z ^ 6 = z ∧ DifferentiableAt ℂ s z)
    (z : ℂ) (hz : z ∈ U) :
    let P : ℂ → ℂ := fun w => c₁ * (s w)⁻¹ + c₂ * s w
    z * deriv (fun w => w * deriv P w) z - (1 / 36 : ℂ) * P z = 0 ∧
    deriv (deriv P) z + z⁻¹ * deriv P z - (36 * z ^ 2)⁻¹ * P z = 0 := by
  intro P
  have hs_deriv : ∀ w ∈ U, HasDerivAt s (s w / (6 * w)) w := by
    intro w hw
    obtain ⟨hw0, hsw0, hpow, hdiff⟩ := hs w hw
    have hhd : HasDerivAt s (deriv s w) w := hdiff.hasDerivAt
    have hpowd : HasDerivAt (fun u => s u ^ 6) (((6 : ℕ) : ℂ) * s w ^ 5 * deriv s w) w :=
      hhd.pow 6
    have heq : (fun u => s u ^ 6) =ᶠ[nhds w] (fun u => u) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hw) fun u hu => (hs u hu).2.2.1
    have h1 : deriv (fun u => s u ^ 6) w = 1 := by
      rw [heq.deriv_eq, deriv_id'']
    rw [hpowd.deriv] at h1
    have hds : deriv s w = s w / (6 * w) := by
      have h6w : (6 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw0
      rw [eq_div_iff h6w]
      calc deriv s w * (6 * w) = deriv s w * (6 * s w ^ 6) := by rw [hpow]
        _ = (((6 : ℕ) : ℂ) * s w ^ 5 * deriv s w) * s w := by push_cast; ring
        _ = 1 * s w := by rw [h1]
        _ = s w := one_mul _
    rwa [← hds]
  have hP_deriv : ∀ w ∈ U,
      HasDerivAt P ((c₂ * s w - c₁ * (s w)⁻¹) / (6 * w)) w := by
    intro w hw
    obtain ⟨hw0, hsw0, _, _⟩ := hs w hw
    have hsd := hs_deriv w hw
    have h1 : HasDerivAt (fun u => c₁ * (s u)⁻¹)
        (c₁ * (-(s w / (6 * w)) / (s w) ^ 2)) w :=
      (hsd.inv hsw0).const_mul c₁
    have h2 : HasDerivAt (fun u => c₂ * s u) (c₂ * (s w / (6 * w))) w :=
      hsd.const_mul c₂
    refine (h1.add h2).congr_deriv ?_
    field_simp [hw0, hsw0]
    ring
  have hwP_eq : (fun w => w * deriv P w) =ᶠ[nhds z]
      (fun w => (c₂ * s w - c₁ * (s w)⁻¹) / 6) := by
    refine Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw => ?_
    obtain ⟨hw0, _, _, _⟩ := hs w hw
    rw [(hP_deriv w hw).deriv]
    field_simp [hw0]
  have hQ_deriv : HasDerivAt (fun w => (c₂ * s w - c₁ * (s w)⁻¹) / 6)
      ((c₁ * (s z)⁻¹ + c₂ * s z) / (36 * z)) z := by
    obtain ⟨hz0, hsz0, _, _⟩ := hs z hz
    have hsd := hs_deriv z hz
    have h1 : HasDerivAt (fun u => c₂ * s u) (c₂ * (s z / (6 * z))) z := hsd.const_mul c₂
    have h2 : HasDerivAt (fun u => c₁ * (s u)⁻¹)
        (c₁ * (-(s z / (6 * z)) / (s z) ^ 2)) z := (hsd.inv hsz0).const_mul c₁
    refine ((h1.sub h2).div_const 6).congr_deriv ?_
    field_simp [hz0, hsz0]
    ring
  have hEuler : z * deriv (fun w => w * deriv P w) z - (1 / 36 : ℂ) * P z = 0 := by
    obtain ⟨hz0, _, _, _⟩ := hs z hz
    rw [hwP_eq.deriv_eq, hQ_deriv.deriv]
    change z * ((c₁ * (s z)⁻¹ + c₂ * s z) / (36 * z)) - (1 / 36 : ℂ) * (c₁ * (s z)⁻¹ + c₂ * s z) = 0
    field_simp [hz0]
    ring
  have hP'_eq : deriv P =ᶠ[nhds z] (fun w => (c₂ * s w - c₁ * (s w)⁻¹) / (6 * w)) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hz) fun w hw => (hP_deriv w hw).deriv
  have hP''_deriv : HasDerivAt (deriv P)
      (((c₁ * (s z)⁻¹ + c₂ * s z) / (36 * z) - (c₂ * s z - c₁ * (s z)⁻¹) / (6 * z)) / z) z := by
    obtain ⟨hz0, hsz0, _, _⟩ := hs z hz
    have hdiv : HasDerivAt (fun w => ((c₂ * s w - c₁ * (s w)⁻¹) / 6) / w)
        (((c₁ * (s z)⁻¹ + c₂ * s z) / (36 * z) * z -
          (c₂ * s z - c₁ * (s z)⁻¹) / 6 * 1) / z ^ 2) z :=
      hQ_deriv.div (hasDerivAt_id z) hz0
    have hdiv_eq : (fun w => (c₂ * s w - c₁ * (s w)⁻¹) / (6 * w)) =
        (fun w => ((c₂ * s w - c₁ * (s w)⁻¹) / 6) / w) := by
      ext w; ring
    rw [← hdiv_eq] at hdiv
    refine (hdiv.congr_of_eventuallyEq hP'_eq).congr_deriv ?_
    field_simp [hz0]
  have hMonic : deriv (deriv P) z + z⁻¹ * deriv P z - (36 * z ^ 2)⁻¹ * P z = 0 := by
    obtain ⟨hz0, _, _, _⟩ := hs z hz
    rw [hP''_deriv.deriv, (hP_deriv z hz).deriv]
    change (((c₁ * (s z)⁻¹ + c₂ * s z) / (36 * z) - (c₂ * s z - c₁ * (s z)⁻¹) / (6 * z)) / z) +
      z⁻¹ * ((c₂ * s z - c₁ * (s z)⁻¹) / (6 * z)) -
      (36 * z ^ 2)⁻¹ * (c₁ * (s z)⁻¹ + c₂ * s z) = 0
    field_simp [hz0]
    ring
  exact ⟨hEuler, hMonic⟩

private lemma deriv_exp_const_mul (a w : ℂ) :
    deriv (fun u => Complex.exp (a * u)) w = a * Complex.exp (a * w) := by
  have h : HasDerivAt (fun u => Complex.exp (a * u)) (Complex.exp (a * w) * a) w := by
    simpa [mul_one] using ((hasDerivAt_id w).const_mul a).cexp
  rw [h.deriv, mul_comm]

private lemma part4a_shifted_opers (m : ℤ) (w : ℂ) :
    let P₁ : ℂ → ℂ := fun u => Complex.exp (((m : ℂ) - (1 / 6 : ℂ)) * u)
    let P₂ : ℂ → ℂ := fun u => Complex.exp (((m : ℂ) + (1 / 6 : ℂ)) * u)
    deriv (deriv P₁) w - (2 * (m : ℂ)) * deriv P₁ w + ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) * P₁ w = 0 ∧
    deriv (deriv P₂) w - (2 * (m : ℂ)) * deriv P₂ w + ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) * P₂ w = 0 ∧
    ![P₁ (w + 2 * Real.pi * Complex.I), P₂ (w + 2 * Real.pi * Complex.I)] =
      Matrix.mulVec ellipticMonodromy ![P₁ w, P₂ w] := by
  intro P₁ P₂
  have h1' : deriv P₁ = fun u => ((m : ℂ) - 1 / 6) * P₁ u := funext (deriv_exp_const_mul _)
  have h2' : deriv P₂ = fun u => ((m : ℂ) + 1 / 6) * P₂ u := funext (deriv_exp_const_mul _)
  have h1'' : deriv (deriv P₁) w = ((m : ℂ) - 1 / 6) * (((m : ℂ) - 1 / 6) * P₁ w) := by
    rw [h1']
    have hd : HasDerivAt (fun u => ((m : ℂ) - 1 / 6) * P₁ u)
        (((m : ℂ) - 1 / 6) * (P₁ w * ((m : ℂ) - 1 / 6))) w := by
      have h0 : HasDerivAt P₁ (P₁ w * ((m : ℂ) - 1 / 6)) w := by
        simpa [P₁, mul_one] using ((hasDerivAt_id w).const_mul ((m : ℂ) - 1 / 6)).cexp
      exact h0.const_mul _
    rw [hd.deriv]; ring
  have h2'' : deriv (deriv P₂) w = ((m : ℂ) + 1 / 6) * (((m : ℂ) + 1 / 6) * P₂ w) := by
    rw [h2']
    have hd : HasDerivAt (fun u => ((m : ℂ) + 1 / 6) * P₂ u)
        (((m : ℂ) + 1 / 6) * (P₂ w * ((m : ℂ) + 1 / 6))) w := by
      have h0 : HasDerivAt P₂ (P₂ w * ((m : ℂ) + 1 / 6)) w := by
        simpa [P₂, mul_one] using ((hasDerivAt_id w).const_mul ((m : ℂ) + 1 / 6)).cexp
      exact h0.const_mul _
    rw [hd.deriv]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1'', h1']; ring
  · rw [h2'', h2']; ring
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.mulVec, dotProduct, ellipticMonodromy,
        Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte, zero_ne_one, zero_mul, add_zero]
      dsimp only [P₁]
      rw [mul_add, Complex.exp_add, mul_comm (Complex.exp (((m : ℂ) - 1 / 6) * w))]
      congr 1
      rw [sub_mul, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, one_div, zeta6]
      congr 1
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
        ellipticMonodromy, Matrix.diagonal_apply, Fin.sum_univ_two, one_ne_zero, ↓reduceIte,
        zero_mul, zero_add]
      dsimp only [P₂]
      rw [mul_add, Complex.exp_add, mul_comm (Complex.exp (((m : ℂ) + 1 / 6) * w))]
      congr 1
      rw [add_mul, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, zeta6]
      congr 1
      ring

private lemma part4_irregular_and_inj :
    Function.Injective (fun m : ℤ => ((1 - 2 * (m : ℂ)), ((m : ℂ) ^ 2 - (1 / 36 : ℂ)))) ∧
    (∀ (c : ℂ) (z : ℂ), z ≠ 0 →
      let P : ℂ → ℂ := fun u => Complex.exp (c / u)
      deriv P z + (c / z ^ 2) * P z = 0) ∧
    (∀ (c : ℂ) (w : ℂ),
      Complex.exp (c / Complex.exp (w + 2 * Real.pi * Complex.I)) =
        Complex.exp (c / Complex.exp w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m₁ m₂ h
    have h1 : 1 - 2 * (m₁ : ℂ) = 1 - 2 * (m₂ : ℂ) := congrArg Prod.fst h
    have h2 : (m₁ : ℂ) = (m₂ : ℂ) := by
      have : -2 * (m₁ : ℂ) = -2 * (m₂ : ℂ) := by linear_combination h1
      exact mul_left_cancel₀ (by norm_num) this
    exact_mod_cast h2
  · intro c z hz P
    have hd : HasDerivAt P (Complex.exp (c / z) * (-(c / z ^ 2))) z := by
      have hinv : HasDerivAt (fun u => c / u) (-(c / z ^ 2)) z := by
        refine ((hasDerivAt_const z c).div (hasDerivAt_id z) hz).congr_deriv ?_
        simp [neg_div]
      exact hinv.cexp
    rw [hd.deriv]
    ring
  · intro c w
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ### Part 2b: Algebraic `H^1_dR` and canonical Gauss-Manin connection on `y^2 = x^3 + z` -/

private abbrev RBase : Type := LaurentPolynomial ℂ

private abbrev kdMod {R S : Type} [CommRing R] [CommRing S] [Algebra R S] :
    Module S (KaehlerDifferential R S) := inferInstance

private local instance :
    Module EllipticFamilyRing (KaehlerDifferential RBase EllipticFamilyRing) := kdMod

private lemma kd_mul_smul (a b : EllipticFamilyRing)
    (η : KaehlerDifferential RBase EllipticFamilyRing) :
    (a * b) • η = a • b • η := mul_smul a b η

private lemma kd_zero_smul (η : KaehlerDifferential RBase EllipticFamilyRing) :
    (0 : EllipticFamilyRing) • η = 0 := zero_smul EllipticFamilyRing η

private lemma kd_one_smul (η : KaehlerDifferential RBase EllipticFamilyRing) :
    (1 : EllipticFamilyRing) • η = η := one_smul EllipticFamilyRing η

private lemma kd_add_smul (a b : EllipticFamilyRing)
    (η : KaehlerDifferential RBase EllipticFamilyRing) :
    (a + b) • η = a • η + b • η := add_smul a b η

private lemma kd_sub_smul (a b : EllipticFamilyRing)
    (η : KaehlerDifferential RBase EllipticFamilyRing) :
    (a - b) • η = a • η - b • η := sub_smul a b η

private lemma kd_neg_smul (a : EllipticFamilyRing)
    (η : KaehlerDifferential RBase EllipticFamilyRing) :
    (-a) • η = -(a • η) := neg_smul a η

private lemma kd_smul_sub (a : EllipticFamilyRing)
    (η₁ η₂ : KaehlerDifferential RBase EllipticFamilyRing) :
    a • (η₁ - η₂) = a • η₁ - a • η₂ := smul_sub a η₁ η₂

private lemma kd_smul_comm (a : EllipticFamilyRing) (r : RBase)
    (η : KaehlerDifferential RBase EllipticFamilyRing) :
    a • r • η = r • a • η := by
  have hmc : a * algebraMap RBase EllipticFamilyRing r =
      algebraMap RBase EllipticFamilyRing r * a := mul_comm a _
  rw [← algebraMap_smul EllipticFamilyRing r η, ← kd_mul_smul, hmc, kd_mul_smul,
    algebraMap_smul]

private lemma exists_kaehler_lift {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (f : S → S) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsmul : ∀ (r : R) (a : S), f (algebraMap R S r * a) = algebraMap R S r * f a)
    (h1 : f 1 = 0) (hleib : ∀ a b, f (a * b) = a * f b + b * f a) :
    ∃ Φ : KaehlerDifferential R S → S,
      (∀ x y, Φ (x + y) = Φ x + Φ y) ∧
      (∀ x y, Φ (x - y) = Φ x - Φ y) ∧
      Φ 0 = 0 ∧
      (∀ a x, Φ (a • x) = a * Φ x) ∧
      (∀ x, Φ (KaehlerDifferential.D R S x) = f x) := by
  let D : Derivation R S S :=
    { toFun := f
      map_add' := hadd
      map_smul' := fun r a => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        exact hsmul r a
      map_one_eq_zero' := h1
      leibniz' := fun a b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        exact hleib a b }
  let L := Derivation.liftKaehlerDifferential D
  exact ⟨L, L.map_add, L.map_sub, L.map_zero, L.map_smul,
    Derivation.liftKaehlerDifferential_comp_D D⟩

private lemma eulerDeriv_T (m : ℤ) :
    eulerDeriv (LaurentPolynomial.T m : RBase) = (m : ℂ) • (LaurentPolynomial.T m : RBase) := by
  change (LaurentPolynomial.T m : RBase).coeff.sum
    (fun n c => LaurentPolynomial.C ((n : ℂ) * c) * LaurentPolynomial.T n) = _
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
    mul_one, Algebra.smul_def]
  rfl

private def ellCubic : Polynomial RBase :=
  Polynomial.X ^ 3 + Polynomial.C (LaurentPolynomial.T 1)

/-- Explicit free rank-2 `RBase[x]`-module model `RBase[x] ⊕ RBase[x] · y` of `EllipticFamilyRing`. -/
private structure EllModel where
  even : Polynomial RBase
  odd : Polynomial RBase

private lemma EllModel.ext {a b : EllModel} (h1 : a.even = b.even) (h2 : a.odd = b.odd) :
    a = b := by
  cases a; cases b; simp_all

private instance : Zero EllModel := ⟨⟨0, 0⟩⟩
private instance : One EllModel := ⟨⟨1, 0⟩⟩
private instance : Add EllModel := ⟨fun a b => ⟨a.even + b.even, a.odd + b.odd⟩⟩
private instance : Neg EllModel := ⟨fun a => ⟨-a.even, -a.odd⟩⟩
private instance : Sub EllModel := ⟨fun a b => ⟨a.even - b.even, a.odd - b.odd⟩⟩
private instance : Mul EllModel :=
  ⟨fun a b => ⟨a.even * b.even + ellCubic * a.odd * b.odd, a.even * b.odd + a.odd * b.even⟩⟩

private instance : CommRing EllModel where
  add_assoc a b c := EllModel.ext (by change (a.even + b.even) + c.even = a.even + (b.even + c.even); ring)
    (by change (a.odd + b.odd) + c.odd = a.odd + (b.odd + c.odd); ring)
  zero_add a := EllModel.ext (by change 0 + a.even = a.even; ring) (by change 0 + a.odd = a.odd; ring)
  add_zero a := EllModel.ext (by change a.even + 0 = a.even; ring) (by change a.odd + 0 = a.odd; ring)
  nsmul n a := ⟨n • a.even, n • a.odd⟩
  nsmul_zero a := EllModel.ext (by change (0 : ℕ) • a.even = 0; simp) (by change (0 : ℕ) • a.odd = 0; simp)
  nsmul_succ n a := EllModel.ext
    (by change (n + 1) • a.even = n • a.even + a.even; rw [add_smul, one_smul])
    (by change (n + 1) • a.odd = n • a.odd + a.odd; rw [add_smul, one_smul])
  zsmul n a := ⟨n • a.even, n • a.odd⟩
  zsmul_zero' a := EllModel.ext (by change (0 : ℤ) • a.even = 0; simp) (by change (0 : ℤ) • a.odd = 0; simp)
  zsmul_succ' n a := EllModel.ext
    (by change ((n.succ : ℕ) : ℤ) • a.even = (n : ℤ) • a.even + a.even; push_cast; rw [add_smul, one_smul])
    (by change ((n.succ : ℕ) : ℤ) • a.odd = (n : ℤ) • a.odd + a.odd; push_cast; rw [add_smul, one_smul])
  zsmul_neg' n a := EllModel.ext
    (by change Int.negSucc n • a.even = -(((n + 1 : ℕ) : ℤ) • a.even)
        rw [Int.negSucc_eq, neg_smul]; push_cast; rfl)
    (by change Int.negSucc n • a.odd = -(((n + 1 : ℕ) : ℤ) • a.odd)
        rw [Int.negSucc_eq, neg_smul]; push_cast; rfl)
  neg_add_cancel a := EllModel.ext (by change -a.even + a.even = 0; ring)
    (by change -a.odd + a.odd = 0; ring)
  sub_eq_add_neg a b := EllModel.ext (by change a.even - b.even = a.even + -b.even; ring)
    (by change a.odd - b.odd = a.odd + -b.odd; ring)
  add_comm a b := EllModel.ext (by change a.even + b.even = b.even + a.even; ring)
    (by change a.odd + b.odd = b.odd + a.odd; ring)
  left_distrib a b c := EllModel.ext
    (by change a.even * (b.even + c.even) + ellCubic * a.odd * (b.odd + c.odd) =
          (a.even * b.even + ellCubic * a.odd * b.odd) + (a.even * c.even + ellCubic * a.odd * c.odd); ring)
    (by change a.even * (b.odd + c.odd) + a.odd * (b.even + c.even) =
          (a.even * b.odd + a.odd * b.even) + (a.even * c.odd + a.odd * c.even); ring)
  right_distrib a b c := EllModel.ext
    (by change (a.even + b.even) * c.even + ellCubic * (a.odd + b.odd) * c.odd =
          (a.even * c.even + ellCubic * a.odd * c.odd) + (b.even * c.even + ellCubic * b.odd * c.odd); ring)
    (by change (a.even + b.even) * c.odd + (a.odd + b.odd) * c.even =
          (a.even * c.odd + a.odd * c.even) + (b.even * c.odd + b.odd * c.even); ring)
  zero_mul a := EllModel.ext (by change 0 * a.even + ellCubic * 0 * a.odd = 0; ring)
    (by change 0 * a.odd + 0 * a.even = 0; ring)
  mul_zero a := EllModel.ext (by change a.even * 0 + ellCubic * a.odd * 0 = 0; ring)
    (by change a.even * 0 + a.odd * 0 = 0; ring)
  mul_assoc a b c := EllModel.ext
    (by change (a.even * b.even + ellCubic * a.odd * b.odd) * c.even +
          ellCubic * (a.even * b.odd + a.odd * b.even) * c.odd =
          a.even * (b.even * c.even + ellCubic * b.odd * c.odd) +
          ellCubic * a.odd * (b.even * c.odd + b.odd * c.even); ring)
    (by change (a.even * b.even + ellCubic * a.odd * b.odd) * c.odd +
          (a.even * b.odd + a.odd * b.even) * c.even =
          a.even * (b.even * c.odd + b.odd * c.even) +
          a.odd * (b.even * c.even + ellCubic * b.odd * c.odd); ring)
  one_mul a := EllModel.ext (by change 1 * a.even + ellCubic * 0 * a.odd = a.even; ring)
    (by change 1 * a.odd + 0 * a.even = a.odd; ring)
  mul_one a := EllModel.ext (by change a.even * 1 + ellCubic * a.odd * 0 = a.even; ring)
    (by change a.even * 0 + a.odd * 1 = a.odd; ring)
  mul_comm a b := EllModel.ext
    (by change a.even * b.even + ellCubic * a.odd * b.odd =
          b.even * a.even + ellCubic * b.odd * a.odd; ring)
    (by change a.even * b.odd + a.odd * b.even = b.even * a.odd + b.odd * a.even; ring)

private instance : Algebra RBase EllModel where
  algebraMap :=
    { toFun := fun r => ⟨Polynomial.C r, 0⟩
      map_one' := EllModel.ext (by change Polynomial.C (1 : RBase) = 1; exact map_one _) rfl
      map_mul' := fun r s => EllModel.ext
        (by change Polynomial.C (r * s) = Polynomial.C r * Polynomial.C s + ellCubic * 0 * 0; rw [map_mul]; ring)
        (by change (0 : Polynomial RBase) = Polynomial.C r * 0 + 0 * Polynomial.C s; ring)
      map_zero' := EllModel.ext (by change Polynomial.C (0 : RBase) = 0; exact map_zero _) rfl
      map_add' := fun r s => EllModel.ext
        (by change Polynomial.C (r + s) = Polynomial.C r + Polynomial.C s; exact map_add _ _ _)
        (by change (0 : Polynomial RBase) = 0 + 0; ring) }
  smul r a := ⟨Polynomial.C r * a.even, Polynomial.C r * a.odd⟩
  commutes' r a := mul_comm _ _
  smul_def' r a := EllModel.ext
    (by change Polynomial.C r * a.even = Polynomial.C r * a.even + ellCubic * 0 * a.odd; ring)
    (by change Polynomial.C r * a.odd = Polynomial.C r * a.odd + 0 * a.even; ring)

private instance : Algebra ℂ EllModel where
  algebraMap :=
    { toFun := fun c => ⟨Polynomial.C (LaurentPolynomial.C c), 0⟩
      map_one' := EllModel.ext
        (by change Polynomial.C (LaurentPolynomial.C (1 : ℂ)) = 1; rw [map_one, map_one]) rfl
      map_mul' := fun c d => EllModel.ext
        (by change Polynomial.C (LaurentPolynomial.C (c * d)) =
              Polynomial.C (LaurentPolynomial.C c) * Polynomial.C (LaurentPolynomial.C d) +
              ellCubic * 0 * 0; rw [map_mul, map_mul]; ring)
        (by change (0 : Polynomial RBase) = Polynomial.C (LaurentPolynomial.C c) * 0 +
              0 * Polynomial.C (LaurentPolynomial.C d); ring)
      map_zero' := EllModel.ext
        (by change Polynomial.C (LaurentPolynomial.C (0 : ℂ)) = 0; rw [map_zero, map_zero]) rfl
      map_add' := fun c d => EllModel.ext
        (by change Polynomial.C (LaurentPolynomial.C (c + d)) =
              Polynomial.C (LaurentPolynomial.C c) + Polynomial.C (LaurentPolynomial.C d)
            rw [map_add, map_add])
        (by change (0 : Polynomial RBase) = 0 + 0; ring) }
  smul c a := ⟨Polynomial.C (LaurentPolynomial.C c) * a.even,
    Polynomial.C (LaurentPolynomial.C c) * a.odd⟩
  commutes' c a := mul_comm _ _
  smul_def' c a := EllModel.ext
    (by change Polynomial.C (LaurentPolynomial.C c) * a.even =
          Polynomial.C (LaurentPolynomial.C c) * a.even + ellCubic * 0 * a.odd; ring)
    (by change Polynomial.C (LaurentPolynomial.C c) * a.odd =
          Polynomial.C (LaurentPolynomial.C c) * a.odd + 0 * a.even; ring)

private instance : IsScalarTower ℂ RBase EllModel where
  smul_assoc c r a := EllModel.ext
    (by
      change Polynomial.C (c • r) * a.even =
        Polynomial.C (LaurentPolynomial.C c) * (Polynomial.C r * a.even)
      rw [Algebra.smul_def]
      change Polynomial.C (LaurentPolynomial.C c * r) * a.even = _
      rw [map_mul, mul_assoc])
    (by
      change Polynomial.C (c • r) * a.odd =
        Polynomial.C (LaurentPolynomial.C c) * (Polynomial.C r * a.odd)
      rw [Algebra.smul_def]
      change Polynomial.C (LaurentPolynomial.C c * r) * a.odd = _
      rw [map_mul, mul_assoc])

private lemma ellRel :
    ellY ^ 2 - ellX ^ 3 - algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) = 0 := by
  have hmem : (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
      MvPolynomial.C (LaurentPolynomial.T 1) : MvPolynomial (Fin 2) RBase) ∈
      Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
        MvPolynomial.C (LaurentPolynomial.T 1)} : Set (MvPolynomial (Fin 2) RBase)) :=
    Ideal.subset_span (Set.mem_singleton _)
  have hq := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_sub, map_sub, map_pow, map_pow] at hq
  exact hq

private def ellFwd : EllipticFamilyRing →ₐ[RBase] EllModel :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![⟨Polynomial.X, 0⟩, ⟨0, 1⟩]) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    suffices h0 : (MvPolynomial.aeval ![⟨Polynomial.X, 0⟩, ⟨0, 1⟩] :
        MvPolynomial (Fin 2) RBase →ₐ[RBase] EllModel)
        (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
          MvPolynomial.C (LaurentPolynomial.T 1)) = 0 by rw [h0, zero_mul]
    rw [map_sub, map_sub, map_pow, map_pow]
    simp only [MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      MvPolynomial.aeval_C]
    have hY2 : (⟨0, 1⟩ : EllModel) ^ 2 = ⟨ellCubic, 0⟩ := by
      rw [sq]
      exact EllModel.ext
        (by change 0 * 0 + ellCubic * 1 * 1 = ellCubic; ring)
        (by change 0 * 1 + 1 * 0 = 0; ring)
    have hX3 : (⟨Polynomial.X, 0⟩ : EllModel) ^ 3 = ⟨Polynomial.X ^ 3, 0⟩ := by
      rw [pow_succ, sq]
      exact EllModel.ext
        (by change (Polynomial.X * Polynomial.X + ellCubic * 0 * 0) * Polynomial.X +
              ellCubic * (Polynomial.X * 0 + 0 * Polynomial.X) * 0 = Polynomial.X ^ 3; ring)
        (by change (Polynomial.X * Polynomial.X + ellCubic * 0 * 0) * 0 +
              (Polynomial.X * 0 + 0 * Polynomial.X) * Polynomial.X = 0; ring)
    rw [hY2, hX3]
    refine EllModel.ext ?_ ?_
    · change ellCubic - Polynomial.X ^ 3 - Polynomial.C (LaurentPolynomial.T 1) = 0
      dsimp [ellCubic]; ring
    · change (0 : Polynomial RBase) - 0 - 0 = 0; ring)

private lemma ellFwd_ellX : ellFwd ellX = ⟨Polynomial.X, 0⟩ := by
  exact (MvPolynomial.aeval_X (![⟨Polynomial.X, 0⟩, ⟨0, 1⟩] : Fin 2 → EllModel) 0)

private lemma ellFwd_ellY : ellFwd ellY = ⟨0, 1⟩ := by
  exact (MvPolynomial.aeval_X (![⟨Polynomial.X, 0⟩, ⟨0, 1⟩] : Fin 2 → EllModel) 1)

private def ellEquiv : EllipticFamilyRing ≃ₐ[RBase] EllModel := by
  let bwd : EllModel →ₐ[RBase] EllipticFamilyRing :=
    { toFun := fun a => Polynomial.aeval ellX a.even + Polynomial.aeval ellX a.odd * ellY
      map_one' := by
        change Polynomial.aeval ellX (1 : Polynomial RBase) +
          Polynomial.aeval ellX (0 : Polynomial RBase) * ellY = 1
        rw [map_one, map_zero, zero_mul, add_zero]
      map_mul' := fun a b => by
        change Polynomial.aeval ellX (a.even * b.even + ellCubic * a.odd * b.odd) +
            Polynomial.aeval ellX (a.even * b.odd + a.odd * b.even) * ellY =
          (Polynomial.aeval ellX a.even + Polynomial.aeval ellX a.odd * ellY) *
          (Polynomial.aeval ellX b.even + Polynomial.aeval ellX b.odd * ellY)
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul]
        have hc : Polynomial.aeval ellX ellCubic = ellY ^ 2 := by
          dsimp [ellCubic]
          rw [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
          linear_combination -ellRel
        rw [hc]
        ring
      map_zero' := by
        change Polynomial.aeval ellX (0 : Polynomial RBase) +
          Polynomial.aeval ellX (0 : Polynomial RBase) * ellY = 0
        rw [map_zero, zero_mul, add_zero]
      map_add' := fun a b => by
        change Polynomial.aeval ellX (a.even + b.even) +
            Polynomial.aeval ellX (a.odd + b.odd) * ellY =
          (Polynomial.aeval ellX a.even + Polynomial.aeval ellX a.odd * ellY) +
          (Polynomial.aeval ellX b.even + Polynomial.aeval ellX b.odd * ellY)
        rw [map_add, map_add]
        ring
      commutes' := fun r => by
        change Polynomial.aeval ellX (Polynomial.C r) +
          Polynomial.aeval ellX (0 : Polynomial RBase) * ellY =
          algebraMap RBase EllipticFamilyRing r
        rw [Polynomial.aeval_C, map_zero, zero_mul, add_zero] }
  have hbf : bwd.comp ellFwd = AlgHom.id RBase EllipticFamilyRing := by
    apply Ideal.Quotient.algHom_ext RBase
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨v, hv⟩
      interval_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl
    · change bwd (ellFwd ellX) = ellX
      rw [ellFwd_ellX]
      change Polynomial.aeval ellX Polynomial.X + Polynomial.aeval ellX 0 * ellY = ellX
      rw [Polynomial.aeval_X, map_zero, zero_mul, add_zero]
    · change bwd (ellFwd ellY) = ellY
      rw [ellFwd_ellY]
      change Polynomial.aeval ellX 0 + Polynomial.aeval ellX 1 * ellY = ellY
      rw [map_zero, map_one, zero_add, one_mul]
  have hfb : ∀ a : EllModel, ellFwd (bwd a) = a := by
    intro ⟨p, q⟩
    have hpoly : ∀ f : Polynomial RBase, ellFwd (Polynomial.aeval ellX f) = ⟨f, 0⟩ := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        rw [map_add, map_add, h₁, h₂]; exact EllModel.ext rfl (by change 0 + 0 = 0; ring)
      | monomial k r =>
        rw [Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow, ellFwd_ellX]
        have hpow : (⟨Polynomial.X, 0⟩ : EllModel) ^ k = ⟨Polynomial.X ^ k, 0⟩ := by
          induction k with
          | zero => rfl
          | succ n hn =>
            rw [pow_succ, hn, pow_succ]
            exact EllModel.ext
              (by change Polynomial.X ^ n * Polynomial.X + ellCubic * 0 * 0 =
                    Polynomial.X ^ n * Polynomial.X; ring)
              (by change Polynomial.X ^ n * 0 + 0 * Polynomial.X = 0; ring)
        rw [hpow]
        refine EllModel.ext ?_ ?_
        · change Polynomial.C r * Polynomial.X ^ k + ellCubic * 0 * 0 = Polynomial.monomial k r
          rw [mul_zero, add_zero, Polynomial.C_mul_X_pow_eq_monomial]
        · change Polynomial.C r * 0 + 0 * Polynomial.X ^ k = 0
          ring
    change ellFwd (Polynomial.aeval ellX p + Polynomial.aeval ellX q * ellY) = ⟨p, q⟩
    rw [map_add, map_mul, hpoly p, hpoly q, ellFwd_ellY]
    exact EllModel.ext
      (by change p + (q * 0 + ellCubic * 0 * 1) = p; ring)
      (by change 0 + (q * 1 + 0 * 0) = q; ring)
  exact AlgEquiv.ofAlgHom ellFwd bwd (AlgHom.ext hfb) hbf

private lemma ellEquiv_ellX : ellEquiv ellX = ⟨Polynomial.X, 0⟩ := ellFwd_ellX

private lemma ellEquiv_ellY : ellEquiv ellY = ⟨0, 1⟩ := ellFwd_ellY

private lemma deriv_ellCubic : Polynomial.derivative ellCubic =
    Polynomial.C (LaurentPolynomial.C (3 : ℂ)) * Polynomial.X ^ 2 := by
  dsimp [ellCubic]
  rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero]
  have h3 : ((3 : ℕ) : RBase) = LaurentPolynomial.C (3 : ℂ) := by
    rw [Nat.cast_ofNat]
    exact (map_ofNat LaurentPolynomial.C 3).symm
  rw [h3]

/-- The even differential operator `D_even(q) = (x^3 + z) q' + (3/2) x^2 q` on `RBase[x]`. -/
private def D0Even (q : Polynomial RBase) : Polynomial RBase :=
  ellCubic * Polynomial.derivative q +
    Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) * Polynomial.X ^ 2 * q

private def D0Model : Derivation RBase EllModel EllModel where
  toLinearMap :=
    { toFun := fun a => ⟨D0Even a.odd, Polynomial.derivative a.even⟩
      map_add' := fun a b => EllModel.ext
        (by change D0Even (a.odd + b.odd) = D0Even a.odd + D0Even b.odd
            dsimp [D0Even]; rw [map_add]; ring)
        (by change Polynomial.derivative (a.even + b.even) =
              Polynomial.derivative a.even + Polynomial.derivative b.even
            rw [map_add])
      map_smul' := fun r a => EllModel.ext
        (by change D0Even (Polynomial.C r * a.odd) = Polynomial.C r * D0Even a.odd
            dsimp [D0Even]; rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]; ring)
        (by change Polynomial.derivative (Polynomial.C r * a.even) =
              Polynomial.C r * Polynomial.derivative a.even
            rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]) }
  map_one_eq_zero' := EllModel.ext
    (by change D0Even 0 = 0; dsimp [D0Even]; simp)
    (by change Polynomial.derivative (1 : Polynomial RBase) = 0; simp)
  leibniz' := fun a b => by
    refine EllModel.ext ?_ ?_
    · change D0Even (a.even * b.odd + a.odd * b.even) =
        (a.even * D0Even b.odd + ellCubic * a.odd * Polynomial.derivative b.even) +
        (b.even * D0Even a.odd + ellCubic * b.odd * Polynomial.derivative a.even)
      dsimp [D0Even]
      rw [map_add, Polynomial.derivative_mul, Polynomial.derivative_mul]
      ring
    · change Polynomial.derivative (a.even * b.even + ellCubic * a.odd * b.odd) =
        (a.even * Polynomial.derivative b.even + a.odd * D0Even b.odd) +
        (b.even * Polynomial.derivative a.even + b.odd * D0Even a.odd)
      dsimp [D0Even]
      rw [map_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_mul, deriv_ellCubic]
      have h3 : (Polynomial.C (LaurentPolynomial.C (3 : ℂ)) : Polynomial RBase) =
          Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) +
          Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) := by
        rw [← map_add, ← map_add]
        norm_num
      rw [h3]
      ring

private def D0Fun (f : EllipticFamilyRing) : EllipticFamilyRing :=
  ellEquiv.symm (D0Model (ellEquiv f))

private lemma D0Fun_add (a b : EllipticFamilyRing) : D0Fun (a + b) = D0Fun a + D0Fun b := by
  dsimp [D0Fun]; rw [map_add, map_add, map_add]

private lemma D0Fun_smul (r : RBase) (a : EllipticFamilyRing) :
    D0Fun (algebraMap RBase EllipticFamilyRing r * a) =
      algebraMap RBase EllipticFamilyRing r * D0Fun a := by
  dsimp [D0Fun]
  apply ellEquiv.injective
  rw [AlgEquiv.apply_symm_apply, map_mul ellEquiv, AlgEquiv.commutes,
    ← Algebra.smul_def, D0Model.map_smul, Algebra.smul_def,
    map_mul ellEquiv, AlgEquiv.commutes, AlgEquiv.apply_symm_apply]

private lemma D0Fun_one : D0Fun 1 = 0 := by
  dsimp [D0Fun]; rw [map_one, Derivation.map_one_eq_zero, map_zero]

private lemma D0Fun_leibniz (a b : EllipticFamilyRing) :
    D0Fun (a * b) = a * D0Fun b + b * D0Fun a := by
  dsimp [D0Fun]
  rw [map_mul, D0Model.leibniz, map_add]
  simp only [smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply]

private def D0 : Derivation RBase EllipticFamilyRing EllipticFamilyRing where
  toLinearMap :=
    { toFun := D0Fun
      map_add' := D0Fun_add
      map_smul' := fun r f => by
        dsimp [D0Fun]; rw [map_smul, D0Model.map_smul, map_smul] }
  map_one_eq_zero' := D0Fun_one
  leibniz' := fun f g => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    exact D0Fun_leibniz f g

private lemma D0_ellX : D0 ellX = ellY := by
  change ellEquiv.symm (D0Model (ellEquiv ellX)) = ellY
  rw [ellEquiv_ellX]
  apply ellEquiv.injective
  rw [AlgEquiv.apply_symm_apply, ellEquiv_ellY]
  exact EllModel.ext (by change D0Even 0 = 0; dsimp [D0Even]; simp)
    (by change Polynomial.derivative Polynomial.X = 1; simp)

private lemma D0_ellY : D0 ellY = (3 / 2 : ℂ) • ellX ^ 2 := by
  change ellEquiv.symm (D0Model (ellEquiv ellY)) = (3 / 2 : ℂ) • ellX ^ 2
  rw [ellEquiv_ellY]
  apply ellEquiv.injective
  rw [AlgEquiv.apply_symm_apply]
  have hsm : ellEquiv ((3 / 2 : ℂ) • ellX ^ 2) = (3 / 2 : ℂ) • (ellEquiv ellX) ^ 2 := by
    rw [← algebraMap_smul RBase (3 / 2 : ℂ), map_smul, map_pow, algebraMap_smul]
  rw [hsm, ellEquiv_ellX]
  have hX2 : (⟨Polynomial.X, 0⟩ : EllModel) ^ 2 = ⟨Polynomial.X ^ 2, 0⟩ := by
    rw [sq]
    exact EllModel.ext
      (by change Polynomial.X * Polynomial.X + ellCubic * 0 * 0 = Polynomial.X ^ 2; ring)
      (by change Polynomial.X * 0 + 0 * Polynomial.X = 0; ring)
  rw [hX2]
  refine EllModel.ext ?_ ?_
  · change ellCubic * Polynomial.derivative (1 : Polynomial RBase) +
      Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) * Polynomial.X ^ 2 * 1 =
      Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) * Polynomial.X ^ 2
    simp
  · change Polynomial.derivative (0 : Polynomial RBase) =
      Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) * 0
    simp

private lemma kaehlerPhi_exists :
    ∃ Φ : KaehlerDifferential RBase EllipticFamilyRing → EllipticFamilyRing,
      (∀ x y, Φ (x + y) = Φ x + Φ y) ∧
      (∀ x y, Φ (x - y) = Φ x - Φ y) ∧
      Φ 0 = 0 ∧
      (∀ a x, Φ (a • x) = a * Φ x) ∧
      (∀ x, Φ (KaehlerDifferential.D RBase EllipticFamilyRing x) = D0Fun x) :=
  exists_kaehler_lift (R := RBase) (S := EllipticFamilyRing)
    D0Fun D0Fun_add D0Fun_smul D0Fun_one D0Fun_leibniz

private def kaehlerPhi : KaehlerDifferential RBase EllipticFamilyRing → EllipticFamilyRing :=
  Classical.choose kaehlerPhi_exists

private lemma kaehlerPhi_add (x y : KaehlerDifferential RBase EllipticFamilyRing) :
    kaehlerPhi (x + y) = kaehlerPhi x + kaehlerPhi y :=
  (Classical.choose_spec kaehlerPhi_exists).1 x y

private lemma kaehlerPhi_sub (x y : KaehlerDifferential RBase EllipticFamilyRing) :
    kaehlerPhi (x - y) = kaehlerPhi x - kaehlerPhi y :=
  (Classical.choose_spec kaehlerPhi_exists).2.1 x y

private lemma kaehlerPhi_zero : kaehlerPhi 0 = 0 :=
  (Classical.choose_spec kaehlerPhi_exists).2.2.1

private lemma kaehlerPhi_smul (a : EllipticFamilyRing)
    (η : KaehlerDifferential RBase EllipticFamilyRing) :
    kaehlerPhi (a • η) = a * kaehlerPhi η :=
  (Classical.choose_spec kaehlerPhi_exists).2.2.2.1 a η

private lemma kaehlerPhi_D (f : EllipticFamilyRing) :
    kaehlerPhi (KaehlerDifferential.D RBase EllipticFamilyRing f) = D0Fun f :=
  (Classical.choose_spec kaehlerPhi_exists).2.2.2.2 f

private lemma kaehlerPhi_omega1 : kaehlerPhi omega1 = 1 := by
  dsimp [omega1]
  rw [← algebraMap_smul EllipticFamilyRing (LaurentPolynomial.T (-1) : RBase),
    kaehlerPhi_smul, kaehlerPhi_sub, kaehlerPhi_smul, kaehlerPhi_smul, kaehlerPhi_D, kaehlerPhi_D]
  change algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T (-1)) *
      (ellY * D0 ellX - ((2 / 3 : ℂ) • ellX) * D0 ellY) = 1
  rw [D0_ellX, D0_ellY]
  have h1 : ellY * ellY - ((2 / 3 : ℂ) • ellX) * ((3 / 2 : ℂ) • ellX ^ 2) =
      algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) := by
    rw [smul_mul_smul_comm]
    have h23 : ((2 / 3 : ℂ) * (3 / 2 : ℂ)) = 1 := by norm_num
    rw [h23, one_smul]
    linear_combination ellRel
  rw [h1, ← map_mul, ← LaurentPolynomial.T_add]
  norm_num

private lemma kaehlerPhi_RL_D : ∀ f : EllipticFamilyRing,
    kaehlerPhi (KaehlerDifferential.D RBase EllipticFamilyRing f) • omega1 =
      KaehlerDifferential.D RBase EllipticFamilyRing f := by
  have hD_rel : (2 : ℂ) • (ellY • KaehlerDifferential.D RBase EllipticFamilyRing ellY) =
      (3 : ℂ) • (ellX ^ 2 • KaehlerDifferential.D RBase EllipticFamilyRing ellX) := by
    have h0 : KaehlerDifferential.D RBase EllipticFamilyRing
        (ellY ^ 2 - ellX ^ 3 - algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1)) = 0 := by
      rw [ellRel, map_zero]
    rw [map_sub, map_sub, Derivation.map_algebraMap, sub_zero,
      Derivation.leibniz_pow, Derivation.leibniz_pow] at h0
    have h21 : (2 : ℕ) - 1 = 1 := rfl
    have h31 : (3 : ℕ) - 1 = 2 := rfl
    rw [h21, pow_one, h31, ← Nat.cast_smul_eq_nsmul ℂ 2, ← Nat.cast_smul_eq_nsmul ℂ 3] at h0
    exact sub_eq_zero.mp (by simpa using h0)
  have hDy_rel : ellY • KaehlerDifferential.D RBase EllipticFamilyRing ellY =
      ((3 / 2 : ℂ) • ellX ^ 2) • KaehlerDifferential.D RBase EllipticFamilyRing ellX := by
    have := congrArg (fun v => (2⁻¹ : ℂ) • v) hD_rel
    simp only [smul_smul] at this
    have h1 : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
    have h2 : (2⁻¹ : ℂ) * 3 = 3 / 2 := by norm_num
    rw [h1, one_smul, h2] at this
    rw [this, smul_assoc]
  intro f
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hC : Ideal.Quotient.mk
        (Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
          MvPolynomial.C (LaurentPolynomial.T 1)} : Set (MvPolynomial (Fin 2) RBase)))
        (MvPolynomial.C r) = algebraMap RBase EllipticFamilyRing r := rfl
    rw [hC, Derivation.map_algebraMap, kaehlerPhi_zero, kd_zero_smul]
  | add p q hp hq =>
    simp only [map_add, kaehlerPhi_add, kd_add_smul, hp, hq]
  | mul_X p i hp =>
    let qmk : MvPolynomial (Fin 2) RBase →+* EllipticFamilyRing :=
      Ideal.Quotient.mk (Ideal.span
        {(MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
          MvPolynomial.C (LaurentPolynomial.T 1) : MvPolynomial (Fin 2) RBase)})
    have hmk : qmk (p * MvPolynomial.X i) = qmk p * qmk (MvPolynomial.X i) := map_mul qmk _ _
    change kaehlerPhi (KaehlerDifferential.D RBase EllipticFamilyRing (qmk (p * MvPolynomial.X i))) •
        omega1 =
      KaehlerDifferential.D RBase EllipticFamilyRing (qmk (p * MvPolynomial.X i))
    rw [hmk, Derivation.leibniz, kaehlerPhi_add, kaehlerPhi_smul, kaehlerPhi_smul, kd_add_smul,
      kd_mul_smul, kd_mul_smul, hp]
    congr 2
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨v, hv⟩
      interval_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl
    · change kaehlerPhi (KaehlerDifferential.D RBase EllipticFamilyRing ellX) • omega1 =
        KaehlerDifferential.D RBase EllipticFamilyRing ellX
      rw [kaehlerPhi_D]
      change D0 ellX • omega1 = KaehlerDifferential.D RBase EllipticFamilyRing ellX
      rw [D0_ellX]
      dsimp [omega1]
      rw [kd_smul_comm ellY (LaurentPolynomial.T (-1) : RBase), kd_smul_sub,
        ← kd_mul_smul, ← kd_mul_smul]
      have hterm : (ellY * (2 / 3 : ℂ) • ellX) •
          KaehlerDifferential.D RBase EllipticFamilyRing ellY =
          ellX ^ 3 • KaehlerDifferential.D RBase EllipticFamilyRing ellX := by
        calc (ellY * (2 / 3 : ℂ) • ellX) • KaehlerDifferential.D RBase EllipticFamilyRing ellY
            = ((2 / 3 : ℂ) • ellX) •
              (ellY • KaehlerDifferential.D RBase EllipticFamilyRing ellY) := by
              rw [mul_comm ellY, kd_mul_smul]
          _ = ((2 / 3 : ℂ) • ellX) •
              (((3 / 2 : ℂ) • ellX ^ 2) • KaehlerDifferential.D RBase EllipticFamilyRing ellX) := by
              rw [hDy_rel]
          _ = (((2 / 3 : ℂ) • ellX) * ((3 / 2 : ℂ) • ellX ^ 2)) •
              KaehlerDifferential.D RBase EllipticFamilyRing ellX := by rw [← kd_mul_smul]
          _ = ellX ^ 3 • KaehlerDifferential.D RBase EllipticFamilyRing ellX := by
              have hx : ((2 / 3 : ℂ) • ellX) * ((3 / 2 : ℂ) • ellX ^ 2) = ellX ^ 3 := by
                rw [smul_mul_smul_comm]
                have h23 : (2 / 3 : ℂ) * (3 / 2 : ℂ) = 1 := by norm_num
                rw [h23, one_smul]; ring
              rw [hx]
      rw [hterm, ← kd_sub_smul]
      have hsub : ellY * ellY - ellX ^ 3 =
          algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) := by
        linear_combination ellRel
      rw [hsub, algebraMap_smul, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, one_smul]
    · change kaehlerPhi (KaehlerDifferential.D RBase EllipticFamilyRing ellY) • omega1 =
        KaehlerDifferential.D RBase EllipticFamilyRing ellY
      rw [kaehlerPhi_D]
      change D0 ellY • omega1 = KaehlerDifferential.D RBase EllipticFamilyRing ellY
      rw [D0_ellY]
      dsimp [omega1]
      rw [kd_smul_comm ((3 / 2 : ℂ) • ellX ^ 2) (LaurentPolynomial.T (-1) : RBase),
        kd_smul_sub, ← kd_mul_smul, ← kd_mul_smul]
      have hterm1 : (((3 / 2 : ℂ) • ellX ^ 2) * ellY) •
          KaehlerDifferential.D RBase EllipticFamilyRing ellX =
          (ellY * ellY) • KaehlerDifferential.D RBase EllipticFamilyRing ellY := by
        calc (((3 / 2 : ℂ) • ellX ^ 2) * ellY) •
              KaehlerDifferential.D RBase EllipticFamilyRing ellX
            = ellY • (((3 / 2 : ℂ) • ellX ^ 2) •
              KaehlerDifferential.D RBase EllipticFamilyRing ellX) := by
              rw [mul_comm _ ellY, kd_mul_smul]
          _ = ellY • (ellY • KaehlerDifferential.D RBase EllipticFamilyRing ellY) := by
              rw [← hDy_rel]
          _ = (ellY * ellY) • KaehlerDifferential.D RBase EllipticFamilyRing ellY := by
              rw [← kd_mul_smul]
      have hterm2 : (((3 / 2 : ℂ) • ellX ^ 2) * ((2 / 3 : ℂ) • ellX)) = ellX ^ 3 := by
        rw [smul_mul_smul_comm]
        have h32 : (3 / 2 : ℂ) * (2 / 3 : ℂ) = 1 := by norm_num
        rw [h32, one_smul]; ring
      rw [hterm1, hterm2, ← kd_sub_smul]
      have hsub : ellY * ellY - ellX ^ 3 =
          algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) := by
        linear_combination ellRel
      rw [hsub, algebraMap_smul, smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, one_smul]

private lemma ell_rsmul_eq (r : RBase) (f : EllipticFamilyRing) :
    r • f = algebraMap RBase EllipticFamilyRing r * f := by
  apply ellEquiv.injective
  rw [map_smul, map_mul, AlgEquiv.commutes, Algebra.smul_def]

/-- `Ω^1_{A/R} ≃ₗ[R] A` with basis `omega1`. -/
private def kaehlerEquiv :
    KaehlerDifferential RBase EllipticFamilyRing ≃ₗ[RBase] EllipticFamilyRing := by
  let Φ : KaehlerDifferential RBase EllipticFamilyRing →ₗ[RBase] EllipticFamilyRing :=
    { toFun := fun η => kaehlerPhi η
      map_add' := kaehlerPhi_add
      map_smul' := fun r η => by
        simp only [RingHom.id_apply]
        rw [← algebraMap_smul EllipticFamilyRing r η, kaehlerPhi_smul, ← ell_rsmul_eq] }
  let Ψ : EllipticFamilyRing →ₗ[RBase] KaehlerDifferential RBase EllipticFamilyRing :=
    { toFun := fun f => f • omega1
      map_add' := fun f g => kd_add_smul f g omega1
      map_smul' := fun r f => by
        simp only [RingHom.id_apply]
        rw [ell_rsmul_eq, kd_mul_smul, algebraMap_smul] }
  have hLR : ∀ f : EllipticFamilyRing, Φ (Ψ f) = f := fun f => by
    change kaehlerPhi (f • omega1) = f
    rw [kaehlerPhi_smul, kaehlerPhi_omega1, mul_one]
  have hRL : ∀ η : KaehlerDifferential RBase EllipticFamilyRing, Ψ (Φ η) = η := by
    intro η
    have hmem : η ∈ Submodule.span EllipticFamilyRing
        (Set.range (KaehlerDifferential.D RBase EllipticFamilyRing)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, rfl⟩
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    change kaehlerPhi (c g • KaehlerDifferential.D RBase EllipticFamilyRing g) • omega1 = _
    rw [kaehlerPhi_smul, kd_mul_smul, kaehlerPhi_RL_D g]
  exact LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext hLR) (LinearMap.ext hRL)

private lemma kaehlerEquiv_D (f : EllipticFamilyRing) :
    kaehlerEquiv (KaehlerDifferential.D RBase EllipticFamilyRing f) = D0 f :=
  kaehlerPhi_D f

private lemma kaehlerEquiv_smul (a : EllipticFamilyRing)
    (η : KaehlerDifferential RBase EllipticFamilyRing) :
    kaehlerEquiv (a • η) = a * kaehlerEquiv η :=
  kaehlerPhi_smul a η

private lemma kaehlerEquiv_symm (f : EllipticFamilyRing) :
    kaehlerEquiv.symm f = f • omega1 := rfl

private lemma kaehlerEquiv_omega1 : kaehlerEquiv omega1 = 1 := kaehlerPhi_omega1

private lemma kaehlerEquiv_omega2 : kaehlerEquiv omega2 = ellX := by
  change kaehlerPhi (ellX • omega1) = ellX
  rw [kaehlerPhi_smul, kaehlerPhi_omega1, mul_one]

/-- Recursive cohomology reduction of `x^k` modulo `im(D0Even)`. -/
private def redCoeff : ℕ → RBase × RBase
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (0, 0)
  | k + 3 =>
    (-(((k + 1 : ℂ) / ((k + 1 : ℂ) + 3 / 2)) • (LaurentPolynomial.T 1 : RBase))) • redCoeff k

private def projPoly : Polynomial RBase →ₗ[RBase] (RBase × RBase) where
  toFun p := p.sum fun k r => r • redCoeff k
  map_add' p q := Polynomial.sum_add_index p q _ (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)
  map_smul' r p := by
    simp only [RingHom.id_apply]
    rw [Polynomial.smul_eq_C_mul]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [mul_add, Polynomial.sum_add_index _ _ (fun k s => s • redCoeff k)
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _),
        Polynomial.sum_add_index _ _ (fun k s => s • redCoeff k)
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _), smul_add, h₁, h₂]
    | monomial k s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, ← map_mul,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.sum_monomial_index _ (fun k s => s • redCoeff k) (zero_smul _ _),
        Polynomial.sum_monomial_index _ (fun k s => s • redCoeff k) (zero_smul _ _), smul_smul]

private lemma projPoly_monomial (k : ℕ) (r : RBase) :
    projPoly (Polynomial.monomial k r) = r • redCoeff k :=
  Polynomial.sum_monomial_index _ (fun k s => s • redCoeff k) (zero_smul _ _)

private lemma projPoly_D0Even (q : Polynomial RBase) : projPoly (D0Even q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    have hadd : D0Even (q₁ + q₂) = D0Even q₁ + D0Even q₂ := by
      dsimp [D0Even]; rw [map_add]; ring
    rw [hadd, map_add, h₁, h₂, add_zero]
  | monomial k r =>
    cases k with
    | zero =>
      dsimp [D0Even]
      rw [Polynomial.derivative_C, mul_zero, zero_add]
      have h2 : Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) * Polynomial.X ^ 2 *
          Polynomial.C r = Polynomial.monomial 2 (((3 / 2 : ℂ) • r)) := by
        rw [mul_right_comm, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]
        rfl
      rw [h2, projPoly_monomial, redCoeff]
      simp
    | succ m =>
      dsimp [D0Even, ellCubic]
      have hderiv : Polynomial.derivative (Polynomial.monomial (m + 1) r) =
          Polynomial.monomial m (((m + 1 : ℕ) : ℂ) • r) := by
        rw [Polynomial.derivative_monomial]
        congr 1
        rw [Algebra.smul_def, mul_comm]
        change ((m + 1 : ℕ) : RBase) * r = LaurentPolynomial.C ((m + 1 : ℕ) : ℂ) * r
        rw [map_natCast]
      rw [hderiv]
      have hterm1 : (Polynomial.X ^ 3 + Polynomial.C (LaurentPolynomial.T 1)) *
          Polynomial.monomial m (((m + 1 : ℕ) : ℂ) • r) +
          Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) * Polynomial.X ^ 2 *
            Polynomial.monomial (m + 1) r =
          Polynomial.monomial (m + 3) ((((m + 1 : ℂ) + 3 / 2) • r)) +
          Polynomial.monomial m (LaurentPolynomial.T 1 * (((m + 1 : ℂ)) • r)) := by
        simp only [← Polynomial.C_mul_X_pow_eq_monomial]
        have hC : Polynomial.C ((((m + 1 : ℂ) + 3 / 2) • r)) =
            Polynomial.C ((((m + 1 : ℕ) : ℂ) • r)) +
            Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) * Polynomial.C r := by
          rw [← map_mul, ← map_add]
          congr 1
          rw [Algebra.smul_def, Algebra.smul_def]
          change LaurentPolynomial.C ((m + 1 : ℂ) + 3 / 2) * r =
            LaurentPolynomial.C ((m + 1 : ℕ) : ℂ) * r + LaurentPolynomial.C (3 / 2 : ℂ) * r
          rw [← add_mul, ← map_add]
          congr 2; push_cast; ring
        rw [hC, add_mul, map_mul]
        have hcast : (((m + 1 : ℕ) : ℂ) • r) = ((m + 1 : ℂ) • r) := by push_cast; rfl
        rw [hcast]
        ring
      rw [hterm1, map_add, projPoly_monomial, projPoly_monomial, redCoeff]
      have hnz : ((m + 1 : ℂ) + 3 / 2) ≠ 0 := by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 + 3 / 2 := by positivity
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      rw [smul_smul]
      have hcoeff : (((m + 1 : ℂ) + 3 / 2) • r) *
          (-(((m + 1 : ℂ) / ((m + 1 : ℂ) + 3 / 2)) • (LaurentPolynomial.T 1 : RBase))) +
          LaurentPolynomial.T 1 * ((m + 1 : ℂ) • r) = 0 := by
        simp only [Algebra.smul_def]
        change (LaurentPolynomial.C ((m + 1 : ℂ) + 3 / 2) * r) *
            (-(LaurentPolynomial.C ((m + 1 : ℂ) / ((m + 1 : ℂ) + 3 / 2)) *
              LaurentPolynomial.T 1)) +
            LaurentPolynomial.T 1 * (LaurentPolynomial.C (m + 1 : ℂ) * r) = 0
        have hdiv : LaurentPolynomial.C ((m + 1 : ℂ) + 3 / 2) *
            LaurentPolynomial.C ((m + 1 : ℂ) / ((m + 1 : ℂ) + 3 / 2)) =
            LaurentPolynomial.C (m + 1 : ℂ) := by
          rw [← map_mul, mul_div_cancel₀ _ hnz]
        linear_combination -(r * LaurentPolynomial.T 1) * hdiv
      rw [← add_smul, hcoeff, zero_smul]

/-- Formal antiderivative on `RBase[x]`, right-inverse to `Polynomial.derivative`. -/
private def polyInt (q : Polynomial RBase) : Polynomial RBase :=
  q.sum fun k r => Polynomial.monomial (k + 1) (((k + 1 : ℂ)⁻¹) • r)

private lemma derivative_polyInt (q : Polynomial RBase) :
    Polynomial.derivative (polyInt q) = q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    have hadd : polyInt (q₁ + q₂) = polyInt q₁ + polyInt q₂ :=
      Polynomial.sum_add_index q₁ q₂ _ (fun _ => by simp) (fun _ _ _ => by rw [smul_add, map_add])
    rw [hadd, map_add, h₁, h₂]
  | monomial k r =>
    dsimp [polyInt]
    rw [Polynomial.sum_monomial_index _ (fun k r => Polynomial.monomial (k + 1) (((k + 1 : ℂ)⁻¹) • r))
      (by simp), Polynomial.derivative_monomial]
    congr 1
    rw [Algebra.smul_def, mul_comm]
    change (((k + 1 : ℕ) : RBase)) * (LaurentPolynomial.C ((k + 1 : ℂ)⁻¹) * r) = r
    have hnat : ((k + 1 : ℕ) : RBase) = LaurentPolynomial.C ((k + 1 : ℂ)) := by
      push_cast; simp
    have hnz : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [hnat, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hnz, map_one, one_mul]

private lemma exists_D0Even_sub_proj (p : Polynomial RBase) :
    ∃ b : Polynomial RBase,
      p - (Polynomial.C (projPoly p).1 + Polynomial.C (projPoly p).2 * Polynomial.X) =
        D0Even b := by
  suffices h : ∀ N : ℕ, ∀ p : Polynomial RBase, p.natDegree ≤ N →
      ∃ b : Polynomial RBase,
        p - (Polynomial.C (projPoly p).1 + Polynomial.C (projPoly p).2 * Polynomial.X) =
          D0Even b from h p.natDegree p le_rfl
  intro N
  induction N with
  | zero =>
    intro p hp
    have hp0 : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    rw [hp0, ← Polynomial.monomial_zero_left, projPoly_monomial, redCoeff]
    refine ⟨0, ?_⟩
    dsimp [D0Even]
    simp
  | succ n ih =>
    intro p hp
    by_cases hdeg : p.natDegree ≤ n
    · exact ih p hdeg
    · have hnd : p.natDegree = n + 1 := by omega
      cases n with
      | zero =>
        have hp1 : p = Polynomial.monomial 0 (p.coeff 0) + Polynomial.monomial 1 (p.coeff 1) := by
          apply Polynomial.ext
          intro j
          rw [Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
          by_cases hj0 : j = 0
          · subst hj0; simp
          · by_cases hj1 : j = 1
            · subst hj1; simp
            · have hgt : p.natDegree < j := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, if_neg (Ne.symm hj0),
                if_neg (Ne.symm hj1), add_zero]
        rw [hp1, map_add, projPoly_monomial, projPoly_monomial, redCoeff, redCoeff]
        refine ⟨0, ?_⟩
        dsimp [D0Even]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one]
        simp
      | succ m =>
        let c : RBase := p.coeff (m + 2)
        let α : ℂ := ((m : ℂ) + 3 / 2)⁻¹
        have hnz : (m : ℂ) + 3 / 2 ≠ 0 := by
          intro h0
          have := congrArg Complex.re h0
          simp at this
          linarith
        let b1 : Polynomial RBase := Polynomial.monomial m (α • c)
        let p' : Polynomial RBase := p - D0Even b1
        have hD0b1_coeff : ∀ j : ℕ, m + 2 ≤ j →
            (D0Even b1).coeff j = if j = m + 2 then c else 0 := by
          intro j hj
          have hb1_eq : D0Even b1 =
              Polynomial.monomial (m + 2) c +
              Polynomial.C (LaurentPolynomial.T 1) *
                Polynomial.monomial (m - 1) ((m : ℂ) • (α • c)) := by
            dsimp [D0Even, ellCubic, b1]
            cases m with
            | zero =>
              simp only [Polynomial.monomial_zero_left, Polynomial.derivative_C, mul_zero,
                zero_add, Nat.cast_zero, zero_smul, map_zero, add_zero]
              rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_right_comm, ← map_mul,
                Algebra.smul_def]
              congr 2
              change LaurentPolynomial.C (3 / 2 : ℂ) * (LaurentPolynomial.C α * c) = c
              rw [← mul_assoc, ← map_mul]
              have hmul : (3 / 2 : ℂ) * α = 1 := by
                dsimp [α]; rw [Nat.cast_zero, zero_add, mul_inv_cancel₀ (by norm_num)]
              rw [hmul, map_one, one_mul]
            | succ k =>
              rw [Polynomial.derivative_monomial]
              simp only [Nat.add_sub_cancel, ← Polynomial.C_mul_X_pow_eq_monomial]
              have hcast1 : α • c * ((k + 1 : ℕ) : RBase) = (((k + 1 : ℕ) : ℂ) • (α • c)) := by
                rw [mul_comm, Algebra.smul_def ((k + 1 : ℕ) : ℂ), map_natCast]
              rw [hcast1]
              have hC : Polynomial.C c =
                  Polynomial.C ((((k + 1 : ℕ) : ℂ) • (α • c))) +
                  Polynomial.C (LaurentPolynomial.C (3 / 2 : ℂ)) * Polynomial.C (α • c) := by
                rw [← map_mul, ← map_add]
                congr 1
                simp only [Algebra.smul_def]
                change c = LaurentPolynomial.C ((k + 1 : ℕ) : ℂ) * (LaurentPolynomial.C α * c) +
                  LaurentPolynomial.C (3 / 2 : ℂ) * (LaurentPolynomial.C α * c)
                have hsum : LaurentPolynomial.C ((k + 1 : ℕ) : ℂ) * LaurentPolynomial.C α +
                    LaurentPolynomial.C (3 / 2 : ℂ) * LaurentPolynomial.C α = 1 := by
                  rw [← add_mul, ← map_add, ← map_mul]
                  have h1 : (((k + 1 : ℕ) : ℂ) + 3 / 2) * α = 1 := by
                    dsimp [α]
                    exact mul_inv_cancel₀ hnz
                  rw [h1, map_one]
                linear_combination -c * hsum
              rw [hC, add_mul]
              ring
          rw [hb1_eq, Polynomial.coeff_add, Polynomial.coeff_monomial, Polynomial.coeff_C_mul,
            Polynomial.coeff_monomial]
          have hne : m - 1 ≠ j := by omega
          rw [if_neg hne, mul_zero, add_zero]
          by_cases hjeq : m + 2 = j
          · rw [if_pos hjeq, if_pos hjeq.symm]
          · rw [if_neg hjeq, if_neg (Ne.symm hjeq)]
        have hp'_deg : p'.natDegree ≤ m + 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          dsimp [p']
          rw [Polynomial.coeff_sub, hD0b1_coeff j (by omega)]
          by_cases hjeq : j = m + 2
          · subst hjeq; simp [c]
          · rw [if_neg hjeq, sub_zero]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        obtain ⟨b2, hb2⟩ := ih p' hp'_deg
        have hproj' : projPoly p' = projPoly p := by
          dsimp [p']
          rw [map_sub, projPoly_D0Even, sub_zero]
        rw [hproj'] at hb2
        refine ⟨b1 + b2, ?_⟩
        have hDadd : D0Even (b1 + b2) = D0Even b1 + D0Even b2 := by
          dsimp [D0Even]; rw [map_add]; ring
        rw [hDadd, ← hb2]
        dsimp [p']
        ring

private def projOmega : KaehlerDifferential RBase EllipticFamilyRing →ₗ[RBase] (RBase × RBase) where
  toFun η := projPoly (ellEquiv (kaehlerEquiv η)).even
  map_add' η₁ η₂ := by
    simp only [map_add]
    exact map_add projPoly _ _
  map_smul' r η := by
    simp only [RingHom.id_apply]
    rw [kaehlerEquiv.map_smul, map_smul]
    change projPoly (Polynomial.C r * (ellEquiv (kaehlerEquiv η)).even) = _
    rw [← Polynomial.smul_eq_C_mul, map_smul]

private lemma projOmega_D (f : EllipticFamilyRing) :
    projOmega (KaehlerDifferential.D RBase EllipticFamilyRing f) = 0 := by
  change projPoly (ellEquiv (kaehlerEquiv (KaehlerDifferential.D RBase EllipticFamilyRing f))).even = 0
  rw [kaehlerEquiv_D]
  have hD : ellEquiv (D0 f) = D0Model (ellEquiv f) := by
    change ellEquiv (ellEquiv.symm (D0Model (ellEquiv f))) = _
    exact AlgEquiv.apply_symm_apply _ _
  rw [hD]
  exact projPoly_D0Even (ellEquiv f).odd

private def h1ToProd : H1dR RBase EllipticFamilyRing →ₗ[RBase] (RBase × RBase) :=
  Submodule.liftQ _ projOmega (by
    rintro _ ⟨f, rfl⟩
    exact projOmega_D f)

private def prodToH1 : (RBase × RBase) →ₗ[RBase] H1dR RBase EllipticFamilyRing where
  toFun p := p.1 • omega1Class + p.2 • omega2Class
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' r p := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul]

private lemma h1ToProd_omega1 : h1ToProd omega1Class = (1, 0) := by
  change projPoly (ellEquiv (kaehlerEquiv omega1)).even = (1, 0)
  rw [kaehlerEquiv_omega1, map_one]
  change projPoly 1 = (1, 0)
  rw [← Polynomial.C_1, ← Polynomial.monomial_zero_left, projPoly_monomial, redCoeff, one_smul]

private lemma h1ToProd_omega2 : h1ToProd omega2Class = (0, 1) := by
  change projPoly (ellEquiv (kaehlerEquiv omega2)).even = (0, 1)
  rw [kaehlerEquiv_omega2, ellEquiv_ellX]
  change projPoly Polynomial.X = (0, 1)
  have hX : (Polynomial.X : Polynomial RBase) = Polynomial.monomial 1 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
  rw [hX, projPoly_monomial, redCoeff, one_smul]

private def h1EquivProd : H1dR RBase EllipticFamilyRing ≃ₗ[RBase] (RBase × RBase) :=
  LinearEquiv.ofLinearMap h1ToProd prodToH1
    (LinearMap.ext fun p => by
      rcases p with ⟨r₁, r₂⟩
      dsimp [prodToH1]
      rw [map_add, map_smul, map_smul, h1ToProd_omega1, h1ToProd_omega2]
      ext <;> simp)
    (LinearMap.ext fun α => by
      obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ α
      let m : EllModel := ellEquiv (kaehlerEquiv η)
      obtain ⟨b, hb⟩ := exists_D0Even_sub_proj m.even
      let g : EllipticFamilyRing := ellEquiv.symm ⟨polyInt m.odd, b⟩
      have hsub : η - ((projPoly m.even).1 • omega1 + (projPoly m.even).2 • omega2) =
          KaehlerDifferential.D RBase EllipticFamilyRing g := by
        apply kaehlerEquiv.injective
        apply ellEquiv.injective
        rw [map_sub, map_add, kaehlerEquiv_D]
        rw [kaehlerEquiv.map_smul, kaehlerEquiv.map_smul, kaehlerEquiv_omega1, kaehlerEquiv_omega2,
          map_sub, map_add, map_smul, map_smul, map_one, ellEquiv_ellX]
        have hDg : ellEquiv (D0 g) = D0Model ⟨polyInt m.odd, b⟩ := by
          change ellEquiv (ellEquiv.symm (D0Model (ellEquiv g))) = _
          rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        rw [hDg]
        refine EllModel.ext ?_ ?_
        · change m.even - (Polynomial.C (projPoly m.even).1 * 1 +
            Polynomial.C (projPoly m.even).2 * Polynomial.X) = D0Even b
          rw [mul_one]
          exact hb
        · change m.odd - (Polynomial.C (projPoly m.even).1 * 0 +
            Polynomial.C (projPoly m.even).2 * 0) = Polynomial.derivative (polyInt m.odd)
          rw [derivative_polyInt]
          simp
      change (projPoly m.even).1 • omega1Class + (projPoly m.even).2 • omega2Class =
        Submodule.Quotient.mk η
      symm
      rw [← sub_eq_zero]
      change Submodule.Quotient.mk (η - ((projPoly m.even).1 • omega1 +
        (projPoly m.even).2 • omega2)) = 0
      rw [hsub, Submodule.Quotient.mk_eq_zero]
      exact ⟨g, rfl⟩)

private def h1Basis : Module.Basis (Fin 2) RBase (H1dR RBase EllipticFamilyRing) :=
  Module.Basis.ofEquivFun (h1EquivProd.trans (LinearEquiv.finTwoArrow RBase RBase).symm)

private lemma h1Basis_zero : h1Basis 0 = omega1Class := by
  apply h1EquivProd.injective
  change h1ToProd (h1Basis 0) = h1ToProd omega1Class
  rw [h1ToProd_omega1]
  have hfn : (h1EquivProd.trans (LinearEquiv.finTwoArrow RBase RBase).symm) (h1Basis 0) =
      Pi.single 0 1 := by
    funext j
    have h1 := Module.Basis.ofEquivFun_repr_apply
      (h1EquivProd.trans (LinearEquiv.finTwoArrow RBase RBase).symm) (h1Basis 0) j
    rw [← h1]
    change (h1Basis.repr (h1Basis 0)) j = (Pi.single 0 (1 : RBase) : Fin 2 → RBase) j
    rw [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    simp [eq_comm]
  have h0 : (h1ToProd (h1Basis 0)).1 = 1 := by
    simpa [LinearEquiv.finTwoArrow, h1EquivProd] using congrFun hfn 0
  have h1 : (h1ToProd (h1Basis 0)).2 = 0 := by
    simpa [LinearEquiv.finTwoArrow, h1EquivProd] using congrFun hfn 1
  exact Prod.ext h0 h1

private lemma h1Basis_one : h1Basis 1 = omega2Class := by
  apply h1EquivProd.injective
  change h1ToProd (h1Basis 1) = h1ToProd omega2Class
  rw [h1ToProd_omega2]
  have hfn : (h1EquivProd.trans (LinearEquiv.finTwoArrow RBase RBase).symm) (h1Basis 1) =
      Pi.single 1 1 := by
    funext j
    have h1 := Module.Basis.ofEquivFun_repr_apply
      (h1EquivProd.trans (LinearEquiv.finTwoArrow RBase RBase).symm) (h1Basis 1) j
    rw [← h1]
    change (h1Basis.repr (h1Basis 1)) j = (Pi.single 1 (1 : RBase) : Fin 2 → RBase) j
    rw [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    simp [eq_comm]
  have h0 : (h1ToProd (h1Basis 1)).1 = 0 := by
    simpa [LinearEquiv.finTwoArrow, h1EquivProd] using congrFun hfn 0
  have h1 : (h1ToProd (h1Basis 1)).2 = 1 := by
    simpa [LinearEquiv.finTwoArrow, h1EquivProd] using congrFun hfn 1
  exact Prod.ext h0 h1

private def VpolyFun (p : Polynomial RBase) : Polynomial RBase :=
  p.sum fun k r => Polynomial.monomial k (eulerDeriv r + ((k : ℂ) / 3) • r)

private lemma VpolyFun_add (p q : Polynomial RBase) :
    VpolyFun (p + q) = VpolyFun p + VpolyFun q := by
  dsimp [VpolyFun]
  refine Polynomial.sum_add_index p q _ (fun _ => by simp) (fun k r₁ r₂ => ?_)
  rw [eulerDeriv.map_add, smul_add, add_add_add_comm, map_add]

private lemma VpolyFun_mono (k : ℕ) (r : RBase) :
    VpolyFun (Polynomial.monomial k r) =
      Polynomial.monomial k (eulerDeriv r + ((k : ℂ) / 3) • r) :=
  Polynomial.sum_monomial_index r
    (fun k r => Polynomial.monomial k (eulerDeriv r + ((k : ℂ) / 3) • r)) (by simp)

private lemma VpolyFun_zero : VpolyFun 0 = 0 := by simp [VpolyFun]

private lemma VpolyFun_one : VpolyFun 1 = 0 := by
  rw [← Polynomial.C_1, ← Polynomial.monomial_zero_left, VpolyFun_mono,
    Derivation.map_one_eq_zero]
  simp

private lemma VpolyFun_smul (c : ℂ) (p : Polynomial RBase) :
    VpolyFun (c • p) = c • VpolyFun p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [smul_add, VpolyFun_add, h₁, h₂, VpolyFun_add, smul_add]
  | monomial k r =>
    rw [Polynomial.smul_monomial, VpolyFun_mono, VpolyFun_mono, Polynomial.smul_monomial,
      eulerDeriv.map_smul, smul_add, smul_comm c ((k : ℂ) / 3)]

private lemma VpolyFun_mul (p q : Polynomial RBase) :
    VpolyFun (p * q) = p * VpolyFun q + q * VpolyFun p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [add_mul, VpolyFun_add, h₁, h₂, VpolyFun_add]; ring
  | monomial k r =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [mul_add, VpolyFun_add, h₁, h₂, VpolyFun_add]; ring
    | monomial l s =>
      rw [Polynomial.monomial_mul_monomial, VpolyFun_mono, VpolyFun_mono, VpolyFun_mono,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial,
        add_comm l k, ← map_add]
      congr 1
      rw [eulerDeriv.leibniz, smul_eq_mul, smul_eq_mul]
      simp only [Algebra.smul_def]
      change r * eulerDeriv s + s * eulerDeriv r +
          LaurentPolynomial.C (((k + l : ℕ) : ℂ) / 3) * (r * s) =
        r * (eulerDeriv s + LaurentPolynomial.C ((l : ℂ) / 3) * s) +
        s * (eulerDeriv r + LaurentPolynomial.C ((k : ℂ) / 3) * r)
      have hC : LaurentPolynomial.C (((k + l : ℕ) : ℂ) / 3) =
          LaurentPolynomial.C ((l : ℂ) / 3) + LaurentPolynomial.C ((k : ℂ) / 3) := by
        rw [← map_add]; congr 1; push_cast; ring
      rw [hC]; ring

private lemma VpolyFun_cubic : VpolyFun ellCubic = ellCubic := by
  dsimp [ellCubic]
  have hX3 : (Polynomial.X ^ 3 : Polynomial RBase) = Polynomial.monomial 3 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
  have hCz : Polynomial.C (LaurentPolynomial.T 1 : RBase) =
      Polynomial.monomial 0 (LaurentPolynomial.T 1) := by
    rw [Polynomial.monomial_zero_left]
  rw [hX3, hCz, VpolyFun_add, VpolyFun_mono, VpolyFun_mono, Derivation.map_one_eq_zero, eulerDeriv_T 1]
  simp only [Nat.cast_ofNat, div_self (by norm_num : (3 : ℂ) ≠ 0), one_smul, zero_add,
    Nat.cast_zero, zero_div, zero_smul, add_zero, Int.cast_one]

private lemma poly_csmul (c : ℂ) (p : Polynomial RBase) :
    Polynomial.C (LaurentPolynomial.C c) * p = c • p := by
  rw [← Polynomial.smul_eq_C_mul, ← algebraMap_smul RBase c p]; rfl

private def V0Model : Derivation ℂ EllModel EllModel where
  toLinearMap :=
    { toFun := fun a => ⟨VpolyFun a.even, VpolyFun a.odd + (1 / 2 : ℂ) • a.odd⟩
      map_add' := fun a b => EllModel.ext
        (by change VpolyFun (a.even + b.even) = VpolyFun a.even + VpolyFun b.even
            exact VpolyFun_add _ _)
        (by change VpolyFun (a.odd + b.odd) + (1 / 2 : ℂ) • (a.odd + b.odd) =
              (VpolyFun a.odd + (1 / 2 : ℂ) • a.odd) + (VpolyFun b.odd + (1 / 2 : ℂ) • b.odd)
            rw [VpolyFun_add, smul_add]; abel)
      map_smul' := fun c a => by
        refine EllModel.ext ?_ ?_
        · change VpolyFun (Polynomial.C (LaurentPolynomial.C c) * a.even) =
            Polynomial.C (LaurentPolynomial.C c) * VpolyFun a.even
          rw [poly_csmul, poly_csmul, VpolyFun_smul]
        · change VpolyFun (Polynomial.C (LaurentPolynomial.C c) * a.odd) +
              (1 / 2 : ℂ) • (Polynomial.C (LaurentPolynomial.C c) * a.odd) =
            Polynomial.C (LaurentPolynomial.C c) * (VpolyFun a.odd + (1 / 2 : ℂ) • a.odd)
          rw [poly_csmul, poly_csmul, VpolyFun_smul, smul_add,
            smul_comm c (1 / 2 : ℂ)] }
  map_one_eq_zero' := EllModel.ext
    (by change VpolyFun 1 = 0; exact VpolyFun_one)
    (by change VpolyFun 0 + (1 / 2 : ℂ) • (0 : Polynomial RBase) = 0
        rw [VpolyFun_zero, smul_zero, add_zero])
  leibniz' := fun a b => by
    refine EllModel.ext ?_ ?_
    · change VpolyFun (a.even * b.even + ellCubic * a.odd * b.odd) =
        (a.even * VpolyFun b.even + ellCubic * a.odd * (VpolyFun b.odd + (1 / 2 : ℂ) • b.odd)) +
        (b.even * VpolyFun a.even + ellCubic * b.odd * (VpolyFun a.odd + (1 / 2 : ℂ) • a.odd))
      rw [VpolyFun_add, VpolyFun_mul, VpolyFun_mul, VpolyFun_mul, VpolyFun_cubic,
        ← poly_csmul (1 / 2 : ℂ) b.odd, ← poly_csmul (1 / 2 : ℂ) a.odd]
      have h2 : Polynomial.C (LaurentPolynomial.C (1 / 2 : ℂ)) +
          Polynomial.C (LaurentPolynomial.C (1 / 2 : ℂ)) = (1 : Polynomial RBase) := by
        rw [← map_add, ← map_add]
        have : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by norm_num
        rw [this, map_one, map_one]
      linear_combination -(ellCubic * a.odd * b.odd) * h2
    · change VpolyFun (a.even * b.odd + a.odd * b.even) +
          (1 / 2 : ℂ) • (a.even * b.odd + a.odd * b.even) =
        (a.even * (VpolyFun b.odd + (1 / 2 : ℂ) • b.odd) + a.odd * VpolyFun b.even) +
        (b.even * (VpolyFun a.odd + (1 / 2 : ℂ) • a.odd) + b.odd * VpolyFun a.even)
      rw [VpolyFun_add, VpolyFun_mul, VpolyFun_mul, ← poly_csmul (1 / 2 : ℂ),
        ← poly_csmul (1 / 2 : ℂ), ← poly_csmul (1 / 2 : ℂ)]
      ring

private def V0 : Derivation ℂ EllipticFamilyRing EllipticFamilyRing where
  toLinearMap :=
    { toFun := fun f => ellEquiv.symm (V0Model (ellEquiv f))
      map_add' := fun f g => by simp [map_add]
      map_smul' := fun c f => by
        have hec : ∀ x : EllipticFamilyRing, ellEquiv (c • x) = c • ellEquiv x := fun x => by
          rw [← algebraMap_smul RBase c x, map_smul, algebraMap_smul]
        have hecs : ∀ y : EllModel, ellEquiv.symm (c • y) = c • ellEquiv.symm y := fun y => by
          rw [← algebraMap_smul RBase c y, map_smul, algebraMap_smul]
        simp only [RingHom.id_apply, hec, V0Model.map_smul, hecs] }
  map_one_eq_zero' := by simp
  leibniz' := fun f g => by
    change ellEquiv.symm (V0Model (ellEquiv (f * g))) =
      f * ellEquiv.symm (V0Model (ellEquiv g)) + g * ellEquiv.symm (V0Model (ellEquiv f))
    rw [map_mul, V0Model.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply]

private lemma V0_lifts (r : RBase) :
    V0 (algebraMap RBase EllipticFamilyRing r) =
      algebraMap RBase EllipticFamilyRing (eulerDeriv r) := by
  change ellEquiv.symm (V0Model (ellEquiv (algebraMap RBase EllipticFamilyRing r))) = _
  rw [AlgEquiv.commutes]
  apply ellEquiv.injective
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
  refine EllModel.ext ?_ ?_
  · change VpolyFun (Polynomial.C r) = Polynomial.C (eulerDeriv r)
    rw [← Polynomial.monomial_zero_left, VpolyFun_mono, Polynomial.monomial_zero_left]
    simp
  · change VpolyFun 0 + (1 / 2 : ℂ) • (0 : Polynomial RBase) = 0
    rw [VpolyFun_zero, smul_zero, add_zero]

private lemma V0_ellX : V0 ellX = (1 / 3 : ℂ) • ellX := by
  change ellEquiv.symm (V0Model (ellEquiv ellX)) = (1 / 3 : ℂ) • ellX
  rw [ellEquiv_ellX]
  apply ellEquiv.injective
  rw [AlgEquiv.apply_symm_apply]
  have hec : ellEquiv ((1 / 3 : ℂ) • ellX) = (1 / 3 : ℂ) • ellEquiv ellX := by
    rw [← algebraMap_smul RBase (1 / 3 : ℂ) ellX, map_smul, algebraMap_smul]
  rw [hec, ellEquiv_ellX]
  refine EllModel.ext ?_ ?_
  · change VpolyFun Polynomial.X = Polynomial.C (LaurentPolynomial.C (1 / 3 : ℂ)) * Polynomial.X
    have hX : (Polynomial.X : Polynomial RBase) = Polynomial.monomial 1 1 := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
    rw [hX, VpolyFun_mono, Derivation.map_one_eq_zero, zero_add, Nat.cast_one,
      ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, Algebra.smul_def, mul_one]
    rfl
  · change VpolyFun 0 + (1 / 2 : ℂ) • (0 : Polynomial RBase) =
      Polynomial.C (LaurentPolynomial.C (1 / 3 : ℂ)) * 0
    rw [VpolyFun_zero, smul_zero, add_zero, mul_zero]

private lemma V0_ellY : V0 ellY = (1 / 2 : ℂ) • ellY := by
  change ellEquiv.symm (V0Model (ellEquiv ellY)) = (1 / 2 : ℂ) • ellY
  rw [ellEquiv_ellY]
  apply ellEquiv.injective
  rw [AlgEquiv.apply_symm_apply]
  have hec : ellEquiv ((1 / 2 : ℂ) • ellY) = (1 / 2 : ℂ) • ellEquiv ellY := by
    rw [← algebraMap_smul RBase (1 / 2 : ℂ) ellY, map_smul, algebraMap_smul]
  rw [hec, ellEquiv_ellY]
  refine EllModel.ext ?_ ?_
  · change VpolyFun 0 = Polynomial.C (LaurentPolynomial.C (1 / 2 : ℂ)) * 0
    rw [VpolyFun_zero, mul_zero]
  · change VpolyFun 1 + (1 / 2 : ℂ) • (1 : Polynomial RBase) =
      Polynomial.C (LaurentPolynomial.C (1 / 2 : ℂ)) * 1
    rw [VpolyFun_one, zero_add, poly_csmul]

private lemma comm_V0_D0 (f : EllipticFamilyRing) :
    V0 (D0 f) - D0 (V0 f) = (1 / 6 : ℂ) • D0 f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  induction p using MvPolynomial.induction_on with
  | C r =>
    change V0 (D0 (algebraMap RBase EllipticFamilyRing r)) -
      D0 (V0 (algebraMap RBase EllipticFamilyRing r)) =
      (1 / 6 : ℂ) • D0 (algebraMap RBase EllipticFamilyRing r)
    rw [Derivation.map_algebraMap, V0_lifts, Derivation.map_algebraMap, map_zero, sub_self,
      smul_zero]
  | add p q hp hq =>
    simp only [map_add, smul_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    let qmk : MvPolynomial (Fin 2) RBase →+* EllipticFamilyRing :=
      Ideal.Quotient.mk (Ideal.span
        {(MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
          MvPolynomial.C (LaurentPolynomial.T 1) : MvPolynomial (Fin 2) RBase)})
    have hmk : qmk (p * MvPolynomial.X i) = qmk p * qmk (MvPolynomial.X i) := map_mul qmk _ _
    change V0 (D0 (qmk (p * MvPolynomial.X i))) - D0 (V0 (qmk (p * MvPolynomial.X i))) =
      (1 / 6 : ℂ) • D0 (qmk (p * MvPolynomial.X i))
    rw [hmk]
    have hgen : V0 (D0 (qmk (MvPolynomial.X i))) -
        D0 (V0 (qmk (MvPolynomial.X i))) =
        (1 / 6 : ℂ) • D0 (qmk (MvPolynomial.X i)) := by
      have hi : i = 0 ∨ i = 1 := by
        rcases i with ⟨v, hv⟩
        interval_cases v
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi with rfl | rfl
      · change V0 (D0 ellX) - D0 (V0 ellX) = (1 / 6 : ℂ) • D0 ellX
        rw [D0_ellX, V0_ellX, V0_ellY]
        have hDsmul : D0 ((1 / 3 : ℂ) • ellX) = (1 / 3 : ℂ) • D0 ellX := by
          rw [← algebraMap_smul RBase (1 / 3 : ℂ) ellX, D0.map_smul, algebraMap_smul]
        rw [hDsmul, D0_ellX, ← sub_smul]
        congr 1; norm_num
      · change V0 (D0 ellY) - D0 (V0 ellY) = (1 / 6 : ℂ) • D0 ellY
        rw [D0_ellY, V0_ellY]
        have hDsmul : D0 ((1 / 2 : ℂ) • ellY) = (1 / 2 : ℂ) • D0 ellY := by
          rw [← algebraMap_smul RBase (1 / 2 : ℂ) ellY, D0.map_smul, algebraMap_smul]
        have hVX2 : V0 (ellX ^ 2) = (2 / 3 : ℂ) • ellX ^ 2 := by
          rw [pow_two ellX, V0.leibniz, V0_ellX, smul_eq_mul,
            ← mul_add, ← add_smul, mul_smul_comm]
          congr 1; norm_num
        rw [hDsmul, D0_ellY, V0.map_smul, hVX2, smul_smul, smul_smul, smul_smul, ← sub_smul]
        congr 1; norm_num
    set a := qmk p
    set x := qmk (MvPolynomial.X i)
    rw [D0.leibniz, V0.leibniz, map_add, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, V0.leibniz, V0.leibniz, D0.leibniz, D0.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_add]
    have h1 : a * (V0 (D0 x) - D0 (V0 x)) = a * ((1 / 6 : ℂ) • D0 x) := congrArg (a * ·) hgen
    have h2 : x * (V0 (D0 a) - D0 (V0 a)) = x * ((1 / 6 : ℂ) • D0 a) := congrArg (x * ·) hp
    rw [mul_smul_comm] at h1 h2
    linear_combination h1 + h2

private def L0 : KaehlerDifferential RBase EllipticFamilyRing →ₗ[ℂ]
    KaehlerDifferential RBase EllipticFamilyRing where
  toFun η := (V0 (kaehlerEquiv η) - (1 / 6 : ℂ) • kaehlerEquiv η) • omega1
  map_add' η₁ η₂ := by
    simp only [map_add, smul_add, add_sub_add_comm, kd_add_smul]
  map_smul' c η := by
    simp only [RingHom.id_apply]
    have hkc : kaehlerEquiv (c • η) = c • kaehlerEquiv η := by
      rw [← algebraMap_smul RBase c η, kaehlerEquiv.map_smul, algebraMap_smul]
    rw [hkc, V0.map_smul, smul_comm (1 / 6 : ℂ) c, ← smul_sub, smul_assoc]

private lemma L0_prop (f g : EllipticFamilyRing) :
    L0 (f • KaehlerDifferential.D RBase EllipticFamilyRing g) =
      V0 f • KaehlerDifferential.D RBase EllipticFamilyRing g +
      f • KaehlerDifferential.D RBase EllipticFamilyRing (V0 g) := by
  change (V0 (kaehlerEquiv (f • KaehlerDifferential.D RBase EllipticFamilyRing g)) -
    (1 / 6 : ℂ) • kaehlerEquiv (f • KaehlerDifferential.D RBase EllipticFamilyRing g)) • omega1 = _
  rw [kaehlerEquiv_smul, kaehlerEquiv_D, V0.leibniz, smul_eq_mul, smul_eq_mul]
  have hD1 : KaehlerDifferential.D RBase EllipticFamilyRing g = D0 g • omega1 := by
    rw [← kaehlerEquiv_symm, ← kaehlerEquiv_D, kaehlerEquiv.symm_apply_apply]
  have hD2 : KaehlerDifferential.D RBase EllipticFamilyRing (V0 g) = D0 (V0 g) • omega1 := by
    rw [← kaehlerEquiv_symm, ← kaehlerEquiv_D, kaehlerEquiv.symm_apply_apply]
  rw [hD1, hD2, ← kd_mul_smul, ← kd_mul_smul, ← kd_add_smul]
  congr 1
  have hfg := congrArg (f * ·) (comm_V0_D0 g)
  rw [mul_smul_comm] at hfg
  linear_combination hfg

private lemma L0_D (g : EllipticFamilyRing) :
    L0 (KaehlerDifferential.D RBase EllipticFamilyRing g) =
      KaehlerDifferential.D RBase EllipticFamilyRing (V0 g) := by
  have h1 := L0_prop 1 g
  rw [kd_one_smul, kd_one_smul, Derivation.map_one_eq_zero, kd_zero_smul, zero_add] at h1
  exact h1

private def gmAdd : H1dR RBase EllipticFamilyRing →+ H1dR RBase EllipticFamilyRing :=
  QuotientAddGroup.lift
    (LinearMap.range (KaehlerDifferential.D RBase EllipticFamilyRing).toLinearMap).toAddSubgroup
    ((Submodule.mkQ (LinearMap.range (KaehlerDifferential.D RBase EllipticFamilyRing).toLinearMap)).toAddMonoidHom.comp
      L0.toAddMonoidHom)
    (by
      rintro _ ⟨g, rfl⟩
      change Submodule.Quotient.mk (L0 (KaehlerDifferential.D RBase EllipticFamilyRing g)) = 0
      rw [L0_D, Submodule.Quotient.mk_eq_zero]
      exact ⟨V0 g, rfl⟩)

private def gmMap : H1dR RBase EllipticFamilyRing →ₗ[ℂ] H1dR RBase EllipticFamilyRing where
  toFun := gmAdd
  map_add' := gmAdd.map_add
  map_smul' c x := by
    obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (L0 (c • η)) = c • Submodule.Quotient.mk (L0 η)
    rw [L0.map_smul, ← algebraMap_smul RBase c (L0 η),
      ← algebraMap_smul RBase c (Submodule.Quotient.mk (L0 η))]
    rfl

private lemma gmMap_mk (η : KaehlerDifferential RBase EllipticFamilyRing) :
    Submodule.Quotient.mk (L0 η) = gmMap (Submodule.Quotient.mk η) := rfl

private lemma gmMap_omega1 : gmMap omega1Class = (-(1 / 6 : ℂ)) • omega1Class := by
  change Submodule.Quotient.mk (L0 omega1) = _
  dsimp [L0]
  rw [kaehlerEquiv_omega1, Derivation.map_one_eq_zero, zero_sub]
  change Submodule.Quotient.mk (-((1 / 6 : ℂ) • (1 : EllipticFamilyRing)) • omega1) = _
  rw [kd_neg_smul, smul_assoc, kd_one_smul, Submodule.Quotient.mk_neg, neg_smul]
  rfl

private lemma gmMap_omega2 : gmMap omega2Class = (1 / 6 : ℂ) • omega2Class := by
  change Submodule.Quotient.mk (L0 omega2) = _
  dsimp [L0]
  rw [kaehlerEquiv_omega2, V0_ellX, ← sub_smul]
  have h13 : (1 / 3 : ℂ) - (1 / 6 : ℂ) = 1 / 6 := by norm_num
  rw [h13, smul_assoc]
  rfl

private lemma gmMap_leibniz (r : RBase) (α : H1dR RBase EllipticFamilyRing) :
    gmMap (r • α) = eulerDeriv r • α + r • gmMap α := by
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ α
  change Submodule.Quotient.mk (L0 (r • η)) =
    Submodule.Quotient.mk (eulerDeriv r • η + r • L0 η)
  congr 1
  dsimp [L0]
  have hkr : kaehlerEquiv (r • η) = algebraMap RBase EllipticFamilyRing r * kaehlerEquiv η := by
    rw [← algebraMap_smul EllipticFamilyRing r η, kaehlerEquiv_smul]
  rw [hkr, V0.leibniz, V0_lifts, smul_eq_mul, smul_eq_mul]
  have hη : η = kaehlerEquiv η • omega1 := by
    rw [← kaehlerEquiv_symm]; exact (kaehlerEquiv.symm_apply_apply η).symm
  conv_rhs => arg 1; rw [hη]
  rw [← algebraMap_smul EllipticFamilyRing (eulerDeriv r), ← algebraMap_smul EllipticFamilyRing r,
    ← kd_mul_smul, ← kd_mul_smul, ← kd_add_smul]
  congr 1
  rw [mul_sub, mul_smul_comm]
  ring

private def diffFun (V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing)
    (f : EllipticFamilyRing) : EllipticFamilyRing := V f - V0 f

private lemma diffFun_add (V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing)
    (a b : EllipticFamilyRing) :
    diffFun V (a + b) = diffFun V a + diffFun V b := by
  dsimp [diffFun]; rw [map_add, map_add]; abel

private lemma diffFun_smul (V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing)
    (hV : ∀ r : RBase, V (algebraMap RBase EllipticFamilyRing r) =
      algebraMap RBase EllipticFamilyRing (eulerDeriv r))
    (r : RBase) (a : EllipticFamilyRing) :
    diffFun V (algebraMap RBase EllipticFamilyRing r * a) =
      algebraMap RBase EllipticFamilyRing r * diffFun V a := by
  dsimp [diffFun]
  rw [V.leibniz, V0.leibniz, hV, V0_lifts]
  simp only [smul_eq_mul]
  ring

private lemma diffFun_one (V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing) :
    diffFun V 1 = 0 := by
  dsimp [diffFun]; rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, sub_self]

private lemma diffFun_leibniz (V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing)
    (a b : EllipticFamilyRing) :
    diffFun V (a * b) = a * diffFun V b + b * diffFun V a := by
  dsimp [diffFun]
  rw [V.leibniz, V0.leibniz]
  simp only [smul_eq_mul]
  ring

private lemma gmMap_canon (V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing)
    (hV : ∀ r : RBase, V (algebraMap RBase EllipticFamilyRing r) =
      algebraMap RBase EllipticFamilyRing (eulerDeriv r)) :
    ∃! L : KaehlerDifferential RBase EllipticFamilyRing →ₗ[ℂ]
        KaehlerDifferential RBase EllipticFamilyRing,
      (∀ f g : EllipticFamilyRing,
        L (f • KaehlerDifferential.D RBase EllipticFamilyRing g) =
          V f • KaehlerDifferential.D RBase EllipticFamilyRing g +
          f • KaehlerDifferential.D RBase EllipticFamilyRing (V g)) ∧
      (∀ η : KaehlerDifferential RBase EllipticFamilyRing,
        Submodule.Quotient.mk (L η) = gmMap (Submodule.Quotient.mk η)) := by
  let h : EllipticFamilyRing :=
    algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T (-1)) *
      (ellY * diffFun V ellX - ((2 / 3 : ℂ) • ellX) * diffFun V ellY)
  have hW_alg : ∀ r : RBase, diffFun V (algebraMap RBase EllipticFamilyRing r) = 0 := fun r => by
    dsimp [diffFun]; rw [hV r, V0_lifts r, sub_self]
  have hW_rel : ellY * diffFun V ellY = ((3 / 2 : ℂ) • ellX ^ 2) * diffFun V ellX := by
    have h0 : diffFun V (ellY ^ 2 - ellX ^ 3 -
        algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1)) = 0 := by
      rw [ellRel]; dsimp [diffFun]; rw [map_zero, map_zero, sub_self]
    have hsub : ∀ a b : EllipticFamilyRing, diffFun V (a - b) = diffFun V a - diffFun V b :=
      fun a b => by dsimp [diffFun]; rw [map_sub, map_sub]; abel
    have hY2 : diffFun V (ellY ^ 2) = (2 : ℂ) • (ellY * diffFun V ellY) := by
      rw [pow_two ellY, diffFun_leibniz V, ← two_smul ℂ]
    have hX3 : diffFun V (ellX ^ 3) = (3 : ℂ) • (ellX ^ 2 * diffFun V ellX) := by
      have h3 : ellX ^ 3 = ellX * (ellX * ellX) := by ring
      rw [h3, diffFun_leibniz V, diffFun_leibniz V]
      have h23 : (3 : ℂ) • (ellX ^ 2 * diffFun V ellX) =
          ellX ^ 2 * diffFun V ellX + ellX ^ 2 * diffFun V ellX + ellX ^ 2 * diffFun V ellX := by
        rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [h23]; ring
    rw [hsub, hsub, hY2, hX3, hW_alg, sub_zero] at h0
    have h2eq : (2 : ℂ) • (ellY * diffFun V ellY) = (3 : ℂ) • (ellX ^ 2 * diffFun V ellX) :=
      sub_eq_zero.mp h0
    have hhalf := congrArg (fun u => (2⁻¹ : ℂ) • u) h2eq
    simp only [smul_smul] at hhalf
    have h1 : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
    have h2 : (2⁻¹ : ℂ) * 3 = 3 / 2 := by norm_num
    rw [h1, one_smul, h2, ← smul_mul_assoc] at hhalf
    exact hhalf
  have hTinv : algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T (-1)) *
      algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
  have hW_X : diffFun V ellX = h * D0 ellX := by
    rw [D0_ellX]
    dsimp [h]
    have h23 : ((2 / 3 : ℂ) • ellX) * (ellY * diffFun V ellY) = ellX ^ 3 * diffFun V ellX := by
      rw [hW_rel, ← mul_assoc, smul_mul_smul_comm]
      have h1 : (2 / 3 : ℂ) * (3 / 2 : ℂ) = 1 := by norm_num
      rw [h1, one_smul]; ring
    have hsub : ellY * ellY - ellX ^ 3 =
        algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) := by
      linear_combination ellRel
    have hstep : (ellY * diffFun V ellX - ((2 / 3 : ℂ) • ellX) * diffFun V ellY) * ellY =
        algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) * diffFun V ellX := by
      calc (ellY * diffFun V ellX - ((2 / 3 : ℂ) • ellX) * diffFun V ellY) * ellY
          = ellY * ellY * diffFun V ellX - ((2 / 3 : ℂ) • ellX) * (ellY * diffFun V ellY) := by
            ring
        _ = (ellY * ellY - ellX ^ 3) * diffFun V ellX := by rw [h23]; ring
        _ = algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) * diffFun V ellX := by
            rw [hsub]
    rw [mul_assoc, hstep, ← mul_assoc, hTinv, one_mul]
  have hW_Y : diffFun V ellY = h * D0 ellY := by
    rw [D0_ellY]
    dsimp [h]
    have h32 : ((3 / 2 : ℂ) • ellX ^ 2) * ((2 / 3 : ℂ) • ellX) = ellX ^ 3 := by
      rw [smul_mul_smul_comm]
      have h1 : (3 / 2 : ℂ) * (2 / 3 : ℂ) = 1 := by norm_num
      rw [h1, one_smul]; ring
    have hsub : ellY * ellY - ellX ^ 3 =
        algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) := by
      linear_combination ellRel
    have hstep : (ellY * diffFun V ellX - ((2 / 3 : ℂ) • ellX) * diffFun V ellY) *
          ((3 / 2 : ℂ) • ellX ^ 2) =
        algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) * diffFun V ellY := by
      calc (ellY * diffFun V ellX - ((2 / 3 : ℂ) • ellX) * diffFun V ellY) *
              ((3 / 2 : ℂ) • ellX ^ 2)
          = ellY * (((3 / 2 : ℂ) • ellX ^ 2) * diffFun V ellX) -
              (((3 / 2 : ℂ) • ellX ^ 2) * ((2 / 3 : ℂ) • ellX)) * diffFun V ellY := by ring
        _ = ellY * (ellY * diffFun V ellY) - ellX ^ 3 * diffFun V ellY := by rw [← hW_rel, h32]
        _ = (ellY * ellY - ellX ^ 3) * diffFun V ellY := by ring
        _ = algebraMap RBase EllipticFamilyRing (LaurentPolynomial.T 1) * diffFun V ellY := by
            rw [hsub]
    rw [mul_assoc, hstep, ← mul_assoc, hTinv, one_mul]
  have hW_eq : ∀ f : EllipticFamilyRing, diffFun V f = h * D0 f := by
    intro f
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
    induction p using MvPolynomial.induction_on with
    | C r =>
      change diffFun V (algebraMap RBase EllipticFamilyRing r) =
        h * D0 (algebraMap RBase EllipticFamilyRing r)
      rw [hW_alg, Derivation.map_algebraMap, mul_zero]
    | add p q hp hq =>
      rw [map_add, diffFun_add, map_add, mul_add, hp, hq]
    | mul_X p i hp =>
      let qmk : MvPolynomial (Fin 2) RBase →+* EllipticFamilyRing :=
        Ideal.Quotient.mk (Ideal.span
          {(MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
            MvPolynomial.C (LaurentPolynomial.T 1) : MvPolynomial (Fin 2) RBase)})
      have hmk : qmk (p * MvPolynomial.X i) = qmk p * qmk (MvPolynomial.X i) := map_mul qmk _ _
      change diffFun V (qmk (p * MvPolynomial.X i)) = h * D0 (qmk (p * MvPolynomial.X i))
      have hgen : diffFun V (qmk (MvPolynomial.X i)) = h * D0 (qmk (MvPolynomial.X i)) := by
        have hi : i = 0 ∨ i = 1 := by
          rcases i with ⟨v, hv⟩
          interval_cases v
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hi with rfl | rfl
        · exact hW_X
        · exact hW_Y
      rw [hmk, diffFun_leibniz, D0.leibniz, smul_eq_mul, smul_eq_mul, hp, hgen]
      ring
  let LV : KaehlerDifferential RBase EllipticFamilyRing →ₗ[ℂ]
      KaehlerDifferential RBase EllipticFamilyRing :=
    { toFun := fun η =>
        L0 η + KaehlerDifferential.D RBase EllipticFamilyRing (kaehlerEquiv η * h)
      map_add' := fun η₁ η₂ => by
        simp only [map_add, add_mul]; abel
      map_smul' := fun c η => by
        simp only [RingHom.id_apply]
        have hkc : kaehlerEquiv (c • η) = c • kaehlerEquiv η := by
          rw [← algebraMap_smul RBase c η, kaehlerEquiv.map_smul, algebraMap_smul]
        have hDc : ∀ x : EllipticFamilyRing,
            KaehlerDifferential.D RBase EllipticFamilyRing (c • x) =
              c • KaehlerDifferential.D RBase EllipticFamilyRing x := fun x => by
          rw [← algebraMap_smul RBase c x, (KaehlerDifferential.D RBase EllipticFamilyRing).map_smul,
            algebraMap_smul]
        rw [L0.map_smul, hkc, smul_mul_assoc, hDc, smul_add] }
  have hLV_prop : ∀ f g : EllipticFamilyRing,
      LV (f • KaehlerDifferential.D RBase EllipticFamilyRing g) =
        V f • KaehlerDifferential.D RBase EllipticFamilyRing g +
        f • KaehlerDifferential.D RBase EllipticFamilyRing (V g) := by
    intro f g
    change L0 (f • KaehlerDifferential.D RBase EllipticFamilyRing g) +
      KaehlerDifferential.D RBase EllipticFamilyRing
        (kaehlerEquiv (f • KaehlerDifferential.D RBase EllipticFamilyRing g) * h) = _
    rw [L0_prop, kaehlerEquiv_smul, kaehlerEquiv_D]
    have hD_eq : ∀ u : EllipticFamilyRing,
        KaehlerDifferential.D RBase EllipticFamilyRing u = D0 u • omega1 := fun u => by
      rw [← kaehlerEquiv_symm, ← kaehlerEquiv_D, kaehlerEquiv.symm_apply_apply]
    rw [hD_eq (f * D0 g * h), hD_eq g, hD_eq (V0 g), hD_eq (V g),
      ← kd_mul_smul, ← kd_mul_smul, ← kd_mul_smul, ← kd_mul_smul,
      ← kd_add_smul, ← kd_add_smul, ← kd_add_smul]
    congr 1
    have hVg : V g = V0 g + diffFun V g := by dsimp [diffFun]; ring
    have hVf : V f = V0 f + diffFun V f := by dsimp [diffFun]; ring
    rw [hVg, hVf, map_add, hW_eq f, hW_eq g]
    rw [D0.leibniz (f * D0 g) h, D0.leibniz f (D0 g), D0.leibniz h (D0 g)]
    simp only [smul_eq_mul]
    ring
  refine ⟨LV, ⟨hLV_prop, ?_⟩, ?_⟩
  · intro η
    change Submodule.Quotient.mk (L0 η +
      KaehlerDifferential.D RBase EllipticFamilyRing (kaehlerEquiv η * h)) =
      gmMap (Submodule.Quotient.mk η)
    rw [Submodule.Quotient.mk_add, gmMap_mk]
    have h0 : (Submodule.Quotient.mk (KaehlerDifferential.D RBase EllipticFamilyRing
        (kaehlerEquiv η * h)) : H1dR RBase EllipticFamilyRing) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨kaehlerEquiv η * h, rfl⟩
    rw [h0, add_zero]
  · intro L' ⟨hL', _⟩
    apply LinearMap.ext
    intro η
    have hmem : η ∈ Submodule.span EllipticFamilyRing
        (Set.range (KaehlerDifferential.D RBase EllipticFamilyRing)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, rfl⟩
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hL' (c g) g, hLV_prop (c g) g]

private lemma gmMap_shifted_eta (m : ℤ) :
    gmMap ((LaurentPolynomial.T m : RBase) • (omega1Class + omega2Class)) =
      ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) - 1 / 6)) • omega1Class +
      ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) + 1 / 6)) • omega2Class := by
  have heTm : eulerDeriv (LaurentPolynomial.T m : RBase) =
      (m : ℂ) • (LaurentPolynomial.T m : RBase) := eulerDeriv_T m
  have hc1 : ∀ (c : ℂ) (r : RBase) (α : H1dR RBase EllipticFamilyRing),
      (c • r) • α = (r * LaurentPolynomial.C c) • α := fun c r α => by
    rw [Algebra.smul_def, mul_comm]; rfl
  have hc2 : ∀ (c : ℂ) (r : RBase) (α : H1dR RBase EllipticFamilyRing),
      r • (c • α) = (r * LaurentPolynomial.C c) • α := fun c r α => by
    rw [← algebraMap_smul RBase c α, smul_smul]; rfl
  rw [gmMap_leibniz, heTm, map_add, gmMap_omega1, gmMap_omega2, smul_add, smul_add]
  rw [hc1, hc1, hc2, hc2]
  have hadd1 : (LaurentPolynomial.T m * LaurentPolynomial.C (m : ℂ)) • omega1Class +
      (LaurentPolynomial.T m * LaurentPolynomial.C (-(1 / 6 : ℂ))) • omega1Class =
      (LaurentPolynomial.T m * LaurentPolynomial.C ((m : ℂ) - 1 / 6)) • omega1Class := by
    rw [← add_smul, ← mul_add, ← map_add]
    have hm : (m : ℂ) + -(1 / 6 : ℂ) = (m : ℂ) - 1 / 6 := by ring
    rw [hm]
  have hadd2 : (LaurentPolynomial.T m * LaurentPolynomial.C (m : ℂ)) • omega2Class +
      (LaurentPolynomial.T m * LaurentPolynomial.C (1 / 6 : ℂ)) • omega2Class =
      (LaurentPolynomial.T m * LaurentPolynomial.C ((m : ℂ) + 1 / 6)) • omega2Class := by
    rw [← add_smul, ← mul_add, ← map_add]
  calc (LaurentPolynomial.T m * LaurentPolynomial.C (m : ℂ)) • omega1Class +
        (LaurentPolynomial.T m * LaurentPolynomial.C (m : ℂ)) • omega2Class +
        ((LaurentPolynomial.T m * LaurentPolynomial.C (-(1 / 6 : ℂ))) • omega1Class +
          (LaurentPolynomial.T m * LaurentPolynomial.C (1 / 6 : ℂ)) • omega2Class)
      = ((LaurentPolynomial.T m * LaurentPolynomial.C (m : ℂ)) • omega1Class +
          (LaurentPolynomial.T m * LaurentPolynomial.C (-(1 / 6 : ℂ))) • omega1Class) +
        ((LaurentPolynomial.T m * LaurentPolynomial.C (m : ℂ)) • omega2Class +
          (LaurentPolynomial.T m * LaurentPolynomial.C (1 / 6 : ℂ)) • omega2Class) := by abel
    _ = _ := by rw [hadd1, hadd2]

private lemma part2b_shifted_basis (m : ℤ) :
    let η := (LaurentPolynomial.T m : RBase) • (omega1Class + omega2Class)
    ∃ bm : Module.Basis (Fin 2) RBase (H1dR RBase EllipticFamilyRing),
      bm 0 = η ∧ bm 1 = gmMap η := by
  intro η
  have hgm_eta := gmMap_shifted_eta m
  let fwdM : (RBase × RBase) →ₗ[RBase] (RBase × RBase) :=
    { toFun := fun p =>
        (LaurentPolynomial.T m * (p.1 + p.2 * LaurentPolynomial.C ((m : ℂ) - 1 / 6)),
         LaurentPolynomial.T m * (p.1 + p.2 * LaurentPolynomial.C ((m : ℂ) + 1 / 6)))
      map_add' := fun p q => Prod.ext (by dsimp; ring) (by dsimp; ring)
      map_smul' := fun r p => Prod.ext (by dsimp; ring) (by dsimp; ring) }
  let bwdM : (RBase × RBase) →ₗ[RBase] (RBase × RBase) :=
    { toFun := fun q =>
        (LaurentPolynomial.T (-m) * LaurentPolynomial.C (3 : ℂ) *
          (LaurentPolynomial.C ((m : ℂ) + 1 / 6) * q.1 -
           LaurentPolynomial.C ((m : ℂ) - 1 / 6) * q.2),
         LaurentPolynomial.T (-m) * LaurentPolynomial.C (3 : ℂ) * (q.2 - q.1))
      map_add' := fun p q => Prod.ext (by dsimp; ring) (by dsimp; ring)
      map_smul' := fun r p => Prod.ext (by dsimp; ring) (by dsimp; ring) }
  have hTm : (LaurentPolynomial.T (-m) : RBase) * LaurentPolynomial.T m = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have hC3 : (LaurentPolynomial.C (3 : ℂ) : RBase) *
      (LaurentPolynomial.C ((m : ℂ) + 1 / 6) - LaurentPolynomial.C ((m : ℂ) - 1 / 6)) = 1 := by
    rw [← map_sub, ← map_mul]
    have : (3 : ℂ) * (((m : ℂ) + 1 / 6) - ((m : ℂ) - 1 / 6)) = 1 := by ring
    rw [this, map_one]
  have hLRM : ∀ q : RBase × RBase, fwdM (bwdM q) = q := by
    rintro ⟨q₁, q₂⟩
    refine Prod.ext ?_ ?_ <;> dsimp [fwdM, bwdM]
    · linear_combination q₁ * hTm + q₁ * (LaurentPolynomial.T (-m) * LaurentPolynomial.T m) * hC3
    · linear_combination q₂ * hTm + q₂ * (LaurentPolynomial.T (-m) * LaurentPolynomial.T m) * hC3
  have hRLM : ∀ p : RBase × RBase, bwdM (fwdM p) = p := by
    rintro ⟨p₁, p₂⟩
    refine Prod.ext ?_ ?_ <;> dsimp [fwdM, bwdM]
    · linear_combination p₁ * hTm + p₁ * (LaurentPolynomial.T (-m) * LaurentPolynomial.T m) * hC3
    · linear_combination p₂ * hTm + p₂ * (LaurentPolynomial.T (-m) * LaurentPolynomial.T m) * hC3
  let eM : (RBase × RBase) ≃ₗ[RBase] (RBase × RBase) :=
    LinearEquiv.ofLinearMap fwdM bwdM (LinearMap.ext hLRM) (LinearMap.ext hRLM)
  let eH : H1dR RBase EllipticFamilyRing ≃ₗ[RBase] H1dR RBase EllipticFamilyRing :=
    h1EquivProd.trans (eM.trans h1EquivProd.symm)
  refine ⟨h1Basis.map eH, ?_, ?_⟩
  · rw [Module.Basis.map_apply, h1Basis_zero]
    apply h1EquivProd.injective
    simp only [eH, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change fwdM (h1ToProd omega1Class) = h1ToProd η
    rw [h1ToProd_omega1]
    dsimp [η, fwdM]
    rw [h1ToProd.map_smul, h1ToProd.map_add, h1ToProd_omega1, h1ToProd_omega2]
    exact Prod.ext (by simp) (by simp)
  · rw [Module.Basis.map_apply, h1Basis_one]
    apply h1EquivProd.injective
    simp only [eH, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    change fwdM (h1ToProd omega2Class) = h1ToProd (gmMap η)
    rw [h1ToProd_omega2, hgm_eta, h1ToProd.map_add, h1ToProd.map_smul, h1ToProd.map_smul,
      h1ToProd_omega1, h1ToProd_omega2]
    exact Prod.ext (by dsimp [fwdM]; ring) (by dsimp [fwdM]; ring)

private lemma part2b_shifted_ode (m : ℤ) :
    let η := (LaurentPolynomial.T m : RBase) • (omega1Class + omega2Class)
    gmMap (gmMap η) - (2 * (m : ℂ)) • gmMap η + ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) • η = 0 := by
  intro η
  have hgm_eta := gmMap_shifted_eta m
  have heTm : eulerDeriv (LaurentPolynomial.T m : RBase) =
      (m : ℂ) • (LaurentPolynomial.T m : RBase) := eulerDeriv_T m
  have hc2 : ∀ (c : ℂ) (r : RBase) (α : H1dR RBase EllipticFamilyRing),
      r • (c • α) = (r * LaurentPolynomial.C c) • α := fun c r α => by
    rw [← algebraMap_smul RBase c α, smul_smul]; rfl
  have hc3 : ∀ (c : ℂ) (r : RBase) (α : H1dR RBase EllipticFamilyRing),
      c • (r • α) = (r * LaurentPolynomial.C c) • α := fun c r α => by
    rw [← algebraMap_smul RBase c (r • α), smul_smul, mul_comm]; rfl
  have heMul : ∀ c : ℂ,
      eulerDeriv ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C c) =
        (LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) * c) := fun c => by
    rw [eulerDeriv.leibniz, heTm]
    have heC : eulerDeriv (LaurentPolynomial.C c) = 0 := by
      change eulerDeriv (algebraMap ℂ RBase c) = 0
      exact Derivation.map_algebraMap eulerDeriv c
    rw [heC, smul_zero, zero_add, smul_eq_mul, Algebra.smul_def, map_mul]
    change LaurentPolynomial.C c * (LaurentPolynomial.C (m : ℂ) * LaurentPolynomial.T m) =
      LaurentPolynomial.T m * (LaurentPolynomial.C (m : ℂ) * LaurentPolynomial.C c)
    ring
  have hgm2 : gmMap (gmMap η) =
      ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C (((m : ℂ) - 1 / 6) ^ 2)) •
        omega1Class +
      ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C (((m : ℂ) + 1 / 6) ^ 2)) •
        omega2Class := by
    rw [hgm_eta, map_add, gmMap_leibniz, gmMap_leibniz, heMul, heMul, gmMap_omega1, gmMap_omega2]
    rw [hc2, hc2, ← add_smul, ← add_smul]
    have h1 : (LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) * ((m : ℂ) - 1 / 6)) +
        LaurentPolynomial.T m * LaurentPolynomial.C ((m : ℂ) - 1 / 6) *
          LaurentPolynomial.C (-(1 / 6 : ℂ)) =
        LaurentPolynomial.T m * LaurentPolynomial.C (((m : ℂ) - 1 / 6) ^ 2) := by
      rw [mul_assoc, ← map_mul, ← mul_add, ← map_add]
      have : (m : ℂ) * ((m : ℂ) - 1 / 6) + ((m : ℂ) - 1 / 6) * -(1 / 6 : ℂ) =
          ((m : ℂ) - 1 / 6) ^ 2 := by ring
      rw [this]
    have h2 : (LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) * ((m : ℂ) + 1 / 6)) +
        LaurentPolynomial.T m * LaurentPolynomial.C ((m : ℂ) + 1 / 6) *
          LaurentPolynomial.C (1 / 6 : ℂ) =
        LaurentPolynomial.T m * LaurentPolynomial.C (((m : ℂ) + 1 / 6) ^ 2) := by
      rw [mul_assoc, ← map_mul, ← mul_add, ← map_add]
      have : (m : ℂ) * ((m : ℂ) + 1 / 6) + ((m : ℂ) + 1 / 6) * (1 / 6 : ℂ) =
          ((m : ℂ) + 1 / 6) ^ 2 := by ring
      rw [this]
    rw [h1, h2]
  have ht2 : (2 * (m : ℂ)) • gmMap η =
      ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) - 1 / 6) *
        LaurentPolynomial.C (2 * (m : ℂ))) • omega1Class +
      ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) + 1 / 6) *
        LaurentPolynomial.C (2 * (m : ℂ))) • omega2Class := by
    rw [hgm_eta, smul_add, hc3, hc3]
  have ht3 : ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) • η =
      ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) ^ 2 - 1 / 36)) •
        omega1Class +
      ((LaurentPolynomial.T m : RBase) * LaurentPolynomial.C ((m : ℂ) ^ 2 - 1 / 36)) •
        omega2Class := by
    dsimp [η]
    rw [smul_add (LaurentPolynomial.T m : RBase), smul_add ((m : ℂ) ^ 2 - (1 / 36 : ℂ)), hc3, hc3]
  rw [hgm2, ht2, ht3]
  have hcoeff1 : (LaurentPolynomial.T m : RBase) * LaurentPolynomial.C (((m : ℂ) - 1 / 6) ^ 2) -
      (LaurentPolynomial.T m * LaurentPolynomial.C ((m : ℂ) - 1 / 6)) *
        LaurentPolynomial.C (2 * (m : ℂ)) +
      LaurentPolynomial.T m * LaurentPolynomial.C ((m : ℂ) ^ 2 - 1 / 36) = 0 := by
    rw [mul_assoc, ← map_mul, ← mul_sub, ← map_sub, ← mul_add, ← map_add]
    have : ((m : ℂ) - 1 / 6) ^ 2 - ((m : ℂ) - 1 / 6) * (2 * (m : ℂ)) +
        ((m : ℂ) ^ 2 - 1 / 36) = 0 := by ring
    rw [this, map_zero, mul_zero]
  have hcoeff2 : (LaurentPolynomial.T m : RBase) * LaurentPolynomial.C (((m : ℂ) + 1 / 6) ^ 2) -
      (LaurentPolynomial.T m * LaurentPolynomial.C ((m : ℂ) + 1 / 6)) *
        LaurentPolynomial.C (2 * (m : ℂ)) +
      LaurentPolynomial.T m * LaurentPolynomial.C ((m : ℂ) ^ 2 - 1 / 36) = 0 := by
    rw [mul_assoc, ← map_mul, ← mul_sub, ← map_sub, ← mul_add, ← map_add]
    have : ((m : ℂ) + 1 / 6) ^ 2 - ((m : ℂ) + 1 / 6) * (2 * (m : ℂ)) +
        ((m : ℂ) ^ 2 - 1 / 36) = 0 := by ring
    rw [this, map_zero, mul_zero]
  have hcomb : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : RBase),
      (a₁ • omega1Class + a₂ • omega2Class) - (b₁ • omega1Class + b₂ • omega2Class) +
        (c₁ • omega1Class + c₂ • omega2Class) =
      (a₁ - b₁ + c₁) • omega1Class + (a₂ - b₂ + c₂) • omega2Class := fun a₁ b₁ c₁ a₂ b₂ c₂ => by
    simp only [sub_smul, add_smul]
    abel
  rw [hcomb, hcoeff1, hcoeff2, zero_smul, zero_smul, add_zero]

private lemma part2b_shifted (m : ℤ) :
    let η := (LaurentPolynomial.T m : RBase) • (omega1Class + omega2Class)
    (∃ bm : Module.Basis (Fin 2) RBase (H1dR RBase EllipticFamilyRing),
      bm 0 = η ∧ bm 1 = gmMap η) ∧
    (gmMap (gmMap η) - (2 * (m : ℂ)) • gmMap η + ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) • η = 0) :=
  ⟨part2b_shifted_basis m, part2b_shifted_ode m⟩

private lemma part2b_H1dR_gauss_manin :
    (∃ b : Module.Basis (Fin 2) (LaurentPolynomial ℂ)
        (H1dR (LaurentPolynomial ℂ) EllipticFamilyRing),
      b 0 = omega1Class ∧ b 1 = omega2Class) ∧
    (∃ V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing,
      ∀ r : LaurentPolynomial ℂ,
        V (algebraMap (LaurentPolynomial ℂ) EllipticFamilyRing r) =
          algebraMap (LaurentPolynomial ℂ) EllipticFamilyRing (eulerDeriv r)) ∧
    (∃ gm : H1dR (LaurentPolynomial ℂ) EllipticFamilyRing →ₗ[ℂ]
        H1dR (LaurentPolynomial ℂ) EllipticFamilyRing,
      (∀ V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing,
        (∀ r : LaurentPolynomial ℂ,
          V (algebraMap (LaurentPolynomial ℂ) EllipticFamilyRing r) =
            algebraMap (LaurentPolynomial ℂ) EllipticFamilyRing (eulerDeriv r)) →
        ∃! L : KaehlerDifferential (LaurentPolynomial ℂ) EllipticFamilyRing →ₗ[ℂ]
            KaehlerDifferential (LaurentPolynomial ℂ) EllipticFamilyRing,
          (∀ f g : EllipticFamilyRing,
            L (f • KaehlerDifferential.D (LaurentPolynomial ℂ) EllipticFamilyRing g) =
              V f • KaehlerDifferential.D (LaurentPolynomial ℂ) EllipticFamilyRing g +
              f • KaehlerDifferential.D (LaurentPolynomial ℂ) EllipticFamilyRing (V g)) ∧
          (∀ η : KaehlerDifferential (LaurentPolynomial ℂ) EllipticFamilyRing,
            Submodule.Quotient.mk (L η) = gm (Submodule.Quotient.mk η))) ∧
      (∀ (r : LaurentPolynomial ℂ) (α : H1dR (LaurentPolynomial ℂ) EllipticFamilyRing),
        gm (r • α) = eulerDeriv r • α + r • gm α) ∧
      gm omega1Class = (-(1 / 6 : ℂ)) • omega1Class ∧
      gm omega2Class = (1 / 6 : ℂ) • omega2Class ∧
      (∀ m : ℤ,
        let η := (LaurentPolynomial.T m : LaurentPolynomial ℂ) • (omega1Class + omega2Class)
        (∃ bm : Module.Basis (Fin 2) (LaurentPolynomial ℂ)
            (H1dR (LaurentPolynomial ℂ) EllipticFamilyRing),
          bm 0 = η ∧ bm 1 = gm η) ∧
        (gm (gm η) - (2 * (m : ℂ)) • gm η + ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) • η = 0))) :=
  ⟨⟨h1Basis, h1Basis_zero, h1Basis_one⟩, ⟨V0, V0_lifts⟩,
    ⟨gmMap, gmMap_canon, gmMap_leibniz, gmMap_omega1, gmMap_omega2, part2b_shifted⟩⟩



/-! ### Part 3a: Monomial exponent vector, fiberwise grading, and strong deformation retraction -/

private lemma cusp_monomial_vector {k n : ℕ} {S : AddSubmonoid (Fin n → ℕ)}
    (f : cuspSubmonoid k →+ S) (hf : f ≠ 0) :
    ∃! a : Fin n → ℕ, a ≠ 0 ∧ (∀ d : cuspSubmonoid k, (f d).1 = d.1 • a) := by
  have hk1 : k + 1 ∈ cuspSubmonoid k := Or.inr (Nat.lt_succ_self k)
  have hk2 : k + 2 ∈ cuspSubmonoid k := Or.inr (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
  let v₁ : Fin n → ℕ := (f ⟨k + 1, hk1⟩).1
  let v₂ : Fin n → ℕ := (f ⟨k + 2, hk2⟩).1
  have hrel : ∀ i : Fin n, (k + 2) * v₁ i = (k + 1) * v₂ i := by
    have hsub : (k + 2) • (⟨k + 1, hk1⟩ : cuspSubmonoid k) =
        (k + 1) • (⟨k + 2, hk2⟩ : cuspSubmonoid k) := by
      apply Subtype.ext
      change (k + 2) * (k + 1) = (k + 1) * (k + 2)
      ring
    have hfrel : (k + 2) • f ⟨k + 1, hk1⟩ = (k + 1) • f ⟨k + 2, hk2⟩ := by
      rw [← map_nsmul, ← map_nsmul, hsub]
    intro i
    have hi := congrFun (congrArg Subtype.val hfrel) i
    simpa [v₁, v₂] using hi
  have hdiv : ∀ i : Fin n, (k + 1) ∣ v₁ i := by
    intro i
    have hcop : Nat.Coprime (k + 1) (k + 2) := by
      rw [show k + 2 = (k + 1) + 1 by omega]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hdvd : (k + 1) ∣ (k + 2) * v₁ i := ⟨v₂ i, hrel i⟩
    exact hcop.dvd_of_dvd_mul_left hdvd
  let a : Fin n → ℕ := fun i => v₁ i / (k + 1)
  have ha_mul : ∀ i : Fin n, (k + 1) * a i = v₁ i := fun i =>
    Nat.mul_div_cancel' (hdiv i)
  have hfd : ∀ d : cuspSubmonoid k, (f d).1 = d.1 • a := by
    intro d
    have hsub : (k + 1) • d = d.1 • (⟨k + 1, hk1⟩ : cuspSubmonoid k) := by
      apply Subtype.ext
      change (k + 1) * d.1 = d.1 * (k + 1)
      ring
    have hfrel : (k + 1) • f d = d.1 • f ⟨k + 1, hk1⟩ := by
      rw [← map_nsmul, ← map_nsmul, hsub]
    funext i
    have hi : (k + 1) * (f d).1 i = d.1 * v₁ i := by
      simpa [v₁] using congrFun (congrArg Subtype.val hfrel) i
    have hi2 : (k + 1) * (f d).1 i = (k + 1) * (d.1 * a i) := by
      rw [hi, ← ha_mul i]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hi2
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hf
    ext d i
    have h1 := hfd d
    rw [ha0, smul_zero] at h1
    exact congrFun h1 i
  refine ⟨a, ⟨ha_ne, hfd⟩, ?_⟩
  intro a' ⟨_, ha'⟩
  funext i
  have h1 := congrFun ((hfd ⟨k + 1, hk1⟩).symm.trans (ha' ⟨k + 1, hk1⟩)) i
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (by simpa using h1.symm)

private lemma aZ_mem_unitSubgroup {k n : ℕ} {S : AddSubmonoid (Fin n → ℕ)}
    {f : cuspSubmonoid k →+ S} {a : Fin n → ℕ}
    (hf : ∀ d : cuspSubmonoid k, (f d).1 = d.1 • a) :
    (fun i : Fin n => (a i : ℤ)) ∈ unitSubgroup (localizedMonoid S a) := by
  let M := localizedMonoid S a
  let aZ : Fin n → ℤ := fun i => (a i : ℤ)
  have hneg : -aZ ∈ M := by
    have hmem : (fun i : Fin n => -(a i : ℤ)) ∈
        (Set.range fun s : S => fun i : Fin n => (s.1 i : ℤ)) ∪
          {fun i : Fin n => -(a i : ℤ)} := Or.inr rfl
    exact AddSubmonoid.subset_closure hmem
  have hk1 : k + 1 ∈ cuspSubmonoid k := Or.inr (Nat.lt_succ_self k)
  have hka_S : (k + 1) • a ∈ S := by
    rw [← hf ⟨k + 1, hk1⟩]
    exact (f ⟨k + 1, hk1⟩).2
  have hka_M : (k + 1) • aZ ∈ M := by
    have hmem : (fun i : Fin n => (((⟨(k + 1) • a, hka_S⟩ : S).1 i) : ℤ)) ∈ M :=
      AddSubmonoid.subset_closure (Or.inl ⟨⟨(k + 1) • a, hka_S⟩, rfl⟩)
    convert hmem using 1
    funext i
    simp [aZ, Nat.cast_mul]
  have hpos : aZ ∈ M := by
    have heq : aZ = (k + 1) • aZ + k • (-aZ) := by
      funext i
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.neg_apply, nsmul_eq_mul, nsmul_eq_mul]
      dsimp [aZ]
      ring
    rw [heq]
    exact M.add_mem hka_M (M.nsmul_mem hneg k)
  exact ⟨hpos, hneg⟩

private lemma localizedMonoid_fg {n : ℕ} {S : AddSubmonoid (Fin n → ℕ)} (hS : S.FG)
    (a : Fin n → ℕ) : (localizedMonoid S a).FG := by
  rcases hS with ⟨G₀, hG₀⟩
  classical
  let castN : (Fin n → ℕ) → (Fin n → ℤ) := fun v i => (v i : ℤ)
  refine ⟨G₀.image castN ∪ {fun i => -(a i : ℤ)}, ?_⟩
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    rintro x hx
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_singleton, Set.mem_union,
      Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff] at hx
    rcases hx with ⟨v, hv, rfl⟩ | rfl
    · have hvS : v ∈ S := by rw [← hG₀]; exact AddSubmonoid.subset_closure hv
      exact AddSubmonoid.subset_closure (Or.inl ⟨⟨v, hvS⟩, rfl⟩)
    · exact AddSubmonoid.subset_closure (Or.inr rfl)
  · rw [localizedMonoid, AddSubmonoid.closure_le]
    rintro x (⟨⟨v, hvS⟩, rfl⟩ | hx)
    · rw [← hG₀] at hvS
      refine AddSubmonoid.closure_induction (motive := fun v _ => castN v ∈
          AddSubmonoid.closure ((G₀.image castN ∪ {fun i => -(a i : ℤ)} : Finset _) : Set _))
        ?_ ?_ ?_ hvS
      · intro w hw
        apply AddSubmonoid.subset_closure
        simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
        exact Or.inl ⟨w, hw, rfl⟩
      · have h0 : castN 0 = 0 := by funext i; simp [castN]
        rw [h0]
        exact AddSubmonoid.zero_mem _
      · intro u v _ _ hu hv
        have hadd : castN (u + v) = castN u + castN v := by
          funext i; simp [castN]
        rw [hadd]
        exact AddSubmonoid.add_mem _ hu hv
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      apply AddSubmonoid.subset_closure
      simp

private lemma linearIndependent_ratCast {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (v : κ → (ι → ℚ)) (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun k i => (v k i : ℝ)) := by
  let bS := Module.Basis.span hv
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℚ (Set.range v))
  let proj : (ι → ℚ) →ₗ[ℚ] Submodule.span ℚ (Set.range v) := Submodule.projectionOnto _ _ hW
  let L : (ι → ℚ) →ₗ[ℚ] (κ → ℚ) :=
    (Finsupp.linearEquivFunOnFinite ℚ ℚ κ).toLinearMap.comp (bS.repr.toLinearMap.comp proj)
  have hLv : ∀ k' : κ, L (v k') = Pi.single k' 1 := by
    intro k'
    have hmem : v k' ∈ Submodule.span ℚ (Set.range v) := Submodule.subset_span ⟨k', rfl⟩
    have hproj : proj (v k') = ⟨v k', hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨v k', hmem⟩
    have hbv : bS k' = ⟨v k', hmem⟩ := by simp [bS]
    funext k
    change (bS.repr (proj (v k'))) k = (Pi.single k' (1 : ℚ) : κ → ℚ) k
    rw [hproj, ← hbv, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
    simp [eq_comm]
  let A : κ → ι → ℚ := fun k i => L (Pi.single i 1) k
  have hL_eq : ∀ (x : ι → ℚ) (k : κ), L x k = ∑ i : ι, A k i * x i := by
    intro x k
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℚ) := by
      funext j; simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hA_orth : ∀ k k' : κ, ∑ i : ι, (A k i : ℝ) * (v k' i : ℝ) = if k = k' then 1 else 0 := by
    intro k k'
    have hq : ∑ i : ι, A k i * v k' i = if k = k' then 1 else 0 := by
      rw [← hL_eq (v k') k, hLv k', Pi.single_apply]
    by_cases hkk : k = k'
    · rw [if_pos hkk] at hq ⊢
      exact_mod_cast hq
    · rw [if_neg hkk] at hq ⊢
      exact_mod_cast hq
  rw [Fintype.linearIndependent_iff]
  intro c hc k₀
  have h0 : ∑ i : ι, (A k₀ i : ℝ) * (∑ k : κ, c k • (fun j => (v k j : ℝ))) i = 0 := by
    rw [hc]; simp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h0
  rw [Finset.sum_comm] at h0
  have h1 : ∑ k : κ, c k * (∑ i : ι, (A k₀ i : ℝ) * (v k i : ℝ)) = 0 := by
    convert h0 using 2 with k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [hA_orth] at h1
  simpa using h1

private lemma rat_mem_span_of_real_mem_span {n : ℕ} (V : Submodule ℚ (Fin n → ℚ))
    (u : Fin n → ℚ)
    (hu : (fun i => (u i : ℝ)) ∈
      Submodule.span ℝ ((fun (x : Fin n → ℚ) i => (x i : ℝ)) '' (V : Set (Fin n → ℚ)))) :
    u ∈ V := by
  by_contra huV
  let bV := Module.finBasis ℚ V
  let r := Module.finrank ℚ V
  let v : Option (Fin r) → (Fin n → ℚ) := fun o =>
    match o with
    | none => u
    | some j => (bV j).1
  have hv_li : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c none • u + ∑ j : Fin r, c (some j) • (bV j).1 = 0 := by
      simpa [v, Fintype.sum_option] using hc
    have hcnone : c none = 0 := by
      by_contra hne
      have hu_eq : u = ∑ j : Fin r, (-(c none)⁻¹ * c (some j)) • (bV j).1 := by
        have h1 : c none • u = -(∑ j : Fin r, c (some j) • (bV j).1) :=
          eq_neg_of_add_eq_zero_left hsum
        have h2 := congrArg (fun x => (c none)⁻¹ • x) h1
        simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum] at h2
        rw [h2, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [neg_mul, neg_smul]
      have hmem : u ∈ V := by
        rw [hu_eq]
        exact Submodule.sum_mem V fun j _ => V.smul_mem _ (bV j).2
      exact huV hmem
    rw [hcnone, zero_smul, zero_add] at hsum
    have hsub : ∑ j : Fin r, c (some j) • bV j = 0 := by
      apply Subtype.ext
      simpa using hsum
    have hcj : ∀ j : Fin r, c (some j) = 0 :=
      (Fintype.linearIndependent_iff.mp bV.linearIndependent) (fun j => c (some j)) hsub
    intro o
    cases o with
    | none => exact hcnone
    | some j => exact hcj j
  have hv_liR : LinearIndependent ℝ (fun o i => (v o i : ℝ)) :=
    linearIndependent_ratCast v hv_li
  have hu_span : (fun i => (u i : ℝ)) ∈
      Submodule.span ℝ (Set.range fun j : Fin r => fun i => ((bV j).1 i : ℝ)) := by
    have hle : Submodule.span ℝ ((fun (x : Fin n → ℚ) i => (x i : ℝ)) '' (V : Set (Fin n → ℚ))) ≤
        Submodule.span ℝ (Set.range fun j : Fin r => fun i => ((bV j).1 i : ℝ)) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hx_eq : (⟨x, hx⟩ : V) = ∑ j : Fin r, bV.repr ⟨x, hx⟩ j • bV j :=
        (bV.sum_repr ⟨x, hx⟩).symm
      have hx_val : x = ∑ j : Fin r, bV.repr ⟨x, hx⟩ j • (bV j).1 := by
        have hv := congrArg Subtype.val hx_eq
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hv
      have hxR : (fun i => (x i : ℝ)) =
          ∑ j : Fin r, (bV.repr ⟨x, hx⟩ j : ℝ) • (fun i => ((bV j).1 i : ℝ)) := by
        funext i
        have hi := congrFun hx_val i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
        rw [hi]
        push_cast
        rfl
      change (fun i => (x i : ℝ)) ∈ _
      rw [hxR]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact hle hu
  rw [Submodule.mem_span_range_iff_exists_fun] at hu_span
  rcases hu_span with ⟨c, hc⟩
  let c' : Option (Fin r) → ℝ := fun o =>
    match o with
    | none => 1
    | some j => -c j
  have hzero : ∑ o : Option (Fin r), c' o • (fun i => (v o i : ℝ)) = 0 := by
    rw [Fintype.sum_option]
    dsimp [c', v]
    rw [one_smul, ← hc]
    simp only [neg_smul, Finset.sum_neg_distrib, add_neg_cancel]
  have h1 := (Fintype.linearIndependent_iff.mp hv_liR) c' hzero none
  exact one_ne_zero h1

private lemma exists_fiberwise_grading {n : ℕ} {M : AddSubmonoid (Fin n → ℤ)} (hM : M.FG) :
    ∃ w : (Fin n → ℤ) →+ ℤ,
      (∀ u ∈ unitSubgroup M, w u = 0) ∧
      (∀ s ∈ M, 0 ≤ w s) ∧
      (∀ s ∈ M, w s = 0 ↔ s ∈ unitSubgroup M) := by
  classical
  let U := unitSubgroup M
  rcases hM with ⟨G, hG⟩
  let G₀ : Finset (Fin n → ℤ) := G.filter (· ∈ U)
  let Gpos : Finset (Fin n → ℤ) := G.filter (· ∉ U)
  have hG_sub : ∀ g ∈ G, g ∈ M := fun g hg => by
    rw [← hG]; exact AddSubmonoid.subset_closure hg
  have hG₀_U : ∀ h ∈ G₀, h ∈ U := fun h hh => (Finset.mem_filter.mp hh).2
  let castQ : (Fin n → ℤ) → (Fin n → ℚ) := fun x i => (x i : ℚ)
  let castR : (Fin n → ℤ) → (Fin n → ℝ) := fun x i => (x i : ℝ)
  let castQR : (Fin n → ℚ) → (Fin n → ℝ) := fun x i => (x i : ℝ)
  by_cases hGpos : Gpos = ∅
  · refine ⟨0, fun _ _ => rfl, fun _ _ => le_refl 0, fun s hs => ?_⟩
    constructor
    · intro _
      rw [← hG] at hs
      refine AddSubmonoid.closure_induction (motive := fun x _ => x ∈ U) ?_ U.zero_mem
        (fun _ _ _ _ hx hy => U.add_mem hx hy) hs
      intro g hg
      by_contra hgU
      have : g ∈ Gpos := Finset.mem_filter.mpr ⟨hg, hgU⟩
      rw [hGpos] at this
      exact Finset.notMem_empty g this
    · intro _; rfl
  · have hGpos_ne : Gpos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGpos
    let L : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (castR '' (G₀ : Set (Fin n → ℤ)))
    let LQ : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (castQ '' (G₀ : Set (Fin n → ℤ)))
    -- Step 1: No positive real linear combination of `Gpos` lies in `L`.
    have hno_pos : ¬ ∃ J : Finset (Fin n → ℤ), J ⊆ Gpos ∧ J.Nonempty ∧
        ∃ c : (Fin n → ℤ) → ℝ, (∀ g ∈ J, 0 < c g) ∧ (∑ g ∈ J, c g • castR g) ∈ L := by
      intro hex
      have hexN : ∃ m : ℕ, ∃ J : Finset (Fin n → ℤ), J.card = m ∧ J ⊆ Gpos ∧ J.Nonempty ∧
          ∃ c : (Fin n → ℤ) → ℝ, (∀ g ∈ J, 0 < c g) ∧ (∑ g ∈ J, c g • castR g) ∈ L := by
        rcases hex with ⟨J, hJ⟩
        exact ⟨J.card, J, rfl, hJ⟩
      let m₀ := Nat.find hexN
      have hm₀ := Nat.find_spec hexN
      rcases hm₀ with ⟨J, hJcard, hJsub, hJne, c, hcpos, hcsum⟩
      rcases hJne with ⟨g₀, hg₀⟩
      have hcg₀ : 0 < c g₀ := hcpos g₀ hg₀
      -- Express `castR g₀` in `span_ℝ (castQR '' V_ℚ)` where `V_ℚ = LQ + span_ℚ (J.erase g₀)`.
      let VQ : Submodule ℚ (Fin n → ℚ) :=
        LQ ⊔ Submodule.span ℚ (castQ '' ((J.erase g₀ : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)))
      have hg₀_in_VR : castR g₀ ∈ Submodule.span ℝ (castQR '' (VQ : Set (Fin n → ℚ))) := by
        have hsum_split : ∑ g ∈ J, c g • castR g =
            c g₀ • castR g₀ + ∑ g ∈ J.erase g₀, c g • castR g :=
          (Finset.add_sum_erase J (fun g => c g • castR g) hg₀).symm
        have hL_le : L ≤ Submodule.span ℝ (castQR '' (VQ : Set (Fin n → ℚ))) := by
          rw [Submodule.span_le]
          rintro _ ⟨h, hh, rfl⟩
          apply Submodule.subset_span
          refine ⟨castQ h, Submodule.mem_sup_left (Submodule.subset_span ⟨h, hh, rfl⟩), ?_⟩
          funext i; simp [castQR, castQ, castR]
        have hmem_sum : c g₀ • castR g₀ + ∑ g ∈ J.erase g₀, c g • castR g ∈
            Submodule.span ℝ (castQR '' (VQ : Set (Fin n → ℚ))) := by
          rw [← hsum_split]; exact hL_le hcsum
        have hmem_er : ∑ g ∈ J.erase g₀, c g • castR g ∈
            Submodule.span ℝ (castQR '' (VQ : Set (Fin n → ℚ))) := by
          refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
          apply Submodule.subset_span
          refine ⟨castQ g, Submodule.mem_sup_right (Submodule.subset_span ⟨g, hg, rfl⟩), ?_⟩
          funext i; simp [castQR, castQ, castR]
        have hcg₀_mem : c g₀ • castR g₀ ∈ Submodule.span ℝ (castQR '' (VQ : Set (Fin n → ℚ))) := by
          have := Submodule.sub_mem _ hmem_sum hmem_er
          simpa using this
        have := Submodule.smul_mem _ (c g₀)⁻¹ hcg₀_mem
        simpa [smul_smul, inv_mul_cancel₀ hcg₀.ne'] using this
      have hg₀_in_VQ : castQ g₀ ∈ VQ :=
        rat_mem_span_of_real_mem_span VQ (castQ g₀) hg₀_in_VR
      rw [Submodule.mem_sup] at hg₀_in_VQ
      rcases hg₀_in_VQ with ⟨yQ, hyQ, zQ, hzQ, hyz⟩
      rw [Finsupp.mem_span_image_iff_linearCombination] at hzQ
      rcases hzQ with ⟨fQ, hfQsupp, hfQeq⟩
      let q : (Fin n → ℤ) → ℚ := fun g =>
        if g = g₀ then 1 else if g ∈ J.erase g₀ then -fQ g else 0
      have hq_sum_LQ : ∑ g ∈ J, q g • castQ g ∈ LQ := by
        rw [← Finset.add_sum_erase J (fun g => q g • castQ g) hg₀]
        have hq0 : q g₀ = 1 := by simp [q]
        rw [hq0, one_smul]
        have her : ∑ g ∈ J.erase g₀, q g • castQ g = -zQ := by
          rw [← hfQeq, Finsupp.linearCombination_apply, Finsupp.sum]
          rw [← Finset.sum_neg_distrib]
          have hsub : fQ.support ⊆ J.erase g₀ := by
            intro g hg
            exact Finset.mem_coe.mp (hfQsupp hg)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun g hg => ?_
            have hge := hsub hg
            have hne : g ≠ g₀ := (Finset.mem_erase.mp hge).1
            have hgJ : g ∈ J := (Finset.mem_erase.mp hge).2
            simp [q, hne, hgJ]
          · intro g hg hgn
            have hne : g ≠ g₀ := (Finset.mem_erase.mp hg).1
            have hf0 : fQ g = 0 := Finsupp.notMem_support_iff.mp hgn
            simp [q, hne, hf0]
        rw [her]
        have heq : castQ g₀ + -zQ = yQ := by
          rw [← hyz]; abel
        rw [heq]
        exact hyQ
      have hq_sum_L : ∑ g ∈ J, (q g : ℝ) • castR g ∈ L := by
        have hle : Submodule.span ℝ (castQR '' (LQ : Set (Fin n → ℚ))) ≤ L := by
          rw [Submodule.span_le]
          rintro _ ⟨x, hx, rfl⟩
          change x ∈ Submodule.span ℚ (castQ '' (G₀ : Set (Fin n → ℤ))) at hx
          rw [Finsupp.mem_span_image_iff_linearCombination] at hx
          rcases hx with ⟨rQ, hrQsupp, rfl⟩
          rw [Finsupp.linearCombination_apply, Finsupp.sum]
          have hxR : castQR (∑ h ∈ rQ.support, rQ h • castQ h) =
              ∑ h ∈ rQ.support, (rQ h : ℝ) • castR h := by
            funext i
            simp only [castQR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castQ, castR]
            push_cast
            rfl
          rw [hxR]
          exact Submodule.sum_mem L fun h hh => Submodule.smul_mem L _
            (Submodule.subset_span ⟨h, hrQsupp hh, rfl⟩)
        apply hle
        apply Submodule.subset_span
        refine ⟨∑ g ∈ J, q g • castQ g, hq_sum_LQ, ?_⟩
        funext i
        simp only [castQR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castQ, castR]
        push_cast
        rfl
      -- Compare normalized `c' g = c g / c g₀` with `q g`; by minimality of `J.card`, `q g = c' g > 0`!
      let c' : (Fin n → ℤ) → ℝ := fun g => c g / c g₀
      have hc'pos : ∀ g ∈ J, 0 < c' g := fun g hg => div_pos (hcpos g hg) hcg₀
      have hc'0 : c' g₀ = 1 := div_self hcg₀.ne'
      have hc'sum : ∑ g ∈ J, c' g • castR g ∈ L := by
        have : ∑ g ∈ J, c' g • castR g = (c g₀)⁻¹ • ∑ g ∈ J, c g • castR g := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          dsimp [c']
          rw [smul_smul, div_eq_inv_mul]
        rw [this]
        exact L.smul_mem _ hcsum
      have hq_eq_c' : ∀ g ∈ J, (q g : ℝ) = c' g := by
        by_contra hne_all
        push Not at hne_all
        rcases hne_all with ⟨g₁, hg₁J, hg₁ne⟩
        let d : (Fin n → ℤ) → ℝ := fun g => c' g - (q g : ℝ)
        have hd0 : d g₀ = 0 := by simp [d, hc'0, q]
        have hd_sum : ∑ g ∈ J, d g • castR g ∈ L := by
          have : ∑ g ∈ J, d g • castR g =
              ∑ g ∈ J, c' g • castR g - ∑ g ∈ J, (q g : ℝ) • castR g := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun g _ => ?_
            simp [d, sub_smul]
          rw [this]
          exact L.sub_mem hc'sum hq_sum_L
        have hg₁d : d g₁ ≠ 0 := sub_ne_zero.mpr hg₁ne.symm
        let sgn : ℝ := if 0 < d g₁ then 1 else -1
        have hsgn_pos : 0 < sgn * d g₁ := by
          by_cases h : 0 < d g₁
          · simp [sgn, h]
          · have hlt : d g₁ < 0 := lt_of_le_of_ne (not_lt.mp h) hg₁d
            simp [sgn, h]; linarith
        let Pset : Finset (Fin n → ℤ) := J.filter (fun g => 0 < sgn * d g)
        have hPne : Pset.Nonempty := ⟨g₁, Finset.mem_filter.mpr ⟨hg₁J, hsgn_pos⟩⟩
        let ratio : (Fin n → ℤ) → ℝ := fun g => c' g / (sgn * d g)
        obtain ⟨gstar, hgstarP, hgstar_min⟩ := Pset.exists_min_image ratio hPne
        have hgstarJ : gstar ∈ J := (Finset.mem_filter.mp hgstarP).1
        have hgstar_dpos : 0 < sgn * d gstar := (Finset.mem_filter.mp hgstarP).2
        let t₀ : ℝ := ratio gstar
        have ht₀_pos : 0 < t₀ := div_pos (hc'pos gstar hgstarJ) hgstar_dpos
        let c'' : (Fin n → ℤ) → ℝ := fun g => c' g - (t₀ * sgn) * d g
        have hc''_nonneg : ∀ g ∈ J, 0 ≤ c'' g := by
          intro g hg
          by_cases hpd : 0 < sgn * d g
          · have hle : t₀ ≤ ratio g := hgstar_min g (Finset.mem_filter.mpr ⟨hg, hpd⟩)
            have hmul : t₀ * (sgn * d g) ≤ c' g := (le_div_iff₀ hpd).mp hle
            dsimp [c'']
            linarith
          · have hle0 : sgn * d g ≤ 0 := not_lt.mp hpd
            have hprod : (t₀ * sgn) * d g ≤ 0 := by
              rw [mul_assoc]
              exact mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hle0
            dsimp [c'']
            linarith [hc'pos g hg]
        have hc''_g0 : c'' g₀ = 1 := by simp [c'', hc'0, hd0]
        have hc''_gstar : c'' gstar = 0 := by
          dsimp [c'', t₀, ratio]
          rw [mul_assoc, div_mul_cancel₀ _ hgstar_dpos.ne', sub_self]
        let J' : Finset (Fin n → ℤ) := J.filter (fun g => 0 < c'' g)
        have hJ'subJ : J' ⊆ J := Finset.filter_subset _ J
        have hJ'sub : J' ⊆ Gpos := hJ'subJ.trans hJsub
        have hJ'ne : J'.Nonempty := ⟨g₀, Finset.mem_filter.mpr ⟨hg₀, by linarith⟩⟩
        have hgstar_not_J' : gstar ∉ J' := by
          intro h; have := (Finset.mem_filter.mp h).2; linarith
        have hJ'card : J'.card < m₀ := by
          change J'.card < Nat.find hexN
          rw [← hJcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hJ'subJ, fun heq => hgstar_not_J' (heq ▸ hgstarJ)⟩)
        have hJ'sum : ∑ g ∈ J', c'' g • castR g ∈ L := by
          have hsum_eq : ∑ g ∈ J', c'' g • castR g = ∑ g ∈ J, c'' g • castR g := by
            refine Finset.sum_subset hJ'subJ fun g hg hgn => ?_
            have hle0 : c'' g ≤ 0 := not_lt.mp (fun hlt => hgn (Finset.mem_filter.mpr ⟨hg, hlt⟩))
            have h0 : c'' g = 0 := le_antisymm hle0 (hc''_nonneg g hg)
            rw [h0, zero_smul]
          rw [hsum_eq]
          have hlin : ∑ g ∈ J, c'' g • castR g =
              ∑ g ∈ J, c' g • castR g - (t₀ * sgn) • ∑ g ∈ J, d g • castR g := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun g _ => ?_
            simp [c'', sub_smul, smul_smul]
          rw [hlin]
          exact L.sub_mem hc'sum (L.smul_mem _ hd_sum)
        exact Nat.find_min hexN hJ'card
          ⟨J', rfl, hJ'sub, hJ'ne, c'', fun g hg => (Finset.mem_filter.mp hg).2, hJ'sum⟩
      have hq_pos : ∀ g ∈ J, (0 : ℚ) < q g := fun g hg => by
        have hR : (0 : ℝ) < (q g : ℝ) := by rw [hq_eq_c' g hg]; exact hc'pos g hg
        exact_mod_cast hR
      -- Clear denominators to deduce `-g₀ ∈ M`, contradicting `g₀ ∈ Gpos`!
      rw [Finsupp.mem_span_image_iff_linearCombination] at hq_sum_LQ
      rcases hq_sum_LQ with ⟨rQ, hrQsupp, hrQeq⟩
      let D : ℕ := (∏ g ∈ J, (q g).den) * (∏ h ∈ rQ.support, (rQ h).den)
      have hDpos : 0 < D :=
        Nat.mul_pos (Finset.prod_pos fun g _ => (q g).den_pos)
          (Finset.prod_pos fun h _ => (rQ h).den_pos)
      have hq_int : ∀ g ∈ J, ∃ N : ℕ, 0 < N ∧ (D : ℚ) * q g = (N : ℚ) := by
        intro g hg
        have hdvd : (q g).den ∣ D :=
          dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun x => (q x).den) hg) _
        rcases hdvd with ⟨k, hk⟩
        have hnum_pos : 0 < (q g).num := Rat.num_pos.mpr (hq_pos g hg)
        refine ⟨k * (q g).num.toNat, Nat.mul_pos ?_ (Int.pos_iff_toNat_pos.mp hnum_pos), ?_⟩
        · by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', mul_zero] at hk
          omega
        · have hmul : (D : ℚ) * q g = (k : ℚ) * ((q g).num : ℚ) := by
            rw [hk, Nat.cast_mul, mul_comm ((q g).den : ℚ) (k : ℚ), mul_assoc,
              mul_comm ((q g).den : ℚ), Rat.mul_den_eq_num]
          rw [hmul, Nat.cast_mul]
          congr 1
          have : ((q g).num.toNat : ℤ) = (q g).num := Int.toNat_of_nonneg hnum_pos.le
          exact_mod_cast this.symm
      have hr_int : ∀ h ∈ rQ.support, ∃ K : ℤ, (D : ℚ) * rQ h = (K : ℚ) := by
        intro h hh
        have hdvd : (rQ h).den ∣ D :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => (rQ x).den) hh) _
        rcases hdvd with ⟨k, hk⟩
        refine ⟨(k : ℤ) * (rQ h).num, ?_⟩
        rw [hk, Nat.cast_mul, mul_comm ((rQ h).den : ℚ) (k : ℚ), mul_assoc,
          mul_comm ((rQ h).den : ℚ), Rat.mul_den_eq_num]
        push_cast
        ring
      choose N hNpos hNeq using hq_int
      choose K hKeq using hr_int
      have hZ_eq : ∑ g ∈ J.attach, (N g.1 g.2 : ℤ) • g.1 =
          ∑ h ∈ rQ.support.attach, (K h.1 h.2) • h.1 := by
        funext i
        have hq_i := congrFun (congrArg (fun x => (D : ℚ) • x) hrQeq) i
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at hq_i
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum, castQ] at hq_i
        have hL_i : ∑ h ∈ rQ.support.attach, (K h.1 h.2 : ℚ) * (h.1 i : ℚ) =
            ∑ h ∈ rQ.support, (D : ℚ) * (rQ h * (h i : ℚ)) := by
          rw [← Finset.sum_attach rQ.support]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [← mul_assoc, hKeq h.1 h.2]
        have hR_i : ∑ g ∈ J.attach, (N g.1 g.2 : ℚ) * (g.1 i : ℚ) =
            ∑ g ∈ J, (D : ℚ) * (q g * (g i : ℚ)) := by
          rw [← Finset.sum_attach J]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← mul_assoc, hNeq g.1 g.2]
        have hq_eq : (∑ g ∈ J.attach, (N g.1 g.2 : ℤ) * g.1 i : ℚ) =
            (∑ h ∈ rQ.support.attach, K h.1 h.2 * h.1 i : ℚ) := by
          push_cast
          rw [hR_i, hL_i, ← hq_i]
        have hZ : (∑ g ∈ J.attach, (N g.1 g.2 : ℤ) * g.1 i) =
            (∑ h ∈ rQ.support.attach, K h.1 h.2 * h.1 i) := by
          exact_mod_cast hq_eq
        simpa [Finset.sum_apply] using hZ
      have hg₀_mem_att : (⟨g₀, hg₀⟩ : {x // x ∈ J}) ∈ J.attach := Finset.mem_attach J ⟨g₀, hg₀⟩
      have hneg_g₀ : -g₀ ∈ M := by
        have hsplit : ∑ g ∈ J.attach, (N g.1 g.2 : ℤ) • g.1 =
            (N g₀ hg₀ : ℤ) • g₀ +
              ∑ g ∈ J.attach.erase ⟨g₀, hg₀⟩, (N g.1 g.2 : ℤ) • g.1 :=
          (Finset.add_sum_erase J.attach (fun g => (N g.1 g.2 : ℤ) • g.1) hg₀_mem_att).symm
        have hN0_ge : 1 ≤ N g₀ hg₀ := hNpos g₀ hg₀
        have heq_neg : -g₀ =
            ((N g₀ hg₀ - 1 : ℕ) • g₀ +
              ∑ g ∈ J.attach.erase ⟨g₀, hg₀⟩, (N g.1 g.2 : ℕ) • g.1) +
            ∑ h ∈ rQ.support.attach, (-K h.1 h.2) • h.1 := by
          have h1 : (N g₀ hg₀ : ℤ) • g₀ = g₀ + ((N g₀ hg₀ - 1 : ℕ) • g₀) := by
            funext i
            rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, nsmul_eq_mul]
            have : ((N g₀ hg₀ - 1 : ℕ) : ℤ) = (N g₀ hg₀ : ℤ) - 1 := Int.ofNat_sub hN0_ge
            simp only [Int.cast_id]
            rw [this]; ring
          have h2 : ∑ g ∈ J.attach.erase ⟨g₀, hg₀⟩, (N g.1 g.2 : ℤ) • g.1 =
              ∑ g ∈ J.attach.erase ⟨g₀, hg₀⟩, (N g.1 g.2 : ℕ) • g.1 := by
            refine Finset.sum_congr rfl fun g _ => by rw [natCast_zsmul]
          have h3 : ∑ h ∈ rQ.support.attach, (-K h.1 h.2) • h.1 =
              -(∑ h ∈ rQ.support.attach, K h.1 h.2 • h.1) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun h _ => by rw [neg_smul]
          rw [h3, ← hZ_eq, hsplit, h1, h2]
          abel
        rw [heq_neg]
        refine M.add_mem (M.add_mem ?_ ?_) ?_
        · exact M.nsmul_mem (hG_sub g₀ (Finset.mem_filter.mp (hJsub hg₀)).1) _
        · exact M.sum_mem fun g _ =>
            M.nsmul_mem (hG_sub g.1 (Finset.mem_filter.mp (hJsub g.2)).1) _
        · exact M.sum_mem fun h _ => by
            have hhU : h.1 ∈ U := hG₀_U h.1 (Finset.mem_coe.mp (hrQsupp h.2))
            exact (U.zsmul_mem hhU (-K h.1 h.2)).1
      have hg₀_U : g₀ ∈ U := ⟨hG_sub g₀ (Finset.mem_filter.mp (hJsub hg₀)).1, hneg_g₀⟩
      exact (Finset.mem_filter.mp (hJsub hg₀)).2 hg₀_U
    -- Step 2: Hahn-Banach separation of compact convex `K = conv(Gpos)` from closed subspace `L`.
    let K : Set (Fin n → ℝ) := convexHull ℝ (castR '' (Gpos : Set (Fin n → ℤ)))
    have hK_conv : Convex ℝ K := convex_convexHull ℝ _
    have hK_comp : IsCompact K := (Gpos.finite_toSet.image castR).isCompact_convexHull ℝ
    have hL_conv : Convex ℝ (L : Set (Fin n → ℝ)) := L.convex
    have hL_closed : IsClosed (L : Set (Fin n → ℝ)) := L.closed_of_finiteDimensional
    have hdisj : Disjoint K (L : Set (Fin n → ℝ)) := by
      rw [Set.disjoint_left]
      intro x hxK hxL
      have hK_eq : K = convexHull ℝ ((Gpos.image castR : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
        simp [K]
      rw [hK_eq, Finset.convexHull_eq] at hxK
      rcases hxK with ⟨w, hw0, hw1, hcm⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
      let c : (Fin n → ℤ) → ℝ := fun g =>
        w (castR g) / ((Gpos.filter (fun g' => castR g' = castR g)).card : ℝ)
      have hsum_c : ∑ g ∈ Gpos, c g • castR g = x := by
        rw [← hcm]
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Gpos) (t := Gpos.image castR)
          (g := castR) (f := fun g => c g • castR g) (fun g hg => Finset.mem_image_of_mem castR hg)
        rw [← hfib]
        refine Finset.sum_congr rfl fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨g₀, hg₀, rfl⟩
        have hcard_pos : 0 < (Gpos.filter (fun g' => castR g' = castR g₀)).card :=
          Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨hg₀, rfl⟩⟩
        have hconst : ∑ g ∈ Gpos.filter (fun g' => castR g' = castR g₀), c g • castR g =
            ∑ _g ∈ Gpos.filter (fun g' => castR g' = castR g₀),
              (w (castR g₀) / ((Gpos.filter (fun g' => castR g' = castR g₀)).card : ℝ)) • castR g₀ := by
          refine Finset.sum_congr rfl fun g hg => ?_
          have hcg : castR g = castR g₀ := (Finset.mem_filter.mp hg).2
          simp [c, hcg]
        rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
        have hne : ((Gpos.filter (fun g' => castR g' = castR g₀)).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hcard_pos.ne'
        rw [mul_div_cancel₀ _ hne]
        rfl
      have hc_nonneg : ∀ g ∈ Gpos, 0 ≤ c g := fun g hg =>
        div_nonneg (hw0 _ (Finset.mem_image_of_mem castR hg)) (Nat.cast_nonneg _)
      let J := Gpos.filter (fun g => 0 < c g)
      have hJne : J.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have hc0 : ∀ g ∈ Gpos, c g = 0 := fun g hg => by
          have hle : c g ≤ 0 := not_lt.mp fun hlt => by
            have : g ∈ J := Finset.mem_filter.mpr ⟨hg, hlt⟩
            rw [hem] at this; exact Finset.notMem_empty g this
          exact le_antisymm hle (hc_nonneg g hg)
        have hw_zero : ∀ y ∈ Gpos.image castR, w y = 0 := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨g, hg, rfl⟩
          have hcg0 := hc0 g hg
          have hcp : 0 < (Gpos.filter (fun g' => castR g' = castR g)).card :=
            Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, rfl⟩⟩
          have hcard_ne : ((Gpos.filter (fun g' => castR g' = castR g)).card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr hcp.ne'
          exact (div_eq_zero_iff.mp hcg0).resolve_right hcard_ne
        have hsum0 : ∑ y ∈ Gpos.image castR, w y = 0 := Finset.sum_eq_zero hw_zero
        linarith
      have hJsum : ∑ g ∈ J, c g • castR g = x := by
        rw [← hsum_c]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun g hg hgn => ?_
        have h0 : c g = 0 := le_antisymm
          (not_lt.mp fun hlt => hgn (Finset.mem_filter.mpr ⟨hg, hlt⟩)) (hc_nonneg g hg)
        rw [h0, zero_smul]
      exact hno_pos ⟨J, Finset.filter_subset _ _, hJne, c,
        fun g hg => (Finset.mem_filter.mp hg).2, hJsum.symm ▸ hxL⟩
    obtain ⟨ℓ, u, v, hℓK, huv, hℓL⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hL_conv hL_closed hdisj
    have hℓ_zero_L : ∀ x ∈ L, ℓ x = 0 := by
      intro x hx
      by_contra hne
      have ht : ((v - 1) / ℓ x) • x ∈ L := L.smul_mem _ hx
      have hgt := hℓL _ ht
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hgt
      linarith
    have hv_neg : v < 0 := by
      have := hℓL 0 L.zero_mem
      rwa [map_zero] at this
    let vR : Fin n → ℝ := fun i => -ℓ (Pi.single i 1)
    have hdot_eq : ∀ x : Fin n → ℝ, ∑ i : Fin n, vR i * x i = -ℓ x := by
      intro x
      have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
        funext j; simp [Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]; dsimp [vR]; ring
    have hvR_G₀ : ∀ h ∈ G₀, ∑ i : Fin n, vR i * (h i : ℝ) = 0 := fun h hh => by
      rw [hdot_eq (castR h), hℓ_zero_L _ (Submodule.subset_span ⟨h, hh, rfl⟩), neg_zero]
    have hvR_Gpos : ∀ g ∈ Gpos, -u < ∑ i : Fin n, vR i * (g i : ℝ) := fun g hg => by
      rw [hdot_eq (castR g)]
      have hlt := hℓK (castR g) (subset_convexHull ℝ _ ⟨g, hg, rfl⟩)
      linarith
    have hpos_eps : 0 < -u := by linarith
    -- Step 3: Approximate `vR` in the rational orthogonal complement `WQ` of `G₀`.
    let AQ : (Fin n → ℚ) →ₗ[ℚ] (G₀ → ℚ) :=
      { toFun := fun x h => ∑ i : Fin n, x i * (h.1 i : ℚ)
        map_add' := fun x y => by
          funext h; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          funext h; simp [Finset.mul_sum, mul_assoc] }
    let AR : (Fin n → ℝ) →ₗ[ℝ] (G₀ → ℝ) :=
      { toFun := fun x h => ∑ i : Fin n, x i * (h.1 i : ℝ)
        map_add' := fun x y => by
          funext h; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          funext h; simp [Finset.mul_sum, mul_assoc] }
    let WQ : Submodule ℚ (Fin n → ℚ) := LinearMap.ker AQ
    let WR : Submodule ℝ (Fin n → ℝ) := LinearMap.ker AR
    have hvR_WR : vR ∈ WR := by
      rw [LinearMap.mem_ker]
      funext h
      exact hvR_G₀ h.1 h.2
    have hWR_eq_span : Submodule.span ℝ (castQR '' (WQ : Set (Fin n → ℚ))) = WR := by
      have hle : Submodule.span ℝ (castQR '' (WQ : Set (Fin n → ℚ))) ≤ WR := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        change x ∈ LinearMap.ker AQ at hx
        change castQR x ∈ LinearMap.ker AR
        rw [LinearMap.mem_ker] at hx ⊢
        funext h
        have hq := congrFun hx h
        have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
        simpa [AR, AQ, castQR] using hr
      let bWQ := Module.finBasis ℚ WQ
      let bRQ := Module.finBasis ℚ (LinearMap.range AQ)
      have hWQ_li : LinearIndependent ℝ (fun j : Fin (Module.finrank ℚ WQ) => castQR (bWQ j).1) :=
        linearIndependent_ratCast (fun j => (bWQ j).1)
          (bWQ.linearIndependent.map' WQ.subtype WQ.ker_subtype)
      have hRQ_li : LinearIndependent ℝ
          (fun j : Fin (Module.finrank ℚ (LinearMap.range AQ)) =>
            fun h : G₀ => ((bRQ j).1 h : ℝ)) :=
        linearIndependent_ratCast (fun j => (bRQ j).1)
          (bRQ.linearIndependent.map' (LinearMap.range AQ).subtype (LinearMap.range AQ).ker_subtype)
      have hRQ_mem : ∀ j : Fin (Module.finrank ℚ (LinearMap.range AQ)),
          (fun h : G₀ => ((bRQ j).1 h : ℝ)) ∈ LinearMap.range AR := by
        intro j
        rcases (bRQ j).2 with ⟨x, hx⟩
        refine ⟨castQR x, ?_⟩
        funext h
        have hq := congrFun hx h
        have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
        simpa [AR, AQ, castQR] using hr
      have hfin_span : Module.finrank ℚ WQ ≤
          Module.finrank ℝ (Submodule.span ℝ (castQR '' (WQ : Set (Fin n → ℚ)))) := by
        have hsub : Submodule.span ℝ (Set.range fun j => castQR (bWQ j).1) ≤
            Submodule.span ℝ (castQR '' (WQ : Set (Fin n → ℚ))) := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact Submodule.subset_span ⟨(bWQ j).1, (bWQ j).2, rfl⟩
        have hfr := Submodule.finrank_mono hsub
        rw [finrank_span_eq_card hWQ_li, Fintype.card_fin] at hfr
        exact hfr
      have hfin_ran : Module.finrank ℚ (LinearMap.range AQ) ≤
          Module.finrank ℝ (LinearMap.range AR) := by
        have hsub : Submodule.span ℝ (Set.range fun j => (fun h : G₀ => ((bRQ j).1 h : ℝ))) ≤
            LinearMap.range AR := by
          rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          exact hRQ_mem j
        have hfr := Submodule.finrank_mono hsub
        rw [finrank_span_eq_card hRQ_li, Fintype.card_fin] at hfr
        exact hfr
      have hrnQ := LinearMap.finrank_range_add_finrank_ker AQ
      have hrnR := LinearMap.finrank_range_add_finrank_ker AR
      rw [Module.finrank_fin_fun] at hrnQ hrnR
      have hle_fin : Module.finrank ℝ WR ≤
          Module.finrank ℝ (Submodule.span ℝ (castQR '' (WQ : Set (Fin n → ℚ)))) := by
        change Module.finrank ℚ (LinearMap.ker AQ) ≤ _ at hfin_span
        change Module.finrank ℝ (LinearMap.ker AR) ≤ _
        omega
      exact Submodule.eq_of_le_of_finrank_le hle hle_fin
    -- Express `vR` in a `ℚ`-basis of `WQ` and approximate real coefficients by rationals.
    let bWQ := Module.finBasis ℚ WQ
    let r := Module.finrank ℚ WQ
    have hvR_span : vR ∈ Submodule.span ℝ (Set.range fun j : Fin r => castQR (bWQ j).1) := by
      have h1 : Submodule.span ℝ (castQR '' (WQ : Set (Fin n → ℚ))) ≤
          Submodule.span ℝ (Set.range fun j : Fin r => castQR (bWQ j).1) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hx_eq : x = ∑ j : Fin r, bWQ.repr ⟨x, hx⟩ j • (bWQ j).1 := by
          have hv := congrArg Subtype.val (bWQ.sum_repr ⟨x, hx⟩).symm
          simpa only [Submodule.coe_sum, SetLike.val_smul] using hv
        have hxR : castQR x = ∑ j : Fin r, (bWQ.repr ⟨x, hx⟩ j : ℝ) • castQR (bWQ j).1 := by
          funext i
          have hi := congrFun hx_eq i
          simp only [castQR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          rw [hi]; push_cast; rfl
        rw [hxR]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      exact h1 (hWR_eq_span.symm ▸ hvR_WR)
    rw [Submodule.mem_span_range_iff_exists_fun] at hvR_span
    rcases hvR_span with ⟨α, hα⟩
    let B : ℝ := 1 + ∑ j : Fin r, ∑ g ∈ Gpos, |∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ)|
    have hB_pos : 0 < B := by
      have hnn : 0 ≤ ∑ j : Fin r, ∑ g ∈ Gpos, |∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    let δ : ℝ := (-u) / (2 * B)
    have hδ_pos : 0 < δ := div_pos hpos_eps (by linarith)
    have hex_q : ∀ j : Fin r, ∃ qj : ℚ, |((qj : ℝ) - α j)| < δ := fun j => by
      obtain ⟨qj, h1, h2⟩ := exists_rat_btwn (show α j - δ < α j + δ by linarith)
      exact ⟨qj, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hex_q
    let vQ : Fin n → ℚ := ∑ j : Fin r, q j • (bWQ j).1
    have hvQ_WQ : vQ ∈ WQ := Submodule.sum_mem WQ fun j _ => WQ.smul_mem (q j) (bWQ j).2
    have hvQ_G₀ : ∀ h ∈ G₀, ∑ i : Fin n, vQ i * (h i : ℚ) = 0 := fun h hh => by
      rw [LinearMap.mem_ker] at hvQ_WQ
      exact congrFun hvQ_WQ ⟨h, hh⟩
    have hvQ_Gpos : ∀ g ∈ Gpos, 0 < ∑ i : Fin n, (vQ i : ℝ) * (g i : ℝ) := by
      intro g hg
      have hdiff : |∑ i : Fin n, (vQ i : ℝ) * (g i : ℝ) - ∑ i : Fin n, vR i * (g i : ℝ)| ≤
          δ * B := by
        have hsub : ∑ i : Fin n, (vQ i : ℝ) * (g i : ℝ) - ∑ i : Fin n, vR i * (g i : ℝ) =
            ∑ j : Fin r, ((q j : ℝ) - α j) * (∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          have hvQ_i : ∀ i, (vQ i : ℝ) = ∑ j : Fin r, (q j : ℝ) * ((bWQ j).1 i : ℝ) := fun i => by
            dsimp [vQ]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl
          have hvR_i : ∀ i, vR i = ∑ j : Fin r, α j * ((bWQ j).1 i : ℝ) := fun i => by
            rw [← hα]; simp [castQR, Finset.sum_apply]
          simp_rw [hvQ_i, hvR_i, ← sub_mul, ← Finset.sum_sub_distrib, ← sub_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsub]
        calc |∑ j : Fin r, ((q j : ℝ) - α j) * (∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ))|
            ≤ ∑ j : Fin r, |((q j : ℝ) - α j) * (∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin r, |(q j : ℝ) - α j| * |∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ)| := by
              refine Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j : Fin r, δ * |∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ)| := by
              refine Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (hq j).le (abs_nonneg _)
          _ = δ * ∑ j : Fin r, |∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ)| := by
              rw [Finset.mul_sum]
          _ ≤ δ * B := by
              refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
              have hle1 : ∑ j : Fin r, |∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g i : ℝ)| ≤
                  ∑ j : Fin r, ∑ g' ∈ Gpos, |∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g' i : ℝ)| :=
                Finset.sum_le_sum fun j _ =>
                  Finset.single_le_sum
                    (f := fun g' => |∑ i : Fin n, ((bWQ j).1 i : ℝ) * (g' i : ℝ)|)
                    (fun g' _ => abs_nonneg _) hg
              dsimp [B]
              linarith
      have hδB : δ * B = (-u) / 2 := by
        dsimp [δ]
        field_simp [hB_pos.ne']
      rw [hδB] at hdiff
      have hlow := (abs_sub_le_iff.mp hdiff).2
      have hgt := hvR_Gpos g hg
      linarith
    -- Step 4: Clear denominators of `vQ` to build `w : (Fin n → ℤ) →+ ℤ`.
    let D : ℕ := ∏ i : Fin n, (vQ i).den
    have hDpos : 0 < D := Finset.prod_pos fun i _ => (vQ i).den_pos
    have hvec : ∀ i : Fin n, ∃ wi : ℤ, (D : ℚ) * vQ i = (wi : ℚ) := fun i => by
      have hdvd : (vQ i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (vQ j).den) (Finset.mem_univ i)
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (vQ i).num, ?_⟩
      rw [hk, Nat.cast_mul, mul_comm ((vQ i).den : ℚ) (k : ℚ), mul_assoc,
        mul_comm ((vQ i).den : ℚ), Rat.mul_den_eq_num]
      push_cast; ring
    choose wVec hwVec using hvec
    let w : (Fin n → ℤ) →+ ℤ :=
      { toFun := fun x => ∑ i : Fin n, wVec i * x i
        map_zero' := by simp
        map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib] }
    have hw_G₀ : ∀ h ∈ G₀, w h = 0 := fun h hh => by
      have hq : ((w h : ℤ) : ℚ) = 0 := by
        dsimp [w]
        push_cast
        have h1 : ∑ i : Fin n, (wVec i : ℚ) * (h i : ℚ) =
            (D : ℚ) * ∑ i : Fin n, vQ i * (h i : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [← hwVec i, mul_assoc]
        rw [h1, hvQ_G₀ h hh, mul_zero]
      exact_mod_cast hq
    have hw_Gpos : ∀ g ∈ Gpos, 0 < w g := fun g hg => by
      have hR : (0 : ℝ) < (w g : ℝ) := by
        dsimp [w]
        push_cast
        have h1 : ∑ i : Fin n, (wVec i : ℝ) * (g i : ℝ) =
            (D : ℝ) * ∑ i : Fin n, (vQ i : ℝ) * (g i : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by
            have hr := congrArg (fun q : ℚ => (q : ℝ)) (hwVec i)
            push_cast at hr
            rw [← hr, mul_assoc]
        rw [h1]
        exact mul_pos (Nat.cast_pos.mpr hDpos) (hvQ_Gpos g hg)
      exact_mod_cast hR
    have hw_nonneg : ∀ s ∈ M, 0 ≤ w s := by
      intro s hs
      rw [← hG] at hs
      refine AddSubmonoid.closure_induction (motive := fun x _ => 0 ≤ w x) ?_
        (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact add_nonneg hx hy) hs
      intro g hg
      by_cases hgU : g ∈ U
      · rw [hw_G₀ g (Finset.mem_filter.mpr ⟨hg, hgU⟩)]
      · exact (hw_Gpos g (Finset.mem_filter.mpr ⟨hg, hgU⟩)).le
    have hw_U : ∀ u ∈ U, w u = 0 := fun u hu => by
      have h1 := hw_nonneg u hu.1
      have h2 := hw_nonneg (-u) hu.2
      rw [map_neg] at h2
      omega
    have hw_iff : ∀ s ∈ M, w s = 0 ↔ s ∈ U := by
      intro s hs
      refine ⟨fun hws => ?_, fun hsU => hw_U s hsU⟩
      rw [← hG] at hs
      have hclaim : ∀ x ∈ AddSubmonoid.closure (G : Set (Fin n → ℤ)), w x = 0 → x ∈ U := by
        intro x hx
        refine AddSubmonoid.closure_induction (motive := fun y _ => w y = 0 → y ∈ U)
          ?_ (fun _ => U.zero_mem) ?_ hx
        · intro g hg hwg
          by_contra hgU
          have hpos := hw_Gpos g (Finset.mem_filter.mpr ⟨hg, hgU⟩)
          omega
        · intro x y hx' hy' ihx ihy hxy
          rw [map_add] at hxy
          have hx0 : 0 ≤ w x := hw_nonneg x (hG ▸ hx')
          have hy0 : 0 ≤ w y := hw_nonneg y (hG ▸ hy')
          exact U.add_mem (ihx (by omega)) (ihy (by omega))
      exact hclaim s hs hws
    exact ⟨w, hw_U, hw_nonneg, hw_iff⟩

private lemma monoid_fiber_contraction {n : ℕ} {M : AddSubmonoid (Fin n → ℤ)}
    {aZ : Fin n → ℤ} (haU : aZ ∈ unitSubgroup M)
    (w : (Fin n → ℤ) →+ ℤ)
    (hwU : ∀ u ∈ unitSubgroup M, w u = 0)
    (hw0 : ∀ s ∈ M, 0 ≤ w s)
    (hwIff : ∀ s ∈ M, w s = 0 ↔ s ∈ unitSubgroup M)
    (z : ℂ) :
    ∃ H : ContinuousMap.Homotopy
        ((unitTorusToFiber M ⟨aZ, haU⟩ z).comp (fiberToUnitTorus M ⟨aZ, haU⟩ z))
        (ContinuousMap.id (MonoidFiber M ⟨aZ, haU.1⟩ z)),
      (∀ (t : unitInterval) (χ : MonoidFiber M ⟨aZ, haU.1⟩ z) (s : M),
        (H (t, χ)).1.1 s = ((t : ℝ) : ℂ) ^ (w s.1).toNat * χ.1.1 s) ∧
      (∀ (t : unitInterval) (ψ : UnitTorusFiber M ⟨aZ, haU⟩ z),
        H (t, unitTorusToFiber M ⟨aZ, haU⟩ z ψ) =
          unitTorusToFiber M ⟨aZ, haU⟩ z ψ) := by
  classical
  let H : ContinuousMap.Homotopy
      ((unitTorusToFiber M ⟨aZ, haU⟩ z).comp (fiberToUnitTorus M ⟨aZ, haU⟩ z))
      (ContinuousMap.id (MonoidFiber M ⟨aZ, haU.1⟩ z)) :=
    { toFun := fun p =>
        ⟨⟨fun s => ((p.1 : ℝ) : ℂ) ^ (w s.1).toNat * p.2.1.1 s,
          by simp [p.2.1.2.1],
          by
            intro x y
            dsimp only
            have hadd : (w (x + y).1).toNat = (w x.1).toNat + (w y.1).toNat := by
              rw [AddSubmonoid.coe_add, map_add]
              exact Int.toNat_add (hw0 x.1 x.2) (hw0 y.1 y.2)
            rw [hadd, pow_add, p.2.1.2.2 x y]
            ring⟩,
          by
            change ((p.1 : ℝ) : ℂ) ^ (w aZ).toNat * p.2.1.1 ⟨aZ, haU.1⟩ = z
            rw [hwU aZ haU, Int.toNat_zero, pow_zero, one_mul, p.2.2]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun s => ?_) _) _
        have h1 : Continuous (fun p : unitInterval × MonoidFiber M ⟨aZ, haU.1⟩ z =>
            ((p.1 : ℝ) : ℂ) ^ (w s.1).toNat) :=
          ((Complex.continuous_ofReal.comp continuous_subtype_val).comp continuous_fst).pow _
        have h2 : Continuous (fun p : unitInterval × MonoidFiber M ⟨aZ, haU.1⟩ z => p.2.1.1 s) :=
          (continuous_apply s).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
        exact h1.mul h2
      map_zero_left := fun χ => by
        apply Subtype.ext; apply Subtype.ext; funext s
        change ((0 : ℝ) : ℂ) ^ (w s.1).toNat * χ.1.1 s =
          if hs : s.1 ∈ unitSubgroup M then χ.1.1 ⟨s.1, hs.1⟩ else 0
        rw [Complex.ofReal_zero]
        by_cases hs : s.1 ∈ unitSubgroup M
        · rw [dif_pos hs, hwU s.1 hs, Int.toNat_zero, pow_zero, one_mul]
        · rw [dif_neg hs]
          have hpos : 0 < w s.1 := lt_of_le_of_ne (hw0 s.1 s.2)
            (fun h => hs ((hwIff s.1 s.2).mp h.symm))
          have hnat : (w s.1).toNat ≠ 0 := by omega
          rw [zero_pow hnat, zero_mul]
      map_one_left := fun χ => by
        apply Subtype.ext; apply Subtype.ext; funext s
        change ((1 : ℝ) : ℂ) ^ (w s.1).toNat * χ.1.1 s = χ.1.1 s
        simp }
  refine ⟨H, fun _ _ _ => rfl, fun t ψ => ?_⟩
  apply Subtype.ext; apply Subtype.ext; funext s
  change ((t : ℝ) : ℂ) ^ (w s.1).toNat *
      (if hs : s.1 ∈ unitSubgroup M then ψ.1.1 ⟨s.1, hs⟩ else 0) =
    if hs : s.1 ∈ unitSubgroup M then ψ.1.1 ⟨s.1, hs⟩ else 0
  by_cases hs : s.1 ∈ unitSubgroup M
  · rw [dif_pos hs, hwU s.1 hs, Int.toNat_zero, pow_zero, one_mul]
  · rw [dif_neg hs, mul_zero]



/-! ### Part 3b: Unit torus lattice splitting, homotopy invariance, permutation monodromy, and DFT -/

private lemma unitSubgroup_split {n : ℕ} {M : AddSubmonoid (Fin n → ℤ)}
    {a : Fin n → ℕ} (ha : a ≠ 0)
    (haU : (fun i : Fin n => (a i : ℤ)) ∈ unitSubgroup M) :
    ∃ (d m : ℕ) (_ : 0 < d)
      (eU : (unitSubgroup M).toIntSubmodule ≃ₗ[ℤ] ℤ × (Fin m → ℤ)),
      eU ⟨fun i => (a i : ℤ), haU⟩ = ((d : ℤ), 0) := by
  classical
  let U := unitSubgroup M
  let aZ : Fin n → ℤ := fun i => (a i : ℤ)
  have hex_i : ∃ i₀ : Fin n, a i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  rcases hex_i with ⟨i₀, hi₀⟩
  have hi₀_pos : 0 < a i₀ := Nat.pos_of_ne_zero hi₀
  let Dset : Finset ℕ := (Finset.Icc 1 (a i₀)).filter (fun d => ∃ u ∈ U, (d : ℤ) • u = aZ)
  have h1mem : 1 ∈ Dset := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_refl 1, hi₀_pos⟩, ⟨aZ, haU, by simp⟩⟩
  have hDne : Dset.Nonempty := ⟨1, h1mem⟩
  let d : ℕ := Dset.max' hDne
  have hd_mem : d ∈ Dset := Finset.max'_mem Dset hDne
  have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_mem).1).1
  obtain ⟨e₁, he₁U, he₁_eq⟩ := (Finset.mem_filter.mp hd_mem).2
  have hd_max : ∀ (k : ℕ) (u : Fin n → ℤ), 0 < k → u ∈ U → (k : ℤ) • u = aZ → k ≤ d := by
    intro k u hk hu hku
    have hki : (k : ℤ) * u i₀ = (a i₀ : ℤ) := by
      have := congrFun hku i₀
      simpa [aZ] using this
    have hui_pos : 0 < u i₀ := by
      by_contra hle
      push Not at hle
      have hnonpos : (k : ℤ) * u i₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hle
      have hpos : (0 : ℤ) < (a i₀ : ℤ) := Nat.cast_pos.mpr hi₀_pos
      omega
    have hk_le : k ≤ a i₀ := by
      have h1 : (k : ℤ) * 1 ≤ (k : ℤ) * u i₀ :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg k)
      rw [mul_one, hki] at h1
      exact_mod_cast h1
    exact Finset.le_max' Dset k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hk_le⟩, ⟨u, hu, hku⟩⟩)
  -- Primitivity of `e₁` in `U`: if `k • u = c • e₁` (`k ≠ 0`), then `u ∈ ℤ · e₁`.
  let Umod := U.toIntSubmodule
  let e₁M : Umod := ⟨e₁, he₁U⟩
  let spanE : Submodule ℤ Umod := Submodule.span ℤ ({e₁M} : Set Umod)
  have hprim : ∀ (k c : ℤ) (u : Umod), k ≠ 0 → k • u = c • e₁M → u ∈ spanE := by
    intro k c u hk hku
    let g : ℕ := Int.gcd k c
    have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left c hk
    have hgk : (g : ℤ) ∣ k := Int.gcd_dvd_left k c
    have hgc : (g : ℤ) ∣ c := Int.gcd_dvd_right k c
    rcases hgk with ⟨k', hk'⟩
    rcases hgc with ⟨c', hc'⟩
    have hk'_ne : k' ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk'; exact hk hk'
    have hcop : Int.gcd k' c' = 1 := by
      have hmul : g * Int.gcd k' c' = g := by
        calc g * Int.gcd k' c' = Int.natAbs (g : ℤ) * Int.gcd k' c' := by simp
          _ = Int.gcd ((g : ℤ) * k') ((g : ℤ) * c') := (Int.gcd_mul_left (g : ℤ) k' c').symm
          _ = g := by rw [← hk', ← hc']
      have := Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)
      exact this
    have hk'u : k' • u.1 = c' • e₁ := by
      funext i
      have hi := congrFun (congrArg Subtype.val hku) i
      rw [SetLike.val_smul, SetLike.val_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hk', hc'] at hi
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hgi : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      exact mul_left_cancel₀ hgi (by linear_combination hi)
    -- Bézout: `r * k' + s * c' = 1`, so `e₁ = k' • (r • e₁ + s • u)`.
    have hbez : (1 : ℤ) = k' * Int.gcdA k' c' + c' * Int.gcdB k' c' := by
      have h := Int.gcd_eq_gcd_ab k' c'
      rw [hcop] at h
      exact_mod_cast h
    let v : Fin n → ℤ := Int.gcdA k' c' • e₁ + Int.gcdB k' c' • u.1
    have hvU : v ∈ U := U.add_mem (U.zsmul_mem he₁U _) (U.zsmul_mem u.2 _)
    have hkv : k' • v = e₁ := by
      funext i
      have hi := congrFun hk'u i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      simp only [v, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have h1 : k' * (Int.gcdA k' c' * e₁ i + Int.gcdB k' c' * u.1 i) =
          (k' * Int.gcdA k' c' + c' * Int.gcdB k' c') * e₁ i := by
        linear_combination Int.gcdB k' c' * hi
      rw [h1, ← hbez, one_mul]
    have hnat_abs : k'.natAbs = 1 := by
      have habs_pos : 0 < k'.natAbs := Int.natAbs_pos.mpr hk'_ne
      have hle : d * k'.natAbs ≤ d := by
        by_cases hkpos : 0 ≤ k'
        · have hk'eq : (k'.natAbs : ℤ) = k' := Int.natAbs_of_nonneg hkpos
          refine hd_max (d * k'.natAbs) v (Nat.mul_pos hd_pos habs_pos) hvU ?_
          rw [Nat.cast_mul, mul_smul, hk'eq, hkv, he₁_eq]
        · have hk'eq : (k'.natAbs : ℤ) = -k' := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hkpos)
          refine hd_max (d * k'.natAbs) (-v) (Nat.mul_pos hd_pos habs_pos) (U.neg_mem hvU) ?_
          rw [Nat.cast_mul, mul_smul, hk'eq, neg_smul_neg, hkv, he₁_eq]
      have hle1 : k'.natAbs ≤ 1 := by nlinarith
      omega
    have hk'pm : k' = 1 ∨ k' = -1 := Int.natAbs_eq_iff.mp hnat_abs
    rw [Submodule.mem_span_singleton]
    rcases hk'pm with rfl | rfl
    · refine ⟨c', Subtype.ext ?_⟩
      simpa using hk'u.symm
    · refine ⟨-c', Subtype.ext ?_⟩
      have : -u.1 = c' • e₁ := by simpa using hk'u
      have hneg : u.1 = -(c' • e₁) := neg_eq_iff_eq_neg.mp this
      simpa [neg_smul] using hneg.symm
  -- Quotient `Q = Umod ⧸ spanE` is finitely generated and torsion-free over `ℤ`, hence free!
  let Q := Umod ⧸ spanE
  have : Module.Finite ℤ Umod := inferInstance
  have : Module.Finite ℤ Q := Module.Finite.quotient ℤ spanE
  have : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro k q hkq
    by_cases hk : k = 0
    · exact Or.inl hk
    · right
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective spanE q
      change Submodule.Quotient.mk (k • u) = (0 : Q) at hkq
      rw [Submodule.Quotient.mk_eq_zero] at hkq ⊢
      rw [Submodule.mem_span_singleton] at hkq
      rcases hkq with ⟨c, hc⟩
      exact hprim k c u hk hc.symm
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let m : ℕ := Module.finrank ℤ Q
  let bQ : Module.Basis (Fin m) ℤ Q := Module.finBasis ℤ Q
  have hex_lift : ∀ j : Fin m, ∃ v : Umod, Submodule.Quotient.mk v = bQ j := fun j =>
    Submodule.Quotient.mk_surjective spanE (bQ j)
  choose v hv using hex_lift
  have he₁_ne : e₁M ≠ 0 := by
    intro h0
    have hval : e₁ = 0 := congrArg Subtype.val h0
    rw [hval, smul_zero] at he₁_eq
    have h0i := congrFun he₁_eq i₀
    simp only [Pi.zero_apply, aZ] at h0i
    exact hi₀ (by exact_mod_cast h0i.symm)
  have he₁_inj : ∀ c : ℤ, c • e₁M = 0 → c = 0 := by
    intro c hc
    by_contra hc0
    have hval : c • e₁ = 0 := congrArg Subtype.val hc
    have h0 : e₁ = 0 := by
      funext i
      have hi := congrFun hval i
      simp only [Pi.smul_apply, zsmul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hc0
    exact he₁_ne (Subtype.ext h0)
  let bwd : (ℤ × (Fin m → ℤ)) →ₗ[ℤ] Umod :=
    { toFun := fun p => p.1 • e₁M + ∑ j : Fin m, p.2 j • v j
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r p => by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add,
          Finset.smul_sum, smul_smul, smul_eq_mul] }
  have hex_coord : ∀ u : Umod, ∃! c : ℤ,
      u - ∑ j : Fin m, bQ.repr (Submodule.Quotient.mk u) j • v j = c • e₁M := by
    intro u
    have hmem : u - ∑ j : Fin m, bQ.repr (Submodule.Quotient.mk u) j • v j ∈ spanE := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ spanE (u - ∑ j : Fin m, bQ.repr (Submodule.Quotient.mk u) j • v j) = 0
      rw [map_sub, map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hv]
      have hsr : ∑ j : Fin m, bQ.repr (Submodule.Quotient.mk u) j • bQ j =
          Submodule.Quotient.mk u := bQ.sum_repr (Submodule.Quotient.mk u)
      rw [hsr, sub_self]
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    refine ⟨c, hc.symm, fun c' hc' => ?_⟩
    have hsub : (c' - c) • e₁M = 0 := by
      rw [sub_smul, ← hc', hc, sub_self]
    exact sub_eq_zero.mp (he₁_inj _ hsub)
  let coord1 : Umod → ℤ := fun u => Classical.choose (hex_coord u)
  have hcoord1 : ∀ u : Umod,
      u - ∑ j : Fin m, bQ.repr (Submodule.Quotient.mk u) j • v j = coord1 u • e₁M := fun u =>
    (Classical.choose_spec (hex_coord u)).1
  have hcoord1_uniq : ∀ (u : Umod) (c : ℤ),
      u - ∑ j : Fin m, bQ.repr (Submodule.Quotient.mk u) j • v j = c • e₁M → c = coord1 u :=
    fun u c hc => (Classical.choose_spec (hex_coord u)).2 c hc
  let fwd : Umod →ₗ[ℤ] (ℤ × (Fin m → ℤ)) :=
    { toFun := fun u => (coord1 u, fun j => bQ.repr (Submodule.Quotient.mk u) j)
      map_add' := fun u₁ u₂ => by
        refine Prod.ext ?_ ?_
        · symm
          apply hcoord1_uniq
          rw [Submodule.Quotient.mk_add, map_add]
          simp only [Finsupp.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          have h1 := hcoord1 u₁
          have h2 := hcoord1 u₂
          calc (u₁ + u₂) - ((∑ j : Fin m, (bQ.repr (Submodule.Quotient.mk u₁)) j • v j) +
                  ∑ j : Fin m, (bQ.repr (Submodule.Quotient.mk u₂)) j • v j)
              = (u₁ - ∑ j : Fin m, (bQ.repr (Submodule.Quotient.mk u₁)) j • v j) +
                  (u₂ - ∑ j : Fin m, (bQ.repr (Submodule.Quotient.mk u₂)) j • v j) := by abel
            _ = coord1 u₁ • e₁M + coord1 u₂ • e₁M := by rw [h1, h2]
            _ = (coord1 u₁ + coord1 u₂) • e₁M := by rw [add_smul]
        · funext j
          rw [Submodule.Quotient.mk_add, map_add]; rfl
      map_smul' := fun r u => by
        refine Prod.ext ?_ ?_
        · symm
          apply hcoord1_uniq
          rw [Submodule.Quotient.mk_smul, map_smul]
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          have h1 := congrArg (r • ·) (hcoord1 u)
          simp only [smul_sub, Finset.smul_sum, smul_smul] at h1
          exact h1
        · funext j
          rw [Submodule.Quotient.mk_smul, map_smul]; rfl }
  have hLR : ∀ p : ℤ × (Fin m → ℤ), fwd (bwd p) = p := by
    rintro ⟨c, y⟩
    have hq : Submodule.Quotient.mk (bwd (c, y)) = ∑ j : Fin m, y j • bQ j := by
      change Submodule.mkQ spanE (c • e₁M + ∑ j : Fin m, y j • v j) = _
      rw [map_add, map_smul, map_sum]
      have h0 : Submodule.mkQ spanE e₁M = 0 :=
        (Submodule.Quotient.mk_eq_zero spanE).mpr (Submodule.subset_span (Set.mem_singleton _))
      rw [h0, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => by rw [map_smul, Submodule.mkQ_apply, hv j]
    have hrepr : ∀ j : Fin m, bQ.repr (Submodule.Quotient.mk (bwd (c, y))) j = y j := by
      intro j
      rw [hq, map_sum]
      simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Prod.ext ?_ (funext hrepr)
    symm
    apply hcoord1_uniq
    have hsum : ∑ j : Fin m, bQ.repr (Submodule.Quotient.mk (bwd (c, y))) j • v j =
        ∑ j : Fin m, y j • v j := Finset.sum_congr rfl fun j _ => by rw [hrepr j]
    rw [hsum]
    dsimp [bwd]
    abel
  have hRL : ∀ u : Umod, bwd (fwd u) = u := by
    intro u
    dsimp [fwd, bwd]
    rw [← hcoord1 u]
    abel
  let eU : Umod ≃ₗ[ℤ] ℤ × (Fin m → ℤ) :=
    LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hLR) (LinearMap.ext hRL)
  have heU_aZ : eU ⟨aZ, haU⟩ = ((d : ℤ), 0) := by
    apply eU.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    change aZ = ((d : ℤ) • e₁M + ∑ j : Fin m, (0 : ℤ) • v j).1
    simp only [zero_smul, Finset.sum_const_zero, add_zero, SetLike.val_smul]
    exact he₁_eq.symm
  exact ⟨d, m, hd_pos, eU, heU_aZ⟩

private lemma exists_canonical_alpha {n d m : ℕ} {M : AddSubmonoid (Fin n → ℤ)}
    (eU : (unitSubgroup M).toIntSubmodule ≃ₗ[ℤ] ℤ × (Fin m → ℤ)) :
    ∃ α : (Fin n → ℤ) →+ ℝ,
      ∀ u : unitSubgroup M, α u.1 = ((eU u).1 : ℝ) / (d : ℝ) := by
  classical
  let Umod := (unitSubgroup M).toIntSubmodule
  let bVec : Option (Fin m) → (Fin n → ℚ) := fun o =>
    match o with
    | none => fun i => ((eU.symm (1, 0)).1 i : ℚ)
    | some j => fun i => ((eU.symm (0, Pi.single j 1)).1 i : ℚ)
  have hb_li : LinearIndependent ℚ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ o : Option (Fin m), (c o).den
    have hDpos : 0 < D := Finset.prod_pos fun o _ => (c o).den_pos
    have hci : ∀ o : Option (Fin m), ∃ K : ℤ, (D : ℚ) * c o = (K : ℚ) := fun o => by
      have hdvd : (c o).den ∣ D := Finset.dvd_prod_of_mem (fun x => (c x).den) (Finset.mem_univ o)
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (c o).num, ?_⟩
      rw [hk, Nat.cast_mul, mul_comm ((c o).den : ℚ) (k : ℚ), mul_assoc,
        mul_comm ((c o).den : ℚ), Rat.mul_den_eq_num]
      push_cast; ring
    choose K hK using hci
    have hZ : K none • (eU.symm (1, 0)) + ∑ j : Fin m, K (some j) • (eU.symm (0, Pi.single j 1)) = 0 := by
      apply Subtype.ext
      funext i
      have hqi := congrFun (congrArg (fun x => (D : ℚ) • x) hc) i
      rw [smul_zero, Fintype.sum_option] at hqi
      simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.zero_apply, smul_eq_mul,
        mul_add, Finset.mul_sum, bVec] at hqi
      have h1 : (D : ℚ) * (c none * ((eU.symm (1, 0)).1 i : ℚ)) =
          (K none : ℚ) * ((eU.symm (1, 0)).1 i : ℚ) := by rw [← mul_assoc, hK none]
      have h2 : ∑ j : Fin m, (D : ℚ) * (c (some j) * ((eU.symm (0, Pi.single j 1)).1 i : ℚ)) =
          ∑ j : Fin m, (K (some j) : ℚ) * ((eU.symm (0, Pi.single j 1)).1 i : ℚ) :=
        Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hK (some j)]
      rw [h1, h2] at hqi
      have hq_cast : ((K none * (eU.symm (1, 0)).1 i +
          ∑ j : Fin m, K (some j) * (eU.symm (0, Pi.single j 1)).1 i : ℤ) : ℚ) = 0 := by
        push_cast; exact hqi
      have hZ_i : K none * (eU.symm (1, 0)).1 i +
          ∑ j : Fin m, K (some j) * (eU.symm (0, Pi.single j 1)).1 i = 0 := by
        exact_mod_cast hq_cast
      simpa [Submodule.coe_sum, Finset.sum_apply] using hZ_i
    have hpair : (K none, fun j : Fin m => K (some j)) = (0 : ℤ × (Fin m → ℤ)) := by
      have h := congrArg eU hZ
      rw [map_add, map_smul, map_sum, map_zero, LinearEquiv.apply_symm_apply] at h
      simp only [map_smul, LinearEquiv.apply_symm_apply] at h
      refine Prod.ext ?_ ?_
      · have h1 := congrArg Prod.fst h
        rw [Prod.fst_add, Prod.smul_fst, Prod.fst_sum] at h1
        simpa using h1
      · funext j
        have h2 := congrFun (congrArg Prod.snd h) j
        rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Finset.sum_apply] at h2
        simpa [Pi.single_apply] using h2
    intro o
    have hK0 : K o = 0 := by
      cases o with
      | none => exact congrArg Prod.fst hpair
      | some j => exact congrFun (congrArg Prod.snd hpair) j
    have hDc : (D : ℚ) * c o = 0 := by rw [hK o, hK0, Int.cast_zero]
    exact (mul_eq_zero.mp hDc).resolve_left (Nat.cast_ne_zero.mpr hDpos.ne')
  let bS := Module.Basis.span hb_li
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℚ (Set.range bVec))
  let proj : (Fin n → ℚ) →ₗ[ℚ] Submodule.span ℚ (Set.range bVec) :=
    Submodule.projectionOnto _ _ hW
  let coord0 : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => (bS.repr (proj x) none) / (d : ℚ)
      map_add' := fun x y => by simp [add_div]
      map_smul' := fun r x => by simp [mul_div_assoc] }
  have hcoord0_none : coord0 (bVec none) = (1 : ℚ) / (d : ℚ) := by
    have hmem : bVec none ∈ Submodule.span ℚ (Set.range bVec) := Submodule.subset_span ⟨none, rfl⟩
    have hp : proj (bVec none) = ⟨bVec none, hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨_, hmem⟩
    have hb : bS none = ⟨bVec none, hmem⟩ := by simp [bS]
    change (bS.repr (proj (bVec none)) none) / (d : ℚ) = 1 / (d : ℚ)
    rw [hp, ← hb, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hcoord0_some : ∀ j : Fin m, coord0 (bVec (some j)) = 0 := by
    intro j
    have hmem : bVec (some j) ∈ Submodule.span ℚ (Set.range bVec) :=
      Submodule.subset_span ⟨some j, rfl⟩
    have hp : proj (bVec (some j)) = ⟨bVec (some j), hmem⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨_, hmem⟩
    have hb : bS (some j) = ⟨bVec (some j), hmem⟩ := by simp [bS]
    change (bS.repr (proj (bVec (some j))) none) / (d : ℚ) = 0
    rw [hp, ← hb, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by simp), zero_div]
  let α : (Fin n → ℤ) →+ ℝ :=
    { toFun := fun x => (coord0 (fun i => (x i : ℚ)) : ℝ)
      map_zero' := by
        have h0 : (fun i : Fin n => ((0 : Fin n → ℤ) i : ℚ)) = 0 := by funext i; simp
        rw [h0, map_zero, Rat.cast_zero]
      map_add' := fun x y => by
        have ha : (fun i : Fin n => ((x + y) i : ℚ)) =
            (fun i => (x i : ℚ)) + (fun i => (y i : ℚ)) := by funext i; simp
        rw [ha, map_add, Rat.cast_add] }
  refine ⟨α, fun u => ?_⟩
  have hu_eq : u = (eU u).1 • eU.symm (1, 0) +
      ∑ j : Fin m, (eU u).2 j • eU.symm (0, Pi.single j 1) := by
    apply eU.injective
    rw [map_add, map_smul, map_sum, LinearEquiv.apply_symm_apply]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.smul_fst, Prod.fst_sum]; simp
    · funext k
      rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
      simp [Pi.single_apply]
  have hu_val : (fun i => (u.1 i : ℚ)) = ((eU u).1 : ℚ) • bVec none +
      ∑ j : Fin m, ((eU u).2 j : ℚ) • bVec (some j) := by
    funext i
    have hi := congrFun (congrArg Subtype.val hu_eq) i
    rw [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul] at hi
    have hsum_i : (∑ x : Fin m, ((eU u).2 x • eU.symm (0, Pi.single x 1)).1 i) =
        ∑ x : Fin m, (eU u).2 x * (eU.symm (0, Pi.single x 1)).1 i :=
      Finset.sum_congr rfl fun x _ => by rw [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum_i] at hi
    rw [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hi]
    push_cast
    simp [bVec, smul_eq_mul]
  change (coord0 (fun i => (u.1 i : ℚ)) : ℝ) = ((eU u).1 : ℝ) / (d : ℝ)
  rw [hu_val, map_add, map_smul, map_sum, hcoord0_none]
  have hsum0 : ∑ j : Fin m, coord0 (((eU u).2 j : ℚ) • bVec (some j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [map_smul, hcoord0_some j, smul_zero]
  rw [hsum0, add_zero, smul_eq_mul, mul_one_div]
  push_cast
  rfl

private def zetaD (d : ℕ) (j : Fin d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ))

private lemma zetaD_ne_zero (d : ℕ) (j : Fin d) : zetaD d j ≠ 0 :=
  Complex.exp_ne_zero _

private lemma zetaD_pow (d : ℕ) (hd : 0 < d) (j : Fin d) : zetaD d j ^ d = 1 := by
  rw [zetaD, ← Complex.exp_nat_mul]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h : (d : ℂ) * (2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ)) =
      (j.val : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hd0]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma zetaD_injective (d : ℕ) (hd : 0 < d) : Function.Injective (zetaD d) := by
  intro j₁ j₂ h
  have hdiv : Complex.exp (2 * Real.pi * Complex.I * ((j₁.val : ℂ) - (j₂.val : ℂ)) / (d : ℂ)) = 1 := by
    have heq : 2 * Real.pi * Complex.I * ((j₁.val : ℂ) - (j₂.val : ℂ)) / (d : ℂ) =
        2 * Real.pi * Complex.I * (j₁.val : ℂ) / (d : ℂ) -
        2 * Real.pi * Complex.I * (j₂.val : ℂ) / (d : ℂ) := by ring
    rw [heq, Complex.exp_sub, show Complex.exp (2 * Real.pi * Complex.I * (j₁.val : ℂ) / (d : ℂ)) =
      zetaD d j₁ from rfl, show Complex.exp (2 * Real.pi * Complex.I * (j₂.val : ℂ) / (d : ℂ)) =
      zetaD d j₂ from rfl, h, div_self (zetaD_ne_zero d j₂)]
  rw [Complex.exp_eq_one_iff] at hdiv
  rcases hdiv with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : ((j₁.val : ℤ) - (j₂.val : ℤ) : ℂ) = (k * (d : ℤ) : ℂ) := by
    have h1 : (2 * Real.pi * Complex.I) * (((j₁.val : ℂ) - (j₂.val : ℂ)) / (d : ℂ)) =
        (2 * Real.pi * Complex.I) * (k : ℂ) := by
      linear_combination hk
    have h2 := mul_left_cancel₀ hpi h1
    have h3 := (div_eq_iff hd0).mp h2
    push_cast
    exact h3
  have hZ : (j₁.val : ℤ) - (j₂.val : ℤ) = k * (d : ℤ) := by exact_mod_cast hC
  have hj1 : (j₁.val : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr j₁.isLt
  have hj2 : (j₂.val : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr j₂.isLt
  have hk0 : k = 0 := by nlinarith
  rw [hk0, zero_mul] at hZ
  have hval : j₁.val = j₂.val := by omega
  exact Fin.ext hval

private lemma zetaD_mul_one (d : ℕ) (hd : 0 < d) [NeZero d] (j : Fin d) :
    Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) * zetaD d j = zetaD d (j + 1) := by
  rw [zetaD, zetaD, ← Complex.exp_add]
  have hsub : (2 * Real.pi * Complex.I / (d : ℂ) +
      2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ)) -
      2 * Real.pi * Complex.I * ((j + 1).val : ℂ) / (d : ℂ) =
      (((j.val + 1) / d : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hmod : (j + 1).val = (j.val + 1) % d := by
      have h1 : (1 : Fin d).val = 1 % d := Fin.val_one' d
      rw [Fin.val_add, h1, Nat.add_mod_mod]
    have hdiv : (j.val + 1) = d * ((j.val + 1) / d) + (j.val + 1) % d :=
      (Nat.div_add_mod (j.val + 1) d).symm
    have hdivC : (j.val : ℂ) + 1 - ((j + 1).val : ℂ) = (d : ℂ) * (((j.val + 1) / d : ℕ) : ℂ) := by
      rw [hmod]
      have hcast : ((j.val + 1 : ℕ) : ℂ) = ((d * ((j.val + 1) / d) + (j.val + 1) % d : ℕ) : ℂ) :=
        congrArg Nat.cast hdiv
      push_cast at hcast
      linear_combination hcast
    push_cast
    calc (2 * Real.pi * Complex.I / (d : ℂ) +
            2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ)) -
            2 * Real.pi * Complex.I * ((j + 1).val : ℂ) / (d : ℂ)
        = (2 * Real.pi * Complex.I * ((j.val : ℂ) + 1 - ((j + 1).val : ℂ))) / (d : ℂ) := by ring
      _ = (2 * Real.pi * Complex.I * ((d : ℂ) * (((j.val + 1) / d : ℕ) : ℂ))) / (d : ℂ) := by
          rw [hdivC]
      _ = (((j.val + 1) / d : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hd0]
  have hsum : 2 * Real.pi * Complex.I / (d : ℂ) +
      2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ) =
      2 * Real.pi * Complex.I * ((j + 1).val : ℂ) / (d : ℂ) +
      (((j.val + 1) / d : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    linear_combination hsub
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exists_unique_root_zetaD {d : ℕ} (hd : 0 < d) {z w : ℂ} (hz : z ≠ 0)
    (hw : w ^ d = z) :
    let w₀ := Complex.exp (Complex.log z / (d : ℂ))
    ∃! j : Fin d, w = zetaD d j * w₀ := by
  intro w₀
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hw₀_ne : w₀ ≠ 0 := Complex.exp_ne_zero _
  have hw₀_pow : w₀ ^ d = z := by
    dsimp [w₀]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd0, Complex.exp_log hz]
  have hw_ne : w ≠ 0 := by
    intro h0; rw [h0, zero_pow hd.ne'] at hw; exact hz hw.symm
  have hratio : (w / w₀) ^ d = 1 := by
    rw [div_pow, hw, hw₀_pow, div_self hz]
  have hlog : Complex.exp ((d : ℂ) * Complex.log (w / w₀)) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_log (div_ne_zero hw_ne hw₀_ne), hratio]
  rw [Complex.exp_eq_one_iff] at hlog
  rcases hlog with ⟨k, hk⟩
  let r : ℕ := (k % (d : ℤ)).toNat
  have hr_nonneg : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (Nat.cast_ne_zero.mpr hd.ne')
  have hr_lt : r < d := by
    have hlt := Int.emod_lt_of_pos k (Nat.cast_pos.mpr hd)
    omega
  refine ⟨⟨r, hr_lt⟩, ?_, ?_⟩
  · have hr_cast : (r : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hr_nonneg
    have hk_eq : k = (d : ℤ) * (k / (d : ℤ)) + (r : ℤ) := by
      rw [hr_cast]; linarith [Int.emod_add_mul_ediv k (d : ℤ)]
    have hlog_eq : Complex.log (w / w₀) =
        2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ) +
        (k / (d : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have hkC : (k : ℂ) = (d : ℂ) * ((k / (d : ℤ) : ℤ) : ℂ) + (r : ℂ) := by
        exact_mod_cast hk_eq
      have h1 : Complex.log (w / w₀) = (k : ℂ) * (2 * Real.pi * Complex.I) / (d : ℂ) :=
        eq_div_of_mul_eq hd0 (by linear_combination hk)
      rw [h1, hkC]
      field_simp [hd0]
      ring
    have hexp : w / w₀ = zetaD d ⟨r, hr_lt⟩ := by
      rw [← Complex.exp_log (div_ne_zero hw_ne hw₀_ne), hlog_eq, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, zetaD]
    exact (div_eq_iff hw₀_ne).mp hexp
  · intro j hj
    have heq : zetaD d j = zetaD d ⟨r, hr_lt⟩ := by
      have h1 : zetaD d j * w₀ = zetaD d ⟨r, hr_lt⟩ * w₀ := by
        rw [← hj]
        have hr_cast : (r : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hr_nonneg
        have hk_eq : k = (d : ℤ) * (k / (d : ℤ)) + (r : ℤ) := by
          rw [hr_cast]; linarith [Int.emod_add_mul_ediv k (d : ℤ)]
        have hkC : (k : ℂ) = (d : ℂ) * ((k / (d : ℤ) : ℤ) : ℂ) + (r : ℂ) := by
          exact_mod_cast hk_eq
        have h1' : Complex.log (w / w₀) = (k : ℂ) * (2 * Real.pi * Complex.I) / (d : ℂ) :=
          eq_div_of_mul_eq hd0 (by linear_combination hk)
        have hlog_eq : Complex.log (w / w₀) =
            2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ) +
            (k / (d : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
          rw [h1', hkC]; field_simp [hd0]; ring
        have hexp : w / w₀ = zetaD d ⟨r, hr_lt⟩ := by
          rw [← Complex.exp_log (div_ne_zero hw_ne hw₀_ne), hlog_eq, Complex.exp_add,
            Complex.exp_int_mul_two_pi_mul_I, mul_one, zetaD]
        exact (div_eq_iff hw₀_ne).mp hexp
      exact mul_right_cancel₀ hw₀_ne h1
    exact zetaD_injective d hd heq

/-- Homeomorphism `UnitTorusFiber M ⟨aZ, haU⟩ z ≃ₜ Fin d × (Fin m → ℂˣ)` intertwining the
canonical torus monodromy with the shift `(j, y) ↦ (j + 1, y)`. -/
private def unitTorusFiberHomeo {n d m : ℕ} {M : AddSubmonoid (Fin n → ℤ)}
    {aZ : Fin n → ℤ} (haU : aZ ∈ unitSubgroup M) (hd : 0 < d) [NeZero d]
    (eU : (unitSubgroup M).toIntSubmodule ≃ₗ[ℤ] ℤ × (Fin m → ℤ))
    (heU_aZ : eU ⟨aZ, haU⟩ = ((d : ℤ), 0))
    {z : ℂ} (hz : z ≠ 0) :
    UnitTorusFiber M ⟨aZ, haU⟩ z ≃ₜ Fin d × (Fin m → ℂˣ) := by
  let U := unitSubgroup M
  let w₀ : ℂ := Complex.exp (Complex.log z / (d : ℂ))
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hw₀_ne : w₀ ≠ 0 := Complex.exp_ne_zero _
  have hw₀_pow : w₀ ^ d = z := by
    dsimp [w₀]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd0, Complex.exp_log hz]
  let e₁ : U.toAddSubmonoid := ⟨(eU.symm (1, 0)).1, (eU.symm (1, 0)).2⟩
  let v : Fin m → U.toAddSubmonoid := fun k =>
    ⟨(eU.symm (0, Pi.single k 1)).1, (eU.symm (0, Pi.single k 1)).2⟩
  let vNeg : Fin m → U.toAddSubmonoid := fun k =>
    ⟨-(eU.symm (0, Pi.single k 1)).1, U.neg_mem (eU.symm (0, Pi.single k 1)).2⟩
  have he₁_pow : ∀ ψ : UnitTorusFiber M ⟨aZ, haU⟩ z, ψ.1.1 e₁ ^ d = z := by
    intro ψ
    have hpow : ∀ k : ℕ, ψ.1.1 ⟨(k : ℤ) • (eU.symm (1, 0)).1, U.zsmul_mem (eU.symm (1, 0)).2 _⟩ =
        ψ.1.1 e₁ ^ k := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero]
        have h0 : (⟨((0 : ℕ) : ℤ) • (eU.symm (1, 0)).1,
            U.zsmul_mem (eU.symm (1, 0)).2 _⟩ : U.toAddSubmonoid) = 0 := by
          apply Subtype.ext; simp
        rw [h0, ψ.1.2.1]
      | succ k ih =>
        have hadd : (⟨((k + 1 : ℕ) : ℤ) • (eU.symm (1, 0)).1,
            U.zsmul_mem (eU.symm (1, 0)).2 _⟩ : U.toAddSubmonoid) =
            ⟨(k : ℤ) • (eU.symm (1, 0)).1, U.zsmul_mem (eU.symm (1, 0)).2 _⟩ + e₁ := by
          apply Subtype.ext
          change ((k + 1 : ℕ) : ℤ) • (eU.symm (1, 0)).1 =
            (k : ℤ) • (eU.symm (1, 0)).1 + (eU.symm (1, 0)).1
          push_cast; rw [add_smul, one_smul]
        rw [hadd, ψ.1.2.2, ih, pow_succ]
    have hd_e1 : (d : ℤ) • (eU.symm (1, 0)).1 = aZ := by
      have h1 : (d : ℤ) • eU.symm (1, 0) = ⟨aZ, haU⟩ := by
        apply eU.injective
        rw [map_smul, LinearEquiv.apply_symm_apply, heU_aZ]
        ext <;> simp
      exact congrArg Subtype.val h1
    rw [← hpow d]
    convert ψ.2 using 2
    exact Subtype.ext hd_e1
  let jOf : UnitTorusFiber M ⟨aZ, haU⟩ z → Fin d := fun ψ =>
    Classical.choose (exists_unique_root_zetaD hd hz (he₁_pow ψ))
  have hjOf_spec : ∀ ψ, ψ.1.1 e₁ = zetaD d (jOf ψ) * w₀ := fun ψ =>
    (Classical.choose_spec (exists_unique_root_zetaD hd hz (he₁_pow ψ))).1
  have hjOf_uniq : ∀ (ψ : UnitTorusFiber M ⟨aZ, haU⟩ z) (j : Fin d),
      ψ.1.1 e₁ = zetaD d j * w₀ → j = jOf ψ := fun ψ j hj =>
    (Classical.choose_spec (exists_unique_root_zetaD hd hz (he₁_pow ψ))).2 j hj
  let yOf : UnitTorusFiber M ⟨aZ, haU⟩ z → (Fin m → ℂˣ) := fun ψ k =>
    { val := ψ.1.1 (v k)
      inv := ψ.1.1 (vNeg k)
      val_inv := by
        rw [← ψ.1.2.2]
        have h0 : v k + vNeg k = 0 := by
          apply Subtype.ext
          change (eU.symm (0, Pi.single k 1)).1 + -(eU.symm (0, Pi.single k 1)).1 = 0
          exact add_neg_cancel _
        rw [h0, ψ.1.2.1]
      inv_val := by
        rw [← ψ.1.2.2]
        have h0 : vNeg k + v k = 0 := by
          apply Subtype.ext
          change -(eU.symm (0, Pi.single k 1)).1 + (eU.symm (0, Pi.single k 1)).1 = 0
          exact neg_add_cancel _
        rw [h0, ψ.1.2.1] }
  let toFun : UnitTorusFiber M ⟨aZ, haU⟩ z → Fin d × (Fin m → ℂˣ) := fun ψ => (jOf ψ, yOf ψ)
  let invFun : Fin d × (Fin m → ℂˣ) → UnitTorusFiber M ⟨aZ, haU⟩ z := fun p =>
    ⟨⟨fun u =>
        (zetaD d p.1 * w₀) ^ (eU ⟨u.1, u.2⟩).1 *
          ∏ k : Fin m, ((p.2 k : ℂˣ) : ℂ) ^ (eU ⟨u.1, u.2⟩).2 k,
      by
        have h0 : eU ⟨0, U.zero_mem⟩ = (0, 0) := map_zero eU
        simp [h0],
      by
        intro x y
        have hadd : eU ⟨(x + y).1, (x + y).2⟩ = eU ⟨x.1, x.2⟩ + eU ⟨y.1, y.2⟩ := map_add eU _ _
        simp only [hadd, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        have hne : zetaD d p.1 * w₀ ≠ 0 := mul_ne_zero (zetaD_ne_zero d p.1) hw₀_ne
        rw [zpow_add₀ hne]
        have hprod : ∏ k : Fin m, ((p.2 k : ℂˣ) : ℂ) ^ ((eU ⟨x.1, x.2⟩).2 k + (eU ⟨y.1, y.2⟩).2 k) =
            (∏ k : Fin m, ((p.2 k : ℂˣ) : ℂ) ^ (eU ⟨x.1, x.2⟩).2 k) *
              (∏ k : Fin m, ((p.2 k : ℂˣ) : ℂ) ^ (eU ⟨y.1, y.2⟩).2 k) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => zpow_add₀ (Units.ne_zero (p.2 k)) _ _
        rw [hprod]
        ring⟩,
      by
        dsimp only
        rw [heU_aZ]
        simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one, zpow_natCast,
          mul_pow, zetaD_pow d hd p.1, hw₀_pow, one_mul]⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro ψ
    apply Subtype.ext; apply Subtype.ext; funext u
    have hψ_zpow : ∀ (x : U.toAddSubmonoid) (c : ℤ),
        ψ.1.1 ⟨c • x.1, U.zsmul_mem x.2 c⟩ = (ψ.1.1 x) ^ c := by
      intro x c
      have hψ_ne : ψ.1.1 x ≠ 0 := by
        have h1 : ψ.1.1 x * ψ.1.1 ⟨-x.1, U.neg_mem x.2⟩ = 1 := by
          rw [← ψ.1.2.2]
          convert ψ.1.2.1 using 2
          apply Subtype.ext; simp
        exact left_ne_zero_of_mul_eq_one h1
      have hnat : ∀ k : ℕ, ψ.1.1 ⟨(k : ℤ) • x.1, U.zsmul_mem x.2 k⟩ = ψ.1.1 x ^ k := by
        intro k
        induction k with
        | zero =>
          rw [pow_zero]
          have h0 : (⟨((0 : ℕ) : ℤ) • x.1, U.zsmul_mem x.2 _⟩ : U.toAddSubmonoid) = 0 := by
            apply Subtype.ext; simp
          rw [h0, ψ.1.2.1]
        | succ k ih =>
          have hadd : (⟨((k + 1 : ℕ) : ℤ) • x.1, U.zsmul_mem x.2 _⟩ : U.toAddSubmonoid) =
              ⟨(k : ℤ) • x.1, U.zsmul_mem x.2 _⟩ + x := by
            apply Subtype.ext
            change ((k + 1 : ℕ) : ℤ) • x.1 = (k : ℤ) • x.1 + x.1
            push_cast; rw [add_smul, one_smul]
          rw [hadd, ψ.1.2.2, ih, pow_succ]
      cases c with
      | ofNat k => simpa using hnat k
      | negSucc k =>
        have hmul : ψ.1.1 ⟨Int.negSucc k • x.1, U.zsmul_mem x.2 _⟩ *
            ψ.1.1 ⟨((k + 1 : ℕ) : ℤ) • x.1, U.zsmul_mem x.2 _⟩ = 1 := by
          rw [← ψ.1.2.2]
          have h0 : (⟨Int.negSucc k • x.1, U.zsmul_mem x.2 _⟩ : U.toAddSubmonoid) +
              ⟨((k + 1 : ℕ) : ℤ) • x.1, U.zsmul_mem x.2 _⟩ = 0 := by
            apply Subtype.ext
            change Int.negSucc k • x.1 + ((k + 1 : ℕ) : ℤ) • x.1 = 0
            have hz : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by
              rw [Int.negSucc_eq]; push_cast; ring
            rw [← add_smul, hz, zero_smul]
          rw [h0, ψ.1.2.1]
        rw [hnat (k + 1)] at hmul
        rw [zpow_negSucc]
        exact eq_inv_of_mul_eq_one_left hmul
    have hu_decomp : (⟨u.1, u.2⟩ : U.toIntSubmodule) =
        (eU ⟨u.1, u.2⟩).1 • eU.symm (1, 0) +
          ∑ k : Fin m, (eU ⟨u.1, u.2⟩).2 k • eU.symm (0, Pi.single k 1) := by
      apply eU.injective
      rw [map_add, map_smul, map_sum, LinearEquiv.apply_symm_apply]
      simp only [map_smul, LinearEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_add, Prod.smul_fst, Prod.fst_sum]; simp
      · funext k
        rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
        simp [Pi.single_apply]
    have hsum_hom : ∀ (s : Finset (Fin m)) (g : Fin m → U.toAddSubmonoid),
        ψ.1.1 (∑ k ∈ s, g k) = ∏ k ∈ s, ψ.1.1 (g k) := by
      intro s g
      refine Finset.induction_on s ?_ ?_
      · simp [ψ.1.2.1]
      · intro a s has ih
        rw [Finset.sum_insert has, Finset.prod_insert has, ψ.1.2.2, ih]
    have hu_eq_sub : u = ⟨(eU ⟨u.1, u.2⟩).1 • e₁.1, U.zsmul_mem e₁.2 _⟩ +
        ∑ k : Fin m, (⟨(eU ⟨u.1, u.2⟩).2 k • (v k).1, U.zsmul_mem (v k).2 _⟩ : U.toAddSubmonoid) := by
      apply Subtype.ext
      have hv := congrArg Subtype.val hu_decomp
      simpa [Submodule.coe_sum, AddSubmonoid.coe_finsetSum, e₁, v] using hv
    change (zetaD d (jOf ψ) * w₀) ^ (eU ⟨u.1, u.2⟩).1 *
        ∏ k : Fin m, (ψ.1.1 (v k)) ^ (eU ⟨u.1, u.2⟩).2 k = ψ.1.1 u
    conv_rhs => rw [hu_eq_sub, ψ.1.2.2, hψ_zpow e₁, hsum_hom]
    rw [← hjOf_spec ψ]
    congr 1
    refine Finset.prod_congr rfl fun k _ => (hψ_zpow (v k) _).symm
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨j, y⟩
    refine Prod.ext ?_ ?_
    · symm
      apply hjOf_uniq
      change (zetaD d j * w₀) ^ (eU (eU.symm (1, 0))).1 *
          ∏ k : Fin m, ((y k : ℂˣ) : ℂ) ^ (eU (eU.symm (1, 0))).2 k = zetaD d j * w₀
      rw [LinearEquiv.apply_symm_apply]
      simp
    · funext k
      apply Units.ext
      change (zetaD d j * w₀) ^ (eU (eU.symm (0, Pi.single k 1))).1 *
          ∏ l : Fin m, ((y l : ℂˣ) : ℂ) ^ (eU (eU.symm (0, Pi.single k 1))).2 l = (y k : ℂ)
      rw [LinearEquiv.apply_symm_apply]
      simp [Pi.single_apply]
  have hcont_to : Continuous toFun := by
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_discrete_rng]
      intro j₀
      have hpre : jOf ⁻¹' {j₀} =
          ⋂ (j' ∈ Finset.univ.erase j₀),
            (fun ψ : UnitTorusFiber M ⟨aZ, haU⟩ z => ψ.1.1 e₁) ⁻¹' {zetaD d j' * w₀}ᶜ := by
        ext ψ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_erase,
          Finset.mem_univ, and_true, Set.mem_compl_iff]
        constructor
        · rintro rfl j' hj' heq
          exact hj' (zetaD_injective d hd (mul_right_cancel₀ hw₀_ne (heq.symm.trans (hjOf_spec ψ))))
        · intro hall
          by_contra hne
          exact hall (jOf ψ) hne (hjOf_spec ψ)
      rw [hpre]
      refine isOpen_biInter_finset fun j' _ => ?_
      have hcont_e1 : Continuous (fun ψ : UnitTorusFiber M ⟨aZ, haU⟩ z => ψ.1.1 e₁) :=
        (continuous_apply e₁).comp (continuous_subtype_val.comp continuous_subtype_val)
      exact isOpen_compl_singleton.preimage hcont_e1
    · refine continuous_pi fun k => ?_
      rw [Units.continuous_iff]
      refine ⟨?_, ?_⟩
      · exact (continuous_apply (v k)).comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact (continuous_apply (vNeg k)).comp (continuous_subtype_val.comp continuous_subtype_val)
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun u => ?_) _) _
    have h1 : Continuous (fun p : Fin d × (Fin m → ℂˣ) =>
        (zetaD d p.1 * w₀) ^ (eU ⟨u.1, u.2⟩).1) :=
      (continuous_of_discreteTopology
        (f := fun j : Fin d => (zetaD d j * w₀) ^ (eU ⟨u.1, u.2⟩).1)).comp continuous_fst
    have h2 : Continuous (fun p : Fin d × (Fin m → ℂˣ) =>
        ∏ k : Fin m, ((p.2 k : ℂˣ) : ℂ) ^ (eU ⟨u.1, u.2⟩).2 k) := by
      refine continuous_finsetProd _ fun k _ => ?_
      have hu_k : Continuous (fun p : Fin d × (Fin m → ℂˣ) => p.2 k) :=
        (continuous_apply k).comp continuous_snd
      have hpow : Continuous (fun c : ℂˣ => ((c ^ (eU ⟨u.1, u.2⟩).2 k : ℂˣ) : ℂ)) :=
        Units.continuous_val.comp (continuous_zpow _)
      refine (hpow.comp hu_k).congr fun p => ?_
      simp
    exact h1.mul h2
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

private lemma unitTorusFiberHomeo_monodromy {n d m : ℕ} {M : AddSubmonoid (Fin n → ℤ)}
    {aZ : Fin n → ℤ} (haU : aZ ∈ unitSubgroup M) (hd : 0 < d) [NeZero d]
    (eU : (unitSubgroup M).toIntSubmodule ≃ₗ[ℤ] ℤ × (Fin m → ℤ))
    (heU_aZ : eU ⟨aZ, haU⟩ = ((d : ℤ), 0))
    {z : ℂ} (hz : z ≠ 0)
    (α : (Fin n → ℤ) →+ ℝ) (hα : ∀ u : unitSubgroup M, α u.1 = ((eU u).1 : ℝ) / (d : ℝ))
    (hα_aZ : α aZ = 1) :
    let eT := unitTorusFiberHomeo haU hd eU heU_aZ hz
    let torusMono : TopCat.of (UnitTorusFiber M ⟨aZ, haU⟩ z) ⟶
        TopCat.of (UnitTorusFiber M ⟨aZ, haU⟩ z) :=
      monodromyMap (unitSubgroup M).toAddSubmonoid ⟨aZ, haU⟩ z α hα_aZ
    let shift : TopCat.of (Fin d × (Fin m → ℂˣ)) ⟶ TopCat.of (Fin d × (Fin m → ℂˣ)) :=
      TopCat.ofHom ⟨fun p => (p.1 + 1, p.2),
        ((continuous_of_discreteTopology (f := fun j : Fin d => j + 1)).comp continuous_fst).prodMk
          continuous_snd⟩
    ∀ p : Fin d × (Fin m → ℂˣ), torusMono (eT.symm p) = eT.symm (shift p) := by
  intro eT torusMono shift
  rintro ⟨j, y⟩
  apply Subtype.ext; apply Subtype.ext; funext u
  change Complex.exp (2 * Real.pi * Complex.I * (α u.1 : ℂ)) *
      ((zetaD d j * Complex.exp (Complex.log z / (d : ℂ))) ^ (eU ⟨u.1, u.2⟩).1 *
        ∏ k : Fin m, ((y k : ℂˣ) : ℂ) ^ (eU ⟨u.1, u.2⟩).2 k) =
    (zetaD d (j + 1) * Complex.exp (Complex.log z / (d : ℂ))) ^ (eU ⟨u.1, u.2⟩).1 *
      ∏ k : Fin m, ((y k : ℂˣ) : ℂ) ^ (eU ⟨u.1, u.2⟩).2 k
  rw [← mul_assoc]
  congr 1
  have hαu : (α u.1 : ℂ) = ((eU ⟨u.1, u.2⟩).1 : ℂ) / (d : ℂ) := by
    rw [hα ⟨u.1, u.2⟩]; push_cast; rfl
  rw [hαu]
  have hexp_zpow : Complex.exp (2 * Real.pi * Complex.I * (((eU ⟨u.1, u.2⟩).1 : ℂ) / (d : ℂ))) =
      (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) ^ (eU ⟨u.1, u.2⟩).1 := by
    rw [← Complex.exp_int_mul]
    congr 1; ring
  rw [hexp_zpow, ← mul_zpow, ← mul_assoc, zetaD_mul_one d hd j]

private lemma monodromy_indep_alpha {n : ℕ} (M : AddSubmonoid (Fin n → ℤ)) (a : M) (z : ℂ)
    (q : ℕ) (α₁ α₂ : (Fin n → ℤ) →+ ℝ) (h₁ : α₁ a.1 = 1) (h₂ : α₂ a.1 = 1) :
    singCohomMap q (monodromyMap M a z α₁ h₁) =
      singCohomMap q (monodromyMap M a z α₂ h₂) := by
  have hhom : singHomMap q (monodromyMap M a z α₁ h₁) =
      singHomMap q (monodromyMap M a z α₂ h₂) := by
    let H : TopCat.Homotopy (monodromyMap M a z α₁ h₁) (monodromyMap M a z α₂ h₂) :=
      { toFun := fun p =>
          ⟨⟨fun s =>
              Complex.exp (2 * Real.pi * Complex.I *
                (((1 - (p.1 : ℝ)) * α₁ s.1 + (p.1 : ℝ) * α₂ s.1 : ℝ) : ℂ)) * p.2.1.1 s,
            by simp [p.2.1.2.1],
            by
              intro x y
              dsimp only
              simp only [AddSubmonoid.coe_add, map_add, mul_add, Complex.ofReal_add,
                Complex.exp_add, p.2.1.2.2 x y]
              ring⟩,
            by
              dsimp only
              rw [h₁, h₂]
              have h1 : (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 = 1 := by ring
              rw [h1, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, one_mul, p.2.2]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun s => ?_) _) _
          have ht : Continuous (fun p : unitInterval × MonoidFiber M a z => (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hexp : Continuous (fun p : unitInterval × MonoidFiber M a z =>
              Complex.exp (2 * Real.pi * Complex.I *
                (((1 - (p.1 : ℝ)) * α₁ s.1 + (p.1 : ℝ) * α₂ s.1 : ℝ) : ℂ))) := by
            refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
            exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)
          exact hexp.mul ((continuous_apply s).comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        map_zero_left := fun χ => by
          apply Subtype.ext; apply Subtype.ext; funext s
          change Complex.exp (2 * Real.pi * Complex.I *
              (((1 - (0 : ℝ)) * α₁ s.1 + (0 : ℝ) * α₂ s.1 : ℝ) : ℂ)) * χ.1.1 s = _
          simp [monodromyMap]
        map_one_left := fun χ => by
          apply Subtype.ext; apply Subtype.ext; funext s
          change Complex.exp (2 * Real.pi * Complex.I *
              (((1 - (1 : ℝ)) * α₁ s.1 + (1 : ℝ) * α₂ s.1 : ℝ) : ℂ)) * χ.1.1 s = _
          simp [monodromyMap] }
    exact H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℂ ℂ) q
  rw [singCohomMap, singCohomMap, hhom]

/-! ### Chain-level direct-sum decomposition of `singHom q (TopCat.of (Fin d × Z))` -/

private lemma preconnected_stdSimplex (n : ℕ) :
    PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ _).isPreconnected

private def simplexComp {d : ℕ} {Z : Type} [TopologicalSpace Z] {r : SimplexCategory}
    (σ : (TopCat.toSSet.obj (TopCat.of (Fin d × Z))).obj (Opposite.op r)) : Fin d :=
  ((TopCat.toSSetObjEquiv (TopCat.of (Fin d × Z)) (Opposite.op r) σ).1
    (Nonempty.some inferInstance)).1

private lemma simplexComp_eq {d : ℕ} {Z : Type} [TopologicalSpace Z] {r : SimplexCategory}
    (σ : (TopCat.toSSet.obj (TopCat.of (Fin d × Z))).obj (Opposite.op r))
    (x : stdSimplex ℝ (Fin (r.len + 1))) :
    ((TopCat.toSSetObjEquiv (TopCat.of (Fin d × Z)) (Opposite.op r) σ).1 x).1 = simplexComp σ := by
  have hpc : _root_.IsPreconnected (Set.univ : Set (stdSimplex ℝ (Fin (r.len + 1)))) :=
    @isPreconnected_univ _ _ (preconnected_stdSimplex r.len)
  let g : C(stdSimplex ℝ (Fin (r.len + 1)), Fin d) :=
    ContinuousMap.fst.comp (TopCat.toSSetObjEquiv (TopCat.of (Fin d × Z)) (Opposite.op r) σ)
  have hconst : ∀ a b, g a = g b := by
    intro a b
    by_contra hne
    let u := g ⁻¹' {g a}
    let v := g ⁻¹' ({g a}ᶜ)
    have hu : IsOpen u := (isOpen_discrete _).preimage g.continuous
    have hv : IsOpen v := (isOpen_discrete _).preimage g.continuous
    have hcov : (Set.univ : Set _) ⊆ u ∪ v := fun z _ => by
      by_cases hz : g z = g a
      · exact Or.inl hz
      · exact Or.inr hz
    have hne_u : (Set.univ ∩ u).Nonempty := ⟨a, trivial, rfl⟩
    have hne_v : (Set.univ ∩ v).Nonempty := ⟨b, trivial, fun h => hne h.symm⟩
    rcases hpc u v hu hv hcov hne_u hne_v with ⟨z, _, hzu, hzv⟩
    exact hzv hzu
  exact hconst x (Nonempty.some inferInstance)

private lemma simplexComp_map {d : ℕ} {Z : Type} [TopologicalSpace Z]
    {r s : SimplexCategory} (θ : s ⟶ r)
    (σ : (TopCat.toSSet.obj (TopCat.of (Fin d × Z))).obj (Opposite.op r)) :
    simplexComp ((TopCat.toSSet.obj (TopCat.of (Fin d × Z))).map θ.op σ) = simplexComp σ := by
  let x₀ : stdSimplex ℝ (Fin (s.len + 1)) := Nonempty.some inferInstance
  have h1 : ((TopCat.toSSetObjEquiv (TopCat.of (Fin d × Z)) (Opposite.op s)
      ((TopCat.toSSet.obj (TopCat.of (Fin d × Z))).map θ.op σ)).1 x₀).1 =
      ((TopCat.toSSetObjEquiv (TopCat.of (Fin d × Z)) (Opposite.op r) σ).1
        (stdSimplex.map θ x₀)).1 :=
    congrArg Prod.fst (TopCat.toSSetObjEquiv_naturality_apply θ σ x₀)
  exact h1.trans (simplexComp_eq σ _)

open Simplicial in
private lemma singCohom_fin_prod_decomp (d : ℕ) [NeZero d] (Z : Type) [TopologicalSpace Z] (q : ℕ) :
    let Y := TopCat.of (Fin d × Z)
    let shift : Y ⟶ Y := TopCat.ofHom ⟨fun p => (p.1 + 1, p.2),
      ((continuous_of_discreteTopology (f := fun j : Fin d => j + 1)).comp continuous_fst).prodMk
        continuous_snd⟩
    ∃ eC : singCohom q Y ≃ₗ[ℂ] (Fin d → singCohom q (TopCat.of Z)),
      ∀ (φ : singCohom q Y) (j : Fin d),
        eC (singCohomMap q shift φ) j = eC φ (j + 1) := by
  intro Y shift
  let R : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ
  let inc : Fin d → (TopCat.of Z ⟶ Y) := fun j =>
    TopCat.ofHom ⟨fun z => (j, z), continuous_const.prodMk continuous_id⟩
  let prZ : Y ⟶ TopCat.of Z := TopCat.ofHom ContinuousMap.snd
  let SY := TopCat.toSSet.obj Y
  let SZ := TopCat.toSSet.obj (TopCat.of Z)
  let prSSet : SY ⟶ SZ := TopCat.toSSet.map prZ
  let iChain : Fin d → (SZ.chainComplex R ⟶ SY.chainComplex R) := fun j =>
    SSet.chainComplexMap (TopCat.toSSet.map (inc j)) R
  let pf : Fin d → ∀ r : ℕ, (SY.chainComplex R).X r ⟶ (SZ.chainComplex R).X r := fun j r =>
    (SY.isColimitChainComplexXCofan R r).desc
      (Limits.Cofan.mk ((SZ.chainComplex R).X r) fun σ =>
        if simplexComp σ = j then SZ.ιChainComplex (prSSet.app _ σ) else 0)
  have hpf : ∀ (j : Fin d) (r : ℕ) (σ : SY _⦋r⦌),
      SY.ιChainComplex σ ≫ pf j r =
        if simplexComp σ = j then SZ.ιChainComplex (prSSet.app _ σ) else 0 := fun j r σ =>
    (SY.isColimitChainComplexXCofan R r).fac _ ⟨σ⟩
  let pChain : Fin d → (SY.chainComplex R ⟶ SZ.chainComplex R) := fun j =>
    { f := pf j
      comm' := fun r₁ r₂ hrel => by
        obtain rfl : r₂ + 1 = r₁ := hrel
        apply SY.chainComplex_hom_ext
        intro σ
        rw [← Category.assoc, ← Category.assoc, hpf j (r₂ + 1) σ,
          SSet.ιChainComplex_d, Preadditive.sum_comp]
        by_cases hσ : simplexComp σ = j
        · rw [if_pos hσ, SSet.ιChainComplex_d]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Preadditive.zsmul_comp, hpf j r₂ (SY.δ i σ)]
          have hδ : simplexComp (SY.δ i σ) = j := (simplexComp_map _ σ).trans hσ
          rw [if_pos hδ]
          rfl
        · rw [if_neg hσ, Limits.zero_comp]
          symm
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Preadditive.zsmul_comp, hpf j r₂ (SY.δ i σ)]
          have hδ_eq : simplexComp (SY.δ i σ) = simplexComp σ := simplexComp_map _ σ
          have hδ : simplexComp (SY.δ i σ) ≠ j := by rw [hδ_eq]; exact hσ
          rw [if_neg hδ, smul_zero] }
  have hip : ∀ j k : Fin d, iChain j ≫ pChain k = if j = k then 𝟙 _ else 0 := by
    intro j k
    refine HomologicalComplex.hom_ext _ _ fun r => ?_
    apply SZ.chainComplex_hom_ext
    intro τ
    rw [HomologicalComplex.comp_f, ← Category.assoc]
    dsimp only [iChain, pChain]
    rw [SSet.ι_chainComplexMap_f, hpf k r]
    have hcomp_j : simplexComp ((TopCat.toSSet.map (inc j)).app _ τ) = j := rfl
    have hpr_inc : prSSet.app _ ((TopCat.toSSet.map (inc j)).app _ τ) = τ := by
      have : inc j ≫ prZ = 𝟙 (TopCat.of Z) := rfl
      change (TopCat.toSSet.map (inc j) ≫ TopCat.toSSet.map prZ).app _ τ = τ
      rw [← TopCat.toSSet.map_comp, this, TopCat.toSSet.map_id]
      rfl
    rw [hcomp_j, hpr_inc]
    split_ifs with hjk
    · simp
    · simp
  have hsum_f : ∀ (s : Finset (Fin d)) (g : Fin d → (SY.chainComplex R ⟶ SY.chainComplex R))
      (r : ℕ), (∑ j ∈ s, g j).f r = ∑ j ∈ s, (g j).f r := by
    intro s g r
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).f r + ·) ih
  have hsum_pi : ∑ j : Fin d, pChain j ≫ iChain j = 𝟙 (SY.chainComplex R) := by
    refine HomologicalComplex.hom_ext _ _ fun r => ?_
    apply SY.chainComplex_hom_ext
    intro σ
    rw [hsum_f, Preadditive.comp_sum]
    have hterm : ∀ j : Fin d, SY.ιChainComplex σ ≫ (pChain j ≫ iChain j).f r =
        if simplexComp σ = j then SY.ιChainComplex σ else 0 := by
      intro j
      rw [HomologicalComplex.comp_f, ← Category.assoc]
      change SY.ιChainComplex σ ≫ pf j r ≫ (iChain j).f r = _
      rw [← Category.assoc, hpf j r σ]
      split_ifs with hσj
      · dsimp only [iChain]
        rw [SSet.ι_chainComplexMap_f]
        congr 1
        apply (TopCat.toSSetObjEquiv Y (Opposite.op ⦋r⦌)).injective
        apply ContinuousMap.ext
        intro x
        apply Prod.ext
        · exact (hσj.symm.trans (simplexComp_eq σ x).symm)
        · rfl
      · simp
    simp_rw [hterm]
    simp
  have hshift_inc : ∀ j : Fin d, inc j ≫ shift = inc (j + 1) := fun j => rfl
  -- Pass to homology in degree `q`
  let HF := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) q
  let hi : Fin d → (singHom q (TopCat.of Z) ⟶ singHom q Y) := fun j => HF.map (iChain j)
  let hp : Fin d → (singHom q Y ⟶ singHom q (TopCat.of Z)) := fun j => HF.map (pChain j)
  have hhip : ∀ j k : Fin d, hi j ≫ hp k = if j = k then 𝟙 _ else 0 := by
    intro j k
    change HF.map (iChain j) ≫ HF.map (pChain k) = _
    rw [← HF.map_comp, hip j k]
    split_ifs
    · exact HF.map_id _
    · exact HF.map_zero _ _
  have hhsum : ∑ j : Fin d, hp j ≫ hi j = 𝟙 (singHom q Y) := by
    have h1 : ∑ j : Fin d, hp j ≫ hi j = HF.map (∑ j : Fin d, pChain j ≫ iChain j) := by
      rw [Functor.map_sum]
      refine Finset.sum_congr rfl fun j _ => (HF.map_comp (pChain j) (iChain j)).symm
    rw [h1, hsum_pi]
    exact HF.map_id _
  have hhshift : ∀ j : Fin d, hi j ≫ singHomMap q shift = hi (j + 1) := by
    intro j
    change ((singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj R).map (inc j) ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj R).map shift =
      ((singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj R).map (inc (j + 1))
    rw [← Functor.map_comp, hshift_inc j]
  -- Dualize to `singCohom q Y ≃ₗ[ℂ] (Fin d → singCohom q (TopCat.of Z))`
  let fwdC : Module.Dual ℂ (singHom q Y) →ₗ[ℂ] (Fin d → Module.Dual ℂ (singHom q (TopCat.of Z))) :=
    { toFun := fun φ j => φ.comp (hi j).hom
      map_add' := fun φ₁ φ₂ => by funext j; apply LinearMap.ext; intro x; rfl
      map_smul' := fun c φ => by funext j; apply LinearMap.ext; intro x; rfl }
  let bwdC : (Fin d → Module.Dual ℂ (singHom q (TopCat.of Z))) →ₗ[ℂ] Module.Dual ℂ (singHom q Y) :=
    { toFun := fun g => ∑ j : Fin d, (g j).comp (hp j).hom
      map_add' := fun g₁ g₂ => by
        apply LinearMap.ext; intro x
        simp [LinearMap.sum_apply, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        apply LinearMap.ext; intro x
        simp [LinearMap.sum_apply, Finset.mul_sum] }
  have hLR : ∀ g : Fin d → Module.Dual ℂ (singHom q (TopCat.of Z)), fwdC (bwdC g) = g := by
    intro g
    funext j
    apply LinearMap.ext
    intro x
    dsimp only [fwdC, bwdC, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    have hterm : ∀ k : Fin d, (g k) ((hp k).hom ((hi j).hom x)) =
        if j = k then g j x else 0 := by
      intro k
      have hcomp : (hp k).hom ((hi j).hom x) = (hi j ≫ hp k).hom x := rfl
      rw [hcomp, hhip j k]
      split_ifs with hjk
      · subst hjk; rfl
      · simp
    simp_rw [hterm]
    simp
  have hRL : ∀ φ : Module.Dual ℂ (singHom q Y), bwdC (fwdC φ) = φ := by
    intro φ
    apply LinearMap.ext
    intro x
    dsimp only [fwdC, bwdC, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    rw [← map_sum]
    congr 1
    have hx : ∑ j : Fin d, (hi j).hom ((hp j).hom x) = (∑ j : Fin d, hp j ≫ hi j).hom x := by
      simp
    rw [hx, hhsum]
    rfl
  let eC : singCohom q Y ≃ₗ[ℂ] (Fin d → singCohom q (TopCat.of Z)) :=
    LinearEquiv.ofLinearMap fwdC bwdC (LinearMap.ext hLR) (LinearMap.ext hRL)
  refine ⟨eC, fun φ j => ?_⟩
  let φ' : Module.Dual ℂ (singHom q Y) := φ
  apply LinearMap.ext
  intro x
  change φ' ((singHomMap q shift).hom ((hi j).hom x)) = φ' ((hi (j + 1)).hom x)
  have hcomp : (singHomMap q shift).hom ((hi j).hom x) = (hi j ≫ singHomMap q shift).hom x := rfl
  rw [hcomp, hhshift j]

private lemma pathConnected_units_complex : PathConnectedSpace ℂˣ := by
  let expU : ℂ → ℂˣ := fun z =>
    { val := Complex.exp z
      inv := Complex.exp (-z)
      val_inv := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      inv_val := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] }
  have hcont : Continuous expU := by
    rw [Units.continuous_iff]
    exact ⟨Complex.continuous_exp, Complex.continuous_exp.comp continuous_neg⟩
  have hsurj : Function.Surjective expU := by
    intro u
    refine ⟨Complex.log (u : ℂ), Units.ext ?_⟩
    exact Complex.exp_log (Units.ne_zero u)
  exact hsurj.pathConnectedSpace hcont

private lemma singCohom_zero_of_pathConnected (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] :
    Nonempty (singCohom 0 (TopCat.of X) ≃ₗ[ℂ] ℂ) := by
  let isoH0 := asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℂ ℂ))
  let isoH : singHom 0 (TopCat.of X) ≅ ModuleCat.of ℂ ℂ := isoH0
  let eH : singHom 0 (TopCat.of X) ≃ₗ[ℂ] ℂ :=
    LinearEquiv.ofLinearMap isoH.hom.hom isoH.inv.hom
      (LinearMap.ext fun x =>
        congrArg (fun f : ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ ℂ => f.hom x) isoH.inv_hom_id)
      (LinearMap.ext fun x =>
        congrArg (fun f : singHom 0 (TopCat.of X) ⟶ singHom 0 (TopCat.of X) => f.hom x)
          isoH.hom_inv_id)
  let eC : Module.Dual ℂ (singHom 0 (TopCat.of X)) ≃ₗ[ℂ] ℂ :=
    { toFun := fun φ => φ (eH.symm 1)
      invFun := fun c => c • eH.toLinearMap
      map_add' := fun φ₁ φ₂ => rfl
      map_smul' := fun c φ => rfl
      left_inv := fun φ => by
        apply LinearMap.ext
        intro x
        change φ (eH.symm 1) * eH x = φ x
        have hx : x = eH x • eH.symm 1 := by
          apply eH.injective
          rw [map_smul, eH.apply_symm_apply, smul_eq_mul, mul_one]
        conv_rhs => rw [hx, map_smul, smul_eq_mul, mul_comm]
      right_inv := fun c => by
        change c * eH (eH.symm 1) = c
        rw [eH.apply_symm_apply, mul_one] }
  exact ⟨eC⟩

private lemma singCohom_zero_torus_iso (m : ℕ) :
    Nonempty (singCohom 0 (TopCat.of (Fin m → ℂˣ)) ≃ₗ[ℂ] ℂ) :=
  @singCohom_zero_of_pathConnected (Fin m → ℂˣ) _ (@Pi.instPathConnectedSpace _ _ _
    fun _ => pathConnected_units_complex)

private lemma dft_conj_cycle (d : ℕ) (hd : 0 < d) [NeZero d] :
    ∃ g : Matrix.GeneralLinearGroup (Fin d) ℂ,
      (g : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun j : Fin d =>
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (d : ℂ))) *
        (g⁻¹ : Matrix (Fin d) (Fin d) ℂ) =
        (Equiv.addRight (1 : Fin d)).permMatrix ℂ := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let F : Matrix (Fin d) (Fin d) ℂ := fun i k =>
    Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (d : ℂ))
  let Finv : Matrix (Fin d) (Fin d) ℂ := fun k j =>
    (d : ℂ)⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (d : ℂ)))
  have hsum_root : ∀ m : ℤ,
      ∑ k : Fin d, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k.val : ℂ) / (d : ℂ)) =
        if (d : ℤ) ∣ m then (d : ℂ) else 0 := by
    intro m
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ))
    have hpow : ∀ k : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k.val : ℂ) / (d : ℂ)) = ω ^ k.val := by
      intro k
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    simp_rw [hpow]
    have hsum_range : ∑ k : Fin d, ω ^ k.val = ∑ k ∈ Finset.range d, ω ^ k :=
      Fin.sum_univ_eq_sum_range (fun k => ω ^ k) d
    rw [hsum_range]
    split_ifs with hdvd
    · rcases hdvd with ⟨q, rfl⟩
      have hω1 : ω = 1 := by
        dsimp [ω]
        have heq : 2 * Real.pi * Complex.I * (((d : ℤ) * q : ℤ) : ℂ) / (d : ℂ) =
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hd0]
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      simp [hω1]
    · have hω_ne : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨q, hq⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hC : (m : ℂ) / (d : ℂ) = (q : ℂ) := by
          apply mul_left_cancel₀ hpi
          linear_combination hq
        have hC2 : (m : ℂ) = (d : ℂ) * (q : ℂ) := by
          rw [← hC, mul_div_cancel₀ _ hd0]
        have hZ : m = (d : ℤ) * q := by exact_mod_cast hC2
        exact hdvd ⟨q, hZ⟩
      rw [geom_sum_eq hω_ne]
      have hωd : ω ^ d = 1 := by
        dsimp [ω]
        rw [← Complex.exp_nat_mul]
        have heq : (d : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ)) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hd0]
        rw [heq, Complex.exp_int_mul_two_pi_mul_I]
      rw [hωd, sub_self, zero_div]
  have hFFinv : F * Finv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin d, F i k * Finv k j =
        (d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) *
          (k.val : ℂ) / (d : ℂ)) := fun k => by
      dsimp [F, Finv]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, hsum_root]
    have hiff : (d : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) ↔ i = j := by
      constructor
      · rintro ⟨q, hq⟩
        have hi : (i.val : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr i.isLt
        have hj : (j.val : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr j.isLt
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        have hval : i.val = j.val := by omega
        exact Fin.ext hval
      · rintro rfl; simp
    simp only [hiff]
    split_ifs <;> simp [hd0]
  have hFinvF : Finv * F = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k : Fin d, Finv i k * F k j =
        (d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℂ) *
          (k.val : ℂ) / (d : ℂ)) := fun k => by
      dsimp [F, Finv]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hterm, ← Finset.mul_sum, hsum_root]
    have hiff : (d : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ)) ↔ i = j := by
      constructor
      · rintro ⟨q, hq⟩
        have hi : (i.val : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr i.isLt
        have hj : (j.val : ℤ) < (d : ℤ) := Int.ofNat_lt.mpr j.isLt
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        have hval : i.val = j.val := by omega
        exact Fin.ext hval
      · rintro rfl; simp
    simp only [hiff]
    split_ifs <;> simp [hd0]
  let g : Matrix.GeneralLinearGroup (Fin d) ℂ :=
    { val := F
      inv := Finv
      val_inv := hFFinv
      inv_val := hFinvF }
  have hginv : (g⁻¹ : Matrix (Fin d) (Fin d) ℂ) = Finv :=
    Matrix.inv_eq_left_inv hFinvF
  refine ⟨g, ?_⟩
  rw [hginv]
  change F * Matrix.diagonal _ * Finv = _
  ext i j
  rw [Matrix.mul_apply]
  have hdiag : ∀ k : Fin d, ((F * Matrix.diagonal (fun l : Fin d =>
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) / (d : ℂ)))) i k) =
      F i k * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) := fun k => by
    rw [Matrix.mul_diagonal]
  simp_rw [hdiag]
  have hterm : ∀ k : Fin d,
      F i k * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) * Finv k j =
        (d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
          ((((i.val : ℤ) + 1 - (j.val : ℤ) : ℤ) : ℂ)) * (k.val : ℂ) / (d : ℂ)) := fun k => by
    dsimp [F, Finv]
    calc Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (d : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
          ((d : ℂ)⁻¹ * Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (d : ℂ))))
        = (d : ℂ)⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (d : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (d : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (d : ℂ)))) := by ring
      _ = (d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
            ((((i.val : ℤ) + 1 - (j.val : ℤ) : ℤ) : ℂ)) * (k.val : ℂ) / (d : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, hsum_root]
  have hiff : (d : ℤ) ∣ ((i.val : ℤ) + 1 - (j.val : ℤ)) ↔ i + 1 = j := by
    have hmod : (i + 1).val = (i.val + 1) % d := by
      have h1 : (1 : Fin d).val = 1 % d := Fin.val_one' d
      rw [Fin.val_add, h1, Nat.add_mod_mod]
    constructor
    · rintro ⟨q, hq⟩
      apply Fin.ext
      rw [hmod]
      have hcong : ((i.val + 1 : ℕ) : ℤ) % (d : ℤ) = (j.val : ℤ) % (d : ℤ) := by
        rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
        have : ((i.val + 1 : ℕ) : ℤ) - (j.val : ℤ) = (d : ℤ) * q := by push_cast; exact hq
        rw [this, Int.mul_emod_right]
      have hjmod : (j.val : ℤ) % (d : ℤ) = (j.val : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Int.ofNat_lt.mpr j.isLt)
      rw [hjmod] at hcong
      exact_mod_cast hcong
    · rintro rfl
      rw [hmod]
      refine ⟨((i.val + 1) / d : ℕ), ?_⟩
      have hdiv := Nat.div_add_mod (i.val + 1) d
      have hcast : ((d * ((i.val + 1) / d) + (i.val + 1) % d : ℕ) : ℤ) = ((i.val + 1 : ℕ) : ℤ) :=
        congrArg Nat.cast hdiv
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hcast
      linarith
  have hperm : ((Equiv.addRight (1 : Fin d)).permMatrix ℂ) i j = if i + 1 = j then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  rw [hperm]
  simp only [hiff]
  split_ifs <;> simp [hd0]


/-! ### Assembly of Part 3 (`part3_monomial_morphism`) -/

private def finProdFinsuppEquiv (d : ℕ) (J : Type) :
    (Fin d → (J →₀ ℂ)) ≃ₗ[ℂ] ((Fin d × J) →₀ ℂ) :=
  let toFun : (Fin d → (J →₀ ℂ)) → ((Fin d × J) →₀ ℂ) :=
    fun g => ∑ j : Fin d, (g j).mapDomain (Prod.mk j)
  let invFun : ((Fin d × J) →₀ ℂ) → (Fin d → (J →₀ ℂ)) :=
    fun f j => f.comapDomain (Prod.mk j) (Prod.mk_right_injective j).injOn
  have hto_apply : ∀ (g : Fin d → (J →₀ ℂ)) (j : Fin d) (α : J),
      toFun g (j, α) = g j α := by
    intro g j α
    change (∑ k : Fin d, (g k).mapDomain (Prod.mk k)) (j, α) = g j α
    rw [Finsupp.finsetSum_apply]
    have hterm : ∀ k : Fin d, (g k).mapDomain (Prod.mk k) (j, α) =
        if k = j then g j α else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, Finsupp.mapDomain_apply (Prod.mk_right_injective k)]
      · rw [if_neg hkj, Finsupp.mapDomain, Finsupp.sum_apply]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hkj]
    simp_rw [hterm]
    simp
  { toFun := toFun
    invFun := invFun
    map_add' := fun g₁ g₂ => by
      apply Finsupp.ext
      rintro ⟨j, α⟩
      rw [Finsupp.add_apply, hto_apply, hto_apply, hto_apply]
      rfl
    map_smul' := fun c g => by
      apply Finsupp.ext
      rintro ⟨j, α⟩
      rw [RingHom.id_apply, Finsupp.smul_apply, hto_apply, hto_apply]
      rfl
    left_inv := fun g => by
      funext j
      apply Finsupp.ext
      intro α
      dsimp only [invFun]
      rw [Finsupp.comapDomain_apply, hto_apply]
    right_inv := fun f => by
      apply Finsupp.ext
      rintro ⟨j, α⟩
      rw [hto_apply]
      dsimp only [invFun]
      rw [Finsupp.comapDomain_apply] }

private lemma singCohomMap_comp (q : ℕ) {X Y W : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ W) :
    singCohomMap q (f ≫ g) = (singCohomMap q f).comp (singCohomMap q g) := by
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
  let φ' : Module.Dual ℂ (singHom q W) := φ
  change φ' ((singHomMap q (f ≫ g)).hom x) =
    φ' ((singHomMap q g).hom ((singHomMap q f).hom x))
  have hfm : singHomMap q (f ≫ g) = singHomMap q f ≫ singHomMap q g :=
    ((singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj (ModuleCat.of ℂ ℂ)).map_comp f g
  rw [hfm]; rfl

private lemma singCohomMap_id (q : ℕ) (X : TopCat.{0}) :
    singCohomMap q (𝟙 X) = LinearMap.id := by
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro x
  let φ' : Module.Dual ℂ (singHom q X) := φ
  change φ' ((singHomMap q (𝟙 X)).hom x) = φ' x
  have hfm : singHomMap q (𝟙 X) = 𝟙 (singHom q X) :=
    ((singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj (ModuleCat.of ℂ ℂ)).map_id X
  rw [hfm]; rfl

private lemma part3b_monodromy_bases {n d m : ℕ} {M : AddSubmonoid (Fin n → ℤ)}
    {aZ : Fin n → ℤ} (haU : aZ ∈ unitSubgroup M) (hd : 0 < d) [NeZero d]
    (eU : (unitSubgroup M).toIntSubmodule ≃ₗ[ℤ] ℤ × (Fin m → ℤ))
    (heU_aZ : eU ⟨aZ, haU⟩ = ((d : ℤ), 0))
    (w : (Fin n → ℤ) →+ ℤ)
    (hwU : ∀ u ∈ unitSubgroup M, w u = 0)
    (hw0 : ∀ s ∈ M, 0 ≤ w s)
    (hwIff : ∀ s ∈ M, w s = 0 ↔ s ∈ unitSubgroup M)
    (α₀ : (Fin n → ℤ) →+ ℝ)
    (hα₀ : ∀ u : unitSubgroup M, α₀ u.1 = ((eU u).1 : ℝ) / (d : ℝ))
    (hα₀_aZ : α₀ aZ = 1)
    {z : ℂ} (hz : z ≠ 0) :
    ∀ (α : (Fin n → ℤ) →+ ℝ) (hα : α aZ = 1),
      (∀ q : ℕ, ∃ (ι : Type)
          (b : Module.Basis ι ℂ (singCohom q (TopCat.of (MonoidFiber M ⟨aZ, haU.1⟩ z))))
          (σ : Equiv.Perm ι),
        σ ^ d = 1 ∧
        ∀ i : ι, singCohomMap q (monodromyMap M ⟨aZ, haU.1⟩ z α hα) (b i) = b (σ i)) ∧
      (∃ b₀ : Module.Basis (Fin d) ℂ
          (singCohom 0 (TopCat.of (MonoidFiber M ⟨aZ, haU.1⟩ z))),
        ∀ j : Fin d,
          singCohomMap 0 (monodromyMap M ⟨aZ, haU.1⟩ z α hα) (b₀ j) =
            b₀ (Equiv.addRight (1 : Fin d) j)) := by
  let F := TopCat.of (MonoidFiber M ⟨aZ, haU.1⟩ z)
  let T := TopCat.of (UnitTorusFiber M ⟨aZ, haU⟩ z)
  let Z := Fin m → ℂˣ
  let Y := TopCat.of (Fin d × Z)
  let rMap : F ⟶ T := TopCat.ofHom (fiberToUnitTorus M ⟨aZ, haU⟩ z)
  let iMap : T ⟶ F := TopCat.ofHom (unitTorusToFiber M ⟨aZ, haU⟩ z)
  let eT := unitTorusFiberHomeo haU hd eU heU_aZ hz
  let eTMap : T ⟶ Y := TopCat.ofHom ⟨eT, eT.continuous⟩
  let eTSymmMap : Y ⟶ T := TopCat.ofHom ⟨eT.symm, eT.symm.continuous⟩
  let pMap : F ⟶ Y := rMap ≫ eTMap
  let jMap : Y ⟶ F := eTSymmMap ≫ iMap
  let monoF : F ⟶ F := monodromyMap M ⟨aZ, haU.1⟩ z α₀ hα₀_aZ
  let torusMono : T ⟶ T := monodromyMap (unitSubgroup M).toAddSubmonoid ⟨aZ, haU⟩ z α₀ hα₀_aZ
  let shift : Y ⟶ Y := TopCat.ofHom ⟨fun p => (p.1 + 1, p.2),
    ((continuous_of_discreteTopology (f := fun j : Fin d => j + 1)).comp continuous_fst).prodMk
      continuous_snd⟩
  have hi_r : iMap ≫ rMap = 𝟙 T := by
    classical
    refine TopCat.hom_ext (ContinuousMap.ext fun ψ => Subtype.ext (Subtype.ext (funext fun u => ?_)))
    have hu : u.1 ∈ unitSubgroup M := u.2
    change (if hs : u.1 ∈ unitSubgroup M then ψ.1.1 ⟨u.1, hs⟩ else 0) = ψ.1.1 u
    rw [dif_pos hu]
  have hj_p : jMap ≫ pMap = 𝟙 Y := by
    refine TopCat.hom_ext (ContinuousMap.ext fun p => ?_)
    have h1 : (jMap ≫ pMap) p = eT ((iMap ≫ rMap) (eT.symm p)) := rfl
    rw [h1, hi_r]
    exact eT.apply_symm_apply p
  have hp_j_eq : pMap ≫ jMap = rMap ≫ iMap := by
    refine TopCat.hom_ext (ContinuousMap.ext fun χ => ?_)
    have h1 : (pMap ≫ jMap) χ = iMap (eT.symm (eT (rMap χ))) := rfl
    rw [h1, eT.symm_apply_apply]
    rfl
  obtain ⟨Hcontr, _, _⟩ := monoid_fiber_contraction haU w hwU hw0 hwIff z
  have hmono_r : monoF ≫ rMap = rMap ≫ torusMono :=
    TopCat.hom_ext (ContinuousMap.ext fun _ => Subtype.ext (Subtype.ext (funext fun _ => rfl)))
  have htorus_eT : torusMono ≫ eTMap = eTMap ≫ shift := by
    refine TopCat.hom_ext (ContinuousMap.ext fun ψ => ?_)
    have h0 := unitTorusFiberHomeo_monodromy haU hd eU heU_aZ hz α₀ hα₀ hα₀_aZ (eT ψ)
    have h1 : eT (torusMono (eT.symm (eT ψ))) = eT (eT.symm (shift (eT ψ))) :=
      congrArg eT h0
    rw [eT.symm_apply_apply, eT.apply_symm_apply] at h1
    exact h1
  have hmono_p : monoF ≫ pMap = pMap ≫ shift := by
    calc monoF ≫ pMap
        = (monoF ≫ rMap) ≫ eTMap := by rw [Category.assoc]
      _ = (rMap ≫ torusMono) ≫ eTMap := by rw [hmono_r]
      _ = rMap ≫ (torusMono ≫ eTMap) := by rw [Category.assoc]
      _ = rMap ≫ (eTMap ≫ shift) := by rw [htorus_eT]
      _ = pMap ≫ shift := by rw [Category.assoc]
  -- Build the cohomology intertwining equivalence `Φ q : singCohom q F ≃ₗ[ℂ] (Fin d → singCohom q Z)`
  have hdecomp : ∀ q : ℕ,
      ∃ Φ : singCohom q F ≃ₗ[ℂ] (Fin d → singCohom q (TopCat.of Z)),
        ∀ (φ : singCohom q F) (j : Fin d), Φ (singCohomMap q monoF φ) j = Φ φ (j + 1) := by
    intro q
    have hhom_ri : singHomMap q (rMap ≫ iMap) = singHomMap q (𝟙 F) :=
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := rMap ≫ iMap) (g := 𝟙 F) Hcontr (ModuleCat.of ℂ ℂ) q
    have hcohom_pj : singCohomMap q (pMap ≫ jMap) = LinearMap.id := by
      rw [hp_j_eq]
      have h1 : singCohomMap q (rMap ≫ iMap) = singCohomMap q (𝟙 F) := by
        rw [singCohomMap, singCohomMap, hhom_ri]
      rw [h1, singCohomMap_id]
    have hcohom_jp : singCohomMap q (jMap ≫ pMap) = LinearMap.id := by
      rw [hj_p, singCohomMap_id]
    let eFY : singCohom q F ≃ₗ[ℂ] singCohom q Y :=
      LinearEquiv.ofLinearMap (singCohomMap q jMap) (singCohomMap q pMap)
        (by rw [← singCohomMap_comp, hcohom_jp])
        (by rw [← singCohomMap_comp, hcohom_pj])
    have heFY_act : ∀ φ : singCohom q F,
        eFY (singCohomMap q monoF φ) = singCohomMap q shift (eFY φ) := by
      intro φ
      apply eFY.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      have hsymm : ∀ ψ : singCohom q Y, eFY.symm ψ = singCohomMap q pMap ψ := fun _ => rfl
      conv_lhs => rw [← eFY.symm_apply_apply φ]
      rw [hsymm, hsymm]
      have h1 : (singCohomMap q monoF).comp (singCohomMap q pMap) =
          (singCohomMap q pMap).comp (singCohomMap q shift) := by
        rw [← singCohomMap_comp, ← singCohomMap_comp, hmono_p]
      exact LinearMap.congr_fun h1 (eFY φ)
    obtain ⟨eC, heC⟩ := singCohom_fin_prod_decomp d Z q
    refine ⟨eFY.trans eC, fun φ j => ?_⟩
    change eC (eFY (singCohomMap q monoF φ)) j = eC (eFY φ) (j + 1)
    rw [heFY_act φ, heC (eFY φ) j]
  intro α hα
  refine ⟨fun q => ?_, ?_⟩
  · rw [monodromy_indep_alpha M ⟨aZ, haU.1⟩ z q α α₀ hα hα₀_aZ]
    obtain ⟨Φ, hΦ⟩ := hdecomp q
    let V := singCohom q (TopCat.of Z)
    let J := Module.Basis.ofVectorSpaceIndex ℂ V
    let bZ : Module.Basis J ℂ V := Module.Basis.ofVectorSpace ℂ V
    let e1 : (Fin d → V) ≃ₗ[ℂ] (Fin d → (J →₀ ℂ)) := LinearEquiv.piCongrRight fun _ => bZ.repr
    let e2 : (Fin d → (J →₀ ℂ)) ≃ₗ[ℂ] ((Fin d × J) →₀ ℂ) := finProdFinsuppEquiv d J
    let eAll : singCohom q F ≃ₗ[ℂ] ((Fin d × J) →₀ ℂ) := Φ.trans (e1.trans e2)
    let b : Module.Basis (Fin d × J) ℂ (singCohom q F) := Module.Basis.ofRepr eAll
    let σ : Equiv.Perm (Fin d × J) := (Equiv.subRight (1 : Fin d)).prodCongr (Equiv.refl J)
    have hσ_pow : ∀ r : ℕ, ∀ p : Fin d × J, (σ ^ r) p = (p.1 - r • (1 : Fin d), p.2) := by
      intro r
      induction r with
      | zero => intro p; simp
      | succ r ih =>
        intro p
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        change ((p.1 - r • (1 : Fin d)) - 1, p.2) = (p.1 - (r + 1) • (1 : Fin d), p.2)
        congr 1
        rw [add_nsmul, one_nsmul, sub_sub]
    have hnsmul_one_val : ∀ r : ℕ, (r • (1 : Fin d)).val = r % d := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [add_nsmul, one_nsmul, Fin.val_add, ih, Fin.val_one']
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    have hd0 : d • (1 : Fin d) = 0 := by
      apply Fin.ext
      rw [hnsmul_one_val, Nat.mod_self, Fin.val_zero]
    have hσd : σ ^ d = 1 := by
      apply Equiv.ext
      intro p
      rw [hσ_pow d p, hd0, sub_zero]
      rfl
    have he2_apply : ∀ (g : Fin d → (J →₀ ℂ)) (k : Fin d) (β : J),
        e2 g (k, β) = g k β := by
      intro g k β
      have hinv := LinearEquiv.symm_apply_apply e2 g
      exact congrFun (congrArg DFunLike.coe (congrFun hinv k)) β
    refine ⟨Fin d × J, b, σ, hσd, fun ⟨j, β⟩ => ?_⟩
    apply eAll.injective
    apply Finsupp.ext
    rintro ⟨k, γ⟩
    have hb_repr : ∀ p : Fin d × J, eAll (b p) = Finsupp.single p 1 := fun p => by
      simp [b]
    have hlhs : eAll (singCohomMap q monoF (b (j, β))) (k, γ) = eAll (b (j, β)) (k + 1, γ) := by
      change e2 (e1 (Φ (singCohomMap q monoF (b (j, β))))) (k, γ) =
        e2 (e1 (Φ (b (j, β)))) (k + 1, γ)
      rw [he2_apply, he2_apply]
      change bZ.repr (Φ (singCohomMap q monoF (b (j, β))) k) γ =
        bZ.repr (Φ (b (j, β)) (k + 1)) γ
      rw [hΦ (b (j, β)) k]
    rw [hlhs, hb_repr (j, β), hb_repr (σ (j, β))]
    change Finsupp.single (j, β) (1 : ℂ) (k + 1, γ) = Finsupp.single (j - 1, β) (1 : ℂ) (k, γ)
    classical
    have hiff : ((j, β) : Fin d × J) = (k + 1, γ) ↔ ((j - 1, β) : Fin d × J) = (k, γ) := by
      simp only [Prod.mk.injEq, sub_eq_iff_eq_add]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    simp only [hiff]
  · rw [monodromy_indep_alpha M ⟨aZ, haU.1⟩ z 0 α α₀ hα hα₀_aZ]
    obtain ⟨Φ₀_raw, hΦ₀_act⟩ := hdecomp 0
    obtain ⟨eZ₀⟩ := singCohom_zero_torus_iso m
    let Φ₀ : singCohom 0 F ≃ₗ[ℂ] (Fin d → ℂ) :=
      { toFun := fun φ j => eZ₀ (Φ₀_raw φ (-j))
        invFun := fun v => Φ₀_raw.symm (fun j => eZ₀.symm (v (-j)))
        map_add' := fun φ₁ φ₂ => by funext j; simp
        map_smul' := fun c φ => by funext j; simp
        left_inv := fun φ => by
          apply Φ₀_raw.injective
          rw [LinearEquiv.apply_symm_apply]
          funext j
          simp
        right_inv := fun v => by
          funext j
          dsimp only
          rw [LinearEquiv.apply_symm_apply]
          simp }
    let b₀ : Module.Basis (Fin d) ℂ (singCohom 0 F) := (Pi.basisFun ℂ (Fin d)).map Φ₀.symm
    refine ⟨b₀, fun j => ?_⟩
    apply Φ₀.injective
    funext k
    have hb₀ : ∀ i : Fin d, Φ₀ (b₀ i) = Pi.single i 1 := fun i => by
      simp [b₀, Pi.basisFun_apply]
    have hact : Φ₀ (singCohomMap 0 monoF (b₀ j)) k = Φ₀ (b₀ j) (k - 1) := by
      change eZ₀ (Φ₀_raw (singCohomMap 0 monoF (b₀ j)) (-k)) = eZ₀ (Φ₀_raw (b₀ j) (-(k - 1)))
      rw [hΦ₀_act (b₀ j) (-k)]
      congr 2
      rw [neg_sub, sub_eq_add_neg, add_comm]
    rw [hact, hb₀ j, hb₀ (Equiv.addRight (1 : Fin d) j)]
    change (Pi.single j (1 : ℂ) : Fin d → ℂ) (k - 1) = (Pi.single (j + 1) (1 : ℂ) : Fin d → ℂ) k
    simp only [Pi.single_apply]
    by_cases hkj : k = j + 1
    · subst hkj; rw [add_sub_cancel_right]; simp
    · have hkj' : k - 1 ≠ j := fun h => hkj (sub_eq_iff_eq_add.mp h)
      simp [hkj, hkj']

private lemma part3_monomial_morphism :
    ∀ (k n : ℕ) (S : AddSubmonoid (Fin n → ℕ)), S.FG →
      ∀ (f : cuspSubmonoid k →+ S), f ≠ 0 →
      ∃! a : Fin n → ℕ, a ≠ 0 ∧ (∀ d : cuspSubmonoid k, (f d).1 = d.1 • a) ∧
        let M := localizedMonoid S a
        let U := unitSubgroup M
        let aZ : Fin n → ℤ := fun i => (a i : ℤ)
        ∃ haU : aZ ∈ U,
          (∃ w : (Fin n → ℤ) →+ ℤ,
            (∀ u ∈ U, w u = 0) ∧
            (∀ s ∈ M, 0 ≤ w s) ∧
            (∀ s ∈ M, w s = 0 ↔ s ∈ U) ∧
            (∀ z : ℂ, z ≠ 0 →
              ∃ H : ContinuousMap.Homotopy
                  ((unitTorusToFiber M ⟨aZ, haU⟩ z).comp (fiberToUnitTorus M ⟨aZ, haU⟩ z))
                  (ContinuousMap.id (MonoidFiber M ⟨aZ, haU.1⟩ z)),
                (∀ (t : unitInterval) (χ : MonoidFiber M ⟨aZ, haU.1⟩ z) (s : M),
                  (H (t, χ)).1.1 s = ((t : ℝ) : ℂ) ^ (w s.1).toNat * χ.1.1 s) ∧
                (∀ (t : unitInterval) (ψ : UnitTorusFiber M ⟨aZ, haU⟩ z),
                  H (t, unitTorusToFiber M ⟨aZ, haU⟩ z ψ) =
                    unitTorusToFiber M ⟨aZ, haU⟩ z ψ))) ∧
          (∃ (d m : ℕ) (hd : 0 < d),
            haveI : NeZero d := ⟨hd.ne'⟩
            (∀ z : ℂ, z ≠ 0 →
              Nonempty (UnitTorusFiber M ⟨aZ, haU⟩ z ≃ₜ Fin d × (Fin m → ℂˣ))) ∧
            (∃ α : (Fin n → ℤ) →+ ℝ, α aZ = 1) ∧
            (∀ (z : ℂ), z ≠ 0 →
              (∀ (q : ℕ) (α₁ α₂ : (Fin n → ℤ) →+ ℝ) (h₁ : α₁ aZ = 1) (h₂ : α₂ aZ = 1),
                singCohomMap q (monodromyMap M ⟨aZ, haU.1⟩ z α₁ h₁) =
                  singCohomMap q (monodromyMap M ⟨aZ, haU.1⟩ z α₂ h₂)) ∧
              (∀ (α : (Fin n → ℤ) →+ ℝ) (hα : α aZ = 1),
                (∀ q : ℕ, ∃ (ι : Type)
                    (b : Module.Basis ι ℂ (singCohom q (TopCat.of (MonoidFiber M ⟨aZ, haU.1⟩ z))))
                    (σ : Equiv.Perm ι),
                  σ ^ d = 1 ∧
                  ∀ i : ι, singCohomMap q (monodromyMap M ⟨aZ, haU.1⟩ z α hα) (b i) = b (σ i)) ∧
                (∃ b₀ : Module.Basis (Fin d) ℂ
                    (singCohom 0 (TopCat.of (MonoidFiber M ⟨aZ, haU.1⟩ z))),
                  ∀ j : Fin d,
                    singCohomMap 0 (monodromyMap M ⟨aZ, haU.1⟩ z α hα) (b₀ j) =
                      b₀ (Equiv.addRight (1 : Fin d) j)))) ∧
            (∃ g : Matrix.GeneralLinearGroup (Fin d) ℂ,
              (g : Matrix (Fin d) (Fin d) ℂ) *
                Matrix.diagonal (fun j : Fin d =>
                  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (d : ℂ))) *
                (g⁻¹ : Matrix (Fin d) (Fin d) ℂ) =
                (Equiv.addRight (1 : Fin d)).permMatrix ℂ)) := by
  intro k n S hS f hf
  obtain ⟨a, ⟨ha_ne, hfd⟩, ha_uniq⟩ := cusp_monomial_vector f hf
  refine ⟨a, ⟨ha_ne, hfd, ?_⟩, fun a' ⟨ha'_ne, hfd', _⟩ => ha_uniq a' ⟨ha'_ne, hfd'⟩⟩
  let M := localizedMonoid S a
  let U := unitSubgroup M
  let aZ : Fin n → ℤ := fun i => (a i : ℤ)
  have haU : aZ ∈ U := aZ_mem_unitSubgroup hfd
  refine ⟨haU, ?_, ?_⟩
  · obtain ⟨w, hwU, hw0, hwIff⟩ := exists_fiberwise_grading (localizedMonoid_fg hS a)
    exact ⟨w, hwU, hw0, hwIff, fun z _ => monoid_fiber_contraction haU w hwU hw0 hwIff z⟩
  · obtain ⟨w, hwU, hw0, hwIff⟩ := exists_fiberwise_grading (localizedMonoid_fg hS a)
    obtain ⟨d, m, hd, eU, heU_aZ⟩ := unitSubgroup_split ha_ne haU
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨α₀, hα₀⟩ := exists_canonical_alpha (d := d) eU
    have hα₀_aZ : α₀ aZ = 1 := by
      have h1 : α₀ aZ = ((eU ⟨aZ, haU⟩).1 : ℝ) / (d : ℝ) := hα₀ ⟨aZ, haU⟩
      rw [h1, heU_aZ]
      simp [Nat.cast_ne_zero.mpr hd.ne']
    refine ⟨d, m, hd, ?_, ⟨α₀, hα₀_aZ⟩, ?_, dft_conj_cycle d hd⟩
    · intro z hz
      exact ⟨unitTorusFiberHomeo haU hd eU heU_aZ hz⟩
    · intro z hz
      refine ⟨fun q α₁ α₂ h₁ h₂ => monodromy_indep_alpha M ⟨aZ, haU.1⟩ z q α₁ α₂ h₁ h₂, ?_⟩
      exact part3b_monodromy_bases haU hd eU heU_aZ w hwU hw0 hwIff α₀ hα₀ hα₀_aZ hz


private lemma part2c_univ_cover (w : ℂ) :
    let P₁ : ℂ → ℂ := fun u => Complex.exp (-(1 / 6 : ℂ) * u)
    let P₂ : ℂ → ℂ := fun u => Complex.exp ((1 / 6 : ℂ) * u)
    deriv (deriv P₁) w - (1 / 36 : ℂ) * P₁ w = 0 ∧
    deriv (deriv P₂) w - (1 / 36 : ℂ) * P₂ w = 0 ∧
    ![P₁ (w + 2 * Real.pi * Complex.I), P₂ (w + 2 * Real.pi * Complex.I)] =
      Matrix.mulVec ellipticMonodromy ![P₁ w, P₂ w] := by
  have h := part4a_shifted_opers 0 w
  simpa [sub_eq_add_neg] using h

end

end OMA.S_mo_467554_Proof

theorem OMA.solution : type_of% @OMA.S_mo_467554.main := by
  exact
    ⟨OMA.S_mo_467554_Proof.part1_cusp_localization,
     OMA.S_mo_467554_Proof.part2a_base_change,
     OMA.S_mo_467554_Proof.part2b_H1dR_gauss_manin,
     ⟨OMA.S_mo_467554_Proof.part2c_analytic_ode,
      OMA.S_mo_467554_Proof.part2c_univ_cover,
      OMA.S_mo_467554_Proof.orderOf_ellipticMonodromy,
      OMA.S_mo_467554_Proof.ellipticMonodromy_not_conj_perm⟩,
     OMA.S_mo_467554_Proof.part3_monomial_morphism,
     ⟨OMA.S_mo_467554_Proof.part4a_shifted_opers,
      OMA.S_mo_467554_Proof.part4_irregular_and_inj⟩⟩
