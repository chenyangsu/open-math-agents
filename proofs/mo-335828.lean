import OMAStatements.S_mo_335828

/-!
Proof for mo-335828: infinitesimal automorphisms of the k-th neighbourhood of a (-n)-curve

Source: https://mathoverflow.net/questions/335828

Strategy. A global vector field `(D₀, D∞, E)` is determined by `α = D₀ z` and `β = D₀ u`.
Mapping the overlap ring to Laurent polynomials over `ℂ[u]/(u^(k+1))` and reading off
coefficients, the gluing conditions force: the `z^i u^r` coefficient of `α` vanishes for
`i > n r + 2`; the `u^0` part of `β` vanishes; for `s ≥ 1` the `z^j u^s` coefficient of `β`
vanishes for `j > n (s-1) + 1` and equals `-n` times the `z^(n(s-1)+2) u^(s-1)` coefficient
of `α` at `j = n (s-1) + 1`. Conversely, explicit fields
`z^i u^r ∂_z` (`i ≤ n r + 1`), `z^(nr+2) u^r ∂_z - n z^(nr+1) u^(r+1) ∂_u` and
`z^j u^s ∂_u` (`1 ≤ s ≤ k`, `j ≤ n (s-1)`) glue. So the free coefficients form a basis
indexed by `Σ_{r ≤ k} (n r + 3) + Σ_{s < k} (n s + 1) = n k² + 4 k + 3` slots.
-/

namespace OMA.P_mo_335828

open MvPolynomial OMA.S_mo_335828

noncomputable def qlift {A M : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]
    (I : Ideal A) (f : A →ₗ[ℂ] M) (h : ∀ x ∈ I, f x = 0) : (A ⧸ I) →ₗ[ℂ] M :=
  ((I.restrictScalars ℂ).liftQ f (fun x hx => (LinearMap.mem_ker).mpr (h x hx))) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ I).symm.toLinearMap

lemma qlift_mk {A M : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]
    (I : Ideal A) (f : A →ₗ[ℂ] M) (h : ∀ x ∈ I, f x = 0) (x : A) :
    qlift I f h (Ideal.Quotient.mk I x) = f x := rfl

noncomputable def descend {A : Type*} [CommRing A] [Algebra ℂ A] (I : Ideal A)
    (D : Derivation ℂ A A) (h : ∀ x ∈ I, D x ∈ I) : Derivation ℂ (A ⧸ I) (A ⧸ I) :=
  Derivation.mk' (qlift I ((Ideal.Quotient.mkₐ ℂ I).toLinearMap ∘ₗ D.toLinearMap)
    (fun x hx => by simpa [Ideal.Quotient.eq_zero_iff_mem] using h x hx))
    (by
      intro a b
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, qlift_mk, qlift_mk, qlift_mk]
      simp [Derivation.leibniz])

lemma descend_mk {A : Type*} [CommRing A] [Algebra ℂ A] (I : Ideal A)
    (D : Derivation ℂ A A) (h : ∀ x ∈ I, D x ∈ I) (x : A) :
    descend I D h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (D x) := rfl

lemma span_stable {A : Type*} [CommRing A] [Algebra ℂ A] (S : Set A) (D : Derivation ℂ A A)
    (hS : ∀ s ∈ S, D s ∈ Ideal.span S) : ∀ x ∈ Ideal.span S, D x ∈ Ideal.span S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')

lemma quot_ext {σ : Type*} {I : Ideal (MvPolynomial σ ℂ)} {M : Type*} [CommRing M] [Algebra ℂ M]
    (φ : (MvPolynomial σ ℂ ⧸ I) →ₐ[ℂ] M) (L1 L2 : (MvPolynomial σ ℂ ⧸ I) →ₗ[ℂ] M)
    (h1 : ∀ x y, L1 (x * y) = φ x * L1 y + φ y * L1 x)
    (h2 : ∀ x y, L2 (x * y) = φ x * L2 y + φ y * L2 x)
    (hX : ∀ i, L1 (Ideal.Quotient.mk I (X i)) = L2 (Ideal.Quotient.mk I (X i)))
    (x : MvPolynomial σ ℂ ⧸ I) : L1 x = L2 x := by
  have one : ∀ L : (MvPolynomial σ ℂ ⧸ I) →ₗ[ℂ] M,
      (∀ x y, L (x * y) = φ x * L y + φ y * L x) → L 1 = 0 := by
    intro L hL
    have := hL 1 1
    simp only [mul_one, map_one, one_mul] at this
    have h2 : L 1 + L 1 = L 1 + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk I (C a) = a • (1 : MvPolynomial σ ℂ ⧸ I) := by
      show (Ideal.Quotient.mkₐ ℂ I) (algebraMap ℂ _ a) = _
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [this, map_smul, map_smul, one L1 h1, one L2 h2]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, h1, h2, hp, hX]

/-! Generators -/

noncomputable abbrev cx (k : ℕ) : Chart k := Ideal.Quotient.mk _ (X 0)
noncomputable abbrev cy (k : ℕ) : Chart k := Ideal.Quotient.mk _ (X 1)
noncomputable abbrev oz (k : ℕ) : Overlap k := Ideal.Quotient.mk _ (X 0)
noncomputable abbrev ou (k : ℕ) : Overlap k := Ideal.Quotient.mk _ (X 1)
noncomputable abbrev oz' (k : ℕ) : Overlap k := Ideal.Quotient.mk _ (X 2)

lemma r0_cx (k : ℕ) : restrict0 k (cx k) = oz k := by
  change aeval ![oz k, ou k] (X 0) = oz k; simp
lemma r0_cy (k : ℕ) : restrict0 k (cy k) = ou k := by
  change aeval ![oz k, ou k] (X 1) = ou k; simp
lemma ri_cx (n k : ℕ) : restrictInf n k (cx k) = oz' k := by
  change aeval ![oz' k, oz k ^ n * ou k] (X 0) = oz' k; simp
lemma ri_cy (n k : ℕ) : restrictInf n k (cy k) = oz k ^ n * ou k := by
  change aeval ![oz' k, oz k ^ n * ou k] (X 1) = oz k ^ n * ou k; simp

lemma oz_mul_oz' (k : ℕ) : oz k * oz' k = 1 := by
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
  exact Ideal.subset_span (by simp)

lemma cy_pow (k : ℕ) : cy k ^ (k + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

lemma ou_pow (k : ℕ) : ou k ^ (k + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

lemma pow_rel {A : Type*} [CommRing A] {x y : A} (h : x * y = 1) {a b c d : ℕ}
    (hab : a + d = c + b) : x ^ a * y ^ b = x ^ c * y ^ d := by
  calc x ^ a * y ^ b = x ^ a * y ^ b * (x * y) ^ d := by rw [h, one_pow, mul_one]
    _ = x ^ (a + d) * y ^ (b + d) := by ring
    _ = x ^ (c + b) * y ^ (d + b) := by rw [hab, add_comm b d]
    _ = x ^ c * y ^ d * (x * y) ^ b := by ring
    _ = x ^ c * y ^ d := by rw [h, one_pow, mul_one]

/-! Base derivations -/

noncomputable def dz (k : ℕ) : Derivation ℂ (Chart k) (Chart k) :=
  descend _ (mkDerivation ℂ ![(1 : MvPolynomial (Fin 2) ℂ), 0]) (by
    apply span_stable
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    simp [Derivation.leibniz_pow])

noncomputable def th (k : ℕ) : Derivation ℂ (Chart k) (Chart k) :=
  descend _ (mkDerivation ℂ ![(0 : MvPolynomial (Fin 2) ℂ), X 1]) (by
    apply span_stable
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [Derivation.leibniz_pow, mkDerivation_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.add_sub_cancel, smul_eq_mul]
    rw [nsmul_eq_mul, ← pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

noncomputable def dZ (k : ℕ) : Derivation ℂ (Overlap k) (Overlap k) :=
  descend _ (mkDerivation ℂ ![(1 : MvPolynomial (Fin 3) ℂ), 0, -X 2 ^ 2]) (by
    apply span_stable
    intro s hs
    rcases hs with rfl | hs
    · convert Ideal.mul_mem_left _ (-(X 2 : MvPolynomial (Fin 3) ℂ))
        (Ideal.subset_span (Set.mem_insert (X 0 * X 2 - 1 : MvPolynomial (Fin 3) ℂ) _)) using 1
      rw [map_sub, Derivation.leibniz, mkDerivation_X, mkDerivation_X, Derivation.map_one_eq_zero]
      simp
      ring
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      simp [Derivation.leibniz_pow])

noncomputable def thU (k : ℕ) : Derivation ℂ (Overlap k) (Overlap k) :=
  descend _ (mkDerivation ℂ ![(0 : MvPolynomial (Fin 3) ℂ), X 1, 0]) (by
    apply span_stable
    intro s hs
    rcases hs with rfl | hs
    · simp
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      rw [Derivation.leibniz_pow, mkDerivation_X]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.add_sub_cancel, smul_eq_mul]
      rw [nsmul_eq_mul, ← pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

lemma dz_cx (k : ℕ) : dz k (cx k) = 1 := by simp [dz, descend_mk]
lemma dz_cy (k : ℕ) : dz k (cy k) = 0 := by simp [dz, descend_mk]
lemma th_cx (k : ℕ) : th k (cx k) = 0 := by simp [th, descend_mk]
lemma th_cy (k : ℕ) : th k (cy k) = cy k := by simp [th, descend_mk]
lemma dZ_oz (k : ℕ) : dZ k (oz k) = 1 := by simp [dZ, descend_mk]
lemma dZ_ou (k : ℕ) : dZ k (ou k) = 0 := by simp [dZ, descend_mk]
lemma dZ_oz' (k : ℕ) : dZ k (oz' k) = -(oz' k) ^ 2 := by simp [dZ, descend_mk]
lemma thU_oz (k : ℕ) : thU k (oz k) = 0 := by simp [thU, descend_mk]
lemma thU_ou (k : ℕ) : thU k (ou k) = ou k := by simp [thU, descend_mk]
lemma thU_oz' (k : ℕ) : thU k (oz' k) = 0 := by simp [thU, descend_mk]

end OMA.P_mo_335828

namespace OMA.P_mo_335828

open MvPolynomial OMA.S_mo_335828
open LaurentPolynomial (T T_add T_pow single_eq_C)

abbrev B (k : ℕ) : Type := Polynomial ℂ ⧸ Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (k + 1)}
abbrev Q (k : ℕ) : Type := LaurentPolynomial (B k)

noncomputable abbrev ub (k : ℕ) : B k := Ideal.Quotient.mk _ Polynomial.X

lemma ub_pow (k : ℕ) : ub k ^ (k + 1) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

noncomputable def Ψ (k : ℕ) : Overlap k →ₐ[ℂ] Q k :=
  Ideal.Quotient.liftₐ _ (aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k), T (-1)]) (by
    intro a ha
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp ha
    have h1 : aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k), T (-1)]
        (X 0 * X 2 - 1 : MvPolynomial (Fin 3) ℂ) = 0 := by
      simp only [map_sub, map_mul, aeval_X, map_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← T_add]; norm_num
    have h2 : aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k), T (-1)]
        (X 1 ^ (k + 1) : MvPolynomial (Fin 3) ℂ) = 0 := by
      simp only [map_pow, aeval_X]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← map_pow, ub_pow, map_zero]
    rw [map_add, map_mul, map_mul, h1, h2, mul_zero, mul_zero, add_zero])

lemma Ψ_oz (k : ℕ) : Ψ k (oz k) = T 1 := by
  change aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k), T (-1)] (X 0) = _; simp
lemma Ψ_ou (k : ℕ) : Ψ k (ou k) = LaurentPolynomial.C (ub k) := by
  change aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k), T (-1)] (X 1) = _; simp
lemma Ψ_oz' (k : ℕ) : Ψ k (oz' k) = T (-1) := by
  change aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k), T (-1)] (X 2) = _; simp

noncomputable def coeffB (k r : ℕ) : B k →ₗ[ℂ] ℂ :=
  qlift _ (if r ≤ k then Polynomial.lcoeff ℂ r else 0) (by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    split_ifs with h
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_mul_X_pow']
      rw [if_neg (by omega)]
    · rfl)

lemma coeffB_mk {k r : ℕ} (hr : r ≤ k) (p : Polynomial ℂ) :
    coeffB k r (Ideal.Quotient.mk _ p) = p.coeff r := by
  simp [coeffB, qlift_mk, hr]

noncomputable def evalQ (k : ℕ) (m : ℤ) : Q k →ₗ[ℂ] B k where
  toFun q := q.coeff m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def coeffQ (k r : ℕ) (m : ℤ) : Q k →ₗ[ℂ] ℂ := coeffB k r ∘ₗ evalQ k m

lemma coeffQ_apply (k r : ℕ) (m : ℤ) (q : Q k) : coeffQ k r m q = coeffB k r (q.coeff m) := rfl

lemma coeffQ_C (k r : ℕ) (m : ℤ) (b : B k) :
    coeffQ k r m (LaurentPolynomial.C b) = if m = 0 then coeffB k r b else 0 := by
  rw [coeffQ_apply, ← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega) | simp

lemma coeffQ_T_mul (k r : ℕ) (j m : ℤ) (q : Q k) :
    coeffQ k r m (T j * q) = coeffQ k r (m - j) q := by
  rw [coeffQ_apply, coeffQ_apply, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 2; ring

lemma coeffQ_C_mul (k r : ℕ) (m : ℤ) (b : B k) (q : Q k) :
    coeffQ k r m (LaurentPolynomial.C b * q) = coeffB k r (b * q.coeff m) := by
  rw [coeffQ_apply, ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

lemma coeffB_ub_mul {k r : ℕ} (hr : r + 1 ≤ k) (b : B k) :
    coeffB k (r + 1) (ub k * b) = coeffB k r b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, coeffB_mk hr, coeffB_mk (by omega), Polynomial.coeff_X_mul]

lemma coeffB_ub_pow_mul {k r : ℕ} (s : ℕ) (hr : r + s ≤ k) (b : B k) :
    coeffB k (r + s) (ub k ^ s * b) = coeffB k r b := by
  induction s generalizing r with
  | zero => simp
  | succ s ih =>
    rw [pow_succ (ub k) s, mul_comm (ub k ^ s), mul_assoc, show r + (s + 1) = (r + s) + 1 by ring,
      coeffB_ub_mul (by omega), ih (by omega)]

lemma coeffB_ub_pow {k r : ℕ} (hr : r ≤ k) (s : ℕ) :
    coeffB k r (ub k ^ s) = if s = r then 1 else 0 := by
  rw [← map_pow, coeffB_mk hr, Polynomial.coeff_X_pow]
  by_cases h : s = r
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h]

lemma fin2_eq (s : Fin 2 →₀ ℕ) (i r : ℕ) :
    s = Finsupp.single 0 i + Finsupp.single 1 r ↔ s 0 = i ∧ s 1 = r := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1⟩
    ext j; fin_cases j <;> simp [h0, h1]

lemma Ψr0_eq (k : ℕ) :
    ((Ψ k).comp (restrict0 k)).comp (Ideal.Quotient.mkₐ ℂ _) =
      aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k)] := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change Ψ k (restrict0 k (cx k)) = aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k)] (X 0)
    rw [r0_cx, Ψ_oz]; simp
  · change Ψ k (restrict0 k (cy k)) = aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k)] (X 1)
    rw [r0_cy, Ψ_ou]; simp

lemma Ψri_eq (n k : ℕ) :
    ((Ψ k).comp (restrictInf n k)).comp (Ideal.Quotient.mkₐ ℂ _) =
      aeval ![(T (-1) : Q k), T n * LaurentPolynomial.C (ub k)] := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change Ψ k (restrictInf n k (cx k)) =
      aeval ![(T (-1) : Q k), T n * LaurentPolynomial.C (ub k)] (X 0)
    rw [ri_cx, Ψ_oz']; simp
  · change Ψ k (restrictInf n k (cy k)) =
      aeval ![(T (-1) : Q k), T n * LaurentPolynomial.C (ub k)] (X 1)
    rw [ri_cy, map_mul, map_pow, Ψ_oz, Ψ_ou, T_pow]
    simp

lemma aeval_mono_Q {k : ℕ} (v : Fin 2 → Q k) (s : Fin 2 →₀ ℕ) (a : ℂ) :
    aeval v (monomial s a) = a • (v 0 ^ s 0 * v 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

lemma F0 {k r : ℕ} (hr : r ≤ k) (m : ℤ) (p : MvPolynomial (Fin 2) ℂ) :
    coeffQ k r m (Ψ k (restrict0 k (Ideal.Quotient.mk _ p))) =
      if 0 ≤ m then coeff (Finsupp.single 0 m.toNat + Finsupp.single 1 r) p else 0 := by
  have e : ∀ p, Ψ k (restrict0 k (Ideal.Quotient.mk _ p)) = aeval ![(T 1 : Q k), LaurentPolynomial.C (ub k)] p :=
    fun p => by rw [← Ψr0_eq]; rfl
  rw [e]
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [aeval_mono_Q, map_smul, coeff_monomial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [T_pow, ← map_pow, coeffQ_T_mul, coeffQ_C, coeffB_ub_pow hr]
    by_cases hm : 0 ≤ m
    · by_cases h0 : s 0 = m.toNat
      · by_cases h1 : s 1 = r
        · rw [if_pos hm, if_pos ((fin2_eq _ _ _).mpr ⟨h0, h1⟩), if_pos (by omega), if_pos h1,
            smul_eq_mul, mul_one]
        · rw [if_pos hm, if_neg (fun hs => h1 ((fin2_eq _ _ _).mp hs).2), if_pos (by omega),
            if_neg h1, smul_zero]
      · rw [if_pos hm, if_neg (fun hs => h0 ((fin2_eq _ _ _).mp hs).1), if_neg (by omega),
          smul_zero]
    · rw [if_neg hm, if_neg (by omega), smul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, coeff_add]
    split_ifs <;> simp

lemma Finf {n k r : ℕ} (hr : r ≤ k) (m : ℤ) (p : MvPolynomial (Fin 2) ℂ) :
    coeffQ k r m (Ψ k (restrictInf n k (Ideal.Quotient.mk _ p))) =
      if m ≤ (n : ℤ) * r then
        coeff (Finsupp.single 0 ((n : ℤ) * r - m).toNat + Finsupp.single 1 r) p
      else 0 := by
  have e : ∀ p, Ψ k (restrictInf n k (Ideal.Quotient.mk _ p)) =
      aeval ![(T (-1) : Q k), T n * LaurentPolynomial.C (ub k)] p :=
    fun p => by rw [← Ψri_eq]; rfl
  rw [e]
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [aeval_mono_Q, map_smul, coeff_monomial]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hp : (T (n : ℤ) * LaurentPolynomial.C (ub k) : Q k) ^ s 1 =
        T ((s 1 : ℤ) * n) * LaurentPolynomial.C (ub k ^ s 1) := by
      rw [show (T (n : ℤ) * LaurentPolynomial.C (ub k) : Q k) ^ s 1 =
        (T (n : ℤ)) ^ s 1 * (LaurentPolynomial.C (ub k)) ^ s 1 from
          mul_pow (T (n : ℤ) : Q k) (LaurentPolynomial.C (ub k)) (s 1), T_pow, map_pow]
    rw [T_pow, hp, ← mul_assoc, ← T_add, coeffQ_T_mul, coeffQ_C, coeffB_ub_pow hr]
    by_cases h1 : s 1 = r
    · have e1 : ((s 1 : ℕ) : ℤ) * (n : ℤ) = (n : ℤ) * r := by rw [h1]; ring
      rw [e1]
      generalize (n : ℤ) * r = N at *
      by_cases hm : m ≤ N
      · by_cases h0 : s 0 = (N - m).toNat
        · rw [if_pos hm, if_pos ((fin2_eq _ _ _).mpr ⟨h0, h1⟩), if_pos (by omega), if_pos h1,
            smul_eq_mul, mul_one]
        · rw [if_pos hm, if_neg (fun hs => h0 ((fin2_eq _ _ _).mp hs).1), if_neg (by omega),
            smul_zero]
      · rw [if_neg hm, if_neg (by omega), smul_zero]
    · rw [if_neg h1]
      simp only [ite_self, smul_zero]
      split_ifs with hm hs
      · exact absurd ((fin2_eq _ _ _).mp hs).2 h1
      · rfl
      · rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, coeff_add]
    split_ifs <;> simp

lemma chart_eq_zero {k : ℕ} (p : MvPolynomial (Fin 2) ℂ)
    (h : ∀ r ≤ k, ∀ i : ℕ, coeff (Finsupp.single 0 i + Finsupp.single 1 r) p = 0) :
    (Ideal.Quotient.mk _ p : Chart k) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem,
    show ({(X 1 : MvPolynomial (Fin 2) ℂ) ^ (k + 1)} : Set _) =
      (fun s => monomial s (1 : ℂ)) '' {Finsupp.single 1 (k + 1)} by
        rw [Set.image_singleton, X_pow_eq_monomial],
    mem_ideal_span_monomial_image]
  intro xi hxi
  refine ⟨_, rfl, ?_⟩
  rw [Finsupp.single_le_iff]
  by_contra hlt
  have := h (xi 1) (by omega) (xi 0)
  rw [← (fin2_eq xi (xi 0) (xi 1)).mpr ⟨rfl, rfl⟩] at this
  exact (mem_support_iff.mp hxi) this

end OMA.P_mo_335828

namespace OMA.P_mo_335828

open MvPolynomial OMA.S_mo_335828
open LaurentPolynomial (T T_add T_pow single_eq_C)

abbrev Triple (k : ℕ) : Type :=
  Derivation ℂ (Chart k) (Chart k) × Derivation ℂ (Chart k) (Chart k) ×
    Derivation ℂ (Overlap k) (Overlap k)

lemma E_oz' {k : ℕ} (E : Derivation ℂ (Overlap k) (Overlap k)) :
    E (oz' k) = -(oz' k) ^ 2 * E (oz k) := by
  have hl : E (oz k * oz' k) = 0 := by rw [oz_mul_oz', Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  calc E (oz' k) = (oz k * oz' k) * E (oz' k) := by rw [oz_mul_oz', one_mul]
    _ = oz' k * (oz k * E (oz' k) + oz' k * E (oz k)) - oz' k ^ 2 * E (oz k) := by ring
    _ = _ := by rw [hl]; ring

lemma eqA {n k : ℕ} {t : Triple k} (ht : t ∈ globalVectorFields n k) :
    restrictInf n k (t.2.1 (cx k)) = -(oz' k) ^ 2 * restrict0 k (t.1 (cx k)) := by
  have h1 := (ht (cx k)).1
  have h2 := (ht (cx k)).2
  rw [r0_cx] at h1
  rw [ri_cx] at h2
  rw [← h2, ← h1, E_oz']

lemma eqB {n k : ℕ} {t : Triple k} (ht : t ∈ globalVectorFields n k) :
    restrictInf n k (t.2.1 (cy k)) =
      (n : Overlap k) * oz k ^ (n - 1) * ou k * restrict0 k (t.1 (cx k)) +
        oz k ^ n * restrict0 k (t.1 (cy k)) := by
  have h1 := (ht (cx k)).1
  have h3 := (ht (cy k)).1
  have h4 := (ht (cy k)).2
  rw [r0_cx] at h1
  rw [r0_cy] at h3
  rw [ri_cy] at h4
  rw [← h4, ← h1, ← h3, Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

lemma eqC {k : ℕ} (D : Derivation ℂ (Chart k) (Chart k)) : cy k ^ k * D (cy k) = 0 := by
  have h := congrArg D (cy_pow k)
  rw [Derivation.leibniz_pow, map_zero, Nat.add_sub_cancel, smul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero k)

lemma Ψ_r0_mul_T {k r : ℕ} (hr : r ≤ k) (j m : ℤ) (p : MvPolynomial (Fin 2) ℂ) :
    coeffQ k r m (T j * Ψ k (restrict0 k (Ideal.Quotient.mk _ p))) =
      if 0 ≤ m - j then coeff (Finsupp.single 0 (m - j).toNat + Finsupp.single 1 r) p else 0 := by
  rw [coeffQ_T_mul, F0 hr]

lemma ri_inj {n k : ℕ} (x : Chart k) (h : restrictInf n k x = 0) : x = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  apply chart_eq_zero
  intro r hr i
  have := congrArg (fun q => coeffQ k r ((n : ℤ) * r - i) (Ψ k q)) h
  simp only [map_zero] at this
  rw [Finf hr, if_pos (by omega)] at this
  rw [← this]
  congr
  omega

lemma deriv_ext_chart {k : ℕ} (D : Derivation ℂ (Chart k) (Chart k))
    (h0 : D (cx k) = 0) (h1 : D (cy k) = 0) : D = 0 := by
  ext x
  have := quot_ext (AlgHom.id ℂ (Chart k)) D.toLinearMap 0
    (fun x y => by simp [Derivation.leibniz, smul_eq_mul]) (fun x y => by simp)
    (fun i => by fin_cases i <;> simp [h0, h1]) x
  simpa using this

lemma deriv_ext_overlap {k : ℕ} (E : Derivation ℂ (Overlap k) (Overlap k))
    (h0 : E (oz k) = 0) (h1 : E (ou k) = 0) : E = 0 := by
  have h2 : E (oz' k) = 0 := by rw [E_oz', h0, mul_zero]
  ext x
  have := quot_ext (AlgHom.id ℂ (Overlap k)) E.toLinearMap 0
    (fun x y => by simp [Derivation.leibniz, smul_eq_mul]) (fun x y => by simp)
    (fun i => by fin_cases i <;> simp [h0, h1, h2]) x
  simpa using this

def Iα (n k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (k + 1)).sigma (fun r => Finset.range (n * r + 3))
def Iβ (n k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range k).sigma (fun s => Finset.range (n * s + 1))

abbrev S (n k : ℕ) : Type := (Iα n k → ℂ) × (Iβ n k → ℂ)

noncomputable def Φ (n k : ℕ) : globalVectorFields n k →ₗ[ℂ] S n k where
  toFun t := (fun p => coeffQ k p.1.1 p.1.2 (Ψ k (restrict0 k (t.1.1 (cx k)))),
              fun q => coeffQ k (q.1.1 + 1) q.1.2 (Ψ k (restrict0 k (t.1.1 (cy k)))))
  map_add' := by intro s t; ext p <;> simp
  map_smul' := by intro c t; ext p <;> simp

lemma kernel {n k : ℕ} (t : Triple k) (hmem : t ∈ globalVectorFields n k)
    (hα : ∀ r ≤ k, ∀ i < n * r + 3, coeffQ k r i (Ψ k (restrict0 k (t.1 (cx k)))) = 0)
    (hβ : ∀ s < k, ∀ j < n * s + 1,
      coeffQ k (s + 1) j (Ψ k (restrict0 k (t.1 (cy k)))) = 0) : t = 0 := by
  obtain ⟨D0, Dinf, E⟩ := t
  simp only at hα hβ
  obtain ⟨p0, hp0⟩ := Ideal.Quotient.mk_surjective (D0 (cx k))
  obtain ⟨q0, hq0⟩ := Ideal.Quotient.mk_surjective (D0 (cy k))
  obtain ⟨p1, hp1⟩ := Ideal.Quotient.mk_surjective (Dinf (cx k))
  obtain ⟨q1, hq1⟩ := Ideal.Quotient.mk_surjective (Dinf (cy k))
  have hA := eqA hmem
  have hB := eqB hmem
  -- band for p0
  have bandα : ∀ r ≤ k, ∀ i : ℕ, n * r + 2 < i →
      coeff (Finsupp.single 0 i + Finsupp.single 1 r) p0 = 0 := by
    intro r hr i hi
    have := congrArg (fun q => coeffQ k r ((i : ℤ) - 2) (Ψ k q)) hA
    rw [← hp1, Finf hr, if_neg (by push_cast; omega), map_mul, map_neg, map_pow, Ψ_oz', T_pow,
      neg_mul, map_neg, ← hp0, Ψ_r0_mul_T hr, if_pos (by omega)] at this
    rw [show ((i : ℤ) - 2 - ((2 : ℕ) : ℤ) * -1).toNat = i by omega] at this
    linear_combination this
  have p0zero : ∀ r ≤ k, ∀ i : ℕ, coeff (Finsupp.single 0 i + Finsupp.single 1 r) p0 = 0 := by
    intro r hr i
    by_cases hi : i < n * r + 3
    · have := hα r hr i hi
      rw [← hp0, F0 hr, if_pos (by omega), Int.toNat_natCast] at this
      exact this
    · exact bandα r hr i (by omega)
  have hD0x : D0 (cx k) = 0 := by rw [← hp0]; exact chart_eq_zero p0 p0zero
  -- band for q0
  have bandβ : ∀ s, s + 1 ≤ k → ∀ j : ℕ, n * s < j →
      coeff (Finsupp.single 0 j + Finsupp.single 1 (s + 1)) q0 = 0 := by
    intro s hs j hj
    have := congrArg (fun q => coeffQ k (s + 1) ((j : ℤ) + n) (Ψ k q)) hB
    rw [← hq1, Finf hs, if_neg (by push_cast; nlinarith), hD0x, map_zero, mul_zero, zero_add,
      map_mul, map_pow, Ψ_oz, T_pow, ← hq0, Ψ_r0_mul_T hs, if_pos (by push_cast; omega)] at this
    rw [show ((j : ℤ) + n - (n : ℕ) * 1).toNat = j by omega] at this
    exact this.symm
  have q0zero : ∀ r ≤ k, ∀ i : ℕ, coeff (Finsupp.single 0 i + Finsupp.single 1 r) q0 = 0 := by
    intro r hr i
    rcases r with _ | s
    · have h := congrArg (fun q => coeffQ k k (i : ℤ) (Ψ k (restrict0 k q))) (eqC D0)
      simp only [map_zero, map_mul, map_pow, r0_cy, Ψ_ou, ← hq0] at h
      rw [← map_pow, coeffQ_C_mul] at h
      have e := coeffB_ub_pow_mul (k := k) (r := 0) k (by omega)
        ((Ψ k (restrict0 k (Ideal.Quotient.mk _ q0))).coeff i)
      rw [zero_add] at e
      rw [e, ← coeffQ_apply, F0 (Nat.zero_le k), if_pos (by omega), Int.toNat_natCast] at h
      exact h
    · by_cases hi : i < n * s + 1
      · have := hβ s (by omega) i hi
        rw [← hq0, F0 hr, if_pos (by omega), Int.toNat_natCast] at this
        exact this
      · exact bandβ s hr i (by omega)
  have hD0y : D0 (cy k) = 0 := by rw [← hq0]; exact chart_eq_zero q0 q0zero
  have hD0 : D0 = 0 := deriv_ext_chart D0 hD0x hD0y
  have hE : E = 0 := by
    apply deriv_ext_overlap
    · rw [← r0_cx, (hmem (cx k)).1, hD0x, map_zero]
    · rw [← r0_cy, (hmem (cy k)).1, hD0y, map_zero]
  have hDinf : Dinf = 0 := by
    ext a
    apply ri_inj (n := n)
    rw [← (hmem a).2, hE]
    rfl
  subst hD0 hE hDinf
  rfl

lemma Φ_inj {n k : ℕ} : Function.Injective (Φ n k) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have hmem : a - b ∈ globalVectorFields n k := by
    intro x
    simp only [Prod.fst_sub, Prod.snd_sub, Derivation.sub_apply, map_sub, (ha x).1, (hb x).1,
      (ha x).2, (hb x).2]
    exact ⟨trivial, trivial⟩
  have := kernel (a - b) hmem
    (fun r hr i hi => by
      have h := congrFun (congrArg Prod.fst hab) ⟨⟨r, i⟩, by simp [Iα]; omega⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h
      simp only [Prod.fst_sub, Derivation.sub_apply, map_sub, h, sub_self])
    (fun s hs j hj => by
      have h := congrFun (congrArg Prod.snd hab) ⟨⟨s, j⟩, by simp [Iβ]; omega⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at h
      simp only [Prod.fst_sub, Derivation.sub_apply, map_sub, h, sub_self])
  exact Subtype.ext (sub_eq_zero.mp this)

end OMA.P_mo_335828

namespace OMA.P_mo_335828

open MvPolynomial OMA.S_mo_335828
open LaurentPolynomial (T T_add T_pow single_eq_C)

noncomputable def tA (n k r i : ℕ) : Triple k :=
  ((cx k ^ i * cy k ^ r) • dz k,
   (-(cx k ^ (n * r + 2 - i) * cy k ^ r)) • dz k +
     ((n : Chart k) * cx k ^ (n * r + 1 - i) * cy k ^ r) • th k,
   (oz k ^ i * ou k ^ r) • dZ k)

noncomputable def tB (n k r : ℕ) : Triple k :=
  ((cx k ^ (n * r + 2) * cy k ^ r) • dz k - ((n : Chart k) * cx k ^ (n * r + 1) * cy k ^ r) • th k,
   (-(cy k ^ r)) • dz k,
   (oz k ^ (n * r + 2) * ou k ^ r) • dZ k -
     ((n : Overlap k) * oz k ^ (n * r + 1) * ou k ^ r) • thU k)

noncomputable def tC (n k s j : ℕ) : Triple k :=
  ((cx k ^ j * cy k ^ s) • th k, (cx k ^ (n * s - j) * cy k ^ s) • th k,
   (oz k ^ j * ou k ^ s) • thU k)

lemma compat_gen {k : ℕ} (φ : Chart k →ₐ[ℂ] Overlap k) (D : Derivation ℂ (Chart k) (Chart k))
    (E : Derivation ℂ (Overlap k) (Overlap k))
    (h0 : E (φ (cx k)) = φ (D (cx k))) (h1 : E (φ (cy k)) = φ (D (cy k))) (a : Chart k) :
    E (φ a) = φ (D a) :=
  quot_ext φ (E.toLinearMap ∘ₗ φ.toLinearMap) (φ.toLinearMap ∘ₗ D.toLinearMap)
    (fun x y => by simp [Derivation.leibniz, smul_eq_mul])
    (fun x y => by simp [Derivation.leibniz, smul_eq_mul])
    (fun i => by fin_cases i; exacts [h0, h1]) a

lemma mem_of_gen {n k : ℕ} (t : Triple k)
    (g1 : t.2.2 (oz k) = restrict0 k (t.1 (cx k)))
    (g2 : t.2.2 (ou k) = restrict0 k (t.1 (cy k)))
    (g3 : t.2.2 (oz' k) = restrictInf n k (t.2.1 (cx k)))
    (g4 : t.2.2 (oz k ^ n * ou k) = restrictInf n k (t.2.1 (cy k))) :
    t ∈ globalVectorFields n k := by
  intro a
  exact ⟨compat_gen _ _ _ (by rw [r0_cx]; exact g1) (by rw [r0_cy]; exact g2) a,
         compat_gen _ _ _ (by rw [ri_cx]; exact g3) (by rw [ri_cy]; exact g4) a⟩

lemma tA_mem {n k r i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n * r + 1) :
    tA n k r i ∈ globalVectorFields n k := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  apply mem_of_gen
  · simp [tA, r0_cx, r0_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · simp [tA, r0_cx, r0_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · simp [tA, ri_cx, ri_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
    have key := pow_rel (oz_mul_oz' k) (a := i) (b := 2) (c := (n + 1) * r)
      (d := (n + 1) * r + 2 - i) (by generalize (n + 1) * r = N at hi ⊢; omega)
    linear_combination (-(ou k) ^ r) * key
  · simp [tA, Derivation.leibniz, Derivation.leibniz_pow, ri_cx, ri_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
    have key := pow_rel (oz_mul_oz' k) (a := n + i) (b := 0) (c := (n + 1) * r + (n + 1))
      (d := (n + 1) * r + 1 - i) (by generalize (n + 1) * r = N at hi ⊢; omega)
    linear_combination ((n : Overlap k) + 1) * ou k ^ (r + 1) * key

lemma tB_mem {n k r : ℕ} (hn : 1 ≤ n) : tB n k r ∈ globalVectorFields n k := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  apply mem_of_gen
  · simp [tB, r0_cx, r0_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · simp [tB, r0_cx, r0_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · simp [tB, ri_cx, ri_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
    have key := pow_rel (oz_mul_oz' k) (a := (n + 1) * r + 2) (b := 2) (c := (n + 1) * r)
      (d := 0) (by omega)
    linear_combination (-(ou k) ^ r) * key
  · simp [tB, Derivation.leibniz, Derivation.leibniz_pow, ri_cx, ri_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
    ring

lemma tC_mem {n k s j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n * s) : tC n k s j ∈ globalVectorFields n k := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  apply mem_of_gen
  · simp [tC, r0_cx, r0_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · simp [tC, r0_cx, r0_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · simp [tC, ri_cx, ri_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · simp [tC, Derivation.leibniz, Derivation.leibniz_pow, ri_cx, ri_cy, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
    have key := pow_rel (oz_mul_oz' k) (a := n + 1 + j) (b := 0) (c := (n + 1) * s + (n + 1))
      (d := (n + 1) * s - j) (by generalize (n + 1) * s = N at hj ⊢; omega)
    linear_combination ou k ^ (s + 1) * key


lemma coeffQ_mono {k r : ℕ} (hr : r ≤ k) (m : ℤ) (i e : ℕ) :
    coeffQ k r m (Ψ k (restrict0 k (cx k ^ i * cy k ^ e))) = if m = i ∧ e = r then 1 else 0 := by
  rw [map_mul, map_pow, map_pow, r0_cx, r0_cy, map_mul, map_pow, map_pow, Ψ_oz, Ψ_ou, T_pow,
    ← map_pow, coeffQ_T_mul, coeffQ_C, coeffB_ub_pow hr]
  by_cases h1 : m = i
  · by_cases h2 : e = r
    · rw [if_pos (by omega), if_pos h2, if_pos ⟨h1, h2⟩]
    · rw [if_pos (by omega), if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg (by omega), if_neg (fun h => h1 h.1)]

lemma memIα {n k : ℕ} (p : Iα n k) : p.1.1 ≤ k ∧ p.1.2 < n * p.1.1 + 3 := by
  have := p.2
  simp only [Iα, Finset.mem_sigma, Finset.mem_range] at this
  omega

lemma memIβ {n k : ℕ} (q : Iβ n k) : q.1.1 < k ∧ q.1.2 < n * q.1.1 + 1 := by
  have := q.2
  simp only [Iβ, Finset.mem_sigma, Finset.mem_range] at this
  omega

lemma Iα_ext {n k : ℕ} (p p' : Iα n k) : p' = p ↔ p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2 := by
  obtain ⟨⟨a, b⟩, _⟩ := p
  obtain ⟨⟨a', b'⟩, _⟩ := p'
  simp

lemma Iβ_ext {n k : ℕ} (p p' : Iβ n k) : p' = p ↔ p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2 := by
  obtain ⟨⟨a, b⟩, _⟩ := p
  obtain ⟨⟨a', b'⟩, _⟩ := p'
  simp

noncomputable def vα {n k : ℕ} (hn : 1 ≤ n) (p : Iα n k) : globalVectorFields n k :=
  if h : p.1.2 ≤ n * p.1.1 + 1 then ⟨tA n k p.1.1 p.1.2, tA_mem hn h⟩
  else ⟨tB n k p.1.1, tB_mem hn⟩

noncomputable def vβ {n k : ℕ} (hn : 1 ≤ n) (q : Iβ n k) : globalVectorFields n k :=
  ⟨tC n k q.1.1 q.1.2, tC_mem hn (by have := memIβ q; omega)⟩

lemma Φ_vα {n k : ℕ} (hn : 1 ≤ n) (p : Iα n k) : Φ n k (vα hn p) = (Pi.single p 1, 0) := by
  obtain ⟨hr, hi⟩ := memIα p
  unfold vα
  split_ifs with h
  · ext p'
    · obtain ⟨hr', -⟩ := memIα p'
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, tA, Derivation.add_apply,
        Derivation.smul_apply, dz_cx, smul_eq_mul, mul_one]
      rw [coeffQ_mono hr', Pi.single_apply]
      by_cases hp : p' = p
      · obtain ⟨h1, h2⟩ := (Iα_ext p p').mp hp
        rw [if_pos hp, if_pos ⟨by omega, by omega⟩]
      · rw [if_neg hp, if_neg]
        rintro ⟨h1, h2⟩
        exact hp ((Iα_ext p p').mpr ⟨by omega, by omega⟩)
    · simp [Φ, tA, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · have hi2 : p.1.2 = n * p.1.1 + 2 := by omega
    ext p'
    · obtain ⟨hr', -⟩ := memIα p'
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, tB, Derivation.sub_apply,
        Derivation.smul_apply, dz_cx, th_cx, smul_eq_mul, mul_one, mul_zero, sub_zero]
      rw [← hi2, coeffQ_mono hr', Pi.single_apply]
      by_cases hp : p' = p
      · obtain ⟨h1, h2⟩ := (Iα_ext p p').mp hp
        rw [if_pos hp, if_pos ⟨by omega, by omega⟩]
      · rw [if_neg hp, if_neg]
        rintro ⟨h1, h2⟩
        exact hp ((Iα_ext p p').mpr ⟨by omega, by omega⟩)
    · obtain ⟨hs', hj'⟩ := memIβ p'
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, tB, Derivation.sub_apply,
        Derivation.smul_apply, dz_cy, th_cy, smul_eq_mul, mul_zero, zero_sub]
      have e : (n : Chart k) * cx k ^ (n * p.1.1 + 1) * cy k ^ p.1.1 * cy k =
          (n : ℂ) • (cx k ^ (n * p.1.1 + 1) * cy k ^ (p.1.1 + 1)) := by
        rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; ring
      have hne : ¬ (((p'.1.2 : ℕ) : ℤ) = ((n * p.1.1 + 1 : ℕ) : ℤ) ∧ p.1.1 + 1 = p'.1.1 + 1) := by
        rintro ⟨h1, h2⟩
        have h3 : p.1.1 = p'.1.1 := by omega
        rw [h3] at h1
        have h4 : p'.1.2 = n * p'.1.1 + 1 := by exact_mod_cast h1
        omega
      rw [e, map_neg, map_smul, map_neg, map_smul, map_neg, map_smul,
        coeffQ_mono (by omega), if_neg hne]
      simp

lemma Φ_vβ {n k : ℕ} (hn : 1 ≤ n) (q : Iβ n k) : Φ n k (vβ hn q) = (0, Pi.single q 1) := by
  obtain ⟨hs, hj⟩ := memIβ q
  ext q'
  · simp [Φ, vβ, tC, dz_cx, dz_cy, th_cx, th_cy, dZ_oz, dZ_ou, dZ_oz', thU_oz, thU_ou, thU_oz']
  · obtain ⟨hs', -⟩ := memIβ q'
    simp only [Φ, vβ, LinearMap.coe_mk, AddHom.coe_mk, tC, Derivation.smul_apply, th_cy,
      smul_eq_mul]
    rw [mul_assoc, ← pow_succ, coeffQ_mono (by omega), Pi.single_apply]
    by_cases hq : q' = q
    · obtain ⟨h1, h2⟩ := (Iβ_ext q q').mp hq
      rw [if_pos hq, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg hq, if_neg]
      rintro ⟨h1, h2⟩
      exact hq ((Iβ_ext q q').mpr ⟨by omega, by omega⟩)

lemma Φ_surj {n k : ℕ} (hn : 1 ≤ n) : Function.Surjective (Φ n k) := by
  intro f
  refine ⟨∑ p, f.1 p • vα hn p + ∑ q, f.2 q • vβ hn q, ?_⟩
  rw [map_add, map_sum, map_sum]
  simp only [map_smul, Φ_vα, Φ_vβ]
  ext x
  · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

lemma sum_id (n k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), (n * r + 3) + ∑ s ∈ Finset.range k, (n * s + 1) =
      n * k ^ 2 + 4 * k + 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun s => n * s + 1)]
    nlinarith [ih]

end OMA.P_mo_335828

theorem OMA.solution : type_of% @OMA.S_mo_335828.main := by
  intro n k hn
  let e := LinearEquiv.ofBijective (OMA.P_mo_335828.Φ n k)
    ⟨OMA.P_mo_335828.Φ_inj, OMA.P_mo_335828.Φ_surj hn⟩
  rw [e.rank_eq, rank_prod', rank_fun', rank_fun', Fintype.card_coe, Fintype.card_coe,
    OMA.P_mo_335828.Iα, OMA.P_mo_335828.Iβ, Finset.card_sigma, Finset.card_sigma]
  simp only [Finset.card_range]
  rw [← Nat.cast_add, OMA.P_mo_335828.sum_id]
