import OMAStatements.S_mo_447962

namespace OMA.P_mo_447962

open OMA.S_mo_447962 MeasureTheory Polynomial
open scoped BigOperators ENNReal Pointwise

/-! ### Section 1: Polynomial algebra, roots, and Vieta bijection on the ordered chamber -/

noncomputable def polyOfVec {d : ℕ} (x : Fin (d + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (d + 1), C (x i) * X ^ (i : ℕ)

noncomputable def monicPolyOfCoeffs {d : ℕ} (c : Fin d → ℝ) : ℝ[X] :=
  X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

lemma polyOfVec_coeff {d : ℕ} (x : Fin (d + 1) → ℝ) (k : ℕ) :
    (polyOfVec x).coeff k = if h : k < d + 1 then x ⟨k, h⟩ else 0 := by
  classical
  simp only [polyOfVec, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro b _
    have hne : k ≠ (b : ℕ) := fun h => hk (h ▸ b.isLt)
    simp [hne]

lemma monicPolyOfCoeffs_coeff {d : ℕ} (c : Fin d → ℝ) (k : ℕ) :
    (monicPolyOfCoeffs c).coeff k =
      if h : k < d then c ⟨k, h⟩ else if k = d then 1 else 0 := by
  classical
  simp only [monicPolyOfCoeffs, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff,
    coeff_C_mul_X_pow]
  by_cases h1 : k < d
  · have hne : k ≠ d := by omega
    have hsum : ∑ i : Fin d, (if k = (i : ℕ) then c i else 0) = c ⟨k, h1⟩ := by
      rw [Finset.sum_eq_single ⟨k, h1⟩]
      · simp
      · intro b _ hb
        have hneb : k ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
        simp [hneb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [h1, hne, hsum]
  · have hsum : ∑ i : Fin d, (if k = (i : ℕ) then c i else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      have hneb : k ≠ (b : ℕ) := by omega
      simp [hneb]
    by_cases h2 : k = d
    · rw [hsum]; simp [h2]
    · rw [hsum]; simp [h1, h2]

lemma polyOfVec_natDegree_le {d : ℕ} (x : Fin (d + 1) → ℝ) : (polyOfVec x).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [polyOfVec_coeff]
  have : ¬ k < d + 1 := by omega
  simp [this]

lemma polyOfVec_natDegree {d : ℕ} (x : Fin (d + 1) → ℝ) (hx : x (Fin.last d) ≠ 0) :
    (polyOfVec x).natDegree = d := by
  apply le_antisymm (polyOfVec_natDegree_le x)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [polyOfVec_coeff]
  simpa [Fin.last] using hx

lemma polyOfVec_ne_zero {d : ℕ} (x : Fin (d + 1) → ℝ) (hx : x (Fin.last d) ≠ 0) :
    polyOfVec x ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : ℝ[X] => p.coeff d) h
  rw [polyOfVec_coeff, coeff_zero] at h1
  exact hx (by simpa [Fin.last] using h1)

lemma polyOfVec_eq_C_mul_monic {d : ℕ} (x : Fin (d + 1) → ℝ) (hx : x (Fin.last d) ≠ 0) :
    polyOfVec x = C (x (Fin.last d)) *
      monicPolyOfCoeffs (fun i : Fin d => x i.castSucc / x (Fin.last d)) := by
  ext k
  rw [polyOfVec_coeff, coeff_C_mul, monicPolyOfCoeffs_coeff]
  by_cases h1 : k < d
  · have h1' : k < d + 1 := by omega
    simp only [dif_pos h1', dif_pos h1, Fin.castSucc_mk]
    exact (mul_div_cancel₀ _ hx).symm
  · by_cases h2 : k = d
    · subst h2
      simp [Fin.last]
    · have h3 : ¬ k < d + 1 := by omega
      simp [h1, h2, h3]

lemma monicPolyOfCoeffs_natDegree {d : ℕ} (c : Fin d → ℝ) :
    (monicPolyOfCoeffs c).natDegree = d := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [monicPolyOfCoeffs_coeff]
    have h1 : ¬ k < d := by omega
    have h2 : k ≠ d := by omega
    simp [h1, h2]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [monicPolyOfCoeffs_coeff]
    simp

lemma monicPolyOfCoeffs_monic {d : ℕ} (c : Fin d → ℝ) : (monicPolyOfCoeffs c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, monicPolyOfCoeffs_natDegree,
    monicPolyOfCoeffs_coeff]
  simp

lemma eq_monicPolyOfCoeffs {d : ℕ} (P : ℝ[X]) (hM : P.Monic) (hdeg : P.natDegree = d) :
    P = monicPolyOfCoeffs (fun i : Fin d => P.coeff (i : ℕ)) := by
  ext k
  rw [monicPolyOfCoeffs_coeff]
  split_ifs with h1 h2
  · rfl
  · subst h2
    rw [← hdeg]
    exact hM.leadingCoeff
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma monic_of_map_complex {P : ℝ[X]} (h : (P.map (algebraMap ℝ ℂ)).Monic) : P.Monic := by
  rw [Polynomial.Monic] at h ⊢
  rw [Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective] at h
  exact (algebraMap ℝ ℂ).injective (by simpa using h)

/-- Real quadratic corresponding to conjugate pair (z, conj z). -/
noncomputable def realQuad (z : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)

lemma realQuad_map_complex (z : ℂ) :
    (realQuad z).map (algebraMap ℝ ℂ) = (X - C z) * (X - C (starRingEnd ℂ z)) := by
  simp only [realQuad, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, Complex.coe_algebraMap]
  have hre : (2 * z.re : ℂ) = z + starRingEnd ℂ z := by
    apply Complex.ext <;> simp [two_mul]
  have hns : (Complex.normSq z : ℂ) = z * starRingEnd ℂ z := by
    rw [Complex.mul_conj]
  have hpoly : (X - C z) * (X - C (starRingEnd ℂ z)) =
      X ^ 2 - C (z + starRingEnd ℂ z) * X + C (z * starRingEnd ℂ z) := by
    simp only [map_add, map_mul]
    ring
  rw [hpoly, ← hre, ← hns]
  push_cast
  rfl

lemma realQuad_monic (z : ℂ) : (realQuad z).Monic := by
  apply monic_of_map_complex
  rw [realQuad_map_complex]
  exact (monic_X_sub_C z).mul (monic_X_sub_C _)

lemma realQuad_natDegree (z : ℂ) : (realQuad z).natDegree = 2 := by
  have h := Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective (p := realQuad z)
  rw [← h, realQuad_map_complex,
    Polynomial.natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    natDegree_X_sub_C, natDegree_X_sub_C]

lemma realQuad_eval_pos {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : 0 < (realQuad z).eval t := by
  simp only [realQuad, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C,
    Complex.normSq_apply]
  have h1 : t ^ 2 - 2 * z.re * t + (z.re * z.re + z.im * z.im) =
      (t - z.re) ^ 2 + z.im ^ 2 := by ring
  rw [h1]
  have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hz
  have hnn : 0 ≤ (t - z.re) ^ 2 := sq_nonneg _
  linarith

lemma realQuad_roots_eq_zero {z : ℂ} (hz : z.im ≠ 0) : (realQuad z).roots = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro t ht
  rw [mem_roots (realQuad_monic z).ne_zero, IsRoot] at ht
  linarith [realQuad_eval_pos hz t]

lemma rootTuple_lt {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) (a : Fin n) :
    rootTuple r z (Fin.castAdd (2 * l) a) = (r a : ℂ) := by
  simp [rootTuple, a.isLt]

lemma rootTuple_even {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) (b : Fin l) :
    rootTuple r z ⟨n + 2 * (b : ℕ), by omega⟩ = z b := by
  simp only [rootTuple]
  have hnot : ¬ n + 2 * (b : ℕ) < n := by omega
  simp only [dif_neg hnot, Nat.add_sub_cancel_left]
  have hmod : (2 * (b : ℕ)) % 2 = 0 := by omega
  simp only [if_pos hmod]
  congr 1; apply Fin.ext; dsimp; omega

lemma rootTuple_odd {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) (b : Fin l) :
    rootTuple r z ⟨n + (2 * (b : ℕ) + 1), by omega⟩ = starRingEnd ℂ (z b) := by
  simp only [rootTuple]
  have hnot : ¬ n + (2 * (b : ℕ) + 1) < n := by omega
  simp only [dif_neg hnot, Nat.add_sub_cancel_left]
  have hmod : (2 * (b : ℕ) + 1) % 2 ≠ 0 := by omega
  simp only [if_neg hmod]
  congr 2; apply Fin.ext; dsimp; omega

lemma monicPolyFromRoots_map_complex {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) :
    (monicPolyFromRoots r z).map (algebraMap ℝ ℂ) =
      ∏ i : Fin (n + 2 * l), (X - C (rootTuple r z i)) := by
  simp only [monicPolyFromRoots, Polynomial.map_mul, Polynomial.map_prod]
  have h1 : (∏ a : Fin n, (X - C (r a)).map (algebraMap ℝ ℂ)) =
      ∏ a : Fin n, (X - C ((r a : ℂ))) := by
    refine Finset.prod_congr rfl fun a _ => ?_; simp
  have h2 : (∏ b : Fin l, (X ^ 2 - C (2 * (z b).re) * X +
        C (Complex.normSq (z b))).map (algebraMap ℝ ℂ)) =
      ∏ b : Fin l, ((X - C (z b)) * (X - C (starRingEnd ℂ (z b)))) := by
    refine Finset.prod_congr rfl fun b _ => realQuad_map_complex (z b)
  rw [h1, h2, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    rw [rootTuple_lt]
  · -- Reindex Fin (2 * l) via finProdFinEquiv : Fin l × Fin 2 ≃ Fin (l * 2)
    have hmul : 2 * l = l * 2 := Nat.mul_comm 2 l
    let e : Fin l × Fin 2 ≃ Fin (2 * l) :=
      finProdFinEquiv.trans (finCongr hmul.symm)
    rw [← Fintype.prod_equiv e (fun p => X - C (rootTuple r z (Fin.natAdd n (e p))))
      (fun k => X - C (rootTuple r z (Fin.natAdd n k))) (fun _ => rfl)]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Fin.prod_univ_two]
    have he0 : Fin.natAdd n (e (b, 0)) = ⟨n + 2 * (b : ℕ), by omega⟩ := by
      apply Fin.ext; simp [e, finProdFinEquiv]
    have he1 : Fin.natAdd n (e (b, 1)) = ⟨n + (2 * (b : ℕ) + 1), by omega⟩ := by
      apply Fin.ext; simp [e, finProdFinEquiv]
      omega
    rw [he0, he1, rootTuple_even, rootTuple_odd]

lemma monicPolyFromRoots_monic {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) :
    (monicPolyFromRoots r z).Monic := by
  apply monic_of_map_complex
  rw [monicPolyFromRoots_map_complex]
  exact Polynomial.monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _

lemma monicPolyFromRoots_natDegree {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) :
    (monicPolyFromRoots r z).natDegree = n + 2 * l := by
  have h := Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective
    (p := monicPolyFromRoots r z)
  rw [← h, monicPolyFromRoots_map_complex,
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

lemma monicPolyFromRoots_roots {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ)
    (hz : ∀ b, 0 < (z b).im) :
    (monicPolyFromRoots r z).roots = Finset.univ.val.map r := by
  have h1 : (∏ a : Fin n, (X - C (r a))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ => monic_X_sub_C _
  have h2 : (∏ b : Fin l, realQuad (z b)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun b _ => realQuad_monic _
  change ((∏ a : Fin n, (X - C (r a))) * ∏ b : Fin l, realQuad (z b)).roots = _
  rw [roots_mul (mul_ne_zero h1.ne_zero h2.ne_zero)]
  have hr1 : (∏ a : Fin n, (X - C (r a))).roots = Finset.univ.val.map r := by
    have : (∏ a : Fin n, (X - C (r a))) = ((Finset.univ.val.map r).map (fun x => X - C x)).prod := by
      rw [Multiset.map_map]; rfl
    rw [this, Polynomial.roots_multiset_prod_X_sub_C]
  have hr2 : (∏ b : Fin l, realQuad (z b)).roots = 0 := by
    rw [Polynomial.roots_prod _ _ h2.ne_zero]
    exact Finset.sum_eq_zero fun b _ => realQuad_roots_eq_zero (hz b).ne'
  rw [hr1, hr2, add_zero]

lemma monicPolyFromRoots_complex_roots {n l : ℕ} (r : Fin n → ℝ) (z : Fin l → ℂ) :
    ((monicPolyFromRoots r z).map (algebraMap ℝ ℂ)).roots =
      Finset.univ.val.map (rootTuple r z) := by
  rw [monicPolyFromRoots_map_complex]
  have : (∏ i : Fin (n + 2 * l), (X - C (rootTuple r z i))) =
      ((Finset.univ.val.map (rootTuple r z)).map (fun x => X - C x)).prod := by
    rw [Multiset.map_map]; rfl
  rw [this, Polynomial.roots_multiset_prod_X_sub_C]

/-- Strong induction factorization of any monic real polynomial into linear factors
and real quadratics with upper-half-plane roots. -/
lemma monic_real_poly_factorization :
    ∀ d : ℕ, ∀ P : ℝ[X], P.Monic → P.natDegree = d →
      ∃ (rs : Multiset ℝ) (zs : Multiset ℂ),
        (∀ z ∈ zs, 0 < z.im) ∧
        rs.card + 2 * zs.card = d ∧
        P = (rs.map (fun r => X - C r)).prod * (zs.map realQuad).prod := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hM hdeg
    by_cases h0 : d = 0
    · refine ⟨0, 0, by simp, by simp [h0], ?_⟩
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM (by omega)
      simp [hP1]
    · by_cases hreal : ∃ r : ℝ, P.IsRoot r
      · rcases hreal with ⟨r, hr⟩
        obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
        have hQne : Q ≠ 0 := by
          rintro rfl; rw [mul_zero] at hPQ; exact hM.ne_zero hPQ
        have hQM : Q.Monic := by
          have hlc := hM.leadingCoeff
          rw [hPQ, Polynomial.leadingCoeff_mul, (monic_X_sub_C r).leadingCoeff, one_mul] at hlc
          exact hlc
        have hQdeg : Q.natDegree = d - 1 := by
          have := hdeg
          rw [hPQ, Polynomial.natDegree_mul (X_sub_C_ne_zero r) hQne, natDegree_X_sub_C] at this
          omega
        obtain ⟨rs, zs, hzs, hcard, hQfac⟩ := ih (d - 1) (by omega) Q hQM hQdeg
        refine ⟨r ::ₘ rs, zs, hzs, by simp; omega, ?_⟩
        rw [hPQ, hQfac, Multiset.map_cons, Multiset.prod_cons, mul_assoc]
      · push Not at hreal
        have hPCdeg : (P.map (algebraMap ℝ ℂ)).natDegree = d := by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hdeg]
        have hPCne_unit : (P.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
          rw [Polynomial.degree_eq_natDegree (Polynomial.map_monic_ne_zero hM), hPCdeg]
          exact_mod_cast h0
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℝ ℂ)) hPCne_unit
        have hwim : w.im ≠ 0 := by
          intro him
          have hwreal : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
          rw [hwreal] at hw
          have hP0 : P.IsRoot w.re := by
            rw [Polynomial.IsRoot]
            have hceval : ((P.eval w.re : ℝ) : ℂ) = (P.map (algebraMap ℝ ℂ)).eval (w.re : ℂ) := by
              simpa [Complex.coe_algebraMap] using (Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := P) (x := w.re)).symm
            have h0c : ((P.eval w.re : ℝ) : ℂ) = 0 := by rw [hceval]; exact hw
            exact_mod_cast h0c
          exact hreal w.re hP0
        let z : ℂ := if 0 < w.im then w else starRingEnd ℂ w
        have hzim : 0 < z.im := by
          dsimp [z]
          split_ifs with h
          · exact h
          · simp only [Complex.conj_im]
            have : w.im < 0 := lt_of_le_of_ne (not_lt.mp h) hwim
            linarith
        have hroot_w : Polynomial.aeval w P = 0 := by
          simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hw
        have hroot_cw : Polynomial.aeval (starRingEnd ℂ w) P = 0 := by
          have := Polynomial.aeval_conj P w
          rw [hroot_w, map_zero] at this
          exact this
        have hroot_z : (P.map (algebraMap ℝ ℂ)).IsRoot z := by
          dsimp [z]
          split_ifs
          · exact hw
          · simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hroot_cw
        have hroot_cz : (P.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
          dsimp [z]
          split_ifs
          · simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hroot_cw
          · simpa [starRingEnd_self_apply] using hw
        have hzne : z ≠ starRingEnd ℂ z := by
          intro heq
          have := congrArg Complex.im heq
          simp at this
          linarith
        have hdvdC : (realQuad z).map (algebraMap ℝ ℂ) ∣ P.map (algebraMap ℝ ℂ) := by
          rw [realQuad_map_complex]
          have h1 : (X - C z) ∣ P.map (algebraMap ℝ ℂ) := Polynomial.dvd_iff_isRoot.mpr hroot_z
          have h2 : (X - C (starRingEnd ℂ z)) ∣ P.map (algebraMap ℝ ℂ) :=
            Polynomial.dvd_iff_isRoot.mpr hroot_cz
          have hcop : IsCoprime (X - C z) (X - C (starRingEnd ℂ z)) :=
            Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr hzne))
          exact hcop.mul_dvd h1 h2
        have hdvdR : realQuad z ∣ P := by
          have hdiv := Polynomial.modByMonic_add_div P (realQuad z)
          have hremC : (P %ₘ realQuad z).map (algebraMap ℝ ℂ) = 0 := by
            have hdvdRem : (realQuad z).map (algebraMap ℝ ℂ) ∣
                (P %ₘ realQuad z).map (algebraMap ℝ ℂ) := by
              have h1 : P %ₘ realQuad z = P - realQuad z * (P /ₘ realQuad z) := by
                linear_combination hdiv
              rw [h1, Polynomial.map_sub, Polynomial.map_mul]
              exact dvd_sub hdvdC (dvd_mul_right _ _)
            by_contra hne
            have hle := Polynomial.natDegree_le_of_dvd hdvdRem hne
            rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
              Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
              realQuad_natDegree] at hle
            have hlt : (P %ₘ realQuad z).degree < (realQuad z).degree :=
              Polynomial.degree_modByMonic_lt P (realQuad_monic z)
            have hneR : P %ₘ realQuad z ≠ 0 := fun h => hne (by simp [h])
            rw [Polynomial.degree_eq_natDegree hneR,
              Polynomial.degree_eq_natDegree (realQuad_monic z).ne_zero,
              realQuad_natDegree] at hlt
            norm_cast at hlt
            omega
          have hrem0 : P %ₘ realQuad z = 0 :=
            (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp hremC
          exact ⟨P /ₘ realQuad z, by linear_combination -hdiv + hrem0⟩
        obtain ⟨Q, hPQ⟩ := hdvdR
        have hQne : Q ≠ 0 := by
          rintro rfl; rw [mul_zero] at hPQ; exact hM.ne_zero hPQ
        have hQM : Q.Monic := by
          have hlc := hM.leadingCoeff
          rw [hPQ, Polynomial.leadingCoeff_mul, (realQuad_monic z).leadingCoeff, one_mul] at hlc
          exact hlc
        have hQdeg : Q.natDegree = d - 2 := by
          have := hdeg
          rw [hPQ, Polynomial.natDegree_mul (realQuad_monic z).ne_zero hQne, realQuad_natDegree] at this
          omega
        have hdge2 : 2 ≤ d := by
          have := hdeg
          rw [hPQ, Polynomial.natDegree_mul (realQuad_monic z).ne_zero hQne, realQuad_natDegree] at this
          omega
        obtain ⟨rs, zs, hzs, hcard, hQfac⟩ := ih (d - 2) (by omega) Q hQM hQdeg
        refine ⟨rs, z ::ₘ zs, ?_, by simp; omega, ?_⟩
        · intro w hw
          rcases Multiset.mem_cons.mp hw with rfl | hw'
          · exact hzim
          · exact hzs w hw'
        · rw [hPQ, hQfac, Multiset.map_cons, Multiset.prod_cons]
          ring

lemma card_roots_le_and_mod_two {p : ℝ[X]} (hp : p ≠ 0) :
    p.roots.card ≤ p.natDegree ∧ p.roots.card % 2 = p.natDegree % 2 := by
  let P : ℝ[X] := C p.leadingCoeff⁻¹ * p
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hPM : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hPdeg : P.natDegree = p.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
  have hProots : P.roots = p.roots := by
    rw [Polynomial.roots_C_mul _ (inv_ne_zero hlc)]
  obtain ⟨rs, zs, hzs, hcard, hPfac⟩ := monic_real_poly_factorization P.natDegree P hPM rfl
  have h1_mem : (0 : ℝ[X]) ∉ rs.map (fun r => X - C r) := by
    intro h0; rcases Multiset.mem_map.mp h0 with ⟨r, _, hr⟩; exact X_sub_C_ne_zero r hr
  have h2_mem : (0 : ℝ[X]) ∉ zs.map realQuad := by
    intro h0; rcases Multiset.mem_map.mp h0 with ⟨z, _, hz⟩; exact (realQuad_monic z).ne_zero hz
  have h1 : (rs.map (fun r => X - C r)).prod ≠ 0 := Multiset.prod_ne_zero h1_mem
  have h2 : (zs.map realQuad).prod ≠ 0 := Multiset.prod_ne_zero h2_mem
  have hr : P.roots = rs := by
    rw [hPfac, roots_mul (mul_ne_zero h1 h2), Polynomial.roots_multiset_prod_X_sub_C]
    have hr2 : (zs.map realQuad).prod.roots = 0 := by
      rw [Polynomial.roots_multiset_prod _ h2_mem, Multiset.eq_zero_iff_forall_notMem]
      intro t ht
      rcases Multiset.mem_bind.mp ht with ⟨q, hq, hqt⟩
      rcases Multiset.mem_map.mp hq with ⟨z, hz, rfl⟩
      rw [realQuad_roots_eq_zero (hzs z hz).ne'] at hqt
      exact Multiset.notMem_zero t hqt
    rw [hr2, add_zero]
  rw [← hProots, ← hPdeg, hr]
  omega

/-- Lexicographic strict order on ℂ via `Prod.Lex ℝ ℝ`. -/
def toLexC (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, z.im)

lemma toLexC_injective : Function.Injective toLexC := by
  intro z₁ z₂ h
  have h' : (z₁.re, z₁.im) = (z₂.re, z₂.im) := congrArg ofLex h
  exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- The strictly ordered chamber U_{n,l} in (Fin n → ℝ) × (Fin l → ℂ). -/
def orderedChamber (n l : ℕ) : Set ((Fin n → ℝ) × (Fin l → ℂ)) :=
  {p | StrictMono p.1 ∧ (∀ b, 0 < (p.2 b).im) ∧ StrictMono (fun b => toLexC (p.2 b))}

lemma measurableSet_orderedChamber (n l : ℕ) : MeasurableSet (orderedChamber n l) := by
  have h1 : MeasurableSet {p : (Fin n → ℝ) × (Fin l → ℂ) | StrictMono p.1} := by
    have : {p : (Fin n → ℝ) × (Fin l → ℂ) | StrictMono p.1} =
        ⋂ (a₁ : Fin n) (a₂ : Fin n) (_ : a₁ < a₂), {p | p.1 a₁ < p.1 a₂} := by
      ext p; simp [StrictMono]
    rw [this]
    refine MeasurableSet.iInter fun a₁ => MeasurableSet.iInter fun a₂ => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt ((continuous_apply a₁).comp continuous_fst).measurable
      ((continuous_apply a₂).comp continuous_fst).measurable
  have h2 : MeasurableSet {p : (Fin n → ℝ) × (Fin l → ℂ) | ∀ b, 0 < (p.2 b).im} := by
    have : {p : (Fin n → ℝ) × (Fin l → ℂ) | ∀ b, 0 < (p.2 b).im} =
        ⋂ b : Fin l, {p | (0 : ℝ) < (p.2 b).im} := by
      ext p; simp
    rw [this]
    refine MeasurableSet.iInter fun b => ?_
    exact measurableSet_lt measurable_const
      (Complex.continuous_im.comp ((continuous_apply b).comp continuous_snd)).measurable
  have h3 : MeasurableSet {p : (Fin n → ℝ) × (Fin l → ℂ) | StrictMono (fun b => toLexC (p.2 b))} := by
    have : {p : (Fin n → ℝ) × (Fin l → ℂ) | StrictMono (fun b => toLexC (p.2 b))} =
        ⋂ (b₁ : Fin l) (b₂ : Fin l) (_ : b₁ < b₂),
          ({p | (p.2 b₁).re < (p.2 b₂).re} ∪
            ({p | (p.2 b₁).re = (p.2 b₂).re} ∩ {p | (p.2 b₁).im < (p.2 b₂).im})) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff, StrictMono,
        toLexC, Prod.Lex.lt_iff]
      rfl
    rw [this]
    refine MeasurableSet.iInter fun b₁ => MeasurableSet.iInter fun b₂ => MeasurableSet.iInter fun _ => ?_
    refine MeasurableSet.union ?_ (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_lt
        (Complex.continuous_re.comp ((continuous_apply b₁).comp continuous_snd)).measurable
        (Complex.continuous_re.comp ((continuous_apply b₂).comp continuous_snd)).measurable
    · exact measurableSet_eq_fun
        (Complex.continuous_re.comp ((continuous_apply b₁).comp continuous_snd)).measurable
        (Complex.continuous_re.comp ((continuous_apply b₂).comp continuous_snd)).measurable
    · exact measurableSet_lt
        (Complex.continuous_im.comp ((continuous_apply b₁).comp continuous_snd)).measurable
        (Complex.continuous_im.comp ((continuous_apply b₂).comp continuous_snd)).measurable
  exact h1.inter (h2.inter h3)

lemma rootTuple_injective_of_mem_chamber {n l : ℕ} {p : (Fin n → ℝ) × (Fin l → ℂ)}
    (hp : p ∈ orderedChamber n l) : Function.Injective (rootTuple p.1 p.2) := by
  rcases hp with ⟨hr, him, hz⟩
  have hzinj : Function.Injective p.2 := fun b₁ b₂ h => hz.injective (by simp [h])
  intro i₁ i₂ heq
  by_cases h1 : (i₁ : ℕ) < n <;> by_cases h2 : (i₂ : ℕ) < n
  · simp only [rootTuple, dif_pos h1, dif_pos h2] at heq
    have hreq : p.1 ⟨i₁, h1⟩ = p.1 ⟨i₂, h2⟩ := by exact_mod_cast heq
    have hfin : (⟨(i₁ : ℕ), h1⟩ : Fin n) = ⟨(i₂ : ℕ), h2⟩ := hr.injective hreq
    have hval : (i₁ : ℕ) = (i₂ : ℕ) := congrArg (fun x : Fin n => x.val) hfin
    exact Fin.ext hval
  · simp only [rootTuple, dif_pos h1, dif_neg h2] at heq
    have him2 := congrArg Complex.im heq
    simp only [Complex.ofReal_im] at him2
    split_ifs at him2
    · linarith [him ⟨((i₂ : ℕ) - n) / 2, by omega⟩]
    · simp only [Complex.conj_im] at him2
      linarith [him ⟨((i₂ : ℕ) - n) / 2, by omega⟩]
  · simp only [rootTuple, dif_neg h1, dif_pos h2] at heq
    have him2 := congrArg Complex.im heq
    simp only [Complex.ofReal_im] at him2
    split_ifs at him2
    · linarith [him ⟨((i₁ : ℕ) - n) / 2, by omega⟩]
    · simp only [Complex.conj_im] at him2
      linarith [him ⟨((i₁ : ℕ) - n) / 2, by omega⟩]
  · simp only [rootTuple, dif_neg h1, dif_neg h2] at heq
    split_ifs at heq with hm1 hm2 hm2
    · have hb := hzinj heq
      have hdiv : ((i₁ : ℕ) - n) / 2 = ((i₂ : ℕ) - n) / 2 := congrArg Fin.val hb
      exact Fin.ext (by omega)
    · have him_eq := congrArg Complex.im heq
      simp only [Complex.conj_im] at him_eq
      linarith [him ⟨((i₁ : ℕ) - n) / 2, by omega⟩, him ⟨((i₂ : ℕ) - n) / 2, by omega⟩]
    · have him_eq := congrArg Complex.im heq
      simp only [Complex.conj_im] at him_eq
      linarith [him ⟨((i₁ : ℕ) - n) / 2, by omega⟩, him ⟨((i₂ : ℕ) - n) / 2, by omega⟩]
    · have heq' : p.2 ⟨((i₁ : ℕ) - n) / 2, by omega⟩ = p.2 ⟨((i₂ : ℕ) - n) / 2, by omega⟩ :=
        starRingEnd ℂ |>.injective heq
      have hb := hzinj heq'
      have hdiv : ((i₁ : ℕ) - n) / 2 = ((i₂ : ℕ) - n) / 2 := congrArg Fin.val hb
      exact Fin.ext (by omega)

lemma strictMono_eq_of_map_eq {α : Type*} [LinearOrder α] {m : ℕ}
    {f g : Fin m → α} (hf : StrictMono f) (hg : StrictMono g)
    (hmap : Finset.univ.val.map f = Finset.univ.val.map g) : f = g := by
  have hset : Finset.image f Finset.univ = Finset.image g Finset.univ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hmem : x ∈ Finset.univ.val.map f ↔ x ∈ Finset.univ.val.map g := by rw [hmap]
    simpa [Multiset.mem_map] using hmem
  have hcardf : (Finset.image f Finset.univ).card = m := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have hcardg : (Finset.image g Finset.univ).card = m := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_fin]
  have h1 : f = (Finset.image g Finset.univ).orderEmbOfFin hcardg :=
    Finset.orderEmbOfFin_unique hcardg (fun i => by rw [← hset]; simp) hf
  have h2 : g = (Finset.image g Finset.univ).orderEmbOfFin hcardg :=
    Finset.orderEmbOfFin_unique hcardg (fun i => by simp) hg
  exact h1.trans h2.symm

lemma injOn_monicPolyFromRoots (n l : ℕ) :
    Set.InjOn (fun p : (Fin n → ℝ) × (Fin l → ℂ) => monicPolyFromRoots p.1 p.2)
      (orderedChamber n l) := by
  intro p hp q hq heq
  dsimp only at heq
  rcases hp with ⟨hpr, hpim, hpz⟩
  rcases hq with ⟨hqr, hqim, hqz⟩
  have hr_mult : Finset.univ.val.map p.1 = Finset.univ.val.map q.1 := by
    rw [← monicPolyFromRoots_roots p.1 p.2 hpim, ← monicPolyFromRoots_roots q.1 q.2 hqim, heq]
  have hr_eq : p.1 = q.1 := strictMono_eq_of_map_eq hpr hqr hr_mult
  have hc_mult : Finset.univ.val.map (rootTuple p.1 p.2) =
      Finset.univ.val.map (rootTuple q.1 q.2) := by
    rw [← monicPolyFromRoots_complex_roots p.1 p.2, ← monicPolyFromRoots_complex_roots q.1 q.2, heq]
  have hfilt : ∀ (r : Fin n → ℝ) (z : Fin l → ℂ), (∀ b, 0 < (z b).im) →
      (Finset.univ.val.map (rootTuple r z)).filter (fun w : ℂ => 0 < w.im) =
        Finset.univ.val.map z := by
    intro r z hzim
    apply Multiset.ext.mpr
    intro w
    rw [Multiset.count_filter]
    split_ifs with hw
    · rw [Multiset.count_map, Multiset.count_map]
      have hcard : (Finset.univ.filter (fun i : Fin (n + 2 * l) => w = rootTuple r z i)).card =
          (Finset.univ.filter (fun b : Fin l => w = z b)).card := by
        refine Finset.card_bij (fun i hi => ⟨((i : ℕ) - n) / 2, ?_⟩) ?_ ?_ ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_cases hlt : (i : ℕ) < n
          · simp only [rootTuple, dif_pos hlt] at hi
            have : w.im = 0 := by rw [hi]; simp
            linarith
          · omega
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases h1 : (i : ℕ) < n
          · simp only [rootTuple, dif_pos h1] at hi
            have : w.im = 0 := by rw [hi]; simp
            linarith
          · simp only [rootTuple, dif_neg h1] at hi
            split_ifs at hi with hmod
            · exact hi
            · have : w.im = -(z ⟨((i : ℕ) - n) / 2, by omega⟩).im := by rw [hi]; simp
              linarith [hzim ⟨((i : ℕ) - n) / 2, by omega⟩]
        · intro i₁ hi₁ i₂ hi₂ hbij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have h1 : ¬ (i₁ : ℕ) < n := by
            intro hlt; simp only [rootTuple, dif_pos hlt] at hi₁
            have : w.im = 0 := by rw [hi₁]; simp
            linarith
          have h2 : ¬ (i₂ : ℕ) < n := by
            intro hlt; simp only [rootTuple, dif_pos hlt] at hi₂
            have : w.im = 0 := by rw [hi₂]; simp
            linarith
          have hm1 : ((i₁ : ℕ) - n) % 2 = 0 := by
            by_contra hne
            simp only [rootTuple, dif_neg h1, if_neg hne] at hi₁
            have him_eq := congrArg Complex.im hi₁
            simp only [Complex.conj_im] at him_eq
            linarith [hzim ⟨((i₁ : ℕ) - n) / 2, by omega⟩]
          have hm2 : ((i₂ : ℕ) - n) % 2 = 0 := by
            by_contra hne
            simp only [rootTuple, dif_neg h2, if_neg hne] at hi₂
            have him_eq := congrArg Complex.im hi₂
            simp only [Complex.conj_im] at him_eq
            linarith [hzim ⟨((i₂ : ℕ) - n) / 2, by omega⟩]
          have hdiv : ((i₁ : ℕ) - n) / 2 = ((i₂ : ℕ) - n) / 2 := congrArg Fin.val hbij
          exact Fin.ext (by omega)
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          refine ⟨⟨n + 2 * (b : ℕ), by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [rootTuple_even]
            exact hb
          · apply Fin.ext; dsimp; omega
      simpa [Finset.card_def, Finset.filter_val] using hcard
    · symm
      rw [Multiset.count_eq_zero, Multiset.mem_map]
      rintro ⟨b, _, rfl⟩
      exact hw (hzim b)
  have hz_mult : Finset.univ.val.map p.2 = Finset.univ.val.map q.2 := by
    rw [← hfilt p.1 p.2 hpim, ← hfilt q.1 q.2 hqim, hc_mult]
  have hzlex_mult : Finset.univ.val.map (fun b => toLexC (p.2 b)) =
      Finset.univ.val.map (fun b => toLexC (q.2 b)) := by
    have h1 : Finset.univ.val.map (fun b => toLexC (p.2 b)) =
        (Finset.univ.val.map p.2).map toLexC := by rw [Multiset.map_map]; rfl
    have h2 : Finset.univ.val.map (fun b => toLexC (q.2 b)) =
        (Finset.univ.val.map q.2).map toLexC := by rw [Multiset.map_map]; rfl
    rw [h1, h2, hz_mult]
  have hzlex_eq := strictMono_eq_of_map_eq hpz hqz hzlex_mult
  have hz_eq : p.2 = q.2 := funext fun b => toLexC_injective (congrFun hzlex_eq b)
  exact Prod.ext hr_eq hz_eq

/-- Surjectivity onto monic simple polynomials of degree n + 2l with n real roots. -/
lemma exists_in_orderedChamber_of_simple {n l : ℕ} (P : ℝ[X])
    (hM : P.Monic) (hdeg : P.natDegree = n + 2 * l) (hroots : P.roots.card = n)
    (hsimple : ∀ w : ℂ, Polynomial.aeval w P = 0 → Polynomial.aeval w P.derivative ≠ 0) :
    ∃ p ∈ orderedChamber n l, monicPolyFromRoots p.1 p.2 = P := by
  obtain ⟨rs, zs, hzs, hcard, hPfac⟩ := monic_real_poly_factorization (n + 2 * l) P hM hdeg
  have h1_mem : (0 : ℝ[X]) ∉ rs.map (fun r => X - C r) := by
    intro h0; rcases Multiset.mem_map.mp h0 with ⟨r, _, hr⟩; exact X_sub_C_ne_zero r hr
  have h2_mem : (0 : ℝ[X]) ∉ zs.map realQuad := by
    intro h0; rcases Multiset.mem_map.mp h0 with ⟨z, _, hz⟩; exact (realQuad_monic z).ne_zero hz
  have h1 : (rs.map (fun r => X - C r)).prod ≠ 0 := Multiset.prod_ne_zero h1_mem
  have h2 : (zs.map realQuad).prod ≠ 0 := Multiset.prod_ne_zero h2_mem
  have hr_eq : P.roots = rs := by
    rw [hPfac, roots_mul (mul_ne_zero h1 h2), Polynomial.roots_multiset_prod_X_sub_C]
    have hr2 : (zs.map realQuad).prod.roots = 0 := by
      rw [Polynomial.roots_multiset_prod _ h2_mem, Multiset.eq_zero_iff_forall_notMem]
      intro t ht
      rcases Multiset.mem_bind.mp ht with ⟨q, hq, hqt⟩
      rcases Multiset.mem_map.mp hq with ⟨z, hz, rfl⟩
      rw [realQuad_roots_eq_zero (hzs z hz).ne'] at hqt
      exact Multiset.notMem_zero t hqt
    rw [hr2, add_zero]
  have hrscard : rs.card = n := by rw [← hr_eq, hroots]
  have hzscard : zs.card = l := by omega
  have hPC_nodup : (P.map (algebraMap ℝ ℂ)).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro w
    by_contra hgt
    push Not at hgt
    have hmul : 2 ≤ (P.map (algebraMap ℝ ℂ)).rootMultiplicity w := by
      rwa [Polynomial.count_roots] at hgt
    have hdvd2 : (X - C w) ^ 2 ∣ P.map (algebraMap ℝ ℂ) :=
      (Polynomial.le_rootMultiplicity_iff (Polynomial.map_monic_ne_zero hM)).mp hmul
    rcases hdvd2 with ⟨Q, hQ⟩
    have hw0 : Polynomial.aeval w P = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ]
      simp
    have hw'0 : Polynomial.aeval w P.derivative = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.derivative_map, hQ]
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    exact hsimple w hw0 hw'0
  have hPC_roots : (P.map (algebraMap ℝ ℂ)).roots =
      rs.map (algebraMap ℝ ℂ) + zs + zs.map (starRingEnd ℂ) := by
    have hmap : P.map (algebraMap ℝ ℂ) =
        ((rs.map (algebraMap ℝ ℂ)).map (fun w => X - C w)).prod *
        (zs.map (fun w => X - C w)).prod *
        ((zs.map (starRingEnd ℂ)).map (fun w => X - C w)).prod := by
      rw [hPfac, Polynomial.map_mul, Polynomial.map_multiset_prod, Polynomial.map_multiset_prod,
        Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map]
      have ha : (rs.map (Polynomial.map (algebraMap ℝ ℂ) ∘ fun r => X - C r)).prod =
          (rs.map ((fun w => X - C w) ∘ algebraMap ℝ ℂ)).prod := by
        congr 1; apply Multiset.map_congr rfl; intro r _; simp
      have hb : (zs.map (Polynomial.map (algebraMap ℝ ℂ) ∘ realQuad)).prod =
          (zs.map (fun w => X - C w)).prod *
          (zs.map ((fun w => X - C w) ∘ starRingEnd ℂ)).prod := by
        rw [← Multiset.prod_map_mul]
        congr 1; apply Multiset.map_congr rfl; intro z _; exact realQuad_map_complex z
      rw [ha, hb, mul_assoc]
    rw [hmap]
    have hne1 : ((rs.map (algebraMap ℝ ℂ)).map (fun w => X - C w)).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 => by
        rcases Multiset.mem_map.mp h0 with ⟨w, _, hw⟩; exact X_sub_C_ne_zero w hw
    have hne2 : (zs.map (fun w => X - C w)).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 => by
        rcases Multiset.mem_map.mp h0 with ⟨w, _, hw⟩; exact X_sub_C_ne_zero w hw
    have hne3 : ((zs.map (starRingEnd ℂ)).map (fun w => X - C w)).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 => by
        rcases Multiset.mem_map.mp h0 with ⟨w, _, hw⟩; exact X_sub_C_ne_zero w hw
    rw [roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
      roots_mul (mul_ne_zero hne1 hne2),
      Polynomial.roots_multiset_prod_X_sub_C,
      Polynomial.roots_multiset_prod_X_sub_C,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hrs_nodup : rs.Nodup := by
    rw [hPC_roots] at hPC_nodup
    have hsub := Multiset.nodup_of_le (Multiset.le_add_right _ _)
      (Multiset.nodup_of_le (Multiset.le_add_right _ _) hPC_nodup)
    exact Multiset.Nodup.of_map (algebraMap ℝ ℂ) hsub
  have hzs_nodup : zs.Nodup := by
    rw [hPC_roots] at hPC_nodup
    exact Multiset.nodup_of_le (Multiset.le_add_left _ _)
      (Multiset.nodup_of_le (Multiset.le_add_right _ _) hPC_nodup)
  let rsFin : Finset ℝ := ⟨rs, hrs_nodup⟩
  let zsLexFin : Finset (ℝ ×ₗ ℝ) := ⟨zs.map toLexC, Multiset.Nodup.map toLexC_injective hzs_nodup⟩
  have hcard_r : rsFin.card = n := hrscard
  have hcard_z : zsLexFin.card = l := by
    show (zs.map toLexC).card = l
    rw [Multiset.card_map, hzscard]
  let rEmb := rsFin.orderEmbOfFin hcard_r
  let zLexEmb := zsLexFin.orderEmbOfFin hcard_z
  let rFun : Fin n → ℝ := fun a => rEmb a
  let zFun : Fin l → ℂ := fun b => ⟨(ofLex (zLexEmb b)).1, (ofLex (zLexEmb b)).2⟩
  have htoLex_zFun : ∀ b, toLexC (zFun b) = zLexEmb b := by
    intro b; simp [toLexC, zFun]
  have hzFun_mem : ∀ b, zFun b ∈ zs := by
    intro b
    have hmem : zLexEmb b ∈ zsLexFin := Finset.orderEmbOfFin_mem _ _ b
    simp only [zsLexFin, Finset.mem_mk, Multiset.mem_map] at hmem
    rcases hmem with ⟨w, hw, hweq⟩
    have : zFun b = w := toLexC_injective (by rw [htoLex_zFun, hweq])
    rwa [this]
  refine ⟨(rFun, zFun), ⟨rEmb.strictMono, fun b => hzs _ (hzFun_mem b), ?_⟩, ?_⟩
  · intro b₁ b₂ hb
    dsimp only
    rw [htoLex_zFun, htoLex_zFun]
    exact zLexEmb.strictMono hb
  · have hrs_eq : Finset.univ.val.map rFun = rs := by
      have hset : Finset.univ.image rFun = rsFin := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ a
        · intro hx
          have hmem : x ∈ Set.range rEmb := by rw [Finset.range_orderEmbOfFin]; exact hx
          exact hmem
      have h1 : (Finset.univ.image rFun).val = rs := congrArg Finset.val hset
      rw [← h1]
      exact (Finset.image_val_of_injOn (fun a _ b _ h => rEmb.injective h)).symm
    have hzs_eq : Finset.univ.val.map zFun = zs := by
      have hzFun_inj : Function.Injective zFun := fun b₁ b₂ h =>
        zLexEmb.injective (by rw [← htoLex_zFun, ← htoLex_zFun, h])
      have hset : Finset.univ.image zFun = ⟨zs, hzs_nodup⟩ := by
        ext w
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_mk]
        constructor
        · rintro ⟨b, rfl⟩; exact hzFun_mem b
        · intro hw
          have hmem : toLexC w ∈ Set.range zLexEmb := by
            rw [Finset.range_orderEmbOfFin]
            exact Multiset.mem_map_of_mem toLexC hw
          rcases hmem with ⟨b, hb⟩
          exact ⟨b, toLexC_injective (by rw [htoLex_zFun, hb])⟩
      have h1 : (Finset.univ.image zFun).val = zs := congrArg Finset.val hset
      rw [← h1]
      exact (Finset.image_val_of_injOn (fun a _ b _ h => hzFun_inj h)).symm
    rw [hPfac, monicPolyFromRoots, ← hrs_eq, ← hzs_eq]
    congr 1
    · rw [Multiset.map_map]; rfl
    · rw [Multiset.map_map]; rfl

/-! ### Section 2: Zero sets of multivariate polynomials and the Sylvester discriminant -/

lemma continuous_mvPolynomial_eval {m : ℕ} (F : MvPolynomial (Fin m) ℝ) :
    Continuous (fun x : Fin m → ℝ => MvPolynomial.eval x F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

lemma volume_mvPolynomial_zero_set :
    ∀ (m : ℕ) (F : MvPolynomial (Fin m) ℝ), F ≠ 0 →
      volume {x : Fin m → ℝ | MvPolynomial.eval x F = 0} = 0 := by
  intro m
  induction m with
  | zero =>
    intro F hF
    have hc : MvPolynomial.eval Fin.elim0 F ≠ 0 := by
      intro h0
      apply hF
      rw [MvPolynomial.eq_C_of_isEmpty F] at h0 ⊢
      rw [MvPolynomial.eval_C] at h0
      simp [h0]
    have hemp : {x : Fin 0 → ℝ | MvPolynomial.eval x F = 0} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      rw [hx]; exact hc
    rw [hemp, measure_empty]
  | succ m ih =>
    intro F hF
    let P : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m F
    have hPne : P ≠ 0 := fun h => hF ((MvPolynomial.finSuccEquiv ℝ m).injective (by simp [P, h]))
    have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hN0 : volume {y : Fin m → ℝ | MvPolynomial.eval y P.leadingCoeff = 0} = 0 :=
      ih P.leadingCoeff hlc_ne
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmeas : MeasurableSet {x : Fin (m + 1) → ℝ | MvPolynomial.eval x F = 0} :=
      (isClosed_eq (continuous_mvPolynomial_eval F) continuous_const).measurableSet
    have hmeas_symm : MeasurableSet (e.symm ⁻¹' {x : Fin (m + 1) → ℝ | MvPolynomial.eval x F = 0}) :=
      e.symm.measurable hmeas
    have hvol_eq : volume {x : Fin (m + 1) → ℝ | MvPolynomial.eval x F = 0} =
        (volume.prod volume) (e.symm ⁻¹' {x : Fin (m + 1) → ℝ | MvPolynomial.eval x F = 0}) :=
      (he.symm.measure_preimage hmeas.nullMeasurableSet).symm
    rw [hvol_eq, Measure.prod_apply_symm hmeas_symm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas_symm)).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr hN0] with y hy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hy
    have hslice_eq : (Prod.mk · y) ⁻¹' (e.symm ⁻¹' {x : Fin (m + 1) → ℝ | MvPolynomial.eval x F = 0}) =
        {t : ℝ | (P.map (MvPolynomial.eval y)).eval t = 0} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hcons : e.symm (t, y) = Fin.cons t y := by
        ext i; simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [hcons, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map]
    rw [hslice_eq]
    have hPy_ne : P.map (MvPolynomial.eval y) ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : ℝ[X] => q.coeff P.natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hy (by rw [Polynomial.leadingCoeff]; exact hc)
    exact Set.Finite.measure_zero (Polynomial.finite_setOfPred_isRoot hPy_ne) volume

/-- Sylvester matrix of P(t) = sum_{i=0}^d X_i t^i and P'(t) = sum_{i=1}^d i X_i t^{i-1}
for d ≥ 2. Size is (2d - 1) × (2d - 1). -/
noncomputable def sylvMat (d : ℕ) :
    Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) (MvPolynomial (Fin (d + 1)) ℝ) :=
  fun r c =>
    if (r : ℕ) < d - 1 then
      if h : (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) - (r : ℕ) < d + 1 then
        MvPolynomial.X ⟨(c : ℕ) - (r : ℕ), h.2⟩
      else 0
    else
      let j : ℕ := (r : ℕ) - (d - 1)
      if h : j ≤ (c : ℕ) ∧ (c : ℕ) - j + 1 < d + 1 then
        MvPolynomial.C (((c : ℕ) - j + 1 : ℕ) : ℝ) * MvPolynomial.X ⟨(c : ℕ) - j + 1, h.2⟩
      else 0

noncomputable def discPoly (d : ℕ) : MvPolynomial (Fin (d + 1)) ℝ :=
  (sylvMat d).det

lemma discPoly_ne_zero {d : ℕ} (hd : 2 ≤ d) : discPoly d ≠ 0 := by
  intro h0
  let x₀ : Fin (d + 1) → ℝ := fun i =>
    if (i : ℕ) = 0 then -1 else if (i : ℕ) = d then 1 else 0
  have hev0 : MvPolynomial.eval x₀ (discPoly d) = 0 := by rw [h0, map_zero]
  rw [discPoly, RingHom.map_det] at hev0
  let M : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ :=
    (MvPolynomial.eval x₀).mapMatrix (sylvMat d)
  have htri : M.BlockTriangular id := by
    intro r c hcr
    change MvPolynomial.eval x₀ (sylvMat d r c) = 0
    have hlt : (c : ℕ) < (r : ℕ) := hcr
    simp only [sylvMat]
    split_ifs with h1 h2 h3
    · omega
    · simp
    · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, x₀]
      have hne0 : (c : ℕ) - ((r : ℕ) - (d - 1)) + 1 ≠ 0 := by omega
      have hned : (c : ℕ) - ((r : ℕ) - (d - 1)) + 1 ≠ d := by omega
      simp [hned]
    · simp
  have hdet : M.det = ∏ r : Fin (2 * d - 1), M r r :=
    Matrix.det_of_isUpperTriangular htri
  have hdiag : ∀ r : Fin (2 * d - 1), M r r ≠ 0 := by
    intro r
    change MvPolynomial.eval x₀ (sylvMat d r r) ≠ 0
    simp only [sylvMat]
    split_ifs with h1 h2 h3
    · simp [x₀]
    · exfalso; apply h2; constructor <;> omega
    · simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, x₀]
      have heqd : (r : ℕ) - ((r : ℕ) - (d - 1)) + 1 = d := by omega
      have hne0 : d ≠ 0 := by omega
      simp only [heqd, hne0, ↓reduceIte, mul_one]
      positivity
    · exfalso; apply h3; constructor <;> omega
  have hprod_ne : (∏ r : Fin (2 * d - 1), M r r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => hdiag r
  exact hprod_ne (by rwa [← hdet])

lemma discPoly_eq_zero_of_repeated_root {d : ℕ} (hd : 2 ≤ d) (x : Fin (d + 1) → ℝ)
    (α : ℂ) (h0 : Polynomial.aeval α (polyOfVec x) = 0)
    (h1 : Polynomial.aeval α (polyOfVec x).derivative = 0) :
    MvPolynomial.eval x (discPoly d) = 0 := by
  have hC : ((MvPolynomial.eval x (discPoly d) : ℝ) : ℂ) = 0 := by
    let f : MvPolynomial (Fin (d + 1)) ℝ →+* ℂ :=
      (algebraMap ℝ ℂ).comp (MvPolynomial.eval x)
    change f (discPoly d) = 0
    rw [discPoly, RingHom.map_det]
    let MC : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℂ := f.mapMatrix (sylvMat d)
    let v : Fin (2 * d - 1) → ℂ := fun c => α ^ (c : ℕ)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := congrFun hv0 ⟨0, by omega⟩
      simp [v] at this
    have hmul : Matrix.mulVec MC v = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, MC, RingHom.mapMatrix_apply,
        Matrix.map_apply, sylvMat, v]
      by_cases hr : (r : ℕ) < d - 1
      · simp only [if_pos hr]
        have hsum : ∑ c : Fin (2 * d - 1),
            f (if h : (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) - (r : ℕ) < d + 1 then
              MvPolynomial.X ⟨(c : ℕ) - (r : ℕ), h.2⟩ else 0) * α ^ (c : ℕ) =
            α ^ (r : ℕ) * Polynomial.aeval α (polyOfVec x) := by
          simp only [polyOfVec, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
            Complex.coe_algebraMap, Finset.mul_sum]
          rw [← Finset.sum_filter_of_ne (p := fun c : Fin (2 * d - 1) =>
              (r : ℕ) ≤ (c : ℕ) ∧ (c : ℕ) - (r : ℕ) < d + 1)]
          · symm
            refine Finset.sum_bij (fun i _ => ⟨(r : ℕ) + (i : ℕ), by omega⟩) ?_ ?_ ?_ ?_
            · intro i _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · intro i₁ _ i₂ _ h
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            · intro c hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact ⟨⟨(c : ℕ) - (r : ℕ), hc.2⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
            · intro i _
              have hcond : (r : ℕ) ≤ (r : ℕ) + (i : ℕ) ∧
                  ((r : ℕ) + (i : ℕ)) - (r : ℕ) < d + 1 := by omega
              simp only [dif_pos hcond, f, RingHom.comp_apply, MvPolynomial.eval_X,
                Complex.coe_algebraMap]
              have hfin : (⟨((r : ℕ) + (i : ℕ)) - (r : ℕ), hcond.2⟩ : Fin (d + 1)) = i :=
                Fin.ext (by dsimp; omega)
              rw [hfin, pow_add]
              ring
          · intro c _ hne
            by_contra hnot
            apply hne
            rw [dif_neg hnot, map_zero, zero_mul]
        rw [hsum, h0, mul_zero]
      · simp only [if_neg hr]
        let j : ℕ := (r : ℕ) - (d - 1)
        have hderiv : Polynomial.aeval α (polyOfVec x).derivative =
            ∑ i : Fin d, (((i : ℕ) + 1 : ℕ) : ℂ) * (x ⟨(i : ℕ) + 1, by omega⟩ : ℂ) * α ^ (i : ℕ) := by
          simp only [polyOfVec, map_sum, Polynomial.derivative_C_mul_X_pow, map_mul,
            Polynomial.aeval_C, Polynomial.aeval_X_pow, Complex.coe_algebraMap]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.cast_zero, Complex.ofReal_zero, mul_zero, zero_mul, zero_add,
            Fin.val_succ, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hfin : i.succ = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by simp [Fin.val_succ])
          rw [hfin]; push_cast; ring
        have hsum : ∑ c : Fin (2 * d - 1),
            f (if h : j ≤ (c : ℕ) ∧ (c : ℕ) - j + 1 < d + 1 then
              MvPolynomial.C (((c : ℕ) - j + 1 : ℕ) : ℝ) * MvPolynomial.X ⟨(c : ℕ) - j + 1, h.2⟩
              else 0) * α ^ (c : ℕ) =
            α ^ j * Polynomial.aeval α (polyOfVec x).derivative := by
          rw [hderiv, Finset.mul_sum]
          rw [← Finset.sum_filter_of_ne (p := fun c : Fin (2 * d - 1) =>
              j ≤ (c : ℕ) ∧ (c : ℕ) - j + 1 < d + 1)]
          · symm
            refine Finset.sum_bij (fun i _ => ⟨j + (i : ℕ), by omega⟩) ?_ ?_ ?_ ?_
            · intro i _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · intro i₁ _ i₂ _ h
              exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            · intro c hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact ⟨⟨(c : ℕ) - j, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
            · intro i _
              have hcond : j ≤ j + (i : ℕ) ∧ (j + (i : ℕ)) - j + 1 < d + 1 := by omega
              simp only [dif_pos hcond, f, RingHom.comp_apply, map_mul, MvPolynomial.eval_C,
                MvPolynomial.eval_X, Complex.coe_algebraMap]
              have hsub : (j + (i : ℕ)) - j = (i : ℕ) := by omega
              have hfin : (⟨(j + (i : ℕ)) - j + 1, hcond.2⟩ : Fin (d + 1)) =
                  ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin]
              simp only [hsub, pow_add]
              push_cast
              ring
          · intro c _ hne
            by_contra hnot
            apply hne
            rw [dif_neg hnot, map_zero, zero_mul]
        rw [hsum, h1, mul_zero]
    by_contra hdet
    exact hv_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
  exact_mod_cast hC

lemma discPoly_homog {d : ℕ} (t : ℝ) (x : Fin (d + 1) → ℝ) :
    MvPolynomial.eval (t • x) (discPoly d) = t ^ (2 * d - 1) * MvPolynomial.eval x (discPoly d) := by
  rw [discPoly, RingHom.map_det, RingHom.map_det]
  have hmat : (MvPolynomial.eval (t • x)).mapMatrix (sylvMat d) =
      t • (MvPolynomial.eval x).mapMatrix (sylvMat d) := by
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, sylvMat]
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-! ### Section 3: Degenerate sphere locus and sphere-to-monic reduction -/

/-- Degenerate locus on S^d: leading coefficient x_d = 0 or (for d ≥ 2) discriminant = 0. -/
def degenSphere (d : ℕ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  {x | x.1 (Fin.last d) = 0 ∨ (2 ≤ d ∧ MvPolynomial.eval (fun i => x.1 i) (discPoly d) = 0)}

lemma measurableSet_degenSphere (d : ℕ) : MeasurableSet (degenSphere d) := by
  have hcont_eval : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (fun i : Fin (d + 1) => x.1 i)) :=
    continuous_pi fun i => (PiLp.continuous_apply 2 (fun _ => ℝ) i).comp continuous_subtype_val
  have h1 : IsClosed {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
      x.1 (Fin.last d) = 0} :=
    isClosed_eq ((PiLp.continuous_apply 2 (fun _ => ℝ) (Fin.last d)).comp continuous_subtype_val)
      continuous_const
  have h2 : IsClosed {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
      2 ≤ d ∧ MvPolynomial.eval (fun i => x.1 i) (discPoly d) = 0} := by
    by_cases hd : 2 ≤ d
    · simp only [hd, true_and]
      exact isClosed_eq ((continuous_mvPolynomial_eval (discPoly d)).comp hcont_eval) continuous_const
    · simp only [hd, false_and, Set.ofPred_false]
      exact isClosed_empty
  exact (h1.union h2).measurableSet

lemma toSphere_degenSphere (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere (degenSphere d) = 0 := by
  rw [Measure.toSphere_apply' _ (measurableSet_degenSphere d)]
  suffices h0 : volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' degenSphere d)) = 0 by simp [h0]
  -- Pull back to Fin (d + 1) → ℝ via PiLp.volume_preserving_toLp
  let S : Set (Fin (d + 1) → ℝ) :=
    {y | MvPolynomial.eval y (MvPolynomial.X (Fin.last d)) = 0} ∪
      (if 2 ≤ d then {y | MvPolynomial.eval y (discPoly d) = 0} else ∅)
  have hS0 : volume S = 0 := by
    refine measure_union_null ?_ ?_
    · exact volume_mvPolynomial_zero_set (d + 1) (MvPolynomial.X (Fin.last d))
        (MvPolynomial.X_ne_zero _)
    · split_ifs with hd
      · exact volume_mvPolynomial_zero_set (d + 1) (discPoly d) (discPoly_ne_zero hd)
      · exact measure_empty
  have hSmeas : MeasurableSet S := by
    refine MeasurableSet.union
      (isClosed_eq (continuous_mvPolynomial_eval _) continuous_const).measurableSet ?_
    split_ifs
    · exact (isClosed_eq (continuous_mvPolynomial_eval _) continuous_const).measurableSet
    · exact MeasurableSet.empty
  let toLpE := (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm
  have hsub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' degenSphere d) ⊆ toLpE '' S := by
    rintro y ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨fun i => (t • x.1) i, ?_, ?_⟩
    · rcases hx with hx0 | ⟨hd, hxdisc⟩
      · left
        simp [MvPolynomial.eval_X, hx0]
      · right
        rw [if_pos hd]
        change MvPolynomial.eval (t • fun i => x.1 i) (discPoly d) = 0
        rw [discPoly_homog, hxdisc, mul_zero]
    · ext i; rfl
  refine measure_mono_null hsub ?_
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1)))
      volume volume := PiLp.volume_preserving_toLp (Fin (d + 1))
  have himg_eq : toLpE '' S = (WithLp.toLp 2) '' S := rfl
  have hmeas_img : MeasurableSet ((WithLp.toLp 2 : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1))) '' S) := by
    let e := MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)
    exact e.measurableEmbedding.measurableSet_image.mpr hSmeas
  rw [himg_eq, ← hmp.measure_preimage hmeas_img.nullMeasurableSet]
  have hpre : (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1))) ⁻¹'
      ((WithLp.toLp 2) '' S) = S :=
    Set.preimage_image_eq S (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm.injective
  rw [hpre, hS0]

lemma uniformSphereMeasure_degenSphere (d : ℕ) :
    uniformSphereMeasure d (degenSphere d) = 0 := by
  simp [uniformSphereMeasure, toSphere_degenSphere]

lemma uniformSphereMeasure_eq_zero_of_not_valid (d n : ℕ)
    (h : ¬ (n ≤ d ∧ n % 2 = d % 2)) :
    uniformSphereMeasure d {x | realRootCount d x = n} = 0 := by
  refine measure_mono_null ?_ (uniformSphereMeasure_degenSphere d)
  intro x hx
  by_contra hnot
  have hxd : x.1 (Fin.last d) ≠ 0 := fun h0 => hnot (Or.inl h0)
  have hpoly : polyOfSphere x = polyOfVec (fun i => x.1 i) := rfl
  have hne : polyOfSphere x ≠ 0 := by rw [hpoly]; exact polyOfVec_ne_zero _ hxd
  have hdeg : (polyOfSphere x).natDegree = d := by rw [hpoly]; exact polyOfVec_natDegree _ hxd
  have hvalid := card_roots_le_and_mod_two hne
  rw [hdeg] at hvalid
  have hcnt : (polyOfSphere x).roots.card = n := hx
  rw [hcnt] at hvalid
  exact h hvalid

/-- Cone on S^d corresponding to a set M of monic degree-d polynomials (coefficients c_0,...,c_{d-1}). -/
def sphereCone {d : ℕ} (M : Set (Fin d → ℝ)) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  {x | x.1 (Fin.last d) ≠ 0 ∧ (fun i : Fin d => x.1 i.castSucc / x.1 (Fin.last d)) ∈ M}

lemma measurableSet_sphereCone {d : ℕ} {M : Set (Fin d → ℝ)} (hM : MeasurableSet M) :
    MeasurableSet (sphereCone M) := by
  have h1 : MeasurableSet {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 |
      x.1 (Fin.last d) ≠ 0} :=
    (isClosed_eq ((PiLp.continuous_apply 2 (fun _ => ℝ) (Fin.last d)).comp continuous_subtype_val)
      continuous_const).isOpen_compl.measurableSet
  have hmap : Measurable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      fun i : Fin d => x.1 i.castSucc / x.1 (Fin.last d)) := by
    refine measurable_pi_lambda _ fun i => ?_
    exact ((PiLp.continuous_apply 2 (fun _ => ℝ) i.castSucc).comp continuous_subtype_val).measurable.div
      ((PiLp.continuous_apply 2 (fun _ => ℝ) (Fin.last d)).comp continuous_subtype_val).measurable
  exact h1.inter (hmap hM)

/-- Scaling map on Fin (d + 1) → ℝ: (c_0, ..., c_{d-1}, t) ↦ (t * c_0, ..., t * c_{d-1}, t). -/
def scaleMap (d : ℕ) (y : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun i => if (i : ℕ) < d then y (Fin.last d) * y i else y (Fin.last d)

/-- Fréchet derivative of scaleMap at y. -/
noncomputable def scaleDeriv (d : ℕ) (y : Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if (i : ℕ) < d then
      y i • ContinuousLinearMap.proj (R := ℝ) (Fin.last d) +
        y (Fin.last d) • ContinuousLinearMap.proj (R := ℝ) i
    else
      ContinuousLinearMap.proj (R := ℝ) (Fin.last d)

lemma hasFDerivAt_scaleMap (d : ℕ) (y : Fin (d + 1) → ℝ) :
    HasFDerivAt (scaleMap d) (scaleDeriv d y) y := by
  rw [scaleDeriv, hasFDerivAt_pi]
  intro i
  by_cases hi : (i : ℕ) < d
  · simp only [if_pos hi]
    have h1 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x (Fin.last d))
        (ContinuousLinearMap.proj (R := ℝ) (Fin.last d)) y :=
      hasFDerivAt_apply (Fin.last d) y
    have h2 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x i)
        (ContinuousLinearMap.proj (R := ℝ) i) y :=
      hasFDerivAt_apply i y
    have hmul := h1.mul h2
    refine (hmul.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · ext v
      simp [add_comm, mul_comm]
    · simp [scaleMap, hi]
  · simp only [if_neg hi]
    have h1 : HasFDerivAt (fun x : Fin (d + 1) → ℝ => x (Fin.last d))
        (ContinuousLinearMap.proj (R := ℝ) (Fin.last d)) y :=
      hasFDerivAt_apply (Fin.last d) y
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [scaleMap, hi])

lemma det_scaleDeriv (d : ℕ) (y : Fin (d + 1) → ℝ) :
    (scaleDeriv d y).det = y (Fin.last d) ^ d := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (d + 1)))]
  let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin (d + 1))) (Pi.basisFun ℝ (Fin (d + 1)))
    (scaleDeriv d y).toLinearMap
  have hM : ∀ i j : Fin (d + 1), M i j =
      if (i : ℕ) < d then
        (if j = Fin.last d then y i else 0) + (if j = i then y (Fin.last d) else 0)
      else
        if j = Fin.last d then 1 else 0 := by
    intro i j
    change scaleDeriv d y (Pi.single j (1 : ℝ)) i = _
    simp only [scaleDeriv, ContinuousLinearMap.pi_apply]
    by_cases h1 : (i : ℕ) < d
    · simp only [if_pos h1, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      by_cases hlast : j = Fin.last d <;> by_cases hji : j = i <;>
        simp [hlast, hji, Pi.single_apply, eq_comm]
    · simp only [if_neg h1, ContinuousLinearMap.proj_apply, Pi.single_apply]
      by_cases hlast : j = Fin.last d <;> simp [hlast, eq_comm]
  have htri : M.BlockTriangular id := by
    intro i j hji
    have hlt : (j : ℕ) < (i : ℕ) := hji
    rw [hM i j]
    have hj_ne_last : j ≠ Fin.last d := fun h => by
      have : (j : ℕ) = d := congrArg Fin.val h
      omega
    have hj_ne_i : j ≠ i := fun h => by
      have : (j : ℕ) = (i : ℕ) := congrArg Fin.val h
      omega
    by_cases h1 : (i : ℕ) < d
    · simp [h1, hj_ne_last, hj_ne_i]
    · simp [h1, hj_ne_last]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_castSucc]
  have hlast : M (Fin.last d) (Fin.last d) = 1 := by
    rw [hM]; simp [Fin.last]
  have hcast : ∀ i : Fin d, M i.castSucc i.castSucc = y (Fin.last d) := by
    intro i
    rw [hM]
    have hlt : (i.castSucc : ℕ) < d := i.isLt
    have hne : i.castSucc ≠ Fin.last d := Fin.castSucc_ne_last i
    simp [hne]
  simp [hlast, hcast]

lemma lintegral_abs_pow_Ioo (d : ℕ) {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Set.Ioo (-R) R, ENNReal.ofReal (|t| ^ d) =
      ENNReal.ofReal (2 * R ^ (d + 1) / ((d : ℝ) + 1)) := by
  have hsplit : Set.Ioo (-R) R = Set.Ioo (-R) 0 ∪ ({0} ∪ Set.Ioo 0 R) := by
    ext t
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h, h2⟩)
    · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩) <;> constructor <;> linarith
  have hdisj1 : Disjoint (Set.Ioo (-R) 0) ({0} ∪ Set.Ioo 0 R) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rcases ht2 with rfl | ht2
    · linarith [ht1.2]
    · linarith [ht1.2, ht2.1]
  have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioo 0 R) := by
    rw [Set.disjoint_left]; intro t ht1 ht2; subst ht1; linarith [ht2.1]
  rw [hsplit, lintegral_union (MeasurableSet.union (measurableSet_singleton 0) measurableSet_Ioo) hdisj1,
    lintegral_union measurableSet_Ioo hdisj2, lintegral_singleton, measure_singleton, mul_zero,
    zero_add]
  have hpos : ∫⁻ t in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (|t| ^ d) =
      ENNReal.ofReal (R ^ (d + 1) / ((d : ℝ) + 1)) := by
    have hcongr : ∫⁻ t in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (|t| ^ d) =
        ∫⁻ t in Set.Ioc (0 : ℝ) R, ENNReal.ofReal (t ^ d) := by
      rw [setLIntegral_congr Ioo_ae_eq_Ioc]
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [abs_of_pos ht.1]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal ((continuous_pow d).intervalIntegrable 0 R).1]
    · rw [← intervalIntegral.integral_of_le hR.le, integral_pow]
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact pow_nonneg ht.1.le d
  have hneg : ∫⁻ t in Set.Ioo (-R) 0, ENNReal.ofReal (|t| ^ d) =
      ∫⁻ t in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (|t| ^ d) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have himg : Neg.neg ⁻¹' Set.Ioo (-R) 0 = Set.Ioo 0 R := by
      ext t; simp [Set.mem_Ioo]
    rw [← himg, ← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding]
    simp only [abs_neg]
  rw [hneg, hpos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

lemma uniformSphereMeasure_sphereCone {d : ℕ} {M : Set (Fin d → ℝ)} (hM : MeasurableSet M) :
    uniformSphereMeasure d (sphereCone M) =
      ENNReal.ofReal (Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) /
        Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2)) *
      ∫⁻ c in M, ENNReal.ofReal ((Real.sqrt (1 + ∑ i : Fin d, (c i) ^ 2)) ^ (d + 1))⁻¹ := by
  have hcone_meas := measurableSet_sphereCone hM
  rw [uniformSphereMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.toSphere_apply' _ hcone_meas, Measure.toSphere_apply_univ]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := by simp
  rw [hdim]
  -- Cancel (d + 1) from numerator and denominator
  have hvol_ball : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) (Metric.ball 0 1) =
      ENNReal.ofReal (Real.sqrt Real.pi ^ (d + 1) / Real.Gamma (((d + 1 : ℕ) : ℝ) / 2 + 1)) := by
    simpa using EuclideanSpace.volume_ball (Fin (d + 1)) (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  have hpos_d1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hgamma_rel : Real.Gamma (((d + 1 : ℕ) : ℝ) / 2 + 1) =
      (((d + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hsqrt_pi : Real.sqrt Real.pi ^ (d + 1) = Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 1; ring
  have hgamma_pos : 0 < Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_pos : 0 < Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  -- Compute volume (Ioo 0 1 • (Subtype.val '' sphereCone M))
  have hvol_cone : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' sphereCone M)) =
      ENNReal.ofReal (2 / ((d : ℝ) + 1)) *
        ∫⁻ c in M, ENNReal.ofReal ((Real.sqrt (1 + ∑ i : Fin d, (c i) ^ 2)) ^ (d + 1))⁻¹ := by
    let T : Set (Fin (d + 1) → ℝ) :=
      {z | z (Fin.last d) ≠ 0 ∧ (∑ i : Fin (d + 1), (z i) ^ 2) < 1 ∧
        (fun i : Fin d => z i.castSucc / z (Fin.last d)) ∈ M}
    have hT_eq : (WithLp.toLp 2 : (Fin (d + 1) → ℝ) → EuclideanSpace ℝ (Fin (d + 1))) ⁻¹'
        (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' sphereCone M)) = T := by
      ext z
      simp only [Set.mem_preimage, Set.mem_smul, Set.mem_Ioo, Set.mem_image, T, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, _, ⟨x, ⟨hxlast, hxM⟩, rfl⟩, hzeq⟩
        have hcoord : ∀ i : Fin (d + 1), z i = t * x.1 i := fun i => by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v i) hzeq.symm
          exact this
        refine ⟨?_, ?_, ?_⟩
        · rw [hcoord (Fin.last d)]; exact mul_ne_zero ht0.ne' hxlast
        · have hxnorm : ∑ i : Fin (d + 1), (x.1 i) ^ 2 = 1 := by
            have hx1 : ‖x.1‖ = 1 := by simp
            rw [EuclideanSpace.norm_eq] at hx1
            have := congrArg (· ^ 2) hx1
            rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), one_pow] at this
            simpa [Real.norm_eq_abs, sq_abs] using this
          have hsum : ∑ i : Fin (d + 1), (z i) ^ 2 = t ^ 2 * ∑ i : Fin (d + 1), (x.1 i) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hcoord i, mul_pow]
          rw [hsum, hxnorm, mul_one]
          nlinarith
        · convert hxM using 1
          ext i
          rw [hcoord i.castSucc, hcoord (Fin.last d), mul_div_mul_left _ _ ht0.ne']
      · rintro ⟨hzlast, hzsum, hzM⟩
        set r : ℝ := Real.sqrt (∑ i : Fin (d + 1), (z i) ^ 2)
        have hsum_pos : 0 < ∑ i : Fin (d + 1), (z i) ^ 2 := by
          refine lt_of_lt_of_le (sq_pos_of_ne_zero hzlast) ?_
          exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ (Fin.last d))
        have hr0 : 0 < r := Real.sqrt_pos.mpr hsum_pos
        have hr1 : r < 1 := by
          rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hzsum
        let u : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun i => z i / r)
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
          have hsq : ∑ i : Fin (d + 1), ‖u i‖ ^ 2 = 1 := by
            simp only [u, Real.norm_eq_abs, sq_abs, div_pow, ← Finset.sum_div]
            have hr2 : r ^ 2 = ∑ i : Fin (d + 1), (z i) ^ 2 := Real.sq_sqrt hsum_pos.le
            rw [hr2, div_self hsum_pos.ne']
          rw [hsq, Real.sqrt_one]
        refine ⟨r, ⟨hr0, hr1⟩, u, ⟨⟨u, hu_mem⟩, ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · change z (Fin.last d) / r ≠ 0
          exact div_ne_zero hzlast hr0.ne'
        · change (fun i : Fin d => (z i.castSucc / r) / (z (Fin.last d) / r)) ∈ M
          simpa [div_div_div_cancel_right₀ hr0.ne'] using hzM
        · ext i
          change r * (z i / r) = z i
          exact mul_div_cancel₀ _ hr0.ne'
    have hT_meas : MeasurableSet T := by
      have h1 : MeasurableSet {z : Fin (d + 1) → ℝ | z (Fin.last d) ≠ 0} :=
        (isClosed_eq (continuous_apply (Fin.last d)) continuous_const).isOpen_compl.measurableSet
      have h2 : MeasurableSet {z : Fin (d + 1) → ℝ | (∑ i : Fin (d + 1), (z i) ^ 2) < 1} :=
        (isOpen_lt (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
          continuous_const).measurableSet
      have h3 : MeasurableSet {z : Fin (d + 1) → ℝ |
          (fun i : Fin d => z i.castSucc / z (Fin.last d)) ∈ M} :=
        (measurable_pi_lambda _ fun i =>
          (continuous_apply i.castSucc).measurable.div (continuous_apply (Fin.last d)).measurable) hM
      exact h1.inter (h2.inter h3)
    have hcone_meas_E : MeasurableSet (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' sphereCone M)) := by
      let e := MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)
      have heq : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' sphereCone M) = e '' T := by
        rw [← hT_eq]
        exact (Set.image_preimage_eq _ e.surjective).symm
      rw [heq]
      exact e.measurableEmbedding.measurableSet_image.mpr hT_meas
    rw [← (PiLp.volume_preserving_toLp (Fin (d + 1))).measure_preimage hcone_meas_E.nullMeasurableSet,
      hT_eq]
    -- Now express T as scaleMap d '' S
    let S : Set (Fin (d + 1) → ℝ) :=
      {y | y (Fin.last d) ≠ 0 ∧ (fun i : Fin d => y i.castSucc) ∈ M ∧
        (y (Fin.last d)) ^ 2 * (1 + ∑ i : Fin d, (y i.castSucc) ^ 2) < 1}
    have hS_meas : MeasurableSet S := by
      have h1 : MeasurableSet {y : Fin (d + 1) → ℝ | y (Fin.last d) ≠ 0} :=
        (isClosed_eq (continuous_apply (Fin.last d)) continuous_const).isOpen_compl.measurableSet
      have h2 : MeasurableSet {y : Fin (d + 1) → ℝ | (fun i : Fin d => y i.castSucc) ∈ M} :=
        (measurable_pi_lambda _ fun i => (continuous_apply i.castSucc).measurable) hM
      have h3 : MeasurableSet {y : Fin (d + 1) → ℝ |
          (y (Fin.last d)) ^ 2 * (1 + ∑ i : Fin d, (y i.castSucc) ^ 2) < 1} :=
        (isOpen_lt (((continuous_apply (Fin.last d)).pow 2).mul
          (continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i.castSucc).pow 2)))
          continuous_const).measurableSet
      exact h1.inter (h2.inter h3)
    have hS_inj : Set.InjOn (scaleMap d) S := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hlast : y₁ (Fin.last d) = y₂ (Fin.last d) := by
        have := congrFun heq (Fin.last d)
        simpa [scaleMap, Fin.last] using this
      ext i
      by_cases hi : (i : ℕ) < d
      · have := congrFun heq i
        simp only [scaleMap, if_pos hi, hlast] at this
        exact mul_left_cancel₀ (hlast ▸ hy₁.1) this
      · have hlast_i : i = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
        subst hlast_i; exact hlast
    have hS_img : scaleMap d '' S = T := by
      ext z
      constructor
      · rintro ⟨y, ⟨hylast, hyM, hysum⟩, rfl⟩
        refine ⟨by simpa [scaleMap, Fin.last] using hylast, ?_, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          have h1 : ∑ i : Fin d, (scaleMap d y i.castSucc) ^ 2 =
              (y (Fin.last d)) ^ 2 * ∑ i : Fin d, (y i.castSucc) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [scaleMap, i.isLt, mul_pow]
          have h2 : (scaleMap d y (Fin.last d)) ^ 2 = (y (Fin.last d)) ^ 2 := by
            simp [scaleMap, Fin.last]
          rw [h1, h2]
          linarith
        · convert hyM using 1
          ext i
          have hnot_last : ¬ ((Fin.last d : Fin (d + 1)) : ℕ) < d := by simp
          have hi_lt : (i.castSucc : ℕ) < d := i.isLt
          simp only [scaleMap, hi_lt, ↓reduceIte, hnot_last]
          exact mul_div_cancel_left₀ _ hylast
      · rintro ⟨hzlast, hzsum, hzM⟩
        let y : Fin (d + 1) → ℝ := fun i =>
          if (i : ℕ) < d then z i / z (Fin.last d) else z (Fin.last d)
        refine ⟨y, ⟨by simpa [y, Fin.last] using hzlast, ?_, ?_⟩, ?_⟩
        · convert hzM using 1
          ext i; simp [y, i.isLt]
        · have hy1 : y (Fin.last d) = z (Fin.last d) := by simp [y, Fin.last]
          rw [hy1]
          have hsum : (z (Fin.last d)) ^ 2 * (1 + ∑ i : Fin d, (y i.castSucc) ^ 2) =
              ∑ i : Fin (d + 1), (z i) ^ 2 := by
            rw [Fin.sum_univ_castSucc, mul_add, mul_one, Finset.mul_sum, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [y, i.isLt, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hzlast)]
          rw [hsum]; exact hzsum
        · ext i
          have hnot_last : ¬ ((Fin.last d : Fin (d + 1)) : ℕ) < d := by simp
          by_cases hi : (i : ℕ) < d
          · simp only [scaleMap, y, hi, ↓reduceIte, hnot_last]
            exact mul_div_cancel₀ _ hzlast
          · simp only [scaleMap, y, hi, ↓reduceIte, hnot_last]
            have hlast_i : Fin.last d = i := Fin.ext (by simp [Fin.last]; omega)
            rw [hlast_i]
    rw [← hS_img]
    have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
      (fun y _ => (hasFDerivAt_scaleMap d y).hasFDerivWithinAt) hS_inj (fun _ => 1)
    simp only [setLIntegral_one, mul_one] at hcov
    rw [hcov]
    have hdet_eq : ∀ y, ENNReal.ofReal |(scaleDeriv d y).det| =
        ENNReal.ofReal (|y (Fin.last d)| ^ d) := fun y => by
      rw [det_scaleDeriv, abs_pow]
    simp_rw [hdet_eq]
    -- Split Fin (d + 1) → ℝ into ℝ × (Fin d → ℝ) at Fin.last d
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)
    have hS_pre : S = e ⁻¹' {p : ℝ × (Fin d → ℝ) |
        p.1 ≠ 0 ∧ p.2 ∈ M ∧ p.1 ^ 2 * (1 + ∑ i : Fin d, (p.2 i) ^ 2) < 1} := by
      ext y
      have he1 : (e y).1 = y (Fin.last d) := rfl
      have he2 : (e y).2 = fun i : Fin d => y i.castSucc := by
        ext i; simp [e, MeasurableEquiv.piFinSuccAbove]; rfl
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, he1, he2]
    rw [hS_pre]
    let S' : Set (ℝ × (Fin d → ℝ)) :=
      {p | p.1 ≠ 0 ∧ p.2 ∈ M ∧ p.1 ^ 2 * (1 + ∑ i : Fin d, (p.2 i) ^ 2) < 1}
    have hS'_meas : MeasurableSet S' := by
      have : S' = e '' S := by rw [hS_pre, Set.image_preimage_eq _ e.surjective]
      rw [this]
      exact e.measurableEmbedding.measurableSet_image.mpr hS_meas
    have hl_eq : ∫⁻ y in e ⁻¹' S', ENNReal.ofReal (|y (Fin.last d)| ^ d) =
        ∫⁻ p in S', ENNReal.ofReal (|p.1| ^ d) ∂(volume.prod volume) := by
      rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding]
      rfl
    rw [hl_eq, ← lintegral_indicator hS'_meas, lintegral_prod_symm]
    · -- Compute inner integral over t for each c
      have hinner : ∀ c : Fin d → ℝ,
          ∫⁻ t : ℝ, S'.indicator (fun p : ℝ × (Fin d → ℝ) => ENNReal.ofReal (|p.1| ^ d)) (t, c) =
          M.indicator (fun c => ENNReal.ofReal (2 / ((d : ℝ) + 1)) *
            ENNReal.ofReal ((Real.sqrt (1 + ∑ i : Fin d, (c i) ^ 2)) ^ (d + 1))⁻¹) c := by
        intro c
        by_cases hc : c ∈ M
        · rw [Set.indicator_of_mem hc]
          set R : ℝ := (Real.sqrt (1 + ∑ i : Fin d, (c i) ^ 2))⁻¹
          have hsum_pos : 0 < 1 + ∑ i : Fin d, (c i) ^ 2 :=
            lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _))
          have hR_pos : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hsum_pos)
          have hslice : {t : ℝ | (t, c) ∈ S'} = Set.Ioo (-R) R \ {0} := by
            ext t
            simp only [S', Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff,
              hc, true_and]
            constructor
            · rintro ⟨ht0, htlt⟩
              refine ⟨?_, ht0⟩
              have hsq : t ^ 2 < R ^ 2 := by
                have hR2 : R ^ 2 = (1 + ∑ i : Fin d, (c i) ^ 2)⁻¹ := by
                  simp [R, inv_pow, Real.sq_sqrt hsum_pos.le]
                rw [hR2]
                calc t ^ 2 = t ^ 2 * (1 + ∑ i : Fin d, (c i) ^ 2) *
                        (1 + ∑ i : Fin d, (c i) ^ 2)⁻¹ := by
                      rw [mul_assoc, mul_inv_cancel₀ hsum_pos.ne', mul_one]
                  _ < 1 * (1 + ∑ i : Fin d, (c i) ^ 2)⁻¹ :=
                      mul_lt_mul_of_pos_right htlt (inv_pos.mpr hsum_pos)
                  _ = (1 + ∑ i : Fin d, (c i) ^ 2)⁻¹ := one_mul _
              have habs : |t| < |R| := sq_lt_sq.mp hsq
              rw [abs_of_pos hR_pos] at habs
              exact abs_lt.mp habs
            · rintro ⟨⟨h1, h2⟩, ht0⟩
              refine ⟨ht0, ?_⟩
              have habs : |t| < R := abs_lt.mpr ⟨h1, h2⟩
              have hsq : t ^ 2 < R ^ 2 :=
                sq_lt_sq.mpr (by rw [abs_of_pos hR_pos]; exact habs)
              simp only [R, inv_pow, Real.sq_sqrt hsum_pos.le] at hsq
              calc t ^ 2 * (1 + ∑ i : Fin d, (c i) ^ 2)
                  < (1 + ∑ i : Fin d, (c i) ^ 2)⁻¹ * (1 + ∑ i : Fin d, (c i) ^ 2) :=
                    mul_lt_mul_of_pos_right hsq hsum_pos
                _ = 1 := inv_mul_cancel₀ hsum_pos.ne'
          have hfun : (fun t : ℝ => S'.indicator (fun p : ℝ × (Fin d → ℝ) =>
                ENNReal.ofReal (|p.1| ^ d)) (t, c)) =
              (Set.Ioo (-R) R \ {0}).indicator (fun t : ℝ => ENNReal.ofReal (|t| ^ d)) := by
            ext t
            by_cases ht : (t, c) ∈ S'
            · have ht' : t ∈ Set.Ioo (-R) R \ {0} := by rwa [← hslice]
              simp [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
            · have ht' : t ∉ Set.Ioo (-R) R \ {0} := by rwa [← hslice]
              simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
          rw [hfun, lintegral_indicator (measurableSet_Ioo.diff (measurableSet_singleton 0)),
            Measure.restrict_congr_set
              (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (measure_singleton 0))),
            lintegral_abs_pow_Ioo d hR_pos, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [R, inv_pow]
          ring
        · rw [Set.indicator_of_notMem hc]
          have hzero : ∀ t : ℝ,
              S'.indicator (fun p : ℝ × (Fin d → ℝ) => ENNReal.ofReal (|p.1| ^ d)) (t, c) = 0 := by
            intro t
            have hnot : (t, c) ∉ S' := fun h => hc h.2.1
            rw [Set.indicator_of_notMem hnot]
          simp_rw [hzero]
          simp
      simp_rw [hinner]
      rw [lintegral_indicator hM, lintegral_const_mul _ (by fun_prop)]
    · exact ((measurable_fst.norm.pow_const d).ennreal_ofReal.indicator hS'_meas).aemeasurable
  rw [hvol_cone, hvol_ball, hgamma_rel, hsqrt_pi]
  -- Simplify ENNReal arithmetic
  have h1 : (((d + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) /
        ((((d + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((d + 1 : ℕ) : ℝ) / 2))))⁻¹ =
      ENNReal.ofReal (Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) /
        (2 * Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2))) := by
    rw [← ENNReal.ofReal_natCast (d + 1), ← ENNReal.ofReal_mul (by positivity)]
    have hmul : ((d + 1 : ℕ) : ℝ) * (Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) /
        ((((d + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((d + 1 : ℕ) : ℝ) / 2))) =
        2 * Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) := by
      field_simp
    rw [hmul, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
  rw [h1, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_natCast (d + 1),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  push_cast
  field_simp

/-! ### Section 4: Parameter equivalence and Vieta map Jacobian determinant -/

/-- Explicit measurable equivalence ((Fin n → ℝ) × (Fin l → ℂ)) ≃ᵐ (Fin (n + 2 * l) → ℝ)
mapping (r, z) to (r_0, ..., r_{n-1}, Re z_0, Im z_0, ..., Re z_{l-1}, Im z_{l-1}). -/
def paramEquiv (n l : ℕ) : ((Fin n → ℝ) × (Fin l → ℂ)) ≃ᵐ (Fin (n + 2 * l) → ℝ) where
  toFun p i :=
    if h : (i : ℕ) < n then
      p.1 ⟨i, h⟩
    else
      let j : ℕ := (i : ℕ) - n
      if j % 2 = 0 then
        (p.2 ⟨j / 2, by omega⟩).re
      else
        (p.2 ⟨j / 2, by omega⟩).im
  invFun θ :=
    (fun a : Fin n => θ ⟨(a : ℕ), by omega⟩,
     fun b : Fin l => ⟨θ ⟨n + 2 * (b : ℕ), by omega⟩, θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩⟩)
  left_inv := by
    rintro ⟨r, z⟩
    ext a
    · simp [a.isLt]
    · apply Complex.ext
      · simp only
        have h1 : ¬ n + 2 * (a : ℕ) < n := by omega
        have h2 : (2 * (a : ℕ)) % 2 = 0 := by omega
        simp only [dif_neg h1, Nat.add_sub_cancel_left, if_pos h2]
        have hfin : (⟨2 * (a : ℕ) / 2, by omega⟩ : Fin l) = a := Fin.ext (by dsimp; omega)
        rw [hfin]
      · simp only
        have h1 : ¬ n + (2 * (a : ℕ) + 1) < n := by omega
        have h2 : (2 * (a : ℕ) + 1) % 2 ≠ 0 := by omega
        simp only [dif_neg h1, Nat.add_sub_cancel_left, if_neg h2]
        have hfin : (⟨(2 * (a : ℕ) + 1) / 2, by omega⟩ : Fin l) = a := Fin.ext (by dsimp; omega)
        rw [hfin]
  right_inv := by
    intro θ
    ext i
    by_cases h : (i : ℕ) < n
    · simp [dif_pos h]
    · simp only [dif_neg h]
      by_cases hmod : ((i : ℕ) - n) % 2 = 0
      · simp only [if_pos hmod]
        congr 1; apply Fin.ext; dsimp; omega
      · simp only [if_neg hmod]
        congr 1; apply Fin.ext; dsimp; omega
  measurable_toFun := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : (i : ℕ) < n
    · have hf : (fun p : (Fin n → ℝ) × (Fin l → ℂ) =>
          if h' : (i : ℕ) < n then p.1 ⟨i, h'⟩
          else if ((i : ℕ) - n) % 2 = 0 then (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩).re
          else (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩).im) =
          fun p => p.1 ⟨(i : ℕ), h⟩ := by
        ext p; simp [dif_pos h]
      exact hf ▸ ((continuous_apply (⟨(i : ℕ), h⟩ : Fin n)).comp continuous_fst).measurable
    · by_cases hmod : ((i : ℕ) - n) % 2 = 0
      · have hf : (fun p : (Fin n → ℝ) × (Fin l → ℂ) =>
            if h' : (i : ℕ) < n then p.1 ⟨i, h'⟩
            else if ((i : ℕ) - n) % 2 = 0 then (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩).re
            else (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩).im) =
            fun p => (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩).re := by
          ext p; simp [dif_neg h, hmod]
        exact hf ▸ (Complex.continuous_re.comp
          ((continuous_apply (⟨((i : ℕ) - n) / 2, by omega⟩ : Fin l)).comp continuous_snd)).measurable
      · have hf : (fun p : (Fin n → ℝ) × (Fin l → ℂ) =>
            if h' : (i : ℕ) < n then p.1 ⟨i, h'⟩
            else if ((i : ℕ) - n) % 2 = 0 then (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩).re
            else (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩).im) =
            fun p => (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩).im := by
          ext p; simp [dif_neg h, hmod]
        exact hf ▸ (Complex.continuous_im.comp
          ((continuous_apply (⟨((i : ℕ) - n) / 2, by omega⟩ : Fin l)).comp continuous_snd)).measurable
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_lambda _ fun a =>
        (continuous_apply (⟨(a : ℕ), by omega⟩ : Fin (n + 2 * l))).measurable
    · refine measurable_pi_lambda _ fun b => ?_
      have hre : Measurable (fun θ : Fin (n + 2 * l) → ℝ => θ ⟨n + 2 * (b : ℕ), by omega⟩) :=
        (continuous_apply _).measurable
      have him : Measurable (fun θ : Fin (n + 2 * l) → ℝ => θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩) :=
        (continuous_apply _).measurable
      exact Complex.measurableEquivRealProd.symm.measurable.comp (hre.prodMk him)

lemma volume_preserving_paramEquiv (n l : ℕ) :
    MeasurePreserving (paramEquiv n l) volume volume := by
  refine ⟨(paramEquiv n l).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (paramEquiv n l).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (paramEquiv n l) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun a : Fin n => s ⟨(a : ℕ), by omega⟩) ×ˢ
        (Set.univ.pi fun b : Fin l =>
          Complex.measurableEquivRealProd ⁻¹'
            (s ⟨n + 2 * (b : ℕ), by omega⟩ ×ˢ s ⟨n + (2 * (b : ℕ) + 1), by omega⟩)) := by
    ext ⟨r, z⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      Complex.measurableEquivRealProd_apply]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ⟨?_, ?_⟩⟩
      · have := h ⟨(a : ℕ), by omega⟩
        simpa [paramEquiv, a.isLt] using this
      · have := h ⟨n + 2 * (b : ℕ), by omega⟩
        simp only [paramEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at this
        have h1 : ¬ n + 2 * (b : ℕ) < n := by omega
        have h2 : (2 * (b : ℕ)) % 2 = 0 := by omega
        simp only [dif_neg h1, Nat.add_sub_cancel_left, if_pos h2] at this
        have hfin : (⟨2 * (b : ℕ) / 2, by omega⟩ : Fin l) = b := Fin.ext (by dsimp; omega)
        rwa [hfin] at this
      · have := h ⟨n + (2 * (b : ℕ) + 1), by omega⟩
        simp only [paramEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk] at this
        have h1 : ¬ n + (2 * (b : ℕ) + 1) < n := by omega
        have h2 : (2 * (b : ℕ) + 1) % 2 ≠ 0 := by omega
        simp only [dif_neg h1, Nat.add_sub_cancel_left, if_neg h2] at this
        have hfin : (⟨(2 * (b : ℕ) + 1) / 2, by omega⟩ : Fin l) = b := Fin.ext (by dsimp; omega)
        rwa [hfin] at this
    · rintro ⟨hr, hz⟩ i
      simp only [paramEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      by_cases h1 : (i : ℕ) < n
      · simp only [dif_pos h1]; exact hr ⟨i, h1⟩
      · simp only [dif_neg h1]
        by_cases hmod : ((i : ℕ) - n) % 2 = 0
        · simp only [if_pos hmod]
          have := (hz ⟨((i : ℕ) - n) / 2, by omega⟩).1
          have hfin : (⟨n + 2 * (((i : ℕ) - n) / 2), by omega⟩ : Fin (n + 2 * l)) = i :=
            Fin.ext (by dsimp; omega)
          rwa [hfin] at this
        · simp only [if_neg hmod]
          have := (hz ⟨((i : ℕ) - n) / 2, by omega⟩).2
          have hfin : (⟨n + (2 * (((i : ℕ) - n) / 2) + 1), by omega⟩ : Fin (n + 2 * l)) = i :=
            Fin.ext (by dsimp; omega)
          rwa [hfin] at this
  rw [hpre, Measure.volume_eq_prod, Measure.prod_prod]
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ *
      (Measure.pi fun _ : Fin l => (volume : Measure ℂ)) _ = _
  rw [Measure.pi_pi, Measure.pi_pi]
  have hcomp : ∀ b : Fin l,
      volume (Complex.measurableEquivRealProd ⁻¹'
        (s ⟨n + 2 * (b : ℕ), by omega⟩ ×ˢ s ⟨n + (2 * (b : ℕ) + 1), by omega⟩)) =
      volume (s ⟨n + 2 * (b : ℕ), by omega⟩) * volume (s ⟨n + (2 * (b : ℕ) + 1), by omega⟩) := by
    intro b
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((hs _).prod (hs _)).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]
  simp_rw [hcomp]
  rw [Fin.prod_univ_add]
  congr 1
  · have hmul : 2 * l = l * 2 := Nat.mul_comm 2 l
    let e : Fin l × Fin 2 ≃ Fin (2 * l) := finProdFinEquiv.trans (finCongr hmul.symm)
    have hpe : (∏ p : Fin l × Fin 2, volume (s (Fin.natAdd n (e p)))) =
        ∏ k : Fin (2 * l), volume (s (Fin.natAdd n k)) :=
      Fintype.prod_equiv e (fun p => volume (s (Fin.natAdd n (e p))))
        (fun k => volume (s (Fin.natAdd n k))) (fun _ => rfl)
    rw [← hpe, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Fin.prod_univ_two]
    have he0 : Fin.natAdd n (e (b, 0)) = ⟨n + 2 * (b : ℕ), by omega⟩ := by
      apply Fin.ext; simp [e, finProdFinEquiv]
    have he1 : Fin.natAdd n (e (b, 1)) = ⟨n + (2 * (b : ℕ) + 1), by omega⟩ := by
      apply Fin.ext; simp [e, finProdFinEquiv]; omega
    rw [he0, he1]

/-- The Vieta map from parameterized roots θ ∈ Fin (n + 2l) → ℝ to monic coefficients
c_0, ..., c_{n + 2l - 1} ∈ Fin (n + 2l) → ℝ. -/
noncomputable def vietaMap (n l : ℕ) (θ : Fin (n + 2 * l) → ℝ) : Fin (n + 2 * l) → ℝ :=
  fun i => (monicPolyFromRoots ((paramEquiv n l).symm θ).1 ((paramEquiv n l).symm θ).2).coeff (i : ℕ)

lemma differentiable_vietaMap (n l : ℕ) : Differentiable ℝ (vietaMap n l) := by
  have hprod : ∀ {m : ℕ} (s : Finset (Fin m)) (f : Fin m → (Fin (n + 2 * l) → ℝ) → ℝ[X]),
      (∀ a ∈ s, ∀ k : ℕ, Differentiable ℝ (fun θ => (f a θ).coeff k)) →
      ∀ k : ℕ, Differentiable ℝ (fun θ => (∏ a ∈ s, f a θ).coeff k) := by
    intro m s f hf
    induction s using Finset.induction with
    | empty =>
      intro k
      simp only [Finset.prod_empty, coeff_one]
      exact differentiable_const _
    | insert a s ha ih =>
      intro k
      simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine Differentiable.fun_sum fun x _ => ?_
      exact (hf a (Finset.mem_insert_self a s) x.1).mul
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) x.2)
  have h1 : ∀ k : ℕ, Differentiable ℝ (fun θ : Fin (n + 2 * l) → ℝ =>
      (∏ a : Fin n, (X - C (θ ⟨(a : ℕ), by omega⟩))).coeff k) := by
    refine hprod Finset.univ _ fun a _ k => ?_
    have hcoeff : (fun θ : Fin (n + 2 * l) → ℝ => (X - C (θ ⟨(a : ℕ), by omega⟩)).coeff k) =
        fun θ => (X : ℝ[X]).coeff k - (if k = 0 then θ ⟨(a : ℕ), by omega⟩ else 0) := by
      ext θ; simp [coeff_sub, coeff_C]
    rw [hcoeff]
    refine (differentiable_const _).sub ?_
    split_ifs
    · exact differentiable_apply _
    · exact differentiable_const _
  have h2 : ∀ k : ℕ, Differentiable ℝ (fun θ : Fin (n + 2 * l) → ℝ =>
      (∏ b : Fin l, (X ^ 2 - C (2 * θ ⟨n + 2 * (b : ℕ), by omega⟩) * X +
        C (θ ⟨n + 2 * (b : ℕ), by omega⟩ * θ ⟨n + 2 * (b : ℕ), by omega⟩ +
           θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩ * θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩))).coeff k) := by
    refine hprod Finset.univ _ fun b _ k => ?_
    have hcoeff : ∀ θ : Fin (n + 2 * l) → ℝ,
        (X ^ 2 - C (2 * θ ⟨n + 2 * (b : ℕ), by omega⟩) * X +
          C (θ ⟨n + 2 * (b : ℕ), by omega⟩ * θ ⟨n + 2 * (b : ℕ), by omega⟩ +
             θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩ * θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩)).coeff k =
        (X ^ 2 : ℝ[X]).coeff k -
          (if k = 1 then 2 * θ ⟨n + 2 * (b : ℕ), by omega⟩ else 0) +
          (if k = 0 then
            θ ⟨n + 2 * (b : ℕ), by omega⟩ * θ ⟨n + 2 * (b : ℕ), by omega⟩ +
            θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩ * θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩ else 0) := by
      intro θ
      simp only [coeff_add, coeff_sub, coeff_C_mul_X, coeff_C]
    simp_rw [hcoeff]
    refine ((differentiable_const _).sub ?_).add ?_
    · split_ifs
      · exact (differentiable_const _).mul (differentiable_apply _)
      · exact differentiable_const _
    · split_ifs
      · exact ((differentiable_apply _).mul (differentiable_apply _)).add
          ((differentiable_apply _).mul (differentiable_apply _))
      · exact differentiable_const _
  rw [differentiable_pi]
  intro i
  have hvieta : (fun θ : Fin (n + 2 * l) → ℝ => vietaMap n l θ i) =
      fun θ => ((∏ a : Fin n, (X - C (θ ⟨(a : ℕ), by omega⟩))) *
        (∏ b : Fin l, (X ^ 2 - C (2 * θ ⟨n + 2 * (b : ℕ), by omega⟩) * X +
          C (θ ⟨n + 2 * (b : ℕ), by omega⟩ * θ ⟨n + 2 * (b : ℕ), by omega⟩ +
             θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩ * θ ⟨n + (2 * (b : ℕ) + 1), by omega⟩)))).coeff (i : ℕ) := by
    ext θ
    simp only [vietaMap, monicPolyFromRoots, paramEquiv, MeasurableEquiv.symm_mk,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, Complex.normSq_apply]
  rw [hvieta]
  simp_rw [Polynomial.coeff_mul]
  exact Differentiable.fun_sum fun x _ => (h1 x.1).mul (h2 x.2)

/-- Constant block-diagonal matrix C_{n,l} representing ∂(rootTuple)/∂θ. -/
def derivRootMat (n l : ℕ) : Matrix (Fin (n + 2 * l)) (Fin (n + 2 * l)) ℂ :=
  fun p m =>
    if (p : ℕ) < n then
      if p = m then 1 else 0
    else
      let j : ℕ := (p : ℕ) - n
      let b : ℕ := j / 2
      if (m : ℕ) = n + 2 * b then 1
      else if (m : ℕ) = n + (2 * b + 1) then
        if j % 2 = 0 then Complex.I else -Complex.I
      else 0

lemma det_derivRootMat (n l : ℕ) : (derivRootMat n l).det = (-2 * Complex.I) ^ l := by
  induction l with
  | zero =>
    have h1 : derivRootMat n 0 = 1 := by
      ext p m
      simp only [derivRootMat, Matrix.one_apply]
      have hp : (p : ℕ) < n := by omega
      simp [hp]
    rw [h1, Matrix.det_one, pow_zero]
  | succ l ih =>
    let P : Fin (n + 2 * (l + 1)) → Prop := fun i => (i : ℕ) < n + 2 * l
    have hblk : ∀ i j : Fin (n + 2 * (l + 1)), ¬ P i → P j → derivRootMat n (l + 1) i j = 0 := by
      intro i j hi hj
      simp only [P] at hi hj
      simp only [derivRootMat]
      have hin : ¬ (i : ℕ) < n := by omega
      simp only [if_neg hin]
      have hb : ((i : ℕ) - n) / 2 = l := by omega
      have hne1 : (j : ℕ) ≠ n + 2 * (((i : ℕ) - n) / 2) := by omega
      have hne2 : (j : ℕ) ≠ n + (2 * (((i : ℕ) - n) / 2) + 1) := by omega
      simp [hne1, hne2]
    have hdet := Matrix.twoBlockTriangular_det (derivRootMat n (l + 1)) P
      (fun i hi j hj => hblk i j hi hj)
    rw [hdet]
    let e1 : {i : Fin (n + 2 * (l + 1)) // P i} ≃ Fin (n + 2 * l) :=
      { toFun := fun i => ⟨(i.1 : ℕ), i.2⟩
        invFun := fun i => ⟨⟨(i : ℕ), by omega⟩, by simp [P]⟩
        left_inv := fun i => by ext; rfl
        right_inv := fun i => by ext; rfl }
    have hsub1 : (derivRootMat n (l + 1)).toSquareBlockProp P =
        Matrix.reindex e1.symm e1.symm (derivRootMat n l) := by
      ext i j
      simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, derivRootMat, e1, Equiv.coe_fn_mk]
      by_cases h1 : (i.1 : ℕ) < n
      · simp only [if_pos h1]
        by_cases heq : i.1 = j.1
        · simp [heq]
        · have heq' : (⟨(i.1 : ℕ), i.2⟩ : Fin (n + 2 * l)) ≠ ⟨(j.1 : ℕ), j.2⟩ :=
            fun h => heq (Fin.ext (congrArg (fun x : Fin (n + 2 * l) => x.val) h))
          simp [heq, heq']
      · simp only [if_neg h1]
    have hdet1 : ((derivRootMat n (l + 1)).toSquareBlockProp P).det = (-2 * Complex.I) ^ l := by
      rw [hsub1, Matrix.det_reindex_self e1.symm (derivRootMat n l), ih]
    let e2 : {i : Fin (n + 2 * (l + 1)) // ¬ P i} ≃ Fin 2 :=
      { toFun := fun i => ⟨(i.1 : ℕ) - (n + 2 * l), by simp [P] at i; omega⟩
        invFun := fun k => ⟨⟨n + 2 * l + (k : ℕ), by omega⟩, by simp [P]⟩
        left_inv := fun i => by
          apply Subtype.ext; apply Fin.ext; simp [P] at i; dsimp; omega
        right_inv := fun k => by apply Fin.ext; dsimp; omega }
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![1, -Complex.I]]
    have hsub2 : (derivRootMat n (l + 1)).toSquareBlockProp (fun i => ¬ P i) =
        Matrix.reindex e2.symm e2.symm B := by
      ext i j
      have hi : ¬ (i.1 : ℕ) < n + 2 * l := i.2
      have hj : ¬ (j.1 : ℕ) < n + 2 * l := j.2
      simp only [Matrix.toSquareBlockProp, Matrix.toBlock_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, derivRootMat, e2, Equiv.coe_fn_mk]
      have hin : ¬ (i.1 : ℕ) < n := by omega
      simp only [if_neg hin]
      have hbi : ((i.1 : ℕ) - n) / 2 = l := by omega
      have hcases_i : (i.1 : ℕ) = n + 2 * l ∨ (i.1 : ℕ) = n + 2 * l + 1 := by omega
      have hcases_j : (j.1 : ℕ) = n + 2 * l ∨ (j.1 : ℕ) = n + 2 * l + 1 := by omega
      rcases hcases_i with hi0 | hi1 <;> rcases hcases_j with hj0 | hj1
      · have h0i : (⟨(i.1 : ℕ) - (n + 2 * l), by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
        have h0j : (⟨(j.1 : ℕ) - (n + 2 * l), by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
        rw [h0i, h0j, hbi, hj0]
        simp [B]
      · have h0i : (⟨(i.1 : ℕ) - (n + 2 * l), by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
        have h1j : (⟨(j.1 : ℕ) - (n + 2 * l), by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        rw [h0i, h1j, hbi, hj1]
        have hmod : ((i.1 : ℕ) - n) % 2 = 0 := by omega
        have heq1 : n + 2 * l + 1 = n + (2 * l + 1) := by omega
        simp [B, hmod, heq1]
      · have h1i : (⟨(i.1 : ℕ) - (n + 2 * l), by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        have h0j : (⟨(j.1 : ℕ) - (n + 2 * l), by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
        rw [h1i, h0j, hbi, hj0]
        simp [B]
      · have h1i : (⟨(i.1 : ℕ) - (n + 2 * l), by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        have h1j : (⟨(j.1 : ℕ) - (n + 2 * l), by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        rw [h1i, h1j, hbi, hj1]
        have hmod : ((i.1 : ℕ) - n) % 2 ≠ 0 := by omega
        have heq1 : n + 2 * l + 1 = n + (2 * l + 1) := by omega
        simp [B, hmod, heq1]
    have hdet2 : ((derivRootMat n (l + 1)).toSquareBlockProp (fun i => ¬ P i)).det =
        -2 * Complex.I := by
      rw [hsub2, Matrix.det_reindex_self e2.symm B, Matrix.det_fin_two]
      simp [B]; ring
    rw [hdet1, hdet2, pow_succ]

lemma norm_det_vandermonde {m : ℕ} (w : Fin m → ℂ) :
    ‖(Matrix.vandermonde w).det‖ = vandermondeAbs w := by
  rw [Matrix.det_vandermonde, vandermondeAbs, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_prod]

lemma derivative_finset_prod_linear {m : ℕ} (s : Finset (Fin m)) (w : Fin m → ℂ) :
    (∏ q ∈ s, (X - C (w q))).derivative = ∑ q ∈ s, ∏ r ∈ s.erase q, (X - C (w r)) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih, Finset.mul_sum,
      Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    have hne : a ≠ q := fun h => ha (h ▸ hq)
    have ha' : a ∉ s.erase q := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha']

lemma prod_norm_deriv_eval_eq_vandermondeAbs_sq {m : ℕ} (w : Fin m → ℂ) :
    ∏ p : Fin m, ‖- (∏ q : Fin m, (X - C (w q))).derivative.eval (w p)‖ =
      vandermondeAbs w ^ 2 := by
  have hderiv : ∀ p : Fin m,
      (∏ q : Fin m, (X - C (w q))).derivative.eval (w p) =
        ∏ q ∈ Finset.univ.erase p, (w p - w q) := by
    intro p
    rw [derivative_finset_prod_linear, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single p]
    · simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    · intro q _ hqp
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hqp.symm, Finset.mem_univ p⟩) ?_
      simp
    · intro h; exact absurd (Finset.mem_univ p) h
  have hprod1 : ∏ p : Fin m, ‖- (∏ q : Fin m, (X - C (w q))).derivative.eval (w p)‖ =
      ∏ p : Fin m, ∏ q ∈ Finset.univ.erase p, ‖w p - w q‖ := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [norm_neg, hderiv p, norm_prod]
  rw [hprod1]
  have herase : ∀ p : Fin m, Finset.univ.erase p = Finset.Iio p ∪ Finset.Ioi p := by
    intro p; ext q
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi, ne_iff_lt_or_gt]
  have hdisj : ∀ p : Fin m, Disjoint (Finset.Iio p) (Finset.Ioi p) := by
    intro p; rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_Iio, Finset.mem_Ioi] at h1 h2; exact lt_asymm h1 h2
  have hsplit : (∏ p : Fin m, ∏ q ∈ Finset.univ.erase p, ‖w p - w q‖) =
      (∏ p : Fin m, ∏ q ∈ Finset.Iio p, ‖w p - w q‖) *
        (∏ p : Fin m, ∏ q ∈ Finset.Ioi p, ‖w p - w q‖) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [herase p, Finset.prod_union (hdisj p)]
  rw [hsplit]
  have h2 : (∏ p : Fin m, ∏ q ∈ Finset.Ioi p, ‖w p - w q‖) = vandermondeAbs w := by
    rw [vandermondeAbs]
    refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun q _ => norm_sub_rev _ _
  have h1 : (∏ p : Fin m, ∏ q ∈ Finset.Iio p, ‖w p - w q‖) = vandermondeAbs w := by
    rw [vandermondeAbs, ← Finset.prod_sigma Finset.univ (fun p => Finset.Iio p) (fun x => ‖w x.1 - w x.2‖),
      ← Finset.prod_sigma Finset.univ (fun i => Finset.Ioi i) (fun x => ‖w x.2 - w x.1‖)]
    refine Finset.prod_bij (fun (x : Σ _ : Fin m, Fin m) _ => (⟨x.2, x.1⟩ : Σ _ : Fin m, Fin m))
      ?_ ?_ ?_ ?_
    · rintro ⟨p, q⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hx ⊢
      exact hx
    · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ h
      have hp : p₁ = p₂ := by simpa using congrArg Sigma.snd h
      have hq : q₁ = q₂ := by simpa using congrArg Sigma.fst h
      subst hp; subst hq; rfl
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hx
      exact ⟨⟨p, q⟩, by simp [hx], rfl⟩
    · rintro ⟨p, q⟩ _; rfl
  rw [h1, h2, sq]

lemma abs_det_fderiv_vietaMap {n l : ℕ} {θ : Fin (n + 2 * l) → ℝ}
    (hinj : Function.Injective (rootTuple ((paramEquiv n l).symm θ).1 ((paramEquiv n l).symm θ).2)) :
    |(fderiv ℝ (vietaMap n l) θ).det| =
      (2 : ℝ) ^ l * vandermondeAbs (rootTuple ((paramEquiv n l).symm θ).1 ((paramEquiv n l).symm θ).2) := by
  let d : ℕ := n + 2 * l
  let r : Fin n → ℝ := ((paramEquiv n l).symm θ).1
  let z : Fin l → ℂ := ((paramEquiv n l).symm θ).2
  let w : Fin d → ℂ := rootTuple r z
  let Q : ℝ[X] := monicPolyFromRoots r z
  let QC : ℂ[X] := Q.map (algebraMap ℝ ℂ)
  let J : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
      (fderiv ℝ (vietaMap n l) θ).toLinearMap
  have hdet_eq : (fderiv ℝ (vietaMap n l) θ).det = J.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin d))]
  rw [hdet_eq]
  -- Establish the matrix identity V_C * J_C = diag(-Q'(w)) * derivRootMat n l
  have hmat_id : Matrix.vandermonde w * (algebraMap ℝ ℂ).mapMatrix J =
      Matrix.diagonal (fun p : Fin d => - QC.derivative.eval (w p)) * derivRootMat n l := by
    ext p m
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.vandermonde_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Complex.coe_algebraMap]
    let γ : ℝ → (Fin d → ℝ) := fun s => Function.update θ m s
    have hγ0 : γ (θ m) = θ := Function.update_eq_self m θ
    have hγ_deriv : HasDerivAt γ (Pi.single m (1 : ℝ) : Fin d → ℝ) (θ m) := by
      have hlin : γ = fun s => θ + (s - θ m) • (Pi.single m (1 : ℝ) : Fin d → ℝ) := by
        ext s k
        simp only [γ, Function.update_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul]
        by_cases hkm : k = m
        · subst hkm; simp
        · simp [hkm]
      rw [hlin]
      have h1 : HasDerivAt (fun s : ℝ => s - θ m) 1 (θ m) := (hasDerivAt_id (θ m)).sub_const (θ m)
      have h2 := h1.smul_const (Pi.single m (1 : ℝ) : Fin d → ℝ)
      simpa using h2.const_add θ
    have hJ_deriv : ∀ i : Fin d,
        HasDerivAt (fun s : ℝ => ((vietaMap n l (γ s) i : ℝ) : ℂ)) ((J i m : ℝ) : ℂ) (θ m) := by
      intro i
      have hfd : HasFDerivAt ((fun y : Fin d → ℝ => y i) ∘ vietaMap n l)
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ (vietaMap n l) θ)) (γ (θ m)) := by
        rw [hγ0]
        exact (hasFDerivAt_apply i (vietaMap n l θ)).comp θ (differentiable_vietaMap n l θ).hasFDerivAt
      have hcomp := hfd.comp_hasDerivAt (θ m) hγ_deriv
      have hval : ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ (vietaMap n l) θ))
          (Pi.single m (1 : ℝ) : Fin d → ℝ) = J i m := rfl
      rw [hval] at hcomp
      exact hcomp.ofReal_comp
    let ws : ℝ → ℂ := fun s =>
      rootTuple ((paramEquiv n l).symm (γ s)).1 ((paramEquiv n l).symm (γ s)).2 p
    have hws0 : ws (θ m) = w p := by simp [ws, hγ0, w, r, z]
    have hcoord_deriv : ∀ k : Fin d,
        HasDerivAt (fun s : ℝ => ((γ s k : ℝ) : ℂ)) (if k = m then (1 : ℂ) else 0) (θ m) := by
      intro k
      by_cases hkm : k = m
      · subst hkm
        have hfun : (fun s : ℝ => ((γ s k : ℝ) : ℂ)) = fun s : ℝ => (s : ℂ) := by
          ext s; simp [γ]
        rw [hfun, if_pos rfl]
        exact (hasDerivAt_id (θ k)).ofReal_comp
      · have hfun : (fun s : ℝ => ((γ s k : ℝ) : ℂ)) = fun _ => ((θ k : ℝ) : ℂ) := by
          ext s; simp [γ, hkm]
        rw [hfun, if_neg hkm]
        exact hasDerivAt_const (θ m) _
    have hws_deriv : HasDerivAt ws (derivRootMat n l p m) (θ m) := by
      by_cases hp : (p : ℕ) < n
      · have hfun : ws = fun s => ((γ s p : ℝ) : ℂ) := by
          ext s; simp [ws, rootTuple, paramEquiv, dif_pos hp]
        rw [hfun]
        have hd_eq : derivRootMat n l p m = if p = m then (1 : ℂ) else 0 := by
          simp [derivRootMat, hp]
        rw [hd_eq]
        exact hcoord_deriv p
      · set j : ℕ := (p : ℕ) - n
        set b : ℕ := j / 2
        let k₁ : Fin d := ⟨n + 2 * b, by omega⟩
        let k₂ : Fin d := ⟨n + (2 * b + 1), by omega⟩
        have hne_k : k₁ ≠ k₂ := fun h => by
          have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
        by_cases hmod : j % 2 = 0
        · have hfun : ws = fun s => ((γ s k₁ : ℝ) : ℂ) + Complex.I * ((γ s k₂ : ℝ) : ℂ) := by
            ext s
            simp only [ws, rootTuple, paramEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
              Equiv.coe_fn_symm_mk, dif_neg hp]
            change (if j % 2 = 0 then _ else _) = _
            rw [if_pos hmod]
            apply Complex.ext <;> simp [k₁, k₂, b, j]
          rw [hfun]
          have hd := (hcoord_deriv k₁).add ((hcoord_deriv k₂).const_mul Complex.I)
          refine hd.congr_deriv ?_
          symm
          unfold derivRootMat
          rw [if_neg hp]
          change (if (m : ℕ) = n + 2 * b then 1
            else if (m : ℕ) = n + (2 * b + 1) then if j % 2 = 0 then Complex.I else -Complex.I
            else 0) = _
          rw [if_pos hmod]
          by_cases hm1 : k₁ = m
          · have hm2 : k₂ ≠ m := fun h => hne_k (hm1.trans h.symm)
            have hm1' : (m : ℕ) = n + 2 * b := congrArg Fin.val hm1.symm
            simp only [hm1, hm2, hm1', ↓reduceIte, mul_zero, add_zero]
          · have hm1' : (m : ℕ) ≠ n + 2 * b := fun h => hm1 (Fin.ext h.symm)
            by_cases hm2 : k₂ = m
            · have hm2' : (m : ℕ) = n + (2 * b + 1) := congrArg Fin.val hm2.symm
              have hne_idx : n + (2 * b + 1) ≠ n + 2 * b := by omega
              simp only [hm1, hm2, hm2', hne_idx, ↓reduceIte, mul_one, zero_add]
            · have hm2' : (m : ℕ) ≠ n + (2 * b + 1) := fun h => hm2 (Fin.ext h.symm)
              simp only [hm1, hm2, hm1', hm2', ↓reduceIte, mul_zero, add_zero]
        · have hfun : ws = fun s => ((γ s k₁ : ℝ) : ℂ) - Complex.I * ((γ s k₂ : ℝ) : ℂ) := by
            ext s
            simp only [ws, rootTuple, paramEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
              Equiv.coe_fn_symm_mk, dif_neg hp]
            change (if j % 2 = 0 then _ else _) = _
            rw [if_neg hmod]
            apply Complex.ext <;> simp [k₁, k₂, b, j]
          rw [hfun]
          have hd := (hcoord_deriv k₁).sub ((hcoord_deriv k₂).const_mul Complex.I)
          refine hd.congr_deriv ?_
          symm
          unfold derivRootMat
          rw [if_neg hp]
          change (if (m : ℕ) = n + 2 * b then 1
            else if (m : ℕ) = n + (2 * b + 1) then if j % 2 = 0 then Complex.I else -Complex.I
            else 0) = _
          rw [if_neg hmod]
          by_cases hm1 : k₁ = m
          · have hm2 : k₂ ≠ m := fun h => hne_k (hm1.trans h.symm)
            have hm1' : (m : ℕ) = n + 2 * b := congrArg Fin.val hm1.symm
            simp only [hm1, hm2, hm1', ↓reduceIte, mul_zero, sub_zero]
          · have hm1' : (m : ℕ) ≠ n + 2 * b := fun h => hm1 (Fin.ext h.symm)
            by_cases hm2 : k₂ = m
            · have hm2' : (m : ℕ) = n + (2 * b + 1) := congrArg Fin.val hm2.symm
              have hne_idx : n + (2 * b + 1) ≠ n + 2 * b := by omega
              simp only [hm1, hm2, hm2', hne_idx, ↓reduceIte, mul_one, zero_sub]
            · have hm2' : (m : ℕ) ≠ n + (2 * b + 1) := fun h => hm2 (Fin.ext h.symm)
              simp only [hm1, hm2, hm1', hm2', ↓reduceIte, mul_zero, sub_zero]
    let g : ℝ → ℂ := fun s =>
      (ws s) ^ d + ∑ i : Fin d, ((vietaMap n l (γ s) i : ℝ) : ℂ) * (ws s) ^ (i : ℕ)
    have hg_zero : g = fun _ => 0 := by
      ext s
      let Ps := monicPolyFromRoots ((paramEquiv n l).symm (γ s)).1 ((paramEquiv n l).symm (γ s)).2
      have hPs_eq : Ps = monicPolyOfCoeffs (vietaMap n l (γ s)) :=
        eq_monicPolyOfCoeffs Ps (monicPolyFromRoots_monic _ _) (monicPolyFromRoots_natDegree _ _)
      have hgs : g s = (Ps.map (algebraMap ℝ ℂ)).eval (ws s) := by
        rw [hPs_eq, monicPolyOfCoeffs]
        simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
          Polynomial.map_mul, map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Complex.coe_algebraMap, g]
        rfl
      rw [hgs, monicPolyFromRoots_map_complex, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [ws])
    have hg_deriv : HasDerivAt g
        ((d : ℂ) * (w p) ^ (d - 1) * derivRootMat n l p m +
          ∑ i : Fin d, (((J i m : ℝ) : ℂ) * (w p) ^ (i : ℕ) +
            ((vietaMap n l θ i : ℝ) : ℂ) *
              (((i : ℕ) : ℂ) * (w p) ^ ((i : ℕ) - 1) * derivRootMat n l p m))) (θ m) := by
      have hpow0 : HasDerivAt (fun s : ℝ => (ws s) ^ d)
          ((d : ℂ) * (w p) ^ (d - 1) * derivRootMat n l p m) (θ m) := by
        simpa [hws0] using hws_deriv.fun_pow d
      have hsum : HasDerivAt (fun s : ℝ =>
            ∑ i : Fin d, ((vietaMap n l (γ s) i : ℝ) : ℂ) * (ws s) ^ (i : ℕ))
          (∑ i : Fin d, (((J i m : ℝ) : ℂ) * (w p) ^ (i : ℕ) +
            ((vietaMap n l θ i : ℝ) : ℂ) *
              (((i : ℕ) : ℂ) * (w p) ^ ((i : ℕ) - 1) * derivRootMat n l p m))) (θ m) := by
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hp_i : HasDerivAt (fun s : ℝ => (ws s) ^ (i : ℕ))
            (((i : ℕ) : ℂ) * (w p) ^ ((i : ℕ) - 1) * derivRootMat n l p m) (θ m) := by
          simpa [hws0] using hws_deriv.fun_pow (i : ℕ)
        simpa [hws0, hγ0] using (hJ_deriv i).fun_mul hp_i
      exact hpow0.add hsum
    have hzero_eq : (d : ℂ) * (w p) ^ (d - 1) * derivRootMat n l p m +
        ∑ i : Fin d, (((J i m : ℝ) : ℂ) * (w p) ^ (i : ℕ) +
          ((vietaMap n l θ i : ℝ) : ℂ) *
            (((i : ℕ) : ℂ) * (w p) ^ ((i : ℕ) - 1) * derivRootMat n l p m)) = 0 :=
      hg_deriv.unique (by rw [hg_zero]; exact hasDerivAt_const (θ m) 0)
    have hQ_deriv : QC.derivative.eval (w p) =
        (d : ℂ) * (w p) ^ (d - 1) +
          ∑ i : Fin d, ((vietaMap n l θ i : ℝ) : ℂ) * ((i : ℕ) : ℂ) * (w p) ^ ((i : ℕ) - 1) := by
      have hQ_eq : Q = monicPolyOfCoeffs (vietaMap n l θ) :=
        eq_monicPolyOfCoeffs Q (monicPolyFromRoots_monic _ _) (monicPolyFromRoots_natDegree _ _)
      change ((Q.map (algebraMap ℝ ℂ)).derivative).eval (w p) = _
      rw [hQ_eq, monicPolyOfCoeffs]
      simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
        Polynomial.map_mul, map_C, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_finsetSum, Complex.coe_algebraMap]
      rfl
    rw [Finset.sum_add_distrib] at hzero_eq
    have hfactor : (d : ℂ) * (w p) ^ (d - 1) * derivRootMat n l p m +
        ∑ i : Fin d, ((vietaMap n l θ i : ℝ) : ℂ) *
          (((i : ℕ) : ℂ) * (w p) ^ ((i : ℕ) - 1) * derivRootMat n l p m) =
        QC.derivative.eval (w p) * derivRootMat n l p m := by
      rw [hQ_deriv, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum_comm : ∑ i : Fin d, w p ^ (i : ℕ) * ((J i m : ℝ) : ℂ) =
        ∑ i : Fin d, ((J i m : ℝ) : ℂ) * w p ^ (i : ℕ) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum_comm]
    linear_combination hzero_eq - hfactor
  have hdet_eqC := congrArg Matrix.det hmat_id
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det] at hdet_eqC
  have hdetC_val : (derivRootMat n l).det = (-2 * Complex.I) ^ l := det_derivRootMat n l
  rw [hdetC_val] at hdet_eqC
  have hnorm := congrArg (fun x : ℂ => ‖x‖) hdet_eqC
  simp only [norm_mul, Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs,
    norm_det_vandermonde, norm_pow, Complex.norm_I, mul_one, norm_neg,
    Complex.norm_ofNat] at hnorm
  have hQC_eq : QC = ∏ q : Fin d, (X - C (w q)) := monicPolyFromRoots_map_complex r z
  have hprod_norm : ‖∏ p : Fin d, -QC.derivative.eval (w p)‖ = vandermondeAbs w ^ 2 := by
    rw [norm_prod, hQC_eq]
    exact prod_norm_deriv_eval_eq_vandermondeAbs_sq w
  rw [hprod_norm] at hnorm
  have hv_ne : vandermondeAbs w ≠ 0 := by
    rw [← norm_det_vandermonde]
    exact norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  apply mul_left_cancel₀ hv_ne
  rw [hnorm]
  change vandermondeAbs w ^ 2 * 2 ^ l = vandermondeAbs w * (2 ^ l * vandermondeAbs w)
  ring

/-! ### Section 5: Symmetry partition of root space into n! * l! chambers -/

def rootDomain (n l : ℕ) : Set ((Fin n → ℝ) × (Fin l → ℂ)) :=
  (Set.univ : Set (Fin n → ℝ)) ×ˢ {z : Fin l → ℂ | ∀ j, 0 < (z j).im}

def simpleDomain (n l : ℕ) : Set ((Fin n → ℝ) × (Fin l → ℂ)) :=
  {p ∈ rootDomain n l | Function.Injective p.1 ∧ Function.Injective p.2}

lemma isOpen_rootDomain (n l : ℕ) : IsOpen (rootDomain n l) := by
  refine isOpen_univ.prod ?_
  have : {z : Fin l → ℂ | ∀ j, 0 < (z j).im} = ⋂ j : Fin l, {z | (0 : ℝ) < (z j).im} := by
    ext z; simp
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply j))

lemma volume_rootDomain_diff_simpleDomain (n l : ℕ) :
    volume (rootDomain n l \ simpleDomain n l) = 0 := by
  let Bad : Set (Fin (n + 2 * l) → ℝ) :=
    ⋃ (i : Fin (n + 2 * l)) (j : Fin (n + 2 * l)) (_ : i ≠ j),
      {θ | MvPolynomial.eval θ (MvPolynomial.X i - MvPolynomial.X j) = 0}
  have hBad0 : volume Bad = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun j =>
      measure_iUnion_null fun hij => ?_
    refine volume_mvPolynomial_zero_set (n + 2 * l) (MvPolynomial.X i - MvPolynomial.X j) ?_
    intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single i (1 : ℝ))) h0
    simp [hij.symm] at hev
  have hBad_meas : MeasurableSet Bad := by
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => ?_
    exact (isClosed_eq (continuous_mvPolynomial_eval _) continuous_const).measurableSet
  have hsub : rootDomain n l \ simpleDomain n l ⊆ (paramEquiv n l) ⁻¹' Bad := by
    rintro ⟨r, z⟩ ⟨hmem, hnot⟩
    simp only [simpleDomain, Set.mem_ofPred_eq, hmem, true_and, not_and_or] at hnot
    simp only [Set.mem_preimage, Bad, Set.mem_iUnion, Set.mem_ofPred_eq, map_sub, MvPolynomial.eval_X]
    rcases hnot with hnr | hnz
    · rw [Function.Injective] at hnr
      push Not at hnr
      rcases hnr with ⟨a₁, a₂, heq, hne⟩
      refine ⟨⟨(a₁ : ℕ), by omega⟩, ⟨(a₂ : ℕ), by omega⟩,
        fun h => hne (Fin.ext (congrArg (fun x : Fin (n + 2 * l) => x.val) h)), ?_⟩
      simp [paramEquiv, a₁.isLt, a₂.isLt, heq]
    · rw [Function.Injective] at hnz
      push Not at hnz
      rcases hnz with ⟨b₁, b₂, heq, hne⟩
      refine ⟨⟨n + 2 * (b₁ : ℕ), by omega⟩, ⟨n + 2 * (b₂ : ℕ), by omega⟩,
        fun h => hne (Fin.ext (by have := congrArg (fun x : Fin (n + 2 * l) => x.val) h; dsimp at this; omega)), ?_⟩
      have hre : (z b₁).re = (z b₂).re := congrArg Complex.re heq
      have h1 : ¬ n + 2 * (b₁ : ℕ) < n := by omega
      have h2 : ¬ n + 2 * (b₂ : ℕ) < n := by omega
      have hm1 : (2 * (b₁ : ℕ)) % 2 = 0 := by omega
      have hm2 : (2 * (b₂ : ℕ)) % 2 = 0 := by omega
      simp only [paramEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, dif_neg h1, dif_neg h2,
        Nat.add_sub_cancel_left, if_pos hm1, if_pos hm2]
      have hf1 : (⟨2 * (b₁ : ℕ) / 2, by omega⟩ : Fin l) = b₁ := Fin.ext (by dsimp; omega)
      have hf2 : (⟨2 * (b₂ : ℕ) / 2, by omega⟩ : Fin l) = b₂ := Fin.ext (by dsimp; omega)
      rw [hf1, hf2, hre, sub_self]
  refine measure_mono_null hsub ?_
  rw [(volume_preserving_paramEquiv n l).measure_preimage hBad_meas.nullMeasurableSet, hBad0]

noncomputable def permAction {n l : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin l)) :
    ((Fin n → ℝ) × (Fin l → ℂ)) ≃ᵐ ((Fin n → ℝ) × (Fin l → ℂ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : Fin l => ℂ) τ)

lemma permAction_apply {n l : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin l))
    (p : (Fin n → ℝ) × (Fin l → ℂ)) :
    permAction σ τ p = (p.1 ∘ σ.symm, p.2 ∘ τ.symm) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · change Equiv.piCongrLeft (fun _ : Fin n => ℝ) σ p.1 a = p.1 (σ.symm a)
    simpa using Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin n => ℝ) (e := σ) p.1 a
  · change Equiv.piCongrLeft (fun _ : Fin l => ℂ) τ p.2 b = p.2 (τ.symm b)
    simpa using Equiv.piCongrLeft_apply_eq_cast (P := fun _ : Fin l => ℂ) (e := τ) p.2 b

lemma volume_preserving_permAction {n l : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin l)) :
    MeasurePreserving (permAction σ τ) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ).prod
    (volume_measurePreserving_piCongrLeft (fun _ : Fin l => ℂ) τ)

lemma vandermondeAbs_comp_perm {m : ℕ} (w : Fin m → ℂ) (ρ : Equiv.Perm (Fin m)) :
    vandermondeAbs (w ∘ ρ) = vandermondeAbs w := by
  rw [← norm_det_vandermonde, ← norm_det_vandermonde]
  have hsub : Matrix.vandermonde (w ∘ ρ) = (Matrix.vandermonde w).submatrix ρ id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [hsub, Matrix.det_permute, norm_mul]
  have hsign : ‖((Equiv.Perm.sign ρ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  rw [hsign, one_mul]

lemma rootDensity_permAction {n l : ℕ} (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin l))
    (p : (Fin n → ℝ) × (Fin l → ℂ)) :
    rootDensity (permAction σ τ p) = rootDensity p := by
  rw [permAction_apply, rootDensity, rootDensity]
  have hpoly : monicPolyFromRoots (p.1 ∘ σ.symm) (p.2 ∘ τ.symm) = monicPolyFromRoots p.1 p.2 := by
    simp only [monicPolyFromRoots, Function.comp_apply]
    congr 1
    · exact Fintype.prod_equiv σ.symm _ _ fun _ => rfl
    · exact Fintype.prod_equiv τ.symm _ _ fun _ => rfl
  -- Induced permutation ρ on Fin (n + 2 * l)
  let ρ : Equiv.Perm (Fin (n + 2 * l)) :=
    { toFun := fun i =>
        if h : (i : ℕ) < n then ⟨(σ.symm ⟨i, h⟩ : ℕ), by omega⟩
        else
          let j := (i : ℕ) - n
          if j % 2 = 0 then ⟨n + 2 * (τ.symm ⟨j / 2, by omega⟩ : ℕ), by omega⟩
          else ⟨n + (2 * (τ.symm ⟨j / 2, by omega⟩ : ℕ) + 1), by omega⟩
      invFun := fun i =>
        if h : (i : ℕ) < n then ⟨(σ ⟨i, h⟩ : ℕ), by omega⟩
        else
          let j := (i : ℕ) - n
          if j % 2 = 0 then ⟨n + 2 * (τ ⟨j / 2, by omega⟩ : ℕ), by omega⟩
          else ⟨n + (2 * (τ ⟨j / 2, by omega⟩ : ℕ) + 1), by omega⟩
      left_inv := fun i => by
        by_cases h : (i : ℕ) < n
        · simp only [dif_pos h]
          have hlt : ((σ.symm ⟨i, h⟩ : Fin n) : ℕ) < n := (σ.symm ⟨i, h⟩).isLt
          simp only [dif_pos hlt]
          apply Fin.ext; dsimp
          simp [Equiv.apply_symm_apply]
        · simp only [dif_neg h]
          by_cases hmod : ((i : ℕ) - n) % 2 = 0
          · simp only [if_pos hmod]
            have hnot : ¬ n + 2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) < n := by omega
            have hm : (2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ)) % 2 = 0 := by omega
            simp only [dif_neg hnot, Nat.add_sub_cancel_left, if_pos hm]
            apply Fin.ext; dsimp
            have hf : (⟨2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) / 2, by omega⟩ : Fin l) =
                τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf, Equiv.apply_symm_apply]; dsimp; omega
          · simp only [if_neg hmod]
            have hnot : ¬ n + (2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) + 1) < n := by omega
            have hm : (2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) + 1) % 2 ≠ 0 := by omega
            simp only [dif_neg hnot, Nat.add_sub_cancel_left, if_neg hm]
            apply Fin.ext; dsimp
            have hf : (⟨(2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) + 1) / 2, by omega⟩ : Fin l) =
                τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf, Equiv.apply_symm_apply]; dsimp; omega
      right_inv := fun i => by
        by_cases h : (i : ℕ) < n
        · simp only [dif_pos h]
          have hlt : ((σ ⟨i, h⟩ : Fin n) : ℕ) < n := (σ ⟨i, h⟩).isLt
          simp only [dif_pos hlt]
          apply Fin.ext; dsimp
          simp [Equiv.symm_apply_apply]
        · simp only [dif_neg h]
          by_cases hmod : ((i : ℕ) - n) % 2 = 0
          · simp only [if_pos hmod]
            have hnot : ¬ n + 2 * (τ ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) < n := by omega
            have hm : (2 * (τ ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ)) % 2 = 0 := by omega
            simp only [dif_neg hnot, Nat.add_sub_cancel_left, if_pos hm]
            apply Fin.ext; dsimp
            have hf : (⟨2 * (τ ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) / 2, by omega⟩ : Fin l) =
                τ ⟨((i : ℕ) - n) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf, Equiv.symm_apply_apply]; dsimp; omega
          · simp only [if_neg hmod]
            have hnot : ¬ n + (2 * (τ ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) + 1) < n := by omega
            have hm : (2 * (τ ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) + 1) % 2 ≠ 0 := by omega
            simp only [dif_neg hnot, Nat.add_sub_cancel_left, if_neg hm]
            apply Fin.ext; dsimp
            have hf : (⟨(2 * (τ ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) + 1) / 2, by omega⟩ : Fin l) =
                τ ⟨((i : ℕ) - n) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hf, Equiv.symm_apply_apply]; dsimp; omega }
  have hrt : rootTuple (p.1 ∘ σ.symm) (p.2 ∘ τ.symm) = (rootTuple p.1 p.2) ∘ ρ := by
    ext i
    simp only [Function.comp_apply, ρ, Equiv.coe_fn_mk]
    by_cases h : (i : ℕ) < n
    · simp only [rootTuple, dif_pos h]
      have hlt : ((σ.symm ⟨i, h⟩ : Fin n) : ℕ) < n := (σ.symm ⟨i, h⟩).isLt
      simp only [dif_pos hlt]
      rfl
    · simp only [rootTuple, dif_neg h]
      by_cases hmod : ((i : ℕ) - n) % 2 = 0
      · simp only [if_pos hmod]
        have hnot : ¬ n + 2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) < n := by omega
        have hm : (2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ)) % 2 = 0 := by omega
        simp only [dif_neg hnot, Nat.add_sub_cancel_left, if_pos hm]
        exact congrArg p.2 (Fin.ext (by dsimp; omega))
      · simp only [if_neg hmod]
        have hnot : ¬ n + (2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) + 1) < n := by omega
        have hm : (2 * (τ.symm ⟨((i : ℕ) - n) / 2, by omega⟩ : ℕ) + 1) % 2 ≠ 0 := by omega
        simp only [dif_neg hnot, Nat.add_sub_cancel_left, if_neg hm]
        exact congrArg (starRingEnd ℂ ∘ p.2) (Fin.ext (by dsimp; omega))
  rw [hpoly, hrt, vandermondeAbs_comp_perm]

lemma exists_perm_strictMono {α : Type*} [LinearOrder α] {m : ℕ}
    {f : Fin m → α} (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin m), StrictMono (f ∘ σ) := by
  let S : Finset α := Finset.image f Finset.univ
  have hcard : S.card = m := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let emb : Fin m ↪o α := S.orderEmbOfFin hcard
  have hmem : ∀ i : Fin m, ∃ j : Fin m, f j = emb i := by
    intro i
    have hi : emb i ∈ S := Finset.orderEmbOfFin_mem S hcard i
    simpa [S] using hi
  choose g hg using hmem
  have hginj : Function.Injective g := fun i₁ i₂ h =>
    emb.injective (by rw [← hg i₁, ← hg i₂, h])
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  refine ⟨σ, ?_⟩
  have heq : f ∘ σ = emb := funext fun i => hg i
  rw [heq]
  exact emb.strictMono

lemma simpleDomain_eq_iUnion_chambers (n l : ℕ) :
    simpleDomain n l =
      ⋃ g : Equiv.Perm (Fin n) × Equiv.Perm (Fin l), permAction g.1 g.2 '' orderedChamber n l := by
  ext ⟨r, z⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨⟨_, hzim⟩, hrinj, hzinj⟩
    obtain ⟨σ, hσ⟩ := exists_perm_strictMono hrinj
    obtain ⟨τ, hτ⟩ := exists_perm_strictMono (toLexC_injective.comp hzinj)
    refine ⟨(σ, τ), (r ∘ σ, z ∘ τ), ⟨hσ, fun b => hzim (τ b), hτ⟩, ?_⟩
    rw [permAction_apply]
    ext a
    · simp [Function.comp_apply]
    · simp [Function.comp_apply]
  · rintro ⟨⟨σ, τ⟩, ⟨r₀, z₀⟩, ⟨hr₀, hzim₀, hz₀⟩, heq⟩
    rw [permAction_apply] at heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hz₀_inj : Function.Injective z₀ := fun b₁ b₂ h => hz₀.injective (by simp [h])
    refine ⟨⟨trivial, fun b => hzim₀ (τ.symm b)⟩, hr₀.injective.comp σ.symm.injective,
      hz₀_inj.comp τ.symm.injective⟩

lemma multiset_map_comp_perm {α : Type*} {m : ℕ} (f : Fin m → α) (π : Equiv.Perm (Fin m)) :
    Finset.univ.val.map (f ∘ π) = Finset.univ.val.map f := by
  have : Finset.univ.val.map (f ∘ π) = (Finset.univ.val.map π).map f := by
    rw [Multiset.map_map]
  rw [this]
  congr 1
  have hset : Finset.image π Finset.univ = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨π.symm x, Equiv.apply_symm_apply π x⟩
  have h1 := Finset.image_val_of_injOn (s := Finset.univ) (f := π)
    (fun a _ b _ h => π.injective h)
  rw [hset] at h1
  exact h1.symm

lemma pairwiseDisjoint_chambers (n l : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Equiv.Perm (Fin n) × Equiv.Perm (Fin l)))
      (fun g => permAction g.1 g.2 '' orderedChamber n l) := by
  intro g₁ _ g₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro p ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
  rw [permAction_apply, permAction_apply] at heq
  rcases Prod.mk.inj heq with ⟨hr, hz⟩
  have hr_mult : Finset.univ.val.map p₁.1 = Finset.univ.val.map p₂.1 := by
    rw [← multiset_map_comp_perm p₁.1 g₁.1.symm, ← multiset_map_comp_perm p₂.1 g₂.1.symm, hr]
  have hr_eq : p₁.1 = p₂.1 := strictMono_eq_of_map_eq hp₁.1 hp₂.1 hr_mult
  have hσ_eq : g₁.1 = g₂.1 := by
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro a
    apply hp₁.1.injective
    have := congrFun hr.symm a
    simpa [hr_eq] using this
  have hz_mult : Finset.univ.val.map (fun b => toLexC (p₁.2 b)) =
      Finset.univ.val.map (fun b => toLexC (p₂.2 b)) := by
    have hcomp1 : (fun b => toLexC (p₁.2 b)) ∘ g₁.2.symm = (fun b => toLexC (p₂.2 b)) ∘ g₂.2.symm := by
      ext b; exact congrArg toLexC (congrFun hz.symm b)
    rw [← multiset_map_comp_perm (fun b => toLexC (p₁.2 b)) g₁.2.symm,
      ← multiset_map_comp_perm (fun b => toLexC (p₂.2 b)) g₂.2.symm, hcomp1]
  have hz_eq := strictMono_eq_of_map_eq hp₁.2.2 hp₂.2.2 hz_mult
  have hτ_eq : g₁.2 = g₂.2 := by
    apply Equiv.symm_bijective.injective
    apply Equiv.ext
    intro b
    apply hp₁.2.2.injective
    have := congrArg toLexC (congrFun hz.symm b)
    have h2 := congrFun hz_eq (g₂.2.symm b)
    simpa [Function.comp_apply, h2] using this
  exact hne (Prod.ext hσ_eq hτ_eq)

lemma lintegral_rootDomain_eq_factorial_mul_chamber (n l : ℕ) :
    ∫⁻ p in rootDomain n l, ENNReal.ofReal (rootDensity p) =
      ((Nat.factorial n : ℝ≥0∞) * (Nat.factorial l : ℝ≥0∞)) *
        ∫⁻ p in orderedChamber n l, ENNReal.ofReal (rootDensity p) := by
  have hae : (simpleDomain n l : Set _) =ᵐ[volume] rootDomain n l := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have : simpleDomain n l \ rootDomain n l = ∅ := Set.sdiff_eq_empty.mpr (fun _ h => h.1)
      rw [this, measure_empty]
    · exact volume_rootDomain_diff_simpleDomain n l
  rw [← Measure.restrict_congr_set hae, simpleDomain_eq_iUnion_chambers]
  rw [lintegral_iUnion]
  · have hterm : ∀ g : Equiv.Perm (Fin n) × Equiv.Perm (Fin l),
        ∫⁻ p in permAction g.1 g.2 '' orderedChamber n l, ENNReal.ofReal (rootDensity p) =
          ∫⁻ p in orderedChamber n l, ENNReal.ofReal (rootDensity p) := by
      intro g
      have hmp := volume_preserving_permAction g.1 g.2
      have himg : permAction g.1 g.2 '' orderedChamber n l =
          (permAction g.1 g.2).symm ⁻¹' orderedChamber n l :=
        (permAction g.1 g.2).toEquiv.image_eq_preimage_symm _
      rw [himg]
      have hch := hmp.symm.setLIntegral_comp_preimage_emb
        (permAction g.1 g.2).symm.measurableEmbedding
        (fun p => ENNReal.ofReal (rootDensity (permAction g.1 g.2 p))) (orderedChamber n l)
      have hcongr1 : ∫⁻ p in (permAction g.1 g.2).symm ⁻¹' orderedChamber n l,
            ENNReal.ofReal (rootDensity p) =
          ∫⁻ p in (permAction g.1 g.2).symm ⁻¹' orderedChamber n l,
            ENNReal.ofReal (rootDensity (permAction g.1 g.2 ((permAction g.1 g.2).symm p))) := by
        refine setLIntegral_congr_fun
          ((permAction g.1 g.2).symm.measurable (measurableSet_orderedChamber n l)) fun p _ => ?_
        simp
      rw [hcongr1, hch]
      refine setLIntegral_congr_fun (measurableSet_orderedChamber n l) fun p _ => ?_
      rw [rootDensity_permAction]
    simp_rw [hterm]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  · intro g
    exact (permAction g.1 g.2).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_orderedChamber n l)
  · intro g₁ g₂ hne
    exact pairwiseDisjoint_chambers n l (Set.mem_univ g₁) (Set.mem_univ g₂) hne

/-! ### Section 6: Assembly, integrability, positivity, and main theorem -/

lemma continuous_rootDensity (n l : ℕ) : Continuous (rootDensity (n := n) (l := l)) := by
  have hrt_cont : ∀ i : Fin (n + 2 * l),
      Continuous (fun p : (Fin n → ℝ) × (Fin l → ℂ) => rootTuple p.1 p.2 i) := by
    intro i
    by_cases h : (i : ℕ) < n
    · have : (fun p : (Fin n → ℝ) × (Fin l → ℂ) => rootTuple p.1 p.2 i) =
          fun p => ((p.1 ⟨i, h⟩ : ℝ) : ℂ) := by ext p; simp [rootTuple, dif_pos h]
      rw [this]
      exact Complex.continuous_ofReal.comp ((continuous_apply _).comp continuous_fst)
    · by_cases hmod : ((i : ℕ) - n) % 2 = 0
      · have : (fun p : (Fin n → ℝ) × (Fin l → ℂ) => rootTuple p.1 p.2 i) =
            fun p => p.2 ⟨((i : ℕ) - n) / 2, by omega⟩ := by
          ext p; simp [rootTuple, dif_neg h, hmod]
        rw [this]
        exact (continuous_apply _).comp continuous_snd
      · have : (fun p : (Fin n → ℝ) × (Fin l → ℂ) => rootTuple p.1 p.2 i) =
            fun p => starRingEnd ℂ (p.2 ⟨((i : ℕ) - n) / 2, by omega⟩) := by
          ext p; simp [rootTuple, dif_neg h, hmod]
        rw [this]
        exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd)
  have hv_cont : Continuous (fun p : (Fin n → ℝ) × (Fin l → ℂ) =>
      vandermondeAbs (rootTuple p.1 p.2)) := by
    simp only [vandermondeAbs]
    refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
    exact ((hrt_cont j).sub (hrt_cont i)).norm
  have hcoeff_cont : ∀ i : Fin (n + 2 * l + 1),
      Continuous (fun p : (Fin n → ℝ) × (Fin l → ℂ) =>
        (monicPolyFromRoots p.1 p.2).coeff (i : ℕ)) := by
    intro i
    by_cases hi : (i : ℕ) < n + 2 * l
    · have heq : (fun p : (Fin n → ℝ) × (Fin l → ℂ) =>
          (monicPolyFromRoots p.1 p.2).coeff (i : ℕ)) =
          fun p => vietaMap n l (paramEquiv n l p) ⟨(i : ℕ), hi⟩ := by
        ext p; simp [vietaMap]
      rw [heq]
      have hpe_cont : Continuous (paramEquiv n l) := by
        refine continuous_pi fun k => ?_
        by_cases hk : (k : ℕ) < n
        · have : (fun p : (Fin n → ℝ) × (Fin l → ℂ) => paramEquiv n l p k) =
              fun p => p.1 ⟨k, hk⟩ := by ext p; simp [paramEquiv, dif_pos hk]
          rw [this]; exact (continuous_apply _).comp continuous_fst
        · by_cases hmod : ((k : ℕ) - n) % 2 = 0
          · have : (fun p : (Fin n → ℝ) × (Fin l → ℂ) => paramEquiv n l p k) =
                fun p => (p.2 ⟨((k : ℕ) - n) / 2, by omega⟩).re := by
              ext p; simp [paramEquiv, dif_neg hk, hmod]
            rw [this]; exact Complex.continuous_re.comp ((continuous_apply _).comp continuous_snd)
          · have : (fun p : (Fin n → ℝ) × (Fin l → ℂ) => paramEquiv n l p k) =
                fun p => (p.2 ⟨((k : ℕ) - n) / 2, by omega⟩).im := by
              ext p; simp [paramEquiv, dif_neg hk, hmod]
            rw [this]; exact Complex.continuous_im.comp ((continuous_apply _).comp continuous_snd)
      exact ((continuous_apply _).comp (differentiable_vietaMap n l).continuous).comp hpe_cont
    · have hi_eq : (i : ℕ) = n + 2 * l := by omega
      have heq : (fun p : (Fin n → ℝ) × (Fin l → ℂ) =>
          (monicPolyFromRoots p.1 p.2).coeff (i : ℕ)) = fun _ => 1 := by
        ext p
        rw [hi_eq, ← monicPolyFromRoots_natDegree p.1 p.2]
        exact (monicPolyFromRoots_monic p.1 p.2).leadingCoeff
      rw [heq]; exact continuous_const
  have hden_cont : Continuous (fun p : (Fin n → ℝ) × (Fin l → ℂ) =>
      (Real.sqrt (∑ i : Fin (n + 2 * l + 1),
        ((monicPolyFromRoots p.1 p.2).coeff (i : ℕ)) ^ 2)) ^ (n + 2 * l + 1)) :=
    ((continuous_finsetSum _ fun i _ => (hcoeff_cont i).pow 2).sqrt).pow _
  refine hv_cont.div hden_cont fun p => ?_
  apply pow_ne_zero
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  refine lt_of_lt_of_le zero_lt_one ?_
  have hlast : ((monicPolyFromRoots p.1 p.2).coeff (n + 2 * l)) ^ 2 = 1 := by
    have hc : (monicPolyFromRoots p.1 p.2).coeff (n + 2 * l) = 1 := by
      rw [← monicPolyFromRoots_natDegree p.1 p.2]
      exact (monicPolyFromRoots_monic p.1 p.2).leadingCoeff
    rw [hc, one_pow]
  rw [← hlast]
  have hle := Finset.single_le_sum
    (f := fun i : Fin (n + 2 * l + 1) => ((monicPolyFromRoots p.1 p.2).coeff (i : ℕ)) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ (Fin.last (n + 2 * l)))
  simpa [Fin.last] using hle

lemma vandermondeAbs_nonneg {m : ℕ} (w : Fin m → ℂ) : 0 ≤ vandermondeAbs w := by
  unfold vandermondeAbs
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg _

lemma rootDensity_nonneg {n l : ℕ} (p : (Fin n → ℝ) × (Fin l → ℂ)) : 0 ≤ rootDensity p := by
  unfold rootDensity vandermondeAbs
  apply div_nonneg
  · exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => norm_nonneg _
  · exact pow_nonneg (Real.sqrt_nonneg _) _

lemma uniformSphereMeasure_eq_lintegral (n l : ℕ) :
    uniformSphereMeasure (n + 2 * l) {x | realRootCount (n + 2 * l) x = n} =
      ENNReal.ofReal
        ((2 : ℝ) ^ l * Real.Gamma (((n + 2 * l + 1 : ℕ) : ℝ) / 2) /
          ((Nat.factorial n : ℝ) * (Nat.factorial l : ℝ) *
            Real.pi ^ (((n + 2 * l + 1 : ℕ) : ℝ) / 2))) *
      ∫⁻ p in rootDomain n l, ENNReal.ofReal (rootDensity p) := by
  let d : ℕ := n + 2 * l
  let U : Set (Fin d → ℝ) := (paramEquiv n l) '' orderedChamber n l
  have hU_meas : MeasurableSet U :=
    (paramEquiv n l).measurableEmbedding.measurableSet_image.mpr (measurableSet_orderedChamber n l)
  have hvieta_inj : Set.InjOn (vietaMap n l) U := by
    rintro θ₁ ⟨p₁, hp₁, rfl⟩ θ₂ ⟨p₂, hp₂, rfl⟩ heq
    have hpoly : monicPolyFromRoots p₁.1 p₁.2 = monicPolyFromRoots p₂.1 p₂.2 := by
      rw [eq_monicPolyOfCoeffs (monicPolyFromRoots p₁.1 p₁.2)
            (monicPolyFromRoots_monic _ _) (monicPolyFromRoots_natDegree _ _),
          eq_monicPolyOfCoeffs (monicPolyFromRoots p₂.1 p₂.2)
            (monicPolyFromRoots_monic _ _) (monicPolyFromRoots_natDegree _ _)]
      congr 1
      ext i
      have := congrFun heq i
      simpa [vietaMap] using this
    exact congrArg (paramEquiv n l) (injOn_monicPolyFromRoots n l hp₁ hp₂ hpoly)
  let M : Set (Fin d → ℝ) := vietaMap n l '' U
  have hM_meas : MeasurableSet M :=
    measurable_image_of_fderivWithin hU_meas
      (fun θ _ => (differentiable_vietaMap n l θ).hasFDerivAt.hasFDerivWithinAt) hvieta_inj
  -- Sandwich: sphereCone M ⊆ {x | realRootCount d x = n} ⊆ sphereCone M ∪ degenSphere d
  have hsub1 : sphereCone M ⊆ {x | realRootCount d x = n} := by
    rintro x ⟨hxd, ⟨θ, ⟨p, hp, rfl⟩, hc⟩⟩
    change (polyOfSphere x).roots.card = n
    have hpoly : polyOfSphere x = C (x.1 (Fin.last d)) * monicPolyFromRoots p.1 p.2 := by
      have h1 : polyOfSphere x = polyOfVec (fun i => x.1 i) := rfl
      rw [h1, polyOfVec_eq_C_mul_monic _ hxd]
      congr 1
      rw [← hc]
      have heq := eq_monicPolyOfCoeffs (monicPolyFromRoots p.1 p.2)
        (monicPolyFromRoots_monic _ _) (monicPolyFromRoots_natDegree _ _)
      rw [heq]
      congr 1; ext i; simp [vietaMap]
    rw [hpoly, Polynomial.roots_C_mul _ hxd, monicPolyFromRoots_roots p.1 p.2 hp.2.1]
    simp
  have hsub2 : {x | realRootCount d x = n} ⊆ sphereCone M ∪ degenSphere d := by
    intro x hx
    by_cases hdeg : x ∈ degenSphere d
    · exact Or.inr hdeg
    · left
      have hxd : x.1 (Fin.last d) ≠ 0 := fun h0 => hdeg (Or.inl h0)
      let c : Fin d → ℝ := fun i => x.1 i.castSucc / x.1 (Fin.last d)
      let P : ℝ[X] := monicPolyOfCoeffs c
      have hpoly : polyOfSphere x = C (x.1 (Fin.last d)) * P :=
        polyOfVec_eq_C_mul_monic (fun i => x.1 i) hxd
      have hProots : P.roots.card = n := by
        have hcnt : (polyOfSphere x).roots.card = n := hx
        rwa [hpoly, Polynomial.roots_C_mul _ hxd] at hcnt
      have hsimple : ∀ w : ℂ, Polynomial.aeval w P = 0 → Polynomial.aeval w P.derivative ≠ 0 := by
        intro w hw0 hw'0
        by_cases hd2 : 2 ≤ d
        · have hx0 : Polynomial.aeval w (polyOfVec (fun i => x.1 i)) = 0 := by
            change Polynomial.aeval w (polyOfSphere x) = 0
            rw [hpoly, map_mul, hw0, mul_zero]
          have hx'0 : Polynomial.aeval w (polyOfVec (fun i => x.1 i)).derivative = 0 := by
            change Polynomial.aeval w (polyOfSphere x).derivative = 0
            rw [hpoly, Polynomial.derivative_C_mul, map_mul, hw'0, mul_zero]
          exact hdeg (Or.inr ⟨hd2, discPoly_eq_zero_of_repeated_root hd2 _ w hx0 hx'0⟩)
        · have hd01 : d = 0 ∨ d = 1 := by omega
          rcases hd01 with hd0 | hd1
          · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero
              (monicPolyOfCoeffs_monic c) (by rw [monicPolyOfCoeffs_natDegree, hd0])
            rw [hP1, map_one] at hw0; exact one_ne_zero hw0
          · have hP_deg1 : P = X + C (P.coeff 0) := by
              ext k
              simp only [coeff_add, coeff_X, coeff_C]
              by_cases hk0 : k = 0
              · subst hk0; simp
              · by_cases hk1 : k = 1
                · subst hk1
                  have : P.coeff 1 = P.leadingCoeff := by
                    rw [Polynomial.leadingCoeff, monicPolyOfCoeffs_natDegree, hd1]
                  rw [this, (monicPolyOfCoeffs_monic c).leadingCoeff]
                  simp
                · have hgt : P.natDegree < k := by rw [monicPolyOfCoeffs_natDegree]; omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                  simp [hk0, Ne.symm hk1]
            have hP' : P.derivative = 1 := by
              rw [hP_deg1, Polynomial.derivative_add, Polynomial.derivative_X,
                Polynomial.derivative_C, add_zero]
            rw [hP', map_one] at hw'0; exact one_ne_zero hw'0
      obtain ⟨p, hp, hPfac⟩ := exists_in_orderedChamber_of_simple P
        (monicPolyOfCoeffs_monic c) (monicPolyOfCoeffs_natDegree c) hProots hsimple
      refine ⟨hxd, paramEquiv n l p, ⟨p, hp, rfl⟩, ?_⟩
      ext i
      have hilt : (i : ℕ) < d := i.isLt
      simp only [vietaMap, MeasurableEquiv.symm_apply_apply, hPfac, P, monicPolyOfCoeffs_coeff,
        dif_pos hilt]
      rfl
  have hmeas_eq : uniformSphereMeasure d {x | realRootCount d x = n} =
      uniformSphereMeasure d (sphereCone M) := by
    apply le_antisymm
    · calc uniformSphereMeasure d {x | realRootCount d x = n}
          ≤ uniformSphereMeasure d (sphereCone M ∪ degenSphere d) := measure_mono hsub2
        _ ≤ uniformSphereMeasure d (sphereCone M) + uniformSphereMeasure d (degenSphere d) :=
            measure_union_le _ _
        _ = uniformSphereMeasure d (sphereCone M) := by rw [uniformSphereMeasure_degenSphere, add_zero]
    · exact measure_mono hsub1
  rw [hmeas_eq, uniformSphereMeasure_sphereCone hM_meas]
  -- Apply change of variables for vietaMap on U
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU_meas
    (fun θ _ => (differentiable_vietaMap n l θ).hasFDerivAt.hasFDerivWithinAt) hvieta_inj]
  -- Pull back from U = paramEquiv '' orderedChamber to orderedChamber
  have hU_pre : U = (paramEquiv n l).symm ⁻¹' orderedChamber n l :=
    (paramEquiv n l).toEquiv.image_eq_preimage_symm _
  have hpull : ∫⁻ θ in U,
        ENNReal.ofReal |(fderiv ℝ (vietaMap n l) θ).det| *
          ENNReal.ofReal ((Real.sqrt (1 + ∑ i : Fin d, (vietaMap n l θ i) ^ 2)) ^ (d + 1))⁻¹ =
      ∫⁻ p in orderedChamber n l,
        ENNReal.ofReal |(fderiv ℝ (vietaMap n l) (paramEquiv n l p)).det| *
          ENNReal.ofReal ((Real.sqrt (1 + ∑ i : Fin d, (vietaMap n l (paramEquiv n l p) i) ^ 2)) ^ (d + 1))⁻¹ := by
    rw [hU_pre]
    have hch := (volume_preserving_paramEquiv n l).symm.setLIntegral_comp_preimage_emb
      (paramEquiv n l).symm.measurableEmbedding
      (fun p => ENNReal.ofReal |(fderiv ℝ (vietaMap n l) (paramEquiv n l p)).det| *
        ENNReal.ofReal ((Real.sqrt (1 + ∑ i : Fin d, (vietaMap n l (paramEquiv n l p) i) ^ 2)) ^ (d + 1))⁻¹)
      (orderedChamber n l)
    rw [← hch]
    refine setLIntegral_congr_fun
      ((paramEquiv n l).symm.measurable (measurableSet_orderedChamber n l)) fun θ _ => ?_
    simp
  rw [hpull]
  -- Simplify integrand on orderedChamber n l
  have hintegrand : ∀ p ∈ orderedChamber n l,
      ENNReal.ofReal |(fderiv ℝ (vietaMap n l) (paramEquiv n l p)).det| *
        ENNReal.ofReal ((Real.sqrt (1 + ∑ i : Fin d, (vietaMap n l (paramEquiv n l p) i) ^ 2)) ^ (d + 1))⁻¹ =
      ENNReal.ofReal ((2 : ℝ) ^ l) * ENNReal.ofReal (rootDensity p) := by
    intro p hp
    have hinj : Function.Injective (rootTuple ((paramEquiv n l).symm (paramEquiv n l p)).1
        ((paramEquiv n l).symm (paramEquiv n l p)).2) := by
      simpa using rootTuple_injective_of_mem_chamber hp
    have hdet := abs_det_fderiv_vietaMap hinj
    simp only [MeasurableEquiv.symm_apply_apply] at hdet
    rw [hdet]
    have hsum_eq : 1 + ∑ i : Fin d, (vietaMap n l (paramEquiv n l p) i) ^ 2 =
        ∑ i : Fin (d + 1), ((monicPolyFromRoots p.1 p.2).coeff (i : ℕ)) ^ 2 := by
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp [vietaMap]
      · have hlast : (monicPolyFromRoots p.1 p.2).coeff (n + 2 * l) = 1 := by
          rw [← monicPolyFromRoots_natDegree p.1 p.2]
          exact (monicPolyFromRoots_monic p.1 p.2).leadingCoeff
        simp [Fin.last, d, hlast]
    rw [hsum_eq,
      ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (vandermondeAbs_nonneg _)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [rootDensity, div_eq_mul_inv]
    ring
  rw [setLIntegral_congr_fun (measurableSet_orderedChamber n l) hintegrand]
  rw [lintegral_const_mul _ ((continuous_rootDensity n l).measurable.ennreal_ofReal)]
  -- Express chamber integral via rootDomain integral divided by n! * l!
  have hsym := lintegral_rootDomain_eq_factorial_mul_chamber n l
  have hfac_ne0 : ((Nat.factorial n : ℝ≥0∞) * (Nat.factorial l : ℝ≥0∞)) ≠ 0 := by
    apply mul_ne_zero <;> exact_mod_cast (Nat.factorial_pos _).ne'
  have hfac_ne_top : ((Nat.factorial n : ℝ≥0∞) * (Nat.factorial l : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hchamber : ∫⁻ p in orderedChamber n l, ENNReal.ofReal (rootDensity p) =
      ((Nat.factorial n : ℝ≥0∞) * (Nat.factorial l : ℝ≥0∞))⁻¹ *
        ∫⁻ p in rootDomain n l, ENNReal.ofReal (rootDensity p) := by
    rw [hsym, ← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 hfac_ne_top, one_mul]
  rw [hchamber, ← mul_assoc, ← mul_assoc]
  congr 1
  -- Match the real constant inside ENNReal.ofReal
  have hfac_ofReal : ((Nat.factorial n : ℝ≥0∞) * (Nat.factorial l : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (((Nat.factorial n : ℝ) * (Nat.factorial l : ℝ))⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [hfac_ofReal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma uniformSphereMeasure_eq_integral (n l : ℕ) :
    uniformSphereMeasure (n + 2 * l) {x | realRootCount (n + 2 * l) x = n} =
      ENNReal.ofReal
        ((2 : ℝ) ^ l * Real.Gamma (((n + 2 * l + 1 : ℕ) : ℝ) / 2) /
          ((Nat.factorial n : ℝ) * (Nat.factorial l : ℝ) *
            Real.pi ^ (((n + 2 * l + 1 : ℕ) : ℝ) / 2)) *
        ∫ p in rootDomain n l, rootDensity p) := by
  rw [uniformSphereMeasure_eq_lintegral n l]
  set C : ℝ := (2 : ℝ) ^ l * Real.Gamma (((n + 2 * l + 1 : ℕ) : ℝ) / 2) /
    ((Nat.factorial n : ℝ) * (Nat.factorial l : ℝ) *
      Real.pi ^ (((n + 2 * l + 1 : ℕ) : ℝ) / 2))
  have hC_pos : 0 < C := by
    have hgamma : 0 < Real.Gamma (((n + 2 * l + 1 : ℕ) : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpi : 0 < Real.pi ^ (((n + 2 * l + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_pos_of_pos Real.pi_pos _
    have hfn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hfl : (0 : ℝ) < (Nat.factorial l : ℝ) := by exact_mod_cast Nat.factorial_pos l
    positivity
  have hlt_top : ∫⁻ p in rootDomain n l, ENNReal.ofReal (rootDensity p) < ⊤ := by
    have hle1 : uniformSphereMeasure (n + 2 * l) {x | realRootCount (n + 2 * l) x = n} ≤ 1 := by
      calc uniformSphereMeasure (n + 2 * l) {x | realRootCount (n + 2 * l) x = n}
          ≤ uniformSphereMeasure (n + 2 * l) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by
            rw [uniformSphereMeasure, Measure.smul_apply, smul_eq_mul,
              ENNReal.inv_mul_cancel]
            · rw [Measure.toSphere_apply_univ]
              refine mul_ne_zero (by simp) ?_
              exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr zero_lt_one)
            · exact measure_ne_top _ _
    rw [uniformSphereMeasure_eq_lintegral n l] at hle1
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hCne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
    change ENNReal.ofReal C * ∫⁻ p in rootDomain n l, ENNReal.ofReal (rootDensity p) ≤ 1 at hle1
    rw [htop, ENNReal.mul_top hCne] at hle1
    exact absurd hle1 (by simp)
  have hint : IntegrableOn (rootDensity (n := n) (l := l)) (rootDomain n l) volume := by
    refine ⟨(continuous_rootDensity n l).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    convert hlt_top using 1
    refine setLIntegral_congr_fun (isOpen_rootDomain n l).measurableSet fun p _ => ?_
    rw [Real.enorm_eq_ofReal (rootDensity_nonneg p)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun p => rootDensity_nonneg p),
    ← ENNReal.ofReal_mul hC_pos.le]

lemma uniformSphereMeasure_pos_of_valid (n l : ℕ) :
    0 < uniformSphereMeasure (n + 2 * l) {x | realRootCount (n + 2 * l) x = n} := by
  rw [uniformSphereMeasure_eq_lintegral n l]
  apply ENNReal.mul_pos
  · apply (ENNReal.ofReal_pos.mpr ?_).ne'
    have hgamma : 0 < Real.Gamma (((n + 2 * l + 1 : ℕ) : ℝ) / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hpi : 0 < Real.pi ^ (((n + 2 * l + 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_pos_of_pos Real.pi_pos _
    have hfn : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hfl : (0 : ℝ) < (Nat.factorial l : ℝ) := by exact_mod_cast Nat.factorial_pos l
    positivity
  · let p₀ : (Fin n → ℝ) × (Fin l → ℂ) :=
      (fun a => (a : ℝ), fun b => ⟨(b : ℝ), 1⟩)
    have hp₀_mem : p₀ ∈ orderedChamber n l := by
      refine ⟨?_, fun b => by simp [p₀], ?_⟩
      · intro a₁ a₂ h; simp only [p₀]; exact_mod_cast h
      · intro b₁ b₂ h
        simp only [toLexC, p₀, Prod.Lex.lt_iff, ofLex_toLex]
        left; exact_mod_cast h
    have hp₀_dom : p₀ ∈ rootDomain n l := ⟨trivial, hp₀_mem.2.1⟩
    have hp₀_pos : 0 < rootDensity p₀ := by
      unfold rootDensity
      apply div_pos
      · rw [← norm_det_vandermonde]
        exact norm_pos_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr
          (rootTuple_injective_of_mem_chamber hp₀_mem))
      · apply pow_pos; apply Real.sqrt_pos.mpr
        refine lt_of_lt_of_le zero_lt_one ?_
        have hlast : ((monicPolyFromRoots p₀.1 p₀.2).coeff (n + 2 * l)) ^ 2 = 1 := by
          have hc : (monicPolyFromRoots p₀.1 p₀.2).coeff (n + 2 * l) = 1 := by
            rw [← monicPolyFromRoots_natDegree p₀.1 p₀.2]
            exact (monicPolyFromRoots_monic p₀.1 p₀.2).leadingCoeff
          rw [hc, one_pow]
        rw [← hlast]
        have hle := Finset.single_le_sum
          (f := fun i : Fin (n + 2 * l + 1) => ((monicPolyFromRoots p₀.1 p₀.2).coeff (i : ℕ)) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ (Fin.last (n + 2 * l)))
        simpa [Fin.last] using hle
    let U : Set ((Fin n → ℝ) × (Fin l → ℂ)) :=
      rootDomain n l ∩ {p | rootDensity p₀ / 2 < rootDensity p}
    have hU_open : IsOpen U :=
      (isOpen_rootDomain n l).inter (isOpen_lt continuous_const (continuous_rootDensity n l))
    have hU_nonempty : U.Nonempty := ⟨p₀, hp₀_dom, by change rootDensity p₀ / 2 < rootDensity p₀; linarith⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_nonempty
    have hconst_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (rootDensity p₀ / 2) :=
      ENNReal.ofReal_pos.mpr (by linarith)
    refine ne_of_gt ?_
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (rootDensity p₀ / 2) * volume U :=
          ENNReal.mul_pos hconst_pos.ne' hU_pos.ne'
      _ = ∫⁻ _ in U, ENNReal.ofReal (rootDensity p₀ / 2) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ p in U, ENNReal.ofReal (rootDensity p) :=
          setLIntegral_mono_ae ((continuous_rootDensity n l).measurable.ennreal_ofReal).aemeasurable
            (Filter.Eventually.of_forall fun p hp => ENNReal.ofReal_le_ofReal hp.2.le)
      _ ≤ ∫⁻ p in rootDomain n l, ENNReal.ofReal (rootDensity p) :=
          lintegral_mono_set Set.inter_subset_left

lemma main_proved :
    (∀ n l : ℕ,
      uniformSphereMeasure (n + 2 * l) {x | realRootCount (n + 2 * l) x = n} =
        ENNReal.ofReal
          ((2 : ℝ) ^ l * Real.Gamma (((n + 2 * l + 1 : ℕ) : ℝ) / 2) /
            ((Nat.factorial n : ℝ) * (Nat.factorial l : ℝ) *
              Real.pi ^ (((n + 2 * l + 1 : ℕ) : ℝ) / 2)) *
          ∫ p in (Set.univ : Set (Fin n → ℝ)) ×ˢ {z : Fin l → ℂ | ∀ j, 0 < (z j).im},
            rootDensity p)) ∧
    (∀ d n : ℕ, ¬ (n ≤ d ∧ n % 2 = d % 2) →
      uniformSphereMeasure d {x | realRootCount d x = n} = 0) ∧
    (∀ d n : ℕ,
      0 < uniformSphereMeasure d {x | realRootCount d x = n} ↔ n ≤ d ∧ n % 2 = d % 2) := by
  refine ⟨fun n l => uniformSphereMeasure_eq_integral n l,
    fun d n h => uniformSphereMeasure_eq_zero_of_not_valid d n h,
    fun d n => ?_⟩
  constructor
  · intro hpos
    by_contra hnot
    rw [uniformSphereMeasure_eq_zero_of_not_valid d n hnot] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨hle, hmod⟩
    have hd : d = n + 2 * ((d - n) / 2) := by omega
    rw [hd]
    exact uniformSphereMeasure_pos_of_valid n ((d - n) / 2)

end OMA.P_mo_447962

theorem OMA.solution : type_of% @OMA.S_mo_447962.main := by
  exact OMA.P_mo_447962.main_proved
