import OMAStatements.S_mo_155482

/-!
# Proof of MathOverflow 155482: Big and small resolutions of singularities of a 4-fold

We prove `OMA.S_mo_155482.main` in six modular sections:
1. Exact kernel `(x w - y z)` and image `B` of the balanced substitution
   `k[[x, y, z, w, t]] -> k[[a, b, c, d, t]]`.
2. `UniqueFactorizationMonoid (MvPowerSeries (Fin n) k)` for every field `k` and every `n : ℕ`,
   via adic completeness of `MvPowerSeries`, Nagata shears, and Mathlib Weierstrass preparation.
3. Weight-homogeneity of prime factors of balanced power series (valid in every characteristic)
   and existence of homogeneous GCDs in `k[[a, b, c, d, t]]`.
4. Exact classification of reflexive hulls `I** = g_0 * A_{-m}` and finite generation of the
   weight modules `A_w` over `B`.
5. Projective factorization (`projective_factorization`): canonical two-chart equivalence,
   inclusions into all four big-blowup charts `R_x, R_y, R_z, R_w`, overlap compatibility,
   direct Zariski-local chart inclusions, and uniqueness over `Spec B`.
6. Direct geometric bidegree base-point-freeness on the exceptional quadric `Q = P^1 x P^1`.
-/

namespace OMAProof_mo_155482

open OMA.S_mo_155482
open scoped Classical Polynomial

/-! ### Section 1: Kernel and image of the balanced substitution -/

section BalancedSubstitution

/-- Target exponent `(e_x + e_y, e_z + e_w, e_x + e_z, e_y + e_w, e_t)` under
`x |-> a c, y |-> a d, z |-> b c, w |-> b d, t |-> t`. -/
noncomputable def targetExp (d : Fin 5 →₀ ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d 0 + d 1, d 2 + d 3, d 0 + d 2, d 1 + d 3, d 4]

private lemma targetExp_apply_0 (d : Fin 5 →₀ ℕ) : targetExp d 0 = d 0 + d 1 := rfl
private lemma targetExp_apply_1 (d : Fin 5 →₀ ℕ) : targetExp d 1 = d 2 + d 3 := rfl
private lemma targetExp_apply_2 (d : Fin 5 →₀ ℕ) : targetExp d 2 = d 0 + d 2 := rfl
private lemma targetExp_apply_3 (d : Fin 5 →₀ ℕ) : targetExp d 3 = d 1 + d 3 := rfl
private lemma targetExp_apply_4 (d : Fin 5 →₀ ℕ) : targetExp d 4 = d 4 := rfl

private lemma monomialWeight_targetExp (d : Fin 5 →₀ ℕ) : monomialWeight (targetExp d) = 0 := by
  unfold monomialWeight
  simp only [targetExp_apply_0, targetExp_apply_1, targetExp_apply_2, targetExp_apply_3]
  omega

/-- Fiber exponent `m(e, r) = (r, e_a - r, e_c - r, r + e_d - e_a, e_t)` over a balanced
exponent `e`. -/
noncomputable def fiberExp (e : Fin 5 →₀ ℕ) (r : ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![r, e 0 - r, e 2 - r, r + e 3 - e 0, e 4]

private lemma fiberExp_apply_0 (e : Fin 5 →₀ ℕ) (r : ℕ) : fiberExp e r 0 = r := rfl
private lemma fiberExp_apply_1 (e : Fin 5 →₀ ℕ) (r : ℕ) : fiberExp e r 1 = e 0 - r := rfl
private lemma fiberExp_apply_2 (e : Fin 5 →₀ ℕ) (r : ℕ) : fiberExp e r 2 = e 2 - r := rfl
private lemma fiberExp_apply_3 (e : Fin 5 →₀ ℕ) (r : ℕ) : fiberExp e r 3 = r + e 3 - e 0 := rfl
private lemma fiberExp_apply_4 (e : Fin 5 →₀ ℕ) (r : ℕ) : fiberExp e r 4 = e 4 := rfl

private lemma targetExp_fiberExp {e : Fin 5 →₀ ℕ} (he : monomialWeight e = 0) {r : ℕ}
    (hr1 : e 0 - e 3 ≤ r) (hr2 : r ≤ min (e 0) (e 2)) :
    targetExp (fiberExp e r) = e := by
  unfold monomialWeight at he
  ext i
  fin_cases i <;> simp [targetExp, fiberExp] <;> omega

private lemma fiberExp_targetExp (d : Fin 5 →₀ ℕ) :
    fiberExp (targetExp d) (d 0) = d := by
  ext i
  fin_cases i <;> simp [targetExp, fiberExp] <;> omega

private lemma mem_Icc_of_targetExp_eq {d e : Fin 5 →₀ ℕ} (h : targetExp d = e) :
    d 0 ∈ Finset.Icc (e 0 - e 3) (min (e 0) (e 2)) := by
  subst h
  rw [Finset.mem_Icc]
  simp only [targetExp_apply_0, targetExp_apply_2, targetExp_apply_3]
  omega

private lemma substTuple_finsuppProd {k : Type*} [CommRing k] (d : Fin 5 →₀ ℕ) :
    (d.prod fun s n => (substTuple k s) ^ n) = MvPowerSeries.monomial (targetExp d) (1 : k) := by
  have hprod : (d.prod fun s n => (substTuple k s) ^ n) =
      ∏ s : Fin 5, (substTuple k s) ^ (d s) := by
    rw [Finsupp.prod]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro s _ hs
    rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
  rw [hprod, Fin.prod_univ_five]
  simp only [substTuple, mul_pow, MvPowerSeries.X_pow_eq,
    MvPowerSeries.monomial_mul_monomial, mul_one]
  refine congr_arg (fun e => MvPowerSeries.monomial e (1 : k)) ?_
  ext i
  fin_cases i <;> simp [targetExp] <;> omega

private lemma hasSubst_substTuple (k : Type*) [CommRing k] :
    MvPowerSeries.HasSubst (substTuple k) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    fin_cases i <;> simp [substTuple, map_mul, MvPowerSeries.constantCoeff_X]

private lemma coeff_substHom_of_weight_ne_zero {k : Type*} [CommRing k]
    (f : AmbientSeries k) {e : Fin 5 →₀ ℕ} (he : monomialWeight e ≠ 0) :
    MvPowerSeries.coeff e (substHom k f) = 0 := by
  simp only [substHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
  rw [MvPowerSeries.coeff_subst (hasSubst_substTuple k)]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  rw [substTuple_finsuppProd, MvPowerSeries.coeff_monomial]
  split_ifs with h
  · exfalso
    exact he (h ▸ monomialWeight_targetExp d)
  · simp

private lemma coeff_substHom_of_balanced {k : Type*} [CommRing k]
    (f : AmbientSeries k) {e : Fin 5 →₀ ℕ} (he : monomialWeight e = 0) :
    MvPowerSeries.coeff e (substHom k f) =
      ∑ r ∈ Finset.Icc (e 0 - e 3) (min (e 0) (e 2)),
        MvPowerSeries.coeff (fiberExp e r) f := by
  simp only [substHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
  rw [MvPowerSeries.coeff_subst (hasSubst_substTuple k)]
  have hfin : (Finset.Icc (e 0 - e 3) (min (e 0) (e 2))).image (fiberExp e) =
      (Finset.Icc (e 0 - e 3) (min (e 0) (e 2))).image (fiberExp e) := rfl
  let S : Finset (Fin 5 →₀ ℕ) := (Finset.Icc (e 0 - e 3) (min (e 0) (e 2))).image (fiberExp e)
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_Icc.mp hr
      rw [substTuple_finsuppProd, MvPowerSeries.coeff_monomial,
        if_pos (targetExp_fiberExp he hr'.1 hr'.2).symm, smul_eq_mul, mul_one]
    · intro r1 _ r2 _ h
      have := congr_arg (fun g : Fin 5 →₀ ℕ => g 0) h
      simpa [fiberExp_apply_0] using this
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    rw [substTuple_finsuppProd, MvPowerSeries.coeff_monomial] at hd
    split_ifs at hd with h
    · rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨d 0, mem_Icc_of_targetExp_eq h.symm, ?_⟩
      rw [h, fiberExp_targetExp]
    · exact absurd (by simp) hd

private lemma substHom_mem_balanced {k : Type*} [CommRing k] (f : AmbientSeries k) :
    substHom k f ∈ balancedSubring k := by
  intro e he
  by_contra hne
  exact he (coeff_substHom_of_weight_ne_zero f hne)

private lemma substHom_range_eq (k : Type*) [CommRing k] :
    RingHom.range (substHom k) = balancedSubring k := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    exact substHom_mem_balanced f
  · intro g hg
    let f : AmbientSeries k := fun d =>
      if d 1 = 0 ∨ d 2 = 0 then MvPowerSeries.coeff (targetExp d) g else 0
    refine ⟨f, ?_⟩
    ext e
    by_cases hw : monomialWeight e = 0
    · rw [coeff_substHom_of_balanced f hw]
      have hrmax : min (e 0) (e 2) ∈ Finset.Icc (e 0 - e 3) (min (e 0) (e 2)) := by
        rw [Finset.mem_Icc]
        unfold monomialWeight at hw
        omega
      rw [Finset.sum_eq_single (min (e 0) (e 2))]
      · have hcond : fiberExp e (min (e 0) (e 2)) 1 = 0 ∨ fiberExp e (min (e 0) (e 2)) 2 = 0 := by
          simp only [fiberExp_apply_1, fiberExp_apply_2]
          omega
        change (if fiberExp e (min (e 0) (e 2)) 1 = 0 ∨ fiberExp e (min (e 0) (e 2)) 2 = 0
          then MvPowerSeries.coeff (targetExp (fiberExp e (min (e 0) (e 2)))) g else 0) = _
        rw [if_pos hcond, targetExp_fiberExp hw (Finset.mem_Icc.mp hrmax).1 le_rfl]
      · intro r hr hne
        have hr' := Finset.mem_Icc.mp hr
        have hnot : ¬ (fiberExp e r 1 = 0 ∨ fiberExp e r 2 = 0) := by
          simp only [fiberExp_apply_1, fiberExp_apply_2]
          omega
        change (if fiberExp e r 1 = 0 ∨ fiberExp e r 2 = 0
          then MvPowerSeries.coeff (targetExp (fiberExp e r)) g else 0) = 0
        rw [if_neg hnot]
      · intro hnot
        exact absurd hrmax hnot
    · rw [coeff_substHom_of_weight_ne_zero f hw]
      by_contra hne
      exact hw (hg e (Ne.symm hne))

private lemma coeff_X_mul_X_mul {k : Type*} [CommRing k] (i j : Fin 5) (hij : i ≠ j)
    (q : AmbientSeries k) (γ : Fin 5 →₀ ℕ) :
    MvPowerSeries.coeff γ ((MvPowerSeries.X i * MvPowerSeries.X j : AmbientSeries k) * q) =
      if 1 ≤ γ i ∧ 1 ≤ γ j then
        MvPowerSeries.coeff (γ - (Finsupp.single i 1 + Finsupp.single j 1)) q
      else 0 := by
  have hmon : (MvPowerSeries.X i * MvPowerSeries.X j : AmbientSeries k) =
      MvPowerSeries.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [hmon, MvPowerSeries.coeff_monomial_mul]
  have hiff : Finsupp.single i 1 + Finsupp.single j 1 ≤ γ ↔ 1 ≤ γ i ∧ 1 ≤ γ j := by
    constructor
    · intro hle
      have hi := hle i
      have hj := hle j
      simp [hij, hij.symm] at hi hj
      exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩ u
      by_cases hui : u = i
      · subst hui; simp [hij, hi]
      · by_cases huj : u = j
        · subst huj; simp [hij.symm, hj]
        · simp [hui, huj]
  by_cases hle : Finsupp.single i 1 + Finsupp.single j 1 ≤ γ
  · rw [if_pos hle, if_pos (hiff.mp hle), one_mul]
  · rw [if_neg hle, if_neg (mt hiff.mpr hle)]

private lemma substHom_ker_eq (k : Type*) [CommRing k] :
    RingHom.ker (substHom k) = odpIdeal k := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [odpIdeal, Ideal.mem_span_singleton]
    let q : AmbientSeries k := fun α =>
      - ∑ r ∈ Finset.Icc (α 0 - α 3) (α 0),
          MvPowerSeries.coeff
            (fiberExp (targetExp (α + (Finsupp.single 0 1 + Finsupp.single 3 1))) r) f
    refine ⟨q, ?_⟩
    ext γ
    rw [odpEquation, sub_mul, map_sub,
      coeff_X_mul_X_mul 0 3 (by decide) q γ,
      coeff_X_mul_X_mul 1 2 (by decide) q γ]
    set β := targetExp γ
    have hβ_w : monomialWeight β = 0 := monomialWeight_targetExp γ
    have hβ_sum : ∑ r ∈ Finset.Icc (β 0 - β 3) (min (β 0) (β 2)),
        MvPowerSeries.coeff (fiberExp β r) f = 0 := by
      rw [← coeff_substHom_of_balanced f hβ_w, hf, map_zero]
    have hlo : β 0 - β 3 = γ 0 - γ 3 := by
      simp only [β, targetExp_apply_0, targetExp_apply_3]
      omega
    have hhi : min (β 0) (β 2) = γ 0 + min (γ 1) (γ 2) := by
      simp only [β, targetExp_apply_0, targetExp_apply_2]
      omega
    have hγ_fib : fiberExp β (γ 0) = γ := fiberExp_targetExp γ
    let γ1 : Fin 5 →₀ ℕ := γ - (Finsupp.single 0 1 + Finsupp.single 3 1)
    let γ2 : Fin 5 →₀ ℕ := γ - (Finsupp.single 1 1 + Finsupp.single 2 1)
    have hα1 : ∀ (h0 : 1 ≤ γ 0) (h3 : 1 ≤ γ 3),
        targetExp (γ1 + (Finsupp.single 0 1 + Finsupp.single 3 1)) = β := by
      intro h0 h3
      congr 1
      ext u; fin_cases u <;> simp [γ1] <;> omega
    have hα2 : ∀ (h1 : 1 ≤ γ 1) (h2 : 1 ≤ γ 2),
        targetExp (γ2 + (Finsupp.single 0 1 + Finsupp.single 3 1)) = β := by
      intro h1 h2
      ext u; fin_cases u <;> simp [β, targetExp, γ2] <;> omega
    have h1_idx : γ1 0 = γ 0 - 1 := by simp [γ1]
    have h1_lo : ∀ (_ : 1 ≤ γ 0) (_ : 1 ≤ γ 3), γ1 0 - γ1 3 = γ 0 - γ 3 := by
      intro h0 h3; simp [γ1]; omega
    have h2_idx : γ2 0 = γ 0 := by simp [γ2]
    have h2_lo : γ2 0 - γ2 3 = γ 0 - γ 3 := by simp [γ2]
    by_cases hA : 1 ≤ γ 0 ∧ 1 ≤ γ 3 <;> by_cases hB : 1 ≤ γ 1 ∧ 1 ≤ γ 2
    · rw [if_pos hA, if_pos hB]
      change MvPowerSeries.coeff γ f =
        (- ∑ r ∈ Finset.Icc (γ1 0 - γ1 3) (γ1 0),
          MvPowerSeries.coeff (fiberExp (targetExp (γ1 + (Finsupp.single 0 1 + Finsupp.single 3 1))) r) f) -
        (- ∑ r ∈ Finset.Icc (γ2 0 - γ2 3) (γ2 0),
          MvPowerSeries.coeff (fiberExp (targetExp (γ2 + (Finsupp.single 0 1 + Finsupp.single 3 1))) r) f)
      rw [h1_lo hA.1 hA.2, h1_idx, h2_lo, h2_idx, hα1 hA.1 hA.2, hα2 hB.1 hB.2]
      have hsplit : Finset.Icc (γ 0 - γ 3) (γ 0) =
          insert (γ 0) (Finset.Icc (γ 0 - γ 3) (γ 0 - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : γ 0 ∉ Finset.Icc (γ 0 - γ 3) (γ 0 - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, hγ_fib]
      ring
    · rw [if_pos hA, if_neg hB, sub_zero]
      change MvPowerSeries.coeff γ f =
        - ∑ r ∈ Finset.Icc (γ1 0 - γ1 3) (γ1 0),
          MvPowerSeries.coeff (fiberExp (targetExp (γ1 + (Finsupp.single 0 1 + Finsupp.single 3 1))) r) f
      rw [h1_lo hA.1 hA.2, h1_idx, hα1 hA.1 hA.2]
      have hmax_eq : min (β 0) (β 2) = γ 0 := by rw [hhi]; omega
      rw [hlo, hmax_eq] at hβ_sum
      have hsplit : Finset.Icc (γ 0 - γ 3) (γ 0) =
          insert (γ 0) (Finset.Icc (γ 0 - γ 3) (γ 0 - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : γ 0 ∉ Finset.Icc (γ 0 - γ 3) (γ 0 - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, hγ_fib] at hβ_sum
      exact eq_neg_of_add_eq_zero_left hβ_sum
    · rw [if_neg hA, if_pos hB, zero_sub]
      have h2_lo' : γ2 0 - γ2 3 = γ 0 := by simp [γ2]; omega
      change MvPowerSeries.coeff γ f =
        - (- ∑ r ∈ Finset.Icc (γ2 0 - γ2 3) (γ2 0),
          MvPowerSeries.coeff (fiberExp (targetExp (γ2 + (Finsupp.single 0 1 + Finsupp.single 3 1))) r) f)
      rw [h2_lo', h2_idx, hα2 hB.1 hB.2, neg_neg, Finset.Icc_self, Finset.sum_singleton, hγ_fib]
    · rw [if_neg hA, if_neg hB, sub_self]
      have hlo_eq : β 0 - β 3 = γ 0 := by omega
      have hhi_eq : min (β 0) (β 2) = γ 0 := by omega
      rw [hlo_eq, hhi_eq, Finset.Icc_self, Finset.sum_singleton, hγ_fib] at hβ_sum
      exact hβ_sum
  · rw [odpIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    have hX : ∀ i : Fin 5, substHom k (MvPowerSeries.X i) = substTuple k i := fun i => by
      simp only [substHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
      exact MvPowerSeries.subst_X (hasSubst_substTuple k) i
    simp only [odpEquation, map_sub, map_mul, hX, substTuple]
    ring

private lemma completedODPRing_equiv_balanced (k : Type*) [CommRing k] :
    ∃ e : CompletedODPRing k ≃+* balancedSubring k,
      ∀ i : Fin 5, e (Ideal.Quotient.mk (odpIdeal k) (MvPowerSeries.X i)) = balancedCoord k i := by
  let f : AmbientSeries k →+* balancedSubring k :=
    (substHom k).codRestrict (balancedSubring k) (substHom_mem_balanced)
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : (y : AuxSeries k) ∈ RingHom.range (substHom k) := by
      rw [substHom_range_eq]; exact y.2
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  have hf_ker : RingHom.ker f = odpIdeal k := by
    ext x
    simp only [RingHom.mem_ker, f, RingHom.codRestrict_apply, Subtype.ext_iff, ZeroMemClass.coe_zero]
    rw [← RingHom.mem_ker, substHom_ker_eq]
  let e1 : CompletedODPRing k ≃+* (AmbientSeries k ⧸ RingHom.ker f) :=
    Ideal.quotEquivOfEq hf_ker.symm
  let e2 : (AmbientSeries k ⧸ RingHom.ker f) ≃+* balancedSubring k :=
    RingHom.quotientKerEquivOfSurjective hf_surj
  refine ⟨e1.trans e2, fun i => ?_⟩
  apply Subtype.ext
  simp only [RingEquiv.trans_apply, e1, e2, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, f, RingHom.codRestrict_apply,
    balancedCoord]
  simp only [substHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
  exact MvPowerSeries.subst_X (hasSubst_substTuple k) i

end BalancedSubstitution

/-! ### Section 2: `UniqueFactorizationMonoid (MvPowerSeries (Fin n) k)` -/

section MvPowerSeriesUFD

private lemma mvPowerSeries_isLocalRing (k : Type*) [Field k] (n : ℕ) :
    IsLocalRing (MvPowerSeries (Fin n) k) := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb hadd
  rw [mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at ha hb
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at hadd
  rw [map_add, ha, hb, add_zero] at hadd
  exact hadd rfl

private lemma mvPowerSeries_maximalIdeal_eq_ker (k : Type*) [Field k] (n : ℕ) :
    letI := mvPowerSeries_isLocalRing k n
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k) =
      RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := k)) := by
  letI := mvPowerSeries_isLocalRing k n
  ext f
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not, RingHom.mem_ker]

private lemma mvPowerSeries_maximalIdeal_eq_span_X (k : Type*) [Field k] (n : ℕ) :
    letI := mvPowerSeries_isLocalRing k n
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k) =
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k)) := by
  letI := mvPowerSeries_isLocalRing k n
  rw [mvPowerSeries_maximalIdeal_eq_ker]
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    -- Partition nonzero exponents by their smallest index `i` with `e i ≠ 0`
    let piece (i : Fin n) : MvPowerSeries (Fin n) k := fun e =>
      let e1 : Fin n →₀ ℕ := e + Finsupp.single i 1
      if ∀ j : Fin n, j < i → e1 j = 0 then MvPowerSeries.coeff e1 f else 0
    have hpiece : ∀ (i : Fin n) (d : Fin n →₀ ℕ),
        MvPowerSeries.coeff d (piece i) =
          if ∀ j : Fin n, j < i → (d + Finsupp.single i (1 : ℕ)) j = 0 then
            MvPowerSeries.coeff (d + Finsupp.single i 1) f else 0 := fun _ _ => rfl
    have hsum : f = ∑ i : Fin n, MvPowerSeries.X i * piece i := by
      ext e
      rw [map_sum]
      by_cases he : e = 0
      · subst he
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
        symm
        apply Finset.sum_eq_zero
        intro i _
        rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
        simp [Finsupp.single_eq_zero]
      · have hex : ∃ i : Fin n, e i ≠ 0 := by
          by_contra h
          push Not at h
          exact he (Finsupp.ext h)
        let S : Finset (Fin n) := Finset.univ.filter fun i => e i ≠ 0
        have hS : S.Nonempty := by
          obtain ⟨i, hi⟩ := hex
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        let i0 := S.min' hS
        have hi0_mem : i0 ∈ S := Finset.min'_mem S hS
        have hi0_ne : e i0 ≠ 0 := (Finset.mem_filter.mp hi0_mem).2
        have hi0_min : ∀ j : Fin n, j < i0 → e j = 0 := by
          intro j hj
          by_contra hne
          have hjm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          exact not_le_of_gt hj (Finset.min'_le S j hjm)
        rw [Finset.sum_eq_single i0]
        · rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
          have hle : Finsupp.single i0 1 ≤ e := by
            intro u
            by_cases hu : u = i0
            · subst hu; simp; omega
            · simp [hu]
          rw [if_pos hle, one_mul, hpiece, tsub_add_cancel_of_le hle, if_pos hi0_min]
        · intro i _ hne
          rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
          split_ifs with hle
          · rw [one_mul, hpiece, tsub_add_cancel_of_le hle]
            have hi_ne : e i ≠ 0 := by
              have := hle i
              simp at this
              omega
            have hi0_lt : i0 < i := lt_of_le_of_ne
              (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩))
              hne.symm
            rw [if_neg]
            push Not
            exact ⟨i0, hi0_lt, hi0_ne⟩
          · rfl
        · intro h
          exact absurd (Finset.mem_univ i0) h
    rw [hsum]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPowerSeries.constantCoeff_X]

private lemma mvPowerSeries_isAdicComplete (k : Type*) [Field k] (n : ℕ) :
    letI := mvPowerSeries_isLocalRing k n
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k))
      (MvPowerSeries (Fin n) k) := by
  letI := mvPowerSeries_isLocalRing k n
  let I : Ideal (MvPolynomial (Fin n) k) := MvPolynomial.idealOfVars (Fin n) k
  have hfg : I.FG := MvPolynomial.idealOfVars_fg (Fin n) k
  have hadic : IsAdicComplete (I.map (algebraMap (MvPolynomial (Fin n) k)
      (AdicCompletion I (MvPolynomial (Fin n) k))))
      (AdicCompletion I (MvPolynomial (Fin n) k)) :=
    AdicCompletion.isAdicComplete_self I hfg
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k).symm.toRingEquiv
  have hmap : (I.map (algebraMap (MvPolynomial (Fin n) k)
      (AdicCompletion I (MvPolynomial (Fin n) k)))).map (e : _ →+* _) =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k) := by
    rw [Ideal.map_map, mvPowerSeries_maximalIdeal_eq_span_X]
    have hcomp : (e : _ →+* _).comp
        (algebraMap (MvPolynomial (Fin n) k) (AdicCompletion I (MvPolynomial (Fin n) k))) =
        algebraMap (MvPolynomial (Fin n) k) (MvPowerSeries (Fin n) k) :=
      RingHom.ext fun p => (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) k).symm.commutes p
    rw [hcomp]
    simp only [I, MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp only [Set.mem_range, Function.comp_apply]
    have hcoeX : ∀ i : Fin n, algebraMap (MvPolynomial (Fin n) k) (MvPowerSeries (Fin n) k)
        (MvPolynomial.X i) = MvPowerSeries.X i := fun i => by
      rw [MvPowerSeries.algebraMap_apply', MvPolynomial.coe_X, MvPowerSeries.map_X]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, (hcoeX i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, hcoeX i⟩
  rw [← hmap]
  exact (IsAdicComplete.congr_ringEquiv _ e).mpr hadic

/-- Nagata shear tuple on `Fin (n + 1)`: `X 0 |-> X 0`, `X (i+1) |-> X (i+1) + s * (X 0)^(N^(i+1))`. -/
noncomputable def nagataTuple (k : Type*) [CommRing k] (n N : ℕ) (s : k) :
    Fin (n + 1) → MvPowerSeries (Fin (n + 1)) k :=
  Fin.cases (MvPowerSeries.X 0) fun i =>
    MvPowerSeries.X i.succ + MvPowerSeries.C s * MvPowerSeries.X 0 ^ (N ^ (i.1 + 1))

private lemma hasSubst_nagataTuple (k : Type*) [CommRing k] (n N : ℕ) (hN : 1 ≤ N) (s : k) :
    MvPowerSeries.HasSubst (nagataTuple k n N s) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [nagataTuple, MvPowerSeries.constantCoeff_X]
    · have hpow : N ^ (i.1 + 1) ≠ 0 := pow_ne_zero _ (by omega)
      simp [nagataTuple, map_add, map_mul, map_pow, MvPowerSeries.constantCoeff_X, zero_pow hpow]

/-- Nagata shear ring automorphism of `k[[x_0, ..., x_n]]`. -/
noncomputable def nagataShearEquiv (k : Type*) [CommRing k] (n N : ℕ) (hN : 1 ≤ N) :
    MvPowerSeries (Fin (n + 1)) k ≃+* MvPowerSeries (Fin (n + 1)) k :=
  { toFun := MvPowerSeries.subst (nagataTuple k n N 1)
    invFun := MvPowerSeries.subst (nagataTuple k n N (-1))
    left_inv := fun f => by
      have h1 := hasSubst_nagataTuple k n N hN 1
      have h2 := hasSubst_nagataTuple k n N hN (-1)
      rw [MvPowerSeries.subst_comp_subst_apply h1 h2]
      have hid : (fun i => MvPowerSeries.subst (nagataTuple k n N (-1))
          (nagataTuple k n N 1 i)) = MvPowerSeries.X := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [nagataTuple, MvPowerSeries.subst_X h2]
        · simp only [nagataTuple, Fin.cases_succ]
          rw [← MvPowerSeries.coe_substAlgHom h2]
          simp only [map_add, map_mul, map_pow, map_one, one_mul, MvPowerSeries.coe_substAlgHom,
            MvPowerSeries.subst_X h2, nagataTuple, Fin.cases_zero, Fin.cases_succ, map_neg,
            neg_one_mul]
          ring
      rw [hid, MvPowerSeries.subst_self, id_eq]
    right_inv := fun f => by
      have h1 := hasSubst_nagataTuple k n N hN 1
      have h2 := hasSubst_nagataTuple k n N hN (-1)
      rw [MvPowerSeries.subst_comp_subst_apply h2 h1]
      have hid : (fun i => MvPowerSeries.subst (nagataTuple k n N 1)
          (nagataTuple k n N (-1) i)) = MvPowerSeries.X := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [nagataTuple, MvPowerSeries.subst_X h1]
        · simp only [nagataTuple, Fin.cases_succ]
          rw [← MvPowerSeries.coe_substAlgHom h1]
          simp only [map_add, map_mul, map_pow, map_neg, map_one, neg_one_mul, one_mul,
            MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X h1, nagataTuple, Fin.cases_zero,
            Fin.cases_succ]
          ring
      rw [hid, MvPowerSeries.subst_self, id_eq]
    map_mul' := fun f g => MvPowerSeries.subst_mul (hasSubst_nagataTuple k n N hN 1) f g
    map_add' := fun f g => MvPowerSeries.subst_add (hasSubst_nagataTuple k n N hN 1) f g }

/-- Reverse-lexicographic well-founded order on `Fin m → ℕ`, comparing from highest coordinate down. -/
private def revLexRel (m : ℕ) (a b : Fin m → ℕ) : Prop :=
  ∃ j : Fin m, (∀ i : Fin m, j < i → a i = b i) ∧ a j < b j

private lemma revLexRel_wf (m : ℕ) : WellFounded (revLexRel m) := by
  induction m with
  | zero =>
    constructor
    intro a
    constructor
    rintro b ⟨j, _⟩
    exact j.elim0
  | succ m ih =>
    -- Embed into `Prod.Lex (<) (revLexRel m)` via `a ↦ (a (Fin.last m), fun i => a i.castSucc)`
    let φ : (Fin (m + 1) → ℕ) → ℕ × (Fin m → ℕ) :=
      fun a => (a (Fin.last m), fun i => a i.castSucc)
    have hwf : WellFounded (Prod.Lex (· < ·) (revLexRel m)) :=
      WellFounded.prod_lex Nat.lt_wfRel.wf ih
    refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (revLexRel m)) φ) ?_ (InvImage.wf φ hwf)
    intro a b ⟨j, hhi, hlt⟩
    by_cases hj : j = Fin.last m
    · subst hj
      exact Prod.Lex.left _ _ hlt
    · have hj_lt : j < Fin.last m := lt_of_le_of_ne (Fin.le_last j) hj
      have hlast : a (Fin.last m) = b (Fin.last m) := hhi (Fin.last m) hj_lt
      change Prod.Lex (· < ·) (revLexRel m) (a (Fin.last m), fun i => a i.castSucc)
        (b (Fin.last m), fun i => b i.castSucc)
      rw [hlast]
      refine Prod.Lex.right _ ⟨j.castPred hj, ?_, ?_⟩
      · intro i hi
        exact hhi i.castSucc (by simpa [Fin.lt_def] using hi)
      · simpa using hlt

private lemma exists_revLex_min_support {k : Type*} [Field k] {n : ℕ}
    {g : MvPowerSeries (Fin (n + 1)) k} (hg : g ≠ 0) :
    ∃ m : Fin (n + 1) →₀ ℕ, MvPowerSeries.coeff m g ≠ 0 ∧
      ∀ e : Fin (n + 1) →₀ ℕ, MvPowerSeries.coeff e g ≠ 0 → e ≠ m →
        ∃ j : Fin (n + 1), (∀ i : Fin (n + 1), j < i → e i = m i) ∧ m j < e j := by
  have hne : Set.Nonempty {a : Fin (n + 1) → ℕ |
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm a) g ≠ 0} := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hg
    ext e
    have he : (e : Fin (n + 1) → ℕ) ∉ {a : Fin (n + 1) → ℕ |
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm a) g ≠ 0} := by
      rw [h]; exact Set.notMem_empty _
    simpa using he
  obtain ⟨a, ha_mem, ha_min⟩ := (revLexRel_wf (n + 1)).has_min _ hne
  refine ⟨Finsupp.equivFunOnFinite.symm a, ha_mem, fun e he hne_e => ?_⟩
  have hne_fun : (e : Fin (n + 1) → ℕ) ≠ a := fun h => hne_e (by
    ext i; exact congr_fun h i)
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => e i ≠ a i
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne_fun
    funext i
    have hi : i ∉ S := by rw [h]; exact Finset.notMem_empty _
    simpa [S] using hi
  let j := S.max' hS
  have hj_ne : e j ≠ a j := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hhi : ∀ i : Fin (n + 1), j < i → e i = a i := by
    intro i hi
    by_contra hne_i
    exact not_le_of_gt hi (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩))
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · exfalso
    exact ha_min (e : Fin (n + 1) → ℕ) (by simpa using he) ⟨j, hhi, hlt⟩
  · exact ⟨j, hhi, hgt⟩

/-- Evaluate `g : MvPowerSeries (Fin (n+1)) k` at `x_0 = X, x_1 = ... = x_n = 0` inside `k⟦X⟧`. -/
private lemma nagataShear_residue_ne_zero {k : Type*} [Field k] {n : ℕ}
    {g : MvPowerSeries (Fin (n + 1)) k} (hg : g ≠ 0) :
    letI := mvPowerSeries_isLocalRing k n
    ∃ (N : ℕ) (hN : 1 ≤ N),
      (MvPowerSeries.finSuccEquiv k n (nagataShearEquiv k n N hN g)).map
        (IsLocalRing.residue (MvPowerSeries (Fin n) k)) ≠ 0 := by
  letI := mvPowerSeries_isLocalRing k n
  obtain ⟨m, hm_ne, hm_min⟩ := exists_revLex_min_support hg
  let N : ℕ := 2 + ∑ i : Fin (n + 1), m i
  have hN : 1 ≤ N := by omega
  refine ⟨N, hN, ?_⟩
  let E : (Fin (n + 1) →₀ ℕ) → ℕ :=
    fun e => e 0 + ∑ i : Fin n, e i.succ * N ^ (i.1 + 1)
  have hE_lt : ∀ e : Fin (n + 1) →₀ ℕ, MvPowerSeries.coeff e g ≠ 0 → e ≠ m → E m < E e := by
    intro e he hne
    obtain ⟨j, hhi, hlt⟩ := hm_min e he hne
    refine Fin.cases ?_ (fun i0 => ?_) j hhi hlt
    · intro hhi0 hlt0
      have hsum : ∑ i : Fin n, e i.succ * N ^ (i.1 + 1) =
          ∑ i : Fin n, m i.succ * N ^ (i.1 + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hhi0 i.succ (Fin.succ_pos i)]
      dsimp only [E]
      omega
    · intro hhi_s hlt_s
      -- Split the sum at `i0`: terms `i > i0` agree, at `i0` we gain at least `N^(i0+1)`,
      -- and the remaining terms of `E m` are strictly less than `N^(i0+1)`.
      have hlow_bound : m 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < i0),
          m i.succ * N ^ (i.1 + 1) < N ^ (i0.1 + 1) := by
        have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < i0),
            m i.succ * N ^ (i.1 + 1) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < i0),
              m i.succ * N ^ i0.1 := by
          apply Finset.sum_le_sum
          intro i hi
          have hlt_i : i.1 + 1 ≤ i0.1 := (Finset.mem_filter.mp hi).2
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN hlt_i)
        rw [← Finset.sum_mul] at hle1
        have hle2 : m 0 + (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < i0), m i.succ) *
            N ^ i0.1 ≤ (m 0 + ∑ i : Fin n, m i.succ) * N ^ i0.1 := by
          have hpow1 : 1 ≤ N ^ i0.1 := Nat.one_le_pow _ _ hN
          have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i < i0), m i.succ ≤
              ∑ i : Fin n, m i.succ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          calc m 0 + (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < i0), m i.succ) * N ^ i0.1
              ≤ m 0 * N ^ i0.1 + (∑ i : Fin n, m i.succ) * N ^ i0.1 := by
                gcongr
                exact Nat.le_mul_of_pos_right _ (by omega)
            _ = (m 0 + ∑ i : Fin n, m i.succ) * N ^ i0.1 := (add_mul _ _ _).symm
        have hsum_eq : m 0 + ∑ i : Fin n, m i.succ = ∑ i : Fin (n + 1), m i :=
          (Fin.sum_univ_succ m).symm
        rw [hsum_eq] at hle2
        have hlt3 : (∑ i : Fin (n + 1), m i) * N ^ i0.1 < N * N ^ i0.1 :=
          Nat.mul_lt_mul_of_pos_right (by dsimp [N]; omega) (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
        rw [pow_succ']
        omega
      have hge_high : ∀ i : Fin n, i0 < i → e i.succ * N ^ (i.1 + 1) = m i.succ * N ^ (i.1 + 1) := by
        intro i hi
        rw [hhi_s i.succ (Fin.succ_lt_succ_iff.mpr hi)]
      have hsplit_m : ∑ i : Fin n, m i.succ * N ^ (i.1 + 1) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < i0), m i.succ * N ^ (i.1 + 1)) +
          m i0.succ * N ^ (i0.1 + 1) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i0 < i), m i.succ * N ^ (i.1 + 1)) := by
        have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin n => i < i0))
            (Finset.univ.filter (fun i : Fin n => i0 < i)) := by
          rw [Finset.disjoint_filter]
          intro i _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
        have hnot : i0 ∉ Finset.univ.filter (fun i : Fin n => i < i0) ∪
            Finset.univ.filter (fun i : Fin n => i0 < i) := by
          simp
        have huniv : Finset.univ = insert i0
            (Finset.univ.filter (fun i : Fin n => i < i0) ∪
              Finset.univ.filter (fun i : Fin n => i0 < i)) := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
            true_and, true_iff]
          rcases lt_trichotomy i i0 with h | rfl | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        conv_lhs => rw [huniv]
        rw [Finset.sum_insert hnot, Finset.sum_union hdisj1]
        ring
      have hsplit_e : ∑ i : Fin n, e i.succ * N ^ (i.1 + 1) ≥
          e i0.succ * N ^ (i0.1 + 1) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i0 < i), m i.succ * N ^ (i.1 + 1)) := by
        have hsub : insert i0 (Finset.univ.filter (fun i : Fin n => i0 < i)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hnot : i0 ∉ Finset.univ.filter (fun i : Fin n => i0 < i) := by simp
        calc ∑ i : Fin n, e i.succ * N ^ (i.1 + 1)
            ≥ ∑ i ∈ insert i0 (Finset.univ.filter (fun i : Fin n => i0 < i)),
                e i.succ * N ^ (i.1 + 1) :=
              Finset.sum_le_sum_of_subset hsub
          _ = e i0.succ * N ^ (i0.1 + 1) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => i0 < i), e i.succ * N ^ (i.1 + 1) :=
              Finset.sum_insert hnot
          _ = e i0.succ * N ^ (i0.1 + 1) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin n => i0 < i), m i.succ * N ^ (i.1 + 1) := by
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              exact hge_high i (Finset.mem_filter.mp hi).2
      have hstep : m i0.succ * N ^ (i0.1 + 1) + N ^ (i0.1 + 1) ≤ e i0.succ * N ^ (i0.1 + 1) := by
        have : (m i0.succ + 1) * N ^ (i0.1 + 1) ≤ e i0.succ * N ^ (i0.1 + 1) :=
          Nat.mul_le_mul_right _ hlt_s
        linarith
      dsimp only [E]
      rw [hsplit_m]
      omega
  -- Now evaluate the `E m`-th coefficient of `(finSuccEquiv (nagataShear g)).map residue`
  intro hzero
  have hcoeff := congr_arg (PowerSeries.coeff (E m)) hzero
  rw [map_zero, PowerSeries.coeff_map,
    IsLocalRing.residue_eq_zero_iff, mvPowerSeries_maximalIdeal_eq_ker, RingHom.mem_ker] at hcoeff
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_coeff_finSuccEquiv] at hcoeff
  have hcons : (0 : Fin n →₀ ℕ).cons (E m) = Finsupp.single 0 (E m) := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [Finsupp.single_apply]
  rw [hcons] at hcoeff
  change MvPowerSeries.coeff (Finsupp.single 0 (E m))
      (MvPowerSeries.subst (nagataTuple k n N 1) g) = 0 at hcoeff
  rw [MvPowerSeries.coeff_subst (hasSubst_nagataTuple k n N hN 1)] at hcoeff
  -- For any `d`, the `single 0 (E m)`-th coeff of `d.prod (nagataTuple ... ^ _)` is
  -- `1` if `E d = E m` and `0` otherwise!
  have hterm : ∀ d : Fin (n + 1) →₀ ℕ,
      MvPowerSeries.coeff (Finsupp.single 0 (E m))
        (d.prod fun s r => (nagataTuple k n N 1 s) ^ r) =
      if E d = E m then (1 : k) else 0 := by
    intro d
    -- Apply the ring hom `ev0 : MvPowerSeries (Fin (n+1)) k ->+* PowerSeries k` sending
    -- `X 0 |-> X`, `X (i+1) |-> 0`!
    let ev0 : MvPowerSeries (Fin (n + 1)) k →+* PowerSeries k :=
      (PowerSeries.map (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) k →+* k)).comp
        (MvPowerSeries.finSuccEquiv k n).toRingHom
    have hev_coeff : ∀ (f : MvPowerSeries (Fin (n + 1)) k) (r : ℕ),
        PowerSeries.coeff r (ev0 f) = MvPowerSeries.coeff (Finsupp.single 0 r) f := by
      intro f r
      change PowerSeries.coeff r (PowerSeries.map
        (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) k →+* k)
        (MvPowerSeries.finSuccEquiv k n f)) = _
      rw [PowerSeries.coeff_map, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.coeff_coeff_finSuccEquiv]
      refine congr_arg (fun e => MvPowerSeries.coeff e f) ?_
      ext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    rw [← hev_coeff, map_finsuppProd]
    have hev_X0 : ev0 (MvPowerSeries.X 0) = PowerSeries.X := by
      ext r
      rw [hev_coeff, MvPowerSeries.X, MvPowerSeries.coeff_monomial, PowerSeries.coeff_X]
      by_cases hr : r = 1
      · subst hr; simp
      · rw [if_neg hr, if_neg]
        intro h1
        have := congr_arg (fun g : Fin (n + 1) →₀ ℕ => g 0) h1
        simp at this
        exact hr this
    have hev_Xsucc : ∀ i : Fin n, ev0 (MvPowerSeries.X i.succ) = 0 := by
      intro i
      ext r
      rw [hev_coeff, MvPowerSeries.X, MvPowerSeries.coeff_monomial, map_zero]
      rw [if_neg]
      intro h1
      have := congr_arg (fun g : Fin (n + 1) →₀ ℕ => g i.succ) h1
      simp at this
    have hev_nag : ∀ s : Fin (n + 1),
        ev0 (nagataTuple k n N 1 s) =
          Fin.cases PowerSeries.X (fun i => PowerSeries.X ^ (N ^ (i.1 + 1))) s := by
      intro s
      refine Fin.cases ?_ (fun i => ?_) s
      · simp [nagataTuple, hev_X0]
      · simp [nagataTuple, hev_Xsucc, hev_X0]
    have hprod2 : (d.prod fun s r => ev0 (nagataTuple k n N 1 s ^ r)) =
        PowerSeries.X ^ E d := by
      rw [Finsupp.prod]
      have hsub : ∏ s ∈ d.support, ev0 (nagataTuple k n N 1 s ^ d s) =
          ∏ s : Fin (n + 1), (ev0 (nagataTuple k n N 1 s)) ^ d s := by
        rw [← Finset.prod_subset (Finset.subset_univ d.support)]
        · apply Finset.prod_congr rfl
          intro s _; rw [map_pow]
        · intro s _ hs
          rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
      rw [hsub, Fin.prod_univ_succ]
      simp only [hev_nag, Fin.cases_zero, Fin.cases_succ, ← pow_mul, Finset.prod_pow_eq_pow_sum,
        ← pow_add]
      congr 1
      dsimp only [E]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; exact mul_comm _ _
    rw [hprod2, PowerSeries.coeff_X_pow]
    by_cases hE : E d = E m
    · rw [if_pos hE.symm, if_pos hE]
    · rw [if_neg (Ne.symm hE), if_neg hE]
  simp_rw [hterm] at hcoeff
  rw [finsum_eq_single _ m] at hcoeff
  · simp at hcoeff
    exact hm_ne hcoeff
  · intro d hd
    by_cases hdg : MvPowerSeries.coeff d g = 0
    · simp [hdg]
    · have hlt := hE_lt d hdg hd
      rw [if_neg (ne_of_gt hlt), smul_zero]

private lemma isDistinguishedAt_of_dvd_of_monic {A : Type*} [CommRing A] [IsLocalRing A]
    {f p q : A[X]} (hf : f.IsDistinguishedAt (IsLocalRing.maximalIdeal A))
    (hp : p.Monic) (hq : q.Monic) (heq : f = p * q) :
    p.IsDistinguishedAt (IsLocalRing.maximalIdeal A) := by
  let mk := Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)
  haveI : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  have hmap : p.map mk * q.map mk = Polynomial.X ^ f.natDegree := by
    rw [← Polynomial.map_mul, ← heq, hf.map_eq_X_pow]
  have hp_monic : (p.map mk).Monic := hp.map mk
  have hp_dvd : p.map mk ∣ Polynomial.X ^ f.natDegree := ⟨q.map mk, hmap.symm⟩
  obtain ⟨r, -, hr_assoc⟩ :=
    (dvd_prime_pow (Polynomial.prime_X (R := A ⧸ IsLocalRing.maximalIdeal A)) f.natDegree).mp hp_dvd
  have hr_monic : (Polynomial.X ^ r : (A ⧸ IsLocalRing.maximalIdeal A)[X]).Monic :=
    Polynomial.monic_X_pow r
  have hp_eq : p.map mk = Polynomial.X ^ r :=
    Polynomial.eq_of_monic_of_associated hp_monic hr_monic hr_assoc
  have hr_deg : r = p.natDegree := by
    have h1 := congr_arg Polynomial.natDegree hp_eq
    rw [Polynomial.natDegree_X_pow, hp.natDegree_map] at h1
    exact h1.symm
  subst hr_deg
  refine ⟨⟨fun {i} hi => ?_⟩, hp⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h1 := congr_arg (fun g : (A ⧸ IsLocalRing.maximalIdeal A)[X] => g.coeff i) hp_eq
  rw [Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg (ne_of_lt hi)] at h1
  exact h1

private lemma prime_coe_powerSeries_of_isDistinguishedAt {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {p : A[X]}
    (hp_dist : p.IsDistinguishedAt (IsLocalRing.maximalIdeal A)) (hp_prime : Prime p) :
    Prime (p : PowerSeries A) := by
  have hI_prime : (Ideal.span ({p} : Set A[X])).IsPrime :=
    (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  haveI : IsDomain (A[X] ⧸ Ideal.span ({p} : Set A[X])) :=
    Ideal.Quotient.isDomain (Ideal.span ({p} : Set A[X]))
  let e : (A[X] ⧸ Ideal.span ({p} : Set A[X])) ≃ₐ[A]
      (PowerSeries A ⧸ Ideal.span ({(p : PowerSeries A)} : Set (PowerSeries A))) :=
    hp_dist.algEquivQuotient
  haveI : IsDomain (PowerSeries A ⧸ Ideal.span ({(p : PowerSeries A)} : Set (PowerSeries A))) :=
    Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  have hJ_prime : (Ideal.span ({(p : PowerSeries A)} : Set (PowerSeries A))).IsPrime :=
    Ideal.Quotient.isDomain_iff_prime _ |>.mp inferInstance
  have hp_ne : (p : PowerSeries A) ≠ 0 := by
    intro h0
    apply hp_prime.ne_zero
    exact Polynomial.ext fun n => by
      have := congr_arg (PowerSeries.coeff n) h0
      simpa [Polynomial.coeff_coe] using this
  exact (Ideal.span_singleton_prime hp_ne).mp hJ_prime

private lemma multiset_prod_associated_map {M : Type*} [CommMonoid M]
    (S : Multiset M) (g : M → M) (hg : ∀ a ∈ S, Associated a (g a)) :
    Associated S.prod (S.map g).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    exact (hg a (Multiset.mem_cons_self a s)).mul_mul
      (ih fun p hp => hg p (Multiset.mem_cons_of_mem hp))

private lemma mvPowerSeries_ufd (k : Type*) [Field k] :
    ∀ n : ℕ, UniqueFactorizationMonoid (MvPowerSeries (Fin n) k)
  | 0 =>
    (MvPowerSeries.isEmptyEquiv (Fin 0) k).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  | n + 1 => by
    haveI : UniqueFactorizationMonoid (MvPowerSeries (Fin n) k) := mvPowerSeries_ufd k n
    letI := mvPowerSeries_isLocalRing k n
    haveI : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k))
        (MvPowerSeries (Fin n) k) := mvPowerSeries_isAdicComplete k n
    apply UniqueFactorizationMonoid.of_exists_prime_factors
    intro g hg
    obtain ⟨N, hN, hres⟩ := nagataShear_residue_ne_zero hg
    let φ : MvPowerSeries (Fin (n + 1)) k ≃+* PowerSeries (MvPowerSeries (Fin n) k) :=
      (nagataShearEquiv k n N hN).trans (MvPowerSeries.finSuccEquiv k n).toRingEquiv
    have hres' : (φ g).map (IsLocalRing.residue (MvPowerSeries (Fin n) k)) ≠ 0 := hres
    obtain ⟨f, u, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hres'
    -- Factor the distinguished polynomial `f` in the UFD `(MvPowerSeries (Fin n) k)[X]`
    have hf_ne : f ≠ 0 := hW.isDistinguishedAt.monic.ne_zero
    obtain ⟨S, hS_prime, hS_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors f hf_ne
    -- Every prime factor `p ∈ S` of the monic distinguished polynomial `f` is associate to a
    -- monic distinguished prime `p'`!
    have hfactor_dist : ∀ p ∈ S, ∃ p' : (MvPowerSeries (Fin n) k)[X],
        Associated p p' ∧ p'.IsDistinguishedAt (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k))
          ∧ Prime p' := by
      intro p hpS
      have hp_dvd : p ∣ f := (Multiset.dvd_prod hpS).trans hS_assoc.dvd
      obtain ⟨q, hfq⟩ := hp_dvd
      have hlead : p.leadingCoeff * q.leadingCoeff = 1 := by
        have := congr_arg Polynomial.leadingCoeff hfq
        rw [hW.isDistinguishedAt.monic.leadingCoeff, Polynomial.leadingCoeff_mul] at this
        exact this.symm
      have hu_p : IsUnit p.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨q.leadingCoeff, hlead⟩
      obtain ⟨up, hup⟩ := hu_p
      let up_inv : MvPowerSeries (Fin n) k := ↑(up⁻¹)
      let p' : (MvPowerSeries (Fin n) k)[X] := Polynomial.C up_inv * p
      let q' : (MvPowerSeries (Fin n) k)[X] := Polynomial.C (up : MvPowerSeries (Fin n) k) * q
      have hp'_monic : p'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hup]
        exact Units.inv_mul up
      have hq'_monic : q'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hup]
        exact hlead
      have hfq' : f = p' * q' := by
        calc f = p * q := hfq
          _ = (Polynomial.C up_inv * p) *
              (Polynomial.C (up : MvPowerSeries (Fin n) k) * q) := by
              have h1 : Polynomial.C up_inv *
                  Polynomial.C (up : MvPowerSeries (Fin n) k) = 1 := by
                rw [← map_mul, Units.inv_mul up, map_one]
              calc p * q = 1 * (p * q) := (one_mul _).symm
                _ = (Polynomial.C up_inv *
                    Polynomial.C (up : MvPowerSeries (Fin n) k)) * (p * q) := by rw [h1]
                _ = _ := by ring
      have hassoc : Associated p p' :=
        ⟨Units.map Polynomial.C.toMonoidHom up⁻¹, by
          simp [p', up_inv, mul_comm]⟩
      refine ⟨p', hassoc, isDistinguishedAt_of_dvd_of_monic hW.isDistinguishedAt hp'_monic hq'_monic hfq',
        hassoc.prime (hS_prime p hpS)⟩
    -- Build multiset of prime elements in `PowerSeries (MvPowerSeries (Fin n) k)`
    let pick (p : (MvPowerSeries (Fin n) k)[X]) : (MvPowerSeries (Fin n) k)[X] :=
      if h : p ∈ S then (hfactor_dist p h).choose else 1
    let T : Multiset (PowerSeries (MvPowerSeries (Fin n) k)) :=
      S.map fun p => ((pick p : (MvPowerSeries (Fin n) k)[X]) : PowerSeries (MvPowerSeries (Fin n) k))
    have hT_prime : ∀ x ∈ T, Prime x := by
      intro x hx
      obtain ⟨p, hpS, rfl⟩ := Multiset.mem_map.mp hx
      simp only [pick, dif_pos hpS]
      have hspec := (hfactor_dist p hpS).choose_spec
      exact prime_coe_powerSeries_of_isDistinguishedAt hspec.2.1 hspec.2.2
    have hT_assoc : Associated T.prod (φ g) := by
      have hS_pick : Associated S.prod (S.map pick).prod :=
        multiset_prod_associated_map S pick fun p hp => by
          simp only [pick, dif_pos hp]; exact (hfactor_dist p hp).choose_spec.1
      have hcoe : T.prod = Polynomial.coeToPowerSeries.ringHom (S.map pick).prod := by
        rw [map_multiset_prod, Multiset.map_map]
        rfl
      rw [hcoe]
      have h1 : Associated (Polynomial.coeToPowerSeries.ringHom (S.map pick).prod)
          (Polynomial.coeToPowerSeries.ringHom f) :=
        (hS_pick.symm.trans hS_assoc).map (Polynomial.coeToPowerSeries.ringHom)
      have h2 : Associated (Polynomial.coeToPowerSeries.ringHom f) (φ g) := by
        change Associated (f : PowerSeries (MvPowerSeries (Fin n) k)) (φ g)
        rw [hW.eq_mul]
        exact ⟨hW.isUnit.unit, rfl⟩
      exact h1.trans h2
    -- Pull back along `φ.symm`
    refine ⟨T.map φ.symm, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact (MulEquiv.prime_iff φ.symm.toMulEquiv).mpr (hT_prime y hy)
    · have hprod_map : (T.map φ.symm).prod = φ.symm T.prod :=
        (map_multiset_prod φ.symm.toMonoidHom T).symm
      rw [hprod_map]
      simpa using hT_assoc.map φ.symm.toMonoidHom

end MvPowerSeriesUFD

/-! ### Section 3: Weight-homogeneity of prime factors and homogeneous GCD -/

section WeightHomogeneity

/-- Total degree `e_a + e_b + e_c + e_d + e_t` of an exponent in `Fin 5 →₀ ℕ`. -/
def totalDeg (e : Fin 5 →₀ ℕ) : ℕ := e 0 + e 1 + e 2 + e 3 + e 4

private lemma totalDeg_add (e1 e2 : Fin 5 →₀ ℕ) :
    totalDeg (e1 + e2) = totalDeg e1 + totalDeg e2 := by
  simp only [totalDeg, Finsupp.add_apply]; omega

private lemma totalDeg_zero : totalDeg (0 : Fin 5 →₀ ℕ) = 0 := by
  simp [totalDeg]

private lemma monomialWeight_add (e1 e2 : Fin 5 →₀ ℕ) :
    monomialWeight (e1 + e2) = monomialWeight e1 + monomialWeight e2 := by
  unfold monomialWeight
  simp only [Finsupp.add_apply, Nat.cast_add]
  omega

private lemma abs_monomialWeight_le (e : Fin 5 →₀ ℕ) :
    -(totalDeg e : ℤ) ≤ monomialWeight e ∧ monomialWeight e ≤ (totalDeg e : ℤ) := by
  unfold monomialWeight totalDeg
  omega

/-- The homogeneous degree-`d` component of a power series in `Fin 5` variables. -/
def homPart {R : Type*} [CommRing R] (d : ℕ) (f : MvPowerSeries (Fin 5) R) :
    MvPowerSeries (Fin 5) R :=
  fun e => if totalDeg e = d then MvPowerSeries.coeff e f else 0

private lemma coeff_homPart {R : Type*} [CommRing R] (d : ℕ) (f : MvPowerSeries (Fin 5) R)
    (e : Fin 5 →₀ ℕ) :
    MvPowerSeries.coeff e (homPart d f) =
      if totalDeg e = d then MvPowerSeries.coeff e f else 0 := rfl

private lemma homPart_zero_eq_C {R : Type*} [CommRing R] (f : MvPowerSeries (Fin 5) R) :
    homPart 0 f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  ext e
  rw [coeff_homPart, MvPowerSeries.coeff_C]
  have h0 : totalDeg e = 0 ↔ e = 0 := by
    constructor
    · intro h
      ext i
      fin_cases i <;> simp [totalDeg] at h ⊢ <;> omega
    · rintro rfl; exact totalDeg_zero
  by_cases he : e = 0
  · subst he
    rw [if_pos totalDeg_zero, if_pos rfl, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · rw [if_neg (mt h0.mp he), if_neg he]

private lemma coeff_mul_of_vanish_lt {R : Type*} [CommRing R] {d0 j : ℕ}
    {g f : MvPowerSeries (Fin 5) R}
    (hf : ∀ e : Fin 5 →₀ ℕ, totalDeg e < d0 → MvPowerSeries.coeff e f = 0)
    {e : Fin 5 →₀ ℕ} (he : totalDeg e = d0 + j) :
    MvPowerSeries.coeff e (g * f) =
      ∑ i ∈ Finset.range (j + 1),
        MvPowerSeries.coeff e (homPart i g * homPart (d0 + (j - i)) f) := by
  rw [MvPowerSeries.coeff_mul]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      MvPowerSeries.coeff e (homPart i g * homPart (d0 + (j - i)) f) =
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal e).filter (fun p => totalDeg p.1 = i),
          MvPowerSeries.coeff p.1 g * MvPowerSeries.coeff p.2 f := by
    intro i hi
    rw [MvPowerSeries.coeff_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdsum : totalDeg p.1 + totalDeg p.2 = d0 + j := by
      rw [← totalDeg_add, hsum, he]
    simp only [coeff_homPart]
    by_cases h1 : totalDeg p.1 = i
    · have h2 : totalDeg p.2 = d0 + (j - i) := by
        have := Finset.mem_range.mp hi; omega
      rw [if_pos h1, if_pos h2, if_pos h1]
    · rw [if_neg h1, zero_mul, if_neg h1]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
  · symm
    apply Finset.sum_subset
    · intro p hp
      obtain ⟨i, _, hp'⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp').1
    · intro p hp hnot
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hdsum : totalDeg p.1 + totalDeg p.2 = d0 + j := by
        rw [← totalDeg_add, hsum, he]
      have hlt : totalDeg p.2 < d0 := by
        by_contra hge
        push_neg at hge
        apply hnot
        rw [Finset.mem_biUnion]
        refine ⟨totalDeg p.1, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
      rw [hf p.2 hlt, mul_zero]
  · intro i1 _ i2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)

private lemma exists_min_totalDeg {k : Type*} [Field k] {p : AuxSeries k} (hp : p ≠ 0) :
    ∃ d0 : ℕ, homPart d0 p ≠ 0 ∧ ∀ e : Fin 5 →₀ ℕ, totalDeg e < d0 → MvPowerSeries.coeff e p = 0 := by
  have hex : ∃ d : ℕ, ∃ e : Fin 5 →₀ ℕ, totalDeg e = d ∧ MvPowerSeries.coeff e p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    ext e
    exact h (totalDeg e) e rfl
  let d0 := Nat.find hex
  have hd0 := Nat.find_spec hex
  refine ⟨d0, ?_, ?_⟩
  · obtain ⟨e, he_deg, he_ne⟩ := hd0
    intro h0
    have := congr_arg (MvPowerSeries.coeff e) h0
    rw [coeff_homPart, if_pos he_deg, map_zero] at this
    exact he_ne this
  · intro e hlt
    by_contra hne
    exact Nat.find_min hex hlt ⟨e, rfl, hne⟩

private lemma totalDeg_ge_of_nonunit {k : Type*} [Field k] {p : AuxSeries k} (hp : ¬ IsUnit p) :
    MvPowerSeries.coeff 0 p = 0 := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hp
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hp]

private lemma min_totalDeg_mul {k : Type*} [Field k] {f g : AuxSeries k} {d1 d2 : ℕ}
    (hf : ∀ e, totalDeg e < d1 → MvPowerSeries.coeff e f = 0)
    (hg : ∀ e, totalDeg e < d2 → MvPowerSeries.coeff e g = 0) :
    ∀ e, totalDeg e < d1 + d2 → MvPowerSeries.coeff e (f * g) = 0 := by
  intro e he
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hd : totalDeg p.1 + totalDeg p.2 = totalDeg e := by rw [← totalDeg_add, hsum]
  by_cases h1 : totalDeg p.1 < d1
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

private lemma min_totalDeg_pow {k : Type*} [Field k] {p : AuxSeries k} (hp : ¬ IsUnit p) :
    ∀ n : ℕ, ∀ e : Fin 5 →₀ ℕ, totalDeg e < n → MvPowerSeries.coeff e (p ^ n) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, e, he => by
    rw [pow_succ']
    refine min_totalDeg_mul (d1 := 1) (d2 := n) ?_ (min_totalDeg_pow hp n) e (by omega)
    intro e1 he1
    have h0 : e1 = 0 := by
      ext i; fin_cases i <;> simp [totalDeg] at he1 ⊢ <;> omega
    subst h0
    exact totalDeg_ge_of_nonunit hp

private lemma exists_max_prime_pow_dvd {k : Type*} [Field k] {p f : AuxSeries k}
    (hp : Prime p) (hf : f ≠ 0) (hdvd : p ∣ f) :
    ∃ (n : ℕ) (h : AuxSeries k), 1 ≤ n ∧ f = p ^ n * h ∧ ¬ p ∣ h := by
  obtain ⟨d0, hd0_ne, _⟩ := exists_min_totalDeg hf
  have hbound : ∀ n : ℕ, p ^ n ∣ f → n ≤ d0 := by
    intro n hn
    by_contra hgt
    push_neg at hgt
    obtain ⟨q, rfl⟩ := hn
    apply hd0_ne
    ext e
    rw [coeff_homPart, map_zero]
    split_ifs with he
    · refine min_totalDeg_mul (d1 := n) (d2 := 0) (min_totalDeg_pow hp.not_unit n)
        (fun _ h => absurd h (Nat.not_lt_zero _)) e (by omega)
    · rfl
  let S : Finset ℕ := (Finset.range (d0 + 1)).filter fun n => p ^ n ∣ f
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hbound 1 (by simpa using hdvd); omega), by simpa using hdvd⟩⟩
  let n := S.max' hS
  have hn_mem := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hn_ge : 1 ≤ n := Finset.le_max' S 1 (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hbound 1 (by simpa using hdvd); omega), by simpa using hdvd⟩)
  obtain ⟨h, hfh⟩ := hn_mem.2
  refine ⟨n, h, hn_ge, hfh, ?_⟩
  rintro ⟨h', rfl⟩
  have hn1_dvd : p ^ (n + 1) ∣ f := ⟨h', by rw [hfh, pow_succ]; ring⟩
  have hn1_le : n + 1 ≤ d0 := hbound (n + 1) hn1_dvd
  have hn1_mem : n + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn1_dvd⟩
  have := Finset.le_max' S (n + 1) hn1_mem
  omega

/-- Unit `1 + X` in `PowerSeries k`. -/
private noncomputable def onePlusXUnit (k : Type*) [Field k] : (PowerSeries k)ˣ :=
  (show IsUnit (1 + PowerSeries.X : PowerSeries k) from
    PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [map_add, map_one, PowerSeries.constantCoeff_X, add_zero]; exact isUnit_one)).unit

private lemma onePlusXUnit_val (k : Type*) [Field k] :
    (onePlusXUnit k : PowerSeries k) = 1 + PowerSeries.X := by
  unfold onePlusXUnit
  exact IsUnit.unit_spec _

private noncomputable def scaleFun (k : Type*) [Field k] (f : AuxSeries k) :
    MvPowerSeries (Fin 5) (PowerSeries k) :=
  fun e => ((onePlusXUnit k ^ monomialWeight e : (PowerSeries k)ˣ) : PowerSeries k) *
    PowerSeries.C (MvPowerSeries.coeff e f)

/-- The formal `G_m`-scaling ring homomorphism
`AuxSeries k →+* MvPowerSeries (Fin 5) (PowerSeries k)` multiplying each monomial `e`
by `(1 + s) ^ (monomialWeight e)`. -/
private noncomputable def scaleHom (k : Type*) [Field k] :
    AuxSeries k →+* MvPowerSeries (Fin 5) (PowerSeries k) where
  toFun := scaleFun k
  map_one' := MvPowerSeries.ext fun e => by
    change ((onePlusXUnit k ^ monomialWeight e : (PowerSeries k)ˣ) : PowerSeries k) *
      PowerSeries.C (MvPowerSeries.coeff e (1 : AuxSeries k)) =
      MvPowerSeries.coeff e (1 : MvPowerSeries (Fin 5) (PowerSeries k))
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp [monomialWeight]
    · simp
  map_zero' := MvPowerSeries.ext fun e => by
    change ((onePlusXUnit k ^ monomialWeight e : (PowerSeries k)ˣ) : PowerSeries k) *
      PowerSeries.C (MvPowerSeries.coeff e (0 : AuxSeries k)) =
      MvPowerSeries.coeff e (0 : MvPowerSeries (Fin 5) (PowerSeries k))
    simp
  map_add' f g := MvPowerSeries.ext fun e => by
    change ((onePlusXUnit k ^ monomialWeight e : (PowerSeries k)ˣ) : PowerSeries k) *
      PowerSeries.C (MvPowerSeries.coeff e (f + g)) =
      MvPowerSeries.coeff e (scaleFun k f + scaleFun k g)
    rw [map_add, map_add, map_add, mul_add]
    rfl
  map_mul' f g := MvPowerSeries.ext fun e => by
    change ((onePlusXUnit k ^ monomialWeight e : (PowerSeries k)ˣ) : PowerSeries k) *
      PowerSeries.C (MvPowerSeries.coeff e (f * g)) =
      MvPowerSeries.coeff e (scaleFun k f * scaleFun k g)
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← hsum, monomialWeight_add, zpow_add, Units.val_mul, map_mul]
    change _ = (((onePlusXUnit k ^ monomialWeight p.1 : (PowerSeries k)ˣ) : PowerSeries k) *
      PowerSeries.C (MvPowerSeries.coeff p.1 f)) *
      (((onePlusXUnit k ^ monomialWeight p.2 : (PowerSeries k)ˣ) : PowerSeries k) *
      PowerSeries.C (MvPowerSeries.coeff p.2 g))
    ring

private lemma coeff_scaleHom {k : Type*} [Field k] (f : AuxSeries k) (e : Fin 5 →₀ ℕ) :
    MvPowerSeries.coeff e (scaleHom k f) =
      ((onePlusXUnit k ^ monomialWeight e : (PowerSeries k)ˣ) : PowerSeries k) *
        PowerSeries.C (MvPowerSeries.coeff e f) := rfl

private lemma scaleHom_eq_map_C_of_balanced {k : Type*} [Field k] {f : AuxSeries k}
    (hf : IsBalanced f) :
    scaleHom k f = MvPowerSeries.map PowerSeries.C f :=
  MvPowerSeries.ext fun e => by
    rw [coeff_scaleHom, MvPowerSeries.coeff_map]
    by_cases h0 : MvPowerSeries.coeff e f = 0
    · simp [h0]
    · rw [hf e h0, zpow_zero, Units.val_one, one_mul]

private noncomputable def swapToFun (k : Type*) [CommRing k]
    (F : MvPowerSeries (Fin 5) (PowerSeries k)) : PowerSeries (AuxSeries k) :=
  PowerSeries.mk fun r => (fun e => PowerSeries.coeff r (MvPowerSeries.coeff e F) : AuxSeries k)

private noncomputable def swapInvFun (k : Type*) [CommRing k]
    (G : PowerSeries (AuxSeries k)) : MvPowerSeries (Fin 5) (PowerSeries k) :=
  fun e => PowerSeries.mk fun r => MvPowerSeries.coeff e (PowerSeries.coeff r G)

private lemma coeff_swapToFun {k : Type*} [CommRing k]
    (F : MvPowerSeries (Fin 5) (PowerSeries k)) (r : ℕ) (e : Fin 5 →₀ ℕ) :
    MvPowerSeries.coeff e (PowerSeries.coeff r (swapToFun k F)) =
      PowerSeries.coeff r (MvPowerSeries.coeff e F) :=
  congr_arg (MvPowerSeries.coeff e)
    (PowerSeries.coeff_mk r
      (fun r : ℕ => (fun e => PowerSeries.coeff r (MvPowerSeries.coeff e F) : AuxSeries k)))

private lemma coeff_swapInvFun {k : Type*} [CommRing k]
    (G : PowerSeries (AuxSeries k)) (e : Fin 5 →₀ ℕ) (r : ℕ) :
    PowerSeries.coeff r (MvPowerSeries.coeff e (swapInvFun k G)) =
      MvPowerSeries.coeff e (PowerSeries.coeff r G) := by
  change PowerSeries.coeff r (PowerSeries.mk fun r' => MvPowerSeries.coeff e (PowerSeries.coeff r' G)) = _
  rw [PowerSeries.coeff_mk]

/-- Ring equivalence `MvPowerSeries (Fin 5) (PowerSeries k) ≃+* PowerSeries (AuxSeries k)`
swapping the `Fin 5` monomial exponent and the univariate power series index. -/
private noncomputable def swapPowerSeriesEquiv (k : Type*) [CommRing k] :
    MvPowerSeries (Fin 5) (PowerSeries k) ≃+* PowerSeries (AuxSeries k) where
  toFun := swapToFun k
  invFun := swapInvFun k
  left_inv F := MvPowerSeries.ext fun e => PowerSeries.ext fun r => by
    rw [coeff_swapInvFun, coeff_swapToFun]
  right_inv G := PowerSeries.ext fun r => MvPowerSeries.ext fun e => by
    rw [coeff_swapToFun, coeff_swapInvFun]
  map_add' F1 F2 := PowerSeries.ext fun r => MvPowerSeries.ext fun e => by
    rw [map_add, map_add, coeff_swapToFun, coeff_swapToFun, coeff_swapToFun, map_add, map_add]
  map_mul' F1 F2 := PowerSeries.ext fun r => MvPowerSeries.ext fun e => by
    rw [coeff_swapToFun, PowerSeries.coeff_mul, map_sum, MvPowerSeries.coeff_mul, map_sum]
    have hlhs : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
        PowerSeries.coeff r (MvPowerSeries.coeff p.1 F1 * MvPowerSeries.coeff p.2 F2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal r,
          PowerSeries.coeff q.1 (MvPowerSeries.coeff p.1 F1) *
          PowerSeries.coeff q.2 (MvPowerSeries.coeff p.2 F2) := by
      apply Finset.sum_congr rfl
      intro p _
      exact PowerSeries.coeff_mul r (MvPowerSeries.coeff p.1 F1) (MvPowerSeries.coeff p.2 F2)
    rw [hlhs, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [coeff_swapToFun, coeff_swapToFun]

private lemma swapPowerSeriesEquiv_map_C {k : Type*} [CommRing k] (f : AuxSeries k) :
    swapPowerSeriesEquiv k (MvPowerSeries.map PowerSeries.C f) = PowerSeries.C f :=
  PowerSeries.ext fun r => MvPowerSeries.ext fun e => by
    change MvPowerSeries.coeff e (PowerSeries.coeff r (swapToFun k (MvPowerSeries.map PowerSeries.C f))) = _
    rw [coeff_swapToFun, MvPowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs with hr
    · rfl
    · simp

private lemma prime_powerSeries_C {A : Type*} [CommRing A] {p : A} (hp : Prime p) :
    Prime (PowerSeries.C p : PowerSeries A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    exact hp.ne_zero (by simpa using congr_arg PowerSeries.constantCoeff h0)
  · intro hu
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C] at hu
    exact hp.not_unit hu
  · intro g h hdvd
    by_contra hneither
    push_neg at hneither
    obtain ⟨hg, hh⟩ := hneither
    have hex_g : ∃ i : ℕ, ¬ p ∣ PowerSeries.coeff i g := by
      by_contra hall
      push_neg at hall
      apply hg
      refine ⟨PowerSeries.mk fun i => (hall i).choose, ?_⟩
      ext i
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      exact (hall i).choose_spec
    have hex_h : ∃ j : ℕ, ¬ p ∣ PowerSeries.coeff j h := by
      by_contra hall
      push_neg at hall
      apply hh
      refine ⟨PowerSeries.mk fun j => (hall j).choose, ?_⟩
      ext j
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      exact (hall j).choose_spec
    let i0 := Nat.find hex_g
    let j0 := Nat.find hex_h
    have hi0 : ¬ p ∣ PowerSeries.coeff i0 g := Nat.find_spec hex_g
    have hj0 : ¬ p ∣ PowerSeries.coeff j0 h := Nat.find_spec hex_h
    obtain ⟨q, hq⟩ := hdvd
    have hcoeff := congr_arg (PowerSeries.coeff (i0 + j0)) hq
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul] at hcoeff
    have hdvd_sum : p ∣ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0),
        PowerSeries.coeff x.1 g * PowerSeries.coeff x.2 h :=
      ⟨PowerSeries.coeff (i0 + j0) q, hcoeff⟩
    have hdvd_other : p ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (i0 + j0)).erase (i0, j0),
        PowerSeries.coeff x.1 g * PowerSeries.coeff x.2 h := by
      apply Finset.dvd_sum
      intro x hx
      have hne : x ≠ (i0, j0) := (Finset.mem_erase.mp hx).1
      have hsum : x.1 + x.2 = i0 + j0 :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      by_cases h1 : x.1 < i0
      · have hd : p ∣ PowerSeries.coeff x.1 g := by
          by_contra hnd; exact Nat.find_min hex_g h1 hnd
        exact dvd_mul_of_dvd_left hd _
      · have h2 : x.2 < j0 := by
          by_contra hge
          apply hne
          ext <;> omega
        have hd : p ∣ PowerSeries.coeff x.2 h := by
          by_contra hnd; exact Nat.find_min hex_h h2 hnd
        exact dvd_mul_of_dvd_right hd _
    have hmem : (i0, j0) ∈ Finset.HasAntidiagonal.antidiagonal (i0 + j0) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem] at hdvd_sum
    have hdvd_prod : p ∣ PowerSeries.coeff i0 g * PowerSeries.coeff j0 h :=
      (dvd_add_left hdvd_other).mp hdvd_sum
    rcases hp.dvd_or_dvd hdvd_prod with h1 | h2
    · exact hi0 h1
    · exact hj0 h2

private lemma scaleHom_dvd_of_prime_dvd_balanced {k : Type*} [Field k] {p f : AuxSeries k}
    (hp : Prime p) (hf_bal : IsBalanced f) (hf_ne : f ≠ 0) (hdvd : p ∣ f) :
    MvPowerSeries.map PowerSeries.C p ∣ scaleHom k p := by
  obtain ⟨n, h, hn, hfh, hp_ndvd_h⟩ := exists_max_prime_pow_dvd hp hf_ne hdvd
  have hmap_prime : Prime (MvPowerSeries.map PowerSeries.C p) := by
    rw [← MulEquiv.prime_iff (swapPowerSeriesEquiv k).toMulEquiv]
    change Prime (swapPowerSeriesEquiv k (MvPowerSeries.map PowerSeries.C p))
    rw [swapPowerSeriesEquiv_map_C]
    exact prime_powerSeries_C hp
  have heq : MvPowerSeries.map PowerSeries.C p ^ n * MvPowerSeries.map PowerSeries.C h =
      scaleHom k p ^ n * scaleHom k h := by
    rw [← map_pow, ← map_mul, ← hfh, ← scaleHom_eq_map_C_of_balanced hf_bal, hfh, map_mul, map_pow]
  have hdvd_prod : MvPowerSeries.map PowerSeries.C p ∣ scaleHom k p ^ n * scaleHom k h := by
    refine ⟨MvPowerSeries.map PowerSeries.C p ^ (n - 1) * MvPowerSeries.map PowerSeries.C h, ?_⟩
    rw [← heq, ← mul_assoc, ← pow_succ']
    congr 2
    omega
  have hndvd_h : ¬ MvPowerSeries.map PowerSeries.C p ∣ scaleHom k h := by
    rintro ⟨Q, hQ⟩
    -- Evaluate at `s = 0` via `MvPowerSeries.map PowerSeries.constantCoeff`
    have heval := congr_arg (MvPowerSeries.map PowerSeries.constantCoeff) hQ
    have h1 : MvPowerSeries.map PowerSeries.constantCoeff (scaleHom k h) = h := by
      ext e
      rw [MvPowerSeries.coeff_map, coeff_scaleHom, map_mul, PowerSeries.constantCoeff_C]
      have hu : PowerSeries.constantCoeff
          ((onePlusXUnit k ^ monomialWeight e : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
        have hcc : PowerSeries.constantCoeff (onePlusXUnit k : PowerSeries k) = 1 := by
          rw [onePlusXUnit_val]; simp
        have hz : ∀ m : ℤ, PowerSeries.constantCoeff
            ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
          intro m
          have hhom : ((PowerSeries.constantCoeff (R := k)).toMonoidHom.comp
              (Units.coeHom (PowerSeries k))) (onePlusXUnit k ^ m) = 1 := by
            rw [map_zpow]
            change (PowerSeries.constantCoeff (onePlusXUnit k : PowerSeries k)) ^ m = 1
            rw [hcc, one_zpow]
          exact hhom
        exact hz _
      rw [hu, one_mul]
    have h2 : MvPowerSeries.map PowerSeries.constantCoeff (MvPowerSeries.map PowerSeries.C p) = p := by
      ext e
      simp
    rw [h1, map_mul, h2] at heval
    exact hp_ndvd_h ⟨MvPowerSeries.map PowerSeries.constantCoeff Q, heval⟩
  rcases hmap_prime.dvd_or_dvd hdvd_prod with hpow | hh
  · exact hmap_prime.dvd_of_dvd_pow hpow
  · exact absurd hh hndvd_h

/-- Linear independence of `fun n : ℤ => (1 + X)^n` in `PowerSeries k` over any field `k`. -/
private lemma linearIndependent_onePlusX_zpow (k : Type*) [Field k] :
    LinearIndependent k (fun n : ℤ =>
      ((onePlusXUnit k ^ n : (PowerSeries k)ˣ) : PowerSeries k)) := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_cases hs : s.Nonempty
  · let m0 : ℤ := s.min' hs
    -- Multiply `hsum` by `(1 + X)^(-m0)` to clear all negative powers into polynomials `k[X]`.
    have hmul : ∑ j ∈ s, g j • (((onePlusXUnit k ^ (j - m0) : (PowerSeries k)ˣ) : PowerSeries k)) = 0 := by
      have h1 := congr_arg (fun x : PowerSeries k =>
        ((onePlusXUnit k ^ (-m0) : (PowerSeries k)ˣ) : PowerSeries k) * x) hsum
      rw [mul_zero, Finset.mul_sum] at h1
      rw [← h1]
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.smul_def, Algebra.smul_def]
      have hz : ((onePlusXUnit k ^ (-m0) : (PowerSeries k)ˣ) : PowerSeries k) *
          ((onePlusXUnit k ^ j : (PowerSeries k)ˣ) : PowerSeries k) =
          ((onePlusXUnit k ^ (j - m0) : (PowerSeries k)ˣ) : PowerSeries k) := by
        rw [← Units.val_mul, ← zpow_add, add_comm, sub_eq_add_neg]
      rw [← hz]
      ring
    -- Express as a polynomial in `k[X]` evaluated at `1 + X`
    let P : Polynomial k := ∑ j ∈ s, Polynomial.C (g j) * (1 + Polynomial.X) ^ (j - m0).toNat
    have hP_coe : (P : PowerSeries k) = 0 := by
      rw [← hmul]
      change Polynomial.coeToPowerSeries.ringHom P = _
      simp only [P, map_sum, map_mul, map_pow, map_add, map_one]
      apply Finset.sum_congr rfl
      intro j hj
      have hjge : 0 ≤ j - m0 := sub_nonneg.mpr (Finset.min'_le s j hj)
      rw [Algebra.smul_def]
      have hC : Polynomial.coeToPowerSeries.ringHom (Polynomial.C (g j)) = algebraMap k (PowerSeries k) (g j) := by
        change ((Polynomial.C (g j) : Polynomial k) : PowerSeries k) = PowerSeries.C (g j)
        exact Polynomial.coe_C (g j)
      have hX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial k) = PowerSeries.X :=
        Polynomial.coe_X
      rw [hC, hX]
      congr 1
      have hpow : ((onePlusXUnit k ^ (j - m0) : (PowerSeries k)ˣ) : PowerSeries k) =
          (1 + PowerSeries.X) ^ (j - m0).toNat := by
        have heq : j - m0 = ((j - m0).toNat : ℤ) := (Int.toNat_of_nonneg hjge).symm
        conv_lhs => rw [heq]
        rw [zpow_natCast, Units.val_pow_eq_pow_val, onePlusXUnit_val]
      exact hpow.symm
    have hP0 : P = 0 := Polynomial.ext fun n => by
      have := congr_arg (PowerSeries.coeff n) hP_coe
      simpa [Polynomial.coeff_coe] using this
    -- Compose `P` with `X - 1` so `(1 + X)` becomes `X`!
    have hcomp : P.comp (Polynomial.X - 1) = 0 := by rw [hP0, Polynomial.zero_comp]
    have hcomp_eq : P.comp (Polynomial.X - 1) =
        ∑ j ∈ s, Polynomial.C (g j) * Polynomial.X ^ (j - m0).toNat := by
      simp only [P, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
      apply Finset.sum_congr rfl
      intro j _
      have : (1 : Polynomial k) + (Polynomial.X - 1) = Polynomial.X := by ring
      rw [this]
    rw [hcomp_eq] at hcomp
    have hc := congr_arg (fun q : Polynomial k => q.coeff (i - m0).toNat) hcomp
    rw [Polynomial.coeff_zero, Polynomial.finset_sum_coeff] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa [Polynomial.coeff_C_mul_X_pow] using hc
    · intro j hj hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro heq
      apply hne
      have hi_ge : 0 ≤ i - m0 := sub_nonneg.mpr (Finset.min'_le s i hi)
      have hj_ge : 0 ≤ j - m0 := sub_nonneg.mpr (Finset.min'_le s j hj)
      omega
    · intro hnot; exact absurd hi hnot
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs; exact (Finset.notMem_empty i hi).elim

/-- Gram-Schmidt extraction of finite-support coordinate functionals separating a finite
linearly independent family in `PowerSeries k`. -/
private lemma exists_dual_coord_functional {k ι : Type*} [Field k]
    (s : Finset ι) (v : ι → PowerSeries k)
    (hli : LinearIndependent k (fun i : s => v i)) :
    ∀ i0 ∈ s, ∃ (R : Finset ℕ) (α : ℕ → k),
      ∀ i ∈ s, ∑ r ∈ R, α r * PowerSeries.coeff r (v i) = if i = i0 then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro i0 hi0; exact (Finset.notMem_empty i0 hi0).elim
  | @insert a s ha ih =>
    have hli_s : LinearIndependent k (fun i : s => v i) := by
      refine hli.comp (fun i : s => ⟨i.1, Finset.mem_insert_of_mem i.2⟩) ?_
      intro x y hxy; exact Subtype.ext (by simpa using congr_arg Subtype.val hxy)
    have hih := ih hli_s
    let R_old : ∀ j : s, Finset ℕ := fun j => (hih j.1 j.2).choose
    let α_old : ∀ j : s, ℕ → k := fun j => (hih j.1 j.2).choose_spec.choose
    have hspec : ∀ (j : s) (i : ι), i ∈ s →
        ∑ r ∈ R_old j, α_old j r * PowerSeries.coeff r (v i) = if i = j.1 then 1 else 0 :=
      fun j => (hih j.1 j.2).choose_spec.choose_spec
    let c : s → k := fun j => ∑ r ∈ R_old j, α_old j r * PowerSeries.coeff r (v a)
    let w : PowerSeries k := v a - ∑ j : s, c j • v j.1
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hlin := (linearIndependent_iff'.mp hli) Finset.univ
        (fun x : (insert a s : Finset ι) =>
          if hx : x.1 = a then (1 : k) else - c ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩)
      have hsum0 : ∑ x : (insert a s : Finset ι),
          (if hx : x.1 = a then (1 : k) else - c ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩) •
          v x.1 = 0 := by
        rw [Finset.sum_coe_sort_eq_attach]
        let emb : (s : Finset ι) ↪ (insert a s : Finset ι) :=
          ⟨fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
            fun x y h => by injection h with h'; exact Subtype.ext h'⟩
        have hpart : (insert a s).attach =
            insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map emb) := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map,
            Subtype.mk.injEq, true_iff]
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨x, hxs⟩, trivial, rfl⟩
        have hnot : (⟨a, Finset.mem_insert_self a s⟩ : (insert a s : Finset ι)) ∉
            s.attach.map emb := by
          intro hmem
          rw [Finset.mem_map] at hmem
          obtain ⟨⟨x, hxs⟩, _, hx⟩ := hmem
          have hxa : x = a := congr_arg Subtype.val hx
          exact ha (hxa ▸ hxs)
        rw [hpart, Finset.sum_insert hnot, Finset.sum_map]
        have hfirst : (if hx : (⟨a, Finset.mem_insert_self a s⟩ : (insert a s : Finset ι)).1 = a then
            (1 : k) else - c ⟨a, (Finset.mem_insert.mp (Finset.mem_insert_self a s)).resolve_left hx⟩) •
            v a = v a := by
          rw [dif_pos rfl, one_smul]
        have h2 : ∑ x ∈ s.attach,
            (if hx : (emb x).1 = a then (1 : k) else - c ⟨(emb x).1, (Finset.mem_insert.mp
              (emb x).2).resolve_left hx⟩) • v (emb x).1 =
            - ∑ j : s, c j • v j.1 := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_coe_sort_eq_attach]
          apply Finset.sum_congr rfl
          intro x _
          have hx_ne : (emb x).1 ≠ a := fun h => ha (h ▸ x.2)
          rw [dif_neg hx_ne, neg_smul]
          rfl
        rw [hfirst, h2, ← sub_eq_add_neg]
        exact hw0
      have h10 := hlin hsum0 ⟨a, Finset.mem_insert_self a s⟩ (Finset.mem_univ _)
      simp at h10
    have hex_r0 : ∃ r0 : ℕ, PowerSeries.coeff r0 w ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hw_ne (PowerSeries.ext hall)
    obtain ⟨r0, hr0⟩ := hex_r0
    let R_all : Finset ℕ := insert r0 (Finset.univ.biUnion fun j : s => R_old j)
    let eval_a : ℕ → k := fun r =>
      (PowerSeries.coeff r0 w)⁻¹ *
        ((if r = r0 then (1 : k) else 0) -
          ∑ j : s, PowerSeries.coeff r0 (v j.1) * (if r ∈ R_old j then α_old j r else 0))
    have heval_a : ∀ i ∈ insert a s,
        ∑ r ∈ R_all, eval_a r * PowerSeries.coeff r (v i) = if i = a then 1 else 0 := by
      intro i hi
      have hsum_expand : ∑ r ∈ R_all, eval_a r * PowerSeries.coeff r (v i) =
          (PowerSeries.coeff r0 w)⁻¹ *
            (PowerSeries.coeff r0 (v i) -
              ∑ j : s, PowerSeries.coeff r0 (v j.1) *
                ∑ r ∈ R_old j, α_old j r * PowerSeries.coeff r (v i)) := by
        simp only [eval_a, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp only [sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single r0]
          · simp
          · intro r _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_insert_self r0 _) hnot
        · simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          simp only [mul_assoc, ← Finset.mul_sum]
          congr 1
          have hsub : R_old j ⊆ R_all :=
            Finset.Subset.trans (Finset.subset_biUnion_of_mem _ (Finset.mem_univ j))
              (Finset.subset_insert r0 _)
          rw [← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl
            intro r hr; rw [if_pos hr]
          · intro r _ hr; rw [if_neg hr, zero_mul]
      rw [hsum_expand]
      rcases Finset.mem_insert.mp hi with hia | his
      · rw [hia, if_pos rfl]
        have hw_coeff : PowerSeries.coeff r0 w =
            PowerSeries.coeff r0 (v a) - ∑ j : s, PowerSeries.coeff r0 (v j.1) * c j := by
          simp only [w, map_sub, map_sum, PowerSeries.coeff_smul, smul_eq_mul, mul_comm]
        rw [← hw_coeff, inv_mul_cancel₀ hr0]
      · have hne : i ≠ a := fun h => ha (h ▸ his)
        rw [if_neg hne]
        have hinner : ∑ j : s, PowerSeries.coeff r0 (v j.1) *
            ∑ r ∈ R_old j, α_old j r * PowerSeries.coeff r (v i) =
            PowerSeries.coeff r0 (v i) := by
          rw [Finset.sum_eq_single (⟨i, his⟩ : s)]
          · rw [hspec ⟨i, his⟩ i his, if_pos rfl, mul_one]
          · intro j _ hne_j
            rw [hspec j i his, if_neg (fun h => hne_j (Subtype.ext h.symm)), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hinner, sub_self, mul_zero]
    intro i0 hi0
    rcases Finset.mem_insert.mp hi0 with hi0a | hi0s
    · rw [hi0a]; exact ⟨R_all, eval_a, heval_a⟩
    · let j0 : s := ⟨i0, hi0s⟩
      let eval_j0 : ℕ → k := fun r =>
        (if r ∈ R_old j0 then α_old j0 r else 0) - c j0 * eval_a r
      refine ⟨R_all, eval_j0, fun i hi => ?_⟩
      have hsub : R_old j0 ⊆ R_all :=
        Finset.Subset.trans (Finset.subset_biUnion_of_mem _ (Finset.mem_univ j0))
          (Finset.subset_insert r0 _)
      have h1 : ∑ r ∈ R_all, eval_j0 r * PowerSeries.coeff r (v i) =
          (∑ r ∈ R_old j0, α_old j0 r * PowerSeries.coeff r (v i)) -
          c j0 * (∑ r ∈ R_all, eval_a r * PowerSeries.coeff r (v i)) := by
        simp only [eval_j0, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl; intro r hr; rw [if_pos hr]
        · intro r _ hr; rw [if_neg hr, zero_mul]
      rw [h1, heval_a i hi]
      rcases Finset.mem_insert.mp hi with hia | his
      · have hne : a ≠ i0 := fun h => ha (h ▸ hi0s)
        rw [hia, if_pos rfl, mul_one, if_neg hne]
        exact sub_self (c j0)
      · have hne : i ≠ a := fun h => ha (h ▸ his)
        rw [if_neg hne, mul_zero, sub_zero]
        exact hspec j0 i his

/-- Weight-homogeneity of prime factors of balanced power series (valid in every characteristic):
if `p` is prime in `k[[a, b, c, d, t]]` and divides a nonzero balanced series `f`, then `p` is
associate in `k[[a, b, c, d, t]]` to a weight-homogeneous power series `q` of some weight `m`. -/
private lemma exists_weightHomogeneous_associated_of_prime_dvd_balanced {k : Type*} [Field k]
    {p f : AuxSeries k} (hp : Prime p) (hf_bal : IsBalanced f) (hf_ne : f ≠ 0) (hdvd : p ∣ f) :
    ∃ (m : ℤ) (q : AuxSeries k), Associated p q ∧ IsWeightHomogeneous m q := by
  have hscale_p : MvPowerSeries.map PowerSeries.C p ∣ scaleHom k p :=
    scaleHom_dvd_of_prime_dvd_balanced hp hf_bal hf_ne hdvd
  obtain ⟨d0, hd0_ne, hd0_min⟩ := exists_min_totalDeg hp.ne_zero
  -- Step 1: Show the lowest-degree form `homPart d0 p` has pure weight `m`
  obtain ⟨e0, he0_deg, he0_ne⟩ : ∃ e0 : Fin 5 →₀ ℕ, totalDeg e0 = d0 ∧ MvPowerSeries.coeff e0 p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hd0_ne
    ext e
    rw [coeff_homPart, map_zero]
    split_ifs with he
    · exact h e he
    · rfl
  let m : ℤ := monomialWeight e0
  have hbase_wt : ∀ e : Fin 5 →₀ ℕ, totalDeg e = d0 → MvPowerSeries.coeff e p ≠ 0 →
      monomialWeight e = m := by
    obtain ⟨U, hU⟩ := hscale_p
    have hcoeff_d0 : ∀ e : Fin 5 →₀ ℕ, totalDeg e = d0 →
        MvPowerSeries.coeff e (scaleHom k p) =
          MvPowerSeries.constantCoeff U * PowerSeries.C (MvPowerSeries.coeff e p) := by
      intro e he
      rw [hU, mul_comm, coeff_mul_of_vanish_lt (d0 := d0) (j := 0)
        (fun e' he' => by rw [MvPowerSeries.coeff_map, hd0_min e' he', map_zero]) (by omega)]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, add_zero, homPart_zero_eq_C,
        MvPowerSeries.coeff_C_mul, coeff_homPart, if_pos he, MvPowerSeries.coeff_map]
    have hU0 : MvPowerSeries.constantCoeff U =
        ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k) := by
      have h0 := hcoeff_d0 e0 he0_deg
      rw [coeff_scaleHom] at h0
      have hC_ne : PowerSeries.C (MvPowerSeries.coeff e0 p) ≠ 0 :=
        fun h => he0_ne (PowerSeries.C_injective (by simpa using h))
      exact mul_right_cancel₀ hC_ne h0.symm
    intro e he hne
    have h1 := hcoeff_d0 e he
    rw [coeff_scaleHom, hU0] at h1
    have hC_ne : PowerSeries.C (MvPowerSeries.coeff e p) ≠ 0 :=
      fun h => hne (PowerSeries.C_injective (by simpa using h))
    have hz := mul_right_cancel₀ hC_ne h1
    -- Linear independence of `(1 + X)^n` implies `monomialWeight e = m`
    by_contra hne_w
    have hli := linearIndependent_iff'.mp (linearIndependent_onePlusX_zpow k)
      ({monomialWeight e, m} : Finset ℤ)
      (fun z => if z = m then (-1 : k) else 1)
    have h0 : ∑ z ∈ ({monomialWeight e, m} : Finset ℤ),
        (if z = m then (-1 : k) else 1) • ((onePlusXUnit k ^ z : (PowerSeries k)ˣ) : PowerSeries k) = 0 := by
      rw [Finset.sum_pair hne_w, if_neg hne_w, if_pos rfl, one_smul, neg_smul, one_smul, hz,
        add_neg_cancel]
    have := hli h0 m (by simp)
    rw [if_pos rfl] at this
    exact neg_ne_zero.mpr one_ne_zero this
  -- Step 2: Inductive step: given `w_j` with `constantCoeff w_j = 1` such that `w_j * p` has pure
  -- weight `m` in all total degrees `≤ d0 + j`, construct homogeneous `δ` of degree `j + 1` so
  -- `(w_j + δ) * p` has pure weight `m` in all total degrees `≤ d0 + j + 1`.
  have hstep : ∀ (j : ℕ) (w : AuxSeries k),
      MvPowerSeries.constantCoeff w = 1 →
      (∀ e : Fin 5 →₀ ℕ, totalDeg e ≤ d0 + j → MvPowerSeries.coeff e (w * p) ≠ 0 →
        monomialWeight e = m) →
      ∃ δ : AuxSeries k, (∀ e : Fin 5 →₀ ℕ, totalDeg e ≠ j + 1 → MvPowerSeries.coeff e δ = 0) ∧
        (∀ e : Fin 5 →₀ ℕ, totalDeg e ≤ d0 + (j + 1) →
          MvPowerSeries.coeff e ((w + δ) * p) ≠ 0 → monomialWeight e = m) := by
    intro j w hw1 hw_wt
    let q : AuxSeries k := w * p
    have hw_unit : IsUnit w := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hw1]; exact isUnit_one)
    have hq_min : ∀ e : Fin 5 →₀ ℕ, totalDeg e < d0 → MvPowerSeries.coeff e q = 0 := by
      intro e he
      exact min_totalDeg_mul (d1 := 0) (d2 := d0) (fun _ h => absurd h (Nat.not_lt_zero _))
        hd0_min e (by omega)
    have hq_d0 : homPart d0 q = homPart d0 p := by
      ext e
      simp only [coeff_homPart]
      split_ifs with he
      · rw [coeff_mul_of_vanish_lt hd0_min (j := 0) (by omega)]
        rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, add_zero, homPart_zero_eq_C,
          hw1, map_one, one_mul, coeff_homPart, if_pos he]
      · rfl
    have hq_d0_ne : homPart d0 (MvPowerSeries.map PowerSeries.C q) ≠ 0 := by
      intro h0
      have := congr_arg (MvPowerSeries.coeff e0) h0
      rw [coeff_homPart, if_pos he0_deg, MvPowerSeries.coeff_map, map_zero] at this
      have hce0 : MvPowerSeries.coeff e0 q = MvPowerSeries.coeff e0 p := by
        have := congr_arg (MvPowerSeries.coeff e0) hq_d0
        simpa [coeff_homPart, he0_deg] using this
      rw [hce0] at this
      exact he0_ne (PowerSeries.C_injective (by simpa using this))
    -- `map C q ∣ scaleHom q`
    have hscale_q : MvPowerSeries.map PowerSeries.C q ∣ scaleHom k q := by
      obtain ⟨U, hU⟩ := hscale_p
      obtain ⟨winv, hwinv⟩ := hw_unit.exists_left_inv
      refine ⟨scaleHom k w * MvPowerSeries.map PowerSeries.C winv * U, ?_⟩
      calc scaleHom k q = scaleHom k w * scaleHom k p := map_mul _ w p
        _ = scaleHom k w * (MvPowerSeries.map PowerSeries.C p * U) := by rw [hU]
        _ = MvPowerSeries.map PowerSeries.C (w * p) *
            (scaleHom k w * MvPowerSeries.map PowerSeries.C winv * U) := by
            rw [map_mul]
            have h1 : MvPowerSeries.map PowerSeries.C w * MvPowerSeries.map PowerSeries.C winv = 1 := by
              rw [← map_mul, mul_comm, hwinv, map_one]
            calc scaleHom k w * (MvPowerSeries.map PowerSeries.C p * U)
                = (MvPowerSeries.map PowerSeries.C w * MvPowerSeries.map PowerSeries.C winv) *
                  (scaleHom k w * (MvPowerSeries.map PowerSeries.C p * U)) := by rw [h1, one_mul]
              _ = _ := by ring
    obtain ⟨U, hU⟩ := hscale_q
    -- Show `homPart 0 U = C ((1 + X)^m)` and `homPart i U = 0` for `1 ≤ i ≤ j`
    have hU_low : homPart 0 U = MvPowerSeries.C ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ j → homPart i U = 0 := by
      have hU0 : homPart 0 U = MvPowerSeries.C ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k) := by
        have hmul0 : homPart 0 U * homPart d0 (MvPowerSeries.map PowerSeries.C q) =
            MvPowerSeries.C ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k) *
              homPart d0 (MvPowerSeries.map PowerSeries.C q) := MvPowerSeries.ext fun e => by
          by_cases he : totalDeg e = d0
          · have h1 := congr_arg (MvPowerSeries.coeff e) hU
            rw [mul_comm, coeff_mul_of_vanish_lt (d0 := d0) (j := 0)
              (fun e' he' => by rw [MvPowerSeries.coeff_map, hq_min e' he', map_zero]) (by omega)] at h1
            simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, add_zero] at h1
            rw [← h1, coeff_scaleHom, MvPowerSeries.coeff_C_mul, coeff_homPart, if_pos he,
              MvPowerSeries.coeff_map]
            by_cases hqe : MvPowerSeries.coeff e q = 0
            · simp [hqe]
            · rw [hw_wt e (by omega) hqe]
          · have hzero : ∀ g : MvPowerSeries (Fin 5) (PowerSeries k),
                (∀ e', totalDeg e' ≠ 0 → MvPowerSeries.coeff e' g = 0) →
                MvPowerSeries.coeff e (g * homPart d0 (MvPowerSeries.map PowerSeries.C q)) = 0 := by
              intro g hg
              rw [MvPowerSeries.coeff_mul]
              apply Finset.sum_eq_zero
              intro x hx
              have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
              by_cases h1 : totalDeg x.1 = 0
              · rw [coeff_homPart, if_neg (by
                  have hd := totalDeg_add x.1 x.2
                  rw [hsum] at hd; omega), mul_zero]
              · rw [hg x.1 h1, zero_mul]
            rw [hzero (homPart 0 U) (fun e' he' => by rw [coeff_homPart, if_neg he']),
              hzero _ (fun e' he' => by
                rw [MvPowerSeries.coeff_C, if_neg]
                rintro rfl; exact he' totalDeg_zero)]
        have hsub0 : (homPart 0 U - MvPowerSeries.C ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k)) *
            homPart d0 (MvPowerSeries.map PowerSeries.C q) = 0 := by
          rw [sub_mul, hmul0, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hq_d0_ne)
      refine ⟨hU0, fun i hi1 hij => ?_⟩
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        have hmul_i : homPart i U * homPart d0 (MvPowerSeries.map PowerSeries.C q) = 0 :=
          MvPowerSeries.ext fun e => by
          rw [map_zero]
          by_cases he : totalDeg e = d0 + i
          · have h1 := congr_arg (MvPowerSeries.coeff e) hU
            rw [mul_comm, coeff_mul_of_vanish_lt (d0 := d0) (j := i)
              (fun e' he' => by rw [MvPowerSeries.coeff_map, hq_min e' he', map_zero]) he] at h1
            have hsum_red : ∑ r ∈ Finset.range (i + 1),
                MvPowerSeries.coeff e (homPart r U * homPart (d0 + (i - r))
                  (MvPowerSeries.map PowerSeries.C q)) =
                MvPowerSeries.coeff e (homPart 0 U * homPart (d0 + i)
                  (MvPowerSeries.map PowerSeries.C q)) +
                MvPowerSeries.coeff e (homPart i U * homPart d0
                  (MvPowerSeries.map PowerSeries.C q)) := by
              rw [Finset.sum_range_succ, Nat.sub_self, add_zero]
              congr 1
              rw [Finset.sum_eq_single 0]
              · simp
              · intro r hr hne0
                have hr_lt : r < i := Finset.mem_range.mp hr
                have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hne0
                rw [ih r hr_lt hr1 (by omega), zero_mul, map_zero]
              · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
            rw [hsum_red, hU0] at h1
            have hlhs : MvPowerSeries.coeff e (scaleHom k q) =
                MvPowerSeries.coeff e (MvPowerSeries.C ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k) *
                  homPart (d0 + i) (MvPowerSeries.map PowerSeries.C q)) := by
              rw [coeff_scaleHom, MvPowerSeries.coeff_C_mul, coeff_homPart, if_pos he,
                MvPowerSeries.coeff_map]
              by_cases hqe : MvPowerSeries.coeff e q = 0
              · simp [hqe]
              · rw [hw_wt e (by omega) hqe]
            rw [hlhs] at h1
            exact add_left_cancel (by rw [add_zero]; exact h1.symm)
          · rw [MvPowerSeries.coeff_mul]
            apply Finset.sum_eq_zero
            intro x hx
            have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
            simp only [coeff_homPart]
            split_ifs with h1 h2
            · exfalso
              have hd := totalDeg_add x.1 x.2
              rw [hsum] at hd; omega
            · simp
            · simp
            · simp
        exact (mul_eq_zero.mp hmul_i).resolve_right hq_d0_ne
    -- Degree `d0 + (j + 1)` equation:
    have hdeg_eq : ∀ e : Fin 5 →₀ ℕ, totalDeg e = d0 + (j + 1) →
        (((onePlusXUnit k ^ monomialWeight e : (PowerSeries k)ˣ) : PowerSeries k) -
          ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k)) *
          PowerSeries.C (MvPowerSeries.coeff e q) =
        MvPowerSeries.coeff e (homPart (j + 1) U * homPart d0 (MvPowerSeries.map PowerSeries.C q)) := by
      intro e he
      have h1 := congr_arg (MvPowerSeries.coeff e) hU
      rw [mul_comm, coeff_mul_of_vanish_lt (d0 := d0) (j := j + 1)
        (fun e' he' => by rw [MvPowerSeries.coeff_map, hq_min e' he', map_zero]) he] at h1
      have hsum_red : ∑ r ∈ Finset.range (j + 2),
          MvPowerSeries.coeff e (homPart r U * homPart (d0 + (j + 1 - r))
            (MvPowerSeries.map PowerSeries.C q)) =
          MvPowerSeries.coeff e (homPart 0 U * homPart (d0 + (j + 1))
            (MvPowerSeries.map PowerSeries.C q)) +
          MvPowerSeries.coeff e (homPart (j + 1) U * homPart d0
            (MvPowerSeries.map PowerSeries.C q)) := by
        rw [Finset.sum_range_succ, Nat.sub_self, add_zero]
        congr 1
        rw [Finset.sum_eq_single 0]
        · simp
        · intro r hr hne0
          have hr_le : r ≤ j := by have := Finset.mem_range.mp hr; omega
          have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hne0
          rw [hU_low.2 r hr1 hr_le, zero_mul, map_zero]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      rw [hsum_red, hU_low.1, MvPowerSeries.coeff_C_mul, coeff_homPart, if_pos he,
        MvPowerSeries.coeff_map, coeff_scaleHom] at h1
      rw [sub_mul]
      exact sub_eq_of_eq_add' h1
    -- Extract the `s^r`-coefficient `U_r : AuxSeries k` of `homPart (j + 1) U`
    let Ur : ℕ → AuxSeries k := fun r => fun e =>
      PowerSeries.coeff r (MvPowerSeries.coeff e (homPart (j + 1) U))
    have hUr_deg : ∀ (r : ℕ) (e : Fin 5 →₀ ℕ), totalDeg e ≠ j + 1 →
        MvPowerSeries.coeff e (Ur r) = 0 := by
      intro r e he
      change PowerSeries.coeff r (MvPowerSeries.coeff e (homPart (j + 1) U)) = 0
      rw [coeff_homPart, if_neg he, map_zero]
    -- Weight-`n` component of `homPart (d0 + (j + 1)) q`
    let V : ℤ → AuxSeries k := fun n => fun e =>
      if totalDeg e = d0 + (j + 1) ∧ monomialWeight e = n then MvPowerSeries.coeff e q else 0
    let S_all : Finset ℤ := Finset.Icc (-(d0 + (j + 1) : ℤ)) (d0 + (j + 1) : ℤ)
    let S_ne : Finset ℤ := S_all.erase m
    -- For every `r : ℕ`, `∑ n ∈ S_ne, coeff r ((1+X)^n - (1+X)^m) • V n = Ur r * homPart d0 p`
    have hcoeff_r : ∀ r : ℕ,
        ∑ n ∈ S_ne,
          PowerSeries.coeff r (((onePlusXUnit k ^ n : (PowerSeries k)ˣ) : PowerSeries k) -
            ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k)) • V n =
        Ur r * homPart d0 p := by
      intro r
      ext e
      rw [map_sum]
      by_cases he : totalDeg e = d0 + (j + 1)
      · have h1 := congr_arg (PowerSeries.coeff r) (hdeg_eq e he)
        have hrhs : PowerSeries.coeff r
            (MvPowerSeries.coeff e (homPart (j + 1) U * homPart d0 (MvPowerSeries.map PowerSeries.C q))) =
            MvPowerSeries.coeff e (Ur r * homPart d0 p) := by
          rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [← hq_d0]
          by_cases hx2 : totalDeg x.2 = d0
          · rw [coeff_homPart d0 (MvPowerSeries.map PowerSeries.C q), if_pos hx2,
              coeff_homPart d0 q, if_pos hx2, MvPowerSeries.coeff_map, PowerSeries.coeff_mul_C]
            rfl
          · rw [coeff_homPart d0 (MvPowerSeries.map PowerSeries.C q), if_neg hx2,
              coeff_homPart d0 q, if_neg hx2, mul_zero, mul_zero, map_zero]
        rw [hrhs] at h1
        rw [← h1, PowerSeries.coeff_mul_C]
        have hmem_all : monomialWeight e ∈ S_all := by
          rw [Finset.mem_Icc]
          have hb := abs_monomialWeight_le e
          rw [he] at hb
          push_cast at hb ⊢
          exact hb
        by_cases hwm : monomialWeight e = m
        · rw [hwm, sub_self, map_zero, zero_mul]
          apply Finset.sum_eq_zero
          intro n hn
          have hne_m : n ≠ m := (Finset.mem_erase.mp hn).1
          rw [MvPowerSeries.coeff_smul]
          change _ * (if totalDeg e = d0 + (j + 1) ∧ monomialWeight e = n then _ else 0) = 0
          rw [if_neg (fun h => hne_m (h.2.symm.trans hwm)), mul_zero]
        · rw [Finset.sum_eq_single (monomialWeight e)]
          · rw [MvPowerSeries.coeff_smul]
            change _ * (if totalDeg e = d0 + (j + 1) ∧ monomialWeight e = monomialWeight e then _ else 0) = _
            rw [if_pos ⟨he, rfl⟩]
          · intro n _ hne
            rw [MvPowerSeries.coeff_smul]
            change _ * (if totalDeg e = d0 + (j + 1) ∧ monomialWeight e = n then _ else 0) = 0
            rw [if_neg (fun h => hne h.2.symm), mul_zero]
          · intro hnot
            exact absurd (Finset.mem_erase.mpr ⟨hwm, hmem_all⟩) hnot
      · have hlhs : ∑ n ∈ S_ne, MvPowerSeries.coeff e
            (PowerSeries.coeff r (((onePlusXUnit k ^ n : (PowerSeries k)ˣ) : PowerSeries k) -
              ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k)) • V n) = 0 := by
          apply Finset.sum_eq_zero
          intro n _
          rw [MvPowerSeries.coeff_smul]
          change _ * (if totalDeg e = d0 + (j + 1) ∧ monomialWeight e = n then _ else 0) = 0
          rw [if_neg (fun h => he h.1), mul_zero]
        rw [hlhs]
        symm
        rw [MvPowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        intro x hx
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases h1 : totalDeg x.1 = j + 1
        · rw [coeff_homPart, if_neg (by
            have hd := totalDeg_add x.1 x.2; rw [hsum] at hd; omega), mul_zero]
        · rw [hUr_deg r x.1 h1, zero_mul]
    -- Linear independence of `v n = (1+X)^n - (1+X)^m` on `S_ne`
    let v : ℤ → PowerSeries k := fun n =>
      ((onePlusXUnit k ^ n : (PowerSeries k)ˣ) : PowerSeries k) -
        ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k)
    have hv_li : LinearIndependent k (fun n : S_ne => v n) := by
      rw [linearIndependent_iff']
      intro s c hsum n0 hn0
      let s' : Finset ℤ := insert m (s.map ⟨Subtype.val, Subtype.val_injective⟩)
      let c' : ℤ → k := fun z =>
        if z = m then - ∑ x ∈ s, c x
        else if h : ∃ x ∈ s, (x : ℤ) = z then c h.choose else 0
      have hli0 := linearIndependent_iff'.mp (linearIndependent_onePlusX_zpow k) s' c'
      have hsum' : ∑ z ∈ s', c' z • ((onePlusXUnit k ^ z : (PowerSeries k)ˣ) : PowerSeries k) = 0 := by
        have hnotm : m ∉ s.map ⟨Subtype.val, Subtype.val_injective⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro x _ hx
          exact (Finset.mem_erase.mp x.2).1 hx
        rw [Finset.sum_insert hnotm, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        have hfirst : c' m = - ∑ x ∈ s, c x := if_pos rfl
        rw [hfirst]
        have hrest : ∑ x ∈ s, c' x.1 • ((onePlusXUnit k ^ x.1 : (PowerSeries k)ˣ) : PowerSeries k) =
            ∑ x ∈ s, c x • ((onePlusXUnit k ^ x.1 : (PowerSeries k)ˣ) : PowerSeries k) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hxne : x.1 ≠ m := (Finset.mem_erase.mp x.2).1
          have hex : ∃ y ∈ s, (y : ℤ) = x.1 := ⟨x, hx, rfl⟩
          have hch : hex.choose = x := Subtype.ext hex.choose_spec.2
          simp only [c', if_neg hxne, dif_pos hex, hch]
        rw [hrest]
        calc (- ∑ x ∈ s, c x) • ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k) +
              ∑ x ∈ s, c x • ((onePlusXUnit k ^ x.1 : (PowerSeries k)ˣ) : PowerSeries k)
            = ∑ x ∈ s, c x • (((onePlusXUnit k ^ x.1 : (PowerSeries k)ˣ) : PowerSeries k) -
                ((onePlusXUnit k ^ m : (PowerSeries k)ˣ) : PowerSeries k)) := by
              simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul]
              abel
          _ = 0 := hsum
      have hn0_mem : (n0 : ℤ) ∈ s' :=
        Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨n0, hn0, rfl⟩)
      have hres := hli0 hsum' n0.1 hn0_mem
      have hxne : n0.1 ≠ m := (Finset.mem_erase.mp n0.2).1
      have hex : ∃ y ∈ s, (y : ℤ) = n0.1 := ⟨n0, hn0, rfl⟩
      have hch : hex.choose = n0 := Subtype.ext hex.choose_spec.2
      simp only [c', if_neg hxne, dif_pos hex, hch] at hres
      exact hres
    -- Use `exists_dual_coord_functional` to write each `V n` (`n ∈ S_ne`) as `g_n * homPart d0 p`
    have hV_mul : ∀ n ∈ S_ne, ∃ g : AuxSeries k,
        (∀ e : Fin 5 →₀ ℕ, totalDeg e ≠ j + 1 → MvPowerSeries.coeff e g = 0) ∧
        g * homPart d0 p = V n := by
      intro n0 hn0
      obtain ⟨R, α, hR⟩ := exists_dual_coord_functional S_ne v hv_li n0 hn0
      refine ⟨∑ r ∈ R, α r • Ur r, ?_, ?_⟩
      · intro e he
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro r _
        rw [MvPowerSeries.coeff_smul, hUr_deg r e he, mul_zero]
      · rw [Finset.sum_mul]
        calc ∑ r ∈ R, (α r • Ur r) * homPart d0 p
            = ∑ r ∈ R, α r • (Ur r * homPart d0 p) := by
              apply Finset.sum_congr rfl; intro r _; exact smul_mul_assoc _ _ _
          _ = ∑ r ∈ R, α r • ∑ n ∈ S_ne, PowerSeries.coeff r (v n) • V n := by
              apply Finset.sum_congr rfl; intro r _; rw [hcoeff_r r]
          _ = ∑ n ∈ S_ne, (∑ r ∈ R, α r * PowerSeries.coeff r (v n)) • V n := by
              simp only [Finset.smul_sum, smul_smul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro n _
              rw [← Finset.sum_smul]
          _ = V n0 := by
              rw [Finset.sum_eq_single n0]
              · rw [hR n0 hn0, if_pos rfl, one_smul]
              · intro n hn hne; rw [hR n hn, if_neg hne, zero_smul]
              · intro hnot; exact absurd hn0 hnot
    -- Set `δ := - ∑ n ∈ S_ne, g_n`
    let g_pick : ℤ → AuxSeries k := fun n =>
      if h : n ∈ S_ne then (hV_mul n h).choose else 0
    let δ : AuxSeries k := - ∑ n ∈ S_ne, g_pick n
    refine ⟨δ, ?_, ?_⟩
    · intro e he
      rw [map_neg, map_sum, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro n hn
      simp only [g_pick, dif_pos hn]
      exact (hV_mul n hn).choose_spec.1 e he
    · intro e he_le he_ne
      rw [add_mul, map_add] at he_ne
      by_cases hlt : totalDeg e ≤ d0 + j
      · -- In degrees `≤ d0 + j`, `δ * p` vanishes!
        have hδp : MvPowerSeries.coeff e (δ * p) = 0 := by
          refine min_totalDeg_mul (d1 := j + 1) (d2 := d0) ?_ hd0_min e (by omega)
          intro e1 he1
          rw [map_neg, map_sum, neg_eq_zero]
          apply Finset.sum_eq_zero
          intro n hn
          simp only [g_pick, dif_pos hn]
          exact (hV_mul n hn).choose_spec.1 e1 (ne_of_lt he1)
        rw [hδp, add_zero] at he_ne
        exact hw_wt e hlt he_ne
      · have he_eq : totalDeg e = d0 + (j + 1) := by omega
        -- At degree `d0 + (j + 1)`, `coeff e (δ * p) = coeff e (δ * homPart d0 p) = - ∑_{n ≠ m} V n`
        have hδp : MvPowerSeries.coeff e (δ * p) = MvPowerSeries.coeff e (δ * homPart d0 p) := by
          rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
          apply Finset.sum_congr rfl
          intro x hx
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have hd := totalDeg_add x.1 x.2
          rw [hsum, he_eq] at hd
          by_cases hx1 : totalDeg x.1 = j + 1
          · rw [coeff_homPart, if_pos (by omega)]
          · have hδ0 : MvPowerSeries.coeff x.1 δ = 0 := by
              rw [map_neg, map_sum, neg_eq_zero]
              apply Finset.sum_eq_zero
              intro n hn
              simp only [g_pick, dif_pos hn]
              exact (hV_mul n hn).choose_spec.1 x.1 hx1
            rw [hδ0, zero_mul, zero_mul]
        have hδ_sum : δ * homPart d0 p = - ∑ n ∈ S_ne, V n := by
          simp only [δ, neg_mul, Finset.sum_mul]
          congr 1
          apply Finset.sum_congr rfl
          intro n hn
          simp only [g_pick, dif_pos hn]
          exact (hV_mul n hn).choose_spec.2
        rw [hδp, hδ_sum, map_neg, map_sum] at he_ne
        by_contra hwm
        have hmem_ne : monomialWeight e ∈ S_ne := by
          rw [Finset.mem_erase, Finset.mem_Icc]
          refine ⟨hwm, ?_⟩
          have hb := abs_monomialWeight_le e
          rw [he_eq] at hb
          push_cast at hb ⊢
          exact hb
        have hsum_val : ∑ n ∈ S_ne, MvPowerSeries.coeff e (V n) = MvPowerSeries.coeff e q := by
          rw [Finset.sum_eq_single (monomialWeight e)]
          · change (if totalDeg e = d0 + (j + 1) ∧ monomialWeight e = monomialWeight e then _ else 0) = _
            rw [if_pos ⟨he_eq, rfl⟩]
          · intro n _ hne
            change (if totalDeg e = d0 + (j + 1) ∧ monomialWeight e = n then _ else 0) = 0
            rw [if_neg (fun h => hne h.2.symm)]
          · intro hnot; exact absurd hmem_ne hnot
        rw [hsum_val] at he_ne
        exact he_ne (add_neg_cancel _)
  -- Step 3: Build the recursive sequence `build j` of partial units!
  let build : ∀ j : ℕ, { w : AuxSeries k //
      MvPowerSeries.constantCoeff w = 1 ∧
      (∀ e : Fin 5 →₀ ℕ, j < totalDeg e → MvPowerSeries.coeff e w = 0) ∧
      (∀ e : Fin 5 →₀ ℕ, totalDeg e ≤ d0 + j → MvPowerSeries.coeff e (w * p) ≠ 0 →
        monomialWeight e = m) } :=
    Nat.rec
      ⟨1, by simp, fun e he => by
          rw [MvPowerSeries.coeff_one, if_neg]
          rintro rfl; simp [totalDeg] at he,
        fun e he hne => by
          rw [one_mul] at hne
          have hge : d0 ≤ totalDeg e := by
            by_contra hlt; push Not at hlt; exact hne (hd0_min e hlt)
          have he0 : totalDeg e ≤ d0 := by simpa using he
          exact hbase_wt e (le_antisymm he0 hge) hne⟩
      fun j prev =>
        let hnext := hstep j prev.1 prev.2.1 prev.2.2.2
        ⟨prev.1 + hnext.choose,
          by
            rw [map_add, prev.2.1, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
              hnext.choose_spec.1 0 (by simp [totalDeg]), add_zero],
          fun e he => by
            rw [map_add, prev.2.2.1 e (by omega), hnext.choose_spec.1 e (by omega), add_zero],
          hnext.choose_spec.2⟩
  -- Check agreement of `build j` and `build j'` on total degrees `≤ min j j'`
  have hbuild_succ : ∀ j : ℕ, ∀ e : Fin 5 →₀ ℕ, totalDeg e ≤ j →
      MvPowerSeries.coeff e (build (j + 1)).1 = MvPowerSeries.coeff e (build j).1 := by
    intro j e he
    change MvPowerSeries.coeff e ((build j).1 + (hstep j (build j).1 (build j).2.1 (build j).2.2.2).choose) = _
    rw [map_add, (hstep j (build j).1 (build j).2.1 (build j).2.2.2).choose_spec.1 e (by omega), add_zero]
  have hbuild_mono : ∀ {j1 j2 : ℕ}, j1 ≤ j2 → ∀ e : Fin 5 →₀ ℕ, totalDeg e ≤ j1 →
      MvPowerSeries.coeff e (build j2).1 = MvPowerSeries.coeff e (build j1).1 := by
    intro j1 j2 hle
    induction hle with
    | refl => intro _ _; rfl
    | @step j2 hle ih =>
      intro e he
      rw [hbuild_succ j2 e (le_trans he hle), ih e he]
  -- Define the limit unit `wInf`
  let wInf : AuxSeries k := fun e => MvPowerSeries.coeff e (build (totalDeg e)).1
  have hwInf_agree : ∀ (j : ℕ) (e : Fin 5 →₀ ℕ), totalDeg e ≤ j →
      MvPowerSeries.coeff e wInf = MvPowerSeries.coeff e (build j).1 := by
    intro j e he
    exact (hbuild_mono he e le_rfl).symm
  have hwInf_unit : IsUnit wInf := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0 := hwInf_agree 0 0 (by simp [totalDeg])
    rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, (build 0).2.1]
    exact isUnit_one
  refine ⟨m, wInf * p, ⟨hwInf_unit.unit, by rw [mul_comm]; rfl⟩, ?_⟩
  intro e he
  by_cases hlt : totalDeg e < d0
  · exact absurd (min_totalDeg_mul (d1 := 0) (d2 := d0)
      (fun _ h => absurd h (Nat.not_lt_zero _)) hd0_min e (by omega)) he
  · let j := totalDeg e - d0
    have hagree : MvPowerSeries.coeff e (wInf * p) = MvPowerSeries.coeff e ((build j).1 * p) := by
      rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hd := totalDeg_add x.1 x.2
      rw [hsum] at hd
      by_cases hx2 : totalDeg x.2 < d0
      · rw [hd0_min x.2 hx2, mul_zero, mul_zero]
      · rw [hwInf_agree j x.1 (by omega)]
    rw [hagree] at he
    exact (build j).2.2.2 e (by omega) he

/-- Homogeneous GCD in `AuxSeries k = k[[a, b, c, d, t]]` for any nonzero family of balanced
power series `f : Fin (r + 1) → B`: there exist a weight `m : ℤ` and a nonzero weight-`m`
homogeneous element `g0` dividing every `f i` in `AuxSeries k`, such that the quotients
`h i = (f i) / g0` have no common prime factor in `AuxSeries k`. -/
private lemma exists_homogeneous_gcd {k : Type*} [Field k] {r : ℕ}
    (f : Fin (r + 1) → balancedSubring k) (hf : ∀ i, f i ≠ 0) :
    ∃ (m : ℤ) (g0 : AuxSeries k),
      g0 ≠ 0 ∧
      IsWeightHomogeneous m g0 ∧
      (∀ i : Fin (r + 1), g0 ∣ (f i).1) ∧
      (∀ p : AuxSeries k, Prime p → ∃ i : Fin (r + 1), ¬ (p * g0) ∣ (f i).1) := by
  have : UniqueFactorizationMonoid (AuxSeries k) := mvPowerSeries_ufd k 5
  letI : StrongNormalizationMonoid (AuxSeries k) := UniqueFactorizationMonoid.strongNormalizationMonoid
  -- Factor `f 0` into normalized primes in the UFD `AuxSeries k`
  have hf0_ne : (f 0).1 ≠ 0 := fun h => hf 0 (Subtype.ext h)
  let N0 : Multiset (AuxSeries k) := UniqueFactorizationMonoid.normalizedFactors (f 0).1
  let primes0 : Finset (AuxSeries k) := N0.toFinset
  -- For each `p ∈ primes0`, take its minimum multiplicity across all `i : Fin (r + 1)`,
  -- and choose a weight-homogeneous associate `q p` of `p`!
  have hhom : ∀ p ∈ primes0, ∃ (mp : ℤ) (q : AuxSeries k),
      Associated p q ∧ IsWeightHomogeneous mp q := by
    intro p hp
    have hpN : p ∈ N0 := Multiset.mem_toFinset.mp hp
    have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hpN
    have hp_dvd : p ∣ (f 0).1 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpN
    exact exists_weightHomogeneous_associated_of_prime_dvd_balanced hp_prime (f 0).2 hf0_ne hp_dvd
  let q_pick : AuxSeries k → AuxSeries k := fun p => if h : p ∈ primes0 then (hhom p h).choose_spec.choose else 1
  let m_pick : AuxSeries k → ℤ := fun p => if h : p ∈ primes0 then (hhom p h).choose else 0
  let mult_i (p : AuxSeries k) (i : Fin (r + 1)) : ℕ :=
    (UniqueFactorizationMonoid.normalizedFactors (f i).1).count p
  let minMult (p : AuxSeries k) : ℕ :=
    (Finset.univ.image (mult_i p)).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)
  let g0 : AuxSeries k := ∏ p ∈ primes0, (q_pick p) ^ (minMult p)
  let m : ℤ := ∑ p ∈ primes0, (minMult p : ℤ) * m_pick p
  -- Helper: product of weight-homogeneous series is weight-homogeneous
  have hmul_hom : ∀ {m1 m2 : ℤ} {a b : AuxSeries k},
      IsWeightHomogeneous m1 a → IsWeightHomogeneous m2 b →
      IsWeightHomogeneous (m1 + m2) (a * b) := by
    intro m1 m2 a b ha hb e he
    rw [MvPowerSeries.coeff_mul] at he
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [← hsum, monomialWeight_add, ha x.1 (left_ne_zero_of_mul hne),
      hb x.2 (right_ne_zero_of_mul hne)]
  have hpow_hom : ∀ {m1 : ℤ} {a : AuxSeries k} (n : ℕ),
      IsWeightHomogeneous m1 a → IsWeightHomogeneous ((n : ℤ) * m1) (a ^ n) := by
    intro m1 a n ha
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero]
      exact (balancedSubring k).one_mem
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact hmul_hom ih ha
  have hprod_hom : ∀ (s : Finset (AuxSeries k)) (wt : AuxSeries k → ℤ) (val : AuxSeries k → AuxSeries k),
      (∀ p ∈ s, IsWeightHomogeneous (wt p) (val p)) →
      IsWeightHomogeneous (∑ p ∈ s, wt p) (∏ p ∈ s, val p) := by
    intro s wt val hval
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.prod_empty]
      exact (balancedSubring k).one_mem
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      exact hmul_hom (hval a (Finset.mem_insert_self a s))
        (ih fun p hp => hval p (Finset.mem_insert_of_mem hp))
  have hg0_hom : IsWeightHomogeneous m g0 :=
    hprod_hom primes0 (fun p => (minMult p : ℤ) * m_pick p) (fun p => (q_pick p) ^ (minMult p))
      fun p hp => by
        simp only [q_pick, m_pick, dif_pos hp]
        exact hpow_hom (minMult p) (hhom p hp).choose_spec.choose_spec.2
  have hq_assoc : ∀ p ∈ primes0, Associated p (q_pick p) := by
    intro p hp
    simp only [q_pick, dif_pos hp]
    exact (hhom p hp).choose_spec.choose_spec.1
  have hg0_assoc : Associated (∏ p ∈ primes0, p ^ (minMult p)) g0 := by
    have hprod_assoc : ∀ (s : Finset (AuxSeries k)) (f1 f2 : AuxSeries k → AuxSeries k),
        (∀ x ∈ s, Associated (f1 x) (f2 x)) →
        Associated (∏ x ∈ s, f1 x) (∏ x ∈ s, f2 x) := by
      intro s f1 f2 h
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact (h a (Finset.mem_insert_self a s)).mul_mul
          (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact hprod_assoc primes0 _ _ fun p hp => by
      obtain ⟨u, hu⟩ := hq_assoc p hp
      exact ⟨u ^ minMult p, by rw [← hu, mul_pow, Units.val_pow_eq_pow_val]⟩
  -- Compute `normalizedFactors` of `g0`
  have hg0_ne : g0 ≠ 0 := by
    rw [← hg0_assoc.ne_zero_iff]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hp))
  have hg0_nf : UniqueFactorizationMonoid.normalizedFactors g0 =
      primes0.val.bind (fun p => Multiset.replicate (minMult p) p) := by
    rw [← hg0_assoc.normalizedFactors_eq]
    have hnf_prod : ∀ (s : Finset (AuxSeries k)),
        (∀ p ∈ s, p ∈ N0) →
        UniqueFactorizationMonoid.normalizedFactors (∏ p ∈ s, p ^ minMult p) =
          s.val.bind (fun p => Multiset.replicate (minMult p) p) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have haN : a ∈ N0 := hs a (Finset.mem_insert_self a s)
        have ha_irr : Irreducible a :=
          (UniqueFactorizationMonoid.prime_of_normalized_factor a haN).irreducible
        have ha_norm : normalize a = a :=
          UniqueFactorizationMonoid.normalize_normalized_factor a haN
        have hprod_ne : ∏ p ∈ s, p ^ minMult p ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro p hp
          exact pow_ne_zero _ (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors
            (hs p (Finset.mem_insert_of_mem hp)))
        rw [Finset.prod_insert ha,
          UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ ha_irr.ne_zero) hprod_ne,
          ha_irr.normalizedFactors_pow, ha_norm, ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
        simp [Finset.insert_val_of_notMem ha]
    exact hnf_prod primes0 fun p hp => Multiset.mem_toFinset.mp hp
  have hcount_g0 : ∀ p : AuxSeries k,
      (UniqueFactorizationMonoid.normalizedFactors g0).count p =
        if p ∈ primes0 then minMult p else 0 := by
    intro p
    rw [hg0_nf, Multiset.count_bind]
    by_cases hp : p ∈ primes0
    · have hsum_eq : (primes0.val.map fun x => Multiset.count p (Multiset.replicate (minMult x) x)).sum =
          ∑ x ∈ primes0, Multiset.count p (Multiset.replicate (minMult x) x) := rfl
      rw [hsum_eq, if_pos hp, Finset.sum_eq_single p]
      · simp [Multiset.count_replicate]
      · intro x _ hne
        rw [Multiset.count_replicate, if_neg hne]
      · intro hnot; exact absurd hp hnot
    · have hsum_eq : (primes0.val.map fun x => Multiset.count p (Multiset.replicate (minMult x) x)).sum =
          ∑ x ∈ primes0, Multiset.count p (Multiset.replicate (minMult x) x) := rfl
      rw [hsum_eq, if_neg hp]
      apply Finset.sum_eq_zero
      intro x hx
      have hne : x ≠ p := fun h => hp (h ▸ hx)
      rw [Multiset.count_replicate, if_neg hne]
  refine ⟨m, g0, hg0_ne, hg0_hom, ?_, ?_⟩
  · -- `g0 ∣ (f i).1` for all `i`
    intro i
    have hfi_ne : (f i).1 ≠ 0 := fun h => hf i (Subtype.ext h)
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg0_ne hfi_ne,
      Multiset.le_iff_count]
    intro p
    rw [hcount_g0 p]
    split_ifs with hp
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · exact Nat.zero_le _
  · -- For every prime `p`, some `i` has `¬ (p * g0) ∣ (f i).1`
    intro p hp
    let pn := normalize p
    have hpn_assoc : Associated p pn := associated_normalize p
    have hpn_prime : Prime pn := hpn_assoc.prime hp
    have hpn_mem_iff : ∀ i : Fin (r + 1),
        (p * g0) ∣ (f i).1 ↔ (pn * g0) ∣ (f i).1 := fun i =>
      (hpn_assoc.mul_right g0).dvd_iff_dvd_left
    by_cases hmem : pn ∈ primes0
    · -- Pick `i` attaining `minMult pn`!
      have hmin_mem : minMult pn ∈ Finset.univ.image (mult_i pn) := Finset.min'_mem _ _
      obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp hmin_mem
      refine ⟨i, ?_⟩
      rw [hpn_mem_iff i]
      intro hdvd
      have hfi_ne : (f i).1 ≠ 0 := fun h => hf i (Subtype.ext h)
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (mul_ne_zero hpn_prime.ne_zero hg0_ne) hfi_ne,
        UniqueFactorizationMonoid.normalizedFactors_mul hpn_prime.ne_zero hg0_ne,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hpn_prime.irreducible,
        normalize_idem] at hdvd
      have hc := Multiset.le_iff_count.mp hdvd pn
      rw [Multiset.count_add, Multiset.count_singleton_self, hcount_g0 pn, if_pos hmem] at hc
      change 1 + minMult pn ≤ mult_i pn i at hc
      omega
    · -- `pn ∉ primes0`, so `pn ∤ (f 0).1`, hence `¬ (pn * g0) ∣ (f 0).1`
      refine ⟨0, ?_⟩
      rw [hpn_mem_iff 0]
      intro hdvd
      have hpndvd : pn ∣ (f 0).1 := dvd_trans (dvd_mul_right pn g0) hdvd
      have hmemN0 : pn ∈ N0 := by
        obtain ⟨q, hq_mem, hq_assoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf0_ne hpn_prime.irreducible
            hpndvd
        have hq_norm : normalize q = q :=
          UniqueFactorizationMonoid.normalize_normalized_factor q hq_mem
        have hpn_eq : pn = q := by
          dsimp only [pn]
          rw [← normalize_idem p, ← hq_norm, normalize_eq_normalize_iff]
          exact ⟨hq_assoc.dvd, hq_assoc.symm.dvd⟩
        exact hpn_eq ▸ hq_mem
      exact hmem (Multiset.mem_toFinset.mpr hmemN0)

end WeightHomogeneity

/-! ### Section 4: Reflexive hulls and weight module generators -/

section ReflexiveHulls

/-- `A ∩ Frac(B) = B` (and more generally, weight conservation under division in `AuxSeries k`):
if `g0 ≠ 0` has pure weight `m` and `g0 * h` has pure weight `0`, then `h` has pure weight `-m`. -/
private lemma isWeightHomogeneous_of_mul_balanced {k : Type*} [Field k] {m : ℤ}
    {g0 h : AuxSeries k} (hg0_ne : g0 ≠ 0) (hg0_hom : IsWeightHomogeneous m g0)
    (hmul : IsBalanced (g0 * h)) :
    IsWeightHomogeneous (-m) h := by
  intro e he
  by_contra hne_w
  -- Project `h` onto its weight-`w` component `h_w` where `w = monomialWeight e ≠ -m`
  let w := monomialWeight e
  let hw : AuxSeries k := fun e' => if monomialWeight e' = w then MvPowerSeries.coeff e' h else 0
  have hhw_ne : hw ≠ 0 := by
    intro h0
    have := congr_arg (MvPowerSeries.coeff e) h0
    change (if monomialWeight e = w then MvPowerSeries.coeff e h else 0) = 0 at this
    rw [if_pos rfl] at this
    exact he this
  have hprod_ne : g0 * hw ≠ 0 := mul_ne_zero hg0_ne hhw_ne
  obtain ⟨e1, he1_ne⟩ : ∃ e1 : Fin 5 →₀ ℕ, MvPowerSeries.coeff e1 (g0 * hw) ≠ 0 := by
    by_contra hall; push_neg at hall; exact hprod_ne (MvPowerSeries.ext hall)
  -- `g0 * hw` has pure weight `m + w ≠ 0`, AND its `e1`-th coefficient equals `coeff e1 (g0 * h)`!
  have he1_wt : monomialWeight e1 = m + w := by
    rw [MvPowerSeries.coeff_mul] at he1_ne
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he1_ne
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 := hg0_hom x.1 (left_ne_zero_of_mul hne)
    have h2 : monomialWeight x.2 = w := by
      have hx2 := right_ne_zero_of_mul hne
      change (if monomialWeight x.2 = w then _ else 0) ≠ 0 at hx2
      by_contra hn; rw [if_neg hn] at hx2; exact hx2 rfl
    rw [← hsum, monomialWeight_add, h1, h2]
  have heq_coeff : MvPowerSeries.coeff e1 (g0 * hw) = MvPowerSeries.coeff e1 (g0 * h) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hg1 : MvPowerSeries.coeff x.1 g0 = 0
    · simp [hg1]
    · have hw1 := hg0_hom x.1 hg1
      have hw2 : monomialWeight x.2 = w := by
        have := monomialWeight_add x.1 x.2
        rw [hsum, he1_wt, hw1] at this
        omega
      change _ * (if monomialWeight x.2 = w then _ else 0) = _
      rw [if_pos hw2]
  rw [heq_coeff] at he1_ne
  have h0 := hmul e1 he1_ne
  omega

private lemma dvd_balanced_of_dvd_aux {k : Type*} [Field k] {u v : balancedSubring k}
    (hv : v ≠ 0) (hdvd : v.1 ∣ u.1) : v ∣ u := by
  obtain ⟨h, hh⟩ := hdvd
  have hh_bal : IsBalanced h := by
    have := isWeightHomogeneous_of_mul_balanced (m := 0) (fun h0 => hv (Subtype.ext h0)) v.2
      (hh ▸ u.2)
    simpa [IsBalanced] using this
  exact ⟨⟨h, hh_bal⟩, Subtype.ext hh⟩

private lemma prime_X_aux (k : Type*) [Field k] (j : Fin 5) :
    Prime (MvPowerSeries.X j : AuxSeries k) := by
  have hne : (MvPowerSeries.X j : AuxSeries k) ≠ 0 := by
    intro h0
    have := congr_arg (MvPowerSeries.coeff (Finsupp.single j 1)) h0
    simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial] at this
  have hnu : ¬ IsUnit (MvPowerSeries.X j : AuxSeries k) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  refine ⟨hne, hnu, fun f g hdvd => ?_⟩
  -- `X j ∣ f` iff `∀ e, e j = 0 → coeff e f = 0`
  have hdvd_iff : ∀ h : AuxSeries k, (MvPowerSeries.X j : AuxSeries k) ∣ h ↔
      ∀ e : Fin 5 →₀ ℕ, e j = 0 → MvPowerSeries.coeff e h = 0 := by
    intro h
    constructor
    · rintro ⟨q, rfl⟩ e he
      rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, if_neg]
      intro hle
      have := hle j
      simp [Finsupp.single_apply, he] at this
    · intro h0
      let q : AuxSeries k := fun e => MvPowerSeries.coeff (e + Finsupp.single j 1) h
      refine ⟨q, ?_⟩
      ext e
      rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
      by_cases he : e j = 0
      · rw [if_neg, h0 e he]
        intro hle; have := hle j; simp [he] at this
      · have hle : Finsupp.single j 1 ≤ e := by
          intro u
          by_cases hu : u = j
          · subst hu; simp; omega
          · simp [hu]
        rw [if_pos hle, one_mul]
        change MvPowerSeries.coeff e h = MvPowerSeries.coeff (e - Finsupp.single j 1 + Finsupp.single j 1) h
        rw [tsub_add_cancel_of_le hle]
  rw [hdvd_iff, hdvd_iff]
  by_contra hneither
  push Not at hneither
  obtain ⟨⟨e1, he1_j, he1_ne⟩, ⟨e2, he2_j, he2_ne⟩⟩ := hneither
  -- Project `f` and `g` to `e j = 0` (setting variable `j` to `0`)
  let proj : AuxSeries k →+* AuxSeries k :=
    (MvPowerSeries.substAlgHom (a := fun i : Fin 5 => if i = j then 0 else MvPowerSeries.X i)
      (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
        split_ifs <;> simp [MvPowerSeries.constantCoeff_X])).toRingHom
  have hproj_coeff : ∀ (h : AuxSeries k) (e : Fin 5 →₀ ℕ),
      MvPowerSeries.coeff e (proj h) = if e j = 0 then MvPowerSeries.coeff e h else 0 := by
    intro h e
    have hha : MvPowerSeries.HasSubst (fun i : Fin 5 => if i = j then (0 : AuxSeries k) else MvPowerSeries.X i) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
        split_ifs <;> simp [MvPowerSeries.constantCoeff_X]
    simp only [proj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
    rw [MvPowerSeries.coeff_subst hha]
    have hterm : ∀ d : Fin 5 →₀ ℕ,
        (d.prod fun s n => (if s = j then (0 : AuxSeries k) else MvPowerSeries.X s) ^ n) =
          if d j = 0 then MvPowerSeries.monomial d 1 else 0 := by
      intro d
      by_cases hdj : d j = 0
      · rw [if_pos hdj]
        have h1 : (d.prod fun s n => (if s = j then (0 : AuxSeries k) else MvPowerSeries.X s) ^ n) =
            d.prod fun s n => (MvPowerSeries.X s : AuxSeries k) ^ n := by
          apply Finsupp.prod_congr
          intro s hs
          have hne_s : s ≠ j := fun h => (Finsupp.mem_support_iff.mp hs) (h ▸ hdj)
          rw [if_neg hne_s]
        rw [h1]
        have h2 : (d.prod fun s n => (MvPowerSeries.X s : AuxSeries k) ^ n) =
            MvPowerSeries.monomial d 1 := by
          rw [Finsupp.prod]
          have hsub : ∏ s ∈ d.support, (MvPowerSeries.X s : AuxSeries k) ^ d s =
              ∏ s : Fin 5, (MvPowerSeries.X s : AuxSeries k) ^ d s := by
            apply Finset.prod_subset (Finset.subset_univ _)
            intro s _ hs; rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
          rw [hsub, Fin.prod_univ_five]
          simp only [MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
          refine congr_arg (fun e => MvPowerSeries.monomial e (1 : k)) ?_
          ext u; fin_cases u <;> simp
        exact h2
      · rw [if_neg hdj]
        rw [Finsupp.prod]
        apply Finset.prod_eq_zero (i := j) (Finsupp.mem_support_iff.mpr hdj)
        rw [if_pos rfl, zero_pow hdj]
    simp_rw [hterm]
    by_cases hej : e j = 0
    · rw [if_pos hej, finsum_eq_single _ e]
      · rw [if_pos hej, MvPowerSeries.coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
      · intro d hne
        split_ifs with hdj
        · rw [MvPowerSeries.coeff_monomial, if_neg (Ne.symm hne), smul_zero]
        · simp
    · rw [if_neg hej]
      apply finsum_eq_zero_of_forall_eq_zero
      intro d
      split_ifs with hdj
      · rw [MvPowerSeries.coeff_monomial]
        rw [if_neg (by rintro rfl; exact hej hdj), smul_zero]
      · simp
  have hpf_ne : proj f ≠ 0 := by
    intro h0
    have := congr_arg (MvPowerSeries.coeff e1) h0
    rw [hproj_coeff, if_pos he1_j, map_zero] at this
    exact he1_ne this
  have hpg_ne : proj g ≠ 0 := by
    intro h0
    have := congr_arg (MvPowerSeries.coeff e2) h0
    rw [hproj_coeff, if_pos he2_j, map_zero] at this
    exact he2_ne this
  have hprod0 : proj f * proj g = 0 := by
    rw [← map_mul]
    ext e
    rw [hproj_coeff, map_zero]
    split_ifs with hej
    · exact (hdvd_iff (f * g)).mp hdvd e hej
    · rfl
  exact mul_ne_zero hpf_ne hpg_ne hprod0

private lemma not_associated_X_aux {k : Type*} [Field k] {i j : Fin 5} (hij : i ≠ j) :
    ¬ Associated (MvPowerSeries.X i : AuxSeries k) (MvPowerSeries.X j) := by
  rintro ⟨u, hu⟩
  have hc := congr_arg (MvPowerSeries.coeff (Finsupp.single j 1)) hu
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, if_neg] at hc
  · simp [MvPowerSeries.X, MvPowerSeries.coeff_monomial] at hc
  · intro hle
    have := hle i
    simp [Finsupp.single_apply, hij] at this

private lemma dvd_of_dvd_X_pow_mul {k : Type*} [Field k] {i j : Fin 5} (hij : i ≠ j)
    {n : ℕ} {g0 y : AuxSeries k}
    (h1 : g0 ∣ (MvPowerSeries.X i : AuxSeries k) ^ n * y)
    (h2 : g0 ∣ (MvPowerSeries.X j : AuxSeries k) ^ n * y) :
    g0 ∣ y := by
  by_cases hy : y = 0
  · subst hy; exact dvd_zero g0
  have hg0_ne : g0 ≠ 0 := by
    rintro rfl
    rw [zero_dvd_iff] at h1
    exact mul_ne_zero (pow_ne_zero n (prime_X_aux k i).ne_zero) hy h1
  have : UniqueFactorizationMonoid (AuxSeries k) := mvPowerSeries_ufd k 5
  letI : StrongNormalizationMonoid (AuxSeries k) := UniqueFactorizationMonoid.strongNormalizationMonoid
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg0_ne hy,
    Multiset.le_iff_count]
  intro p
  have h1' := Multiset.le_iff_count.mp
    ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg0_ne
      (mul_ne_zero (pow_ne_zero n (prime_X_aux k i).ne_zero) hy)).mp h1) p
  have h2' := Multiset.le_iff_count.mp
    ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg0_ne
      (mul_ne_zero (pow_ne_zero n (prime_X_aux k j).ne_zero) hy)).mp h2) p
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero n (prime_X_aux k i).ne_zero) hy,
    (prime_X_aux k i).irreducible.normalizedFactors_pow, Multiset.count_add] at h1'
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero n (prime_X_aux k j).ne_zero) hy,
    (prime_X_aux k j).irreducible.normalizedFactors_pow, Multiset.count_add] at h2'
  by_cases hp1 : p = normalize (MvPowerSeries.X i : AuxSeries k)
  · have hp2 : p ≠ normalize (MvPowerSeries.X j : AuxSeries k) := by
      intro heq
      rw [hp1] at heq
      have hdd := normalize_eq_normalize_iff.mp heq
      exact not_associated_X_aux hij (associated_of_dvd_dvd hdd.1 hdd.2)
    rw [Multiset.count_replicate, if_neg (Ne.symm hp2), zero_add] at h2'
    exact h2'
  · rw [Multiset.count_replicate, if_neg (Ne.symm hp1), zero_add] at h1'
    exact h1'

/-- Exact characterization of the reflexive hull `I**` via the homogeneous GCD `g0`:
`y ∈ I**` if and only if `g0 ∣ y` in `AuxSeries k`! -/
private lemma memReflexiveHull_iff_dvd_gcd {k : Type*} [Field k] {r : ℕ}
    {f : Fin (r + 1) → balancedSubring k} (hf : ∀ i, f i ≠ 0)
    {m : ℤ} {g0 : AuxSeries k}
    (hg0_ne : g0 ≠ 0) (hg0_hom : IsWeightHomogeneous m g0)
    (hg0_dvd : ∀ i : Fin (r + 1), g0 ∣ (f i).1)
    (hg0_max : ∀ p : AuxSeries k, Prime p → ∃ i : Fin (r + 1), ¬ (p * g0) ∣ (f i).1)
    (y : balancedSubring k) :
    MemReflexiveHull f y ↔ g0 ∣ y.1 := by
  have : UniqueFactorizationMonoid (AuxSeries k) := mvPowerSeries_ufd k 5
  letI : StrongNormalizationMonoid (AuxSeries k) := UniqueFactorizationMonoid.strongNormalizationMonoid
  have hmul_hom : ∀ {m1 m2 : ℤ} {a b : AuxSeries k},
      IsWeightHomogeneous m1 a → IsWeightHomogeneous m2 b →
      IsWeightHomogeneous (m1 + m2) (a * b) := by
    intro m1 m2 a b ha hb e he
    rw [MvPowerSeries.coeff_mul] at he
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [← hsum, monomialWeight_add, ha x.1 (left_ne_zero_of_mul hne),
      hb x.2 (right_ne_zero_of_mul hne)]
  have hX_hom : ∀ (j : Fin 5), IsWeightHomogeneous (monomialWeight (Finsupp.single j 1))
      (MvPowerSeries.X j : AuxSeries k) := by
    intro j e he
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial] at he
    split_ifs at he with h
    · subst h; rfl
    · exact absurd rfl he
  have hpow_hom : ∀ {m1 : ℤ} {a : AuxSeries k} (n : ℕ),
      IsWeightHomogeneous m1 a → IsWeightHomogeneous ((n : ℤ) * m1) (a ^ n) := by
    intro m1 a n ha
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact (balancedSubring k).one_mem
    | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact hmul_hom ih ha
  constructor
  · intro hy
    -- Construct two dual elements `q1, q2 ∈ I⁻¹` depending on the sign of `m`!
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · -- Case `m < 0`: `n = (-m).toNat > 0`, use `c^n / g0` and `d^n / g0`
      let n : ℕ := (-m).toNat
      have hn : -(n : ℤ) = m := by omega
      have htest : ∀ j : Fin 5, monomialWeight (Finsupp.single j 1) = -1 →
          g0 ∣ (MvPowerSeries.X j : AuxSeries k) ^ n * y.1 := by
        intro j hj
        have hga_bal : IsBalanced (g0 * (MvPowerSeries.X 0 : AuxSeries k) ^ n) := by
          have h1 := hmul_hom hg0_hom (hpow_hom n (hX_hom 0))
          have hw0 : monomialWeight (Finsupp.single (0 : Fin 5) 1) = 1 := by
            simp [monomialWeight, Finsupp.single_apply]
          rw [hw0, mul_one, ← hn, neg_add_cancel] at h1
          exact h1
        have hja_bal : IsBalanced ((MvPowerSeries.X j : AuxSeries k) ^ n *
            (MvPowerSeries.X 0 : AuxSeries k) ^ n) := by
          have h1 := hmul_hom (hpow_hom n (hX_hom j)) (hpow_hom n (hX_hom 0))
          have hw0 : monomialWeight (Finsupp.single (0 : Fin 5) 1) = 1 := by
            simp [monomialWeight, Finsupp.single_apply]
          rw [hj, hw0] at h1
          have : (n : ℤ) * -1 + (n : ℤ) * 1 = 0 := by ring
          rw [this] at h1
          exact h1
        let den : balancedSubring k := ⟨g0 * (MvPowerSeries.X 0 : AuxSeries k) ^ n, hga_bal⟩
        let num : balancedSubring k :=
          ⟨(MvPowerSeries.X j : AuxSeries k) ^ n * (MvPowerSeries.X 0 : AuxSeries k) ^ n, hja_bal⟩
        have hden_ne : den ≠ 0 := by
          intro h0
          have h1 := congr_arg Subtype.val h0
          exact mul_ne_zero hg0_ne (pow_ne_zero n (prime_X_aux k 0).ne_zero) h1
        let q : FracB k := toFracB k num / toFracB k den
        have hq_dual : MemDual f q := by
          intro i
          obtain ⟨hi, hfi⟩ := hg0_dvd i
          have hhi_hom : IsWeightHomogeneous (-m) hi :=
            isWeightHomogeneous_of_mul_balanced hg0_ne hg0_hom (hfi ▸ (f i).2)
          have hprod_bal : IsBalanced ((MvPowerSeries.X j : AuxSeries k) ^ n * hi) := by
            have h1 := hmul_hom (hpow_hom n (hX_hom j)) hhi_hom
            rw [hj] at h1
            have : (n : ℤ) * -1 + -m = 0 := by omega
            rw [this] at h1
            exact h1
          refine ⟨⟨(MvPowerSeries.X j : AuxSeries k) ^ n * hi, hprod_bal⟩, ?_⟩
          have hden_fne : toFracB k den ≠ 0 :=
            (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr hden_ne
          dsimp only [q]
          rw [div_mul_eq_mul_div, eq_div_iff hden_fne, ← map_mul, ← map_mul]
          congr 1
          apply Subtype.ext
          change (MvPowerSeries.X j ^ n * hi) * (g0 * MvPowerSeries.X 0 ^ n) =
            (MvPowerSeries.X j ^ n * MvPowerSeries.X 0 ^ n) * (f i).1
          rw [hfi]; ring
        obtain ⟨z, hz⟩ := hy q hq_dual
        have hden_fne : toFracB k den ≠ 0 :=
          (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr hden_ne
        have heq : z * den = num * y := by
          apply IsFractionRing.injective (balancedSubring k) (FracB k)
          rw [map_mul, map_mul, hz]
          change (toFracB k num / toFracB k den) * toFracB k y * toFracB k den = _
          field_simp [hden_fne]
        have heq_aux : z.1 * (g0 * (MvPowerSeries.X 0 : AuxSeries k) ^ n) =
            ((MvPowerSeries.X j : AuxSeries k) ^ n * (MvPowerSeries.X 0 : AuxSeries k) ^ n) * y.1 :=
          congr_arg Subtype.val heq
        have hcancel : g0 * z.1 = (MvPowerSeries.X j : AuxSeries k) ^ n * y.1 := by
          apply mul_right_cancel₀ (pow_ne_zero n (prime_X_aux k 0).ne_zero)
          calc g0 * z.1 * MvPowerSeries.X 0 ^ n
              = z.1 * (g0 * MvPowerSeries.X 0 ^ n) := by ring
            _ = (MvPowerSeries.X j ^ n * MvPowerSeries.X 0 ^ n) * y.1 := heq_aux
            _ = MvPowerSeries.X j ^ n * y.1 * MvPowerSeries.X 0 ^ n := by ring
        exact ⟨z.1, hcancel.symm⟩
      have hc := htest 2 (by simp [monomialWeight, Finsupp.single_apply])
      have hd := htest 3 (by simp [monomialWeight, Finsupp.single_apply])
      exact dvd_of_dvd_X_pow_mul (by decide) hc hd
    · -- Case `m = 0`: `g0 ∈ B` and `g0⁻¹ ∈ I⁻¹`
      let gB : balancedSubring k := ⟨g0, hg0_hom⟩
      have hgB_ne : gB ≠ 0 := fun h => hg0_ne (congr_arg Subtype.val h)
      have hgB_fne : toFracB k gB ≠ 0 :=
        (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr hgB_ne
      let q : FracB k := (toFracB k gB)⁻¹
      have hq_dual : MemDual f q := by
        intro i
        obtain ⟨hi, hfi⟩ := dvd_balanced_of_dvd_aux hgB_ne (hg0_dvd i)
        refine ⟨hi, ?_⟩
        rw [show q * toFracB k (f i) = toFracB k hi by
          rw [hfi, map_mul, mul_comm (toFracB k gB), mul_comm q, mul_assoc,
            mul_inv_cancel₀ hgB_fne, mul_one]]
      obtain ⟨z, hz⟩ := hy q hq_dual
      have heq : gB * z = y := by
        apply IsFractionRing.injective (balancedSubring k) (FracB k)
        rw [map_mul, hz, ← mul_assoc, mul_inv_cancel₀ hgB_fne, one_mul]
      exact ⟨z.1, (congr_arg Subtype.val heq).symm⟩
    · -- Case `m > 0`: `n = m.toNat > 0`, use `a^n / g0` and `b^n / g0`
      let n : ℕ := m.toNat
      have hn : (n : ℤ) = m := by omega
      have htest : ∀ j : Fin 5, monomialWeight (Finsupp.single j 1) = 1 →
          g0 ∣ (MvPowerSeries.X j : AuxSeries k) ^ n * y.1 := by
        intro j hj
        have hgc_bal : IsBalanced (g0 * (MvPowerSeries.X 2 : AuxSeries k) ^ n) := by
          have h1 := hmul_hom hg0_hom (hpow_hom n (hX_hom 2))
          have hw2 : monomialWeight (Finsupp.single (2 : Fin 5) 1) = -1 := by
            simp [monomialWeight, Finsupp.single_apply]
          rw [hw2] at h1
          have : m + (n : ℤ) * -1 = 0 := by omega
          rw [this] at h1
          exact h1
        have hjc_bal : IsBalanced ((MvPowerSeries.X j : AuxSeries k) ^ n *
            (MvPowerSeries.X 2 : AuxSeries k) ^ n) := by
          have h1 := hmul_hom (hpow_hom n (hX_hom j)) (hpow_hom n (hX_hom 2))
          have hw2 : monomialWeight (Finsupp.single (2 : Fin 5) 1) = -1 := by
            simp [monomialWeight, Finsupp.single_apply]
          rw [hj, hw2] at h1
          have : (n : ℤ) * 1 + (n : ℤ) * -1 = 0 := by ring
          rw [this] at h1
          exact h1
        let den : balancedSubring k := ⟨g0 * (MvPowerSeries.X 2 : AuxSeries k) ^ n, hgc_bal⟩
        let num : balancedSubring k :=
          ⟨(MvPowerSeries.X j : AuxSeries k) ^ n * (MvPowerSeries.X 2 : AuxSeries k) ^ n, hjc_bal⟩
        have hden_ne : den ≠ 0 := by
          intro h0
          exact mul_ne_zero hg0_ne (pow_ne_zero n (prime_X_aux k 2).ne_zero)
            (congr_arg Subtype.val h0)
        let q : FracB k := toFracB k num / toFracB k den
        have hq_dual : MemDual f q := by
          intro i
          obtain ⟨hi, hfi⟩ := hg0_dvd i
          have hhi_hom : IsWeightHomogeneous (-m) hi :=
            isWeightHomogeneous_of_mul_balanced hg0_ne hg0_hom (hfi ▸ (f i).2)
          have hprod_bal : IsBalanced ((MvPowerSeries.X j : AuxSeries k) ^ n * hi) := by
            have h1 := hmul_hom (hpow_hom n (hX_hom j)) hhi_hom
            rw [hj] at h1
            have : (n : ℤ) * 1 + -m = 0 := by omega
            rw [this] at h1
            exact h1
          refine ⟨⟨(MvPowerSeries.X j : AuxSeries k) ^ n * hi, hprod_bal⟩, ?_⟩
          have hden_fne : toFracB k den ≠ 0 :=
            (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr hden_ne
          dsimp only [q]
          rw [div_mul_eq_mul_div, eq_div_iff hden_fne, ← map_mul, ← map_mul]
          congr 1
          apply Subtype.ext
          change (MvPowerSeries.X j ^ n * hi) * (g0 * MvPowerSeries.X 2 ^ n) =
            (MvPowerSeries.X j ^ n * MvPowerSeries.X 2 ^ n) * (f i).1
          rw [hfi]; ring
        obtain ⟨z, hz⟩ := hy q hq_dual
        have hden_fne : toFracB k den ≠ 0 :=
          (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr hden_ne
        have heq : z * den = num * y := by
          apply IsFractionRing.injective (balancedSubring k) (FracB k)
          rw [map_mul, map_mul, hz]
          change (toFracB k num / toFracB k den) * toFracB k y * toFracB k den = _
          field_simp [hden_fne]
        have heq_aux : z.1 * (g0 * (MvPowerSeries.X 2 : AuxSeries k) ^ n) =
            ((MvPowerSeries.X j : AuxSeries k) ^ n * (MvPowerSeries.X 2 : AuxSeries k) ^ n) * y.1 :=
          congr_arg Subtype.val heq
        have hcancel : g0 * z.1 = (MvPowerSeries.X j : AuxSeries k) ^ n * y.1 := by
          apply mul_right_cancel₀ (pow_ne_zero n (prime_X_aux k 2).ne_zero)
          calc g0 * z.1 * MvPowerSeries.X 2 ^ n
              = z.1 * (g0 * MvPowerSeries.X 2 ^ n) := by ring
            _ = (MvPowerSeries.X j ^ n * MvPowerSeries.X 2 ^ n) * y.1 := heq_aux
            _ = MvPowerSeries.X j ^ n * y.1 * MvPowerSeries.X 2 ^ n := by ring
        exact ⟨z.1, hcancel.symm⟩
      have ha := htest 0 (by simp [monomialWeight, Finsupp.single_apply])
      have hb := htest 1 (by simp [monomialWeight, Finsupp.single_apply])
      exact dvd_of_dvd_X_pow_mul (by decide) ha hb
  · -- Reverse direction: `g0 ∣ y.1 → MemReflexiveHull f y`
    intro ⟨ry, hry⟩ q hq
    obtain ⟨⟨u, v⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (balancedSubring k)) q
    have hv_ne : (v : balancedSubring k) ≠ 0 := nonZeroDivisors.ne_zero v.2
    have hv_aux_ne : (v : balancedSubring k).1 ≠ 0 := fun h => hv_ne (Subtype.ext h)
    by_cases hu : u = 0
    · subst hu
      simp only [IsLocalization.mk'_zero, zero_mul]
      exact ⟨0, map_zero _⟩
    have hu_aux_ne : u.1 ≠ 0 := fun h => hu (Subtype.ext h)
    -- Show `v.1 ∣ u.1 * g0` in the UFD `AuxSeries k`
    have hvdvd : (v : balancedSubring k).1 ∣ u.1 * g0 := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hv_aux_ne
        (mul_ne_zero hu_aux_ne hg0_ne), Multiset.le_iff_count]
      intro p
      by_cases hp_in : p ∈ UniqueFactorizationMonoid.normalizedFactors (v : balancedSubring k).1
      · have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp_in
        obtain ⟨i, hi_ndvd⟩ := hg0_max p hp_prime
        obtain ⟨hi_quot, hfi⟩ := hg0_dvd i
        have hfi_ne : (f i).1 ≠ 0 := fun h => hf i (Subtype.ext h)
        have hhi_ne : hi_quot ≠ 0 := fun h => hfi_ne (by rw [hfi, h, mul_zero])
        have hp_ndvd_hi : ¬ p ∣ hi_quot := fun ⟨t, ht⟩ =>
          hi_ndvd ⟨t, by rw [hfi, ht]; ring⟩
        -- From `MemDual f q`, `v.1 ∣ u.1 * (f i).1 = (u.1 * g0) * hi_quot`
        obtain ⟨zi, hzi⟩ := hq i
        have hzi_eq : (v : balancedSubring k) * zi = u * f i := by
          apply IsFractionRing.injective (balancedSubring k) (FracB k)
          rw [map_mul, map_mul, hzi]
          change toFracB k v * (IsLocalization.mk' (FracB k) u v * toFracB k (f i)) = _
          rw [← mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
            mul_comm (v : balancedSubring k) u, IsLocalization.mk'_mul_cancel_right]
        have hvdvd_i : (v : balancedSubring k).1 ∣ (u.1 * g0) * hi_quot :=
          ⟨zi.1, by
            have := congr_arg Subtype.val hzi_eq
            change (v : balancedSubring k).1 * zi.1 = u.1 * (f i).1 at this
            rw [this, hfi]; ring⟩
        have hc := Multiset.le_iff_count.mp
          ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hv_aux_ne
            (mul_ne_zero (mul_ne_zero hu_aux_ne hg0_ne) hhi_ne)).mp hvdvd_i) p
        rw [UniqueFactorizationMonoid.normalizedFactors_mul (mul_ne_zero hu_aux_ne hg0_ne) hhi_ne,
          Multiset.count_add] at hc
        have hc_hi : (UniqueFactorizationMonoid.normalizedFactors hi_quot).count p = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          exact hp_ndvd_hi (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)
        rw [hc_hi, add_zero] at hc
        exact hc
      · rw [Multiset.count_eq_zero.mpr hp_in]; exact Nat.zero_le _
    -- Therefore `v.1 ∣ u.1 * y.1` in `AuxSeries k`, hence `v ∣ u * y` in `balancedSubring k`!
    have hvdvd_y : (v : balancedSubring k).1 ∣ (u * y).1 := by
      change (v : balancedSubring k).1 ∣ u.1 * y.1
      rw [hry, ← mul_assoc]
      exact dvd_mul_of_dvd_left hvdvd ry
    obtain ⟨z, hz⟩ := dvd_balanced_of_dvd_aux hv_ne hvdvd_y
    refine ⟨z, ?_⟩
    have hv_fne : toFracB k v ≠ 0 :=
      (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr hv_ne
    apply mul_left_cancel₀ hv_fne
    calc toFracB k v * toFracB k z = toFracB k (v * z) := (map_mul _ _ _).symm
      _ = toFracB k (u * y) := by rw [← hz]
      _ = toFracB k u * toFracB k y := map_mul _ _ _
      _ = toFracB k v * (IsLocalization.mk' (FracB k) u v * toFracB k y) := by
        rw [← mul_assoc, IsLocalization.mul_mk'_eq_mk'_of_mul,
          mul_comm (v : balancedSubring k) u, IsLocalization.mk'_mul_cancel_right]

/-- Weight module decomposition for positive weight `n`: every weight-`n` power series `h`
is a `B`-linear combination of `a^j * b^(n - j)` for `j = 0, ..., n`. -/
private lemma weight_pos_decomp {k : Type*} [Field k] {n : ℕ} {h : AuxSeries k}
    (hh : IsWeightHomogeneous (n : ℤ) h) :
    ∃ β : Fin (n + 1) → balancedSubring k,
      h = ∑ j : Fin (n + 1), (β j).1 *
        ((MvPowerSeries.X 0 : AuxSeries k) ^ j.1 * (MvPowerSeries.X 1 : AuxSeries k) ^ (n - j.1)) := by
  let β_aux (j : Fin (n + 1)) : AuxSeries k := fun e =>
    let e' := e + (Finsupp.single 0 j.1 + Finsupp.single 1 (n - j.1))
    if min (e' 0) n = j.1 then MvPowerSeries.coeff e' h else 0
  have hβ_bal : ∀ j : Fin (n + 1), IsBalanced (β_aux j) := by
    intro j e he
    let e' : Fin 5 →₀ ℕ := e + (Finsupp.single 0 j.1 + Finsupp.single 1 (n - j.1))
    change (if min (e' 0) n = j.1 then MvPowerSeries.coeff e' h else 0) ≠ 0 at he
    split_ifs at he with hmin
    · have hw := hh _ he
      unfold monomialWeight at hw ⊢
      simp [e'] at hw
      have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
      omega
    · exact absurd rfl he
  refine ⟨fun j => ⟨β_aux j, hβ_bal j⟩, ?_⟩
  ext e
  rw [map_sum]
  by_cases hhe : MvPowerSeries.coeff e h = 0
  · rw [hhe]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hmon : (MvPowerSeries.X 0 : AuxSeries k) ^ j.1 * (MvPowerSeries.X 1 : AuxSeries k) ^ (n - j.1) =
        MvPowerSeries.monomial (Finsupp.single 0 j.1 + Finsupp.single 1 (n - j.1)) 1 := by
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
    rw [mul_comm, hmon, MvPowerSeries.coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]
      change (if min ((e - _ + _) 0) n = j.1 then MvPowerSeries.coeff (e - _ + _) h else 0) = 0
      rw [tsub_add_cancel_of_le hle, hhe, ite_self]
    · rfl
  · have hw := hh e hhe
    unfold monomialWeight at hw
    let j0 : Fin (n + 1) := ⟨min (e 0) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    rw [Finset.sum_eq_single j0]
    · have hmon : (MvPowerSeries.X 0 : AuxSeries k) ^ j0.1 * (MvPowerSeries.X 1 : AuxSeries k) ^ (n - j0.1) =
          MvPowerSeries.monomial (Finsupp.single 0 j0.1 + Finsupp.single 1 (n - j0.1)) 1 := by
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
      rw [mul_comm, hmon, MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single 0 j0.1 + Finsupp.single 1 (n - j0.1) ≤ e := by
        intro u
        fin_cases u <;> simp [j0, Finsupp.single_apply] <;> omega
      rw [if_pos hle, one_mul]
      change MvPowerSeries.coeff e h =
        if min ((e - _ + _) 0) n = j0.1 then MvPowerSeries.coeff (e - _ + _) h else 0
      rw [tsub_add_cancel_of_le hle, if_pos rfl]
    · intro j _ hne
      have hmon : (MvPowerSeries.X 0 : AuxSeries k) ^ j.1 * (MvPowerSeries.X 1 : AuxSeries k) ^ (n - j.1) =
          MvPowerSeries.monomial (Finsupp.single 0 j.1 + Finsupp.single 1 (n - j.1)) 1 := by
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
      rw [mul_comm, hmon, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · rw [one_mul]
        change (if min ((e - _ + _) 0) n = j.1 then MvPowerSeries.coeff (e - _ + _) h else 0) = 0
        rw [tsub_add_cancel_of_le hle, if_neg]
        intro heq
        exact hne (Fin.ext heq.symm)
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot

/-- Weight module decomposition for negative weight `-n`: every weight-`(-n)` power series `h`
is a `B`-linear combination of `c^j * d^(n - j)` for `j = 0, ..., n`. -/
private lemma weight_neg_decomp {k : Type*} [Field k] {n : ℕ} {h : AuxSeries k}
    (hh : IsWeightHomogeneous (-(n : ℤ)) h) :
    ∃ β : Fin (n + 1) → balancedSubring k,
      h = ∑ j : Fin (n + 1), (β j).1 *
        ((MvPowerSeries.X 2 : AuxSeries k) ^ j.1 * (MvPowerSeries.X 3 : AuxSeries k) ^ (n - j.1)) := by
  let β_aux (j : Fin (n + 1)) : AuxSeries k := fun e =>
    let e' := e + (Finsupp.single 2 j.1 + Finsupp.single 3 (n - j.1))
    if min (e' 2) n = j.1 then MvPowerSeries.coeff e' h else 0
  have hβ_bal : ∀ j : Fin (n + 1), IsBalanced (β_aux j) := by
    intro j e he
    let e' : Fin 5 →₀ ℕ := e + (Finsupp.single 2 j.1 + Finsupp.single 3 (n - j.1))
    change (if min (e' 2) n = j.1 then MvPowerSeries.coeff e' h else 0) ≠ 0 at he
    split_ifs at he with hmin
    · have hw := hh _ he
      unfold monomialWeight at hw ⊢
      simp [e'] at hw
      have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
      omega
    · exact absurd rfl he
  refine ⟨fun j => ⟨β_aux j, hβ_bal j⟩, ?_⟩
  ext e
  rw [map_sum]
  by_cases hhe : MvPowerSeries.coeff e h = 0
  · rw [hhe]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hmon : (MvPowerSeries.X 2 : AuxSeries k) ^ j.1 * (MvPowerSeries.X 3 : AuxSeries k) ^ (n - j.1) =
        MvPowerSeries.monomial (Finsupp.single 2 j.1 + Finsupp.single 3 (n - j.1)) 1 := by
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
    rw [mul_comm, hmon, MvPowerSeries.coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]
      change (if min ((e - _ + _) 2) n = j.1 then MvPowerSeries.coeff (e - _ + _) h else 0) = 0
      rw [tsub_add_cancel_of_le hle, hhe, ite_self]
    · rfl
  · have hw := hh e hhe
    unfold monomialWeight at hw
    let j0 : Fin (n + 1) := ⟨min (e 2) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    rw [Finset.sum_eq_single j0]
    · have hmon : (MvPowerSeries.X 2 : AuxSeries k) ^ j0.1 * (MvPowerSeries.X 3 : AuxSeries k) ^ (n - j0.1) =
          MvPowerSeries.monomial (Finsupp.single 2 j0.1 + Finsupp.single 3 (n - j0.1)) 1 := by
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
      rw [mul_comm, hmon, MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single 2 j0.1 + Finsupp.single 3 (n - j0.1) ≤ e := by
        intro u
        fin_cases u <;> simp [j0, Finsupp.single_apply] <;> omega
      rw [if_pos hle, one_mul]
      change MvPowerSeries.coeff e h =
        if min ((e - _ + _) 2) n = j0.1 then MvPowerSeries.coeff (e - _ + _) h else 0
      rw [tsub_add_cancel_of_le hle, if_pos rfl]
    · intro j _ hne
      have hmon : (MvPowerSeries.X 2 : AuxSeries k) ^ j.1 * (MvPowerSeries.X 3 : AuxSeries k) ^ (n - j.1) =
          MvPowerSeries.monomial (Finsupp.single 2 j.1 + Finsupp.single 3 (n - j.1)) 1 := by
        rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
      rw [mul_comm, hmon, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · rw [one_mul]
        change (if min ((e - _ + _) 2) n = j.1 then MvPowerSeries.coeff (e - _ + _) h else 0) = 0
        rw [tsub_add_cancel_of_le hle, if_neg]
        intro heq
        exact hne (Fin.ext heq.symm)
      · rfl
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot

end ReflexiveHulls

/-! ### Section 5: Projective factorization on charts and overlaps -/

section ProjectiveFactorization

private lemma singGen_ne_zero (k : Type*) [Field k] (α : Fin 4) : singGen k α ≠ 0 := by
  intro h
  have h1 := congr_arg Subtype.val h
  fin_cases α
  · exact mul_ne_zero (prime_X_aux k 0).ne_zero (prime_X_aux k 2).ne_zero h1
  · exact mul_ne_zero (prime_X_aux k 0).ne_zero (prime_X_aux k 3).ne_zero h1
  · exact mul_ne_zero (prime_X_aux k 1).ne_zero (prime_X_aux k 2).ne_zero h1
  · exact mul_ne_zero (prime_X_aux k 1).ne_zero (prime_X_aux k 3).ne_zero h1

private lemma toFracB_singGen_ne_zero (k : Type*) [Field k] (α : Fin 4) :
    toFracB k (singGen k α) ≠ 0 :=
  (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr (singGen_ne_zero k α)

private lemma odp_rel_in_B (k : Type*) [Field k] :
    singGen k 0 * singGen k 3 = singGen k 1 * singGen k 2 := by
  apply Subtype.ext
  change (MvPowerSeries.X 0 * MvPowerSeries.X 2 : AuxSeries k) *
      (MvPowerSeries.X 1 * MvPowerSeries.X 3) =
    (MvPowerSeries.X 0 * MvPowerSeries.X 3) * (MvPowerSeries.X 1 * MvPowerSeries.X 2)
  ring

private lemma ratio_y_x_eq_w_z (k : Type*) [Field k] :
    toFracB k (singGen k 1) / toFracB k (singGen k 0) =
      toFracB k (singGen k 3) / toFracB k (singGen k 2) := by
  have hx := toFracB_singGen_ne_zero k 0
  have hz := toFracB_singGen_ne_zero k 2
  rw [div_eq_div_iff hx hz, ← map_mul, ← map_mul, mul_comm (singGen k 3), odp_rel_in_B]

private lemma ratio_x_y_eq_z_w (k : Type*) [Field k] :
    toFracB k (singGen k 0) / toFracB k (singGen k 1) =
      toFracB k (singGen k 2) / toFracB k (singGen k 3) := by
  have hy := toFracB_singGen_ne_zero k 1
  have hw := toFracB_singGen_ne_zero k 3
  rw [div_eq_div_iff hy hw, ← map_mul, ← map_mul, mul_comm (singGen k 2), odp_rel_in_B]

private lemma ratio_z_x_eq_w_y (k : Type*) [Field k] :
    toFracB k (singGen k 2) / toFracB k (singGen k 0) =
      toFracB k (singGen k 3) / toFracB k (singGen k 1) := by
  have hx := toFracB_singGen_ne_zero k 0
  have hy := toFracB_singGen_ne_zero k 1
  rw [div_eq_div_iff hx hy, ← map_mul, ← map_mul, mul_comm (singGen k 2),
    mul_comm (singGen k 3), odp_rel_in_B]

private lemma ratio_x_z_eq_y_w (k : Type*) [Field k] :
    toFracB k (singGen k 0) / toFracB k (singGen k 2) =
      toFracB k (singGen k 1) / toFracB k (singGen k 3) := by
  have hz := toFracB_singGen_ne_zero k 2
  have hw := toFracB_singGen_ne_zero k 3
  rw [div_eq_div_iff hz hw, ← map_mul, ← map_mul, odp_rel_in_B]

private lemma base_le_blowupChart {k : Type*} [Field k] {ι : Type*}
    (f : ι → balancedSubring k) (i : ι) :
    (toFracB k).range ≤ blowupChart f i := by
  rintro _ ⟨b, rfl⟩
  exact Subalgebra.algebraMap_mem _ b

private lemma blowupChart_le_iff {k : Type*} [Field k] {ι : Type*}
    (f : ι → balancedSubring k) (i : ι) (S : Subring (FracB k)) :
    blowupChart f i ≤ S ↔
      (toFracB k).range ≤ S ∧ ∀ j : ι, toFracB k (f j) / toFracB k (f i) ∈ S := by
  constructor
  · intro h
    refine ⟨(base_le_blowupChart f i).trans h, fun j => h ?_⟩
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  · rintro ⟨hB, hgen⟩
    intro x hx
    change x ∈ Algebra.adjoin (balancedSubring k) _ at hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩; exact hgen j
    · intro b; exact hB ⟨b, rfl⟩
    · intro _ _ _ _ ha hb; exact S.add_mem ha hb
    · intro _ _ _ _ ha hb; exact S.mul_mem ha hb

private lemma trivialCharts_le_big (k : Type*) [Field k] (α : Fin 4) :
    trivialCharts k 0 ≤ bigBlowupChart k α :=
  base_le_blowupChart (singGen k) α

private lemma smallPlusCharts_le_big (k : Type*) [Field k] (α : Fin 4) :
    smallPlusCharts k ((![0, 1, 0, 1] : Fin 4 → Fin 2) α) ≤ bigBlowupChart k α := by
  unfold smallPlusCharts
  rw [blowupChart_le_iff]
  refine ⟨base_le_blowupChart _ _, fun j => ?_⟩
  fin_cases α <;> fin_cases j <;> simp [bigBlowupChart]
  · rw [div_self (toFracB_singGen_ne_zero k 0)]; exact Subring.one_mem _
  · exact Algebra.subset_adjoin ⟨1, rfl⟩
  · exact Algebra.subset_adjoin ⟨0, rfl⟩
  · rw [div_self (toFracB_singGen_ne_zero k 1)]; exact Subring.one_mem _
  · rw [div_self (toFracB_singGen_ne_zero k 0)]; exact Subring.one_mem _
  · rw [ratio_y_x_eq_w_z]; exact Algebra.subset_adjoin ⟨3, rfl⟩
  · rw [ratio_x_y_eq_z_w]; exact Algebra.subset_adjoin ⟨2, rfl⟩
  · rw [div_self (toFracB_singGen_ne_zero k 1)]; exact Subring.one_mem _

private lemma smallMinusCharts_le_big (k : Type*) [Field k] (α : Fin 4) :
    smallMinusCharts k ((![0, 0, 1, 1] : Fin 4 → Fin 2) α) ≤ bigBlowupChart k α := by
  unfold smallMinusCharts
  rw [blowupChart_le_iff]
  refine ⟨base_le_blowupChart _ _, fun j => ?_⟩
  fin_cases α <;> fin_cases j <;> simp [bigBlowupChart]
  · rw [div_self (toFracB_singGen_ne_zero k 0)]; exact Subring.one_mem _
  · exact Algebra.subset_adjoin ⟨2, rfl⟩
  · rw [div_self (toFracB_singGen_ne_zero k 0)]; exact Subring.one_mem _
  · rw [ratio_z_x_eq_w_y]; exact Algebra.subset_adjoin ⟨3, rfl⟩
  · exact Algebra.subset_adjoin ⟨0, rfl⟩
  · rw [div_self (toFracB_singGen_ne_zero k 2)]; exact Subring.one_mem _
  · rw [ratio_x_z_eq_y_w]; exact Algebra.subset_adjoin ⟨1, rfl⟩
  · rw [div_self (toFracB_singGen_ne_zero k 2)]; exact Subring.one_mem _

/-- Cayley-Hamilton / Nakayama lemma on an integral domain subring `D ≤ K`:
if nonzero `h_0, ..., h_r ∈ D` satisfy `h_i⁻¹ ∈ D[h_0/h_i, ..., h_r/h_i]` for every `i`,
then `(h_0, ..., h_r) = D` (the unit ideal). -/
private lemma ideal_span_eq_top_of_inv_mem_adjoin {K : Type*} [Field K] {r : ℕ}
    (D : Subring K) (h : Fin (r + 1) → D) (hne : ∀ i, (h i).1 ≠ 0)
    (hinv : ∀ i : Fin (r + 1),
      (h i).1⁻¹ ∈ Subring.closure ((D : Set K) ∪ Set.range fun j => (h j).1 / (h i).1)) :
    Ideal.span (Set.range h) = ⊤ := by
  let L : Ideal D := Ideal.span (Set.range h)
  -- For each `i`, either `h i` is a unit in `D` (so `1 ∈ L`) or `∃ N ≥ 1, (h i)^(N-1) ∈ L^N`
  have hpow_step : ∀ i : Fin (r + 1), ∃ N : ℕ, 1 ≤ N ∧ (h i) ^ (N - 1) ∈ L ^ N := by
    intro i
    -- Subring `S_i = {x : K | ∃ N : ℕ, ∃ y ∈ L^N, (h i)^N * x = y}`
    let S_i : Subring K :=
      { carrier := {x | ∃ (N : ℕ) (y : D), y ∈ L ^ N ∧ (h i).1 ^ N * x = y.1}
        one_mem' := ⟨0, 1, by simp, by simp⟩
        zero_mem' := ⟨0, 0, Ideal.zero_mem _, by simp⟩
        add_mem' := by
          rintro x1 x2 ⟨N1, y1, hy1, hx1⟩ ⟨N2, y2, hy2, hx2⟩
          refine ⟨N1 + N2, (h i) ^ N2 * y1 + (h i) ^ N1 * y2, ?_, ?_⟩
          · refine Ideal.add_mem _ ?_ ?_
            · have h1 : (h i) ^ N2 ∈ L ^ N2 :=
                Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) N2
              rw [pow_add, mul_comm (L ^ N1)]
              exact Ideal.mul_mem_mul h1 hy1
            · have h2 : (h i) ^ N1 ∈ L ^ N1 :=
                Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) N1
              rw [pow_add]
              exact Ideal.mul_mem_mul h2 hy2
          · push_cast
            calc (h i).1 ^ (N1 + N2) * (x1 + x2)
                = (h i).1 ^ N2 * ((h i).1 ^ N1 * x1) + (h i).1 ^ N1 * ((h i).1 ^ N2 * x2) := by
                  rw [pow_add]; ring
              _ = (h i).1 ^ N2 * y1.1 + (h i).1 ^ N1 * y2.1 := by rw [hx1, hx2]
        neg_mem' := by
          rintro x ⟨N, y, hy, hx⟩
          exact ⟨N, -y, Submodule.neg_mem _ hy, by simp [hx]⟩
        mul_mem' := by
          rintro x1 x2 ⟨N1, y1, hy1, hx1⟩ ⟨N2, y2, hy2, hx2⟩
          refine ⟨N1 + N2, y1 * y2, ?_, ?_⟩
          · rw [pow_add]; exact Ideal.mul_mem_mul hy1 hy2
          · push_cast
            calc (h i).1 ^ (N1 + N2) * (x1 * x2)
                = ((h i).1 ^ N1 * x1) * ((h i).1 ^ N2 * x2) := by rw [pow_add]; ring
              _ = y1.1 * y2.1 := by rw [hx1, hx2] }
    have hsub : Subring.closure ((D : Set K) ∪ Set.range fun j => (h j).1 / (h i).1) ≤ S_i := by
      rw [Subring.closure_le]
      rintro x (hxD | ⟨j, rfl⟩)
      · exact ⟨0, ⟨x, hxD⟩, by simp, by simp⟩
      · refine ⟨1, h j, by simpa using Ideal.subset_span (Set.mem_range_self j), ?_⟩
        rw [pow_one, mul_div_cancel₀ _ (hne i)]
    obtain ⟨N, y, hy, hxy⟩ := hsub (hinv i)
    by_cases hN0 : N = 0
    · subst hN0
      simp only [pow_zero, one_mul] at hxy
      refine ⟨1, le_rfl, ?_⟩
      simp only [Nat.sub_self, pow_zero, pow_one]
      have h1 : (1 : D) = h i * y := by
        apply Subtype.ext
        change (1 : K) = (h i).1 * y.1
        rw [← hxy, mul_inv_cancel₀ (hne i)]
      rw [h1]
      exact Ideal.mul_mem_right y L (Ideal.subset_span ⟨i, rfl⟩)
    · refine ⟨N, Nat.one_le_iff_ne_zero.mpr hN0, ?_⟩
      have heq : (h i) ^ (N - 1) = y := by
        apply Subtype.ext
        push_cast
        have hpow : (h i).1 ^ N = (h i).1 ^ (N - 1) * (h i).1 := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hN0)]
        rw [hpow, mul_assoc, mul_inv_cancel₀ (hne i), mul_one] at hxy
        exact hxy
      rw [heq]
      exact hy
  let N_i : Fin (r + 1) → ℕ := fun i => (hpow_step i).choose
  have hN_ge : ∀ i, 1 ≤ N_i i := fun i => (hpow_step i).choose_spec.1
  have hN_mem : ∀ i, (h i) ^ (N_i i - 1) ∈ L ^ (N_i i) := fun i => (hpow_step i).choose_spec.2
  let K0 : ℕ := ∑ i : Fin (r + 1), N_i i
  -- Prove `L^K0 ≤ L^(K0 + 1)` by showing every product of `K0` generators lies in `L^(K0 + 1)`
  have hL_pow_le : L ^ K0 ≤ L ^ (K0 + 1) := by
    have hspan_pow : ∀ m : ℕ, L ^ m = Ideal.span ((fun f : Fin m → Fin (r + 1) => ∏ j, h (f j)) '' Set.univ) := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top]
        apply le_antisymm
        · rw [top_le_iff, Ideal.eq_top_iff_one]
          exact Ideal.subset_span ⟨Fin.elim0, Set.mem_univ _, by simp⟩
        · exact le_top
      | succ m ih =>
        rw [pow_succ, ih, Ideal.span_mul_span]
        apply le_antisymm
        · rw [Ideal.span_le]
          rintro _ ⟨a, ⟨f, -, rfl⟩, b, ⟨i, rfl⟩, rfl⟩
          refine Ideal.subset_span ⟨Fin.snoc f i, Set.mem_univ _, ?_⟩
          dsimp only
          rw [Fin.prod_univ_castSucc]
          simp [Fin.snoc]
        · rw [Ideal.span_le]
          rintro _ ⟨f, -, rfl⟩
          dsimp only
          rw [Fin.prod_univ_castSucc]
          exact Ideal.subset_span ⟨_, ⟨fun j => f j.castSucc, Set.mem_univ _, rfl⟩,
            _, ⟨f (Fin.last m), rfl⟩, rfl⟩
    rw [hspan_pow K0, Ideal.span_le]
    rintro _ ⟨g, -, rfl⟩
    dsimp only
    have hex : ∃ i0 : Fin (r + 1), N_i i0 ≤ (Finset.univ.filter fun j : Fin K0 => g j = i0).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ i : Fin (r + 1), (Finset.univ.filter fun j : Fin K0 => g j = i).card <
          ∑ i : Fin (r + 1), N_i i :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hall i)
      have hcard : ∑ i : Fin (r + 1), (Finset.univ.filter fun j : Fin K0 => g j = i).card = K0 := by
        rw [← Finset.card_biUnion]
        · have : Finset.univ.biUnion (fun i : Fin (r + 1) =>
              Finset.univ.filter fun j : Fin K0 => g j = i) = Finset.univ := by
            ext j; simp
          rw [this, Finset.card_univ, Fintype.card_fin]
        · intro i1 _ i2 _ hne
          rw [Function.onFun, Finset.disjoint_filter]
          intro j _ h1 h2; exact hne (h1.symm.trans h2)
      rw [hcard] at hlt
      exact lt_irrefl K0 hlt
    obtain ⟨i0, hi0⟩ := hex
    let S0 : Finset (Fin K0) := Finset.univ.filter fun j => g j = i0
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (le_trans (Nat.sub_le _ 1) hi0)
    have hprod_split : (∏ j : Fin K0, h (g j)) =
        (∏ j ∈ T, h (g j)) * (∏ j ∈ Finset.univ \ T, h (g j)) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff)]
      congr 1
      exact (Finset.union_sdiff_of_subset (Finset.subset_univ T)).symm
    have hT_eq : ∏ j ∈ T, h (g j) = (h i0) ^ (N_i i0 - 1) := by
      calc ∏ j ∈ T, h (g j) = ∏ _j ∈ T, h i0 := by
            apply Finset.prod_congr rfl
            intro j hj
            rw [(Finset.mem_filter.mp (hT_sub hj)).2]
        _ = (h i0) ^ T.card := Finset.prod_const _
        _ = (h i0) ^ (N_i i0 - 1) := by rw [hT_card]
    have hprod_mem : ∀ s : Finset (Fin K0), (∏ j ∈ s, h (g j)) ∈ L ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self (g a))) ih
    have hrest_mem : (∏ j ∈ Finset.univ \ T, h (g j)) ∈ L ^ (K0 - (N_i i0 - 1)) := by
      have hcard_rest : (Finset.univ \ T).card = K0 - (N_i i0 - 1) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT_card]
      rw [← hcard_rest]
      exact hprod_mem (Finset.univ \ T)
    rw [hprod_split, hT_eq]
    have hexp : N_i i0 + (K0 - (N_i i0 - 1)) = K0 + 1 := by
      have h1 : N_i i0 ≤ K0 := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      have h2 := hN_ge i0
      omega
    rw [← hexp, pow_add]
    exact Ideal.mul_mem_mul (hN_mem i0) hrest_mem
  have hLK_fg : (L ^ K0).FG := (Submodule.fg_span (Set.finite_range h)).pow K0
  have hLK_le : (L ^ K0 : Submodule D D) ≤ L • (L ^ K0 : Submodule D D) := by
    rw [smul_eq_mul, ← pow_succ']
    exact hL_pow_le
  obtain ⟨s, hsL, hs_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul L (L ^ K0) hLK_fg hLK_le
  have h0_mem : (h 0) ^ K0 ∈ L ^ K0 := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) K0
  have h0_ne : (h 0) ^ K0 ≠ 0 := by
    intro hzero
    have := congr_arg Subtype.val hzero
    push_cast at this
    exact pow_ne_zero K0 (hne 0) this
  have hmul0 : s * (h 0) ^ K0 = 0 := hs_ann _ h0_mem
  have hs0 : s = 0 := (mul_eq_zero.mp hmul0).resolve_right h0_ne
  rw [hs0, zero_sub] at hsL
  rw [Ideal.eq_top_iff_one]
  simpa using Submodule.neg_mem L hsL

/-- Radical-power helper: if `u, v ∈ C` satisfy `1 = ∑ j : Fin (n + 1), w j` with
`(w j)^n ∈ Ideal.span {u, v}` for all `j` (with `n ≥ 1`), then `Ideal.span {u, v} = ⊤`. -/
private lemma ideal_span_pair_eq_top_of_sum_rad {C : Type*} [CommRing C] {n : ℕ} (_hn : 1 ≤ n)
    {u v : C} {w : Fin (n + 1) → C}
    (hsum : ∑ j : Fin (n + 1), w j = 1)
    (hrad : ∀ j : Fin (n + 1), w j ^ n ∈ Ideal.span ({u, v} : Set C)) :
    Ideal.span ({u, v} : Set C) = ⊤ := by
  let I : Ideal C := Ideal.span {u, v}
  have hmem_rad : (1 : C) ∈ I.radical := by
    rw [← hsum]
    apply Ideal.sum_mem I.radical
    intro j _
    exact ⟨n, hrad j⟩
  obtain ⟨M, hM⟩ := hmem_rad
  rw [one_pow] at hM
  exact (Ideal.eq_top_iff_one I).mpr hM

private lemma localizeSubring_mono {k : Type*} [Field k] {S1 S2 : Subring (FracB k)}
    (h : S1 ≤ S2) (g : FracB k) :
    localizeSubring S1 g ≤ localizeSubring S2 g :=
  Subring.closure_mono (Set.union_subset_union_left _ h)

private lemma self_le_localizeSubring {k : Type*} [Field k] (S : Subring (FracB k)) (g : FracB k) :
    S ≤ localizeSubring S g :=
  fun _ hx => Subring.subset_closure (Or.inl hx)

private lemma inv_mem_localizeSubring {k : Type*} [Field k] (S : Subring (FracB k)) (g : FracB k) :
    g⁻¹ ∈ localizeSubring S g :=
  Subring.subset_closure (Or.inr rfl)

private lemma localizeSubring_one {k : Type*} [Field k] (S : Subring (FracB k)) :
    localizeSubring S 1 = S := by
  apply le_antisymm
  · rw [localizeSubring, Subring.closure_le]
    rintro x (hx | hx)
    · exact hx
    · rw [Set.mem_singleton_iff.mp hx, inv_one]; exact S.one_mem
  · exact self_le_localizeSubring S 1

/-- Uniqueness of any `B`-fixing ring homomorphism from `blowupChart f i` into a subring `T ≤ FracB k`. -/
private lemma unique_fixesBase_blowupChart {k : Type*} [Field k] {r : ℕ}
    {f : Fin (r + 1) → balancedSubring k} (hf : ∀ i, f i ≠ 0) (i : Fin (r + 1))
    {T : Subring (FracB k)}
    (hS : (toFracB k).range ≤ blowupChart f i)
    (hT : (toFracB k).range ≤ T)
    (psi : blowupChart f i →+* T)
    (hfix : FixesBase hS hT psi) :
    ∀ x : blowupChart f i, (psi x : FracB k) = x.1 := by
  have hfi_ne : toFracB k (f i) ≠ 0 :=
    (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr (hf i)
  -- The set of elements where `(psi x).1 = x.1` is a subring of `FracB k` containing `B` and `f j / f i`
  have hgen : ∀ j : Fin (r + 1),
      (psi ⟨toFracB k (f j) / toFracB k (f i), Algebra.subset_adjoin ⟨j, rfl⟩⟩ : FracB k) =
        toFracB k (f j) / toFracB k (f i) := by
    intro j
    let xj : blowupChart f i := ⟨toFracB k (f j) / toFracB k (f i), Algebra.subset_adjoin ⟨j, rfl⟩⟩
    let fi_el : blowupChart f i := ⟨toFracB k (f i), hS ⟨f i, rfl⟩⟩
    let fj_el : blowupChart f i := ⟨toFracB k (f j), hS ⟨f j, rfl⟩⟩
    have hmul : fi_el * xj = fj_el := by
      apply Subtype.ext
      change toFracB k (f i) * (toFracB k (f j) / toFracB k (f i)) = toFracB k (f j)
      exact mul_div_cancel₀ _ hfi_ne
    have hpsi_mul := congr_arg (fun z : T => (z : FracB k)) (congr_arg psi hmul)
    rw [map_mul, Subring.coe_mul, hfix (f i), hfix (f j)] at hpsi_mul
    change toFracB k (f i) * (psi xj : FracB k) = toFracB k (f j) at hpsi_mul
    exact (eq_div_iff_mul_eq hfi_ne).mpr (by rw [mul_comm]; exact hpsi_mul)
  intro ⟨x, hx⟩
  change x ∈ Algebra.adjoin (balancedSubring k) _ at hx
  refine Algebra.adjoin_induction
    (p := fun y hy => (psi ⟨y, hy⟩ : FracB k) = y) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩; exact hgen j
  · intro b
    have := congr_arg Subtype.val (hfix b)
    exact this
  · intro x1 x2 hx1 hx2 ih1 ih2
    have h1 : (⟨x1 + x2, (blowupChart f i).add_mem hx1 hx2⟩ : blowupChart f i) =
        ⟨x1, hx1⟩ + ⟨x2, hx2⟩ := rfl
    rw [h1, map_add, Subring.coe_add, ih1, ih2]
  · intro x1 x2 hx1 hx2 ih1 ih2
    have h1 : (⟨x1 * x2, (blowupChart f i).mul_mem hx1 hx2⟩ : blowupChart f i) =
        ⟨x1, hx1⟩ * ⟨x2, hx2⟩ := rfl
    rw [h1, map_mul, Subring.coe_mul, ih1, ih2]

/-- Auxiliary lemma: building the Zariski-local chart factorization from `SameBirationalCover`
and `W (τ α) ≤ bigBlowupChart k α`. -/
private lemma direct_local_factorization_of_cover {k : Type*} [Field k] {r : ℕ}
    {f : Fin (r + 1) → balancedSubring k} (hf : ∀ i, f i ≠ 0)
    {W : Fin 2 → Subring (FracB k)} {τ : Fin 4 → Fin 2}
    (hcover : SameBirationalCover f W)
    (hle : ∀ α : Fin 4, W (τ α) ≤ bigBlowupChart k α) :
    ∀ α : Fin 4,
      ∃ g : Fin (r + 1) → bigBlowupChart k α,
        Ideal.span (Set.range g) = ⊤ ∧
        (∀ i, (g i).1 ≠ 0) ∧
        (∀ i, blowupChart f i ≤ localizeSubring (bigBlowupChart k α) (g i).1) ∧
        (∀ (i : Fin (r + 1))
          (hS : (toFracB k).range ≤ blowupChart f i)
          (hT : (toFracB k).range ≤ localizeSubring (bigBlowupChart k α) (g i).1)
          (psi : blowupChart f i →+* localizeSubring (bigBlowupChart k α) (g i).1),
          FixesBase hS hT psi →
          ∀ x : blowupChart f i, (psi x : FracB k) = x.1) := by
  obtain ⟨h, u, hh_top, -, hh_ne, -, hloc_eq⟩ := hcover
  intro α
  let incl : W (τ α) →+* bigBlowupChart k α := Subring.inclusion (hle α)
  let g : Fin (r + 1) → bigBlowupChart k α := fun i => incl (h (τ α) i)
  refine ⟨g, ?_, fun i => hh_ne (τ α) i, fun i => ?_, fun i hS hT psi hfix =>
    unique_fixesBase_blowupChart hf i hS hT psi hfix⟩
  · -- `Ideal.span (Set.range g) = ⊤` follows by mapping `1 ∈ Ideal.span (Set.range (h (τ α)))` along `incl`
    have h1 : (1 : W (τ α)) ∈ Ideal.span (Set.range (h (τ α))) := by
      rw [hh_top (τ α)]; trivial
    rw [Ideal.eq_top_iff_one]
    have hmap := Ideal.mem_map_of_mem incl h1
    rw [map_one, Ideal.map_span, ← Set.range_comp] at hmap
    exact hmap
  · calc blowupChart f i
        ≤ localizeSubring (blowupChart f i) (u i (τ α)).1 :=
          self_le_localizeSubring _ _
      _ = localizeSubring (W (τ α)) (h (τ α) i).1 := hloc_eq (τ α) i
      _ ≤ localizeSubring (bigBlowupChart k α) (g i).1 :=
          localizeSubring_mono (hle α) (h (τ α) i).1

/-- Helper lemmas for weight homogeneity of products and powers in `AuxSeries k`. -/
private lemma isWeightHomogeneous_mul {k : Type*} [Field k] {m1 m2 : ℤ} {a b : AuxSeries k}
    (ha : IsWeightHomogeneous m1 a) (hb : IsWeightHomogeneous m2 b) :
    IsWeightHomogeneous (m1 + m2) (a * b) := by
  intro e he
  rw [MvPowerSeries.coeff_mul] at he
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← hsum, monomialWeight_add, ha x.1 (left_ne_zero_of_mul hne),
    hb x.2 (right_ne_zero_of_mul hne)]

private lemma isWeightHomogeneous_X {k : Type*} [Field k] (j : Fin 5) :
    IsWeightHomogeneous (monomialWeight (Finsupp.single j 1))
      (MvPowerSeries.X j : AuxSeries k) := by
  intro e he
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial] at he
  split_ifs at he with h
  · subst h; rfl
  · exact absurd rfl he

private lemma isWeightHomogeneous_pow {k : Type*} [Field k] {m1 : ℤ} {a : AuxSeries k} (n : ℕ)
    (ha : IsWeightHomogeneous m1 a) : IsWeightHomogeneous ((n : ℤ) * m1) (a ^ n) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact (balancedSubring k).one_mem
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact isWeightHomogeneous_mul ih ha

/-- Case 1 (`m < 0`) of `projective_factorization`: gives `W = smallMinusCharts k`. -/
private lemma projective_factorization_neg {k : Type*} [Field k] {r : ℕ}
    (f : Fin (r + 1) → balancedSubring k) (hf : ∀ i, f i ≠ 0)
    (hnp : HasNoExceptionalDivisors f)
    {m : ℤ} {g0 : AuxSeries k}
    (hg0_ne : g0 ≠ 0) (hg0_hom : IsWeightHomogeneous m g0)
    (hg0_dvd : ∀ i : Fin (r + 1), g0 ∣ (f i).1)
    (hg0_max : ∀ p : AuxSeries k, Prime p → ∃ i : Fin (r + 1), ¬ (p * g0) ∣ (f i).1)
    (hm_neg : m < 0) :
    SameBirationalCover f (smallMinusCharts k) := by
  have hfi_fne : ∀ i : Fin (r + 1), toFracB k (f i) ≠ 0 := fun i =>
    (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr (hf i)
  let n : ℕ := (-m).toNat
  have hn_pos : 1 ≤ n := by omega
  have hn_eq : (n : ℤ) = -m := by omega
  have hy_bal : ∀ j : Fin (n + 1), IsBalanced (g0 * ((MvPowerSeries.X 0 : AuxSeries k) ^ j.1 *
      (MvPowerSeries.X 1 : AuxSeries k) ^ (n - j.1))) := by
    intro j
    have h0 : monomialWeight (Finsupp.single (0 : Fin 5) 1) = 1 := by simp [monomialWeight]
    have h1 : monomialWeight (Finsupp.single (1 : Fin 5) 1) = 1 := by simp [monomialWeight]
    have hprod := isWeightHomogeneous_mul hg0_hom
      (isWeightHomogeneous_mul (isWeightHomogeneous_pow j.1 (isWeightHomogeneous_X 0))
        (isWeightHomogeneous_pow (n - j.1) (isWeightHomogeneous_X 1)))
    rw [h0, h1] at hprod
    have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
    have hw0 : m + ((j.1 : ℤ) * 1 + ((n - j.1 : ℕ) : ℤ) * 1) = 0 := by omega
    rw [hw0] at hprod
    exact hprod
  let y_el (j : Fin (n + 1)) : balancedSubring k :=
    ⟨g0 * ((MvPowerSeries.X 0 : AuxSeries k) ^ j.1 * (MvPowerSeries.X 1 : AuxSeries k) ^ (n - j.1)),
      hy_bal j⟩
  have hy_ne : ∀ j : Fin (n + 1), y_el j ≠ 0 := by
    intro j h0
    have h1 := congr_arg Subtype.val h0
    exact mul_ne_zero hg0_ne
      (mul_ne_zero (pow_ne_zero _ (prime_X_aux k 0).ne_zero)
        (pow_ne_zero _ (prime_X_aux k 1).ne_zero)) h1
  have hy_fne : ∀ j : Fin (n + 1), toFracB k (y_el j) ≠ 0 := fun j =>
    (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr (hy_ne j)
  have hy_ref : ∀ j : Fin (n + 1), MemReflexiveHull f (y_el j) := fun j =>
    (memReflexiveHull_iff_dvd_gcd hf hg0_ne hg0_hom hg0_dvd hg0_max (y_el j)).mpr ⟨_, rfl⟩
  let zx : FracB k := toFracB k (singGen k 2) / toFracB k (singGen k 0)
  let xz : FracB k := toFracB k (singGen k 0) / toFracB k (singGen k 2)
  have hzx_mem : zx ∈ smallMinusCharts k 0 := Algebra.subset_adjoin ⟨1, rfl⟩
  have hxz_mem : xz ∈ smallMinusCharts k 1 := Algebra.subset_adjoin ⟨0, rfl⟩
  have hy_ratio_0 : ∀ j : Fin (n + 1),
      toFracB k (y_el j) / toFracB k (y_el (Fin.last n)) = zx ^ (n - j.1) := by
    intro j
    have hxn : toFracB k (singGen k 0) ^ (n - j.1) ≠ 0 :=
      pow_ne_zero _ (toFracB_singGen_ne_zero k 0)
    rw [div_pow, div_eq_div_iff (hy_fne (Fin.last n)) hxn, ← map_pow, ← map_pow,
      ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, y_el, Fin.val_last, Nat.sub_self,
      pow_zero, mul_one, singGen, balancedCoord, substTuple]
    have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
    have hexp : (MvPowerSeries.X 0 : AuxSeries k) ^ j.1 *
        (MvPowerSeries.X 0 : AuxSeries k) ^ (n - j.1) =
        (MvPowerSeries.X 0 : AuxSeries k) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    calc g0 * (MvPowerSeries.X 0 ^ j.1 * MvPowerSeries.X 1 ^ (n - j.1)) *
          (MvPowerSeries.X 0 * MvPowerSeries.X 2) ^ (n - j.1)
        = g0 * (MvPowerSeries.X 0 ^ j.1 * MvPowerSeries.X 0 ^ (n - j.1)) *
          (MvPowerSeries.X 1 * MvPowerSeries.X 2) ^ (n - j.1) := by
          rw [mul_pow, mul_pow]; ring
      _ = g0 * MvPowerSeries.X 0 ^ n * (MvPowerSeries.X 1 * MvPowerSeries.X 2) ^ (n - j.1) := by
          rw [hexp]
      _ = (MvPowerSeries.X 1 * MvPowerSeries.X 2) ^ (n - j.1) * (g0 * MvPowerSeries.X 0 ^ n) := by
          ring
  have hy_ratio_1 : ∀ j : Fin (n + 1),
      toFracB k (y_el j) / toFracB k (y_el 0) = xz ^ j.1 := by
    intro j
    have hzn : toFracB k (singGen k 2) ^ j.1 ≠ 0 :=
      pow_ne_zero _ (toFracB_singGen_ne_zero k 2)
    rw [div_pow, div_eq_div_iff (hy_fne 0) hzn, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, y_el, Fin.val_zero, pow_zero, one_mul,
      Nat.sub_zero, singGen, balancedCoord, substTuple]
    have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
    have hexp : (MvPowerSeries.X 1 : AuxSeries k) ^ (n - j.1) *
        (MvPowerSeries.X 1 : AuxSeries k) ^ j.1 =
        (MvPowerSeries.X 1 : AuxSeries k) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    calc g0 * (MvPowerSeries.X 0 ^ j.1 * MvPowerSeries.X 1 ^ (n - j.1)) *
          (MvPowerSeries.X 1 * MvPowerSeries.X 2) ^ j.1
        = g0 * (MvPowerSeries.X 1 ^ (n - j.1) * MvPowerSeries.X 1 ^ j.1) *
          (MvPowerSeries.X 0 * MvPowerSeries.X 2) ^ j.1 := by
          rw [mul_pow, mul_pow]; ring
      _ = g0 * MvPowerSeries.X 1 ^ n * (MvPowerSeries.X 0 * MvPowerSeries.X 2) ^ j.1 := by
          rw [hexp]
      _ = (MvPowerSeries.X 0 * MvPowerSeries.X 2) ^ j.1 * (g0 * MvPowerSeries.X 1 ^ n) := by
          ring
  have hf_decomp : ∀ i : Fin (r + 1), ∃ β : Fin (n + 1) → balancedSubring k,
      f i = ∑ j : Fin (n + 1), β j * y_el j := by
    intro i
    obtain ⟨hi, hfi⟩ := hg0_dvd i
    have hhi_hom : IsWeightHomogeneous (n : ℤ) hi := by
      rw [hn_eq]; exact isWeightHomogeneous_of_mul_balanced hg0_ne hg0_hom (hfi ▸ (f i).2)
    obtain ⟨β, hβ⟩ := weight_pos_decomp hhi_hom
    refine ⟨β, ?_⟩
    apply Subtype.ext
    rw [hfi, hβ, Finset.mul_sum]
    simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, y_el]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hh0_mem : ∀ i : Fin (r + 1),
      toFracB k (f i) / toFracB k (y_el (Fin.last n)) ∈ smallMinusCharts k 0 := by
    intro i
    obtain ⟨β, hβ⟩ := hf_decomp i
    rw [hβ, map_sum, Finset.sum_div]
    apply (smallMinusCharts k 0).sum_mem
    intro j _
    rw [map_mul, mul_div_assoc, hy_ratio_0 j]
    exact (smallMinusCharts k 0).mul_mem (base_le_blowupChart _ _ ⟨β j, rfl⟩)
      (Subring.pow_mem _ hzx_mem _)
  have hh1_mem : ∀ i : Fin (r + 1),
      toFracB k (f i) / toFracB k (y_el 0) ∈ smallMinusCharts k 1 := by
    intro i
    obtain ⟨β, hβ⟩ := hf_decomp i
    rw [hβ, map_sum, Finset.sum_div]
    apply (smallMinusCharts k 1).sum_mem
    intro j _
    rw [map_mul, mul_div_assoc, hy_ratio_1 j]
    exact (smallMinusCharts k 1).mul_mem (base_le_blowupChart _ _ ⟨β j, rfl⟩)
      (Subring.pow_mem _ hxz_mem _)
  let h : ∀ a : Fin 2, Fin (r + 1) → smallMinusCharts k a :=
    Fin.cases (fun i => ⟨toFracB k (f i) / toFracB k (y_el (Fin.last n)), hh0_mem i⟩)
      (Fin.cases (fun i => ⟨toFracB k (f i) / toFracB k (y_el 0), hh1_mem i⟩) fun i => i.elim0)
  let u : ∀ i : Fin (r + 1), Fin 2 → blowupChart f i := fun i =>
    Fin.cases ⟨toFracB k (y_el (Fin.last n)) / toFracB k (f i), hnp _ (hy_ref (Fin.last n)) i⟩
      (Fin.cases ⟨toFracB k (y_el 0) / toFracB k (f i), hnp _ (hy_ref 0) i⟩ Fin.elim0)
  have hh_ne : ∀ a i, (h a i).1 ≠ 0 := by
    intro a i
    fin_cases a
    · exact div_ne_zero (hfi_fne i) (hy_fne (Fin.last n))
    · exact div_ne_zero (hfi_fne i) (hy_fne 0)
  have hu_ne : ∀ i a, (u i a).1 ≠ 0 := by
    intro i a
    fin_cases a
    · exact div_ne_zero (hy_fne (Fin.last n)) (hfi_fne i)
    · exact div_ne_zero (hy_fne 0) (hfi_fne i)
  have hh_top : ∀ a : Fin 2, Ideal.span (Set.range (h a)) = ⊤ := by
    intro a
    apply ideal_span_eq_top_of_inv_mem_adjoin (smallMinusCharts k a) (h a) (hh_ne a)
    intro i
    have hchart_sub : blowupChart f i ≤
        Subring.closure ((smallMinusCharts k a : Set (FracB k)) ∪
          Set.range fun j => (h a j).1 / (h a i).1) := by
      rw [blowupChart_le_iff]
      refine ⟨(base_le_blowupChart _ _).trans (fun _ hx => Subring.subset_closure (Or.inl hx)),
        fun j => ?_⟩
      have hrat : toFracB k (f j) / toFracB k (f i) = (h a j).1 / (h a i).1 := by
        fin_cases a
        · change toFracB k (f j) / toFracB k (f i) =
            (toFracB k (f j) / toFracB k (y_el (Fin.last n))) /
            (toFracB k (f i) / toFracB k (y_el (Fin.last n)))
          field_simp [hfi_fne i, hy_fne (Fin.last n)]
        · change toFracB k (f j) / toFracB k (f i) =
            (toFracB k (f j) / toFracB k (y_el 0)) / (toFracB k (f i) / toFracB k (y_el 0))
          field_simp [hfi_fne i, hy_fne 0]
      rw [hrat]
      exact Subring.subset_closure (Or.inr ⟨j, rfl⟩)
    apply hchart_sub
    fin_cases a
    · change (toFracB k (f i) / toFracB k (y_el (Fin.last n)))⁻¹ ∈ blowupChart f i
      rw [inv_div]
      exact hnp _ (hy_ref (Fin.last n)) i
    · change (toFracB k (f i) / toFracB k (y_el 0))⁻¹ ∈ blowupChart f i
      rw [inv_div]
      exact hnp _ (hy_ref 0) i
  have hu_top : ∀ i : Fin (r + 1), Ideal.span (Set.range (u i)) = ⊤ := by
    intro i
    obtain ⟨β, hβ⟩ := hf_decomp i
    let w : Fin (n + 1) → blowupChart f i := fun j =>
      ⟨toFracB k (β j) * (toFracB k (y_el j) / toFracB k (f i)),
        (blowupChart f i).mul_mem (base_le_blowupChart _ _ ⟨β j, rfl⟩) (hnp _ (hy_ref j) i)⟩
    have hw_sum : ∑ j : Fin (n + 1), w j = 1 := by
      apply Subtype.ext
      push_cast
      change ∑ j : Fin (n + 1), toFracB k (β j) * (toFracB k (y_el j) / toFracB k (f i)) = 1
      simp_rw [← mul_div_assoc, ← Finset.sum_div, ← map_mul, ← map_sum, ← hβ,
        div_self (hfi_fne i)]
    have hw_rad : ∀ j : Fin (n + 1), w j ^ n ∈ Ideal.span ({u i 0, u i 1} : Set (blowupChart f i)) := by
      intro j
      have hpow_rel : (⟨toFracB k (y_el j) / toFracB k (f i), hnp _ (hy_ref j) i⟩ : blowupChart f i) ^ n =
          (u i 0) ^ j.1 * (u i 1) ^ (n - j.1) := by
        apply Subtype.ext
        push_cast
        change (toFracB k (y_el j) / toFracB k (f i)) ^ n =
          (toFracB k (y_el (Fin.last n)) / toFracB k (f i)) ^ j.1 *
          (toFracB k (y_el 0) / toFracB k (f i)) ^ (n - j.1)
        have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
        rw [div_pow, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hj]
        congr 1
        rw [← map_pow, ← map_pow, ← map_pow, ← map_mul]
        congr 1
        apply Subtype.ext
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow, y_el, Fin.val_last, Fin.val_zero,
          Nat.sub_self, Nat.sub_zero, pow_zero, one_mul, mul_one]
        have hg0_pow : g0 ^ j.1 * g0 ^ (n - j.1) = g0 ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        calc (g0 * (MvPowerSeries.X 0 ^ j.1 * MvPowerSeries.X 1 ^ (n - j.1))) ^ n
            = g0 ^ n * ((MvPowerSeries.X 0 ^ n) ^ j.1 * (MvPowerSeries.X 1 ^ n) ^ (n - j.1)) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j.1 n, mul_comm (n - j.1) n,
                pow_mul, pow_mul]
          _ = (g0 ^ j.1 * g0 ^ (n - j.1)) *
              ((MvPowerSeries.X 0 ^ n) ^ j.1 * (MvPowerSeries.X 1 ^ n) ^ (n - j.1)) := by
              rw [hg0_pow]
          _ = (g0 * MvPowerSeries.X 0 ^ n) ^ j.1 * (g0 * MvPowerSeries.X 1 ^ n) ^ (n - j.1) := by
              rw [mul_pow, mul_pow]; ring
      have hw_eq : w j ^ n =
          (⟨toFracB k (β j), base_le_blowupChart _ _ ⟨β j, rfl⟩⟩ : blowupChart f i) ^ n *
          ((u i 0) ^ j.1 * (u i 1) ^ (n - j.1)) := by
        rw [← hpow_rel, ← mul_pow]
        rfl
      rw [hw_eq]
      apply Ideal.mul_mem_left
      by_cases hj0 : j.1 = 0
      · rw [hj0, pow_zero, one_mul, Nat.sub_zero, ← Nat.sub_add_cancel hn_pos, pow_succ]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
      · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
        rw [← Nat.sub_add_cancel hj1, pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    have hrange : Set.range (u i) = {u i 0, u i 1} := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    rw [hrange]
    exact ideal_span_pair_eq_top_of_sum_rad hn_pos hw_sum hw_rad
  have hloc_eq : ∀ a i,
      localizeSubring (blowupChart f i) (u i a).1 =
        localizeSubring (smallMinusCharts k a) (h a i).1 := by
    intro a i
    apply le_antisymm
    · rw [localizeSubring, Subring.closure_le]
      rintro x (hx | hx)
      · have hsub : blowupChart f i ≤ localizeSubring (smallMinusCharts k a) (h a i).1 := by
          rw [blowupChart_le_iff]
          refine ⟨(base_le_blowupChart _ _).trans (self_le_localizeSubring _ _), fun j => ?_⟩
          have hrat : toFracB k (f j) / toFracB k (f i) = (h a j).1 * (h a i).1⁻¹ := by
            fin_cases a
            · change toFracB k (f j) / toFracB k (f i) =
                (toFracB k (f j) / toFracB k (y_el (Fin.last n))) *
                (toFracB k (f i) / toFracB k (y_el (Fin.last n)))⁻¹
              field_simp [hfi_fne i, hy_fne (Fin.last n)]
            · change toFracB k (f j) / toFracB k (f i) =
                (toFracB k (f j) / toFracB k (y_el 0)) *
                (toFracB k (f i) / toFracB k (y_el 0))⁻¹
              field_simp [hfi_fne i, hy_fne 0]
          rw [hrat]
          exact Subring.mul_mem _ (self_le_localizeSubring _ _ (h a j).2) (inv_mem_localizeSubring _ _)
        exact hsub hx
      · rw [Set.mem_singleton_iff.mp hx]
        have hinv_eq : (u i a).1⁻¹ = (h a i).1 := by
          fin_cases a
          · change (toFracB k (y_el (Fin.last n)) / toFracB k (f i))⁻¹ =
              toFracB k (f i) / toFracB k (y_el (Fin.last n))
            exact inv_div _ _
          · change (toFracB k (y_el 0) / toFracB k (f i))⁻¹ =
              toFracB k (f i) / toFracB k (y_el 0)
            exact inv_div _ _
        rw [hinv_eq]
        exact self_le_localizeSubring _ _ (h a i).2
    · rw [localizeSubring, Subring.closure_le]
      rintro x (hx | hx)
      · have hsub : smallMinusCharts k a ≤ localizeSubring (blowupChart f i) (u i a).1 := by
          rw [smallMinusCharts, blowupChart_le_iff]
          refine ⟨(base_le_blowupChart _ _).trans (self_le_localizeSubring _ _), fun j => ?_⟩
          fin_cases a <;> fin_cases j <;> simp
          · rw [div_self (toFracB_singGen_ne_zero k 0)]; exact Subring.one_mem _
          · let jprev : Fin (n + 1) := ⟨n - 1, by omega⟩
            have hzx_eq : toFracB k (singGen k 2) / toFracB k (singGen k 0) =
                (toFracB k (y_el jprev) / toFracB k (f i)) * (u i 0).1⁻¹ := by
              have h1 := hy_ratio_0 jprev
              have hsub1 : n - jprev.1 = 1 := by dsimp [jprev]; omega
              rw [hsub1, pow_one] at h1
              change zx = (toFracB k (y_el jprev) / toFracB k (f i)) *
                (toFracB k (y_el (Fin.last n)) / toFracB k (f i))⁻¹
              rw [← h1]
              field_simp [hfi_fne i, hy_fne (Fin.last n)]
            rw [hzx_eq]
            exact Subring.mul_mem _ (self_le_localizeSubring _ _ (hnp _ (hy_ref jprev) i))
              (inv_mem_localizeSubring _ _)
          · let jone : Fin (n + 1) := ⟨1, by omega⟩
            have hxz_eq : toFracB k (singGen k 0) / toFracB k (singGen k 2) =
                (toFracB k (y_el jone) / toFracB k (f i)) * (u i 1).1⁻¹ := by
              have h1 := hy_ratio_1 jone
              have hj1 : jone.1 = 1 := rfl
              rw [hj1, pow_one] at h1
              change xz = (toFracB k (y_el jone) / toFracB k (f i)) *
                (toFracB k (y_el 0) / toFracB k (f i))⁻¹
              rw [← h1]
              field_simp [hfi_fne i, hy_fne 0]
            rw [hxz_eq]
            exact Subring.mul_mem _ (self_le_localizeSubring _ _ (hnp _ (hy_ref jone) i))
              (inv_mem_localizeSubring _ _)
          · rw [div_self (toFracB_singGen_ne_zero k 2)]; exact Subring.one_mem _
        exact hsub hx
      · rw [Set.mem_singleton_iff.mp hx]
        have hinv_eq : (h a i).1⁻¹ = (u i a).1 := by
          fin_cases a
          · change (toFracB k (f i) / toFracB k (y_el (Fin.last n)))⁻¹ =
              toFracB k (y_el (Fin.last n)) / toFracB k (f i)
            exact inv_div _ _
          · change (toFracB k (f i) / toFracB k (y_el 0))⁻¹ =
              toFracB k (y_el 0) / toFracB k (f i)
            exact inv_div _ _
        rw [hinv_eq]
        exact self_le_localizeSubring _ _ (u i a).2
  exact ⟨h, u, hh_top, hu_top, hh_ne, hu_ne, hloc_eq⟩

/-- Case 3 (`m > 0`) of `projective_factorization`: gives `W = smallPlusCharts k`. -/
private lemma projective_factorization_pos {k : Type*} [Field k] {r : ℕ}
    (f : Fin (r + 1) → balancedSubring k) (hf : ∀ i, f i ≠ 0)
    (hnp : HasNoExceptionalDivisors f)
    {m : ℤ} {g0 : AuxSeries k}
    (hg0_ne : g0 ≠ 0) (hg0_hom : IsWeightHomogeneous m g0)
    (hg0_dvd : ∀ i : Fin (r + 1), g0 ∣ (f i).1)
    (hg0_max : ∀ p : AuxSeries k, Prime p → ∃ i : Fin (r + 1), ¬ (p * g0) ∣ (f i).1)
    (hm_pos : 0 < m) :
    SameBirationalCover f (smallPlusCharts k) := by
  have hfi_fne : ∀ i : Fin (r + 1), toFracB k (f i) ≠ 0 := fun i =>
    (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr (hf i)
  let n : ℕ := m.toNat
  have hn_pos : 1 ≤ n := by omega
  have hn_eq : (n : ℤ) = m := by omega
  have hy_bal : ∀ j : Fin (n + 1), IsBalanced (g0 * ((MvPowerSeries.X 2 : AuxSeries k) ^ j.1 *
      (MvPowerSeries.X 3 : AuxSeries k) ^ (n - j.1))) := by
    intro j
    have h2 : monomialWeight (Finsupp.single (2 : Fin 5) 1) = -1 := by simp [monomialWeight]
    have h3 : monomialWeight (Finsupp.single (3 : Fin 5) 1) = -1 := by simp [monomialWeight]
    have hprod := isWeightHomogeneous_mul hg0_hom
      (isWeightHomogeneous_mul (isWeightHomogeneous_pow j.1 (isWeightHomogeneous_X 2))
        (isWeightHomogeneous_pow (n - j.1) (isWeightHomogeneous_X 3)))
    rw [h2, h3] at hprod
    have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
    have hw0 : m + ((j.1 : ℤ) * -1 + ((n - j.1 : ℕ) : ℤ) * -1) = 0 := by omega
    rw [hw0] at hprod
    exact hprod
  let y_el (j : Fin (n + 1)) : balancedSubring k :=
    ⟨g0 * ((MvPowerSeries.X 2 : AuxSeries k) ^ j.1 * (MvPowerSeries.X 3 : AuxSeries k) ^ (n - j.1)),
      hy_bal j⟩
  have hy_ne : ∀ j : Fin (n + 1), y_el j ≠ 0 := by
    intro j h0
    have h1 := congr_arg Subtype.val h0
    exact mul_ne_zero hg0_ne
      (mul_ne_zero (pow_ne_zero _ (prime_X_aux k 2).ne_zero)
        (pow_ne_zero _ (prime_X_aux k 3).ne_zero)) h1
  have hy_fne : ∀ j : Fin (n + 1), toFracB k (y_el j) ≠ 0 := fun j =>
    (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr (hy_ne j)
  have hy_ref : ∀ j : Fin (n + 1), MemReflexiveHull f (y_el j) := fun j =>
    (memReflexiveHull_iff_dvd_gcd hf hg0_ne hg0_hom hg0_dvd hg0_max (y_el j)).mpr ⟨_, rfl⟩
  let yx : FracB k := toFracB k (singGen k 1) / toFracB k (singGen k 0)
  let xy : FracB k := toFracB k (singGen k 0) / toFracB k (singGen k 1)
  have hyx_mem : yx ∈ smallPlusCharts k 0 := Algebra.subset_adjoin ⟨1, rfl⟩
  have hxy_mem : xy ∈ smallPlusCharts k 1 := Algebra.subset_adjoin ⟨0, rfl⟩
  have hy_ratio_0 : ∀ j : Fin (n + 1),
      toFracB k (y_el j) / toFracB k (y_el (Fin.last n)) = yx ^ (n - j.1) := by
    intro j
    have hxn : toFracB k (singGen k 0) ^ (n - j.1) ≠ 0 :=
      pow_ne_zero _ (toFracB_singGen_ne_zero k 0)
    rw [div_pow, div_eq_div_iff (hy_fne (Fin.last n)) hxn, ← map_pow, ← map_pow,
      ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, y_el, Fin.val_last, Nat.sub_self,
      pow_zero, mul_one, singGen, balancedCoord, substTuple]
    have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
    have hexp : (MvPowerSeries.X 2 : AuxSeries k) ^ j.1 *
        (MvPowerSeries.X 2 : AuxSeries k) ^ (n - j.1) =
        (MvPowerSeries.X 2 : AuxSeries k) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    calc g0 * (MvPowerSeries.X 2 ^ j.1 * MvPowerSeries.X 3 ^ (n - j.1)) *
          (MvPowerSeries.X 0 * MvPowerSeries.X 2) ^ (n - j.1)
        = g0 * (MvPowerSeries.X 2 ^ j.1 * MvPowerSeries.X 2 ^ (n - j.1)) *
          (MvPowerSeries.X 0 * MvPowerSeries.X 3) ^ (n - j.1) := by
          rw [mul_pow, mul_pow]; ring
      _ = g0 * MvPowerSeries.X 2 ^ n * (MvPowerSeries.X 0 * MvPowerSeries.X 3) ^ (n - j.1) := by
          rw [hexp]
      _ = (MvPowerSeries.X 0 * MvPowerSeries.X 3) ^ (n - j.1) * (g0 * MvPowerSeries.X 2 ^ n) := by
          ring
  have hy_ratio_1 : ∀ j : Fin (n + 1),
      toFracB k (y_el j) / toFracB k (y_el 0) = xy ^ j.1 := by
    intro j
    have hyn : toFracB k (singGen k 1) ^ j.1 ≠ 0 :=
      pow_ne_zero _ (toFracB_singGen_ne_zero k 1)
    rw [div_pow, div_eq_div_iff (hy_fne 0) hyn, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, y_el, Fin.val_zero, pow_zero, one_mul,
      Nat.sub_zero, singGen, balancedCoord, substTuple]
    have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
    have hexp : (MvPowerSeries.X 3 : AuxSeries k) ^ (n - j.1) *
        (MvPowerSeries.X 3 : AuxSeries k) ^ j.1 =
        (MvPowerSeries.X 3 : AuxSeries k) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    calc g0 * (MvPowerSeries.X 2 ^ j.1 * MvPowerSeries.X 3 ^ (n - j.1)) *
          (MvPowerSeries.X 0 * MvPowerSeries.X 3) ^ j.1
        = g0 * (MvPowerSeries.X 3 ^ (n - j.1) * MvPowerSeries.X 3 ^ j.1) *
          (MvPowerSeries.X 0 * MvPowerSeries.X 2) ^ j.1 := by
          rw [mul_pow, mul_pow]; ring
      _ = g0 * MvPowerSeries.X 3 ^ n * (MvPowerSeries.X 0 * MvPowerSeries.X 2) ^ j.1 := by
          rw [hexp]
      _ = (MvPowerSeries.X 0 * MvPowerSeries.X 2) ^ j.1 * (g0 * MvPowerSeries.X 3 ^ n) := by
          ring
  have hf_decomp : ∀ i : Fin (r + 1), ∃ β : Fin (n + 1) → balancedSubring k,
      f i = ∑ j : Fin (n + 1), β j * y_el j := by
    intro i
    obtain ⟨hi, hfi⟩ := hg0_dvd i
    have hhi_hom : IsWeightHomogeneous (-(n : ℤ)) hi := by
      rw [hn_eq]; exact isWeightHomogeneous_of_mul_balanced hg0_ne hg0_hom (hfi ▸ (f i).2)
    obtain ⟨β, hβ⟩ := weight_neg_decomp hhi_hom
    refine ⟨β, ?_⟩
    apply Subtype.ext
    rw [hfi, hβ, Finset.mul_sum]
    simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, y_el]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hh0_mem : ∀ i : Fin (r + 1),
      toFracB k (f i) / toFracB k (y_el (Fin.last n)) ∈ smallPlusCharts k 0 := by
    intro i
    obtain ⟨β, hβ⟩ := hf_decomp i
    rw [hβ, map_sum, Finset.sum_div]
    apply (smallPlusCharts k 0).sum_mem
    intro j _
    rw [map_mul, mul_div_assoc, hy_ratio_0 j]
    exact (smallPlusCharts k 0).mul_mem (base_le_blowupChart _ _ ⟨β j, rfl⟩)
      (Subring.pow_mem _ hyx_mem _)
  have hh1_mem : ∀ i : Fin (r + 1),
      toFracB k (f i) / toFracB k (y_el 0) ∈ smallPlusCharts k 1 := by
    intro i
    obtain ⟨β, hβ⟩ := hf_decomp i
    rw [hβ, map_sum, Finset.sum_div]
    apply (smallPlusCharts k 1).sum_mem
    intro j _
    rw [map_mul, mul_div_assoc, hy_ratio_1 j]
    exact (smallPlusCharts k 1).mul_mem (base_le_blowupChart _ _ ⟨β j, rfl⟩)
      (Subring.pow_mem _ hxy_mem _)
  let h : ∀ a : Fin 2, Fin (r + 1) → smallPlusCharts k a :=
    Fin.cases (fun i => ⟨toFracB k (f i) / toFracB k (y_el (Fin.last n)), hh0_mem i⟩)
      (Fin.cases (fun i => ⟨toFracB k (f i) / toFracB k (y_el 0), hh1_mem i⟩) fun i => i.elim0)
  let u : ∀ i : Fin (r + 1), Fin 2 → blowupChart f i := fun i =>
    Fin.cases ⟨toFracB k (y_el (Fin.last n)) / toFracB k (f i), hnp _ (hy_ref (Fin.last n)) i⟩
      (Fin.cases ⟨toFracB k (y_el 0) / toFracB k (f i), hnp _ (hy_ref 0) i⟩ Fin.elim0)
  have hh_ne : ∀ a i, (h a i).1 ≠ 0 := by
    intro a i
    fin_cases a
    · exact div_ne_zero (hfi_fne i) (hy_fne (Fin.last n))
    · exact div_ne_zero (hfi_fne i) (hy_fne 0)
  have hu_ne : ∀ i a, (u i a).1 ≠ 0 := by
    intro i a
    fin_cases a
    · exact div_ne_zero (hy_fne (Fin.last n)) (hfi_fne i)
    · exact div_ne_zero (hy_fne 0) (hfi_fne i)
  have hh_top : ∀ a : Fin 2, Ideal.span (Set.range (h a)) = ⊤ := by
    intro a
    apply ideal_span_eq_top_of_inv_mem_adjoin (smallPlusCharts k a) (h a) (hh_ne a)
    intro i
    have hchart_sub : blowupChart f i ≤
        Subring.closure ((smallPlusCharts k a : Set (FracB k)) ∪
          Set.range fun j => (h a j).1 / (h a i).1) := by
      rw [blowupChart_le_iff]
      refine ⟨(base_le_blowupChart _ _).trans (fun _ hx => Subring.subset_closure (Or.inl hx)),
        fun j => ?_⟩
      have hrat : toFracB k (f j) / toFracB k (f i) = (h a j).1 / (h a i).1 := by
        fin_cases a
        · change toFracB k (f j) / toFracB k (f i) =
            (toFracB k (f j) / toFracB k (y_el (Fin.last n))) /
            (toFracB k (f i) / toFracB k (y_el (Fin.last n)))
          field_simp [hfi_fne i, hy_fne (Fin.last n)]
        · change toFracB k (f j) / toFracB k (f i) =
            (toFracB k (f j) / toFracB k (y_el 0)) / (toFracB k (f i) / toFracB k (y_el 0))
          field_simp [hfi_fne i, hy_fne 0]
      rw [hrat]
      exact Subring.subset_closure (Or.inr ⟨j, rfl⟩)
    apply hchart_sub
    fin_cases a
    · change (toFracB k (f i) / toFracB k (y_el (Fin.last n)))⁻¹ ∈ blowupChart f i
      rw [inv_div]
      exact hnp _ (hy_ref (Fin.last n)) i
    · change (toFracB k (f i) / toFracB k (y_el 0))⁻¹ ∈ blowupChart f i
      rw [inv_div]
      exact hnp _ (hy_ref 0) i
  have hu_top : ∀ i : Fin (r + 1), Ideal.span (Set.range (u i)) = ⊤ := by
    intro i
    obtain ⟨β, hβ⟩ := hf_decomp i
    let w : Fin (n + 1) → blowupChart f i := fun j =>
      ⟨toFracB k (β j) * (toFracB k (y_el j) / toFracB k (f i)),
        (blowupChart f i).mul_mem (base_le_blowupChart _ _ ⟨β j, rfl⟩) (hnp _ (hy_ref j) i)⟩
    have hw_sum : ∑ j : Fin (n + 1), w j = 1 := by
      apply Subtype.ext
      push_cast
      change ∑ j : Fin (n + 1), toFracB k (β j) * (toFracB k (y_el j) / toFracB k (f i)) = 1
      simp_rw [← mul_div_assoc, ← Finset.sum_div, ← map_mul, ← map_sum, ← hβ,
        div_self (hfi_fne i)]
    have hw_rad : ∀ j : Fin (n + 1), w j ^ n ∈ Ideal.span ({u i 0, u i 1} : Set (blowupChart f i)) := by
      intro j
      have hpow_rel : (⟨toFracB k (y_el j) / toFracB k (f i), hnp _ (hy_ref j) i⟩ : blowupChart f i) ^ n =
          (u i 0) ^ j.1 * (u i 1) ^ (n - j.1) := by
        apply Subtype.ext
        push_cast
        change (toFracB k (y_el j) / toFracB k (f i)) ^ n =
          (toFracB k (y_el (Fin.last n)) / toFracB k (f i)) ^ j.1 *
          (toFracB k (y_el 0) / toFracB k (f i)) ^ (n - j.1)
        have hj : j.1 ≤ n := Nat.le_of_lt_succ j.2
        rw [div_pow, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hj]
        congr 1
        rw [← map_pow, ← map_pow, ← map_pow, ← map_mul]
        congr 1
        apply Subtype.ext
        simp only [Subring.coe_mul, SubmonoidClass.coe_pow, y_el, Fin.val_last, Fin.val_zero,
          Nat.sub_self, Nat.sub_zero, pow_zero, one_mul, mul_one]
        have hg0_pow : g0 ^ j.1 * g0 ^ (n - j.1) = g0 ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hj]
        calc (g0 * (MvPowerSeries.X 2 ^ j.1 * MvPowerSeries.X 3 ^ (n - j.1))) ^ n
            = g0 ^ n * ((MvPowerSeries.X 2 ^ n) ^ j.1 * (MvPowerSeries.X 3 ^ n) ^ (n - j.1)) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j.1 n, mul_comm (n - j.1) n,
                pow_mul, pow_mul]
          _ = (g0 ^ j.1 * g0 ^ (n - j.1)) *
              ((MvPowerSeries.X 2 ^ n) ^ j.1 * (MvPowerSeries.X 3 ^ n) ^ (n - j.1)) := by
              rw [hg0_pow]
          _ = (g0 * MvPowerSeries.X 2 ^ n) ^ j.1 * (g0 * MvPowerSeries.X 3 ^ n) ^ (n - j.1) := by
              rw [mul_pow, mul_pow]; ring
      have hw_eq : w j ^ n =
          (⟨toFracB k (β j), base_le_blowupChart _ _ ⟨β j, rfl⟩⟩ : blowupChart f i) ^ n *
          ((u i 0) ^ j.1 * (u i 1) ^ (n - j.1)) := by
        rw [← hpow_rel, ← mul_pow]
        rfl
      rw [hw_eq]
      apply Ideal.mul_mem_left
      by_cases hj0 : j.1 = 0
      · rw [hj0, pow_zero, one_mul, Nat.sub_zero, ← Nat.sub_add_cancel hn_pos, pow_succ]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl))
      · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
        rw [← Nat.sub_add_cancel hj1, pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl)))
    have hrange : Set.range (u i) = {u i 0, u i 1} := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a; exact Or.inl rfl; exact Or.inr rfl
      · rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
    rw [hrange]
    exact ideal_span_pair_eq_top_of_sum_rad hn_pos hw_sum hw_rad
  have hloc_eq : ∀ a i,
      localizeSubring (blowupChart f i) (u i a).1 =
        localizeSubring (smallPlusCharts k a) (h a i).1 := by
    intro a i
    apply le_antisymm
    · rw [localizeSubring, Subring.closure_le]
      rintro x (hx | hx)
      · have hsub : blowupChart f i ≤ localizeSubring (smallPlusCharts k a) (h a i).1 := by
          rw [blowupChart_le_iff]
          refine ⟨(base_le_blowupChart _ _).trans (self_le_localizeSubring _ _), fun j => ?_⟩
          have hrat : toFracB k (f j) / toFracB k (f i) = (h a j).1 * (h a i).1⁻¹ := by
            fin_cases a
            · change toFracB k (f j) / toFracB k (f i) =
                (toFracB k (f j) / toFracB k (y_el (Fin.last n))) *
                (toFracB k (f i) / toFracB k (y_el (Fin.last n)))⁻¹
              field_simp [hfi_fne i, hy_fne (Fin.last n)]
            · change toFracB k (f j) / toFracB k (f i) =
                (toFracB k (f j) / toFracB k (y_el 0)) *
                (toFracB k (f i) / toFracB k (y_el 0))⁻¹
              field_simp [hfi_fne i, hy_fne 0]
          rw [hrat]
          exact Subring.mul_mem _ (self_le_localizeSubring _ _ (h a j).2) (inv_mem_localizeSubring _ _)
        exact hsub hx
      · rw [Set.mem_singleton_iff.mp hx]
        have hinv_eq : (u i a).1⁻¹ = (h a i).1 := by
          fin_cases a
          · change (toFracB k (y_el (Fin.last n)) / toFracB k (f i))⁻¹ =
              toFracB k (f i) / toFracB k (y_el (Fin.last n))
            exact inv_div _ _
          · change (toFracB k (y_el 0) / toFracB k (f i))⁻¹ =
              toFracB k (f i) / toFracB k (y_el 0)
            exact inv_div _ _
        rw [hinv_eq]
        exact self_le_localizeSubring _ _ (h a i).2
    · rw [localizeSubring, Subring.closure_le]
      rintro x (hx | hx)
      · have hsub : smallPlusCharts k a ≤ localizeSubring (blowupChart f i) (u i a).1 := by
          rw [smallPlusCharts, blowupChart_le_iff]
          refine ⟨(base_le_blowupChart _ _).trans (self_le_localizeSubring _ _), fun j => ?_⟩
          fin_cases a <;> fin_cases j <;> simp
          · rw [div_self (toFracB_singGen_ne_zero k 0)]; exact Subring.one_mem _
          · let jprev : Fin (n + 1) := ⟨n - 1, by omega⟩
            have hyx_eq : toFracB k (singGen k 1) / toFracB k (singGen k 0) =
                (toFracB k (y_el jprev) / toFracB k (f i)) * (u i 0).1⁻¹ := by
              have h1 := hy_ratio_0 jprev
              have hsub1 : n - jprev.1 = 1 := by dsimp [jprev]; omega
              rw [hsub1, pow_one] at h1
              change yx = (toFracB k (y_el jprev) / toFracB k (f i)) *
                (toFracB k (y_el (Fin.last n)) / toFracB k (f i))⁻¹
              rw [← h1]
              field_simp [hfi_fne i, hy_fne (Fin.last n)]
            rw [hyx_eq]
            exact Subring.mul_mem _ (self_le_localizeSubring _ _ (hnp _ (hy_ref jprev) i))
              (inv_mem_localizeSubring _ _)
          · let jone : Fin (n + 1) := ⟨1, by omega⟩
            have hxy_eq : toFracB k (singGen k 0) / toFracB k (singGen k 1) =
                (toFracB k (y_el jone) / toFracB k (f i)) * (u i 1).1⁻¹ := by
              have h1 := hy_ratio_1 jone
              have hj1 : jone.1 = 1 := rfl
              rw [hj1, pow_one] at h1
              change xy = (toFracB k (y_el jone) / toFracB k (f i)) *
                (toFracB k (y_el 0) / toFracB k (f i))⁻¹
              rw [← h1]
              field_simp [hfi_fne i, hy_fne 0]
            rw [hxy_eq]
            exact Subring.mul_mem _ (self_le_localizeSubring _ _ (hnp _ (hy_ref jone) i))
              (inv_mem_localizeSubring _ _)
          · rw [div_self (toFracB_singGen_ne_zero k 1)]; exact Subring.one_mem _
        exact hsub hx
      · rw [Set.mem_singleton_iff.mp hx]
        have hinv_eq : (h a i).1⁻¹ = (u i a).1 := by
          fin_cases a
          · change (toFracB k (f i) / toFracB k (y_el (Fin.last n)))⁻¹ =
              toFracB k (y_el (Fin.last n)) / toFracB k (f i)
            exact inv_div _ _
          · change (toFracB k (f i) / toFracB k (y_el 0))⁻¹ =
              toFracB k (y_el 0) / toFracB k (f i)
            exact inv_div _ _
        rw [hinv_eq]
        exact self_le_localizeSubring _ _ (u i a).2
  exact ⟨h, u, hh_top, hu_top, hh_ne, hu_ne, hloc_eq⟩

/-- Full completed-local `projective_factorization` theorem. -/
private lemma projective_factorization {k : Type*} [Field k] {r : ℕ}
    (f : Fin (r + 1) → balancedSubring k) (hf : ∀ i, f i ≠ 0)
    (hnp : HasNoExceptionalDivisors f) :
    ∃ (W : Fin 2 → Subring (FracB k)) (τ : Fin 4 → Fin 2),
      (W = trivialCharts k ∨ W = smallPlusCharts k ∨ W = smallMinusCharts k) ∧
      SameBirationalCover f W ∧
      (∀ α : Fin 4, W (τ α) ≤ bigBlowupChart k α) ∧
      (∀ α β : Fin 4, W (τ α) ⊔ W (τ β) ≤ bigBlowupChart k α ⊔ bigBlowupChart k β) ∧
      (∀ α : Fin 4,
        ∃ g : Fin (r + 1) → bigBlowupChart k α,
          Ideal.span (Set.range g) = ⊤ ∧
          (∀ i, (g i).1 ≠ 0) ∧
          (∀ i, blowupChart f i ≤ localizeSubring (bigBlowupChart k α) (g i).1) ∧
          (∀ (i : Fin (r + 1))
            (hS : (toFracB k).range ≤ blowupChart f i)
            (hT : (toFracB k).range ≤ localizeSubring (bigBlowupChart k α) (g i).1)
            (psi : blowupChart f i →+* localizeSubring (bigBlowupChart k α) (g i).1),
            FixesBase hS hT psi →
            ∀ x : blowupChart f i, (psi x : FracB k) = x.1)) := by
  obtain ⟨m, g0, hg0_ne, hg0_hom, hg0_dvd, hg0_max⟩ := exists_homogeneous_gcd f hf
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have hcover := projective_factorization_neg f hf hnp hg0_ne hg0_hom hg0_dvd hg0_max hm_neg
    refine ⟨smallMinusCharts k, ![0, 0, 1, 1], Or.inr (Or.inr rfl), hcover,
      smallMinusCharts_le_big k,
      fun α β => sup_le_sup (smallMinusCharts_le_big k α) (smallMinusCharts_le_big k β),
      direct_local_factorization_of_cover hf hcover (smallMinusCharts_le_big k)⟩
  · -- CASE 2: `m = 0` -> `W = trivialCharts k` (`(B, B)`)
    let gB : balancedSubring k := ⟨g0, hg0_hom⟩
    have hgB_ne : gB ≠ 0 := fun h => hg0_ne (congr_arg Subtype.val h)
    have hgB_fne : toFracB k gB ≠ 0 :=
      (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr hgB_ne
    have hgB_ref : MemReflexiveHull f gB :=
      (memReflexiveHull_iff_dvd_gcd hf hg0_ne hg0_hom hg0_dvd hg0_max gB).mpr (dvd_refl g0)
    have hquot : ∀ i : Fin (r + 1), ∃ qi : balancedSubring k, f i = gB * qi := fun i =>
      dvd_balanced_of_dvd_aux hgB_ne (hg0_dvd i)
    let q_el (i : Fin (r + 1)) : balancedSubring k := (hquot i).choose
    have hq_spec : ∀ i, f i = gB * q_el i := fun i => (hquot i).choose_spec
    have hq_ne : ∀ i, q_el i ≠ 0 := fun i h0 =>
      hf i (by rw [hq_spec i, h0, mul_zero])
    have hq_fne : ∀ i, toFracB k (q_el i) ≠ 0 := fun i =>
      (map_ne_zero_iff (toFracB k) (IsFractionRing.injective _ _)).mpr (hq_ne i)
    let h : ∀ a : Fin 2, Fin (r + 1) → trivialCharts k a :=
      fun _ i => ⟨toFracB k (q_el i), ⟨q_el i, rfl⟩⟩
    let u : ∀ i : Fin (r + 1), Fin 2 → blowupChart f i :=
      fun _ _ => 1
    have hh_ne : ∀ a i, (h a i).1 ≠ 0 := fun _ i => hq_fne i
    have hu_ne : ∀ i a, (u i a).1 ≠ 0 := fun _ _ => one_ne_zero
    have hh_top : ∀ a : Fin 2, Ideal.span (Set.range (h a)) = ⊤ := by
      intro a
      apply ideal_span_eq_top_of_inv_mem_adjoin (trivialCharts k a) (h a) (hh_ne a)
      intro i
      have hchart_sub : blowupChart f i ≤
          Subring.closure ((trivialCharts k a : Set (FracB k)) ∪
            Set.range fun j => (h a j).1 / (h a i).1) := by
        rw [blowupChart_le_iff]
        refine ⟨fun _ hx => Subring.subset_closure (Or.inl hx), fun j => ?_⟩
        have hrat : toFracB k (f j) / toFracB k (f i) = (h a j).1 / (h a i).1 := by
          change toFracB k (f j) / toFracB k (f i) = toFracB k (q_el j) / toFracB k (q_el i)
          rw [hq_spec j, hq_spec i, map_mul, map_mul, mul_div_mul_left _ _ hgB_fne]
        rw [hrat]
        exact Subring.subset_closure (Or.inr ⟨j, rfl⟩)
      apply hchart_sub
      have hinv : (h a i).1⁻¹ = toFracB k gB / toFracB k (f i) := by
        change (toFracB k (q_el i))⁻¹ = toFracB k gB / toFracB k (f i)
        rw [hq_spec i, map_mul]
        field_simp [hgB_fne, hq_fne i]
      rw [hinv]
      exact hnp gB hgB_ref i
    have hu_top : ∀ i : Fin (r + 1), Ideal.span (Set.range (u i)) = ⊤ := by
      intro i
      rw [Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0, rfl⟩
    have hloc_eq : ∀ a i,
        localizeSubring (blowupChart f i) (u i a).1 =
          localizeSubring (trivialCharts k a) (h a i).1 := by
      intro a i
      change localizeSubring (blowupChart f i) 1 = localizeSubring (toFracB k).range (toFracB k (q_el i))
      rw [localizeSubring_one]
      apply le_antisymm
      · rw [blowupChart_le_iff]
        refine ⟨self_le_localizeSubring _ _, fun j => ?_⟩
        have hrat : toFracB k (f j) / toFracB k (f i) =
            toFracB k (q_el j) * (toFracB k (q_el i))⁻¹ := by
          rw [hq_spec j, hq_spec i, map_mul, map_mul, mul_div_mul_left _ _ hgB_fne, div_eq_mul_inv]
        rw [hrat]
        exact Subring.mul_mem _ (self_le_localizeSubring _ _ ⟨q_el j, rfl⟩)
          (inv_mem_localizeSubring _ _)
      · rw [localizeSubring, Subring.closure_le]
        rintro x (hx | hx)
        · exact base_le_blowupChart _ _ hx
        · rw [Set.mem_singleton_iff.mp hx]
          have hinv : (toFracB k (q_el i))⁻¹ = toFracB k gB / toFracB k (f i) := by
            rw [hq_spec i, map_mul]; field_simp [hgB_fne, hq_fne i]
          rw [hinv]
          exact hnp gB hgB_ref i
    have hcover : SameBirationalCover f (trivialCharts k) :=
      ⟨h, u, hh_top, hu_top, hh_ne, hu_ne, hloc_eq⟩
    refine ⟨trivialCharts k, fun _ => 0, Or.inl rfl, hcover,
      trivialCharts_le_big k,
      fun α β => sup_le_sup (trivialCharts_le_big k α) (trivialCharts_le_big k β),
      direct_local_factorization_of_cover hf hcover (trivialCharts_le_big k)⟩
  · have hcover := projective_factorization_pos f hf hnp hg0_ne hg0_hom hg0_dvd hg0_max hm_pos
    refine ⟨smallPlusCharts k, ![0, 1, 0, 1], Or.inr (Or.inl rfl), hcover,
      smallPlusCharts_le_big k,
      fun α β => sup_le_sup (smallPlusCharts_le_big k α) (smallPlusCharts_le_big k β),
      direct_local_factorization_of_cover hf hcover (smallPlusCharts_le_big k)⟩

end ProjectiveFactorization

/-! ### Section 6: Direct bidegree base-point-freeness on the exceptional quadric `Q = P^1 x P^1` -/

section QuadricBidegree

/-- Homogenize a univariate polynomial `f ∈ k[X]` of degree `≤ d` into variables `v0, v1` of
`MvPolynomial (Fin 4) k`. -/
private noncomputable def homogenize {k : Type*} [CommRing k] (v0 v1 : Fin 4) (d : ℕ)
    (f : Polynomial k) : MvPolynomial (Fin 4) k :=
  ∑ j ∈ Finset.range (d + 1),
    MvPolynomial.C (f.coeff j) * MvPolynomial.X v0 ^ (d - j) * MvPolynomial.X v1 ^ j

private lemma homogenize_mul {k : Type*} [CommRing k] (v0 v1 : Fin 4) {d1 d2 : ℕ}
    {f1 f2 : Polynomial k} (hf1 : f1.natDegree ≤ d1) (hf2 : f2.natDegree ≤ d2) :
    homogenize v0 v1 (d1 + d2) (f1 * f2) = homogenize v0 v1 d1 f1 * homogenize v0 v1 d2 f2 := by
  let term (d : ℕ) (f : Polynomial k) (j : ℕ) : MvPolynomial (Fin 4) k :=
    MvPolynomial.C (f.coeff j) * MvPolynomial.X v0 ^ (d - j) * MvPolynomial.X v1 ^ j
  have hdef : ∀ d f, homogenize v0 v1 d f = ∑ j ∈ Finset.range (d + 1), term d f j :=
    fun _ _ => rfl
  rw [hdef, hdef, hdef]
  have h1 : ∑ j ∈ Finset.range (d1 + d2 + 1), term (d1 + d2) (f1 * f2) j =
      ∑ j ∈ Finset.range (d1 + d2 + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j,
        term d1 f1 x.1 * term d2 f2 x.2 := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [term]
    rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hsum : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1le : x.1 ≤ d1
    · by_cases h2le : x.2 ≤ d2
      · rw [map_mul]
        have hexp0 : d1 - x.1 + (d2 - x.2) = d1 + d2 - j := by omega
        calc MvPolynomial.C (f1.coeff x.1) * MvPolynomial.C (f2.coeff x.2) *
              MvPolynomial.X v0 ^ (d1 + d2 - j) * MvPolynomial.X v1 ^ j
            = MvPolynomial.C (f1.coeff x.1) * MvPolynomial.C (f2.coeff x.2) *
              (MvPolynomial.X v0 ^ (d1 - x.1) * MvPolynomial.X v0 ^ (d2 - x.2)) *
              (MvPolynomial.X v1 ^ x.1 * MvPolynomial.X v1 ^ x.2) := by
                rw [← pow_add, hexp0, ← pow_add, hsum]
          _ = _ := by ring
      · have hc2 : f2.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hc2]
    · have hc1 : f1.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hc1]
  rw [h1, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  rw [← Finset.sum_biUnion]
  · symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro x hx
      rw [Finset.mem_biUnion]
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      refine ⟨x.1 + x.2, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hx1; have := Finset.mem_range.mp hx2; omega),
        Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      obtain ⟨_, hnot⟩ := hx
      rw [Finset.mem_product] at hnot
      push Not at hnot
      by_cases hx1 : x.1 ∈ Finset.range (d1 + 1)
      · have hx2 : d2 < x.2 := by
          have := hnot hx1; rw [Finset.mem_range] at this; omega
        have hc2 : f2.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [term, hc2]
      · have hx1' : d1 < x.1 := by rw [Finset.mem_range] at hx1; omega
        have hc1 : f1.coeff x.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [term, hc1]
    · intro _ _; rfl
  · intro j1 _ j2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((Finset.HasAntidiagonal.mem_antidiagonal.mp hx1).symm.trans
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hx2))

/-- Base-point-freeness of a coprime family of bidegree `(m, 0)` forms on the `(a=1)` chart. -/
private lemma quadric_bpf_m0_first {k : Type*} [Field k] {r m : ℕ}
    (q : Fin (r + 1) → MvPolynomial (Fin 4) k)
    (hne : ∃ i, q i ≠ 0)
    (hcop : ∀ p : MvPolynomial (Fin 4) k, Prime p → ∃ i, ¬ p ∣ q i)
    (hbi : ∀ i, IsBihomogeneous m 0 (q i)) :
    Ideal.span (Set.range fun i => quadricChartDehomog k 0 (q i)) = ⊤ := by
  -- Univariate dehomogenization `a ↦ 1, b ↦ X, c ↦ 1, d ↦ 1` into `k[X]`
  let ev1 : MvPolynomial (Fin 4) k →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X, 1, 1]
  have hreconstruct : ∀ i : Fin (r + 1), homogenize 0 1 m (ev1 (q i)) = q i ∧
      (ev1 (q i)).natDegree ≤ m := by
    intro i
    -- Every monomial in `q i` has `e 2 = 0, e 3 = 0, e 0 + e 1 = m`, so `e = single 0 (m - j) + single 1 j`!
    have hcoeff_ev : ∀ j : ℕ, (ev1 (q i)).coeff j =
        if j ≤ m then MvPolynomial.coeff (Finsupp.single 0 (m - j) + Finsupp.single 1 j) (q i) else 0 := by
      intro j
      have hqi_sum : q i = ∑ e ∈ (q i).support, MvPolynomial.monomial e (MvPolynomial.coeff e (q i)) :=
        MvPolynomial.as_sum (q i)
      conv_lhs => rw [hqi_sum]
      rw [map_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ e ∈ (q i).support,
          (ev1 (MvPolynomial.monomial e (MvPolynomial.coeff e (q i)))).coeff j =
            if e 1 = j then MvPolynomial.coeff e (q i) else 0 := by
        intro e _
        rw [MvPolynomial.eval₂Hom_monomial]
        have hprod : (e.prod fun s n => (![1, Polynomial.X, 1, 1] : Fin 4 → Polynomial k) s ^ n) =
            Polynomial.X ^ (e 1) := by
          rw [Finsupp.prod]
          have hsub : ∏ s ∈ e.support, (![1, Polynomial.X, 1, 1] : Fin 4 → Polynomial k) s ^ e s =
              ∏ s : Fin 4, (![1, Polynomial.X, 1, 1] : Fin 4 → Polynomial k) s ^ e s := by
            apply Finset.prod_subset (Finset.subset_univ _)
            intro s _ hs; rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
          rw [hsub, Fin.prod_univ_four]
          simp
        rw [hprod, Polynomial.coeff_C_mul_X_pow]
        by_cases h1 : e 1 = j
        · subst h1; simp
        · simp [h1, Ne.symm h1]
      rw [Finset.sum_congr rfl hterm]
      by_cases hjm : j ≤ m
      · rw [if_pos hjm]
        let e0 : Fin 4 →₀ ℕ := Finsupp.single 0 (m - j) + Finsupp.single 1 j
        by_cases he0 : e0 ∈ (q i).support
        · rw [Finset.sum_eq_single e0]
          · simp [e0, Finsupp.single_apply]
          · intro e he hne_e
            rw [if_neg]
            intro he1
            apply hne_e
            have hb := hbi i e (MvPolynomial.mem_support_iff.mp he)
            ext u
            fin_cases u <;> simp [e0, Finsupp.single_apply] <;> omega
          · intro hnot; exact absurd he0 hnot
        · have h0 : MvPolynomial.coeff e0 (q i) = 0 := MvPolynomial.notMem_support_iff.mp he0
          rw [h0]
          apply Finset.sum_eq_zero
          intro e he
          rw [if_neg]
          intro he1
          apply he0
          have hb := hbi i e (MvPolynomial.mem_support_iff.mp he)
          have heeq : e = e0 := by
            ext u; fin_cases u <;> simp [e0, Finsupp.single_apply] <;> omega
          exact heeq ▸ he
      · rw [if_neg hjm]
        apply Finset.sum_eq_zero
        intro e he
        have hb := hbi i e (MvPolynomial.mem_support_iff.mp he)
        rw [if_neg (by omega)]
    refine ⟨?_, ?_⟩
    · ext e
      rw [homogenize, MvPolynomial.coeff_sum]
      by_cases hbi_e : e 0 + e 1 = m ∧ e 2 + e 3 = 0
      · rw [Finset.sum_eq_single (e 1)]
        · rw [hcoeff_ev (e 1), if_pos (by omega)]
          have he_eq : Finsupp.single (0 : Fin 4) (m - e 1) + Finsupp.single 1 (e 1) = e := by
            ext u; fin_cases u <;> simp [Finsupp.single_apply] <;> omega
          have hmon : MvPolynomial.C (MvPolynomial.coeff e (q i)) *
              (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ (m - e 1) * MvPolynomial.X 1 ^ (e 1) =
              MvPolynomial.monomial e (MvPolynomial.coeff e (q i)) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one, he_eq]
          rw [he_eq, hmon, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro j hj hne_j
          have hmon : MvPolynomial.C ((ev1 (q i)).coeff j) *
              (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ (m - j) * MvPolynomial.X 1 ^ j =
              MvPolynomial.monomial (Finsupp.single 0 (m - j) + Finsupp.single 1 j)
                ((ev1 (q i)).coeff j) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one]
          rw [hmon, MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hne_j
          have := congr_arg (fun g : Fin 4 →₀ ℕ => g 1) heq
          simpa [Finsupp.single_apply] using this
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hq0 : MvPolynomial.coeff e (q i) = 0 := by
          by_contra hne0; exact hbi_e (hbi i e hne0)
        rw [hq0]
        apply Finset.sum_eq_zero
        intro j hj
        have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hmon : MvPolynomial.C ((ev1 (q i)).coeff j) *
            (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ (m - j) * MvPolynomial.X 1 ^ j =
            MvPolynomial.monomial (Finsupp.single 0 (m - j) + Finsupp.single 1 j)
              ((ev1 (q i)).coeff j) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hbi_e
        rw [← heq]
        simp [Finsupp.single_apply]
        omega
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hcoeff_ev j, if_neg (by omega)]
  -- Since `k[X]` is a PID, `Ideal.span (Set.range (ev1 ∘ q)) = Ideal.span {d}`
  let I : Ideal (Polynomial k) := Ideal.span (Set.range fun i => ev1 (q i))
  have hI_top : I = ⊤ := by
    let d := Submodule.IsPrincipal.generator I
    have hI_eq : I = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hd_dvd : ∀ i : Fin (r + 1), d ∣ ev1 (q i) := fun i =>
      Ideal.mem_span_singleton.mp (hI_eq ▸ Ideal.subset_span ⟨i, rfl⟩)
    have hd_ne : d ≠ 0 := by
      intro hd0
      obtain ⟨i0, hi0⟩ := hne
      have h0 : ev1 (q i0) = 0 := zero_dvd_iff.mp (hd0 ▸ hd_dvd i0)
      apply hi0
      rw [← (hreconstruct i0).1, h0, homogenize]
      simp
    by_cases hdu : IsUnit d
    · rw [hI_eq, Ideal.span_singleton_eq_top]
      exact hdu
    · exfalso
      -- `d` has a positive-degree irreducible factor `π` in `k[X]`
      obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hdu hd_ne
      have hπ_deg : 1 ≤ π.natDegree := by
        by_contra h0
        have hdeg0 : π.natDegree = 0 := by omega
        apply hπ_irr.not_isUnit
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
        exact (Polynomial.isUnit_C).mpr (isUnit_iff_ne_zero.mpr fun hc =>
          hπ_irr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]))
      let P_hom : MvPolynomial (Fin 4) k := homogenize 0 1 π.natDegree π
      have hP_ne : P_hom ≠ 0 := by
        intro h0
        have h1 := congr_arg (MvPolynomial.coeff (Finsupp.single 1 π.natDegree)) h0
        dsimp only [P_hom] at h1
        rw [MvPolynomial.coeff_zero, homogenize, MvPolynomial.coeff_sum] at h1
        rw [Finset.sum_eq_single π.natDegree] at h1
        · rw [Nat.sub_self, pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl] at h1
          exact Polynomial.leadingCoeff_ne_zero.mpr hπ_irr.ne_zero h1
        · intro j hj hne_j
          have hmon : MvPolynomial.C (π.coeff j) *
              (MvPolynomial.X 0 : MvPolynomial (Fin 4) k) ^ (π.natDegree - j) * MvPolynomial.X 1 ^ j =
              MvPolynomial.monomial (Finsupp.single 0 (π.natDegree - j) + Finsupp.single 1 j)
                (π.coeff j) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one]
          rw [hmon, MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hne_j
          have := congr_arg (fun g : Fin 4 →₀ ℕ => g 1) heq
          simpa [Finsupp.single_apply] using this
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      have hP_nu : ¬ IsUnit P_hom := by
        intro hu
        have hconst_ne : MvPolynomial.constantCoeff P_hom ≠ 0 := by
          have := hu.map MvPolynomial.constantCoeff
          exact this.ne_zero
        apply hconst_ne
        simp only [P_hom, homogenize, map_sum, map_mul, map_pow, MvPolynomial.constantCoeff_C,
          MvPolynomial.constantCoeff_X]
        apply Finset.sum_eq_zero
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0
          rw [Nat.sub_zero, zero_pow (by omega), mul_zero, zero_mul]
        · rw [zero_pow hj0, mul_zero]
      -- Since `MvPolynomial (Fin 4) k` is a UFD, `P_hom` has a prime factor `p0 ∣ P_hom`!
      obtain ⟨S, hS_prime, hS_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors P_hom hP_ne
      have hS_ne : S ≠ 0 := by
        intro h0; subst h0
        rw [Multiset.prod_zero] at hS_assoc
        exact hP_nu (associated_one_iff_isUnit.mp hS_assoc.symm)
      obtain ⟨p0, hp0S⟩ := Multiset.exists_mem_of_ne_zero hS_ne
      have hp0_prime : Prime p0 := hS_prime p0 hp0S
      have hp0_dvd_P : p0 ∣ P_hom := (Multiset.dvd_prod hp0S).trans hS_assoc.dvd
      -- Show `P_hom ∣ q i` for every `i`, contradicting `hcop`!
      have hP_dvd : ∀ i : Fin (r + 1), P_hom ∣ q i := by
        intro i
        obtain ⟨si, hsi⟩ := dvd_trans hπ_dvd (hd_dvd i)
        by_cases hsi0 : si = 0
        · have hqi0 : q i = 0 := by
            rw [← (hreconstruct i).1, hsi, hsi0, mul_zero, homogenize]; simp
          rw [hqi0]; exact dvd_zero P_hom
        · have hdeg_sum : π.natDegree + si.natDegree = (ev1 (q i)).natDegree := by
            rw [hsi, Polynomial.natDegree_mul hπ_irr.ne_zero hsi0]
          have hdeg_le : π.natDegree ≤ m := by
            have := (hreconstruct i).2; omega
          have hsi_deg : si.natDegree ≤ m - π.natDegree := by
            have := (hreconstruct i).2; omega
          refine ⟨homogenize 0 1 (m - π.natDegree) si, ?_⟩
          rw [← homogenize_mul 0 1 le_rfl hsi_deg, Nat.add_sub_of_le hdeg_le, ← hsi,
            (hreconstruct i).1]
      obtain ⟨i, hi⟩ := hcop p0 hp0_prime
      exact hi (dvd_trans hp0_dvd_P (hP_dvd i))
  -- Map `1 ∈ I` via `Polynomial k →+* MvPolynomial (Fin 2) k` (`X ↦ X 0`)!
  let lift : Polynomial k →+* MvPolynomial (Fin 2) k :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  have hcomp : ∀ i : Fin (r + 1), lift (ev1 (q i)) = quadricChartDehomog k 0 (q i) := by
    intro i
    have hqi_sum : q i = ∑ e ∈ (q i).support, MvPolynomial.monomial e (MvPolynomial.coeff e (q i)) :=
      MvPolynomial.as_sum (q i)
    conv_lhs => rw [hqi_sum]
    conv_rhs => rw [hqi_sum]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hb := hbi i e (MvPolynomial.mem_support_iff.mp he)
    have he3 : e 3 = 0 := by omega
    have hprod1 : (e.prod fun s n => (![1, Polynomial.X, 1, 1] : Fin 4 → Polynomial k) s ^ n) =
        Polynomial.X ^ (e 1) := by
      rw [Finsupp.prod]
      have hsub : ∏ s ∈ e.support, (![1, Polynomial.X, 1, 1] : Fin 4 → Polynomial k) s ^ e s =
          ∏ s : Fin 4, (![1, Polynomial.X, 1, 1] : Fin 4 → Polynomial k) s ^ e s := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro s _ hs; rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
      rw [hsub, Fin.prod_univ_four]; simp
    have hprod2 : (e.prod fun s n => (![1, MvPolynomial.X 0, 1, MvPolynomial.X 1] :
          Fin 4 → MvPolynomial (Fin 2) k) s ^ n) =
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ (e 1) := by
      rw [Finsupp.prod]
      have hsub : ∏ s ∈ e.support, (![1, MvPolynomial.X 0, 1, MvPolynomial.X 1] :
            Fin 4 → MvPolynomial (Fin 2) k) s ^ e s =
          ∏ s : Fin 4, (![1, MvPolynomial.X 0, 1, MvPolynomial.X 1] :
            Fin 4 → MvPolynomial (Fin 2) k) s ^ e s := by
        apply Finset.prod_subset (Finset.subset_univ _)
        intro s _ hs; rw [Finsupp.notMem_support_iff.mp hs, pow_zero]
      rw [hsub, Fin.prod_univ_four]; simp [he3]
    simp only [ev1, quadricChartDehomog, MvPolynomial.eval₂Hom_monomial, hprod1, hprod2]
    simp only [lift, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  have h1 : (1 : Polynomial k) ∈ I := by rw [hI_top]; trivial
  have hmap := Ideal.mem_map_of_mem lift h1
  rw [map_one, Ideal.map_span, ← Set.range_comp] at hmap
  have hrange_eq : Set.range (lift ∘ fun i => ev1 (q i)) =
      Set.range (fun i => quadricChartDehomog k 0 (q i)) := by
    ext x; simp [Function.comp, hcomp]
  rw [hrange_eq] at hmap
  exact (Ideal.eq_top_iff_one _).mpr hmap

/-- Part (3) of `main`: any coprime family of bihomogeneous forms of bidegree `(m, 0)` or
`(0, m)` is base-point-free on all four affine charts of `Q = P^1 x P^1`. -/
private lemma quadric_bidegree_bpf {k : Type*} [Field k] (r m : ℕ)
    (q : Fin (r + 1) → MvPolynomial (Fin 4) k)
    (hne : ∃ i, q i ≠ 0)
    (hcop : ∀ p : MvPolynomial (Fin 4) k, Prime p → ∃ i, ¬ p ∣ q i)
    (hbi : (∀ i, IsBihomogeneous m 0 (q i)) ∨ (∀ i, IsBihomogeneous 0 m (q i))) :
    ∀ α : Fin 4, Ideal.span (Set.range fun i => quadricChartDehomog k α (q i)) = ⊤ := by
  have hvia : ∀ (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 2)) (α : Fin 4),
      (∀ i, IsBihomogeneous m 0 (MvPolynomial.rename σ (q i))) →
      (∀ i, MvPolynomial.rename τ (quadricChartDehomog k 0 (MvPolynomial.rename σ (q i))) =
        quadricChartDehomog k α (q i)) →
      Ideal.span (Set.range fun i => quadricChartDehomog k α (q i)) = ⊤ := by
    intro σ τ α hbi' hchart
    let eσ := MvPolynomial.renameEquiv k σ
    have hne' : ∃ i, MvPolynomial.rename σ (q i) ≠ 0 := by
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, fun h => hi (eσ.injective (by simpa [eσ] using h))⟩
    have hcop' : ∀ p : MvPolynomial (Fin 4) k, Prime p → ∃ i, ¬ p ∣ MvPolynomial.rename σ (q i) := by
      intro p hp
      have hp' : Prime (eσ.symm p) := (MulEquiv.prime_iff eσ.symm.toMulEquiv).mpr hp
      obtain ⟨i, hi⟩ := hcop (eσ.symm p) hp'
      refine ⟨i, fun hdvd => hi ?_⟩
      have h1 := map_dvd eσ.symm.toRingHom hdvd
      simpa [eσ] using h1
    have h0 := quadric_bpf_m0_first (fun i => MvPolynomial.rename σ (q i)) hne' hcop' hbi'
    have h1 : (1 : MvPolynomial (Fin 2) k) ∈
        Ideal.span (Set.range fun i => quadricChartDehomog k 0 (MvPolynomial.rename σ (q i))) := by
      rw [h0]; trivial
    have hmap := Ideal.mem_map_of_mem (MvPolynomial.rename τ).toRingHom h1
    rw [map_one, Ideal.map_span, ← Set.range_comp] at hmap
    have hreq : Set.range ((MvPolynomial.rename τ).toRingHom ∘
        fun i => quadricChartDehomog k 0 (MvPolynomial.rename σ (q i))) =
        Set.range (fun i => quadricChartDehomog k α (q i)) := by
      ext x; simp [Function.comp, hchart]
    rw [hreq] at hmap
    exact (Ideal.eq_top_iff_one _).mpr hmap
  have hbi_perm : ∀ (σ : Equiv.Perm (Fin 4)) (d1 d2 : ℕ) (p : MvPolynomial (Fin 4) k)
      (hp : IsBihomogeneous d1 d2 p) (e : Fin 4 →₀ ℕ),
      MvPolynomial.coeff e (MvPolynomial.rename σ p) ≠ 0 →
      (e (σ 0) + e (σ 1) = d1 ∧ e (σ 2) + e (σ 3) = d2) := by
    intro σ d1 d2 p hp e he
    have hcoeff : MvPolynomial.coeff e (MvPolynomial.rename σ p) =
        MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun u => e (σ u))) p := by
      have h1 := MvPolynomial.coeff_rename_mapDomain σ σ.injective p
        (Finsupp.equivFunOnFinite.symm (fun u => e (σ u)))
      have hdom : Finsupp.mapDomain σ (Finsupp.equivFunOnFinite.symm (fun u => e (σ u))) = e := by
        ext v
        conv_lhs => rw [← σ.apply_symm_apply v]
        rw [Finsupp.mapDomain_apply σ.injective]
        simp
      rw [hdom] at h1
      exact h1
    rw [hcoeff] at he
    have hb := hp _ he
    simpa using hb
  have hchart_check : ∀ (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 2)) (α : Fin 4),
      (∀ s : Fin 4, MvPolynomial.rename τ
        (quadricChartDehomog k 0 (MvPolynomial.X (σ s))) =
        quadricChartDehomog k α (MvPolynomial.X s)) →
      ∀ p : MvPolynomial (Fin 4) k,
        MvPolynomial.rename τ (quadricChartDehomog k 0 (MvPolynomial.rename σ p)) =
        quadricChartDehomog k α p := by
    intro σ τ α hX p
    have hhom : ((MvPolynomial.rename τ).toRingHom.comp
        ((quadricChartDehomog k 0).comp (MvPolynomial.rename σ).toRingHom)) =
        quadricChartDehomog k α := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, quadricChartDehomog]
        fin_cases α <;> simp [MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
      · intro s
        simpa [RingHom.comp_apply] using hX s
    exact congr_fun (congr_arg DFunLike.coe hhom) p
  let σ01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let σ23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let σsw : Equiv.Perm (Fin 4) :=
    ⟨![2, 3, 0, 1], ![2, 3, 0, 1],
      fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl⟩
  intro α
  rcases hbi with hbi_m0 | hbi_0m
  · fin_cases α
    · exact quadric_bpf_m0_first q hne hcop hbi_m0
    · apply hvia σ23 (Equiv.refl _) 1
      · intro i e he
        have hb := hbi_perm σ23 m 0 (q i) (hbi_m0 i) e he
        simp [σ23, Equiv.swap_apply_def] at hb
        omega
      · intro i
        apply hchart_check σ23 (Equiv.refl _) 1
        intro s; fin_cases s <;>
          simp [σ23, quadricChartDehomog, Equiv.swap_apply_def, MvPolynomial.eval₂Hom_X']
    · apply hvia σ01 (Equiv.refl _) 2
      · intro i e he
        have hb := hbi_perm σ01 m 0 (q i) (hbi_m0 i) e he
        simp [σ01, Equiv.swap_apply_def] at hb
        omega
      · intro i
        apply hchart_check σ01 (Equiv.refl _) 2
        intro s; fin_cases s <;>
          simp [σ01, quadricChartDehomog, Equiv.swap_apply_def, MvPolynomial.eval₂Hom_X']
    · apply hvia (σ01 * σ23) (Equiv.refl _) 3
      · intro i e he
        have hb := hbi_perm (σ01 * σ23) m 0 (q i) (hbi_m0 i) e he
        simp [σ01, σ23, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hb
        omega
      · intro i
        apply hchart_check (σ01 * σ23) (Equiv.refl _) 3
        intro s; fin_cases s <;>
          simp [σ01, σ23, quadricChartDehomog, Equiv.swap_apply_def, MvPolynomial.eval₂Hom_X']
  · fin_cases α
    · apply hvia σsw (Equiv.swap 0 1) 0
      · intro i e he
        have hb := hbi_perm σsw 0 m (q i) (hbi_0m i) e he
        simp [σsw] at hb
        omega
      · intro i
        apply hchart_check σsw (Equiv.swap 0 1) 0
        intro s; fin_cases s <;>
          simp [σsw, quadricChartDehomog, Equiv.swap_apply_def, MvPolynomial.eval₂Hom_X']
    · apply hvia (σ01 * σsw) (Equiv.swap 0 1) 1
      · intro i e he
        have hb := hbi_perm (σ01 * σsw) 0 m (q i) (hbi_0m i) e he
        simp [σ01, σsw, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hb
        omega
      · intro i
        apply hchart_check (σ01 * σsw) (Equiv.swap 0 1) 1
        intro s; fin_cases s <;>
          simp [σ01, σsw, quadricChartDehomog, Equiv.swap_apply_def, MvPolynomial.eval₂Hom_X']
    · apply hvia (σ23 * σsw) (Equiv.swap 0 1) 2
      · intro i e he
        have hb := hbi_perm (σ23 * σsw) 0 m (q i) (hbi_0m i) e he
        simp [σ23, σsw, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hb
        omega
      · intro i
        apply hchart_check (σ23 * σsw) (Equiv.swap 0 1) 2
        intro s; fin_cases s <;>
          simp [σ23, σsw, quadricChartDehomog, Equiv.swap_apply_def, MvPolynomial.eval₂Hom_X']
    · apply hvia ((σ01 * σ23) * σsw) (Equiv.swap 0 1) 3
      · intro i e he
        have hb := hbi_perm ((σ01 * σ23) * σsw) 0 m (q i) (hbi_0m i) e he
        simp [σ01, σ23, σsw, Equiv.Perm.mul_apply, Equiv.swap_apply_def] at hb
        omega
      · intro i
        apply hchart_check ((σ01 * σ23) * σsw) (Equiv.swap 0 1) 3
        intro s; fin_cases s <;>
          simp [σ01, σ23, σsw, quadricChartDehomog, Equiv.swap_apply_def, MvPolynomial.eval₂Hom_X']

end QuadricBidegree

end OMAProof_mo_155482

theorem OMA.solution : type_of% @OMA.S_mo_155482.main := by
  intro k _
  refine ⟨⟨OMAProof_mo_155482.substHom_ker_eq k,
      OMAProof_mo_155482.substHom_range_eq k,
      OMAProof_mo_155482.completedODPRing_equiv_balanced k⟩,
    fun r f hf hnp => OMAProof_mo_155482.projective_factorization f hf hnp,
    fun r m q hne hcop hbi => OMAProof_mo_155482.quadric_bidegree_bpf r m q hne hcop hbi⟩
