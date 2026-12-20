import OMAStatements.S_mo_375765

open MvPolynomial Finset Set MeasureTheory intervalIntegral
open scoped NNReal Topology Matrix

namespace OMA.P_mo_375765

abbrev wNat {ι : Type*} (w : ι → ℕ+) : ι → ℕ := fun i => (w i : ℕ)

noncomputable def jacIdeal {ι : Type*} (f : MvPolynomial ι ℂ) : Ideal (MvPolynomial ι ℂ) :=
  Ideal.span (Set.range fun i : ι => MvPolynomial.pderiv i f)

def IsWGraded {ι : Type*} (w : ι → ℕ+)
    (Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ) : Prop :=
  ∀ (k : ℕ) (p : MvPolynomial ι ℂ),
    IsWeightedHomogeneous (wNat w) p k ↔ IsWeightedHomogeneous (wNat w) (Φ p) k

lemma isWGraded_refl {ι : Type*} (w : ι → ℕ+) :
    IsWGraded w (AlgEquiv.refl : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ) := by
  intro k p; rfl

lemma isWGraded_symm {ι : Type*} {w : ι → ℕ+}
    {Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ} (h : IsWGraded w Φ) :
    IsWGraded w Φ.symm := by
  intro k p
  have h1 := h k (Φ.symm p)
  simpa using h1.symm

lemma isWGraded_trans {ι : Type*} {w : ι → ℕ+}
    {Φ Ψ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ}
    (hΦ : IsWGraded w Φ) (hΨ : IsWGraded w Ψ) :
    IsWGraded w (Φ.trans Ψ) := by
  intro k p
  exact (hΦ k p).trans (hΨ k (Φ p))

lemma aeval_isWeightedHomogeneous {ι : Type*} (w : ι → ℕ+) (φ : ι → MvPolynomial ι ℂ)
    (hφ : ∀ i, IsWeightedHomogeneous (wNat w) (φ i) (w i : ℕ))
    {k : ℕ} {p : MvPolynomial ι ℂ} (hp : IsWeightedHomogeneous (wNat w) p k) :
    IsWeightedHomogeneous (wNat w) (aeval φ p) k := by
  rw [p.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro m hm
  have hwm : Finsupp.weight (wNat w) m = k := hp (mem_support_iff.mp hm)
  rw [aeval_monomial, algebraMap_eq]
  apply IsWeightedHomogeneous.C_mul
  rw [Finsupp.prod]
  have hprod : IsWeightedHomogeneous (wNat w) (∏ x ∈ m.support, φ x ^ m x)
      (∑ x ∈ m.support, m x • (w x : ℕ)) := by
    apply IsWeightedHomogeneous.prod
    intro x _
    exact (hφ x).pow (m x)
  convert hprod using 1
  rw [← hwm, Finsupp.weight_apply, Finsupp.sum]

lemma isWGraded_of_X_and_symm {ι : Type*} (w : ι → ℕ+)
    (Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ)
    (h1 : ∀ i, IsWeightedHomogeneous (wNat w) (Φ (X i)) (w i : ℕ))
    (h2 : ∀ i, IsWeightedHomogeneous (wNat w) (Φ.symm (X i)) (w i : ℕ)) :
    IsWGraded w Φ := by
  have hfwd : ∀ (Ψ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ),
      (∀ i, IsWeightedHomogeneous (wNat w) (Ψ (X i)) (w i : ℕ)) →
      ∀ k p, IsWeightedHomogeneous (wNat w) p k → IsWeightedHomogeneous (wNat w) (Ψ p) k := by
    intro Ψ hΨ k p hp
    have heq : Ψ.toAlgHom = aeval (fun i => Ψ (X i)) := by
      apply MvPolynomial.algHom_ext
      intro i; simp
    change IsWeightedHomogeneous (wNat w) (Ψ.toAlgHom p) k
    rw [heq]
    exact aeval_isWeightedHomogeneous w (fun i => Ψ (X i)) hΨ hp
  intro k p
  constructor
  · exact hfwd Φ h1 k p
  · intro hp
    have := hfwd Φ.symm h2 k (Φ p) hp
    simpa using this

lemma mem_jacIdeal_of_isWeightedHomogeneous {ι : Type*} [Fintype ι] (w : ι → ℕ+) {d : ℕ+}
    {f : MvPolynomial ι ℂ} (hf : IsWeightedHomogeneous (wNat w) f (d : ℕ)) :
    f ∈ jacIdeal f := by
  have heuler := hf.sum_weight_X_mul_pderiv
  have hd : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
  have hsum_mem : ∑ i : ι, (wNat w i) • (X i * pderiv i f) ∈ jacIdeal f := by
    apply Ideal.sum_mem
    intro i _
    rw [nsmul_eq_mul]
    apply Ideal.mul_mem_left
    apply Ideal.mul_mem_left
    exact Ideal.subset_span ⟨i, rfl⟩
  rw [heuler, nsmul_eq_mul] at hsum_mem
  have h1 := Ideal.mul_mem_left (jacIdeal f) (C (((d : ℕ) : ℂ)⁻¹)) hsum_mem
  have h2 : C (((d : ℕ) : ℂ)⁻¹) * ((((d : ℕ) : MvPolynomial ι ℂ)) * f) = f := by
    rw [← mul_assoc, ← map_natCast C (d : ℕ), ← map_mul, inv_mul_cancel₀ hd, map_one, one_mul]
  rwa [h2] at h1

lemma pderiv_eq_zero_of_lt_weight {ι : Type*} (w : ι → ℕ+) {d : ℕ}
    {f : MvPolynomial ι ℂ} (hf : IsWeightedHomogeneous (wNat w) f d)
    {i : ι} (hi : d < (w i : ℕ)) : pderiv i f = 0 := by
  ext m
  rw [coeff_zero, coeff_pderiv]
  have hne : Finsupp.weight (wNat w) (m + Finsupp.single i 1) ≠ d := by
    rw [map_add]
    have hs : Finsupp.weight (wNat w) (Finsupp.single i 1) = (w i : ℕ) := by
      simp [Finsupp.weight_apply, wNat]
    rw [hs]
    omega
  rw [hf.coeff_eq_zero _ hne, zero_mul]

lemma pderiv_isWeightedHomogeneous {ι : Type*} (w : ι → ℕ+) {d : ℕ}
    {f : MvPolynomial ι ℂ} (hf : IsWeightedHomogeneous (wNat w) f d) (i : ι) :
    ∃ m : ℕ, IsWeightedHomogeneous (wNat w) (pderiv i f) m := by
  by_cases hi : (w i : ℕ) ≤ d
  · exact ⟨d - (w i : ℕ), hf.pderiv (Nat.sub_add_cancel hi)⟩
  · rw [pderiv_eq_zero_of_lt_weight w hf (lt_of_not_ge hi)]
    exact ⟨0, isWeightedHomogeneous_zero ℂ (wNat w) 0⟩

lemma isHomogeneous_jacIdeal {ι : Type*} (w : ι → ℕ+) {d : ℕ}
    {f : MvPolynomial ι ℂ} (hf : IsWeightedHomogeneous (wNat w) f d) :
    let _ := MvPolynomial.weightedGradedAlgebra ℂ (wNat w)
    (jacIdeal f).IsHomogeneous (weightedHomogeneousSubmodule ℂ (wNat w)) := by
  let _ := MvPolynomial.weightedGradedAlgebra ℂ (wNat w)
  apply Ideal.homogeneous_span
  rintro _ ⟨i, rfl⟩
  obtain ⟨m, hm⟩ := pderiv_isWeightedHomogeneous w hf i
  exact ⟨m, hm⟩

lemma pderiv_X_eq_ite {ι : Type*} [DecidableEq ι] (i j : ι) :
    pderiv i (X j : MvPolynomial ι ℂ) = if i = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma pderiv_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι ℂ) (p : MvPolynomial ι ℂ) (k : ι) :
    pderiv k (aeval g p) = ∑ i : ι, aeval g (pderiv i p) * pderiv k (g i) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, pderiv_X_eq_ite]
    have hsum : ∑ i : ι, aeval g (p * (if i = j then (1 : MvPolynomial ι ℂ) else 0)) *
        pderiv k (g i) = aeval g p * pderiv k (g j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    calc
      (∑ i : ι, aeval g (pderiv i p) * pderiv k (g i)) * g j + aeval g p * pderiv k (g j)
          = (∑ i : ι, aeval g (pderiv i p) * pderiv k (g i) * g j) +
              ∑ i : ι, aeval g (p * (if i = j then (1 : MvPolynomial ι ℂ) else 0)) *
                pderiv k (g i) := by
            rw [Finset.sum_mul, hsum]
      _ = ∑ i : ι, (aeval g (pderiv i p) * g j +
            aeval g (p * (if i = j then (1 : MvPolynomial ι ℂ) else 0))) *
            pderiv k (g i) := by
            rw [← Finset.sum_add_distrib]
            congr 1; ext i; ring
      _ = ∑ i : ι, aeval g (pderiv i p * X j +
            p * (if i = j then (1 : MvPolynomial ι ℂ) else 0)) * pderiv k (g i) := by
            congr 1; ext i; simp [map_add, map_mul]

lemma jacIdeal_algEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ) (f : MvPolynomial ι ℂ) :
    jacIdeal (Φ f) = Ideal.map Φ.toRingHom (jacIdeal f) := by
  have hle : ∀ (Ψ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ) (h : MvPolynomial ι ℂ),
      jacIdeal (Ψ h) ≤ Ideal.map Ψ.toRingHom (jacIdeal h) := by
    intro Ψ h
    rw [jacIdeal, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hΨ : Ψ.toAlgHom = aeval (fun i => Ψ (X i)) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    have h1 : Ψ h = aeval (fun i => Ψ (X i)) h := by
      change Ψ.toAlgHom h = _; rw [hΨ]
    rw [h1, pderiv_aeval]
    apply Ideal.sum_mem
    intro i _
    apply Ideal.mul_mem_right
    have h2 : aeval (fun j => Ψ (X j)) (pderiv i h) = Ψ (pderiv i h) := by
      rw [← hΨ]; rfl
    rw [h2]
    exact Ideal.mem_map_of_mem Ψ.toRingHom (Ideal.subset_span ⟨i, rfl⟩)
  apply le_antisymm (hle Φ f)
  have hback := hle Φ.symm (Φ f)
  rw [Φ.symm_apply_apply] at hback
  have hmap := Ideal.map_mono (f := Φ.toRingHom) hback
  rw [Ideal.map_map] at hmap
  have hid : Φ.toRingHom.comp Φ.symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun x => by simp
  rw [hid, Ideal.map_id] at hmap
  exact hmap

/-! Section 2: Graded Nakayama Lemma and finiteness of bad parameter set -/

noncomputable def irrelIdeal (ι : Type*) : Ideal (MvPolynomial ι ℂ) :=
  Ideal.span (Set.range (MvPolynomial.X : ι → MvPolynomial ι ℂ))

lemma sub_constantCoeff_mem_irrelIdeal {ι : Type*} [DecidableEq ι] (p : MvPolynomial ι ℂ) :
    p - C (constantCoeff p) ∈ irrelIdeal ι := by
  rw [p.as_sum]
  have hc : C (constantCoeff (∑ m ∈ p.support, monomial m (coeff m p))) =
      ∑ m ∈ p.support, if m = 0 then monomial m (coeff m p) else 0 := by
    rw [← p.as_sum]
    by_cases h0 : (0 : ι →₀ ℕ) ∈ p.support
    · rw [Finset.sum_ite_eq' _ _ (fun m => monomial m (coeff m p)), if_pos h0]
      rw [monomial_zero', constantCoeff_eq]
    · rw [Finset.sum_ite_eq' _ _ (fun m => monomial m (coeff m p)), if_neg h0]
      have hc0 : coeff 0 p = 0 := notMem_support_iff.mp h0
      rw [constantCoeff_eq, hc0, map_zero]
  rw [hc, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro m _
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm, sub_zero]
    have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm
    obtain ⟨i, hi⟩ := hne
    have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
    have hdecomp : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [Nat.add_sub_of_le hmi]
      · simp [Ne.symm hji]
    have hmon : monomial m (coeff m p) =
        X i * monomial (m - Finsupp.single i 1) (coeff m p) := by
      rw [X, monomial_mul, one_mul, ← hdecomp]
    rw [hmon]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma coeff_X_mul_eq {ι : Type*} [DecidableEq ι] (i : ι) (q : MvPolynomial ι ℂ) (m : ι →₀ ℕ) :
    coeff m (X i * q) = if m i = 0 then 0 else coeff (m - Finsupp.single i 1) q := by
  rw [X, coeff_monomial_mul']
  split_ifs with h1 h2 h2
  · exfalso
    have : 1 ≤ m i := by simpa using h1 i
    omega
  · rw [one_mul]
  · rfl
  · exfalso
    apply h1
    intro j
    by_cases hji : j = i
    · subst hji; simp only [Finsupp.single_eq_same]; omega
    · simp [Ne.symm hji]

lemma weightedHomogeneousComponent_X_mul {ι : Type*} [DecidableEq ι]
    (w : ι → ℕ+) (k : ℕ) (i : ι) (q : MvPolynomial ι ℂ) :
    weightedHomogeneousComponent (wNat w) k (X i * q) =
      if (w i : ℕ) ≤ k then
        X i * weightedHomogeneousComponent (wNat w) (k - (w i : ℕ)) q
      else 0 := by
  ext m
  by_cases hwk : (w i : ℕ) ≤ k
  · rw [if_pos hwk, coeff_weightedHomogeneousComponent, coeff_X_mul_eq, coeff_X_mul_eq]
    by_cases hmi : m i = 0
    · simp [hmi]
    · simp only [hmi, ↓reduceIte, coeff_weightedHomogeneousComponent]
      have hwsub : Finsupp.weight (wNat w) (m - Finsupp.single i 1) + (w i : ℕ) =
          Finsupp.weight (wNat w) m := Finsupp.weight_sub_single_add hmi
      have hiff : Finsupp.weight (wNat w) m = k ↔
          Finsupp.weight (wNat w) (m - Finsupp.single i 1) = k - (w i : ℕ) := by omega
      by_cases h : Finsupp.weight (wNat w) m = k
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
  · rw [if_neg hwk, coeff_weightedHomogeneousComponent, coeff_zero]
    split_ifs with hwm
    · rw [coeff_X_mul_eq]
      split_ifs with hmi
      · rfl
      · exfalso
        have hwsub : Finsupp.weight (wNat w) (m - Finsupp.single i 1) + (w i : ℕ) =
            Finsupp.weight (wNat w) m := Finsupp.weight_sub_single_add hmi
        omega
    · rfl

lemma graded_nakayama {ι : Type*} [DecidableEq ι] (w : ι → ℕ+)
    (I K : Ideal (MvPolynomial ι ℂ))
    (hI : let _ := MvPolynomial.weightedGradedAlgebra ℂ (wNat w)
          I.IsHomogeneous (weightedHomogeneousSubmodule ℂ (wNat w)))
    (hK : let _ := MvPolynomial.weightedGradedAlgebra ℂ (wNat w)
          K.IsHomogeneous (weightedHomogeneousSubmodule ℂ (wNat w)))
    (hKI : K ≤ I) (hnak : I ≤ K ⊔ irrelIdeal ι * I) : I = K := by
  let _ := MvPolynomial.weightedGradedAlgebra ℂ (wNat w)
  have hcomp : ∀ k : ℕ, ∀ p ∈ I, weightedHomogeneousComponent (wNat w) k p ∈ K := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hp
      have hpk : weightedHomogeneousComponent (wNat w) k p ∈ I :=
        weightedHomogeneousComponent_mem_of_mem ℂ (wNat w) hI hp k
      have hmem := hnak hpk
      rw [Submodule.mem_sup] at hmem
      obtain ⟨a, ha, b, hb, hab⟩ := hmem
      have hcomp_eq : weightedHomogeneousComponent (wNat w) k p =
          weightedHomogeneousComponent (wNat w) k a +
          weightedHomogeneousComponent (wNat w) k b := by
        have h1 : weightedHomogeneousComponent (wNat w) k
            (weightedHomogeneousComponent (wNat w) k p) =
            weightedHomogeneousComponent (wNat w) k p := by
          simpa using weightedHomogeneousComponent_of_mem (m := k)
            (weightedHomogeneousComponent_mem (wNat w) p k)
        rw [← h1, ← hab, map_add]
      rw [hcomp_eq]
      apply K.add_mem
      · exact weightedHomogeneousComponent_mem_of_mem ℂ (wNat w) hK ha k
      · have hb_mem : ∀ x ∈ irrelIdeal ι * I,
            weightedHomogeneousComponent (wNat w) k x ∈ K := by
          intro x hx
          refine Submodule.mul_induction_on hx ?_ ?_
          · intro u hu v hv
            revert v hv
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
            · rintro _ ⟨i, rfl⟩ v hv
              rw [weightedHomogeneousComponent_X_mul]
              split_ifs with hwk
              · apply Ideal.mul_mem_left
                have hlt : k - (w i : ℕ) < k := by
                  have hpos : 0 < (w i : ℕ) := (w i).pos
                  omega
                exact ih (k - (w i : ℕ)) hlt v hv
              · exact K.zero_mem
            · intro v _; simp [K.zero_mem]
            · intro u₁ u₂ _ _ hu₁ hu₂ v hv
              rw [add_mul, map_add]
              exact K.add_mem (hu₁ v hv) (hu₂ v hv)
            · intro r u _ hu v hv
              rw [smul_eq_mul, mul_comm r u, mul_assoc]
              exact hu (r * v) (I.mul_mem_left r hv)
          · intro x₁ x₂ hx₁ hx₂
            rw [map_add]
            exact K.add_mem hx₁ hx₂
        exact hb_mem b hb
  apply le_antisymm _ hKI
  intro p hp
  rw [← sum_weightedHomogeneousComponent (wNat w) p]
  rw [finsum_eq_sum _ (weightedHomogeneousComponent_finsupp p)]
  exact Ideal.sum_mem K (fun k _ => hcomp k p hp)

lemma finite_bad_param {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (d : ℕ+) (f g : MvPolynomial ι ℂ)
    (hf : IsWeightedHomogeneous (wNat w) f (d : ℕ))
    (hg : IsWeightedHomogeneous (wNat w) g (d : ℕ))
    (hJ : jacIdeal f = jacIdeal g) :
    let ft : ℂ → MvPolynomial ι ℂ := fun t => C (1 - t) * f + C t * g
    ({t : ℂ | jacIdeal (ft t) = jacIdeal f}ᶜ).Finite := by
  intro ft
  let _ := MvPolynomial.weightedGradedAlgebra ℂ (wNat w)
  have hJf_hom : (jacIdeal f).IsHomogeneous (weightedHomogeneousSubmodule ℂ (wNat w)) :=
    isHomogeneous_jacIdeal w hf
  have hft_hom : ∀ t : ℂ, IsWeightedHomogeneous (wNat w) (ft t) (d : ℕ) := fun t =>
    (hf.C_mul (1 - t)).add (hg.C_mul t)
  have hJft_le : ∀ t : ℂ, jacIdeal (ft t) ≤ jacIdeal f := by
    intro t
    rw [jacIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hpd : pderiv i (ft t) = C (1 - t) * pderiv i f + C t * pderiv i g := by
      simp [ft]
    rw [hpd]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [hJ]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  let I_prod : Ideal (MvPolynomial ι ℂ) := irrelIdeal ι * jacIdeal f
  let Q := MvPolynomial ι ℂ ⧸ I_prod
  let π : MvPolynomial ι ℂ →ₗ[ℂ] Q := (Ideal.Quotient.mkₐ ℂ I_prod).toLinearMap
  let V : Submodule ℂ Q := Submodule.span ℂ (Set.range fun i : ι => π (pderiv i f))
  have hπJ : ∀ h ∈ jacIdeal f, π h ∈ V := by
    intro h hh
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · simp [V.zero_mem]
    · intro x y _ _ hx hy
      rw [map_add]; exact V.add_mem hx hy
    · intro r x hx hπx
      have hsub : r * x - C (constantCoeff r) * x ∈ I_prod := by
        rw [← sub_mul]
        exact Ideal.mul_mem_mul (sub_constantCoeff_mem_irrelIdeal r) hx
      have heq : π (r * x) = constantCoeff r • π x := by
        have hq : π (r * x - C (constantCoeff r) * x) = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hsub
        rw [map_sub, sub_eq_zero] at hq
        rw [hq]
        have hC : C (constantCoeff r) * x = constantCoeff r • x := by
          rw [Algebra.smul_def, algebraMap_eq]
        rw [hC, map_smul]
      rw [smul_eq_mul, heq]
      exact V.smul_mem _ hπx
  let v₀ : ι → V := fun i => ⟨π (pderiv i f), Submodule.subset_span ⟨i, rfl⟩⟩
  let v₁ : ι → V := fun i => ⟨π (pderiv i g), hπJ _ (by rw [hJ]; exact Ideal.subset_span ⟨i, rfl⟩)⟩
  let vt : ℂ → ι → V := fun t i => (1 - t) • v₀ i + t • v₁ i
  have hvt_coe : ∀ t i, ((vt t i : V) : Q) = π (pderiv i (ft t)) := by
    intro t i
    have hpd : pderiv i (ft t) = (1 - t) • pderiv i f + t • pderiv i g := by
      simp [ft, Algebra.smul_def, algebraMap_eq]
    simp [vt, v₀, v₁, hpd, map_add, map_smul]
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℂ (Set.range v₀)
  have hs_fin : s.Finite := (Set.finite_range v₀).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  let _ : DecidableEq s := Classical.decEq s
  have hspan_top : Submodule.span ℂ (Set.range fun x : s => (x : V)) = ⊤ := by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span]
    rw [eq_top_iff]
    rintro ⟨q, hq⟩ _
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; exact Submodule.smul_mem _ c hx
  let b : Module.Basis s ℂ V := Module.Basis.mk hs_li (le_of_eq hspan_top.symm)
  have he_ex : ∀ x : s, ∃ i : ι, v₀ i = x.1 := fun x => hs_sub x.2
  choose e he using he_ex
  let B : Matrix s s ℂ := fun x y => b.repr (v₁ (e y)) x
  let Mt : ℂ → Matrix s s ℂ := fun t => (1 - t) • (1 : Matrix s s ℂ) + t • B
  let P : Polynomial ℂ :=
    Matrix.det (((1 : Polynomial ℂ) - (Polynomial.X : Polynomial ℂ)) •
      (1 : Matrix s s (Polynomial ℂ)) +
      (Polynomial.X : Polynomial ℂ) • B.map (Polynomial.C : ℂ →+* Polynomial ℂ))
  have hPeval : ∀ t : ℂ, Polynomial.eval t P = (Mt t).det := by
    intro t
    change (Polynomial.evalRingHom t) P = _
    rw [RingHom.map_det]
    congr 1
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [RingHom.mapMatrix_apply, Mt, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    · simp [RingHom.mapMatrix_apply, Mt, hxy, Polynomial.eval_X, Polynomial.eval_C]
      exact mul_comm _ _
  have hPne : P ≠ 0 := by
    intro hP0
    have h0 := hPeval 0
    rw [hP0, Polynomial.eval_zero] at h0
    simp [Mt] at h0
  have hroots_fin : {t : ℂ | Polynomial.eval t P = 0}.Finite :=
    Polynomial.finite_setOfPred_isRoot hPne
  refine hroots_fin.subset ?_
  intro t ht
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht ⊢
  by_contra hne
  apply ht
  rw [hPeval] at hne
  have hvt_repr : ∀ y : s, b.repr (vt t (e y)) = fun x => Mt t x y := by
    intro y
    ext x
    have hbe : v₀ (e y) = b y := by
      rw [he y]; simp [b]
    simp only [vt, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hbe, Module.Basis.repr_self, Mt, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp [B]
    · simp [Finsupp.single_eq_of_ne hxy, hxy, B]
  have hb_mem : ∀ x : s, b x ∈ Submodule.span ℂ (Set.range (vt t)) := by
    intro x
    have hmul := Matrix.mul_nonsing_inv (Mt t) (isUnit_iff_ne_zero.mpr hne)
    have heq : b x = ∑ y : s, (Mt t)⁻¹ y x • vt t (e y) := by
      apply b.repr.injective
      ext z
      simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvt_repr]
      have hzx := congr_fun (congr_fun hmul z) x
      simp only [Matrix.mul_apply, Matrix.one_apply] at hzx
      rw [Finsupp.single_apply]
      by_cases hzx' : z = x
      · subst hzx'
        simp only [↓reduceIte] at hzx ⊢
        rw [← hzx]
        apply Finset.sum_congr rfl; intro y _; ring
      · simp only [hzx', Ne.symm hzx', ↓reduceIte] at hzx ⊢
        rw [← hzx]
        apply Finset.sum_congr rfl; intro y _; ring
    rw [heq]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e y, rfl⟩)
  have hspan_vt : Submodule.span ℂ (Set.range (vt t)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rw [← b.sum_repr v]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hb_mem x)
  have hnak : jacIdeal f ≤ jacIdeal (ft t) ⊔ irrelIdeal ι * jacIdeal f := by
    intro h hh
    have hv : (⟨π h, hπJ h hh⟩ : V) ∈ Submodule.span ℂ (Set.range (vt t)) := by
      rw [hspan_vt]; trivial
    have hq_all : ∀ v : V, v ∈ Submodule.span ℂ (Set.range (vt t)) →
        (v : Q) ∈ Submodule.span ℂ (Set.range fun i : ι => π (pderiv i (ft t))) := by
      intro v hv'
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv'
      · rintro _ ⟨i, rfl⟩
        rw [hvt_coe]
        exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; exact Submodule.smul_mem _ c hx
    have hq : π h ∈ Submodule.span ℂ (Set.range fun i : ι => π (pderiv i (ft t))) :=
      hq_all ⟨π h, hπJ h hh⟩ hv
    have himg : Set.range (fun i : ι => π (pderiv i (ft t))) =
        π '' Set.range (fun i : ι => pderiv i (ft t)) := by
      ext q; simp
    rw [himg, ← Submodule.map_span] at hq
    obtain ⟨u, hu, hπu⟩ := hq
    have huJ : u ∈ jacIdeal (ft t) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩; exact Ideal.subset_span ⟨i, rfl⟩
      · exact Ideal.zero_mem _
      · intro x y _ _ hx hy; exact Ideal.add_mem _ hx hy
      · intro c x _ hx
        rw [Algebra.smul_def, algebraMap_eq]
        exact Ideal.mul_mem_left _ _ hx
    have hdiff : h - u ∈ irrelIdeal ι * jacIdeal f := by
      have : π (h - u) = 0 := by rw [map_sub, hπu, sub_self]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp this
    rw [Submodule.mem_sup]
    exact ⟨u, huJ, h - u, hdiff, by ring⟩
  exact (graded_nakayama w (jacIdeal f) (jacIdeal (ft t))
    hJf_hom (isHomogeneous_jacIdeal w (hft_hom t)) (hJft_le t) hnak).symm

lemma exists_path_avoiding_finite (S : Set ℂ) (hS : S.Finite) (h0 : (0 : ℂ) ∉ S) (h1 : (1 : ℂ) ∉ S) :
    ∃ lam : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((s : ℂ) + Complex.I * ((lam * s * (1 - s) : ℝ) : ℂ)) ∉ S := by
  let bad : Set ℝ := (fun z : ℂ => z.im / (z.re * (1 - z.re))) '' S
  have hbad : bad.Finite := hS.image _
  obtain ⟨lam, hlam⟩ := (Set.infinite_univ.sdiff hbad).nonempty
  refine ⟨lam, fun s hs hmem => ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; simp at hmem; exact h0 hmem
  by_cases hs1 : s = 1
  · subst hs1; simp at hmem; exact h1 hmem
  have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  have hs1' : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
  have hprod : s * (1 - s) ≠ 0 := mul_ne_zero hs0'.ne' hs1'.ne'
  apply hlam.2
  refine ⟨_, hmem, ?_⟩
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, mul_zero, sub_zero, add_zero,
    one_mul, zero_add]
  field_simp [hprod]

/-! Section 3: Smooth vector field via Hermitian pseudoinverse -/

noncomputable def wMonomials {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ+) (k : ℕ) :
    Finset (ι →₀ ℕ) :=
  ((Fintype.piFinset fun _ : ι => Finset.range (k + 1)).image
    Finsupp.equivFunOnFinite.symm).filter (fun m => Finsupp.weight (wNat w) m = k)

lemma mem_wMonomials {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ+) (k : ℕ)
    (m : ι →₀ ℕ) : m ∈ wMonomials w k ↔ Finsupp.weight (wNat w) m = k := by
  simp only [wMonomials, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hwm
  refine ⟨fun i => m i, fun i => ?_, ?_⟩
  · dsimp only
    have hle : m i * (w i : ℕ) ≤ Finsupp.weight (wNat w) m := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      have hterm := Finset.single_le_sum (f := fun j => m j • (wNat w j))
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa [smul_eq_mul] using hterm
    have hpos : 1 ≤ (w i : ℕ) := (w i).pos
    have : m i ≤ m i * (w i : ℕ) := Nat.le_mul_of_pos_right _ hpos
    omega
  · ext i; rfl

lemma sum_wMonomials_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ+) {k : ℕ}
    {p : MvPolynomial ι ℂ} (hp : IsWeightedHomogeneous (wNat w) p k) :
    ∑ m ∈ wMonomials w k, monomial m (coeff m p) = p := by
  conv_rhs => rw [p.as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [mem_wMonomials]
    exact hp (mem_support_iff.mp hm)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, monomial_zero]

lemma weightedHomogeneousComponent_mul_of_hom {ι : Type*} [DecidableEq ι]
    (w : ι → ℕ+) {a k : ℕ} (q r : MvPolynomial ι ℂ)
    (hr : IsWeightedHomogeneous (wNat w) r a) (hak : a ≤ k) :
    weightedHomogeneousComponent (wNat w) k (q * r) =
      weightedHomogeneousComponent (wNat w) (k - a) q * r := by
  have hfin := weightedHomogeneousComponent_finsupp (w := wNat w) q
  conv_lhs => rw [← sum_weightedHomogeneousComponent (wNat w) q]
  rw [finsum_eq_sum _ hfin, Finset.sum_mul, map_sum]
  by_cases hmem : k - a ∈ hfin.toFinset
  · rw [Finset.sum_eq_single (k - a)]
    · have hmul := (weightedHomogeneousComponent_mem (wNat w) q (k - a)).mul hr
      rw [Nat.sub_add_cancel hak] at hmul
      simpa using weightedHomogeneousComponent_of_mem (m := k) hmul
    · intro j _ hj
      apply weightedHomogeneousComponent_eq_zero'
      intro m hm
      have hmul := (weightedHomogeneousComponent_mem (wNat w) q j).mul hr
      have hwm := hmul (mem_support_iff.mp hm)
      omega
    · intro h; exact absurd hmem h
  · have hzero : weightedHomogeneousComponent (wNat w) (k - a) q = 0 := by
      by_contra hne
      exact hmem ((Set.Finite.mem_toFinset hfin).mpr hne)
    rw [hzero, zero_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ k - a := fun h => hmem (h ▸ hj)
    apply weightedHomogeneousComponent_eq_zero'
    intro m hm
    have hmul := (weightedHomogeneousComponent_mem (wNat w) q j).mul hr
    have hwm := hmul (mem_support_iff.mp hm)
    omega

lemma exists_hom_jac_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) {d : ℕ} {f h : MvPolynomial ι ℂ}
    (hf : IsWeightedHomogeneous (wNat w) f d)
    (hh : IsWeightedHomogeneous (wNat w) h d)
    (hmem : h ∈ jacIdeal f) :
    ∃ ξ : ι → MvPolynomial ι ℂ,
      (∀ i, IsWeightedHomogeneous (wNat w) (ξ i) (w i : ℕ)) ∧
      ∑ i : ι, ξ i * pderiv i f = h := by
  rw [jacIdeal, Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨fun i => weightedHomogeneousComponent (wNat w) (w i : ℕ) (c i),
    fun i => weightedHomogeneousComponent_mem _ _ _, ?_⟩
  have h1 : weightedHomogeneousComponent (wNat w) d h = h := by
    simpa using weightedHomogeneousComponent_of_mem (m := d) hh
  rw [← h1, ← hc, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (w i : ℕ) ≤ d
  · have hpd : IsWeightedHomogeneous (wNat w) (pderiv i f) (d - (w i : ℕ)) :=
      hf.pderiv (Nat.sub_add_cancel hi)
    rw [weightedHomogeneousComponent_mul_of_hom w (c i) (pderiv i f) hpd (Nat.sub_le d _)]
    rw [Nat.sub_sub_self hi]
  · rw [pderiv_eq_zero_of_lt_weight w hf (lt_of_not_ge hi), mul_zero, mul_zero, map_zero]

lemma conjTranspose_mul_det_ne_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ)
    (hsurj : Function.Surjective A.mulVec) :
    (A * Aᴴ).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hvec_star : Matrix.vecMul (star v) A = star (Aᴴ.mulVec v) := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hnorm : ∑ j : n, ‖(Aᴴ.mulVec v) j‖ ^ 2 = 0 := by
    have hdot : dotProduct (star v) ((A * Aᴴ).mulVec v) = 0 := by rw [hv0, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec_star] at hdot
    have hre : (dotProduct (star (Aᴴ.mulVec v)) (Aᴴ.mulVec v)).re = 0 := by rw [hdot]; simp
    rw [dotProduct, Complex.re_sum] at hre
    convert hre using 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.star_apply, RCLike.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact (Complex.normSq_eq_norm_sq _).symm
  have hAtv : Aᴴ.mulVec v = 0 := by
    ext j
    have hj : ‖(Aᴴ.mulVec v) j‖ ^ 2 = 0 := by
      have hle : ‖(Aᴴ.mulVec v) j‖ ^ 2 ≤ ∑ k : n, ‖(Aᴴ.mulVec v) k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ‖(Aᴴ.mulVec v) k‖ ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      linarith [sq_nonneg ‖(Aᴴ.mulVec v) j‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  obtain ⟨u, hu⟩ := hsurj v
  have hvv : dotProduct (star v) v = 0 := by
    calc dotProduct (star v) v = dotProduct (star v) (A.mulVec u) := by rw [hu]
      _ = dotProduct (Matrix.vecMul (star v) A) u := Matrix.dotProduct_mulVec _ _ _
      _ = 0 := by rw [hvec_star, hAtv, star_zero, zero_dotProduct]
  have hv_norm : ∑ i : m, ‖v i‖ ^ 2 = 0 := by
    have hre : (dotProduct (star v) v).re = 0 := by rw [hvv]; simp
    rw [dotProduct, Complex.re_sum] at hre
    convert hre using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.star_apply, RCLike.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact (Complex.normSq_eq_norm_sq _).symm
  apply hv_ne
  ext i
  have hi : ‖v i‖ ^ 2 = 0 := by
    have hle : ‖v i‖ ^ 2 ≤ ∑ k : m, ‖v k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    linarith [sq_nonneg ‖v i‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

lemma exists_continuous_vector_field {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (d : ℕ+) (f g : MvPolynomial ι ℂ)
    (hf : IsWeightedHomogeneous (wNat w) f (d : ℕ))
    (hg : IsWeightedHomogeneous (wNat w) g (d : ℕ))
    (hJ : jacIdeal f = jacIdeal g)
    (γ : ℝ → ℂ) (hγ_cont : Continuous γ)
    (hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      jacIdeal (C (1 - γ s) * f + C (γ s) * g) = jacIdeal f) :
    ∃ ξ : ℝ → ι → MvPolynomial ι ℂ,
      (∀ s i, IsWeightedHomogeneous (wNat w) (ξ s i) (w i : ℕ)) ∧
      (∀ i m, ContinuousOn (fun s => coeff m (ξ s i)) (Set.Icc 0 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∑ i : ι, ξ s i * pderiv i (C (1 - γ s) * f + C (γ s) * g) = g - f) := by
  let ft : ℂ → MvPolynomial ι ℂ := fun t => C (1 - t) * f + C t * g
  let IdxD := {m // m ∈ wMonomials w (d : ℕ)}
  let IdxW := Σ i : ι, {m // m ∈ wMonomials w (w i : ℕ)}
  let A : ℂ → Matrix IdxD IdxW ℂ := fun t m col =>
    coeff m.1 (monomial col.2.1 1 * pderiv col.1 (ft t))
  have hA_aff : ∀ t : ℂ, A t = (1 - t) • A 0 + t • A 1 := by
    intro t
    ext m col
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hpd : pderiv col.1 (ft t) = C (1 - t) * pderiv col.1 f + C t * pderiv col.1 g := by
      simp [ft]
    have hpd0 : pderiv col.1 (ft 0) = pderiv col.1 f := by simp [ft]
    have hpd1 : pderiv col.1 (ft 1) = pderiv col.1 g := by simp [ft]
    dsimp only [A]
    rw [hpd, hpd0, hpd1, mul_add, mul_left_comm (monomial col.2.1 1) (C (1 - t)),
      mul_left_comm (monomial col.2.1 1) (C t), coeff_add, coeff_C_mul, coeff_C_mul]
  let L : Submodule ℂ (IdxD → ℂ) := LinearMap.range (A 0).mulVecLin
  have hL_eq : ∀ t : ℂ, jacIdeal (ft t) = jacIdeal f →
      LinearMap.range (A t).mulVecLin = L := by
    intro t ht
    have hchar : ∀ (t' : ℂ) (y : IdxD → ℂ),
        y ∈ LinearMap.range (A t').mulVecLin ↔
        (∑ m : IdxD, monomial m.1 (y m)) ∈ jacIdeal (ft t') := by
      intro t' y
      constructor
      · rintro ⟨x, rfl⟩
        have hsum_eq : ∑ m : IdxD, monomial m.1 ((A t').mulVecLin x m) =
            ∑ i : ι, (∑ n : {n // n ∈ wMonomials w (w i : ℕ)},
              monomial n.1 (x ⟨i, n⟩)) * pderiv i (ft t') := by
          have hft_hom : IsWeightedHomogeneous (wNat w) (ft t') (d : ℕ) :=
            (hf.C_mul (1 - t')).add (hg.C_mul t')
          have hrhs_hom : IsWeightedHomogeneous (wNat w)
              (∑ i : ι, (∑ n : {n // n ∈ wMonomials w (w i : ℕ)},
                monomial n.1 (x ⟨i, n⟩)) * pderiv i (ft t')) (d : ℕ) := by
            apply IsWeightedHomogeneous.sum
            intro i _
            by_cases hi : (w i : ℕ) ≤ (d : ℕ)
            · have h1 : IsWeightedHomogeneous (wNat w)
                  (∑ n : {n // n ∈ wMonomials w (w i : ℕ)}, monomial n.1 (x ⟨i, n⟩)) (w i : ℕ) := by
                apply IsWeightedHomogeneous.sum
                intro n _
                exact isWeightedHomogeneous_monomial _ _ _ ((mem_wMonomials w _ n.1).mp n.2)
              have h2 := hft_hom.pderiv (Nat.sub_add_cancel hi)
              simpa [Nat.add_sub_of_le hi] using h1.mul h2
            · rw [pderiv_eq_zero_of_lt_weight w hft_hom (lt_of_not_ge hi), mul_zero]
              exact isWeightedHomogeneous_zero _ _ _
          rw [← sum_wMonomials_eq w hrhs_hom]
          rw [← Finset.sum_coe_sort (wMonomials w (d : ℕ))]
          apply Finset.sum_congr rfl
          intro m _
          congr 1
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
          simp only [coeff_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro n _
          dsimp only [A]
          rw [show monomial n.1 (x ⟨i, n⟩) = C (x ⟨i, n⟩) * monomial n.1 1 by
            rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]]
          rw [mul_assoc, coeff_C_mul, mul_comm]
        rw [hsum_eq]
        apply Ideal.sum_mem
        intro i _
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · intro hmem
        have hy_hom : IsWeightedHomogeneous (wNat w) (∑ m : IdxD, monomial m.1 (y m)) (d : ℕ) := by
          apply IsWeightedHomogeneous.sum
          intro m _
          exact isWeightedHomogeneous_monomial _ _ _ ((mem_wMonomials w _ m.1).mp m.2)
        have hft_hom : IsWeightedHomogeneous (wNat w) (ft t') (d : ℕ) :=
          (hf.C_mul (1 - t')).add (hg.C_mul t')
        obtain ⟨ξ', hξ'_hom, hξ'_eq⟩ := exists_hom_jac_decomp w hft_hom hy_hom hmem
        refine ⟨fun col => coeff col.2.1 (ξ' col.1), ?_⟩
        ext m
        have hcoef := congr_arg (coeff m.1) hξ'_eq
        have hlhs : coeff m.1 (∑ m' : IdxD, monomial m'.1 (y m')) = y m := by
          rw [coeff_sum, Finset.sum_eq_single m]
          · simp
          · intro m' _ hne
            rw [coeff_monomial, if_neg (Subtype.coe_ne_coe.mpr hne)]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        rw [hlhs] at hcoef
        rw [← hcoef]
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, coeff_sum]
        apply Finset.sum_congr rfl
        intro i _
        conv_rhs => rw [← sum_wMonomials_eq w (hξ'_hom i),
          ← Finset.sum_coe_sort (wMonomials w (w i : ℕ)), Finset.sum_mul, coeff_sum]
        apply Finset.sum_congr rfl
        intro n _
        dsimp only [A]
        rw [show monomial n.1 (coeff n.1 (ξ' i)) = C (coeff n.1 (ξ' i)) * monomial n.1 1 by
          rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]]
        rw [mul_assoc, coeff_C_mul, mul_comm]
    ext y
    rw [hchar t y, ht, ← show ft 0 = f by simp [ft], ← hchar 0 y]
  let r := Module.finrank ℂ L
  let bL : Module.Basis (Fin r) ℂ L := Module.finBasis ℂ L
  have hcol0 : ∀ col : IdxW, (fun m => A 0 m col) ∈ L := fun col => by
    refine ⟨Pi.single col 1, ?_⟩
    ext m
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single col]
    · simp
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ col) h
  have hcol1 : ∀ col : IdxW, (fun m => A 1 m col) ∈ L := fun col => by
    have hL1 : LinearMap.range (A 1).mulVecLin = L := hL_eq 1 (by simp [ft, hJ])
    rw [← hL1]
    refine ⟨Pi.single col 1, ?_⟩
    ext m
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single col]
    · simp
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ col) h
  let Ar0 : Matrix (Fin r) IdxW ℂ := fun k col => bL.repr ⟨fun m => A 0 m col, hcol0 col⟩ k
  let Ar1 : Matrix (Fin r) IdxW ℂ := fun k col => bL.repr ⟨fun m => A 1 m col, hcol1 col⟩ k
  let Ar : ℂ → Matrix (Fin r) IdxW ℂ := fun t => (1 - t) • Ar0 + t • Ar1
  have hAr_rec : ∀ (t : ℂ) (x : IdxW → ℂ),
      (A t).mulVec x = ∑ k : Fin r, ((Ar t).mulVec x k) • (bL k : IdxD → ℂ) := by
    have h01 : ∀ (col : IdxW),
        (fun m => A 0 m col) = ∑ k : Fin r, (Ar0 k col) • (bL k : IdxD → ℂ) ∧
        (fun m => A 1 m col) = ∑ k : Fin r, (Ar1 k col) • (bL k : IdxD → ℂ) := by
      intro col
      constructor
      · have h := congr_arg Subtype.val (bL.sum_repr ⟨fun m => A 0 m col, hcol0 col⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
      · have h := congr_arg Subtype.val (bL.sum_repr ⟨fun m => A 1 m col, hcol1 col⟩)
        rw [Submodule.coe_sum] at h
        exact h.symm
    intro t x
    ext m
    rw [hA_aff t]
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Ar, Finset.sum_apply, Pi.smul_apply]
    have h0m : ∀ col, A 0 m col = ∑ k : Fin r, Ar0 k col * (bL k : IdxD → ℂ) m := fun col => by
      have h := congr_fun (h01 col).1 m
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    have h1m : ∀ col, A 1 m col = ∑ k : Fin r, Ar1 k col * (bL k : IdxD → ℂ) m := fun col => by
      have h := congr_fun (h01 col).2 m
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
    simp_rw [h0m, h1m, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro col _
    ring
  have hAr_surj : ∀ t : ℂ, jacIdeal (ft t) = jacIdeal f → Function.Surjective (Ar t).mulVec := by
    intro t ht y
    have hyL : (∑ k : Fin r, y k • (bL k : IdxD → ℂ)) ∈ L :=
      Submodule.sum_mem L fun k _ => Submodule.smul_mem L _ (bL k).2
    have hyL' : (∑ k : Fin r, y k • (bL k : IdxD → ℂ)) ∈ LinearMap.range (A t).mulVecLin :=
      (hL_eq t ht).symm ▸ hyL
    obtain ⟨x, hx⟩ := hyL'
    refine ⟨x, ?_⟩
    have h1 : (A t).mulVec x = ∑ k : Fin r, y k • (bL k : IdxD → ℂ) := hx
    rw [hAr_rec t x] at h1
    have h2 : (∑ k : Fin r, ((Ar t).mulVec x k) • bL k : L) = ∑ k : Fin r, y k • bL k := by
      ext m; simpa using congr_fun h1 m
    have h3 := congr_arg bL.repr h2
    ext k
    have h4 := congr_fun (congr_arg DFunLike.coe h3) k
    simpa [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply] using h4
  have hgf_mem : g - f ∈ jacIdeal f :=
    Ideal.sub_mem _ (hJ ▸ mem_jacIdeal_of_isWeightedHomogeneous w hg)
      (mem_jacIdeal_of_isWeightedHomogeneous w hf)
  have hgf_hom : IsWeightedHomogeneous (wNat w) (g - f) (d : ℕ) := hg.sub hf
  have hgf_L : (fun m : IdxD => coeff m.1 (g - f)) ∈ L := by
    obtain ⟨ξ0, hξ0_hom, hξ0_eq⟩ := exists_hom_jac_decomp w hf hgf_hom hgf_mem
    refine ⟨fun col => coeff col.2.1 (ξ0 col.1), ?_⟩
    ext m
    have hcoef := congr_arg (coeff m.1) hξ0_eq
    rw [← hcoef]
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [← sum_wMonomials_eq w (hξ0_hom i),
      ← Finset.sum_coe_sort (wMonomials w (w i : ℕ)), Finset.sum_mul, coeff_sum]
    apply Finset.sum_congr rfl
    intro n _
    dsimp only [A, ft]
    simp only [sub_zero, map_one, one_mul, map_zero, zero_mul, add_zero]
    rw [show monomial n.1 (coeff n.1 (ξ0 i)) = C (coeff n.1 (ξ0 i)) * monomial n.1 1 by
      rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]]
    rw [mul_assoc, coeff_C_mul, mul_comm]
  let y₀ : Fin r → ℂ := bL.repr ⟨fun m : IdxD => coeff m.1 (g - f), hgf_L⟩
  have hy₀_eq : ∑ k : Fin r, y₀ k • (bL k : IdxD → ℂ) = fun m : IdxD => coeff m.1 (g - f) := by
    have h := congr_arg Subtype.val (bL.sum_repr ⟨fun m : IdxD => coeff m.1 (g - f), hgf_L⟩)
    rw [Submodule.coe_sum] at h
    exact h
  let G : ℝ → Matrix (Fin r) (Fin r) ℂ := fun s => Ar (γ s) * (Ar (γ s))ᴴ
  have hG_det : ∀ s ∈ Set.Icc (0 : ℝ) 1, (G s).det ≠ 0 := fun s hs =>
    conjTranspose_mul_det_ne_zero (Ar (γ s)) (hAr_surj (γ s) (hγ_mem s hs))
  let ξ_vec : ℝ → IdxW → ℂ := fun s => (Ar (γ s))ᴴ.mulVec ((G s)⁻¹.mulVec y₀)
  let ξ : ℝ → ι → MvPolynomial ι ℂ := fun s i =>
    ∑ n : {n // n ∈ wMonomials w (w i : ℕ)}, monomial n.1 (ξ_vec s ⟨i, n⟩)
  have hAr_cont : ∀ k col, Continuous (fun s => Ar (γ s) k col) := by
    intro k col
    simp only [Ar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hG_cont : ∀ a b, Continuous (fun s => G s a b) := by
    intro a b
    simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    apply continuous_finsetSum
    intro col _
    exact (hAr_cont a col).mul (Complex.continuous_conj.comp (hAr_cont b col))
  have hGdet_cont : Continuous (fun s => (G s).det) := by
    simp only [Matrix.det_apply]
    apply continuous_finsetSum
    intro σ _
    apply Continuous.const_smul
    apply continuous_finsetProd
    intro a _
    exact hG_cont (σ a) a
  have hGadj_cont : ∀ a b, Continuous (fun s => (G s).adjugate a b) := by
    intro a b
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    apply continuous_finsetSum
    intro σ _
    apply Continuous.const_smul
    apply continuous_finsetProd
    intro k _
    simp only [Matrix.updateRow_apply]
    by_cases hkb : σ k = b
    · simp_rw [if_pos hkb]; exact continuous_const
    · simp_rw [if_neg hkb]; exact hG_cont (σ k) k
  have hGinv_cont : ∀ a b, ContinuousOn (fun s => (G s)⁻¹ a b) (Set.Icc 0 1) := by
    intro a b
    have heq : ∀ s, (G s)⁻¹ a b = ((G s).det)⁻¹ * (G s).adjugate a b := fun s => by
      rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']
    simp_rw [heq]
    exact (hGdet_cont.continuousOn.inv₀ (fun s hs => hG_det s hs)).mul (hGadj_cont a b).continuousOn
  have hξ_vec_cont : ∀ col, ContinuousOn (fun s => ξ_vec s col) (Set.Icc 0 1) := by
    intro col
    simp only [ξ_vec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, RCLike.star_def]
    apply continuousOn_finsetSum
    intro a _
    apply ContinuousOn.mul (Complex.continuous_conj.comp (hAr_cont a col)).continuousOn
    apply continuousOn_finsetSum
    intro b _
    exact (hGinv_cont a b).mul continuousOn_const
  refine ⟨ξ, ?_, ?_, ?_⟩
  · intro s i
    apply IsWeightedHomogeneous.sum
    intro n _
    exact isWeightedHomogeneous_monomial _ _ _ ((mem_wMonomials w _ n.1).mp n.2)
  · intro i m
    by_cases hm : m ∈ wMonomials w (w i : ℕ)
    · have heq : ∀ s, coeff m (ξ s i) = ξ_vec s ⟨i, ⟨m, hm⟩⟩ := fun s => by
        simp only [ξ, coeff_sum]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro n _ hne; rw [coeff_monomial, if_neg (Subtype.coe_ne_coe.mpr hne)]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [heq]
      exact hξ_vec_cont ⟨i, ⟨m, hm⟩⟩
    · have heq : ∀ s, coeff m (ξ s i) = 0 := fun s => by
        simp only [ξ, coeff_sum]
        apply Finset.sum_eq_zero
        intro n _
        rw [coeff_monomial, if_neg (fun h : n.1 = m => hm (h ▸ n.2))]
      simp_rw [heq]
      exact continuousOn_const
  · intro s hs
    have hlhs_hom : IsWeightedHomogeneous (wNat w)
        (∑ i : ι, ξ s i * pderiv i (ft (γ s))) (d : ℕ) := by
      apply IsWeightedHomogeneous.sum
      intro i _
      have hft_hom : IsWeightedHomogeneous (wNat w) (ft (γ s)) (d : ℕ) :=
        (hf.C_mul (1 - γ s)).add (hg.C_mul (γ s))
      by_cases hi : (w i : ℕ) ≤ (d : ℕ)
      · have h1 : IsWeightedHomogeneous (wNat w) (ξ s i) (w i : ℕ) := by
          apply IsWeightedHomogeneous.sum
          intro n _
          exact isWeightedHomogeneous_monomial _ _ _ ((mem_wMonomials w _ n.1).mp n.2)
        have h2 := hft_hom.pderiv (Nat.sub_add_cancel hi)
        simpa [Nat.add_sub_of_le hi] using h1.mul h2
      · rw [pderiv_eq_zero_of_lt_weight w hft_hom (lt_of_not_ge hi), mul_zero]
        exact isWeightedHomogeneous_zero _ _ _
    ext m
    by_cases hm : m ∈ wMonomials w (d : ℕ)
    · have hA_eq : (A (γ s)).mulVec (ξ_vec s) ⟨m, hm⟩ = coeff m (g - f) := by
        rw [hAr_rec (γ s) (ξ_vec s)]
        have hstep : (Ar (γ s)).mulVec (ξ_vec s) = y₀ := by
          dsimp only [ξ_vec]
          rw [Matrix.mulVec_mulVec]
          rw [show Ar (γ s) * (Ar (γ s))ᴴ = G s from rfl]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (G s)
            (isUnit_iff_ne_zero.mpr (hG_det s hs)), Matrix.one_mulVec]
        rw [hstep, hy₀_eq]
      rw [← hA_eq]
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      simp only [coeff_sum, ξ, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro n _
      dsimp only [A]
      rw [show monomial n.1 (ξ_vec s ⟨i, n⟩) = C (ξ_vec s ⟨i, n⟩) * monomial n.1 1 by
        rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]]
      rw [mul_assoc, coeff_C_mul, mul_comm]
    · have hne : Finsupp.weight (wNat w) m ≠ (d : ℕ) := mt (mem_wMonomials w _ m).mpr hm
      rw [hlhs_hom.coeff_eq_zero m hne, hgf_hom.coeff_eq_zero m hne]

/-! Section 4: Linear Matrix ODE, Triangular Flow, and Weighted Mather-Yau -/

def matMul {α : Type*} [Fintype α] (A B : α → α → ℂ) : α → α → ℂ :=
  fun i j => ∑ k : α, A i k * B k j

def matOne {α : Type*} [DecidableEq α] : α → α → ℂ :=
  fun i j => if i = j then 1 else 0

lemma norm_matMul_le {α : Type*} [Fintype α] (A B : α → α → ℂ) :
    ‖matMul A B‖ ≤ (Fintype.card α : ℝ) * ‖A‖ * ‖B‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  calc
    ‖∑ k : α, A i k * B k j‖ ≤ ∑ k : α, ‖A i k * B k j‖ := norm_sum_le _ _
    _ = ∑ k : α, ‖A i k‖ * ‖B k j‖ := by congr 1; ext k; exact norm_mul _ _
    _ ≤ ∑ _k : α, ‖A‖ * ‖B‖ := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul ((norm_le_pi_norm (A i) k).trans (norm_le_pi_norm A i))
          ((norm_le_pi_norm (B k) j).trans (norm_le_pi_norm B k)) (norm_nonneg _) (norm_nonneg _)
    _ = (Fintype.card α : ℝ) * ‖A‖ * ‖B‖ := by simp [mul_assoc]

lemma matMul_sub_right {α : Type*} [Fintype α] (A B₁ B₂ : α → α → ℂ) :
    matMul A (B₁ - B₂) = matMul A B₁ - matMul A B₂ := by
  ext i j; simp [matMul, mul_sub, Finset.sum_sub_distrib]

lemma matMul_sub_left {α : Type*} [Fintype α] (A₁ A₂ B : α → α → ℂ) :
    matMul (A₁ - A₂) B = matMul A₁ B - matMul A₂ B := by
  ext i j; simp [matMul, sub_mul, Finset.sum_sub_distrib]

lemma eq_const_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F 0 (Set.Icc 0 1) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : F t = F 0 := by
  have hdiff : DifferentiableOn ℝ F (Set.Icc 0 1) :=
    fun s hs => (hF s hs).differentiableWithinAt
  have hfderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, fderivWithin ℝ F (Set.Icc 0 1) s = 0 := by
    intro s hs
    have h1 := (hF s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
    rw [h1]; ext; simp
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht
    (Set.left_mem_Icc.mpr zero_le_one)

lemma exists_linear_ode_Icc {α : Type*} [Fintype α] [DecidableEq α]
    (F : ℝ → (α → α → ℂ) → (α → α → ℂ))
    (hF_cont : ∀ Y, ContinuousOn (fun t => F t Y) (Set.Icc 0 1))
    (K : ℝ≥0)
    (hF_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ Y₁ Y₂, ‖F t Y₁ - F t Y₂‖ ≤ K * ‖Y₁ - Y₂‖)
    (hF_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ Y, ‖F t Y‖ ≤ K * ‖Y‖)
    (Y₀ : α → α → ℂ) :
    ∃ Φ : ℝ → (α → α → ℂ), Φ 0 = Y₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Φ (F t (Φ t)) (Set.Icc 0 1) t := by
  let N : ℕ := Nat.ceil (2 * (K : ℝ)) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge : 2 * (K : ℝ) + 1 ≤ (N : ℝ) := by
    have := Nat.le_ceil (2 * (K : ℝ))
    push_cast [N]; linarith
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ Φ : ℝ → (α → α → ℂ), Φ 0 = Y₀ ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / N),
          HasDerivWithinAt Φ (F t (Φ t)) (Set.Icc 0 ((k : ℝ) / N)) t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => Y₀, rfl, fun t ht => ?_⟩
      simp only [Nat.cast_zero, zero_div, Set.Icc_self, Set.mem_singleton_iff] at ht ⊢
      subst ht
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_self, nhdsWithin_empty]
      exact Filter.tendsto_bot
    | succ k ih =>
      intro hk
      obtain ⟨Φk, hΦk0, hΦkd⟩ := ih (Nat.le_of_succ_le hk)
      let t₀ : ℝ := (k : ℝ) / N
      let t₁ : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ht₀_nonneg : 0 ≤ t₀ := by positivity
      have ht₀_lt : t₀ < t₁ := by
        simp only [t₀, t₁, Nat.cast_add, Nat.cast_one]
        exact div_lt_div_of_pos_right (by linarith) hN_pos
      have ht₁_le : t₁ ≤ 1 := by
        simp only [t₁]
        rw [div_le_one hN_pos]
        exact_mod_cast hk
      have hsub : Set.Icc t₀ t₁ ⊆ Set.Icc 0 1 :=
        fun t ht => ⟨le_trans ht₀_nonneg ht.1, le_trans ht.2 ht₁_le⟩
      let x₀ := Φk t₀
      let a : ℝ≥0 := ⟨‖x₀‖ + 1, by positivity⟩
      let L : ℝ≥0 := ⟨(K : ℝ) * (2 * ‖x₀‖ + 1), by positivity⟩
      have hpl : IsPicardLindelof F (tmin := t₀) (tmax := t₁) ⟨t₀, Set.left_mem_Icc.mpr ht₀_lt.le⟩
          x₀ a 0 L K := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro t ht
          refine LipschitzOnWith.of_dist_le_mul fun Y₁ _ Y₂ _ => ?_
          rw [dist_eq_norm, dist_eq_norm]
          exact hF_lip t (hsub ht) Y₁ Y₂
        · intro Y _
          exact (hF_cont Y).mono hsub
        · intro t ht Y hY
          have hYnorm : ‖Y‖ ≤ 2 * ‖x₀‖ + 1 := by
            have h1 : ‖Y - x₀‖ ≤ ‖x₀‖ + 1 := by
              rw [Metric.mem_closedBall, dist_eq_norm] at hY
              exact hY
            have h3 : ‖Y‖ - ‖x₀‖ ≤ ‖Y - x₀‖ := norm_sub_norm_le Y x₀
            linarith
          calc ‖F t Y‖ ≤ (K : ℝ) * ‖Y‖ := hF_bound t (hsub ht) Y
            _ ≤ (K : ℝ) * (2 * ‖x₀‖ + 1) := mul_le_mul_of_nonneg_left hYnorm K.coe_nonneg
        · simp only [sub_self, max_eq_left (sub_nonneg.mpr ht₀_lt.le)]
          have hdt : t₁ - t₀ = 1 / (N : ℝ) := by
            simp only [t₀, t₁, Nat.cast_add, Nat.cast_one]; field_simp; ring
          rw [hdt]
          change ((L : ℝ) * (1 / (N : ℝ))) ≤ (a : ℝ) - 0
          simp only [sub_zero]
          rw [mul_one_div, div_le_iff₀ hN_pos]
          have hL : (L : ℝ) = (K : ℝ) * (2 * ‖x₀‖ + 1) := rfl
          have ha : (a : ℝ) = ‖x₀‖ + 1 := rfl
          rw [hL, ha]
          have h1 : (K : ℝ) * (2 * ‖x₀‖ + 1) ≤ (2 * (K : ℝ) + 1) * (‖x₀‖ + 1) := by
            nlinarith [K.coe_nonneg, norm_nonneg x₀]
          have h2 : (2 * (K : ℝ) + 1) * (‖x₀‖ + 1) ≤ (N : ℝ) * (‖x₀‖ + 1) :=
            mul_le_mul_of_nonneg_right hN_ge (by positivity)
          linarith
      obtain ⟨Φs, hΦs0, hΦsd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      let Φnext : ℝ → (α → α → ℂ) := fun t => if t ≤ t₀ then Φk t else Φs t
      have hΦnext_left : ∀ t ≤ t₀, Φnext t = Φk t := fun t ht => if_pos ht
      have hΦnext_right : ∀ t, t₀ ≤ t → Φnext t = Φs t := by
        intro t ht
        by_cases hlt : t ≤ t₀
        · have heq : t = t₀ := le_antisymm hlt ht
          subst heq; simp [Φnext, hΦs0, x₀]
        · exact if_neg hlt
      refine ⟨Φnext, by rw [hΦnext_left 0 ht₀_nonneg, hΦk0], fun t ht => ?_⟩
      have hunion : Set.Icc (0 : ℝ) t₁ = Set.Icc 0 t₀ ∪ Set.Icc t₀ t₁ :=
        (Set.Icc_union_Icc_eq_Icc ht₀_nonneg ht₀_lt.le).symm
      rw [hunion]
      by_cases hlt : t < t₀
      · have h1 : HasDerivWithinAt Φnext (F t (Φnext t)) (Set.Icc 0 t₀) t := by
          rw [hΦnext_left t hlt.le]
          exact (hΦkd t ⟨ht.1, hlt.le⟩).congr (fun u hu => hΦnext_left u hu.2) (hΦnext_left t hlt.le)
        have hnhds : Set.Icc (0 : ℝ) t₀ ∈ 𝓝[Set.Icc 0 t₀ ∪ Set.Icc t₀ t₁] t := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Set.Iio t₀, Iio_mem_nhds hlt, ?_⟩
          rintro u ⟨hu1, hu2 | hu2⟩
          · exact hu2
          · exfalso; exact not_lt_of_ge hu2.1 hu1
        exact h1.mono_of_mem_nhdsWithin hnhds
      · by_cases hgt : t₀ < t
        · have h1 : HasDerivWithinAt Φnext (F t (Φnext t)) (Set.Icc t₀ t₁) t := by
            rw [hΦnext_right t hgt.le]
            exact (hΦsd t ⟨hgt.le, ht.2⟩).congr (fun u hu => hΦnext_right u hu.1)
              (hΦnext_right t hgt.le)
          have hnhds : Set.Icc t₀ t₁ ∈ 𝓝[Set.Icc 0 t₀ ∪ Set.Icc t₀ t₁] t := by
            rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
            refine ⟨Set.Ioi t₀, Ioi_mem_nhds hgt, ?_⟩
            rintro u ⟨hu1, hu2 | hu2⟩
            · exfalso; exact not_lt_of_ge hu2.2 hu1
            · exact hu2
          exact h1.mono_of_mem_nhdsWithin hnhds
        · have heq : t = t₀ := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst heq
          have h1 : HasDerivWithinAt Φnext (F t₀ (Φnext t₀)) (Set.Icc 0 t₀) t₀ := by
            rw [hΦnext_left t₀ le_rfl]
            exact (hΦkd t₀ ⟨ht₀_nonneg, le_rfl⟩).congr (fun u hu => hΦnext_left u hu.2)
              (hΦnext_left t₀ le_rfl)
          have h2 : HasDerivWithinAt Φnext (F t₀ (Φnext t₀)) (Set.Icc t₀ t₁) t₀ := by
            rw [hΦnext_right t₀ le_rfl]
            exact (hΦsd t₀ ⟨le_rfl, ht₀_lt.le⟩).congr (fun u hu => hΦnext_right u hu.1)
              (hΦnext_right t₀ le_rfl)
          exact h1.union h2
  obtain ⟨Φ, hΦ0, hΦd⟩ := hstep N le_rfl
  rw [div_self hN_pos.ne'] at hΦd
  exact ⟨Φ, hΦ0, hΦd⟩

lemma exists_fundamental_matrix {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℝ → α → α → ℂ) (hM : ∀ i j, ContinuousOn (fun s => M s i j) (Set.Icc 0 1)) :
    ∃ Φ Ψ : ℝ → α → α → ℂ,
      Φ 0 = matOne ∧ Ψ 0 = matOne ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
        HasDerivWithinAt (fun t => Φ t i j) (matMul (M s) (Φ s) i j) (Set.Icc 0 1) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
        HasDerivWithinAt (fun t => Ψ t i j) (-(matMul (Ψ s) (M s) i j)) (Set.Icc 0 1) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, matMul (Ψ s) (Φ s) = matOne ∧ matMul (Φ s) (Ψ s) = matOne) := by
  have hM_cont : ContinuousOn M (Set.Icc 0 1) := by
    rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro j
    exact hM i j
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖M s‖ ≤ C₀ := fun s hs =>
    (hC s hs).trans (le_max_left _ _)
  let K : ℝ≥0 := ⟨(Fintype.card α : ℝ) * C₀, by positivity⟩
  have hF1_cont : ∀ Y : α → α → ℂ, ContinuousOn (fun s => matMul (M s) Y) (Set.Icc 0 1) := by
    intro Y
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    apply continuousOn_finsetSum; intro k _
    exact (hM i k).mul continuousOn_const
  have hF1_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ Y₁ Y₂,
      ‖matMul (M s) Y₁ - matMul (M s) Y₂‖ ≤ K * ‖Y₁ - Y₂‖ := by
    intro s hs Y₁ Y₂
    rw [← matMul_sub_right]
    calc ‖matMul (M s) (Y₁ - Y₂)‖ ≤ (Fintype.card α : ℝ) * ‖M s‖ * ‖Y₁ - Y₂‖ := norm_matMul_le _ _
      _ ≤ (Fintype.card α : ℝ) * C₀ * ‖Y₁ - Y₂‖ := by
          gcongr; exact hC₀ s hs
  have hF1_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ Y, ‖matMul (M s) Y‖ ≤ K * ‖Y‖ := by
    intro s hs Y
    calc ‖matMul (M s) Y‖ ≤ (Fintype.card α : ℝ) * ‖M s‖ * ‖Y‖ := norm_matMul_le _ _
      _ ≤ (Fintype.card α : ℝ) * C₀ * ‖Y‖ := by gcongr; exact hC₀ s hs
  obtain ⟨Φ, hΦ0, hΦd⟩ :=
    exists_linear_ode_Icc (fun s Y => matMul (M s) Y) hF1_cont K hF1_lip hF1_bound matOne
  have hF2_cont : ∀ Y : α → α → ℂ, ContinuousOn (fun s => -matMul Y (M s)) (Set.Icc 0 1) := by
    intro Y
    apply ContinuousOn.neg
    rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
    apply continuousOn_finsetSum; intro k _
    exact continuousOn_const.mul (hM k j)
  have hF2_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ Y₁ Y₂,
      ‖-matMul Y₁ (M s) - (-matMul Y₂ (M s))‖ ≤ K * ‖Y₁ - Y₂‖ := by
    intro s hs Y₁ Y₂
    rw [neg_sub_neg, ← matMul_sub_left]
    calc ‖matMul (Y₂ - Y₁) (M s)‖ ≤ (Fintype.card α : ℝ) * ‖Y₂ - Y₁‖ * ‖M s‖ := norm_matMul_le _ _
      _ = (Fintype.card α : ℝ) * ‖M s‖ * ‖Y₁ - Y₂‖ := by rw [norm_sub_rev]; ring
      _ ≤ (Fintype.card α : ℝ) * C₀ * ‖Y₁ - Y₂‖ := by gcongr; exact hC₀ s hs
  have hF2_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ Y, ‖-matMul Y (M s)‖ ≤ K * ‖Y‖ := by
    intro s hs Y
    rw [norm_neg]
    calc ‖matMul Y (M s)‖ ≤ (Fintype.card α : ℝ) * ‖Y‖ * ‖M s‖ := norm_matMul_le _ _
      _ = (Fintype.card α : ℝ) * ‖M s‖ * ‖Y‖ := by ring
      _ ≤ (Fintype.card α : ℝ) * C₀ * ‖Y‖ := by gcongr; exact hC₀ s hs
  obtain ⟨Ψ, hΨ0, hΨd⟩ :=
    exists_linear_ode_Icc (fun s Y => -matMul Y (M s)) hF2_cont K hF2_lip hF2_bound matOne
  have hΦ_entry : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun t => Φ t i j) (matMul (M s) (Φ s) i j) (Set.Icc 0 1) s := by
    intro s hs i j
    have h1 := ((hasDerivWithinAt_pi.mp (hΦd s hs)) i)
    exact (hasDerivWithinAt_pi.mp h1) j
  have hΨ_entry : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i j,
      HasDerivWithinAt (fun t => Ψ t i j) (-(matMul (Ψ s) (M s) i j)) (Set.Icc 0 1) s := by
    intro s hs i j
    have h1 := ((hasDerivWithinAt_pi.mp (hΨd s hs)) i)
    exact (hasDerivWithinAt_pi.mp h1) j
  have hinv : ∀ s ∈ Set.Icc (0 : ℝ) 1, matMul (Ψ s) (Φ s) = matOne ∧ matMul (Φ s) (Ψ s) = matOne := by
    have hleft : ∀ s ∈ Set.Icc (0 : ℝ) 1, matMul (Ψ s) (Φ s) = matOne := by
      intro s hs
      ext i j
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun u => matMul (Ψ u) (Φ u) i j) 0 (Set.Icc 0 1) t := by
        intro t ht
        have hsum : HasDerivWithinAt (fun u => ∑ k : α, Ψ u i k * Φ u k j)
            (∑ k : α, ((-(matMul (Ψ t) (M t) i k)) * Φ t k j +
              Ψ t i k * matMul (M t) (Φ t) k j)) (Set.Icc 0 1) t := by
          apply HasDerivWithinAt.fun_sum
          intro k _
          exact (hΨ_entry t ht i k).mul (hΦ_entry t ht k j)
        have hzero : ∑ k : α, ((-(matMul (Ψ t) (M t) i k)) * Φ t k j +
            Ψ t i k * matMul (M t) (Φ t) k j) = 0 := by
          simp only [matMul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            Finset.sum_mul, Finset.mul_sum]
          rw [neg_add_eq_zero, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro l _
          apply Finset.sum_congr rfl; intro k _
          ring
        rw [hzero] at hsum
        exact hsum
      have heq := eq_const_of_hasDerivWithinAt_zero hderiv hs
      rw [heq, hΨ0, hΦ0]
      simp [matMul, matOne]
    intro s hs
    refine ⟨hleft s hs, ?_⟩
    have hmat : Matrix.of (Ψ s) * Matrix.of (Φ s) = 1 := by
      ext i j
      have := congr_fun (congr_fun (hleft s hs) i) j
      simpa [matMul, matOne, Matrix.mul_apply, Matrix.one_apply] using this
    have hmat' : Matrix.of (Φ s) * Matrix.of (Ψ s) = 1 := mul_eq_one_comm.mp hmat
    ext i j
    have := congr_fun (congr_fun hmat' i) j
    simpa [matMul, matOne, Matrix.mul_apply, Matrix.one_apply] using this
  exact ⟨Φ, Ψ, hΦ0, hΨ0, hΦ_entry, hΨ_entry, hinv⟩

/-! Helper: decomposing a weighted-degree-W polynomial into linear same-weight + nonlinear lower-weight -/

lemma weight_eq_block_cases {ι : Type*} [DecidableEq ι] (w : ι → ℕ+) {W : ℕ} {m : ι →₀ ℕ}
    (hm : Finsupp.weight (wNat w) m = W) :
    (∃ j : ι, (w j : ℕ) = W ∧ m = Finsupp.single j 1) ∨
    (∀ k : ι, m k ≠ 0 → (w k : ℕ) < W) := by
  by_cases hlt : ∀ k : ι, m k ≠ 0 → (w k : ℕ) < W
  · exact Or.inr hlt
  · left
    push Not at hlt
    obtain ⟨j, hmj, hwj⟩ := hlt
    have hle : m j * (w j : ℕ) ≤ Finsupp.weight (wNat w) m := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      have hterm := Finset.single_le_sum (f := fun k => m k • wNat w k)
        (fun k _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hmj)
      simpa [smul_eq_mul] using hterm
    have hmj1 : m j = 1 := by
      have : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
      have hwpos : 0 < (w j : ℕ) := (w j).pos
      nlinarith
    have hwj_eq : (w j : ℕ) = W := by nlinarith
    refine ⟨j, hwj_eq, ?_⟩
    ext k
    by_cases hkj : k = j
    · subst hkj; rw [Finsupp.single_eq_same]; exact hmj1
    · rw [Finsupp.single_eq_of_ne hkj]
      by_contra hmk
      have h2 : m j * (w j : ℕ) + m k * (w k : ℕ) ≤ Finsupp.weight (wNat w) m := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        have hpair : ({j, k} : Finset ι) ⊆ m.support := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finsupp.mem_support_iff.mpr hmj
          · exact Finsupp.mem_support_iff.mpr hmk
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun x => m x • wNat w x) hpair (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hkj)] at hsum
        simpa [smul_eq_mul] using hsum
      have : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr hmk
      have : 1 ≤ (w k : ℕ) := (w k).pos
      nlinarith

lemma deg_ge_two_of_lower_weight {ι : Type*} [DecidableEq ι] (w : ι → ℕ+) {W : ℕ} (hW : 0 < W) {m : ι →₀ ℕ}
    (hm : Finsupp.weight (wNat w) m = W) (hlow : ∀ k : ι, m k ≠ 0 → (w k : ℕ) < W) :
    2 ≤ m.sum (fun _ e => e) := by
  by_contra hlt
  push Not at hlt
  have hle1 : m.sum (fun _ e => e) ≤ 1 := by omega
  by_cases h0 : m = 0
  · subst h0; simp at hm; omega
  · obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hmk : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)
    have hsum_ge : m k ≤ m.sum (fun _ e => e) := by
      rw [Finsupp.sum]
      exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hk
    have hmk1 : m k = 1 := by omega
    have hm_single : m = Finsupp.single k 1 := by
      ext j
      by_cases hjk : j = k
      · subst hjk; rw [Finsupp.single_eq_same]; exact hmk1
      · rw [Finsupp.single_eq_of_ne hjk]
        by_contra hmj
        have hpair : ({k, j} : Finset ι) ⊆ m.support := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hk
          · exact Finsupp.mem_support_iff.mpr hmj
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun x => m x) hpair (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hjk)] at h2
        have : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
        rw [Finsupp.sum] at hle1
        omega
    rw [hm_single] at hm
    have hw : Finsupp.weight (wNat w) (Finsupp.single k 1) = (w k : ℕ) := by
      simp [Finsupp.weight_apply, wNat]
    have hltW := hlow k (Finsupp.mem_support_iff.mp hk)
    omega

lemma aeval_lower_weight_linear_coeff_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) {W : ℕ} (hW : 0 < W)
    (φ : ι → MvPolynomial ι ℂ)
    (hφ : ∀ i, IsWeightedHomogeneous (wNat w) (φ i) (w i : ℕ))
    (P : MvPolynomial ι ℂ)
    (hP_hom : IsWeightedHomogeneous (wNat w) P W)
    (hP_low : ∀ m ∈ P.support, ∀ k : ι, m k ≠ 0 → (w k : ℕ) < W)
    (j : ι) :
    coeff (Finsupp.single j 1) (aeval φ P) = 0 := by
  have hconst_zero : ∀ i : ι, coeff 0 (φ i) = 0 := fun i =>
    (hφ i).coeff_eq_zero 0 (by simp [(w i).ne_zero.symm])
  have hmul_zero : ∀ p q : MvPolynomial ι ℂ, coeff 0 p = 0 → coeff 0 q = 0 →
      coeff (Finsupp.single j 1) (p * q) = 0 := by
    intro p q hp0 hq0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha : a = 0
    · rw [ha, hp0, zero_mul]
    · by_cases hb : b = 0
      · rw [hb, hq0, mul_zero]
      · exfalso
        have has : 1 ≤ a.sum (fun _ e => e) := by
          obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr ha
          have : 1 ≤ a x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
          exact le_trans this (Finset.single_le_sum (f := fun y => a y) (fun _ _ => Nat.zero_le _) hx)
        have hbs : 1 ≤ b.sum (fun _ e => e) := by
          obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hb
          have : 1 ≤ b x := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)
          exact le_trans this (Finset.single_le_sum (f := fun y => b y) (fun _ _ => Nat.zero_le _) hx)
        have hsum : (a + b).sum (fun _ e => e) = a.sum (fun _ e => e) + b.sum (fun _ e => e) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [hab] at hsum
        simp only [Finsupp.sum_single_index] at hsum
        omega
  have hprod_zero : ∀ (m : ι →₀ ℕ), 2 ≤ m.sum (fun _ e => e) →
      coeff (Finsupp.single j 1) (m.prod fun i e => φ i ^ e) = 0 := by
    intro m hm
    have hm_ne : m ≠ 0 := by intro h0; rw [h0] at hm; simp at hm
    obtain ⟨k₁, hk₁⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
    have hmk₁ : 1 ≤ m k₁ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk₁)
    let m' := m - Finsupp.single k₁ 1
    have hm_eq : m = Finsupp.single k₁ 1 + m' := by
      ext x
      by_cases hxk : x = k₁
      · subst hxk; simp [m', Nat.add_sub_of_le hmk₁]
      · simp [m', Ne.symm hxk]
    have hm'_ne : m' ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hm_eq
      rw [hm_eq] at hm
      simp at hm
    have hprod_eq : (m.prod fun i e => φ i ^ e) = φ k₁ * (m'.prod fun i e => φ i ^ e) := by
      rw [hm_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      rw [Finsupp.prod_single_index (h := fun i e => φ i ^ e) (pow_zero _), pow_one]
    rw [hprod_eq]
    apply hmul_zero _ _ (hconst_zero k₁)
    obtain ⟨k₂, hk₂⟩ := Finsupp.support_nonempty_iff.mpr hm'_ne
    have hmk₂ : 1 ≤ m' k₂ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk₂)
    let m'' := m' - Finsupp.single k₂ 1
    have hm'_eq : m' = Finsupp.single k₂ 1 + m'' := by
      ext x
      by_cases hxk : x = k₂
      · subst hxk; simp [m'', Nat.add_sub_of_le hmk₂]
      · simp [m'', Ne.symm hxk]
    rw [hm'_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun i e => φ i ^ e) (pow_zero _), pow_one]
    rw [← constantCoeff_eq, map_mul, constantCoeff_eq, hconst_zero k₂, zero_mul]
  rw [P.as_sum, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro m hm
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hwm : Finsupp.weight (wNat w) m = W := hP_hom (mem_support_iff.mp hm)
  have hdeg2 : 2 ≤ m.sum (fun _ e => e) := deg_ge_two_of_lower_weight w hW hwm (hP_low m hm)
  rw [hprod_zero m hdeg2, mul_zero]

lemma aeval_eq_of_support_subset {ι : Type*} (φ ψ : ι → MvPolynomial ι ℂ)
    (P : MvPolynomial ι ℂ) (h : ∀ m ∈ P.support, ∀ k : ι, m k ≠ 0 → φ k = ψ k) :
    aeval φ P = aeval ψ P := by
  rw [P.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [aeval_monomial, aeval_monomial]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  dsimp only
  rw [h m hm k (Finsupp.mem_support_iff.mp hk)]

lemma triangular_algEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (φ : ι → MvPolynomial ι ℂ)
    (hφ_hom : ∀ i, IsWeightedHomogeneous (wNat w) (φ i) (w i : ℕ))
    (hφ_inv : ∀ W : ℕ, ∃ invM : Matrix {i : ι // (w i : ℕ) = W} {i : ι // (w i : ℕ) = W} ℂ,
      (Matrix.of fun i j : {i : ι // (w i : ℕ) = W} =>
        coeff (Finsupp.single j.1 1) (φ i.1)) * invM = 1 ∧
      invM * (Matrix.of fun i j : {i : ι // (w i : ℕ) = W} =>
        coeff (Finsupp.single j.1 1) (φ i.1)) = 1) :
    ∃ Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ,
      IsWGraded w Φ ∧ ∀ i, Φ (X i) = φ i := by
  have hdecomp : ∀ (W : ℕ) (i : ι), (w i : ℕ) = W →
      ∃ R : MvPolynomial ι ℂ,
        IsWeightedHomogeneous (wNat w) R W ∧
        (∀ m ∈ R.support, ∀ k : ι, m k ≠ 0 → (w k : ℕ) < W) ∧
        φ i = (∑ j : {j : ι // (w j : ℕ) = W},
          C (coeff (Finsupp.single j.1 1) (φ i)) * X j.1) + R := by
    intro W i hwi
    let lin := ∑ j : {j : ι // (w j : ℕ) = W},
      C (coeff (Finsupp.single j.1 1) (φ i)) * X j.1
    refine ⟨φ i - lin, ?_, ?_, by ring⟩
    · apply (hwi ▸ hφ_hom i).sub
      apply IsWeightedHomogeneous.sum
      intro j _
      have hj : IsWeightedHomogeneous (wNat w) (X j.1 : MvPolynomial ι ℂ) W := by
        convert isWeightedHomogeneous_X ℂ (wNat w) j.1; exact j.2.symm
      exact hj.C_mul _
    · intro m hm
      have hwm : Finsupp.weight (wNat w) m = W := by
        have hhom : IsWeightedHomogeneous (wNat w) (φ i - lin) W := by
          apply (hwi ▸ hφ_hom i).sub
          apply IsWeightedHomogeneous.sum
          intro j _
          have hj : IsWeightedHomogeneous (wNat w) (X j.1 : MvPolynomial ι ℂ) W := by
            convert isWeightedHomogeneous_X ℂ (wNat w) j.1; exact j.2.symm
          exact hj.C_mul _
        exact hhom (mem_support_iff.mp hm)
      rcases weight_eq_block_cases w hwm with ⟨j, hwj, rfl⟩ | hlow
      · exfalso
        have hc : coeff (Finsupp.single j 1) (φ i - lin) = 0 := by
          rw [coeff_sub, sub_eq_zero]
          simp only [lin, coeff_sum, coeff_C_mul, coeff_X]
          rw [Finset.sum_eq_single ⟨j, hwj⟩]
          · simp
          · intro j' _ hne
            have hne' : Finsupp.single j'.1 1 ≠ Finsupp.single j 1 := fun h => by
              apply hne
              apply Subtype.ext
              have := congr_arg (fun f : ι →₀ ℕ => f j'.1) h
              simp only [Finsupp.single_eq_same] at this
              by_contra hne2
              have h0 : (Finsupp.single j (1 : ℕ)) j'.1 = 0 :=
                Finsupp.single_eq_of_ne hne2
              rw [h0] at this
              omega
            rw [if_neg hne', mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact mem_support_iff.mp hm hc
      · exact hlow
  have hstep : ∀ W : ℕ, ∃ ψ : ι → MvPolynomial ι ℂ,
      (∀ i, (w i : ℕ) ≤ W → IsWeightedHomogeneous (wNat w) (ψ i) (w i : ℕ)) ∧
      (∀ i, (w i : ℕ) ≤ W → aeval ψ (φ i) = X i) ∧
      (∀ i, (w i : ℕ) ≤ W → aeval φ (ψ i) = X i) := by
    intro W
    induction W using Nat.strong_induction_on with
    | h W ih =>
      by_cases hW0 : W = 0
      · subst hW0
        refine ⟨fun _ => 0, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
        · exfalso; have := (w i).pos; omega
        · exfalso; have := (w i).pos; omega
        · exfalso; have := (w i).pos; omega
      · obtain ⟨ψprev, hprev_hom, hprev_left, hprev_right⟩ := ih (W - 1) (by omega)
        obtain ⟨invM, hMulR, hMulL⟩ := hφ_inv W
        have hdecW : ∀ j : {j : ι // (w j : ℕ) = W},
            ∃ R : MvPolynomial ι ℂ,
              IsWeightedHomogeneous (wNat w) R W ∧
              (∀ m ∈ R.support, ∀ k : ι, m k ≠ 0 → (w k : ℕ) < W) ∧
              φ j.1 = (∑ l : {l : ι // (w l : ℕ) = W},
                C (coeff (Finsupp.single l.1 1) (φ j.1)) * X l.1) + R :=
          fun j => hdecomp W j.1 j.2
        choose R hR_hom hR_low hR_eq using hdecW
        let ψ : ι → MvPolynomial ι ℂ := fun i =>
          if hi : (w i : ℕ) = W then
            ∑ j : {j : ι // (w j : ℕ) = W},
              C (invM ⟨i, hi⟩ j) * (X j.1 - aeval ψprev (R j))
          else ψprev i
        have hψ_lt : ∀ k : ι, (w k : ℕ) < W → ψ k = ψprev k := fun k hk =>
          dif_neg (ne_of_lt hk)
        have hψ_hom : ∀ i, (w i : ℕ) ≤ W → IsWeightedHomogeneous (wNat w) (ψ i) (w i : ℕ) := by
          intro i hi
          by_cases hEq : (w i : ℕ) = W
          · simp only [ψ, dif_pos hEq, hEq]
            apply IsWeightedHomogeneous.sum
            intro j _
            apply IsWeightedHomogeneous.C_mul
            have hj : IsWeightedHomogeneous (wNat w) (X j.1 : MvPolynomial ι ℂ) W := by
              convert isWeightedHomogeneous_X ℂ (wNat w) j.1; exact j.2.symm
            apply hj.sub
            have haev : aeval ψprev (R j) =
                aeval (fun k => if (w k : ℕ) < W then ψprev k else X k) (R j) := by
              apply aeval_eq_of_support_subset
              intro m hm k hmk
              rw [if_pos (hR_low j m hm k hmk)]
            rw [haev]
            apply aeval_isWeightedHomogeneous w _ _ (hR_hom j)
            intro k
            split_ifs with hlt
            · exact hprev_hom k (by omega)
            · exact isWeightedHomogeneous_X ℂ (wNat w) k
          · rw [hψ_lt i (lt_of_le_of_ne hi hEq)]
            exact hprev_hom i (by omega)
        have hleft : ∀ i, (w i : ℕ) ≤ W → aeval ψ (φ i) = X i := by
          intro i hi
          by_cases hEq : (w i : ℕ) = W
          · rw [hR_eq ⟨i, hEq⟩, map_add, map_sum]
            have hR_aeval : aeval ψ (R ⟨i, hEq⟩) = aeval ψprev (R ⟨i, hEq⟩) := by
              apply aeval_eq_of_support_subset
              intro m hm k hmk
              exact hψ_lt k (hR_low ⟨i, hEq⟩ m hm k hmk)
            rw [hR_aeval]
            simp only [map_mul, aeval_C, algebraMap_eq, aeval_X, ψ]
            have hsum_eq :
                ∑ l : {l : ι // (w l : ℕ) = W},
                  C (coeff (Finsupp.single l.1 1) (φ i)) *
                    (if hl : (w l.1 : ℕ) = W then
                      ∑ j : {j : ι // (w j : ℕ) = W},
                        C (invM ⟨l.1, hl⟩ j) * (X j.1 - aeval ψprev (R j))
                    else ψprev l.1) =
                X i - aeval ψprev (R ⟨i, hEq⟩) := by
              have h1 : ∀ l : {l : ι // (w l : ℕ) = W},
                  (if hl : (w l.1 : ℕ) = W then
                    ∑ j : {j : ι // (w j : ℕ) = W},
                      C (invM ⟨l.1, hl⟩ j) * (X j.1 - aeval ψprev (R j))
                  else ψprev l.1) =
                  ∑ j : {j : ι // (w j : ℕ) = W},
                    C (invM l j) * (X j.1 - aeval ψprev (R j)) := fun l => by
                rw [dif_pos l.2]
              simp_rw [h1, Finset.mul_sum]
              rw [Finset.sum_comm]
              rw [Finset.sum_eq_single ⟨i, hEq⟩]
              · simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
                have hmat := congr_fun (congr_fun hMulR ⟨i, hEq⟩) ⟨i, hEq⟩
                simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq] at hmat
                rw [hmat, map_one, one_mul]
              · intro j _ hne
                simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
                have hmat := congr_fun (congr_fun hMulR ⟨i, hEq⟩) j
                simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_ne (Ne.symm hne)] at hmat
                rw [hmat, map_zero, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_eq]; ring
          · have hlt : (w i : ℕ) < W := lt_of_le_of_ne hi hEq
            have heq : aeval ψ (φ i) = aeval ψprev (φ i) := by
              apply aeval_eq_of_support_subset
              intro m hm k hmk
              have hwm : Finsupp.weight (wNat w) m = (w i : ℕ) :=
                hφ_hom i (mem_support_iff.mp hm)
              have hwk : (w k : ℕ) ≤ (w i : ℕ) := by
                have hle : m k * (w k : ℕ) ≤ Finsupp.weight (wNat w) m := by
                  rw [Finsupp.weight_apply, Finsupp.sum]
                  have := Finset.single_le_sum (f := fun x => m x • wNat w x)
                    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hmk)
                  simpa [smul_eq_mul] using this
                have : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr hmk
                nlinarith
              exact hψ_lt k (lt_of_le_of_lt hwk hlt)
            rw [heq]
            exact hprev_left i (by omega)
        have hright : ∀ i, (w i : ℕ) ≤ W → aeval φ (ψ i) = X i := by
          intro i hi
          by_cases hEq : (w i : ℕ) = W
          · simp only [ψ, dif_pos hEq, map_sum, map_mul, aeval_C, algebraMap_eq, map_sub, aeval_X]
            have hR_comp : ∀ j : {j : ι // (w j : ℕ) = W},
                aeval φ (aeval ψprev (R j)) = R j := by
              intro j
              have h1 : aeval φ (aeval ψprev (R j)) =
                  aeval (fun k => aeval φ (ψprev k)) (R j) := by
                have hhom : (aeval φ).comp (aeval ψprev) = aeval (fun k => aeval φ (ψprev k)) := by
                  apply MvPolynomial.algHom_ext; intro k; simp
                exact AlgHom.congr_fun hhom (R j)
              rw [h1]
              have h2 : aeval (fun k => aeval φ (ψprev k)) (R j) = aeval X (R j) := by
                apply aeval_eq_of_support_subset
                intro m hm k hmk
                exact hprev_right k (by have := hR_low j m hm k hmk; omega)
              rw [h2, aeval_X_left, AlgHom.id_apply]
            simp_rw [hR_comp]
            have hsub_eq : ∀ j : {j : ι // (w j : ℕ) = W},
                φ j.1 - R j = ∑ l : {l : ι // (w l : ℕ) = W},
                  C (coeff (Finsupp.single l.1 1) (φ j.1)) * X l.1 := fun j => by
              conv_lhs => rw [hR_eq j]
              ring
            simp_rw [hsub_eq, Finset.mul_sum]
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single ⟨i, hEq⟩]
            · simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
              have hmat := congr_fun (congr_fun hMulL ⟨i, hEq⟩) ⟨i, hEq⟩
              simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq] at hmat
              rw [hmat, map_one, one_mul]
            · intro l _ hne
              simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
              have hmat := congr_fun (congr_fun hMulL ⟨i, hEq⟩) l
              simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_ne (Ne.symm hne)] at hmat
              rw [hmat, map_zero, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [hψ_lt i (lt_of_le_of_ne hi hEq)]
            exact hprev_right i (by omega)
        exact ⟨ψ, hψ_hom, hleft, hright⟩
  let Wmax : ℕ := Finset.univ.sup (fun i : ι => (w i : ℕ))
  obtain ⟨ψ, hψ_hom, hleft, hright⟩ := hstep Wmax
  have hle : ∀ i : ι, (w i : ℕ) ≤ Wmax := fun i =>
    Finset.le_sup (f := fun j : ι => (w j : ℕ)) (Finset.mem_univ i)
  let Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ :=
    AlgEquiv.ofAlgHom (aeval φ) (aeval ψ)
      (MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, hright i (hle i)])
      (MvPolynomial.algHom_ext fun i => by
        rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, hleft i (hle i)])
  refine ⟨Φ, isWGraded_of_X_and_symm w Φ (fun i => by simpa [Φ] using hφ_hom i)
    (fun i => by simpa [Φ] using hψ_hom i (hle i)), fun i => by simp [Φ]⟩

lemma eval_hasDerivWithinAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y y' : ι → ℝ → ℂ) (s : ℝ) (S : Set ℝ)
    (hy : ∀ i, HasDerivWithinAt (y i) (y' i s) S s) (p : MvPolynomial ι ℂ) :
    HasDerivWithinAt (fun t => eval (fun i => y i t) p)
      (∑ i : ι, eval (fun j => y j s) (pderiv i p) * y' i s) S s := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [hasDerivWithinAt_const]
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p k hp =>
    simp only [map_mul, eval_X, pderiv_mul, pderiv_X_eq_ite]
    refine (hp.fun_mul (hy k)).congr_deriv ?_
    rw [Finset.sum_mul]
    have hsingle : ∑ i : ι, eval (fun j => y j s)
        (p * (if i = k then (1 : MvPolynomial ι ℂ) else 0)) * y' i s =
        eval (fun j => y j s) p * y' k s := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [← hsingle, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_add, map_mul, eval_X]
    ring

lemma weighted_mather_yau {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (d : ℕ+) (f g : MvPolynomial ι ℂ)
    (hf : IsWeightedHomogeneous (wNat w) f (d : ℕ))
    (hg : IsWeightedHomogeneous (wNat w) g (d : ℕ))
    (hJ : jacIdeal f = jacIdeal g) :
    ∃ Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ,
      IsWGraded w Φ ∧ Φ f = g := by
  let ft : ℂ → MvPolynomial ι ℂ := fun t => C (1 - t) * f + C t * g
  have hbad : ({t : ℂ | jacIdeal (ft t) = jacIdeal f}ᶜ).Finite :=
    finite_bad_param w d f g hf hg hJ
  have h0 : (0 : ℂ) ∉ {t : ℂ | jacIdeal (ft t) = jacIdeal f}ᶜ := by simp [ft]
  have h1 : (1 : ℂ) ∉ {t : ℂ | jacIdeal (ft t) = jacIdeal f}ᶜ := by simp [ft, hJ]
  obtain ⟨lam, hlam⟩ := exists_path_avoiding_finite _ hbad h0 h1
  let γ : ℝ → ℂ := fun s => (s : ℂ) + Complex.I * ((lam * s * (1 - s) : ℝ) : ℂ)
  let γ' : ℝ → ℂ := fun s => 1 + Complex.I * ((lam * (1 - 2 * s) : ℝ) : ℂ)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (γ' s) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have hpoly : HasDerivAt (fun t : ℝ => lam * t * (1 - t)) (lam * (1 - 2 * s)) s := by
      have ha : HasDerivAt (fun t : ℝ => lam * t) lam s := by
        simpa using (hasDerivAt_id s).const_mul lam
      have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      exact (ha.fun_mul hb).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => ((lam * t * (1 - t) : ℝ) : ℂ))
        ((lam * (1 - 2 * s) : ℝ) : ℂ) s := hpoly.ofReal_comp
    exact h1.fun_add (h2.const_mul Complex.I)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ'_cont : Continuous γ' := by fun_prop
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, jacIdeal (ft (γ s)) = jacIdeal f := fun s hs =>
    not_not.mp (hlam s hs)
  obtain ⟨ξ, hξ_hom, hξ_cont, hξ_eq⟩ :=
    exists_continuous_vector_field w d f g hf hg hJ γ hγ_cont hγ_mem
  let v : ℝ → ι → MvPolynomial ι ℂ := fun s i => C (-(γ' s)) * ξ s i
  have hv_hom : ∀ s i, IsWeightedHomogeneous (wNat w) (v s i) (w i : ℕ) :=
    fun s i => (hξ_hom s i).C_mul _
  have hv_cont : ∀ i m, ContinuousOn (fun s => coeff m (v s i)) (Set.Icc 0 1) := by
    intro i m
    simp only [v, coeff_C_mul]
    exact hγ'_cont.neg.continuousOn.mul (hξ_cont i m)
  -- Construct triangular flow φ by strong induction on weight W
  have hflow : ∀ W : ℕ, ∃ φ : ι → ℝ → MvPolynomial ι ℂ,
      (∀ i, (w i : ℕ) ≤ W → ∀ s, IsWeightedHomogeneous (wNat w) (φ i s) (w i : ℕ)) ∧
      (∀ i, (w i : ℕ) ≤ W → φ i 0 = X i) ∧
      (∀ i, (w i : ℕ) ≤ W → ∀ m, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => coeff m (φ i t))
          (coeff m (aeval (fun j => φ j s) (v s i))) (Set.Icc 0 1) s) ∧
      (∀ W' ≤ W, ∃ invM : Matrix {i : ι // (w i : ℕ) = W'} {i : ι // (w i : ℕ) = W'} ℂ,
        (Matrix.of fun i j : {i : ι // (w i : ℕ) = W'} =>
          coeff (Finsupp.single j.1 1) (φ i.1 1)) * invM = 1 ∧
        invM * (Matrix.of fun i j : {i : ι // (w i : ℕ) = W'} =>
          coeff (Finsupp.single j.1 1) (φ i.1 1)) = 1) := by
    intro W
    induction W using Nat.strong_induction_on with
    | h W ih =>
      by_cases hW0 : W = 0
      · subst hW0
        refine ⟨fun _ _ => 0, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun W' hW' => ?_⟩
        · exfalso; have := (w i).pos; omega
        · exfalso; have := (w i).pos; omega
        · exfalso; have := (w i).pos; omega
        · refine ⟨1, ?_, ?_⟩
          · ext ⟨i, hi⟩ _; exfalso; have := (w i).pos; omega
          · ext ⟨i, hi⟩ _; exfalso; have := (w i).pos; omega
      · obtain ⟨φprev, hprev_hom, hprev_0, hprev_d, hprev_inv⟩ := ih (W - 1) (by omega)
        let Blk := {i : ι // (w i : ℕ) = W}
        let M : ℝ → Blk → Blk → ℂ := fun s i j => coeff (Finsupp.single j.1 1) (v s i.1)
        have hM_cont : ∀ i j : Blk, ContinuousOn (fun s => M s i j) (Set.Icc 0 1) :=
          fun i j => hv_cont i.1 (Finsupp.single j.1 1)
        obtain ⟨ΦM, ΨM, hΦM0, hΨM0, hΦMd, hΨMd, hΦΨ⟩ := exists_fundamental_matrix M hM_cont
        -- Lower-weight part of v s i for i : Blk
        let P : ℝ → Blk → MvPolynomial ι ℂ := fun s i =>
          v s i.1 - ∑ j : Blk, C (M s i j) * X j.1
        have hP_hom : ∀ s (i : Blk), IsWeightedHomogeneous (wNat w) (P s i) W := by
          intro s i
          apply (i.2 ▸ hv_hom s i.1).sub
          apply IsWeightedHomogeneous.sum
          intro j _
          have hj : IsWeightedHomogeneous (wNat w) (X j.1 : MvPolynomial ι ℂ) W := by
            convert isWeightedHomogeneous_X ℂ (wNat w) j.1; exact j.2.symm
          exact hj.C_mul _
        have hP_low : ∀ s (i : Blk), ∀ m ∈ (P s i).support, ∀ k : ι, m k ≠ 0 → (w k : ℕ) < W := by
          intro s i m hm
          have hwm := hP_hom s i (mem_support_iff.mp hm)
          rcases weight_eq_block_cases w hwm with ⟨j, hwj, rfl⟩ | hlow
          · exfalso
            have hc : coeff (Finsupp.single j 1) (P s i) = 0 := by
              rw [coeff_sub, sub_eq_zero]
              simp only [coeff_sum, coeff_C_mul, coeff_X]
              rw [Finset.sum_eq_single ⟨j, hwj⟩]
              · simp [M]
              · intro j' _ hne
                have hne' : Finsupp.single j'.1 1 ≠ Finsupp.single j 1 := fun h => by
                  apply hne; apply Subtype.ext
                  have := congr_arg (fun f : ι →₀ ℕ => f j'.1) h
                  simp only [Finsupp.single_eq_same] at this
                  by_contra hne2
                  have h0 : (Finsupp.single j (1 : ℕ)) j'.1 = 0 :=
                    Finsupp.single_eq_of_ne hne2
                  rw [h0] at this
                  omega
                rw [if_neg hne', mul_zero]
              · intro h; exact absurd (Finset.mem_univ _) h
            exact mem_support_iff.mp hm hc
          · exact hlow
        let Q : ℝ → Blk → MvPolynomial ι ℂ := fun s i =>
          aeval (fun k => if (w k : ℕ) < W then φprev k s else 0) (P s i)
        have hQ_hom : ∀ s (i : Blk), IsWeightedHomogeneous (wNat w) (Q s i) W := by
          intro s i
          have heq : Q s i = aeval (fun k => if (w k : ℕ) < W then φprev k s else X k) (P s i) := by
            apply aeval_eq_of_support_subset
            intro m hm k hmk; rw [if_pos (hP_low s i m hm k hmk), if_pos (hP_low s i m hm k hmk)]
          rw [heq]
          apply aeval_isWeightedHomogeneous w _ _ (hP_hom s i)
          intro k
          split_ifs with hlt
          · exact hprev_hom k (by omega) s
          · exact isWeightedHomogeneous_X ℂ (wNat w) k
        have hQ_lin0 : ∀ s (i : Blk) (j : ι), coeff (Finsupp.single j 1) (Q s i) = 0 := by
          intro s i j
          have heq : Q s i = aeval (fun k => if (w k : ℕ) < W then φprev k s else X k) (P s i) := by
            apply aeval_eq_of_support_subset
            intro m hm k hmk; rw [if_pos (hP_low s i m hm k hmk), if_pos (hP_low s i m hm k hmk)]
          rw [heq]
          apply aeval_lower_weight_linear_coeff_zero w (Nat.pos_of_ne_zero hW0) _ _ (P s i)
            (hP_hom s i) (hP_low s i) j
          intro k
          split_ifs with hlt
          · exact hprev_hom k (by omega) s
          · exact isWeightedHomogeneous_X ℂ (wNat w) k
        -- Continuity of coeff m (Q s i) on [0, 1]
        have hprev_cont : ∀ k, (w k : ℕ) < W → ∀ m,
            ContinuousOn (fun s => coeff m (φprev k s)) (Set.Icc 0 1) := by
          intro k hk m
          exact fun s hs => (hprev_d k (by omega) m s hs).continuousWithinAt
        have hQ_cont : ∀ (i : Blk) (m : ι →₀ ℕ),
            ContinuousOn (fun s => coeff m (Q s i)) (Set.Icc 0 1) := by
          intro i m
          -- Express coeff m (Q s i) as finite sum over wMonomials w W
          have hP_cont : ∀ n : ι →₀ ℕ, ContinuousOn (fun s => coeff n (P s i)) (Set.Icc 0 1) := by
            intro n
            simp only [P, coeff_sub, coeff_sum, coeff_C_mul, coeff_X]
            apply (hv_cont i.1 n).sub
            apply continuousOn_finsetSum
            intro j _
            exact (hM_cont i j).mul continuousOn_const
          have haev_cont : ∀ n : ι →₀ ℕ,
              (∀ k, n k ≠ 0 → (w k : ℕ) < W) →
              ∀ m', ContinuousOn (fun s => coeff m'
                (aeval (fun k => if (w k : ℕ) < W then φprev k s else 0) (monomial n (1 : ℂ))))
                (Set.Icc 0 1) := by
            intro n hn
            induction n using Finsupp.induction with
            | zero =>
              intro m'
              simp only [monomial_zero', map_one, coeff_one]
              exact continuousOn_const
            | single_add a e n' ha he ihn =>
              intro m'
              have ha_lt : (w a : ℕ) < W := hn a (by
                rw [Finsupp.add_apply, Finsupp.single_eq_same]; omega)
              have hn'_lt : ∀ k, n' k ≠ 0 → (w k : ℕ) < W := by
                intro k hk
                apply hn k
                intro h0
                simp only [Finsupp.add_apply] at h0
                omega
              have hmon : monomial (Finsupp.single a e + n') (1 : ℂ) =
                  X a ^ e * monomial n' (1 : ℂ) := by
                rw [X_pow_eq_monomial, monomial_mul, one_mul]
              have hterm : ∀ s : ℝ,
                  (aeval (fun k => if (w k : ℕ) < W then φprev k s else 0))
                    (monomial (Finsupp.single a e + n') (1 : ℂ)) =
                  φprev a s ^ e * (aeval (fun k => if (w k : ℕ) < W then φprev k s else 0))
                    (monomial n' (1 : ℂ)) := fun s => by
                rw [hmon, map_mul, map_pow, aeval_X, if_pos ha_lt]
              simp_rw [hterm]
              have hpow_cont : ∀ r : ℕ, ∀ m'',
                  ContinuousOn (fun s => coeff m'' (φprev a s ^ r)) (Set.Icc 0 1) := by
                intro r
                induction r with
                | zero => intro m''; simp only [pow_zero]; exact continuousOn_const
                | succ r ihr =>
                  intro m''
                  simp_rw [pow_succ, coeff_mul]
                  apply continuousOn_finsetSum
                  rintro ⟨u, w'⟩ _
                  exact (ihr u).mul (hprev_cont a ha_lt w')
              simp_rw [coeff_mul]
              apply continuousOn_finsetSum
              rintro ⟨u, w'⟩ _
              exact (hpow_cont e u).mul (ihn hn'_lt w')
          have hQ_eq : ∀ s, coeff m (Q s i) =
              ∑ n ∈ wMonomials w W,
                if (∀ k : ι, n k ≠ 0 → (w k : ℕ) < W) then
                  coeff n (P s i) * coeff m
                    (aeval (fun k => if (w k : ℕ) < W then φprev k s else 0) (monomial n (1 : ℂ)))
                else 0 := by
            intro s
            conv_lhs => rw [show Q s i = aeval (fun k => if (w k : ℕ) < W then φprev k s else 0)
              (∑ n ∈ wMonomials w W, monomial n (coeff n (P s i))) by
                rw [sum_wMonomials_eq w (hP_hom s i)]]
            rw [map_sum, coeff_sum]
            apply Finset.sum_congr rfl
            intro n _
            by_cases hlow : ∀ k : ι, n k ≠ 0 → (w k : ℕ) < W
            · rw [if_pos hlow]
              rw [show monomial n (coeff n (P s i)) = C (coeff n (P s i)) * monomial n (1 : ℂ) by
                rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]]
              rw [map_mul, aeval_C, algebraMap_eq, coeff_C_mul]
            · rw [if_neg hlow]
              have hc0 : coeff n (P s i) = 0 := by
                by_contra hne
                exact hlow (hP_low s i n (mem_support_iff.mpr hne))
              rw [hc0, monomial_zero, map_zero, coeff_zero]
          simp_rw [hQ_eq]
          apply continuousOn_finsetSum
          intro n _
          split_ifs with hlow
          · exact (hP_cont n).mul (haev_cont n hlow m)
          · exact continuousOn_const
        -- Clamped integrand for FTC
        let clamp : ℝ → ℝ := fun u => Set.projIcc (0 : ℝ) 1 zero_le_one u
        have hclamp_cont : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
        have hclamp_mem : ∀ u : ℝ, clamp u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
          (Set.projIcc (0 : ℝ) 1 zero_le_one u).2
        have hclamp_id : ∀ u ∈ Set.Icc (0 : ℝ) 1, clamp u = u := fun u hu =>
          congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hu)
        have hΨM_cont : ∀ k l : Blk, ContinuousOn (fun s => ΨM s k l) (Set.Icc 0 1) :=
          fun k l s hs => (hΨMd s hs k l).continuousWithinAt
        let gInt : Blk → (ι →₀ ℕ) → ℝ → ℂ := fun k m u =>
          ∑ l : Blk, ΨM (clamp u) k l * coeff m (Q (clamp u) l)
        have hgInt_cont : ∀ k m, Continuous (gInt k m) := by
          intro k m
          apply continuous_finsetSum
          intro l _
          exact ((hΨM_cont k l).comp_continuous hclamp_cont hclamp_mem).mul
            ((hQ_cont l m).comp_continuous hclamp_cont hclamp_mem)
        let cBlk : Blk → (ι →₀ ℕ) → ℝ → ℂ := fun i m s =>
          ∑ k : Blk, ΦM s i k *
            ((if m = Finsupp.single k.1 1 then (1 : ℂ) else 0) + ∫ u in (0 : ℝ)..s, gInt k m u)
        let φ : ι → ℝ → MvPolynomial ι ℂ := fun i s =>
          if hi : (w i : ℕ) = W then
            ∑ m ∈ wMonomials w W, monomial m (cBlk ⟨i, hi⟩ m s)
          else φprev i s
        have hφ_lt : ∀ k, (w k : ℕ) < W → ∀ s, φ k s = φprev k s := fun k hk s =>
          dif_neg (ne_of_lt hk)
        have hφ_coeff_blk : ∀ (i : Blk) (m : ι →₀ ℕ) (s : ℝ),
            coeff m (φ i.1 s) = if m ∈ wMonomials w W then cBlk i m s else 0 := by
          intro i m s
          simp only [φ, dif_pos i.2, coeff_sum]
          by_cases hm : m ∈ wMonomials w W
          · rw [if_pos hm, Finset.sum_eq_single m]
            · simp
            · intro n _ hne; rw [coeff_monomial, if_neg hne]
            · intro h; exact absurd hm h
          · rw [if_neg hm]
            apply Finset.sum_eq_zero
            intro n hn
            rw [coeff_monomial, if_neg (fun h : n = m => hm (h ▸ hn))]
        have hφ_hom : ∀ i, (w i : ℕ) ≤ W → ∀ s, IsWeightedHomogeneous (wNat w) (φ i s) (w i : ℕ) := by
          intro i hi s
          by_cases hEq : (w i : ℕ) = W
          · simp only [φ, dif_pos hEq, hEq]
            apply IsWeightedHomogeneous.sum
            intro m hm
            exact isWeightedHomogeneous_monomial _ _ _ ((mem_wMonomials w W m).mp hm)
          · rw [hφ_lt i (lt_of_le_of_ne hi hEq)]
            exact hprev_hom i (by omega) s
        have hφ_0 : ∀ i, (w i : ℕ) ≤ W → φ i 0 = X i := by
          intro i hi
          by_cases hEq : (w i : ℕ) = W
          · ext m
            rw [hφ_coeff_blk ⟨i, hEq⟩ m 0]
            simp only [cBlk, intervalIntegral.integral_same, add_zero, hΦM0, matOne]
            by_cases hm : m = Finsupp.single i 1
            · subst hm
              have hmem : Finsupp.single i 1 ∈ wMonomials w W := by
                rw [mem_wMonomials]; simp [Finsupp.weight_apply, wNat, hEq]
              rw [if_pos hmem, coeff_X]
              simp only [↓reduceIte]
              rw [Finset.sum_eq_single (⟨i, hEq⟩ : Blk)]
              · simp
              · intro k _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [coeff_X, if_neg (Ne.symm hm)]
              split_ifs
              · apply Finset.sum_eq_zero
                intro k _
                by_cases hki : (⟨i, hEq⟩ : Blk) = k
                · subst hki; simp [hm]
                · simp [hki]
              · rfl
          · rw [hφ_lt i (lt_of_le_of_ne hi hEq)]
            exact hprev_0 i (by omega)
        have hφ_d : ∀ i, (w i : ℕ) ≤ W → ∀ m, ∀ s ∈ Set.Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun t => coeff m (φ i t))
              (coeff m (aeval (fun j => φ j s) (v s i))) (Set.Icc 0 1) s := by
          intro i hi m s hs
          by_cases hEq : (w i : ℕ) = W
          · have hrhs_hom : IsWeightedHomogeneous (wNat w)
                (aeval (fun j => φ j s) (v s i)) W := by
              have haev : aeval (fun j => φ j s) (v s i) =
                  aeval (fun j => if (w j : ℕ) ≤ W then φ j s else X j) (v s i) := by
                apply aeval_eq_of_support_subset
                intro n hn k hnk
                have hwn : Finsupp.weight (wNat w) n = W := hEq ▸ hv_hom s i (mem_support_iff.mp hn)
                have hwk : (w k : ℕ) ≤ W := by
                  have hle : n k * (w k : ℕ) ≤ Finsupp.weight (wNat w) n := by
                    rw [Finsupp.weight_apply, Finsupp.sum]
                    have := Finset.single_le_sum (f := fun x => n x • wNat w x)
                      (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hnk)
                    simpa [smul_eq_mul] using this
                  have : 1 ≤ n k := Nat.one_le_iff_ne_zero.mpr hnk
                  nlinarith
                rw [if_pos hwk]
              rw [haev]
              apply aeval_isWeightedHomogeneous w _ _ (hEq ▸ hv_hom s i)
              intro k
              split_ifs with hle
              · exact hφ_hom k hle s
              · exact isWeightedHomogeneous_X ℂ (wNat w) k
            simp_rw [hφ_coeff_blk ⟨i, hEq⟩ m]
            by_cases hm : m ∈ wMonomials w W
            · simp_rw [if_pos hm]
              have hc_deriv : HasDerivWithinAt (cBlk ⟨i, hEq⟩ m)
                  (∑ k : Blk, (matMul (M s) (ΦM s) ⟨i, hEq⟩ k *
                      ((if m = Finsupp.single k.1 1 then (1 : ℂ) else 0) +
                        ∫ u in (0 : ℝ)..s, gInt k m u) +
                    ΦM s ⟨i, hEq⟩ k * gInt k m s)) (Set.Icc 0 1) s := by
                apply HasDerivWithinAt.fun_sum
                intro k _
                have hInt : HasDerivWithinAt
                    (fun t => (if m = Finsupp.single k.1 1 then (1 : ℂ) else 0) +
                      ∫ u in (0 : ℝ)..t, gInt k m u)
                    (gInt k m s) (Set.Icc 0 1) s := by
                  have hftc := intervalIntegral.integral_hasDerivAt_right
                    ((hgInt_cont k m).intervalIntegrable 0 s)
                    ((hgInt_cont k m).stronglyMeasurableAtFilter volume (𝓝 s))
                    (hgInt_cont k m).continuousAt
                  have hadd := ((hasDerivAt_const s
                    (if m = Finsupp.single k.1 1 then (1 : ℂ) else 0)).fun_add hftc).hasDerivWithinAt
                    (s := Set.Icc 0 1)
                  simpa only [zero_add] using hadd
                exact (hΦMd s hs ⟨i, hEq⟩ k).fun_mul hInt
              refine hc_deriv.congr_deriv ?_
              have hval : coeff m (aeval (fun j => φ j s) (v s i)) =
                  (∑ r : Blk, M s ⟨i, hEq⟩ r * cBlk r m s) + coeff m (Q s ⟨i, hEq⟩) := by
                have hv_split : v s i = (∑ r : Blk, C (M s ⟨i, hEq⟩ r) * X r.1) + P s ⟨i, hEq⟩ := by
                  simp [P]
                rw [hv_split, map_add, map_sum, coeff_add, coeff_sum]
                congr 1
                · apply Finset.sum_congr rfl
                  intro r _
                  rw [map_mul, aeval_C, algebraMap_eq, aeval_X, coeff_C_mul,
                    hφ_coeff_blk r m s, if_pos hm]
                · congr 1
                  apply aeval_eq_of_support_subset
                  intro n hn k hnk
                  have hlt := hP_low s ⟨i, hEq⟩ n hn k hnk
                  rw [hφ_lt k hlt, if_pos hlt]
              rw [hval]
              rw [Finset.sum_add_distrib]
              congr 1
              · simp only [cBlk, matMul, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro r _
                apply Finset.sum_congr rfl; intro k _
                ring
              · simp only [gInt, hclamp_id s hs, Finset.mul_sum]
                rw [Finset.sum_comm]
                rw [Finset.sum_eq_single (⟨i, hEq⟩ : Blk)]
                · simp_rw [← mul_assoc, ← Finset.sum_mul]
                  have h1 := congr_fun (congr_fun (hΦΨ s hs).2 ⟨i, hEq⟩) ⟨i, hEq⟩
                  simp only [matMul, matOne, ↓reduceIte] at h1
                  rw [h1, one_mul]
                · intro l _ hne
                  simp_rw [← mul_assoc, ← Finset.sum_mul]
                  have h1 := congr_fun (congr_fun (hΦΨ s hs).2 ⟨i, hEq⟩) l
                  simp only [matMul, matOne, if_neg (Ne.symm hne)] at h1
                  rw [h1, zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
            · simp_rw [if_neg hm]
              have hne : Finsupp.weight (wNat w) m ≠ W := mt (mem_wMonomials w W m).mpr hm
              rw [hrhs_hom.coeff_eq_zero m hne]
              exact hasDerivWithinAt_const s _ 0
          · have hlt : (w i : ℕ) < W := lt_of_le_of_ne hi hEq
            have h1 : ∀ t, coeff m (φ i t) = coeff m (φprev i t) := fun t => by
              rw [hφ_lt i hlt t]
            simp_rw [h1]
            have h2 : aeval (fun j => φ j s) (v s i) = aeval (fun j => φprev j s) (v s i) := by
              apply aeval_eq_of_support_subset
              intro n hn k hnk
              have hwn : Finsupp.weight (wNat w) n = (w i : ℕ) :=
                hv_hom s i (mem_support_iff.mp hn)
              have hwk : (w k : ℕ) ≤ (w i : ℕ) := by
                have hle : n k * (w k : ℕ) ≤ Finsupp.weight (wNat w) n := by
                  rw [Finsupp.weight_apply, Finsupp.sum]
                  have := Finset.single_le_sum (f := fun x => n x • wNat w x)
                    (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hnk)
                  simpa [smul_eq_mul] using this
                have : 1 ≤ n k := Nat.one_le_iff_ne_zero.mpr hnk
                nlinarith
              exact hφ_lt k (lt_of_le_of_lt hwk hlt) s
            rw [h2]
            exact hprev_d i (by omega) m s hs
        have hφ_inv : ∀ W' ≤ W,
            ∃ invM : Matrix {i : ι // (w i : ℕ) = W'} {i : ι // (w i : ℕ) = W'} ℂ,
              (Matrix.of fun i j : {i : ι // (w i : ℕ) = W'} =>
                coeff (Finsupp.single j.1 1) (φ i.1 1)) * invM = 1 ∧
              invM * (Matrix.of fun i j : {i : ι // (w i : ℕ) = W'} =>
                coeff (Finsupp.single j.1 1) (φ i.1 1)) = 1 := by
          intro W' hW'
          by_cases hEq : W' = W
          · subst hEq
            refine ⟨Matrix.of (ΨM 1), ?_, ?_⟩
            · have hlin : ∀ i j : Blk, coeff (Finsupp.single j.1 1) (φ i.1 1) = ΦM 1 i j := by
                intro i j
                have hmem : Finsupp.single j.1 1 ∈ wMonomials w W' := by
                  rw [mem_wMonomials]; simp [Finsupp.weight_apply, wNat, j.2]
                rw [hφ_coeff_blk i _ 1, if_pos hmem]
                simp only [cBlk]
                have hg0 : ∀ k : Blk, ∀ u : ℝ, gInt k (Finsupp.single j.1 1) u = 0 := by
                  intro k u
                  apply Finset.sum_eq_zero
                  intro l _
                  rw [hQ_lin0 (clamp u) l j.1, mul_zero]
                simp_rw [hg0, intervalIntegral.integral_zero, add_zero]
                rw [Finset.sum_eq_single j]
                · simp
                · intro k _ hne
                  have hne' : Finsupp.single j.1 1 ≠ Finsupp.single k.1 1 := fun h => by
                    apply hne; ext
                    have := congr_arg (fun f : ι →₀ ℕ => f j.1) h
                    simp only [Finsupp.single_eq_same] at this
                    by_contra hne2
                    rw [Finsupp.single_eq_of_ne (Ne.symm hne2)] at this
                    omega
                  rw [if_neg hne', mul_zero]
                · intro h; exact absurd (Finset.mem_univ j) h
              ext i j
              have h1 := congr_fun (congr_fun (hΦΨ 1 (Set.right_mem_Icc.mpr zero_le_one)).2 i) j
              simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, hlin]
              simpa [matMul, matOne] using h1
            · have hlin : ∀ i j : Blk, coeff (Finsupp.single j.1 1) (φ i.1 1) = ΦM 1 i j := by
                intro i j
                have hmem : Finsupp.single j.1 1 ∈ wMonomials w W' := by
                  rw [mem_wMonomials]; simp [Finsupp.weight_apply, wNat, j.2]
                rw [hφ_coeff_blk i _ 1, if_pos hmem]
                simp only [cBlk]
                have hg0 : ∀ k : Blk, ∀ u : ℝ, gInt k (Finsupp.single j.1 1) u = 0 := by
                  intro k u
                  apply Finset.sum_eq_zero
                  intro l _
                  rw [hQ_lin0 (clamp u) l j.1, mul_zero]
                simp_rw [hg0, intervalIntegral.integral_zero, add_zero]
                rw [Finset.sum_eq_single j]
                · simp
                · intro k _ hne
                  have hne' : Finsupp.single j.1 1 ≠ Finsupp.single k.1 1 := fun h => by
                    apply hne; ext
                    have := congr_arg (fun f : ι →₀ ℕ => f j.1) h
                    simp only [Finsupp.single_eq_same] at this
                    by_contra hne2
                    rw [Finsupp.single_eq_of_ne (Ne.symm hne2)] at this
                    omega
                  rw [if_neg hne', mul_zero]
                · intro h; exact absurd (Finset.mem_univ j) h
              ext i j
              have h1 := congr_fun (congr_fun (hΦΨ 1 (Set.right_mem_Icc.mpr zero_le_one)).1 i) j
              simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, hlin]
              simpa [matMul, matOne] using h1
          · obtain ⟨invM, hR, hL⟩ := hprev_inv W' (by omega)
            have heq : (Matrix.of fun i j : {i : ι // (w i : ℕ) = W'} =>
                coeff (Finsupp.single j.1 1) (φ i.1 1)) =
                (Matrix.of fun i j : {i : ι // (w i : ℕ) = W'} =>
                coeff (Finsupp.single j.1 1) (φprev i.1 1)) := by
              ext i j
              simp only [Matrix.of_apply]
              rw [hφ_lt i.1 (by have := i.2; omega) 1]
            rw [heq]
            exact ⟨invM, hR, hL⟩
        exact ⟨φ, hφ_hom, hφ_0, hφ_d, hφ_inv⟩
  let Wmax : ℕ := Finset.univ.sup (fun i : ι => (w i : ℕ))
  obtain ⟨φ, hφ_hom, hφ_0, hφ_d, hφ_inv⟩ := hflow Wmax
  have hle : ∀ i : ι, (w i : ℕ) ≤ Wmax := fun i =>
    Finset.le_sup (f := fun j : ι => (w j : ℕ)) (Finset.mem_univ i)
  have hφ_inv_all : ∀ W : ℕ, ∃ invM : Matrix {i : ι // (w i : ℕ) = W} {i : ι // (w i : ℕ) = W} ℂ,
      (Matrix.of fun i j : {i : ι // (w i : ℕ) = W} =>
        coeff (Finsupp.single j.1 1) (φ i.1 1)) * invM = 1 ∧
      invM * (Matrix.of fun i j : {i : ι // (w i : ℕ) = W} =>
        coeff (Finsupp.single j.1 1) (φ i.1 1)) = 1 := by
    intro W
    by_cases hW : W ≤ Wmax
    · exact hφ_inv W hW
    · refine ⟨1, ?_, ?_⟩
      · ext ⟨i, hi⟩ _; exfalso; have := hle i; omega
      · ext ⟨i, hi⟩ _; exfalso; have := hle i; omega
  obtain ⟨Φ, hΦ_gr, hΦ_X⟩ := triangular_algEquiv w (fun i => φ i 1)
    (fun i => hφ_hom i (hle i) 1) hφ_inv_all
  -- Prove Φ g = f by pointwise evaluation and scalar chain rule
  have hΦg : Φ g = f := by
    apply MvPolynomial.funext
    intro x
    let y : ι → ℝ → ℂ := fun i s => eval x (φ i s)
    let y' : ι → ℝ → ℂ := fun i s => eval (fun j => y j s) (v s i)
    have hy_deriv : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (y i) (y' i s) (Set.Icc 0 1) s := by
      intro i s hs
      have hy_eq : ∀ t, y i t = ∑ m ∈ wMonomials w (w i : ℕ),
          coeff m (φ i t) * (m.prod fun k e => x k ^ e) := fun t => by
        dsimp only [y]
        conv_lhs => rw [← sum_wMonomials_eq w (hφ_hom i (hle i) t)]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [eval_monomial]
      have hd : HasDerivWithinAt (fun t => y i t)
          (∑ m ∈ wMonomials w (w i : ℕ),
            coeff m (aeval (fun j => φ j s) (v s i)) * (m.prod fun k e => x k ^ e))
          (Set.Icc 0 1) s := by
        simp_rw [hy_eq]
        apply HasDerivWithinAt.fun_sum
        intro m _
        exact (hφ_d i (hle i) m s hs).mul_const _
      refine hd.congr_deriv ?_
      have haev_hom : IsWeightedHomogeneous (wNat w)
          (aeval (fun j => φ j s) (v s i)) (w i : ℕ) :=
        aeval_isWeightedHomogeneous w (fun j => φ j s) (fun j => hφ_hom j (hle j) s) (hv_hom s i)
      have heval_eq : eval (fun j => y j s) (v s i) = eval x (aeval (fun j => φ j s) (v s i)) := by
        have h1 : (eval x).comp (aeval (fun j => φ j s)).toRingHom =
            (eval (fun j => y j s) : MvPolynomial ι ℂ →+* ℂ) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro j; simp [y]
        exact (RingHom.congr_fun h1 (v s i)).symm
      rw [show y' i s = eval (fun j => y j s) (v s i) from rfl, heval_eq]
      conv_rhs => rw [← sum_wMonomials_eq w haev_hom]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [eval_monomial]
    let F : ℝ → ℂ := fun s => (1 - γ s) * eval (fun i => y i s) f + γ s * eval (fun i => y i s) g
    have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F 0 (Set.Icc 0 1) s := by
      intro s hs
      have hf_d := eval_hasDerivWithinAt y y' s (Set.Icc 0 1) (fun i => hy_deriv i s hs) f
      have hg_d := eval_hasDerivWithinAt y y' s (Set.Icc 0 1) (fun i => hy_deriv i s hs) g
      have hγ_d := (hγ_deriv s).hasDerivWithinAt (s := Set.Icc 0 1)
      have h1 : HasDerivWithinAt (fun t => 1 - γ t) (-γ' s) (Set.Icc 0 1) s :=
        ((hasDerivWithinAt_const s (Set.Icc 0 1) (1 : ℂ)).fun_sub hγ_d).congr_deriv (by ring)
      refine ((h1.fun_mul hf_d).fun_add (hγ_d.fun_mul hg_d)).congr_deriv ?_
      have hξs := congr_arg (eval (fun j => y j s)) (hξ_eq s hs)
      simp only [map_sum, map_mul, map_add, pderiv_C_mul, eval_C] at hξs
      rw [map_sub] at hξs
      have hv_eval : ∀ i, y' i s = -(γ' s) * eval (fun j => y j s) (ξ s i) := fun i => by
        dsimp only [y', v]
        rw [map_mul, eval_C]
      simp_rw [hv_eval]
      have hsum_eq :
          (1 - γ s) * (∑ i : ι, eval (fun j => y j s) (pderiv i f) *
            (-(γ' s) * eval (fun j => y j s) (ξ s i))) +
          γ s * (∑ i : ι, eval (fun j => y j s) (pderiv i g) *
            (-(γ' s) * eval (fun j => y j s) (ξ s i))) =
          -(γ' s) * (eval (fun j => y j s) g - eval (fun j => y j s) f) := by
        rw [← hξs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      linear_combination hsum_eq
    have hF10 := eq_const_of_hasDerivWithinAt_zero hF_deriv (Set.right_mem_Icc.mpr zero_le_one)
    have hF0 : F 0 = eval x f := by
      have hγ0 : γ 0 = 0 := by simp [γ]
      simp only [F, hγ0, sub_zero, one_mul, zero_mul, add_zero]
      rw [show (fun i => y i 0) = x from funext fun i => by simp [y, hφ_0 i (hle i)]]
    have hF1 : F 1 = eval x (Φ g) := by
      have hγ1 : γ 1 = 1 := by simp [γ]
      simp only [F, hγ1, sub_self, zero_mul, zero_add, one_mul]
      have h1 : (eval x).comp Φ.toRingHom = (eval (fun i => y i 1) : MvPolynomial ι ℂ →+* ℂ) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change eval x (Φ (C c)) = eval (fun i => y i 1) (C c)
          rw [← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq, eval_C, eval_C]
        · intro i; simp [y, hΦ_X i]
      exact (RingHom.congr_fun h1 g).symm
    rw [hF1, hF0] at hF10
    exact hF10
  exact ⟨Φ.symm, isWGraded_symm hΦ_gr, by rw [← hΦg, Φ.symm_apply_apply]⟩

/-! Section 5: Global Polynomial Weighted Splitting Lemma and Weighted Jacobian Ring Corollary -/

def SupportedOn {ι : Type*} (S : Finset ι) (p : MvPolynomial ι ℂ) : Prop :=
  ∀ m ∈ p.support, ∀ i : ι, m i ≠ 0 → i ∈ S

def NoLinearTerms {ι : Type*} (p : MvPolynomial ι ℂ) : Prop :=
  ∀ m ∈ p.support, 2 ≤ m.sum fun _ e => e

def NoDegLeTwo {ι : Type*} (p : MvPolynomial ι ℂ) : Prop :=
  ∀ m ∈ p.support, 3 ≤ m.sum fun _ e => e

lemma supportedOn_zero {ι : Type*} (S : Finset ι) : SupportedOn S (0 : MvPolynomial ι ℂ) := by
  intro m hm; simp at hm

lemma supportedOn_C {ι : Type*} (S : Finset ι) (c : ℂ) : SupportedOn S (C c : MvPolynomial ι ℂ) := by
  classical
  intro m hm i hi
  have hm0 : m = 0 := by
    by_contra hne
    exact mem_support_iff.mp hm (by rw [coeff_C, if_neg (Ne.symm hne)])
  subst hm0; simp at hi

lemma supportedOn_X {ι : Type*} {S : Finset ι} {i : ι} (hi : i ∈ S) :
    SupportedOn S (X i : MvPolynomial ι ℂ) := by
  intro m hm k hk
  classical
  have hm1 : m = Finsupp.single i 1 := by
    by_contra hne
    exact mem_support_iff.mp hm (by rw [coeff_X, if_neg (Ne.symm hne)])
  subst hm1
  have hki : k = i := by
    by_contra hne; exact hk (Finsupp.single_eq_of_ne hne)
  rwa [hki]

lemma supportedOn_add {ι : Type*} {S : Finset ι} {p q : MvPolynomial ι ℂ}
    (hp : SupportedOn S p) (hq : SupportedOn S q) : SupportedOn S (p + q) := by
  classical
  intro m hm i hi
  rcases Finset.mem_union.mp (support_add hm) with h | h
  · exact hp m h i hi
  · exact hq m h i hi

lemma supportedOn_neg {ι : Type*} {S : Finset ι} {p : MvPolynomial ι ℂ}
    (hp : SupportedOn S p) : SupportedOn S (-p) := by
  intro m hm i hi
  rw [support_neg] at hm
  exact hp m hm i hi

lemma supportedOn_sub {ι : Type*} {S : Finset ι} {p q : MvPolynomial ι ℂ}
    (hp : SupportedOn S p) (hq : SupportedOn S q) : SupportedOn S (p - q) := by
  rw [sub_eq_add_neg]; exact supportedOn_add hp (supportedOn_neg hq)

lemma supportedOn_mul {ι : Type*} [DecidableEq ι] {S : Finset ι} {p q : MvPolynomial ι ℂ}
    (hp : SupportedOn S p) (hq : SupportedOn S q) : SupportedOn S (p * q) := by
  intro m hm i hi
  have hc : coeff m (p * q) ≠ 0 := mem_support_iff.mp hm
  rw [coeff_mul] at hc
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [HasAntidiagonal.mem_antidiagonal] at hab
  change a + b = m at hab
  have ha : a ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hb : b ∈ q.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
  rw [← hab, Finsupp.add_apply] at hi
  by_cases hai : a i = 0
  · exact hq b hb i (by omega)
  · exact hp a ha i hai

lemma supportedOn_pow {ι : Type*} [DecidableEq ι] {S : Finset ι} {p : MvPolynomial ι ℂ}
    (hp : SupportedOn S p) (n : ℕ) : SupportedOn S (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact supportedOn_C S 1
  | succ n ih => rw [pow_succ]; exact supportedOn_mul ih hp

lemma supportedOn_sum {ι κ : Type*} {S : Finset ι} (t : Finset κ) (g : κ → MvPolynomial ι ℂ)
    (hg : ∀ x ∈ t, SupportedOn S (g x)) : SupportedOn S (∑ x ∈ t, g x) := by
  classical
  induction t using Finset.induction with
  | empty => simp [supportedOn_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact supportedOn_add (hg a (Finset.mem_insert_self _ _))
      (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

lemma supportedOn_aeval {ι : Type*} [DecidableEq ι] {S : Finset ι}
    {φ : ι → MvPolynomial ι ℂ} (hφ : ∀ i ∈ S, SupportedOn S (φ i))
    {p : MvPolynomial ι ℂ} (hp : SupportedOn S p) : SupportedOn S (aeval φ p) := by
  rw [p.as_sum, map_sum]
  apply supportedOn_sum
  intro m hm
  rw [aeval_monomial, algebraMap_eq]
  apply supportedOn_mul (supportedOn_C S _)
  rw [Finsupp.prod]
  have hprod : ∀ t : Finset ι, (∀ k ∈ t, k ∈ S) →
      SupportedOn S (∏ k ∈ t, φ k ^ m k) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro _
      rw [Finset.prod_empty, ← map_one C]
      exact supportedOn_C S 1
    | insert a t ha ih =>
      intro ht
      rw [Finset.prod_insert ha]
      exact supportedOn_mul (supportedOn_pow (hφ a (ht a (Finset.mem_insert_self _ _))) _)
        (ih fun k hk => ht k (Finset.mem_insert_of_mem hk))
  exact hprod m.support (fun k hk => hp m hm k (Finsupp.mem_support_iff.mp hk))

lemma supportedOn_mono {ι : Type*} {S T : Finset ι} (hST : S ⊆ T) {p : MvPolynomial ι ℂ}
    (hp : SupportedOn S p) : SupportedOn T p :=
  fun m hm i hi => hST (hp m hm i hi)

lemma elemGradEquiv {ι : Type*} [DecidableEq ι] (w : ι → ℕ+) (i : ι)
    (c : ℂ) (hc : c ≠ 0) (H : MvPolynomial ι ℂ)
    (hH_hom : IsWeightedHomogeneous (wNat w) H (w i : ℕ))
    (hH_no : ∀ m ∈ H.support, m i = 0) :
    ∃ Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ,
      IsWGraded w Φ ∧
      Φ (X i) = C c * X i + H ∧
      (∀ k ≠ i, Φ (X k) = X k) ∧
      Φ.symm (X i) = C c⁻¹ * (X i - H) ∧
      (∀ k ≠ i, Φ.symm (X k) = X k) := by
  let φ : ι → MvPolynomial ι ℂ := fun k => if k = i then C c * X i + H else X k
  let ψ : ι → MvPolynomial ι ℂ := fun k => if k = i then C c⁻¹ * (X i - H) else X k
  have hφH : aeval φ H = H := by
    calc aeval φ H = aeval X H := aeval_eq_of_support_subset φ X H (fun m hm k hmk => by
          have hki : k ≠ i := fun h => hmk (h ▸ hH_no m hm)
          exact if_neg hki)
      _ = H := by rw [aeval_X_left, AlgHom.id_apply]
  have hψH : aeval ψ H = H := by
    calc aeval ψ H = aeval X H := aeval_eq_of_support_subset ψ X H (fun m hm k hmk => by
          have hki : k ≠ i := fun h => hmk (h ▸ hH_no m hm)
          exact if_neg hki)
      _ = H := by rw [aeval_X_left, AlgHom.id_apply]
  let Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ :=
    AlgEquiv.ofAlgHom (aeval φ) (aeval ψ)
      (MvPolynomial.algHom_ext fun k => by
        rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
        by_cases hki : k = i
        · subst hki
          simp only [ψ, ↓reduceIte, map_mul, aeval_C, algebraMap_eq, map_sub, aeval_X, φ, hφH]
          rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
        · simp [ψ, φ, hki])
      (MvPolynomial.algHom_ext fun k => by
        rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
        by_cases hki : k = i
        · subst hki
          simp only [φ, ↓reduceIte, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, ψ, hψH]
          rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul, sub_add_cancel]
        · simp [φ, ψ, hki])
  have hΦ_gr : IsWGraded w Φ := by
    apply isWGraded_of_X_and_symm
    · intro k
      change IsWeightedHomogeneous (wNat w) (aeval φ (X k)) (w k : ℕ)
      rw [aeval_X]
      by_cases hki : k = i
      · subst hki; simp only [φ, ↓reduceIte]
        exact ((isWeightedHomogeneous_X ℂ (wNat w) k).C_mul c).add hH_hom
      · simp only [φ, hki, ↓reduceIte]; exact isWeightedHomogeneous_X ℂ (wNat w) k
    · intro k
      change IsWeightedHomogeneous (wNat w) (aeval ψ (X k)) (w k : ℕ)
      rw [aeval_X]
      by_cases hki : k = i
      · subst hki; simp only [ψ, ↓reduceIte]
        exact ((isWeightedHomogeneous_X ℂ (wNat w) k).sub hH_hom).C_mul c⁻¹
      · simp only [ψ, hki, ↓reduceIte]; exact isWeightedHomogeneous_X ℂ (wNat w) k
  refine ⟨Φ, hΦ_gr, ?_, ?_, ?_, ?_⟩
  · change aeval φ (X i) = _; simp [φ]
  · intro k hki; change aeval φ (X k) = _; simp [φ, hki]
  · change aeval ψ (X i) = _; simp [ψ]
  · intro k hki; change aeval ψ (X k) = _; simp [ψ, hki]

lemma noLinearTerms_iff_one_notMem_jacIdeal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) {d : ℕ+} {f : MvPolynomial ι ℂ}
    (hf : IsWeightedHomogeneous (wNat w) f (d : ℕ)) :
    NoLinearTerms f ↔ (1 : MvPolynomial ι ℂ) ∉ jacIdeal f := by
  constructor
  · intro hnl h1
    have hconst0 : ∀ p ∈ jacIdeal f, constantCoeff p = 0 := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨i, rfl⟩
        rw [constantCoeff_eq, coeff_pderiv]
        have h0 : coeff (Finsupp.single i 1) f = 0 := by
          by_contra hne
          have h2 := hnl (Finsupp.single i 1) (mem_support_iff.mpr hne)
          simp at h2
        simp [h0]
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
    have := hconst0 1 h1
    simp at this
  · intro h1 m hm
    by_contra hlt
    push Not at hlt
    have hwm : Finsupp.weight (wNat w) m = (d : ℕ) := hf (mem_support_iff.mp hm)
    by_cases hm0 : m = 0
    · subst hm0; simp at hwm; exact d.ne_zero hwm.symm
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
      have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      have hsum_ge : m i ≤ m.sum (fun _ e => e) :=
        Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hi
      have hmi1 : m i = 1 := by omega
      have hm_single : m = Finsupp.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; rw [Finsupp.single_eq_same]; exact hmi1
        · rw [Finsupp.single_eq_of_ne hji]
          by_contra hmj
          have hpair : ({i, j} : Finset ι) ⊆ m.support := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hi
            · exact Finsupp.mem_support_iff.mpr hmj
          have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m x)
            hpair (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair (Ne.symm hji)] at h2
          have : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
          rw [Finsupp.sum] at hlt
          omega
      subst hm_single
      have hwi : (w i : ℕ) = (d : ℕ) := by
        simpa [Finsupp.weight_apply, wNat] using hwm
      have hpd_hom : IsWeightedHomogeneous (wNat w) (pderiv i f) 0 :=
        hf.pderiv (i := i) (n' := 0) (by rw [zero_add]; exact hwi)
      have hpd_eq : pderiv i f = C (coeff (Finsupp.single i 1) f) := by
        ext n
        by_cases hn : n = 0
        · subst hn
          rw [coeff_pderiv, zero_add, coeff_C, if_pos rfl]
          simp
        · rw [coeff_C, if_neg (Ne.symm hn)]
          apply hpd_hom.coeff_eq_zero
          intro hw0
          apply hn
          ext k
          have hle : n k * (w k : ℕ) ≤ Finsupp.weight (wNat w) n := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
            have := Finset.single_le_sum (f := fun x => n x • wNat w x)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            simpa [smul_eq_mul] using this
          have h0 : n k * (w k : ℕ) = 0 := by omega
          exact (Nat.mul_eq_zero.mp h0).resolve_right (w k).ne_zero
      have hcne : coeff (Finsupp.single i 1) f ≠ 0 := mem_support_iff.mp hm
      have hmem : C (coeff (Finsupp.single i 1) f) ∈ jacIdeal f := by
        rw [← hpd_eq]; exact Ideal.subset_span ⟨i, rfl⟩
      have h1mem := Ideal.mul_mem_left (jacIdeal f) (C (coeff (Finsupp.single i 1) f)⁻¹) hmem
      rw [← map_mul, inv_mul_cancel₀ hcne, map_one] at h1mem
      exact h1 h1mem

lemma linear_term_case {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) {d : ℕ+} {f : MvPolynomial ι ℂ}
    (hf : IsWeightedHomogeneous (wNat w) f (d : ℕ))
    (h1 : (1 : MvPolynomial ι ℂ) ∈ jacIdeal f) :
    ∃ i : ι, (w i : ℕ) = (d : ℕ) ∧
      ∃ Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ, IsWGraded w Φ ∧ Φ f = X i := by
  have hnotnl : ¬ NoLinearTerms f := by
    rw [noLinearTerms_iff_one_notMem_jacIdeal w hf]; exact not_not.mpr h1
  unfold NoLinearTerms at hnotnl
  push Not at hnotnl
  obtain ⟨m, hm, hmlt⟩ := hnotnl
  have hwm : Finsupp.weight (wNat w) m = (d : ℕ) := hf (mem_support_iff.mp hm)
  have hm_ne : m ≠ 0 := by intro h0; subst h0; simp at hwm; exact d.ne_zero hwm.symm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hsum_ge : m i ≤ m.sum (fun _ e => e) :=
    Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hi
  have hmi1 : m i = 1 := by omega
  have hm_single : m = Finsupp.single i 1 := by
    ext j
    by_cases hji : j = i
    · subst hji; rw [Finsupp.single_eq_same]; exact hmi1
    · rw [Finsupp.single_eq_of_ne hji]
      by_contra hmj
      have hpair : ({i, j} : Finset ι) ⊆ m.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hi
        · exact Finsupp.mem_support_iff.mpr hmj
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m x)
        hpair (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hji)] at h2
      have : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
      rw [Finsupp.sum] at hmlt
      omega
  subst hm_single
  have hwi : (w i : ℕ) = (d : ℕ) := by simpa [Finsupp.weight_apply, wNat] using hwm
  let c : ℂ := coeff (Finsupp.single i 1) f
  have hc : c ≠ 0 := mem_support_iff.mp hm
  let H : MvPolynomial ι ℂ := f - C c * X i
  have hH_hom : IsWeightedHomogeneous (wNat w) H (w i : ℕ) :=
    (hwi ▸ hf).sub ((isWeightedHomogeneous_X ℂ (wNat w) i).C_mul c)
  have hH_no : ∀ n ∈ H.support, n i = 0 := by
    intro n hn
    have hwn : Finsupp.weight (wNat w) n = (w i : ℕ) := hH_hom (mem_support_iff.mp hn)
    by_contra hni
    have hni1 : 1 ≤ n i := Nat.one_le_iff_ne_zero.mpr hni
    have hn_eq : n = Finsupp.single i 1 := by
      rcases weight_eq_block_cases w hwn with ⟨j, hwj, rfl⟩ | hlow
      · have hji : j = i := by
          by_contra hne; exact hni (Finsupp.single_eq_of_ne (Ne.symm hne))
        rw [hji]
      · exfalso; have := hlow i hni; omega
    subst hn_eq
    have hc0 : coeff (Finsupp.single i 1) H = 0 := by
      simp [H, c, coeff_X]
    exact mem_support_iff.mp hn hc0
  obtain ⟨Φ, hΦ_gr, hΦ_i, _, _, _⟩ := elemGradEquiv w i c hc H hH_hom hH_no
  have hΦf : Φ (X i) = f := by rw [hΦ_i]; simp [H]
  exact ⟨i, hwi, Φ.symm, isWGraded_symm hΦ_gr, by rw [← hΦf, Φ.symm_apply_apply]⟩

lemma noLinearTerms_algEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) {d : ℕ+} {f : MvPolynomial ι ℂ}
    (hf : IsWeightedHomogeneous (wNat w) f (d : ℕ))
    {Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ} (hΦ : IsWGraded w Φ)
    (hnl : NoLinearTerms f) : NoLinearTerms (Φ f) := by
  have hΦf : IsWeightedHomogeneous (wNat w) (Φ f) (d : ℕ) := (hΦ (d : ℕ) f).mp hf
  rw [noLinearTerms_iff_one_notMem_jacIdeal w hΦf, jacIdeal_algEquiv]
  intro h1
  have h1' : (1 : MvPolynomial ι ℂ) ∈ jacIdeal f := by
    have hmap := Ideal.mem_map_of_mem Φ.symm.toRingHom h1
    rw [Ideal.map_map] at hmap
    have hid : Φ.symm.toRingHom.comp Φ.toRingHom = RingHom.id _ :=
      RingHom.ext fun x => by simp
    rw [hid, Ideal.map_id, map_one] at hmap
    exact hmap
  exact (noLinearTerms_iff_one_notMem_jacIdeal w hf).mp hnl h1'

lemma exists_pair_of_deg_two {ι : Type*} [DecidableEq ι] {m : ι →₀ ℕ}
    (hm : m.sum (fun _ e => e) = 2) :
    ∃ i j : ι, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hm_ne : m ≠ 0 := by intro h0; subst h0; simp at hm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  let m' := m - Finsupp.single i 1
  have hm_eq : m = Finsupp.single i 1 + m' := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [m', Nat.add_sub_of_le hmi]
    · simp [m', Ne.symm hki]
  have hm'_sum : m'.sum (fun _ e => e) = 1 := by
    have hadd : m.sum (fun _ e => e) =
        (Finsupp.single i 1).sum (fun _ e => e) + m'.sum (fun _ e => e) := by
      conv_lhs => rw [hm_eq]
      exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    simp only [Finsupp.sum_single_index] at hadd
    omega
  have hm'_ne : m' ≠ 0 := by intro h0; rw [h0] at hm'_sum; simp at hm'_sum
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm'_ne
  have hmj : 1 ≤ m' j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  have hmj_le : m' j ≤ m'.sum (fun _ e => e) :=
    Finset.single_le_sum (f := fun x => m' x) (fun _ _ => Nat.zero_le _) hj
  have hmj1 : m' j = 1 := by omega
  have hm'_eq : m' = Finsupp.single j 1 := by
    ext k
    by_cases hkj : k = j
    · subst hkj; rw [Finsupp.single_eq_same]; exact hmj1
    · rw [Finsupp.single_eq_of_ne hkj]
      by_contra hmk
      have hpair : ({j, k} : Finset ι) ⊆ m'.support := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hj
        · exact Finsupp.mem_support_iff.mpr hmk
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => m' x)
        hpair (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hkj)] at h2
      have : 1 ≤ m' k := Nat.one_le_iff_ne_zero.mpr hmk
      rw [Finsupp.sum] at hm'_sum
      omega
  exact ⟨i, j, by rw [hm_eq, hm'_eq]⟩

lemma split_by_var_pos {ι : Type*} [DecidableEq ι] (w : ι → ℕ+) {d : ℕ}
    {S : Finset ι} {p : MvPolynomial ι ℂ} (i : ι)
    (hp_hom : IsWeightedHomogeneous (wNat w) p d)
    (hp_supp : SupportedOn S p) (hwi : (w i : ℕ) ≤ d) :
    ∃ Q R : MvPolynomial ι ℂ,
      IsWeightedHomogeneous (wNat w) Q (d - (w i : ℕ)) ∧
      IsWeightedHomogeneous (wNat w) R d ∧
      SupportedOn S Q ∧
      SupportedOn (S.erase i) R ∧
      p = X i * Q + R := by
  let Q := ∑ m ∈ p.support.filter (fun m => 0 < m i),
    monomial (m - Finsupp.single i 1) (coeff m p)
  let R := ∑ m ∈ p.support.filter (fun m => m i = 0),
    monomial m (coeff m p)
  refine ⟨Q, R, ?_, ?_, ?_, ?_, ?_⟩
  · apply IsWeightedHomogeneous.sum
    intro m hm
    rw [Finset.mem_filter] at hm
    apply isWeightedHomogeneous_monomial
    have hwm := hp_hom (mem_support_iff.mp hm.1)
    have hsub := Finsupp.weight_sub_single_add (w := wNat w) (Nat.pos_iff_ne_zero.mp hm.2)
    simp only [wNat] at hsub
    omega
  · apply IsWeightedHomogeneous.sum
    intro m hm
    rw [Finset.mem_filter] at hm
    exact isWeightedHomogeneous_monomial _ _ _ (hp_hom (mem_support_iff.mp hm.1))
  · apply supportedOn_sum
    intro m hm
    rw [Finset.mem_filter] at hm
    intro n hn k hnk
    have hnm : n = m - Finsupp.single i 1 := by
      by_contra hne
      exact mem_support_iff.mp hn (by rw [coeff_monomial, if_neg (Ne.symm hne)])
    subst hnm
    have hmk : m k ≠ 0 := by
      intro h0
      apply hnk
      simp [h0]
    exact hp_supp m hm.1 k hmk
  · apply supportedOn_sum
    intro m hm
    rw [Finset.mem_filter] at hm
    intro n hn k hnk
    have hnm : n = m := by
      by_contra hne
      exact mem_support_iff.mp hn (by rw [coeff_monomial, if_neg (Ne.symm hne)])
    subst n
    rw [Finset.mem_erase]
    exact ⟨fun hki => hnk (hki ▸ hm.2), hp_supp m hm.1 k hnk⟩
  · conv_lhs => rw [p.as_sum]
    rw [← Finset.sum_filter_add_sum_filter_not p.support (fun m => 0 < m i)]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_filter] at hm
      rw [X, monomial_mul, one_mul]
      have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [Nat.add_sub_of_le hm.2]
        · simp [Ne.symm hki]
      rw [hadd]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext m; simp [Nat.pos_iff_ne_zero]

lemma weighted_splitting_lemma {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (d : ℕ+) :
    ∀ (N : ℕ) (S : Finset ι), S.card = N →
    ∀ f : MvPolynomial ι ℂ,
      IsWeightedHomogeneous (wNat w) f (d : ℕ) →
      SupportedOn S f →
      NoLinearTerms f →
      ∃ (σ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ)
        (Z Ysq : Finset ι) (Ypair : Finset (ι × ι)) (frem : MvPolynomial ι ℂ),
        IsWGraded w σ ∧
        (∀ k ∉ S, σ (X k) = X k) ∧
        Z ⊆ S ∧ Ysq ⊆ S ∧
        (∀ y ∈ Ysq, 2 * (w y : ℕ) = (d : ℕ)) ∧
        (∀ p ∈ Ypair, p.1 ∈ S ∧ p.2 ∈ S ∧ (w p.1 : ℕ) < (w p.2 : ℕ) ∧
          (w p.1 : ℕ) + (w p.2 : ℕ) = (d : ℕ)) ∧
        (∀ i ∈ S, i ∈ Z ∨ i ∈ Ysq ∨ (∃ p ∈ Ypair, p.1 = i) ∨ (∃ p ∈ Ypair, p.2 = i)) ∧
        Disjoint Z Ysq ∧ Disjoint Z (Ypair.image Prod.fst) ∧ Disjoint Z (Ypair.image Prod.snd) ∧
        Disjoint Ysq (Ypair.image Prod.fst) ∧ Disjoint Ysq (Ypair.image Prod.snd) ∧
        Disjoint (Ypair.image Prod.fst) (Ypair.image Prod.snd) ∧
        Set.InjOn Prod.fst (Ypair : Set (ι × ι)) ∧
        Set.InjOn Prod.snd (Ypair : Set (ι × ι)) ∧
        σ f = (∑ y ∈ Ysq, X y ^ 2) + (∑ p ∈ Ypair, X p.1 * X p.2) + frem ∧
        IsWeightedHomogeneous (wNat w) frem (d : ℕ) ∧
        SupportedOn Z frem ∧
        NoDegLeTwo frem := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S hScard f hf hS hnl
    by_cases hdeg3 : NoDegLeTwo f
    · refine ⟨AlgEquiv.refl, S, ∅, ∅, f, isWGraded_refl w, fun _ _ => rfl,
        Finset.Subset.refl S, Finset.empty_subset S, by simp, by simp,
        fun i hi => Or.inl hi, by simp, by simp, by simp, by simp, by simp, by simp,
        by simp, by simp, by simp, hf, hS, hdeg3⟩
    · unfold NoDegLeTwo at hdeg3
      push Not at hdeg3
      obtain ⟨m₀, hm₀, hm₀lt⟩ := hdeg3
      have hm₀_ge2 : 2 ≤ m₀.sum (fun _ e => e) := hnl m₀ hm₀
      have hm₀_eq2 : m₀.sum (fun _ e => e) = 2 := by omega
      obtain ⟨i₀, j₀, hm₀_pair⟩ := exists_pair_of_deg_two hm₀_eq2
      have hi₀S : i₀ ∈ S := hS m₀ hm₀ i₀ (by rw [hm₀_pair]; simp)
      have hj₀S : j₀ ∈ S := hS m₀ hm₀ j₀ (by rw [hm₀_pair]; simp)
      have hwij : (w i₀ : ℕ) + (w j₀ : ℕ) = (d : ℕ) := by
        have hwm := hf (mem_support_iff.mp hm₀)
        rw [hm₀_pair, map_add] at hwm
        simpa [Finsupp.weight_apply, wNat] using hwm
      -- Helper for Case 2a: split off a variable i with 2 * w i = d and coeff (single i 2) ≠ 0
      have hCase2a : ∀ (g : MvPolynomial ι ℂ) (i : ι),
          IsWeightedHomogeneous (wNat w) g (d : ℕ) →
          SupportedOn S g →
          NoLinearTerms g →
          i ∈ S →
          2 * (w i : ℕ) = (d : ℕ) →
          coeff (Finsupp.single i 2) g ≠ 0 →
          ∃ (σ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ)
            (Z Ysq : Finset ι) (Ypair : Finset (ι × ι)) (frem : MvPolynomial ι ℂ),
            IsWGraded w σ ∧
            (∀ k ∉ S, σ (X k) = X k) ∧
            Z ⊆ S ∧ Ysq ⊆ S ∧
            (∀ y ∈ Ysq, 2 * (w y : ℕ) = (d : ℕ)) ∧
            (∀ p ∈ Ypair, p.1 ∈ S ∧ p.2 ∈ S ∧ (w p.1 : ℕ) < (w p.2 : ℕ) ∧
              (w p.1 : ℕ) + (w p.2 : ℕ) = (d : ℕ)) ∧
            (∀ k ∈ S, k ∈ Z ∨ k ∈ Ysq ∨ (∃ p ∈ Ypair, p.1 = k) ∨ (∃ p ∈ Ypair, p.2 = k)) ∧
            Disjoint Z Ysq ∧ Disjoint Z (Ypair.image Prod.fst) ∧ Disjoint Z (Ypair.image Prod.snd) ∧
            Disjoint Ysq (Ypair.image Prod.fst) ∧ Disjoint Ysq (Ypair.image Prod.snd) ∧
            Disjoint (Ypair.image Prod.fst) (Ypair.image Prod.snd) ∧
            Set.InjOn Prod.fst (Ypair : Set (ι × ι)) ∧
            Set.InjOn Prod.snd (Ypair : Set (ι × ι)) ∧
            σ g = (∑ y ∈ Ysq, X y ^ 2) + (∑ p ∈ Ypair, X p.1 * X p.2) + frem ∧
            IsWeightedHomogeneous (wNat w) frem (d : ℕ) ∧
            SupportedOn Z frem ∧
            NoDegLeTwo frem := by
        intro g i hg hgS hgnl hiS h2wi hc
        let c : ℂ := coeff (Finsupp.single i 2) g
        have hmi_le2 : ∀ m ∈ g.support, m i ≤ 2 := by
          intro m hm
          have hwm := hg (mem_support_iff.mp hm)
          have hle : m i * (w i : ℕ) ≤ Finsupp.weight (wNat w) m := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
            have := Finset.single_le_sum (f := fun x => m x • wNat w x)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            simpa [smul_eq_mul] using this
          have := (w i).pos
          nlinarith
        have hmi_eq2 : ∀ m ∈ g.support, m i = 2 → m = Finsupp.single i 2 := by
          intro m hm hm2
          have hwm := hg (mem_support_iff.mp hm)
          ext k
          by_cases hki : k = i
          · subst hki; rw [Finsupp.single_eq_same]; exact hm2
          · rw [Finsupp.single_eq_of_ne hki]
            by_contra hmk
            have hpair : ({i, k} : Finset ι) ⊆ m.support := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finsupp.mem_support_iff.mpr (by omega)
              · exact Finsupp.mem_support_iff.mpr hmk
            have hsum := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun x => m x • wNat w x) hpair (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hki)] at hsum
            have hwsum : ∑ x ∈ m.support, m x • wNat w x = (d : ℕ) := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using hwm
            have : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr hmk
            have : 1 ≤ (w k : ℕ) := (w k).pos
            simp only [smul_eq_mul, wNat] at hsum hwsum
            nlinarith
        let H := ∑ m ∈ g.support.filter (fun m => m i = 1),
          monomial (m - Finsupp.single i 1) (coeff m g)
        let R := ∑ m ∈ g.support.filter (fun m => m i = 0),
          monomial m (coeff m g)
        have hH_hom : IsWeightedHomogeneous (wNat w) H (w i : ℕ) := by
          apply IsWeightedHomogeneous.sum
          intro m hm
          rw [Finset.mem_filter] at hm
          apply isWeightedHomogeneous_monomial
          have hwm := hg (mem_support_iff.mp hm.1)
          have hsub := Finsupp.weight_sub_single_add (w := wNat w) (by omega : m i ≠ 0)
          simp only [wNat] at hsub
          omega
        have hH_supp : SupportedOn (S.erase i) H := by
          apply supportedOn_sum
          intro m hm
          rw [Finset.mem_filter] at hm
          intro n hn k hnk
          have hnm : n = m - Finsupp.single i 1 := by
            by_contra hne
            exact mem_support_iff.mp hn (by rw [coeff_monomial, if_neg (Ne.symm hne)])
          subst hnm
          rw [Finset.mem_erase]
          refine ⟨fun hki => hnk (by subst hki; simp [hm.2]), ?_⟩
          exact hgS m hm.1 k (fun h0 => hnk (by simp [h0]))
        have hR_hom : IsWeightedHomogeneous (wNat w) R (d : ℕ) := by
          apply IsWeightedHomogeneous.sum
          intro m hm
          rw [Finset.mem_filter] at hm
          exact isWeightedHomogeneous_monomial _ _ _ (hg (mem_support_iff.mp hm.1))
        have hR_supp : SupportedOn (S.erase i) R := by
          apply supportedOn_sum
          intro m hm
          rw [Finset.mem_filter] at hm
          intro n hn k hnk
          have hnm : n = m := by
            by_contra hne
            exact mem_support_iff.mp hn (by rw [coeff_monomial, if_neg (Ne.symm hne)])
          subst n
          rw [Finset.mem_erase]
          exact ⟨fun hki => hnk (hki ▸ hm.2), hgS m hm.1 k hnk⟩
        have hg_split : g = C c * X i ^ 2 + X i * H + R := by
          ext m
          rw [coeff_add, coeff_add]
          have hcx2 : coeff m (C c * X i ^ 2) = if m = Finsupp.single i 2 then c else 0 := by
            rw [X_pow_eq_monomial, coeff_C_mul, coeff_monomial]
            by_cases h : Finsupp.single i 2 = m
            · subst h; simp
            · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
          have hxh : coeff m (X i * H) = if m i = 1 then coeff m g else 0 := by
            rw [coeff_X_mul_eq]
            by_cases hm1 : m i = 1
            · rw [if_neg (by omega : m i ≠ 0), if_pos hm1]
              simp only [H, coeff_sum]
              by_cases hmg : m ∈ g.support
              · rw [Finset.sum_eq_single m]
                · simp
                · intro n hn hne
                  rw [Finset.mem_filter] at hn
                  rw [coeff_monomial, if_neg]
                  intro heq
                  apply hne
                  ext k
                  have := congr_arg (fun f : ι →₀ ℕ => f k) heq
                  by_cases hki : k = i
                  · subst hki; omega
                  · simpa [Ne.symm hki] using this
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmg, hm1⟩) h
              · rw [notMem_support_iff.mp hmg]
                apply Finset.sum_eq_zero
                intro n hn
                rw [Finset.mem_filter] at hn
                rw [coeff_monomial, if_neg]
                intro heq
                apply hmg
                have hnm : n = m := by
                  ext k
                  have := congr_arg (fun f : ι →₀ ℕ => f k) heq
                  by_cases hki : k = i
                  · subst hki; omega
                  · simpa [Ne.symm hki] using this
                exact hnm ▸ hn.1
            · rw [if_neg hm1]
              split_ifs with hm0
              · rfl
              · simp only [H, coeff_sum]
                apply Finset.sum_eq_zero
                intro n hn
                rw [Finset.mem_filter] at hn
                rw [coeff_monomial, if_neg]
                intro heq
                have := congr_arg (fun f : ι →₀ ℕ => f i) heq
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hn.2] at this
                omega
          have hr : coeff m R = if m i = 0 then coeff m g else 0 := by
            simp only [R, coeff_sum]
            by_cases hm0 : m i = 0
            · rw [if_pos hm0]
              by_cases hmg : m ∈ g.support
              · rw [Finset.sum_eq_single m]
                · simp
                · intro n _ hne; rw [coeff_monomial, if_neg hne]
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmg, hm0⟩) h
              · rw [notMem_support_iff.mp hmg]
                apply Finset.sum_eq_zero
                intro n hn
                rw [Finset.mem_filter] at hn
                rw [coeff_monomial, if_neg (fun (h : n = m) => hmg (h ▸ hn.1))]
            · rw [if_neg hm0]
              apply Finset.sum_eq_zero
              intro n hn
              rw [Finset.mem_filter] at hn
              rw [coeff_monomial, if_neg (fun (h : n = m) => hm0 (h ▸ hn.2))]
          rw [hcx2, hxh, hr]
          by_cases hmg : m ∈ g.support
          · have hle2 := hmi_le2 m hmg
            have hcases : m i = 0 ∨ m i = 1 ∨ m i = 2 := by omega
            rcases hcases with h0 | h1 | h2
            · have hne2 : m ≠ Finsupp.single i 2 := fun h => by rw [h] at h0; simp at h0
              simp [h0, hne2]
            · have hne2 : m ≠ Finsupp.single i 2 := fun h => by rw [h] at h1; simp at h1
              simp [h1, hne2]
            · have heq2 := hmi_eq2 m hmg h2
              subst heq2; simp [c]
          · have h0 := notMem_support_iff.mp hmg
            have hne2 : m ≠ Finsupp.single i 2 := fun h => hc (h ▸ h0)
            rw [if_neg hne2, h0]; simp
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
        have hα_ne : α ≠ 0 := by intro h0; rw [h0] at hα; simp at hα; exact hc hα.symm
        have hH_no : ∀ m ∈ H.support, m i = 0 := fun m hm => by
          by_contra hne; exact (Finset.mem_erase.mp (hH_supp m hm i hne)).1 rfl
        have hshift_hom : IsWeightedHomogeneous (wNat w) (C (-(2 * c)⁻¹) * H) (w i : ℕ) :=
          hH_hom.C_mul _
        have hshift_no : ∀ m ∈ (C (-(2 * c)⁻¹) * H).support, m i = 0 := fun m hm =>
          hH_no m (by
            have h1 := mem_support_iff.mp hm
            rw [coeff_C_mul] at h1
            exact mem_support_iff.mpr (right_ne_zero_of_mul h1))
        obtain ⟨σ₁, hσ₁_gr, hσ₁_i, hσ₁_ne, _, _⟩ :=
          elemGradEquiv w i α⁻¹ (inv_ne_zero hα_ne) (C (-(2 * c)⁻¹) * H) hshift_hom hshift_no
        have hσ₁_fix_H : σ₁ H = H := by
          have h1 : σ₁.toAlgHom = aeval (fun k => σ₁ (X k)) :=
            MvPolynomial.algHom_ext fun k => by simp
          change σ₁.toAlgHom H = H
          rw [h1]
          calc aeval (fun k => σ₁ (X k)) H = aeval X H :=
                aeval_eq_of_support_subset _ _ H (fun m hm k hmk =>
                  hσ₁_ne k (Finset.mem_erase.mp (hH_supp m hm k hmk)).1)
            _ = H := by rw [aeval_X_left, AlgHom.id_apply]
        have hσ₁_fix_R : σ₁ R = R := by
          have h1 : σ₁.toAlgHom = aeval (fun k => σ₁ (X k)) :=
            MvPolynomial.algHom_ext fun k => by simp
          change σ₁.toAlgHom R = R
          rw [h1]
          calc aeval (fun k => σ₁ (X k)) R = aeval X R :=
                aeval_eq_of_support_subset _ _ R (fun m hm k hmk =>
                  hσ₁_ne k (Finset.mem_erase.mp (hR_supp m hm k hmk)).1)
            _ = R := by rw [aeval_X_left, AlgHom.id_apply]
        let R₁ : MvPolynomial ι ℂ := R - C ((4 * c)⁻¹) * H ^ 2
        have hσ₁_g : σ₁ g = X i ^ 2 + R₁ := by
          rw [hg_split, map_add, map_add, map_mul, map_mul, map_pow, hσ₁_i, hσ₁_fix_H, hσ₁_fix_R]
          have hσ₁C : σ₁ (C c) = C c := by
            rw [← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
          rw [hσ₁C]
          have hring : C c * (C α⁻¹ * X i + C (-(2 * c)⁻¹) * H) ^ 2 +
              (C α⁻¹ * X i + C (-(2 * c)⁻¹) * H) * H + R =
              C (c * (α⁻¹) ^ 2) * X i ^ 2 +
              C (2 * c * α⁻¹ * (-(2 * c)⁻¹) + α⁻¹) * (X i * H) +
              (R + C (c * (-(2 * c)⁻¹) ^ 2 + (-(2 * c)⁻¹)) * H ^ 2) := by
            simp only [map_add, map_mul, map_pow, map_neg, map_ofNat]
            ring
          rw [hring]
          have hc1 : c * (α⁻¹) ^ 2 = 1 := by
            rw [← hα]; field_simp [hα_ne]
          have hc' : c ≠ 0 := hc
          have hc2 : 2 * c * α⁻¹ * (-(2 * c)⁻¹) + α⁻¹ = 0 := by
            have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc'
            rw [show 2 * c * α⁻¹ * -(2 * c)⁻¹ + α⁻¹ = α⁻¹ * (1 - (2 * c) * (2 * c)⁻¹) by ring,
              mul_inv_cancel₀ h2c, sub_self, mul_zero]
          have hc3 : c * (-(2 * c)⁻¹) ^ 2 + (-(2 * c)⁻¹) = -(4 * c)⁻¹ := by
            field_simp [hc']; ring
          rw [hc1, hc2, hc3, map_one, one_mul, map_zero, zero_mul, add_zero, map_neg, neg_mul]
          simp [R₁, sub_eq_add_neg]
        have hR₁_hom : IsWeightedHomogeneous (wNat w) R₁ (d : ℕ) := by
          apply hR_hom.sub
          have hH2 : IsWeightedHomogeneous (wNat w) (H ^ 2) (d : ℕ) := by
            have := hH_hom.pow 2
            simpa [smul_eq_mul, h2wi] using this
          exact hH2.C_mul _
        have hR₁_supp : SupportedOn (S.erase i) R₁ :=
          supportedOn_sub hR_supp (supportedOn_mul (supportedOn_C _ _) (supportedOn_pow hH_supp 2))
        have hR₁_nl : NoLinearTerms R₁ := by
          have hnl1 : NoLinearTerms (σ₁ g) := noLinearTerms_algEquiv w hg hσ₁_gr hgnl
          rw [hσ₁_g] at hnl1
          intro m hm
          apply hnl1 m
          have hmi0 : m i = 0 := by
            by_contra hne
            exact (Finset.mem_erase.mp (hR₁_supp m hm i hne)).1 rfl
          have hne2 : m ≠ Finsupp.single i 2 := fun h => by rw [h] at hmi0; simp at hmi0
          rw [mem_support_iff, coeff_add, X_pow_eq_monomial, coeff_monomial,
            if_neg (Ne.symm hne2), zero_add]
          exact mem_support_iff.mp hm
        have hcard_lt : (S.erase i).card < N := by
          rw [Finset.card_erase_of_mem hiS, hScard]
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hiS⟩
          omega
        obtain ⟨σ₂, Z, Ysq, Ypair, frem, hσ₂_gr, hσ₂_fix, hZS, hYsqS, hYsq_w, hYpair_w, hcov,
          hDZ1, hDZ2, hDZ3, hDY1, hDY2, hDY3, hInj1, hInj2, hσ₂_eq, hfrem_hom, hfrem_supp,
          hfrem_deg⟩ :=
          ih (S.erase i).card hcard_lt (S.erase i) rfl R₁ hR₁_hom hR₁_supp hR₁_nl
        have hi_notZ : i ∉ Z := fun h => (Finset.mem_erase.mp (hZS h)).1 rfl
        have hi_notYsq : i ∉ Ysq := fun h => (Finset.mem_erase.mp (hYsqS h)).1 rfl
        have hi_notP1 : i ∉ Ypair.image Prod.fst := by
          intro h
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_erase.mp (hYpair_w p hp).1).1 rfl
        have hi_notP2 : i ∉ Ypair.image Prod.snd := by
          intro h
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          exact (Finset.mem_erase.mp (hYpair_w p hp).2.1).1 rfl
        refine ⟨σ₁.trans σ₂, Z, insert i Ysq, Ypair, frem, isWGraded_trans hσ₁_gr hσ₂_gr,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDZ2, hDZ3, ?_, ?_, hDY3, hInj1, hInj2, ?_,
          hfrem_hom, hfrem_supp, hfrem_deg⟩
        · intro k hk
          have hki : k ≠ i := fun h => hk (h ▸ hiS)
          have hk' : k ∉ S.erase i := fun h => hk (Finset.mem_of_mem_erase h)
          simp only [AlgEquiv.trans_apply, hσ₁_ne k hki, hσ₂_fix k hk']
        · exact hZS.trans (Finset.erase_subset i S)
        · exact Finset.insert_subset_iff.mpr ⟨hiS, hYsqS.trans (Finset.erase_subset i S)⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact h2wi
          · exact hYsq_w y hy'
        · intro p hp
          have h := hYpair_w p hp
          exact ⟨Finset.mem_of_mem_erase h.1, Finset.mem_of_mem_erase h.2.1, h.2.2⟩
        · intro k hk
          by_cases hki : k = i
          · subst hki; exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
          · rcases hcov k (Finset.mem_erase.mpr ⟨hki, hk⟩) with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        · exact Finset.disjoint_insert_right.mpr ⟨hi_notZ, hDZ1⟩
        · exact Finset.disjoint_insert_left.mpr ⟨hi_notP1, hDY1⟩
        · exact Finset.disjoint_insert_left.mpr ⟨hi_notP2, hDY2⟩
        · simp only [AlgEquiv.trans_apply, hσ₁_g, map_add, map_pow,
            hσ₂_fix i (Finset.notMem_erase i S), hσ₂_eq, Finset.sum_insert hi_notYsq]
          ring
      -- Now split into Case 1 (w i₀ ≠ w j₀) and Case 2 (w i₀ = w j₀)
      by_cases hw_eq : (w i₀ : ℕ) = (w j₀ : ℕ)
      · -- Case 2: w i₀ = w j₀, so 2 * w i₀ = d
        have h2wi : 2 * (w i₀ : ℕ) = (d : ℕ) := by omega
        have h2wj : 2 * (w j₀ : ℕ) = (d : ℕ) := by omega
        by_cases hci : coeff (Finsupp.single i₀ 2) f ≠ 0
        · exact hCase2a f i₀ hf hS hnl hi₀S h2wi hci
        · by_cases hcj : coeff (Finsupp.single j₀ 2) f ≠ 0
          · exact hCase2a f j₀ hf hS hnl hj₀S h2wj hcj
          · -- Subcase 2b: i₀ ≠ j₀ and both squared coeffs are 0
            push Not at hci hcj
            have hij_ne : i₀ ≠ j₀ := by
              intro heq
              subst heq
              have h2s : Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = Finsupp.single i₀ 2 := by
                ext k; by_cases hki : k = i₀ <;> simp [hki]
              rw [hm₀_pair, h2s] at hm₀
              exact mem_support_iff.mp hm₀ hci
            have hXj_hom : IsWeightedHomogeneous (wNat w) (X j₀ : MvPolynomial ι ℂ) (w i₀ : ℕ) := by
              rw [hw_eq]; exact isWeightedHomogeneous_X ℂ (wNat w) j₀
            have hXj_no : ∀ m ∈ (X j₀ : MvPolynomial ι ℂ).support, m i₀ = 0 := by
              intro m hm
              have hms : m = Finsupp.single j₀ 1 := by
                by_contra hne; exact mem_support_iff.mp hm (by rw [coeff_X, if_neg (Ne.symm hne)])
              subst hms; exact Finsupp.single_eq_of_ne hij_ne
            obtain ⟨σ₀, hσ₀_gr, hσ₀_i, hσ₀_ne, _, _⟩ :=
              elemGradEquiv w i₀ 1 one_ne_zero (X j₀) hXj_hom hXj_no
            have hσ₀_f_hom : IsWeightedHomogeneous (wNat w) (σ₀ f) (d : ℕ) :=
              (hσ₀_gr (d : ℕ) f).mp hf
            have hσ₀_f_supp : SupportedOn S (σ₀ f) := by
              have h1 : σ₀.toAlgHom = aeval (fun k => σ₀ (X k)) :=
                MvPolynomial.algHom_ext fun k => by simp
              change SupportedOn S (σ₀.toAlgHom f)
              rw [h1]
              apply supportedOn_aeval _ hS
              intro k hk
              by_cases hki : k = i₀
              · subst hki; rw [hσ₀_i, map_one, one_mul]
                exact supportedOn_add (supportedOn_X hi₀S) (supportedOn_X hj₀S)
              · rw [hσ₀_ne k hki]; exact supportedOn_X hk
            have hσ₀_f_nl : NoLinearTerms (σ₀ f) := noLinearTerms_algEquiv w hf hσ₀_gr hnl
            have hσ₀_coeff_ne : coeff (Finsupp.single j₀ 2) (σ₀ f) ≠ 0 := by
              have hcomp : coeff (Finsupp.single j₀ 2) (σ₀ f) =
                  coeff (Finsupp.single i₀ 1 + Finsupp.single j₀ 1) f := by
                have h1 : σ₀.toAlgHom = aeval (fun k => σ₀ (X k)) :=
                  MvPolynomial.algHom_ext fun k => by simp
                change coeff (Finsupp.single j₀ 2) (σ₀.toAlgHom f) = _
                conv_lhs => rw [h1, f.as_sum, map_sum, coeff_sum]
                have hterm : ∀ m ∈ f.support,
                    coeff (Finsupp.single j₀ 2) (aeval (fun k => σ₀ (X k)) (monomial m (coeff m f))) =
                    if m = Finsupp.single i₀ 1 + Finsupp.single j₀ 1 then coeff m f else 0 := by
                  intro m hm
                  by_cases hm_eq : m = Finsupp.single i₀ 1 + Finsupp.single j₀ 1
                  · subst hm_eq
                    rw [if_pos rfl]
                    have hmon : monomial (Finsupp.single i₀ 1 + Finsupp.single j₀ 1)
                        (coeff (Finsupp.single i₀ 1 + Finsupp.single j₀ 1) f) =
                        C (coeff (Finsupp.single i₀ 1 + Finsupp.single j₀ 1) f) * (X i₀ * X j₀) := by
                      rw [X, X, monomial_mul, one_mul, ← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]
                    rw [hmon, map_mul, map_mul, aeval_C, algebraMap_eq, aeval_X, aeval_X,
                      hσ₀_i, hσ₀_ne j₀ (Ne.symm hij_ne), map_one, one_mul, add_mul,
                      coeff_C_mul, coeff_add]
                    have h1 : coeff (Finsupp.single j₀ 2) (X i₀ * X j₀ : MvPolynomial ι ℂ) = 0 := by
                      rw [X, X, monomial_mul, one_mul, coeff_monomial, if_neg]
                      intro heq
                      have := congr_arg (fun f : ι →₀ ℕ => f i₀) heq
                      simp [Finsupp.single_eq_of_ne hij_ne] at this
                    have h2 : coeff (Finsupp.single j₀ 2) (X j₀ * X j₀ : MvPolynomial ι ℂ) = 1 := by
                      rw [← pow_two, X_pow_eq_monomial, coeff_monomial, if_pos rfl]
                    rw [h1, h2, zero_add, mul_one]
                  · rw [if_neg hm_eq]
                    by_cases hout : ∃ k : ι, k ≠ i₀ ∧ k ≠ j₀ ∧ m k ≠ 0
                    · obtain ⟨k, hki, hkj, hmk⟩ := hout
                      rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
                      have hprod0 : coeff (Finsupp.single j₀ 2)
                          (m.prod fun x e => σ₀ (X x) ^ e) = 0 := by
                        have hmk1 : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr hmk
                        let m' := m - Finsupp.single k 1
                        have hm_dec : m = Finsupp.single k 1 + m' := by
                          ext x; by_cases hxk : x = k
                          · subst hxk; simp [m', Nat.add_sub_of_le hmk1]
                          · simp [m', Ne.symm hxk]
                        rw [hm_dec, Finsupp.prod_add_index' (fun _ => pow_zero _)
                          (fun _ _ _ => pow_add _ _ _),
                          Finsupp.prod_single_index (h := fun x e => σ₀ (X x) ^ e) (pow_zero _),
                          pow_one, hσ₀_ne k hki, coeff_X_mul_eq]
                        rw [if_pos (Finsupp.single_eq_of_ne hkj)]
                      rw [hprod0, mul_zero]
                    · push Not at hout
                      have hwm := hf (mem_support_iff.mp hm)
                      have hsum_ij : m i₀ + m j₀ = 2 := by
                        have hsupp : m.support ⊆ ({i₀, j₀} : Finset ι) := by
                          intro k hk
                          simp only [Finset.mem_insert, Finset.mem_singleton]
                          by_contra hnot
                          push Not at hnot
                          exact (Finsupp.mem_support_iff.mp hk) (hout k hnot.1 hnot.2)
                        have hw : Finsupp.weight (wNat w) m =
                            ∑ k ∈ ({i₀, j₀} : Finset ι), m k • wNat w k := by
                          rw [Finsupp.weight_apply, Finsupp.sum]
                          apply Finset.sum_subset hsupp
                          intro k _ hk
                          rw [Finsupp.notMem_support_iff.mp hk, zero_smul]
                        rw [Finset.sum_pair hij_ne] at hw
                        simp only [smul_eq_mul, wNat, hw_eq] at hw
                        have := (w j₀).pos
                        nlinarith
                      have hcases : (m i₀ = 2 ∧ m j₀ = 0) ∨ (m i₀ = 0 ∧ m j₀ = 2) ∨
                          (m i₀ = 1 ∧ m j₀ = 1) := by omega
                      have hmk0 : ∀ k, k ≠ i₀ → k ≠ j₀ → m k = 0 := fun k h1 h2 => hout k h1 h2
                      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
                      · have hm_is : m = Finsupp.single i₀ 2 := by
                          ext k
                          by_cases h1 : k = i₀
                          · subst h1; simp [ha]
                          · by_cases h2 : k = j₀
                            · subst h2; rw [hb, Finsupp.single_eq_of_ne (Ne.symm hij_ne)]
                            · rw [hmk0 k h1 h2, Finsupp.single_eq_of_ne h1]
                        rw [hm_is, hci, monomial_zero, map_zero, coeff_zero]
                      · have hm_is : m = Finsupp.single j₀ 2 := by
                          ext k
                          by_cases h2 : k = j₀
                          · subst h2; simp [hb]
                          · by_cases h1 : k = i₀
                            · subst h1; rw [ha, Finsupp.single_eq_of_ne hij_ne]
                            · rw [hmk0 k h1 h2, Finsupp.single_eq_of_ne h2]
                        rw [hm_is, hcj, monomial_zero, map_zero, coeff_zero]
                      · exfalso
                        apply hm_eq
                        ext k
                        by_cases h1 : k = i₀
                        · subst h1; simp [ha, Finsupp.single_eq_of_ne hij_ne]
                        · by_cases h2 : k = j₀
                          · subst h2; simp [hb, Finsupp.single_eq_of_ne (Ne.symm hij_ne)]
                          · simp [hmk0 k h1 h2, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
                rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' f.support
                  (Finsupp.single i₀ 1 + Finsupp.single j₀ 1),
                  if_pos (hm₀_pair ▸ hm₀)]
              rw [hcomp]
              exact mem_support_iff.mp (hm₀_pair ▸ hm₀)
            obtain ⟨σ', Z, Ysq, Ypair, frem, hσ'_gr, hσ'_fix, hZS, hYsqS, hYsq_w, hYpair_w, hcov,
              hDZ1, hDZ2, hDZ3, hDY1, hDY2, hDY3, hInj1, hInj2, hσ'_eq, hfrem_hom, hfrem_supp,
              hfrem_deg⟩ :=
              hCase2a (σ₀ f) j₀ hσ₀_f_hom hσ₀_f_supp hσ₀_f_nl hj₀S h2wj hσ₀_coeff_ne
            refine ⟨σ₀.trans σ', Z, Ysq, Ypair, frem, isWGraded_trans hσ₀_gr hσ'_gr, ?_,
              hZS, hYsqS, hYsq_w, hYpair_w, hcov, hDZ1, hDZ2, hDZ3, hDY1, hDY2, hDY3, hInj1, hInj2,
              by simpa [AlgEquiv.trans_apply] using hσ'_eq, hfrem_hom, hfrem_supp, hfrem_deg⟩
            intro k hk
            have hki : k ≠ i₀ := fun h => hk (h ▸ hi₀S)
            simp only [AlgEquiv.trans_apply, hσ₀_ne k hki, hσ'_fix k hk]
      · -- Case 1: w i₀ ≠ w j₀; order so that w u < w v and w u + w v = d
        obtain ⟨u, v, huS, hvS, hwuv_lt, hwuv_sum, hcoeff_uv⟩ :
            ∃ u v : ι, u ∈ S ∧ v ∈ S ∧ (w u : ℕ) < (w v : ℕ) ∧
              (w u : ℕ) + (w v : ℕ) = (d : ℕ) ∧
              coeff (Finsupp.single u 1 + Finsupp.single v 1) f ≠ 0 := by
          rcases lt_or_gt_of_ne hw_eq with hlt | hgt
          · exact ⟨i₀, j₀, hi₀S, hj₀S, hlt, hwij, mem_support_iff.mp (hm₀_pair ▸ hm₀)⟩
          · refine ⟨j₀, i₀, hj₀S, hi₀S, hgt, by omega, ?_⟩
            rw [add_comm]
            exact mem_support_iff.mp (hm₀_pair ▸ hm₀)
        have huv_ne : u ≠ v := fun h => by subst h; omega
        have hmv_le1 : ∀ m ∈ f.support, m v ≤ 1 := by
          intro m hm
          have hwm := hf (mem_support_iff.mp hm)
          have hle : m v * (w v : ℕ) ≤ Finsupp.weight (wNat w) m := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
            have := Finset.single_le_sum (f := fun x => m x • wNat w x)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            simpa [smul_eq_mul] using this
          nlinarith
        obtain ⟨H, R, hH_hom, hR_hom, hH_suppS, hR_supp, hf_split⟩ :=
          split_by_var_pos w v hf hS (by omega : (w v : ℕ) ≤ (d : ℕ))
        have hH_deg : (d : ℕ) - (w v : ℕ) = (w u : ℕ) := by omega
        rw [hH_deg] at hH_hom
        have hH_no_v : ∀ m ∈ H.support, m v = 0 := by
          intro m hm
          have hwm := hH_hom (mem_support_iff.mp hm)
          by_contra hmv
          have hle : m v * (w v : ℕ) ≤ Finsupp.weight (wNat w) m := by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
            have := Finset.single_le_sum (f := fun x => m x • wNat w x)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
            simpa [smul_eq_mul] using this
          have : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr hmv
          nlinarith
        have hH_supp : SupportedOn (S.erase v) H := fun m hm k hmk =>
          Finset.mem_erase.mpr ⟨fun hkv => hmk (hkv ▸ hH_no_v m hm), hH_suppS m hm k hmk⟩
        have hcH : coeff (Finsupp.single u 1) H ≠ 0 := by
          have h1 := congr_arg (coeff (Finsupp.single u 1 + Finsupp.single v 1)) hf_split
          rw [coeff_add, coeff_X_mul_eq] at h1
          have hmv : ((Finsupp.single u 1 + Finsupp.single v 1 : ι →₀ ℕ) v) = 1 := by
            simp [Finsupp.add_apply, Finsupp.single_eq_of_ne huv_ne.symm]
          have hsub : Finsupp.single u 1 + Finsupp.single v 1 - Finsupp.single v 1 =
              Finsupp.single u 1 := by
            ext k; by_cases hkv : k = v
            · subst hkv; simp [Finsupp.single_eq_of_ne huv_ne.symm]
            · simp
          have hR0 : coeff (Finsupp.single u 1 + Finsupp.single v 1) R = 0 := by
            by_contra hne
            have hvmem := hR_supp _ (mem_support_iff.mpr hne) v (by omega)
            exact (Finset.mem_erase.mp hvmem).1 rfl
          rw [if_neg (by omega), hsub, hR0, add_zero] at h1
          rwa [← h1]
        let c : ℂ := coeff (Finsupp.single u 1) H
        let H₀ : MvPolynomial ι ℂ := H - C c * X u
        have hH₀_hom : IsWeightedHomogeneous (wNat w) H₀ (w u : ℕ) :=
          hH_hom.sub ((isWeightedHomogeneous_X ℂ (wNat w) u).C_mul c)
        have hH₀_no_u : ∀ m ∈ H₀.support, m u = 0 := by
          intro m hm
          have hwm := hH₀_hom (mem_support_iff.mp hm)
          by_contra hmu
          rcases weight_eq_block_cases w hwm with ⟨k, hwk, rfl⟩ | hlow
          · have hku : k = u := by
              by_contra hne; exact hmu (Finsupp.single_eq_of_ne (Ne.symm hne))
            subst hku
            exact mem_support_iff.mp hm (by simp [H₀, c, coeff_X])
          · have := hlow u hmu; omega
        have hH₀_supp : SupportedOn (S.erase v) H₀ :=
          supportedOn_sub hH_supp (supportedOn_mul (supportedOn_C _ _)
            (supportedOn_X (Finset.mem_erase.mpr ⟨huv_ne, huS⟩)))
        -- Shear 1: σ₁ sends X u ↦ C c⁻¹ * (X u - H₀), so σ₁ H = X u
        have hH₀_scaled_hom : IsWeightedHomogeneous (wNat w) (C (-c⁻¹) * H₀) (w u : ℕ) :=
          hH₀_hom.C_mul _
        have hH₀_scaled_no : ∀ m ∈ (C (-c⁻¹) * H₀).support, m u = 0 := fun m hm =>
          hH₀_no_u m (mem_support_iff.mpr (right_ne_zero_of_mul (by
            have := mem_support_iff.mp hm; rwa [coeff_C_mul] at this)))
        obtain ⟨σ₁, hσ₁_gr, hσ₁_u, hσ₁_ne, _, _⟩ :=
          elemGradEquiv w u c⁻¹ (inv_ne_zero hcH) (C (-c⁻¹) * H₀) hH₀_scaled_hom hH₀_scaled_no
        have hσ₁_fix_H₀ : σ₁ H₀ = H₀ := by
          have h1 : σ₁.toAlgHom = aeval (fun k => σ₁ (X k)) :=
            MvPolynomial.algHom_ext fun k => by simp
          change σ₁.toAlgHom H₀ = H₀
          rw [h1]
          calc aeval (fun k => σ₁ (X k)) H₀ = aeval X H₀ :=
                aeval_eq_of_support_subset _ _ H₀ (fun m hm k hmk =>
                  hσ₁_ne k (fun hku => hmk (hku ▸ hH₀_no_u m hm)))
            _ = H₀ := by rw [aeval_X_left, AlgHom.id_apply]
        have hσ₁_H : σ₁ H = X u := by
          have hH_eq : H = C c * X u + H₀ := by simp [H₀]
          rw [hH_eq, map_add, map_mul, hσ₁_u, hσ₁_fix_H₀]
          have hσ₁C : σ₁ (C c) = C c := by
            rw [← algebraMap_eq, AlgEquiv.commutes, algebraMap_eq]
          rw [hσ₁C, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcH, map_one, one_mul,
            ← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hcH, map_neg, map_one, neg_one_mul]
          ring
        have hσ₁_R_hom : IsWeightedHomogeneous (wNat w) (σ₁ R) (d : ℕ) :=
          (hσ₁_gr (d : ℕ) R).mp hR_hom
        have hσ₁_R_supp : SupportedOn (S.erase v) (σ₁ R) := by
          have h1 : σ₁.toAlgHom = aeval (fun k => σ₁ (X k)) :=
            MvPolynomial.algHom_ext fun k => by simp
          change SupportedOn (S.erase v) (σ₁.toAlgHom R)
          rw [h1]
          apply supportedOn_aeval _ hR_supp
          intro k hk
          by_cases hku : k = u
          · subst hku; rw [hσ₁_u]
            exact supportedOn_add (supportedOn_mul (supportedOn_C _ _) (supportedOn_X hk))
              (supportedOn_mul (supportedOn_C _ _) hH₀_supp)
          · rw [hσ₁_ne k hku]; exact supportedOn_X hk
        obtain ⟨Q, R₁, hQ_hom, hR₁_hom, hQ_supp, hR₁_supp, hσ₁R_split⟩ :=
          split_by_var_pos w u hσ₁_R_hom hσ₁_R_supp (by omega : (w u : ℕ) ≤ (d : ℕ))
        have hQ_deg : (d : ℕ) - (w u : ℕ) = (w v : ℕ) := by omega
        rw [hQ_deg] at hQ_hom
        have hQ_no_v : ∀ m ∈ Q.support, m v = 0 := fun m hm => by
          by_contra hne; exact (Finset.mem_erase.mp (hQ_supp m hm v hne)).1 rfl
        have hnegQ_hom : IsWeightedHomogeneous (wNat w) (-Q) (w v : ℕ) := hQ_hom.neg
        have hnegQ_no : ∀ m ∈ (-Q).support, m v = 0 := fun m hm =>
          hQ_no_v m (by rwa [support_neg] at hm)
        -- Shear 2: σ₂ sends X v ↦ X v - Q
        obtain ⟨σ₂, hσ₂_gr, hσ₂_v, hσ₂_ne, _, _⟩ :=
          elemGradEquiv w v 1 one_ne_zero (-Q) hnegQ_hom hnegQ_no
        have hσ₂_fix_Q : σ₂ Q = Q := by
          have h1 : σ₂.toAlgHom = aeval (fun k => σ₂ (X k)) :=
            MvPolynomial.algHom_ext fun k => by simp
          change σ₂.toAlgHom Q = Q
          rw [h1]
          calc aeval (fun k => σ₂ (X k)) Q = aeval X Q :=
                aeval_eq_of_support_subset _ _ Q (fun m hm k hmk =>
                  hσ₂_ne k (fun hkv => hmk (hkv ▸ hQ_no_v m hm)))
            _ = Q := by rw [aeval_X_left, AlgHom.id_apply]
        have hσ₂_fix_R₁ : σ₂ R₁ = R₁ := by
          have h1 : σ₂.toAlgHom = aeval (fun k => σ₂ (X k)) :=
            MvPolynomial.algHom_ext fun k => by simp
          change σ₂.toAlgHom R₁ = R₁
          rw [h1]
          calc aeval (fun k => σ₂ (X k)) R₁ = aeval X R₁ :=
                aeval_eq_of_support_subset _ _ R₁ (fun m hm k hmk =>
                  hσ₂_ne k (fun hkv => by
                    have := Finset.mem_erase.mp (Finset.mem_of_mem_erase (hR₁_supp m hm k hmk))
                    exact this.1 hkv))
            _ = R₁ := by rw [aeval_X_left, AlgHom.id_apply]
        have hσ₁₂_f : (σ₁.trans σ₂) f = X u * X v + R₁ := by
          simp only [AlgEquiv.trans_apply]
          rw [hf_split, map_add, map_mul, hσ₁_ne v (Ne.symm huv_ne), hσ₁_H, hσ₁R_split,
            map_add, map_add, map_mul, map_mul, hσ₂_v, hσ₂_ne u huv_ne, hσ₂_fix_Q, hσ₂_fix_R₁,
            map_one, one_mul]
          ring
        have hR₁_nl : NoLinearTerms R₁ := by
          have hnl12 : NoLinearTerms ((σ₁.trans σ₂) f) :=
            noLinearTerms_algEquiv w hf (isWGraded_trans hσ₁_gr hσ₂_gr) hnl
          rw [hσ₁₂_f] at hnl12
          intro m hm
          apply hnl12 m
          have hmu0 : m u = 0 := by
            by_contra hne
            exact (Finset.mem_erase.mp (hR₁_supp m hm u hne)).1 rfl
          have hne_uv : m ≠ Finsupp.single u 1 + Finsupp.single v 1 := fun h => by
            rw [h] at hmu0; simp at hmu0
          rw [mem_support_iff, coeff_add, X, X, monomial_mul, one_mul, coeff_monomial,
            if_neg (Ne.symm hne_uv), zero_add]
          exact mem_support_iff.mp hm
        let S' : Finset ι := (S.erase v).erase u
        have hu_mem_ev : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv_ne, huS⟩
        have hcard_lt : S'.card < N := by
          rw [Finset.card_erase_of_mem hu_mem_ev, Finset.card_erase_of_mem hvS, hScard]
          have hpos : 2 ≤ S.card := by
            have hsub : ({u, v} : Finset ι) ⊆ S := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub
            rwa [Finset.card_pair huv_ne] at this
          omega
        obtain ⟨σ₃, Z, Ysq, Ypair, frem, hσ₃_gr, hσ₃_fix, hZS, hYsqS, hYsq_w, hYpair_w, hcov,
          hDZ1, hDZ2, hDZ3, hDY1, hDY2, hDY3, hInj1, hInj2, hσ₃_eq, hfrem_hom, hfrem_supp,
          hfrem_deg⟩ :=
          ih S'.card hcard_lt S' rfl R₁ hR₁_hom hR₁_supp hR₁_nl
        have hu_notS' : u ∉ S' := Finset.notMem_erase u _
        have hv_notS' : v ∉ S' := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        have hS'_sub : S' ⊆ S := (Finset.erase_subset u _).trans (Finset.erase_subset v S)
        have huv_notYpair : (u, v) ∉ Ypair := fun h => hu_notS' (hYpair_w (u, v) h).1
        have hu_notP1 : u ∉ Ypair.image Prod.fst := by
          intro h; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          exact hu_notS' (hYpair_w p hp).1
        have hv_notP2 : v ∉ Ypair.image Prod.snd := by
          intro h; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          exact hv_notS' (hYpair_w p hp).2.1
        have hu_notP2 : u ∉ Ypair.image Prod.snd := by
          intro h; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          exact hu_notS' (hYpair_w p hp).2.1
        have hv_notP1 : v ∉ Ypair.image Prod.fst := by
          intro h; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          exact hv_notS' (hYpair_w p hp).1
        refine ⟨(σ₁.trans σ₂).trans σ₃, Z, Ysq, insert (u, v) Ypair, frem,
          isWGraded_trans (isWGraded_trans hσ₁_gr hσ₂_gr) hσ₃_gr, ?_, ?_, ?_, hYsq_w, ?_, ?_,
          hDZ1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfrem_hom, hfrem_supp, hfrem_deg⟩
        · intro k hk
          have hku : k ≠ u := fun h => hk (h ▸ huS)
          have hkv : k ≠ v := fun h => hk (h ▸ hvS)
          have hk' : k ∉ S' := fun h => hk (hS'_sub h)
          simp only [AlgEquiv.trans_apply, hσ₁_ne k hku, hσ₂_ne k hkv, hσ₃_fix k hk']
        · exact hZS.trans hS'_sub
        · exact hYsqS.trans hS'_sub
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact ⟨huS, hvS, hwuv_lt, hwuv_sum⟩
          · have h := hYpair_w p hp'
            exact ⟨hS'_sub h.1, hS'_sub h.2.1, h.2.2⟩
        · intro k hk
          by_cases hku : k = u
          · subst hku; exact Or.inr (Or.inr (Or.inl ⟨(k, v), Finset.mem_insert_self _ _, rfl⟩))
          · by_cases hkv : k = v
            · subst hkv; exact Or.inr (Or.inr (Or.inr ⟨(u, k), Finset.mem_insert_self _ _, rfl⟩))
            · have hk' : k ∈ S' :=
                Finset.mem_erase.mpr ⟨hku, Finset.mem_erase.mpr ⟨hkv, hk⟩⟩
              rcases hcov k hk' with h | h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl ⟨p, Finset.mem_insert_of_mem hp, rfl⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨p, Finset.mem_insert_of_mem hp, rfl⟩))
        · rw [Finset.image_insert]
          exact Finset.disjoint_insert_right.mpr ⟨fun h => hu_notS' (hZS h), hDZ2⟩
        · rw [Finset.image_insert]
          exact Finset.disjoint_insert_right.mpr ⟨fun h => hv_notS' (hZS h), hDZ3⟩
        · rw [Finset.image_insert]
          exact Finset.disjoint_insert_right.mpr ⟨fun h => hu_notS' (hYsqS h), hDY1⟩
        · rw [Finset.image_insert]
          exact Finset.disjoint_insert_right.mpr ⟨fun h => hv_notS' (hYsqS h), hDY2⟩
        · rw [Finset.image_insert, Finset.image_insert]
          rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
          exact ⟨by simp [huv_ne, hu_notP2], hv_notP1, hDY3⟩
        · intro p hp q hq hpq
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hp hq
          rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
          · rfl
          · exfalso; exact hu_notP1 (Finset.mem_image.mpr ⟨q, hq', hpq.symm⟩)
          · exfalso; exact hu_notP1 (Finset.mem_image.mpr ⟨p, hp', hpq⟩)
          · exact hInj1 hp' hq' hpq
        · intro p hp q hq hpq
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hp hq
          rcases hp with rfl | hp' <;> rcases hq with rfl | hq'
          · rfl
          · exfalso; exact hv_notP2 (Finset.mem_image.mpr ⟨q, hq', hpq.symm⟩)
          · exfalso; exact hv_notP2 (Finset.mem_image.mpr ⟨p, hp', hpq⟩)
          · exact hInj2 hp' hq' hpq
        · simp only [AlgEquiv.trans_apply]
          change σ₃ ((σ₁.trans σ₂) f) = _
          rw [hσ₁₂_f, map_add, map_mul, hσ₃_fix u hu_notS', hσ₃_fix v hv_notS', hσ₃_eq,
            Finset.sum_insert huv_notYpair]
          ring

/-! Graded cotangent space and lifting graded Jacobian ring isomorphisms -/

noncomputable def jacPiece {ι : Type*} (w : ι → ℕ+) (f : MvPolynomial ι ℂ) (k : ℕ) :
    Submodule ℂ (MvPolynomial ι ℂ ⧸ jacIdeal f) :=
  (weightedHomogeneousSubmodule ℂ (wNat w) k).map
    (Ideal.Quotient.mkₐ ℂ (jacIdeal f)).toLinearMap

noncomputable def jacDecomp {ι : Type*} (w : ι → ℕ+) (f : MvPolynomial ι ℂ) (k : ℕ) :
    Submodule ℂ (MvPolynomial ι ℂ ⧸ jacIdeal f) :=
  ⨆ (a : ℕ) (_ : 0 < a) (_ : a < k), jacPiece w f a * jacPiece w f (k - a)

lemma jacDecomp_le_jacPiece {ι : Type*} (w : ι → ℕ+) (f : MvPolynomial ι ℂ) (k : ℕ) :
    jacDecomp w f k ≤ jacPiece w f k := by
  unfold jacDecomp
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun hak => ?_
  rw [Submodule.mul_le]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ← map_mul]
  refine ⟨p * q, ?_, rfl⟩
  have hmul := (mem_weightedHomogeneousSubmodule ℂ (wNat w) a p |>.mp hp).mul
    (mem_weightedHomogeneousSubmodule ℂ (wNat w) (k - a) q |>.mp hq)
  rw [Nat.add_sub_of_le hak.le] at hmul
  exact (mem_weightedHomogeneousSubmodule ℂ (wNat w) k _).mpr hmul

lemma finrank_jacCotangent_eq_of_graded_iso {ι : Type*} (w : ι → ℕ+)
    {f g : MvPolynomial ι ℂ}
    (α : (MvPolynomial ι ℂ ⧸ jacIdeal f) ≃ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal g))
    (hα : ∀ k x, x ∈ jacPiece w f k ↔ α x ∈ jacPiece w g k) (k : ℕ) :
    Module.finrank ℂ (jacPiece w f k ⧸ (jacDecomp w f k).comap (jacPiece w f k).subtype) =
    Module.finrank ℂ (jacPiece w g k ⧸ (jacDecomp w g k).comap (jacPiece w g k).subtype) := by
  have hpiece : ∀ m, (jacPiece w f m).map α.toLinearMap = jacPiece w g m := by
    intro m; ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact (hα m x).mp hx
    · intro hy; exact ⟨α.symm y, (hα m (α.symm y)).mpr (by simpa using hy), by simp⟩
  have hdecomp : (jacDecomp w f k).map α.toLinearMap = jacDecomp w g k := by
    simp only [jacDecomp, Submodule.map_iSup]
    refine iSup_congr fun a => iSup_congr fun ha => iSup_congr fun hak => ?_
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro u hu v hv
        change α (u * v) ∈ _
        rw [map_mul]
        exact Submodule.mul_mem_mul ((hα a u).mp hu) ((hα (k - a) v).mp hv)
      · intro x₁ x₂ hx₁ hx₂
        change α (x₁ + x₂) ∈ _
        rw [map_add]
        exact Submodule.add_mem _ hx₁ hx₂
    · intro hy
      refine ⟨α.symm y, ?_, by simp⟩
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro u hu v hv
        rw [map_mul]
        exact Submodule.mul_mem_mul ((hα a _).mpr (by simpa using hu))
          ((hα (k - a) _).mpr (by simpa using hv))
      · intro x₁ x₂ hx₁ hx₂
        rw [map_add]
        exact Submodule.add_mem _ hx₁ hx₂
  let e1 : jacPiece w f k ≃ₗ[ℂ] jacPiece w g k :=
    α.toLinearEquiv.submoduleMap (jacPiece w f k) ≪≫ₗ
      LinearEquiv.ofEq _ _ (hpiece k)
  have hmap_sub : ((jacDecomp w f k).comap (jacPiece w f k).subtype).map e1.toLinearMap =
      (jacDecomp w g k).comap (jacPiece w g k).subtype := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, hxd, heq⟩
      have hxy : α x = y := by
        have := congr_arg Subtype.val heq
        simpa [e1] using this
      rw [← hxy, ← hdecomp]
      exact ⟨x, hxd, rfl⟩
    · intro hyd
      rw [← hdecomp] at hyd
      obtain ⟨x, hxd, hxy⟩ := hyd
      refine ⟨⟨x, jacDecomp_le_jacPiece w f k hxd⟩, hxd, ?_⟩
      ext
      simpa [e1] using hxy
  exact LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ e1 hmap_sub)

lemma std_form_jacIdeal_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Z Ysq : Finset ι) (Ypair : Finset (ι × ι)) (frem : MvPolynomial ι ℂ)
    (hcov : ∀ i : ι, i ∈ Z ∨ i ∈ Ysq ∨ (∃ p ∈ Ypair, p.1 = i) ∨ (∃ p ∈ Ypair, p.2 = i))
    (hDZ1 : Disjoint Z Ysq)
    (hDZ2 : Disjoint Z (Ypair.image Prod.fst))
    (hDZ3 : Disjoint Z (Ypair.image Prod.snd))
    (hDY1 : Disjoint Ysq (Ypair.image Prod.fst))
    (hDY2 : Disjoint Ysq (Ypair.image Prod.snd))
    (hDY3 : Disjoint (Ypair.image Prod.fst) (Ypair.image Prod.snd))
    (hInj1 : Set.InjOn Prod.fst (Ypair : Set (ι × ι)))
    (hInj2 : Set.InjOn Prod.snd (Ypair : Set (ι × ι)))
    (hfrem_supp : SupportedOn Z frem)
    (hfrem_deg : NoDegLeTwo frem) :
    let fstd : MvPolynomial ι ℂ :=
      (∑ y ∈ Ysq, X y ^ 2) + (∑ p ∈ Ypair, X p.1 * X p.2) + frem
    (∀ i ∉ Z, X i ∈ jacIdeal fstd) ∧
    (∀ h ∈ jacIdeal fstd, ∀ z ∈ Z, coeff (Finsupp.single z 1) h = 0) := by
  intro fstd
  have hpderiv_frem_notZ : ∀ i ∉ Z, pderiv i frem = 0 := by
    intro i hi
    ext m
    rw [coeff_zero, coeff_pderiv]
    have h0 : coeff (m + Finsupp.single i 1) frem = 0 := by
      by_contra hne
      have hiZ := hfrem_supp _ (mem_support_iff.mpr hne) i (by simp)
      exact hi hiZ
    rw [h0, zero_mul]
  have hpderiv_Ysq : ∀ i : ι, pderiv i (∑ y ∈ Ysq, (X y : MvPolynomial ι ℂ) ^ 2) =
      if i ∈ Ysq then C 2 * X i else 0 := by
    intro i
    rw [map_sum]
    by_cases hi : i ∈ Ysq
    · rw [if_pos hi, Finset.sum_eq_single i]
      · rw [pow_two, pderiv_mul, pderiv_X_eq_ite, if_pos rfl]
        simp only [one_mul, mul_one, ← two_mul, map_ofNat]
      · intro y _ hne
        rw [pow_two, pderiv_mul, pderiv_X_eq_ite, if_neg (Ne.symm hne)]; simp
      · intro h; exact absurd hi h
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro y hy
      have hne : i ≠ y := fun h => hi (h ▸ hy)
      rw [pow_two, pderiv_mul, pderiv_X_eq_ite, if_neg hne]; simp
  have hpderiv_Ypair : ∀ i : ι, pderiv i (∑ p ∈ Ypair, (X p.1 : MvPolynomial ι ℂ) * X p.2) =
      ∑ p ∈ Ypair, ((if i = p.1 then X p.2 else 0) + (if i = p.2 then X p.1 else 0)) := by
    intro i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [pderiv_mul, pderiv_X_eq_ite, pderiv_X_eq_ite]
    split_ifs <;> simp
  constructor
  · intro i hiZ
    rcases hcov i with hZ | hY | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact absurd hZ hiZ
    · have hnotP1 : i ∉ Ypair.image Prod.fst := Finset.disjoint_left.mp hDY1 hY
      have hnotP2 : i ∉ Ypair.image Prod.snd := Finset.disjoint_left.mp hDY2 hY
      have hpd : pderiv i fstd = C 2 * X i := by
        simp only [fstd, map_add, hpderiv_Ysq, if_pos hY, hpderiv_Ypair, hpderiv_frem_notZ i hiZ,
          add_zero]
        have h0 : ∑ p ∈ Ypair,
            ((if i = p.1 then (X p.2 : MvPolynomial ι ℂ) else 0) +
             (if i = p.2 then X p.1 else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          have h1 : i ≠ p.1 := fun h => hnotP1 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
          have h2 : i ≠ p.2 := fun h => hnotP2 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
          simp [h1, h2]
        rw [h0, add_zero]
      have hmem : C 2 * X i ∈ jacIdeal fstd := by
        rw [← hpd]; exact Ideal.subset_span ⟨i, rfl⟩
      have hmul := Ideal.mul_mem_left (jacIdeal fstd) (C (2 : ℂ)⁻¹) hmem
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one, one_mul]
        at hmul
    · have hp2_notZ : p.2 ∉ Z := Finset.disjoint_right.mp hDZ3 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hp2_notY : p.2 ∉ Ysq := Finset.disjoint_right.mp hDY2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hp2_notP1 : p.2 ∉ Ypair.image Prod.fst :=
        Finset.disjoint_right.mp hDY3 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hpd : pderiv p.2 fstd = X p.1 := by
        simp only [fstd, map_add, hpderiv_Ysq, if_neg hp2_notY, hpderiv_Ypair,
          hpderiv_frem_notZ p.2 hp2_notZ, zero_add, add_zero]
        rw [Finset.sum_eq_single p]
        · have hne : p.2 ≠ p.1 := fun h => hp2_notP1 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
          simp [hne]
        · intro q hq hqp
          have h1 : p.2 ≠ q.1 := fun h => hp2_notP1 (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)
          have h2 : p.2 ≠ q.2 := fun h => hqp (hInj2 hq hp h.symm)
          simp [h1, h2]
        · intro h; exact absurd hp h
      rw [← hpd]; exact Ideal.subset_span ⟨p.2, rfl⟩
    · have hp1_notZ : p.1 ∉ Z := Finset.disjoint_right.mp hDZ2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hp1_notY : p.1 ∉ Ysq := Finset.disjoint_right.mp hDY1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hp1_notP2 : p.1 ∉ Ypair.image Prod.snd :=
        Finset.disjoint_left.mp hDY3 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hpd : pderiv p.1 fstd = X p.2 := by
        simp only [fstd, map_add, hpderiv_Ysq, if_neg hp1_notY, hpderiv_Ypair,
          hpderiv_frem_notZ p.1 hp1_notZ, zero_add, add_zero]
        rw [Finset.sum_eq_single p]
        · have hne : p.1 ≠ p.2 := fun h => hp1_notP2 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
          simp [hne]
        · intro q hq hqp
          have h1 : p.1 ≠ q.1 := fun h => hqp (hInj1 hq hp h.symm)
          have h2 : p.1 ≠ q.2 := fun h => hp1_notP2 (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)
          simp [h1, h2]
        · intro h; exact absurd hp h
      rw [← hpd]; exact Ideal.subset_span ⟨p.1, rfl⟩
  · -- Show every h ∈ jacIdeal fstd has coeff (single z 1) h = 0 for all z ∈ Z
    have hgen : ∀ (r : MvPolynomial ι ℂ) (k : ι) (z : ι), z ∈ Z →
        coeff (Finsupp.single z 1) (r * pderiv k fstd) = 0 := by
      intro r k z hz
      have hmul_notZ : ∀ j : ι, j ∉ Z → coeff (Finsupp.single z 1) (r * X j) = 0 := by
        intro j hj
        rw [mul_comm, coeff_X_mul_eq]
        have hzj : z ≠ j := fun h => hj (h ▸ hz)
        rw [if_pos (Finsupp.single_eq_of_ne (Ne.symm hzj))]
      rcases hcov k with hkZ | hkY | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have hk_notY : k ∉ Ysq := Finset.disjoint_left.mp hDZ1 hkZ
        have hk_notP1 : k ∉ Ypair.image Prod.fst := Finset.disjoint_left.mp hDZ2 hkZ
        have hk_notP2 : k ∉ Ypair.image Prod.snd := Finset.disjoint_left.mp hDZ3 hkZ
        have hpd : pderiv k fstd = pderiv k frem := by
          simp only [fstd, map_add, hpderiv_Ysq, if_neg hk_notY, hpderiv_Ypair, zero_add]
          have h0 : ∑ p ∈ Ypair,
              ((if k = p.1 then (X p.2 : MvPolynomial ι ℂ) else 0) +
               (if k = p.2 then X p.1 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro p hp
            have h1 : k ≠ p.1 := fun h => hk_notP1 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
            have h2 : k ≠ p.2 := fun h => hk_notP2 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
            simp [h1, h2]
          rw [h0, zero_add]
        rw [hpd, coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        rw [HasAntidiagonal.mem_antidiagonal] at hab
        by_cases hb : coeff b (pderiv k frem) = 0
        · rw [hb, mul_zero]
        · exfalso
          rw [coeff_pderiv] at hb
          have hmem : b + Finsupp.single k 1 ∈ frem.support :=
            mem_support_iff.mpr (left_ne_zero_of_mul hb)
          have hdeg3 := hfrem_deg _ hmem
          have hsum_b : (b + Finsupp.single k 1).sum (fun _ e => e) =
              b.sum (fun _ e => e) + 1 := by
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
          have hsum_ab : (a + b).sum (fun _ e => e) =
              a.sum (fun _ e => e) + b.sum (fun _ e => e) :=
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
          rw [hab, Finsupp.sum_single_index rfl] at hsum_ab
          omega
      · have hk_notZ : k ∉ Z := Finset.disjoint_right.mp hDZ1 hkY
        have hk_notP1 : k ∉ Ypair.image Prod.fst := Finset.disjoint_left.mp hDY1 hkY
        have hk_notP2 : k ∉ Ypair.image Prod.snd := Finset.disjoint_left.mp hDY2 hkY
        have hpd : pderiv k fstd = C 2 * X k := by
          simp only [fstd, map_add, hpderiv_Ysq, if_pos hkY, hpderiv_Ypair,
            hpderiv_frem_notZ k hk_notZ, add_zero]
          have h0 : ∑ p ∈ Ypair,
              ((if k = p.1 then (X p.2 : MvPolynomial ι ℂ) else 0) +
               (if k = p.2 then X p.1 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro p hp
            have h1 : k ≠ p.1 := fun h => hk_notP1 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
            have h2 : k ≠ p.2 := fun h => hk_notP2 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
            simp [h1, h2]
          rw [h0, add_zero]
        rw [hpd, mul_left_comm, coeff_C_mul, hmul_notZ k hk_notZ, mul_zero]
      · have hp1_notZ : p.1 ∉ Z := Finset.disjoint_right.mp hDZ2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hp1_notY : p.1 ∉ Ysq := Finset.disjoint_right.mp hDY1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hp1_notP2 : p.1 ∉ Ypair.image Prod.snd :=
          Finset.disjoint_left.mp hDY3 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hp2_notZ : p.2 ∉ Z := Finset.disjoint_right.mp hDZ3 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hpd : pderiv p.1 fstd = X p.2 := by
          simp only [fstd, map_add, hpderiv_Ysq, if_neg hp1_notY, hpderiv_Ypair,
            hpderiv_frem_notZ p.1 hp1_notZ, zero_add, add_zero]
          rw [Finset.sum_eq_single p]
          · have hne : p.1 ≠ p.2 := fun h => hp1_notP2 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
            simp [hne]
          · intro q hq hqp
            have h1 : p.1 ≠ q.1 := fun h => hqp (hInj1 hq hp h.symm)
            have h2 : p.1 ≠ q.2 := fun h => hp1_notP2 (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)
            simp [h1, h2]
          · intro h; exact absurd hp h
        rw [hpd]; exact hmul_notZ p.2 hp2_notZ
      · have hp2_notZ : p.2 ∉ Z := Finset.disjoint_right.mp hDZ3 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hp2_notY : p.2 ∉ Ysq := Finset.disjoint_right.mp hDY2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hp2_notP1 : p.2 ∉ Ypair.image Prod.fst :=
          Finset.disjoint_right.mp hDY3 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hp1_notZ : p.1 ∉ Z := Finset.disjoint_right.mp hDZ2 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hpd : pderiv p.2 fstd = X p.1 := by
          simp only [fstd, map_add, hpderiv_Ysq, if_neg hp2_notY, hpderiv_Ypair,
            hpderiv_frem_notZ p.2 hp2_notZ, zero_add, add_zero]
          rw [Finset.sum_eq_single p]
          · have hne : p.2 ≠ p.1 := fun h => hp2_notP1 (Finset.mem_image.mpr ⟨p, hp, h.symm⟩)
            simp [hne]
          · intro q hq hqp
            have h1 : p.2 ≠ q.1 := fun h => hp2_notP1 (Finset.mem_image.mpr ⟨q, hq, h.symm⟩)
            have h2 : p.2 ≠ q.2 := fun h => hqp (hInj2 hq hp h.symm)
            simp [h1, h2]
          · intro h; exact absurd hp h
        rw [hpd]; exact hmul_notZ p.1 hp1_notZ
    intro h hh z hz
    rw [jacIdeal, Ideal.mem_span_range_iff_exists_fun] at hh
    obtain ⟨c, rfl⟩ := hh
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun k _ => hgen (c k) k z hz

lemma finrank_jacCotangent_std {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (Z : Finset ι) (f : MvPolynomial ι ℂ)
    (hX_mem : ∀ i ∉ Z, X i ∈ jacIdeal f)
    (hlin_zero : ∀ h ∈ jacIdeal f, ∀ z ∈ Z, coeff (Finsupp.single z 1) h = 0)
    (k : ℕ) (hk : 0 < k) :
    Module.finrank ℂ (jacPiece w f k ⧸ (jacDecomp w f k).comap (jacPiece w f k).subtype) =
    (Z.filter (fun z => (w z : ℕ) = k)).card := by
  let Zk := {z : ι // z ∈ Z ∧ (w z : ℕ) = k}
  let mk : MvPolynomial ι ℂ →ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal f) :=
    Ideal.Quotient.mkₐ ℂ (jacIdeal f)
  -- Forward map on polynomials
  let L0 : MvPolynomial ι ℂ →ₗ[ℂ] (Zk → ℂ) :=
    { toFun := fun p z => coeff (Finsupp.single z.1 1) p
      map_add' := fun p q => by ext z; simp
      map_smul' := fun c p => by ext z; simp }
  have hL0_ker : (jacIdeal f).restrictScalars ℂ ≤ LinearMap.ker L0 := by
    intro h hh
    rw [LinearMap.mem_ker]
    ext z
    exact hlin_zero h hh z.1 z.2.1
  let L1 : (MvPolynomial ι ℂ ⧸ jacIdeal f) →ₗ[ℂ] (Zk → ℂ) :=
    Submodule.liftQ ((jacIdeal f).restrictScalars ℂ) L0 hL0_ker
  have hL1_mk : ∀ p : MvPolynomial ι ℂ, L1 (mk p) = L0 p := fun _ => rfl
  let L2 : jacPiece w f k →ₗ[ℂ] (Zk → ℂ) := L1.comp (jacPiece w f k).subtype
  have hL2_ker : (jacDecomp w f k).comap (jacPiece w f k).subtype ≤ LinearMap.ker L2 := by
    rintro ⟨x, hx⟩ hxd
    rw [LinearMap.mem_ker]
    change L1 x = 0
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hxd
    have hmul0 : ∀ a, 0 < a → a < k → ∀ y ∈ jacPiece w f a * jacPiece w f (k - a), L1 y = 0 := by
      intro a ha hak y hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
        change L1 (mk p * mk q) = 0
        rw [← map_mul, hL1_mk]
        ext z
        change coeff (Finsupp.single z.1 1) (p * q) = 0
        have hp0 : coeff 0 p = 0 :=
          (mem_weightedHomogeneousSubmodule ℂ (wNat w) a p |>.mp hp).coeff_eq_zero 0 (by simp; omega)
        have hq0 : coeff 0 q = 0 :=
          (mem_weightedHomogeneousSubmodule ℂ (wNat w) (k - a) q |>.mp hq).coeff_eq_zero 0
            (by simp; omega)
        rw [coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨u, v⟩ huv
        rw [HasAntidiagonal.mem_antidiagonal] at huv
        by_cases hu : u = 0
        · rw [hu, hp0, zero_mul]
        · by_cases hv : v = 0
          · rw [hv, hq0, mul_zero]
          · exfalso
            have hus : 1 ≤ u.sum (fun _ e => e) := by
              obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hu
              exact le_trans (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
                (Finset.single_le_sum (f := fun j' => u j') (fun _ _ => Nat.zero_le _) hj)
            have hvs : 1 ≤ v.sum (fun _ e => e) := by
              obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hv
              exact le_trans (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
                (Finset.single_le_sum (f := fun j' => v j') (fun _ _ => Nat.zero_le _) hj)
            have hsum := Finsupp.sum_add_index' (f := u) (g := v) (h := fun (_ : ι) (e : ℕ) => e)
              (fun _ => rfl) (fun _ _ _ => rfl)
            rw [huv, Finsupp.sum_single_index rfl] at hsum
            omega
      · intro y₁ y₂ hy₁ hy₂; rw [map_add, hy₁, hy₂, add_zero]
    have hle : jacDecomp w f k ≤ LinearMap.ker L1 := by
      unfold jacDecomp
      exact iSup_le fun a => iSup_le fun ha => iSup_le fun hak =>
        fun y hy => hmul0 a ha hak y hy
    exact hle hxd
  let fwd : (jacPiece w f k ⧸ (jacDecomp w f k).comap (jacPiece w f k).subtype) →ₗ[ℂ] (Zk → ℂ) :=
    Submodule.liftQ _ L2 hL2_ker
  -- Backward map
  have hmk_X_mem : ∀ z : Zk, mk (X z.1) ∈ jacPiece w f k := fun z =>
    ⟨X z.1, by
      change X z.1 ∈ weightedHomogeneousSubmodule ℂ (wNat w) k
      rw [mem_weightedHomogeneousSubmodule]
      convert isWeightedHomogeneous_X ℂ (wNat w) z.1
      exact z.2.2.symm,
      rfl⟩
  let bwd0 : (Zk → ℂ) →ₗ[ℂ] jacPiece w f k :=
    { toFun := fun v => ⟨∑ z : Zk, v z • mk (X z.1),
        Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hmk_X_mem z)⟩
      map_add' := fun u v => by
        ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext; simp [Finset.smul_sum, smul_smul] }
  let bwd : (Zk → ℂ) →ₗ[ℂ]
      (jacPiece w f k ⧸ (jacDecomp w f k).comap (jacPiece w f k).subtype) :=
    (Submodule.mkQ _).comp bwd0
  have hright : ∀ v : Zk → ℂ, fwd (bwd v) = v := by
    intro v
    ext z
    change L1 (∑ z' : Zk, v z' • mk (X z'.1)) z = v z
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hL1_mk]
    rw [Finset.sum_eq_single z]
    · simp [L0, coeff_X]
    · intro z' _ hne
      have hne' : Finsupp.single z'.1 1 ≠ Finsupp.single z.1 1 := fun h => by
        apply hne; apply Subtype.ext
        have := congr_arg (fun f : ι →₀ ℕ => f z'.1) h
        simp only [Finsupp.single_eq_same] at this
        by_contra hne2
        have h0 : (Finsupp.single z.1 (1 : ℕ)) z'.1 = 0 := Finsupp.single_eq_of_ne hne2
        rw [h0] at this; omega
      simp [L0, coeff_X, hne']
    · intro h; exact absurd (Finset.mem_univ z) h
  have hleft : ∀ q, bwd (fwd q) = q := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨p, hp, rfl⟩ := hx
    have hp_hom : IsWeightedHomogeneous (wNat w) p k :=
      (mem_weightedHomogeneousSubmodule ℂ (wNat w) k p).mp hp
    change Submodule.Quotient.mk (bwd0 (L0 p)) = Submodule.Quotient.mk ⟨mk p, _⟩
    rw [Submodule.Quotient.eq]
    rw [Submodule.mem_comap, Submodule.coe_subtype]
    change (∑ z : Zk, (L0 p z) • mk (X z.1)) - mk p ∈ jacDecomp w f k
    rw [← neg_mem_iff, neg_sub]
    have hsum_mk : ∑ z : Zk, (L0 p z) • mk (X z.1) =
        mk (∑ z : Zk, C (coeff (Finsupp.single z.1 1) p) * X z.1) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [← smul_eq_C_mul, map_smul]; rfl
    rw [hsum_mk, ← map_sub]
    let diff := p - ∑ z : Zk, C (coeff (Finsupp.single z.1 1) p) * X z.1
    have hdiff_hom : IsWeightedHomogeneous (wNat w) diff k := by
      apply hp_hom.sub
      apply IsWeightedHomogeneous.sum
      intro z _
      have hz : IsWeightedHomogeneous (wNat w) (X z.1 : MvPolynomial ι ℂ) k := by
        convert isWeightedHomogeneous_X ℂ (wNat w) z.1; exact z.2.2.symm
      exact hz.C_mul _
    change mk diff ∈ jacDecomp w f k
    rw [diff.as_sum, map_sum]
    apply Submodule.sum_mem
    intro m hm
    have hwm : Finsupp.weight (wNat w) m = k := hdiff_hom (mem_support_iff.mp hm)
    rcases weight_eq_block_cases w hwm with ⟨i, hwi, rfl⟩ | hlow
    · by_cases hiZ : i ∈ Z
      · exfalso
        have hc0 : coeff (Finsupp.single i 1) diff = 0 := by
          rw [coeff_sub, sub_eq_zero, coeff_sum]
          rw [Finset.sum_eq_single (⟨i, hiZ, hwi⟩ : Zk)]
          · simp [coeff_X]
          · intro z _ hne
            have hne' : Finsupp.single z.1 1 ≠ Finsupp.single i 1 := fun h => by
              apply hne; apply Subtype.ext
              have := congr_arg (fun f : ι →₀ ℕ => f z.1) h
              simp only [Finsupp.single_eq_same] at this
              by_contra hne2
              have h0 : (Finsupp.single i (1 : ℕ)) z.1 = 0 := Finsupp.single_eq_of_ne hne2
              rw [h0] at this; omega
            simp [coeff_C_mul, coeff_X, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        exact mem_support_iff.mp hm hc0
      · have hmon : monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) diff) =
            C (coeff (Finsupp.single i 1) diff) * X i := by
          rw [X, ← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]
        rw [hmon, map_mul]
        have hX0 : mk (X i) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr (hX_mem i hiZ)
        rw [hX0, mul_zero]
        exact Submodule.zero_mem _
    · have hm_ne : m ≠ 0 := by intro h0; subst h0; simp at hwm; omega
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
      have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      have hwi_lt : (w i : ℕ) < k := hlow i (Finsupp.mem_support_iff.mp hi)
      have hwi_pos : 0 < (w i : ℕ) := (w i).pos
      let m' := m - Finsupp.single i 1
      have hmon : monomial m (coeff m diff) = X i * monomial m' (coeff m diff) := by
        rw [X, monomial_mul, one_mul]
        have hadd : Finsupp.single i 1 + m' = m := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [m', Nat.add_sub_of_le hmi]
          · simp [m', Ne.symm hji]
        rw [hadd]
      rw [hmon, map_mul]
      have hmem_mul : mk (X i) * mk (monomial m' (coeff m diff)) ∈
          jacPiece w f (w i : ℕ) * jacPiece w f (k - (w i : ℕ)) := by
        apply Submodule.mul_mem_mul
        · exact ⟨X i, isWeightedHomogeneous_X ℂ (wNat w) i, rfl⟩
        · refine ⟨monomial m' (coeff m diff), ?_, rfl⟩
          apply isWeightedHomogeneous_monomial
          have hsub := Finsupp.weight_sub_single_add (w := wNat w) (Finsupp.mem_support_iff.mp hi)
          simp only [m', wNat] at hsub ⊢
          omega
      exact Submodule.mem_iSup_of_mem (w i : ℕ)
        (Submodule.mem_iSup_of_mem hwi_pos (Submodule.mem_iSup_of_mem hwi_lt hmem_mul))
  let e : (jacPiece w f k ⧸ (jacDecomp w f k).comap (jacPiece w f k).subtype) ≃ₗ[ℂ] (Zk → ℂ) :=
    LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hright) (LinearMap.ext hleft)
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi]
  rw [show Fintype.card Zk = (Z.filter (fun z => (w z : ℕ) = k)).card by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact
      { toFun := fun z => ⟨z.1, Finset.mem_filter.mpr z.2⟩
        invFun := fun z => ⟨z.1, Finset.mem_filter.mp z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }]

lemma exists_weight_preserving_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (Z₁ Z₂ : Finset ι)
    (hcard : ∀ k : ℕ, (Z₁.filter (fun z => (w z : ℕ) = k)).card =
      (Z₂.filter (fun z => (w z : ℕ) = k)).card) :
    ∃ π : Equiv.Perm ι, (∀ i, w (π i) = w i) ∧ (∀ i, π i ∈ Z₂ ↔ i ∈ Z₁) := by
  have hcard_c : ∀ k : ℕ, (Z₁ᶜ.filter (fun z => (w z : ℕ) = k)).card =
      (Z₂ᶜ.filter (fun z => (w z : ℕ) = k)).card := by
    intro k
    have h1 : (Z₁.filter (fun z => (w z : ℕ) = k)).card +
        (Z₁ᶜ.filter (fun z => (w z : ℕ) = k)).card =
        (Finset.univ.filter (fun z => (w z : ℕ) = k)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
      congr 1; ext i; by_cases hi : i ∈ Z₁ <;> simp [hi]
    have h2 : (Z₂.filter (fun z => (w z : ℕ) = k)).card +
        (Z₂ᶜ.filter (fun z => (w z : ℕ) = k)).card =
        (Finset.univ.filter (fun z => (w z : ℕ) = k)).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right)]
      congr 1; ext i; by_cases hi : i ∈ Z₂ <;> simp [hi]
    linarith [hcard k]
  have heZ : ∀ k : ℕ, Nonempty ({i : ι // i ∈ Z₁ ∧ (w i : ℕ) = k} ≃
      {i : ι // i ∈ Z₂ ∧ (w i : ℕ) = k}) := by
    intro k
    apply Fintype.card_eq.mp
    have hc1 : Fintype.card {i : ι // i ∈ Z₁ ∧ (w i : ℕ) = k} =
        (Z₁.filter (fun z => (w z : ℕ) = k)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x => ⟨x.1, Finset.mem_filter.mpr x.2⟩, fun x => ⟨x.1, Finset.mem_filter.mp x.2⟩,
          fun _ => rfl, fun _ => rfl⟩
    have hc2 : Fintype.card {i : ι // i ∈ Z₂ ∧ (w i : ℕ) = k} =
        (Z₂.filter (fun z => (w z : ℕ) = k)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x => ⟨x.1, Finset.mem_filter.mpr x.2⟩, fun x => ⟨x.1, Finset.mem_filter.mp x.2⟩,
          fun _ => rfl, fun _ => rfl⟩
    rw [hc1, hc2, hcard k]
  have heY : ∀ k : ℕ, Nonempty ({i : ι // i ∉ Z₁ ∧ (w i : ℕ) = k} ≃
      {i : ι // i ∉ Z₂ ∧ (w i : ℕ) = k}) := by
    intro k
    apply Fintype.card_eq.mp
    have hc1 : Fintype.card {i : ι // i ∉ Z₁ ∧ (w i : ℕ) = k} =
        (Z₁ᶜ.filter (fun z => (w z : ℕ) = k)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr x.2.1, x.2.2⟩⟩,
          fun x => ⟨x.1, ⟨Finset.mem_compl.mp (Finset.mem_filter.mp x.2).1,
            (Finset.mem_filter.mp x.2).2⟩⟩,
          fun _ => rfl, fun _ => rfl⟩
    have hc2 : Fintype.card {i : ι // i ∉ Z₂ ∧ (w i : ℕ) = k} =
        (Z₂ᶜ.filter (fun z => (w z : ℕ) = k)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr x.2.1, x.2.2⟩⟩,
          fun x => ⟨x.1, ⟨Finset.mem_compl.mp (Finset.mem_filter.mp x.2).1,
            (Finset.mem_filter.mp x.2).2⟩⟩,
          fun _ => rfl, fun _ => rfl⟩
    rw [hc1, hc2, hcard_c k]
  let eZ := fun k => Classical.choice (heZ k)
  let eY := fun k => Classical.choice (heY k)
  let toFun : ι → ι := fun i =>
    if hi : i ∈ Z₁ then (eZ (w i : ℕ) ⟨i, hi, rfl⟩).1 else (eY (w i : ℕ) ⟨i, hi, rfl⟩).1
  let invFun : ι → ι := fun j =>
    if hj : j ∈ Z₂ then ((eZ (w j : ℕ)).symm ⟨j, hj, rfl⟩).1 else ((eY (w j : ℕ)).symm ⟨j, hj, rfl⟩).1
  have hto_w : ∀ i, w (toFun i) = w i := by
    intro i
    by_cases hi : i ∈ Z₁
    · simp only [toFun, dif_pos hi]
      exact PNat.eq (eZ (w i : ℕ) ⟨i, hi, rfl⟩).2.2
    · simp only [toFun, dif_neg hi]
      exact PNat.eq (eY (w i : ℕ) ⟨i, hi, rfl⟩).2.2
  have hto_Z : ∀ i, toFun i ∈ Z₂ ↔ i ∈ Z₁ := by
    intro i
    by_cases hi : i ∈ Z₁
    · simp only [toFun, dif_pos hi, hi, iff_true]
      exact (eZ (w i : ℕ) ⟨i, hi, rfl⟩).2.1
    · simp only [toFun, dif_neg hi, hi, iff_false]
      exact (eY (w i : ℕ) ⟨i, hi, rfl⟩).2.1
  have hinv_w : ∀ j, w (invFun j) = w j := by
    intro j
    by_cases hj : j ∈ Z₂
    · simp only [invFun, dif_pos hj]
      exact PNat.eq ((eZ (w j : ℕ)).symm ⟨j, hj, rfl⟩).2.2
    · simp only [invFun, dif_neg hj]
      exact PNat.eq ((eY (w j : ℕ)).symm ⟨j, hj, rfl⟩).2.2
  have hinv_Z : ∀ j, invFun j ∈ Z₁ ↔ j ∈ Z₂ := by
    intro j
    by_cases hj : j ∈ Z₂
    · simp only [invFun, dif_pos hj, hj, iff_true]
      exact ((eZ (w j : ℕ)).symm ⟨j, hj, rfl⟩).2.1
    · simp only [invFun, dif_neg hj, hj, iff_false]
      exact ((eY (w j : ℕ)).symm ⟨j, hj, rfl⟩).2.1
  have hleft : Function.LeftInverse invFun toFun := by
    intro i
    have hw : (w (toFun i) : ℕ) = (w i : ℕ) := congr_arg PNat.val (hto_w i)
    by_cases hi : i ∈ Z₁
    · have h2 : toFun i ∈ Z₂ := (hto_Z i).mpr hi
      simp only [invFun, dif_pos h2]
      have hsub : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (x : {j : ι // j ∈ Z₂ ∧ (w j : ℕ) = k₁}),
          ((eZ k₁).symm x).1 = ((eZ k₂).symm ⟨x.1, x.2.1, x.2.2.trans hk⟩).1 := by
        rintro k _ rfl x; rfl
      rw [hsub _ (w i : ℕ) hw ⟨toFun i, h2, rfl⟩]
      have heq : (⟨toFun i, h2, hw⟩ : {j : ι // j ∈ Z₂ ∧ (w j : ℕ) = (w i : ℕ)}) =
          eZ (w i : ℕ) ⟨i, hi, rfl⟩ := by
        ext; simp [toFun, hi]
      rw [heq, (eZ (w i : ℕ)).symm_apply_apply]
    · have h2 : toFun i ∉ Z₂ := mt (hto_Z i).mp hi
      simp only [invFun, dif_neg h2]
      have hsub : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (x : {j : ι // j ∉ Z₂ ∧ (w j : ℕ) = k₁}),
          ((eY k₁).symm x).1 = ((eY k₂).symm ⟨x.1, x.2.1, x.2.2.trans hk⟩).1 := by
        rintro k _ rfl x; rfl
      rw [hsub _ (w i : ℕ) hw ⟨toFun i, h2, rfl⟩]
      have heq : (⟨toFun i, h2, hw⟩ : {j : ι // j ∉ Z₂ ∧ (w j : ℕ) = (w i : ℕ)}) =
          eY (w i : ℕ) ⟨i, hi, rfl⟩ := by
        ext; simp [toFun, hi]
      rw [heq, (eY (w i : ℕ)).symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := by
    intro j
    have hw : (w (invFun j) : ℕ) = (w j : ℕ) := congr_arg PNat.val (hinv_w j)
    by_cases hj : j ∈ Z₂
    · have h1 : invFun j ∈ Z₁ := (hinv_Z j).mpr hj
      simp only [toFun, dif_pos h1]
      have hsub : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (x : {i : ι // i ∈ Z₁ ∧ (w i : ℕ) = k₁}),
          (eZ k₁ x).1 = (eZ k₂ ⟨x.1, x.2.1, x.2.2.trans hk⟩).1 := by
        rintro k _ rfl x; rfl
      rw [hsub _ (w j : ℕ) hw ⟨invFun j, h1, rfl⟩]
      have heq : (⟨invFun j, h1, hw⟩ : {i : ι // i ∈ Z₁ ∧ (w i : ℕ) = (w j : ℕ)}) =
          (eZ (w j : ℕ)).symm ⟨j, hj, rfl⟩ := by
        ext; simp [invFun, hj]
      rw [heq, (eZ (w j : ℕ)).apply_symm_apply]
    · have h1 : invFun j ∉ Z₁ := mt (hinv_Z j).mp hj
      simp only [toFun, dif_neg h1]
      have hsub : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (x : {i : ι // i ∉ Z₁ ∧ (w i : ℕ) = k₁}),
          (eY k₁ x).1 = (eY k₂ ⟨x.1, x.2.1, x.2.2.trans hk⟩).1 := by
        rintro k _ rfl x; rfl
      rw [hsub _ (w j : ℕ) hw ⟨invFun j, h1, rfl⟩]
      have heq : (⟨invFun j, h1, hw⟩ : {i : ι // i ∉ Z₁ ∧ (w i : ℕ) = (w j : ℕ)}) =
          (eY (w j : ℕ)).symm ⟨j, hj, rfl⟩ := by
        ext; simp [invFun, hj]
      rw [heq, (eY (w j : ℕ)).apply_symm_apply]
  exact ⟨⟨toFun, invFun, hleft, hright⟩, hto_w, hto_Z⟩

lemma jacRing_graded_iso_of_algEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ) (hΦ : IsWGraded w Φ)
    (f : MvPolynomial ι ℂ) :
    ∃ β : (MvPolynomial ι ℂ ⧸ jacIdeal f) ≃ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal (Φ f)),
      (∀ p : MvPolynomial ι ℂ,
        β (Ideal.Quotient.mkₐ ℂ (jacIdeal f) p) = Ideal.Quotient.mkₐ ℂ (jacIdeal (Φ f)) (Φ p)) ∧
      (∀ k x, x ∈ jacPiece w f k ↔ β x ∈ jacPiece w (Φ f) k) := by
  have hmap : Ideal.map Φ.toRingHom (jacIdeal f) = jacIdeal (Φ f) := (jacIdeal_algEquiv Φ f).symm
  have hker : ∀ p : MvPolynomial ι ℂ, p ∈ jacIdeal f ↔ Φ p ∈ jacIdeal (Φ f) := by
    intro p; constructor
    · intro hp; rw [← hmap]; exact Ideal.mem_map_of_mem Φ.toRingHom hp
    · intro hp
      rw [← hmap] at hp
      have h1 := Ideal.mem_map_of_mem Φ.symm.toRingHom hp
      rw [Ideal.map_map] at h1
      have hid : Φ.symm.toRingHom.comp Φ.toRingHom = RingHom.id _ :=
        RingHom.ext fun x => by simp
      rw [hid, Ideal.map_id] at h1
      simpa using h1
  let f1 : MvPolynomial ι ℂ →ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal (Φ f)) :=
    (Ideal.Quotient.mkₐ ℂ (jacIdeal (Φ f))).comp Φ.toAlgHom
  let g1 : MvPolynomial ι ℂ →ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal f) :=
    (Ideal.Quotient.mkₐ ℂ (jacIdeal f)).comp Φ.symm.toAlgHom
  let β1 : (MvPolynomial ι ℂ ⧸ jacIdeal f) →ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal (Φ f)) :=
    Ideal.Quotient.liftₐ (jacIdeal f) f1 (fun p hp =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr ((hker p).mp hp))
  let β2 : (MvPolynomial ι ℂ ⧸ jacIdeal (Φ f)) →ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal f) :=
    Ideal.Quotient.liftₐ (jacIdeal (Φ f)) g1 (fun q hq =>
      (Ideal.Quotient.eq_zero_iff_mem).mpr ((hker (Φ.symm q)).mpr (by simpa using hq)))
  let β : (MvPolynomial ι ℂ ⧸ jacIdeal f) ≃ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal (Φ f)) :=
    AlgEquiv.ofAlgHom β1 β2
      (by
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        change Ideal.Quotient.mkₐ ℂ (jacIdeal (Φ f)) (Φ (Φ.symm (X i))) =
          Ideal.Quotient.mkₐ ℂ (jacIdeal (Φ f)) (X i)
        rw [Φ.apply_symm_apply])
      (by
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        change Ideal.Quotient.mkₐ ℂ (jacIdeal f) (Φ.symm (Φ (X i))) =
          Ideal.Quotient.mkₐ ℂ (jacIdeal f) (X i)
        rw [Φ.symm_apply_apply])
  have hβ_mk : ∀ p : MvPolynomial ι ℂ,
      β (Ideal.Quotient.mkₐ ℂ (jacIdeal f) p) = Ideal.Quotient.mkₐ ℂ (jacIdeal (Φ f)) (Φ p) :=
    fun _ => rfl
  refine ⟨β, hβ_mk, fun k x => ?_⟩
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Φ p, ?_, (hβ_mk p).symm⟩
    exact (mem_weightedHomogeneousSubmodule ℂ (wNat w) k (Φ p)).mpr
      ((hΦ k p).mp ((mem_weightedHomogeneousSubmodule ℂ (wNat w) k p).mp hp))
  · rintro ⟨q, hq, heq⟩
    refine ⟨Φ.symm q, ?_, ?_⟩
    · exact (mem_weightedHomogeneousSubmodule ℂ (wNat w) k (Φ.symm q)).mpr
        ((isWGraded_symm hΦ k q).mp ((mem_weightedHomogeneousSubmodule ℂ (wNat w) k q).mp hq))
    · apply β.injective
      change β (Ideal.Quotient.mkₐ ℂ (jacIdeal f) (Φ.symm q)) = β x
      rw [hβ_mk, Φ.apply_symm_apply]
      exact heq

lemma weighted_jacobian_ring_corollary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ+) (d : ℕ+) (f g : MvPolynomial ι ℂ)
    (hf : IsWeightedHomogeneous (wNat w) f (d : ℕ))
    (hg : IsWeightedHomogeneous (wNat w) g (d : ℕ))
    (α : (MvPolynomial ι ℂ ⧸ jacIdeal f) ≃ₐ[ℂ] (MvPolynomial ι ℂ ⧸ jacIdeal g))
    (hα : ∀ k x, x ∈ jacPiece w f k ↔ α x ∈ jacPiece w g k) :
    ∃ Φ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ,
      IsWGraded w Φ ∧ Φ f = g := by
  by_cases h1f : (1 : MvPolynomial ι ℂ) ∈ jacIdeal f
  · have h1g : (1 : MvPolynomial ι ℂ) ∈ jacIdeal g := by
      have h0f : (1 : MvPolynomial ι ℂ ⧸ jacIdeal f) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr h1f
      have h0g : (1 : MvPolynomial ι ℂ ⧸ jacIdeal g) = 0 := by
        calc (1 : MvPolynomial ι ℂ ⧸ jacIdeal g) = α 1 := (map_one α).symm
          _ = α 0 := by rw [h0f]
          _ = 0 := map_zero α
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h0g
    obtain ⟨i, hwi, Φ₁, hΦ₁_gr, hΦ₁_eq⟩ := linear_term_case w hf h1f
    obtain ⟨j, hwj, Φ₂, hΦ₂_gr, hΦ₂_eq⟩ := linear_term_case w hg h1g
    let π : Equiv.Perm ι := Equiv.swap i j
    have hπw : ∀ k, w (π k) = w k := by
      intro k
      by_cases hki : k = i
      · subst hki; simp [π]; exact PNat.eq (by omega)
      · by_cases hkj : k = j
        · subst hkj; simp [π]; exact PNat.eq (by omega)
        · simp [π, Equiv.swap_apply_of_ne_of_ne hki hkj]
    let Rπ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ := MvPolynomial.renameEquiv ℂ π
    have hRπ_gr : IsWGraded w Rπ := by
      apply isWGraded_of_X_and_symm
      · intro k
        have : Rπ (X k) = X (π k) := by simp [Rπ]
        rw [this]; convert isWeightedHomogeneous_X ℂ (wNat w) (π k) using 1
        exact congr_arg PNat.val (hπw k).symm
      · intro k
        have : Rπ.symm (X k) = X (π.symm k) := by simp [Rπ]
        rw [this]; convert isWeightedHomogeneous_X ℂ (wNat w) (π.symm k) using 1
        have := hπw (π.symm k); rw [π.apply_symm_apply] at this
        exact congr_arg PNat.val this
    refine ⟨(Φ₁.trans Rπ).trans Φ₂.symm,
      isWGraded_trans (isWGraded_trans hΦ₁_gr hRπ_gr) (isWGraded_symm hΦ₂_gr), ?_⟩
    simp only [AlgEquiv.trans_apply, hΦ₁_eq]
    have hswap : Rπ (X i) = X j := by simp [Rπ, π]
    rw [hswap, ← hΦ₂_eq, Φ₂.symm_apply_apply]
  · have h1g : (1 : MvPolynomial ι ℂ) ∉ jacIdeal g := by
      intro hg1
      apply h1f
      have h0g : (1 : MvPolynomial ι ℂ ⧸ jacIdeal g) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr hg1
      have h0f : (1 : MvPolynomial ι ℂ ⧸ jacIdeal f) = 0 := by
        calc (1 : MvPolynomial ι ℂ ⧸ jacIdeal f) = α.symm 1 := (map_one α.symm).symm
          _ = α.symm 0 := by rw [h0g]
          _ = 0 := map_zero α.symm
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h0f
    have hnlf : NoLinearTerms f := (noLinearTerms_iff_one_notMem_jacIdeal w hf).mpr h1f
    have hnlg : NoLinearTerms g := (noLinearTerms_iff_one_notMem_jacIdeal w hg).mpr h1g
    -- Apply weighted splitting lemma to f and g
    obtain ⟨σ₁, Z₁, Ysq₁, Ypair₁, frem₁, hσ₁_gr, _, _, _, _, _, hcov₁,
      hDZ₁1, hDZ₁2, hDZ₁3, hDY₁1, hDY₁2, hDY₁3, hInj₁1, hInj₁2, hσ₁_eq,
      _, hfrem₁_supp, hfrem₁_deg⟩ :=
      weighted_splitting_lemma w d (Fintype.card ι) Finset.univ rfl f hf
        (fun _ _ i _ => Finset.mem_univ i) hnlf
    obtain ⟨σ₂, Z₂, Ysq₂, Ypair₂, frem₂, hσ₂_gr, _, _, _, _, _, hcov₂,
      hDZ₂1, hDZ₂2, hDZ₂3, hDY₂1, hDY₂2, hDY₂3, hInj₂1, hInj₂2, hσ₂_eq,
      _, hfrem₂_supp, hfrem₂_deg⟩ :=
      weighted_splitting_lemma w d (Fintype.card ι) Finset.univ rfl g hg
        (fun _ _ i _ => Finset.mem_univ i) hnlg
    -- Induced graded isomorphism between Jacobian rings of σ₁ f and σ₂ g
    obtain ⟨β₁, _, hβ₁_gr⟩ := jacRing_graded_iso_of_algEquiv w σ₁ hσ₁_gr f
    obtain ⟨β₂, _, hβ₂_gr⟩ := jacRing_graded_iso_of_algEquiv w σ₂ hσ₂_gr g
    let α₁ := (β₁.symm.trans α).trans β₂
    have hα₁ : ∀ k x, x ∈ jacPiece w (σ₁ f) k ↔ α₁ x ∈ jacPiece w (σ₂ g) k := by
      intro k x
      have h1 : x ∈ jacPiece w (σ₁ f) k ↔ β₁.symm x ∈ jacPiece w f k := by
        simpa using (hβ₁_gr k (β₁.symm x)).symm
      have h2 := hα k (β₁.symm x)
      have h3 := hβ₂_gr k (α (β₁.symm x))
      exact h1.trans (h2.trans h3)
    -- Compute Jacobian ideal properties of σ₁ f and σ₂ g
    have ⟨hX₁, hlin₁⟩ := std_form_jacIdeal_props Z₁ Ysq₁ Ypair₁ frem₁
      (fun i => hcov₁ i (Finset.mem_univ i)) hDZ₁1 hDZ₁2 hDZ₁3 hDY₁1 hDY₁2 hDY₁3
      hInj₁1 hInj₁2 hfrem₁_supp hfrem₁_deg
    rw [← hσ₁_eq] at hX₁ hlin₁
    have ⟨hX₂, hlin₂⟩ := std_form_jacIdeal_props Z₂ Ysq₂ Ypair₂ frem₂
      (fun i => hcov₂ i (Finset.mem_univ i)) hDZ₂1 hDZ₂2 hDZ₂3 hDY₂1 hDY₂2 hDY₂3
      hInj₂1 hInj₂2 hfrem₂_supp hfrem₂_deg
    rw [← hσ₂_eq] at hX₂ hlin₂
    -- Equal weight counts of Z₁ and Z₂
    have hZcard : ∀ k : ℕ, (Z₁.filter (fun z => (w z : ℕ) = k)).card =
        (Z₂.filter (fun z => (w z : ℕ) = k)).card := by
      intro k
      by_cases hk : k = 0
      · subst hk
        have h0 : ∀ Z : Finset ι, Z.filter (fun z => (w z : ℕ) = 0) = ∅ := fun Z => by
          ext z; simp
        rw [h0 Z₁, h0 Z₂]
      · rw [← finrank_jacCotangent_std w Z₁ (σ₁ f) hX₁ hlin₁ k (Nat.pos_of_ne_zero hk),
            ← finrank_jacCotangent_std w Z₂ (σ₂ g) hX₂ hlin₂ k (Nat.pos_of_ne_zero hk)]
        exact finrank_jacCotangent_eq_of_graded_iso w α₁ hα₁ k
    obtain ⟨π, hπw, hπZ⟩ := exists_weight_preserving_perm w Z₁ Z₂ hZcard
    let Rπ : MvPolynomial ι ℂ ≃ₐ[ℂ] MvPolynomial ι ℂ := MvPolynomial.renameEquiv ℂ π
    have hRπ_gr : IsWGraded w Rπ := by
      apply isWGraded_of_X_and_symm
      · intro k
        have : Rπ (X k) = X (π k) := by simp [Rπ]
        rw [this]; convert isWeightedHomogeneous_X ℂ (wNat w) (π k) using 1
        exact congr_arg PNat.val (hπw k).symm
      · intro k
        have : Rπ.symm (X k) = X (π.symm k) := by simp [Rπ]
        rw [this]; convert isWeightedHomogeneous_X ℂ (wNat w) (π.symm k) using 1
        have := hπw (π.symm k); rw [π.apply_symm_apply] at this
        exact congr_arg PNat.val this
    let f₁ := Rπ (σ₁ f)
    let g₁ := σ₂ g
    have hf₁_hom : IsWeightedHomogeneous (wNat w) f₁ (d : ℕ) :=
      (hRπ_gr (d : ℕ) (σ₁ f)).mp ((hσ₁_gr (d : ℕ) f).mp hf)
    have hg₁_hom : IsWeightedHomogeneous (wNat w) g₁ (d : ℕ) :=
      (hσ₂_gr (d : ℕ) g).mp hg
    obtain ⟨βπ, _, hβπ_gr⟩ := jacRing_graded_iso_of_algEquiv w Rπ hRπ_gr (σ₁ f)
    let α' := βπ.symm.trans α₁
    have hα' : ∀ k x, x ∈ jacPiece w f₁ k ↔ α' x ∈ jacPiece w g₁ k := by
      intro k x
      have h1 : x ∈ jacPiece w f₁ k ↔ βπ.symm x ∈ jacPiece w (σ₁ f) k := by
        simpa using (hβπ_gr k (βπ.symm x)).symm
      exact h1.trans (hα₁ k (βπ.symm x))
    -- Transfer hX₁, hlin₁ to f₁ with Z₂
    have hX₁' : ∀ i ∉ Z₂, X i ∈ jacIdeal f₁ := by
      intro i hi
      have hi1 : π.symm i ∉ Z₁ := by
        intro hmem; exact hi (by simpa using (hπZ (π.symm i)).mpr hmem)
      have hmem : X (π.symm i) ∈ jacIdeal (σ₁ f) := hX₁ (π.symm i) hi1
      rw [show f₁ = Rπ (σ₁ f) from rfl, jacIdeal_algEquiv]
      have hXi : Rπ (X (π.symm i)) = X i := by simp [Rπ]
      rw [← hXi]
      exact Ideal.mem_map_of_mem Rπ.toRingHom hmem
    have hlin₁' : ∀ h ∈ jacIdeal f₁, ∀ z ∈ Z₂, coeff (Finsupp.single z 1) h = 0 := by
      intro h hh z hz
      have h0 : Rπ.symm h ∈ jacIdeal (σ₁ f) := by
        rw [show f₁ = Rπ (σ₁ f) from rfl, jacIdeal_algEquiv] at hh
        have hmap := Ideal.mem_map_of_mem Rπ.symm.toRingHom hh
        rw [Ideal.map_map] at hmap
        have hid : Rπ.symm.toRingHom.comp Rπ.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => by simp
        rw [hid, Ideal.map_id] at hmap
        exact hmap
      have hz1 : π.symm z ∈ Z₁ := (hπZ (π.symm z)).mp (by simpa using hz)
      have hcoef0 := hlin₁ (Rπ.symm h) h0 (π.symm z) hz1
      have hren : coeff (Finsupp.single z 1) h = coeff (Finsupp.single (π.symm z) 1) (Rπ.symm h) := by
        have h1 : h = Rπ (Rπ.symm h) := (Rπ.apply_symm_apply h).symm
        conv_lhs => rw [h1]
        change coeff (Finsupp.single z 1) (MvPolynomial.rename π (Rπ.symm h)) = _
        have hmd : Finsupp.mapDomain π (Finsupp.single (π.symm z) 1) = Finsupp.single z 1 := by
          rw [Finsupp.mapDomain_single, π.apply_symm_apply]
        rw [← hmd]
        exact MvPolynomial.coeff_rename_mapDomain π π.injective (Rπ.symm h) (Finsupp.single (π.symm z) 1)
      rw [hren, hcoef0]
    -- Lift α' to a graded automorphism τ of S
    let stripZ : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
      aeval (fun k => if k ∈ Z₂ then X k else 0)
    have hstrip_hom : ∀ k p, IsWeightedHomogeneous (wNat w) p k →
        IsWeightedHomogeneous (wNat w) (stripZ p) k := by
      intro k p hp
      apply aeval_isWeightedHomogeneous w _ _ hp
      intro i
      split_ifs
      · exact isWeightedHomogeneous_X ℂ (wNat w) i
      · exact isWeightedHomogeneous_zero ℂ (wNat w) _
    have hstrip_supp : ∀ p, SupportedOn Z₂ (stripZ p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => rw [aeval_C, algebraMap_eq]; exact supportedOn_C Z₂ c
      | add p q hp hq => rw [map_add]; exact supportedOn_add hp hq
      | mul_X p i hp =>
        rw [map_mul, show stripZ (X i) = if i ∈ Z₂ then X i else 0 from aeval_X _ i]
        split_ifs with hi
        · exact supportedOn_mul hp (supportedOn_X hi)
        · rw [mul_zero]; exact supportedOn_zero Z₂
    have hstrip_diff : ∀ p : MvPolynomial ι ℂ,
        p - stripZ p ∈ Ideal.span ((fun i => (X i : MvPolynomial ι ℂ)) '' (Z₂ᶜ : Set ι)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [stripZ]
      | add p q hp hq =>
        rw [map_add, show p + q - (stripZ p + stripZ q) = (p - stripZ p) + (q - stripZ q) by ring]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, show stripZ (X i) = if i ∈ Z₂ then X i else 0 from aeval_X _ i]
        split_ifs with hi
        · rw [show p * X i - stripZ p * X i = (p - stripZ p) * X i by ring]
          exact Ideal.mul_mem_right _ _ hp
        · rw [mul_zero, sub_zero]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
    have hstrip_mk1 : ∀ p : MvPolynomial ι ℂ,
        Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) (stripZ p) = Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) p := by
      intro p
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      have hle : Ideal.span ((fun i => (X i : MvPolynomial ι ℂ)) '' (Z₂ᶜ : Set ι)) ≤ jacIdeal f₁ := by
        rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hX₁' i hi
      exact hle (hstrip_diff p)
    have hstrip_mk2 : ∀ p : MvPolynomial ι ℂ,
        Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (stripZ p) = Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) p := by
      intro p
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      have hle : Ideal.span ((fun i => (X i : MvPolynomial ι ℂ)) '' (Z₂ᶜ : Set ι)) ≤ jacIdeal g₁ := by
        rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact hX₂ i hi
      exact hle (hstrip_diff p)
    -- Choose homogeneous lifts of α'(mk(X i)) and α'.symm(mk(X i))
    have hlift_fwd : ∀ i : ι, ∃ p : MvPolynomial ι ℂ,
        IsWeightedHomogeneous (wNat w) p (w i : ℕ) ∧
        Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) p = α' (Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) (X i)) := by
      intro i
      have hmem : Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) (X i) ∈ jacPiece w f₁ (w i : ℕ) :=
        ⟨X i, isWeightedHomogeneous_X ℂ (wNat w) i, rfl⟩
      obtain ⟨p, hp, hpmk⟩ := (hα' (w i : ℕ) _).mp hmem
      exact ⟨p, (mem_weightedHomogeneousSubmodule ℂ (wNat w) (w i : ℕ) p).mp hp, hpmk⟩
    have hlift_bwd : ∀ i : ι, ∃ q : MvPolynomial ι ℂ,
        IsWeightedHomogeneous (wNat w) q (w i : ℕ) ∧
        Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) q = α'.symm (Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (X i)) := by
      intro i
      have hmem : Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (X i) ∈ jacPiece w g₁ (w i : ℕ) :=
        ⟨X i, isWeightedHomogeneous_X ℂ (wNat w) i, rfl⟩
      have hmem' : α'.symm (Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (X i)) ∈ jacPiece w f₁ (w i : ℕ) :=
        (hα' (w i : ℕ) _).mpr (by simpa using hmem)
      obtain ⟨q, hq, hqmk⟩ := hmem'
      exact ⟨q, (mem_weightedHomogeneousSubmodule ℂ (wNat w) (w i : ℕ) q).mp hq, hqmk⟩
    choose plift hplift_hom hplift_mk using hlift_fwd
    choose qlift hqlift_hom hqlift_mk using hlift_bwd
    let τ_fun : ι → MvPolynomial ι ℂ := fun i => if i ∈ Z₂ then stripZ (plift i) else X i
    let τ'_fun : ι → MvPolynomial ι ℂ := fun i => if i ∈ Z₂ then stripZ (qlift i) else X i
    have hτ_hom : ∀ i, IsWeightedHomogeneous (wNat w) (τ_fun i) (w i : ℕ) := by
      intro i; dsimp only [τ_fun]; split_ifs
      · exact hstrip_hom _ _ (hplift_hom i)
      · exact isWeightedHomogeneous_X ℂ (wNat w) i
    have hτ'_hom : ∀ i, IsWeightedHomogeneous (wNat w) (τ'_fun i) (w i : ℕ) := by
      intro i; dsimp only [τ'_fun]; split_ifs
      · exact hstrip_hom _ _ (hqlift_hom i)
      · exact isWeightedHomogeneous_X ℂ (wNat w) i
    have hτ_lift : ∀ p : MvPolynomial ι ℂ,
        Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (aeval τ_fun p) =
        α' (Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) p) := by
      have hhom : (Ideal.Quotient.mkₐ ℂ (jacIdeal g₁)).comp (aeval τ_fun) =
          α'.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (jacIdeal f₁)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, aeval_X, AlgEquiv.coe_toAlgHom]
        by_cases hi : i ∈ Z₂
        · simp only [τ_fun, if_pos hi, hstrip_mk2, hplift_mk]
        · simp only [τ_fun, if_neg hi]
          have h1 : Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) (X i) = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr (hX₁' i hi)
          have h2 : Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (X i) = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr (hX₂ i hi)
          rw [h1, h2, map_zero]
      exact fun p => AlgHom.congr_fun hhom p
    have hτ'_lift : ∀ p : MvPolynomial ι ℂ,
        Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) (aeval τ'_fun p) =
        α'.symm (Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) p) := by
      have hhom : (Ideal.Quotient.mkₐ ℂ (jacIdeal f₁)).comp (aeval τ'_fun) =
          α'.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (jacIdeal g₁)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, aeval_X, AlgEquiv.coe_toAlgHom]
        by_cases hi : i ∈ Z₂
        · simp only [τ'_fun, if_pos hi, hstrip_mk1, hqlift_mk]
        · simp only [τ'_fun, if_neg hi]
          have h1 : Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) (X i) = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr (hX₁' i hi)
          have h2 : Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (X i) = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr (hX₂ i hi)
          rw [h1, h2, map_zero]
      exact fun p => AlgHom.congr_fun hhom p
    -- Helper: linear part of aeval ψ (φ i) on block W is matrix product
    have hlin_comp : ∀ (φ₁ φ₂ : ι → MvPolynomial ι ℂ)
        (h1 : ∀ i, IsWeightedHomogeneous (wNat w) (φ₁ i) (w i : ℕ))
        (h2 : ∀ i, IsWeightedHomogeneous (wNat w) (φ₂ i) (w i : ℕ))
        (W : ℕ) (i j : {i : ι // (w i : ℕ) = W}),
        coeff (Finsupp.single j.1 1) (aeval φ₂ (φ₁ i.1)) =
        ∑ k : {i : ι // (w i : ℕ) = W},
          coeff (Finsupp.single k.1 1) (φ₁ i.1) * coeff (Finsupp.single j.1 1) (φ₂ k.1) := by
      intro φ₁ φ₂ h1 h2 W i j
      let lin := ∑ k : {k : ι // (w k : ℕ) = W},
        C (coeff (Finsupp.single k.1 1) (φ₁ i.1)) * X k.1
      let rem := φ₁ i.1 - lin
      have hrem_hom : IsWeightedHomogeneous (wNat w) rem W := by
        apply (i.2 ▸ h1 i.1).sub
        apply IsWeightedHomogeneous.sum
        intro k _
        have hk : IsWeightedHomogeneous (wNat w) (X k.1 : MvPolynomial ι ℂ) W := by
          convert isWeightedHomogeneous_X ℂ (wNat w) k.1; exact k.2.symm
        exact hk.C_mul _
      have hrem_low : ∀ m ∈ rem.support, ∀ l : ι, m l ≠ 0 → (w l : ℕ) < W := by
        intro m hm
        have hwm := hrem_hom (mem_support_iff.mp hm)
        rcases weight_eq_block_cases w hwm with ⟨l, hwl, rfl⟩ | hlow
        · exfalso
          have hc0 : coeff (Finsupp.single l 1) rem = 0 := by
            rw [coeff_sub, sub_eq_zero]
            simp only [lin, coeff_sum, coeff_C_mul, coeff_X]
            rw [Finset.sum_eq_single ⟨l, hwl⟩]
            · simp
            · intro k _ hne
              have hne' : Finsupp.single k.1 1 ≠ Finsupp.single l 1 := fun h => by
                apply hne; apply Subtype.ext
                have := congr_arg (fun f : ι →₀ ℕ => f k.1) h
                simp only [Finsupp.single_eq_same] at this
                by_contra hne2
                have h0 : (Finsupp.single l (1 : ℕ)) k.1 = 0 := Finsupp.single_eq_of_ne hne2
                rw [h0] at this; omega
              rw [if_neg hne', mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          exact mem_support_iff.mp hm hc0
        · exact hlow
      have hW_pos : 0 < W := by rw [← i.2]; exact (w i.1).pos
      have hrem0 := aeval_lower_weight_linear_coeff_zero w hW_pos φ₂ h2 rem hrem_hom hrem_low j.1
      conv_lhs => rw [show φ₁ i.1 = lin + rem by simp [rem]]
      rw [map_add, coeff_add, hrem0, add_zero]
      simp only [lin, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, coeff_sum, coeff_C_mul]
    -- Show diagonal block matrices of τ_fun and τ'_fun are mutual inverses
    have hτ_X_lift : ∀ k, Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (τ_fun k) =
        α' (Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) (X k)) := fun k => by
      simpa [aeval_X] using hτ_lift (X k)
    have hτ'_X_lift : ∀ k, Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) (τ'_fun k) =
        α'.symm (Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (X k)) := fun k => by
      simpa [aeval_X] using hτ'_lift (X k)
    have hτ_inv : ∀ W : ℕ, ∃ invM : Matrix {i : ι // (w i : ℕ) = W} {i : ι // (w i : ℕ) = W} ℂ,
        (Matrix.of fun i j : {i : ι // (w i : ℕ) = W} =>
          coeff (Finsupp.single j.1 1) (τ_fun i.1)) * invM = 1 ∧
        invM * (Matrix.of fun i j : {i : ι // (w i : ℕ) = W} =>
          coeff (Finsupp.single j.1 1) (τ_fun i.1)) = 1 := by
      intro W
      refine ⟨Matrix.of fun i j : {i : ι // (w i : ℕ) = W} =>
        coeff (Finsupp.single j.1 1) (τ'_fun i.1), ?_, ?_⟩
      · ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [← hlin_comp τ_fun τ'_fun hτ_hom hτ'_hom W i j]
        by_cases hj : j.1 ∈ Z₂
        · have hmem : aeval τ'_fun (τ_fun i.1) - X i.1 ∈ jacIdeal f₁ := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_sub,
              hτ'_lift, hτ_X_lift, α'.symm_apply_apply, sub_self]
          have hc0 := hlin₁' _ hmem j.1 hj
          rw [coeff_sub, sub_eq_zero] at hc0
          rw [hc0, coeff_X]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : Finsupp.single i.1 1 ≠ Finsupp.single j.1 1 := fun h => by
              apply hij; apply Subtype.ext
              have := congr_arg (fun f : ι →₀ ℕ => f i.1) h
              simp only [Finsupp.single_eq_same] at this
              by_contra hne2
              have h0 : (Finsupp.single j.1 (1 : ℕ)) i.1 = 0 := Finsupp.single_eq_of_ne hne2
              rw [h0] at this; omega
            rw [if_neg hne, if_neg hij]
        · by_cases hi : i.1 ∈ Z₂
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            rw [if_neg hij]
            have hsupp : SupportedOn Z₂ (aeval τ'_fun (τ_fun i.1)) := by
              apply supportedOn_aeval _ (by simp only [τ_fun, if_pos hi]; exact hstrip_supp _)
              intro k hk
              simp only [τ'_fun, if_pos hk]
              exact hstrip_supp _
            by_contra hne
            have := hsupp (Finsupp.single j.1 1) (mem_support_iff.mpr hne) j.1 (by simp)
            exact hj this
          · simp only [τ_fun, if_neg hi, aeval_X, τ'_fun, coeff_X]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : Finsupp.single i.1 1 ≠ Finsupp.single j.1 1 := fun h => by
                apply hij; apply Subtype.ext
                have := congr_arg (fun f : ι →₀ ℕ => f i.1) h
                simp only [Finsupp.single_eq_same] at this
                by_contra hne2
                have h0 : (Finsupp.single j.1 (1 : ℕ)) i.1 = 0 := Finsupp.single_eq_of_ne hne2
                rw [h0] at this; omega
              rw [if_neg hne, if_neg hij]
      · ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [← hlin_comp τ'_fun τ_fun hτ'_hom hτ_hom W i j]
        by_cases hj : j.1 ∈ Z₂
        · have hmem : aeval τ_fun (τ'_fun i.1) - X i.1 ∈ jacIdeal g₁ := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_sub,
              hτ_lift, hτ'_X_lift, α'.apply_symm_apply, sub_self]
          have hc0 := hlin₂ _ hmem j.1 hj
          rw [coeff_sub, sub_eq_zero] at hc0
          rw [hc0, coeff_X]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : Finsupp.single i.1 1 ≠ Finsupp.single j.1 1 := fun h => by
              apply hij; apply Subtype.ext
              have := congr_arg (fun f : ι →₀ ℕ => f i.1) h
              simp only [Finsupp.single_eq_same] at this
              by_contra hne2
              have h0 : (Finsupp.single j.1 (1 : ℕ)) i.1 = 0 := Finsupp.single_eq_of_ne hne2
              rw [h0] at this; omega
            rw [if_neg hne, if_neg hij]
        · by_cases hi : i.1 ∈ Z₂
          · have hij : i ≠ j := fun h => hj (h ▸ hi)
            rw [if_neg hij]
            have hsupp : SupportedOn Z₂ (aeval τ_fun (τ'_fun i.1)) := by
              apply supportedOn_aeval _ (by simp only [τ'_fun, if_pos hi]; exact hstrip_supp _)
              intro k hk
              simp only [τ_fun, if_pos hk]
              exact hstrip_supp _
            by_contra hne
            have := hsupp (Finsupp.single j.1 1) (mem_support_iff.mpr hne) j.1 (by simp)
            exact hj this
          · simp only [τ'_fun, if_neg hi, aeval_X, τ_fun, coeff_X]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : Finsupp.single i.1 1 ≠ Finsupp.single j.1 1 := fun h => by
                apply hij; apply Subtype.ext
                have := congr_arg (fun f : ι →₀ ℕ => f i.1) h
                simp only [Finsupp.single_eq_same] at this
                by_contra hne2
                have h0 : (Finsupp.single j.1 (1 : ℕ)) i.1 = 0 := Finsupp.single_eq_of_ne hne2
                rw [h0] at this; omega
              rw [if_neg hne, if_neg hij]
    obtain ⟨τ, hτ_gr, hτ_X⟩ := triangular_algEquiv w τ_fun hτ_hom hτ_inv
    have hτ_eq_aeval : τ.toAlgHom = aeval τ_fun :=
      MvPolynomial.algHom_ext fun i => by simp [hτ_X i]
    have hτ_lift' : ∀ p : MvPolynomial ι ℂ,
        Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (τ p) = α' (Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) p) := by
      intro p
      change Ideal.Quotient.mkₐ ℂ (jacIdeal g₁) (τ.toAlgHom p) = _
      rw [hτ_eq_aeval]
      exact hτ_lift p
    have hJ_eq : jacIdeal (τ f₁) = jacIdeal g₁ := by
      rw [jacIdeal_algEquiv]
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro p hp
        rw [Ideal.mem_comap]
        change τ p ∈ jacIdeal g₁
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ, hτ_lift']
        have hp0 : Ideal.Quotient.mkₐ ℂ (jacIdeal f₁) p = 0 :=
          (Ideal.Quotient.eq_zero_iff_mem).mpr hp
        rw [hp0, map_zero]
      · intro q hq
        have hp : τ.symm q ∈ jacIdeal f₁ := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℂ]
          apply α'.injective
          rw [map_zero, ← hτ_lift', τ.apply_symm_apply]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hq
        rw [← τ.apply_symm_apply q]
        exact Ideal.mem_map_of_mem τ.toRingHom hp
    have hτf₁_hom : IsWeightedHomogeneous (wNat w) (τ f₁) (d : ℕ) :=
      (hτ_gr (d : ℕ) f₁).mp hf₁_hom
    obtain ⟨Φ, hΦ_gr, hΦ_eq⟩ := weighted_mather_yau w d (τ f₁) g₁ hτf₁_hom hg₁_hom hJ_eq
    refine ⟨(((σ₁.trans Rπ).trans τ).trans Φ).trans σ₂.symm,
      isWGraded_trans (isWGraded_trans (isWGraded_trans (isWGraded_trans hσ₁_gr hRπ_gr) hτ_gr)
        hΦ_gr) (isWGraded_symm hσ₂_gr), ?_⟩
    simp only [AlgEquiv.trans_apply]
    change σ₂.symm (Φ (τ f₁)) = g
    rw [hΦ_eq, show g₁ = σ₂ g from rfl, σ₂.symm_apply_apply]

end OMA.P_mo_375765

theorem OMA.solution : type_of% @OMA.S_mo_375765.main := by
  constructor
  · intro n w d f g hf hg hJ
    exact OMA.P_mo_375765.weighted_mather_yau w d f g hf hg hJ
  · intro n w d f g hf hg _ _ ⟨α, hα⟩
    exact OMA.P_mo_375765.weighted_jacobian_ring_corollary w d f g hf hg α hα
