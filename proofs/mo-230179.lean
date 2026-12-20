import OMAStatements.S_mo_230179

/-!
# Proof of mo-230179: Comparison of sheaves of modular forms

Proves `OMA.S_mo_230179.main` without any additional axioms.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

namespace OMA.P_mo_230179

open OMA.S_mo_230179

universe u

/-! ### Part 1: Relative logarithmic Kahler differentials -/

section Part1LogKaehler

private lemma strict_surjective_logKaehler_bijective
    (R A M_R M_A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [CommMonoid M_R] [CommMonoid M_A]
    (α_R : M_R →* R) (α_A : M_A →* A) (f : M_R →* M_A)
    (hcomm : ∀ m, algebraMap R A (α_R m) = α_A (f m))
    (hsurj : Function.Surjective f) :
    Function.Bijective (toLogKaehler R A M_R M_A α_A f) := by
  let ret : LogKaehlerDifferential R A M_R M_A α_A f →ₗ[A] KaehlerDifferential R A :=
    Submodule.liftQ _ (LinearMap.fst A (KaehlerDifferential R A) (M_A →₀ A)) (by
      rw [logKaehlerRelSubmodule, Submodule.span_le]
      rintro x ((⟨⟨m₁, m₂⟩, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩)
      · simp
      · obtain ⟨mR, rfl⟩ := hsurj m
        simp [← hcomm mR]
      · simp)
  have hleft : Function.LeftInverse ret (toLogKaehler R A M_R M_A α_A f) := fun _ => rfl
  have hright : Function.RightInverse ret (toLogKaehler R A M_R M_A α_A f) := by
    intro y
    obtain ⟨⟨ω, g⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change Submodule.Quotient.mk (ω, 0) = Submodule.Quotient.mk (ω, g)
    rw [Submodule.Quotient.eq]
    have hsub : ((ω, (0 : M_A →₀ A)) - (ω, g)) = (0, -g) := by ext <;> simp
    rw [hsub]
    suffices ∀ h : M_A →₀ A,
        ((0 : KaehlerDifferential R A), h) ∈ logKaehlerRelSubmodule R A M_R M_A α_A f from
      this (-g)
    intro h
    induction h using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add h₁ h₂ ih₁ ih₂ =>
      have : ((0 : KaehlerDifferential R A), h₁ + h₂) = (0, h₁) + (0, h₂) := by ext <;> simp
      rw [this]
      exact Submodule.add_mem _ ih₁ ih₂
    | single m a =>
      obtain ⟨mR, rfl⟩ := hsurj m
      have h1 : ((0 : KaehlerDifferential R A), Finsupp.single (f mR) (1 : A)) ∈
          logKaehlerRelSubmodule R A M_R M_A α_A f :=
        Submodule.subset_span (Set.mem_union_right _ ⟨mR, rfl⟩)
      have h2 := Submodule.smul_mem _ a h1
      simpa [Finsupp.smul_single] using h2
  exact ⟨hleft.injective, hright.surjective⟩

private lemma strict_associated_logKaehler_bijective
    (R A M_R : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [CommMonoid M_R] (α_R : M_R →* R) :
    Function.Bijective
      (toLogKaehler R A M_R (M_R × Aˣ) (strictLogMap α_R) (MonoidHom.inl M_R Aˣ)) := by
  let K := logKaehlerRelSubmodule R A M_R (M_R × Aˣ) (strictLogMap α_R) (MonoidHom.inl M_R Aˣ)
  let unitLog : (M_R × Aˣ →₀ A) →ₗ[A] KaehlerDifferential R A :=
    Finsupp.linearCombination A (fun p : M_R × Aˣ =>
      ((p.2⁻¹ : Aˣ) : A) • KaehlerDifferential.D R A (p.2 : A))
  let toΩ : (KaehlerDifferential R A × (M_R × Aˣ →₀ A)) →ₗ[A] KaehlerDifferential R A :=
    LinearMap.id.coprod unitLog
  let ret : LogKaehlerDifferential R A M_R (M_R × Aˣ) (strictLogMap α_R)
      (MonoidHom.inl M_R Aˣ) →ₗ[A] KaehlerDifferential R A :=
    Submodule.liftQ K toΩ (by
      change logKaehlerRelSubmodule R A M_R (M_R × Aˣ) (strictLogMap α_R) (MonoidHom.inl M_R Aˣ) ≤
        LinearMap.ker toΩ
      rw [logKaehlerRelSubmodule, Submodule.span_le]
      rintro x ((⟨⟨p₁, p₂⟩, rfl⟩ | ⟨p, rfl⟩) | ⟨m, rfl⟩)
      · change toΩ (0, Finsupp.single (p₁ * p₂) 1 - Finsupp.single p₁ 1 - Finsupp.single p₂ 1) = 0
        simp only [toΩ, LinearMap.coprod_apply, LinearMap.id_apply, zero_add, map_sub,
          unitLog, Finsupp.linearCombination_single, Prod.snd_mul, Units.val_mul,
          Derivation.leibniz, mul_inv_rev, smul_add, smul_smul]
        have h1 : (((p₂.2⁻¹ : Aˣ) : A) * ((p₁.2⁻¹ : Aˣ) : A)) * (p₁.2 : A) =
            ((p₂.2⁻¹ : Aˣ) : A) := by
          rw [mul_assoc, Units.inv_mul, mul_one]
        have h2 : (((p₂.2⁻¹ : Aˣ) : A) * ((p₁.2⁻¹ : Aˣ) : A)) * (p₂.2 : A) =
            ((p₁.2⁻¹ : Aˣ) : A) := by
          rw [mul_right_comm, Units.inv_mul, one_mul]
        rw [h1, h2]
        abel
      · change toΩ (KaehlerDifferential.D R A (strictLogMap α_R p),
            -Finsupp.single p (strictLogMap α_R p)) = 0
        simp only [toΩ, LinearMap.coprod_apply, LinearMap.id_apply, map_neg, unitLog,
          Finsupp.linearCombination_single, strictLogMap, MonoidHom.coe_mk, OneHom.coe_mk,
          Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_smul]
        have h3 : (algebraMap R A (α_R p.1) * (p.2 : A)) * ((p.2⁻¹ : Aˣ) : A) =
            algebraMap R A (α_R p.1) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
        rw [h3, add_neg_cancel]
      · change toΩ (0, Finsupp.single (m, 1) 1) = 0
        simp [toΩ, unitLog])
  have hleft : Function.LeftInverse ret
      (toLogKaehler R A M_R (M_R × Aˣ) (strictLogMap α_R) (MonoidHom.inl M_R Aˣ)) :=
    fun ω => by simp [ret, toLogKaehler, toΩ]
  have hright : Function.RightInverse ret
      (toLogKaehler R A M_R (M_R × Aˣ) (strictLogMap α_R) (MonoidHom.inl M_R Aˣ)) := by
    intro y
    obtain ⟨⟨ω, g⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hsplit : (ω, g) = (ω, 0) + (0, g) := by ext <;> simp
    rw [hsplit]
    clear hsplit
    rw [Submodule.Quotient.mk_add, map_add, map_add]
    congr 1
    · simp [ret, toLogKaehler, toΩ]
    · clear ω
      induction g using Finsupp.induction_linear with
      | zero =>
        change toLogKaehler _ _ _ _ _ _ (ret 0) = 0
        simp
      | add g₁ g₂ ih₁ ih₂ =>
        have : ((0 : KaehlerDifferential R A), g₁ + g₂) = (0, g₁) + (0, g₂) := by ext <;> simp
        rw [this, Submodule.Quotient.mk_add, map_add, map_add, ih₁, ih₂]
      | single p a =>
        have hsm : ((0 : KaehlerDifferential R A), Finsupp.single p a) =
            a • ((0 : KaehlerDifferential R A), Finsupp.single p (1 : A)) := by
          ext <;> simp [Finsupp.smul_single]
        rw [hsm, Submodule.Quotient.mk_smul, map_smul, map_smul]
        congr 1
        have hret : ret (Submodule.Quotient.mk ((0 : KaehlerDifferential R A), Finsupp.single p 1)) =
            ((p.2⁻¹ : Aˣ) : A) • KaehlerDifferential.D R A (p.2 : A) := by
          simp [ret, toΩ, unitLog]
        rw [hret]
        change Submodule.Quotient.mk (((p.2⁻¹ : Aˣ) : A) • KaehlerDifferential.D R A (p.2 : A), 0) =
          Submodule.Quotient.mk (0, Finsupp.single p 1)
        rw [Submodule.Quotient.eq]
        have hmul_rel : ((0 : KaehlerDifferential R A),
            Finsupp.single p (1 : A) - Finsupp.single (p.1, (1 : Aˣ)) 1 -
            Finsupp.single ((1 : M_R), p.2) 1) ∈ K := by
          have hmem : ((0 : KaehlerDifferential R A),
              Finsupp.single ((p.1, (1 : Aˣ)) * ((1 : M_R), p.2)) (1 : A) -
              Finsupp.single (p.1, (1 : Aˣ)) 1 - Finsupp.single ((1 : M_R), p.2) 1) ∈ K :=
            Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_left _
              ⟨((p.1, (1 : Aˣ)), ((1 : M_R), p.2)), rfl⟩))
          have hp : (p.1, (1 : Aˣ)) * ((1 : M_R), p.2) = p := by
            ext <;> simp
          rwa [hp] at hmem
        have hbase_rel : ((0 : KaehlerDifferential R A),
            Finsupp.single (p.1, (1 : Aˣ)) (1 : A)) ∈ K :=
          Submodule.subset_span (Set.mem_union_right _ ⟨p.1, rfl⟩)
        have hunit_rel : (KaehlerDifferential.D R A (p.2 : A),
            -Finsupp.single ((1 : M_R), p.2) (p.2 : A)) ∈ K := by
          have hmem : (KaehlerDifferential.D R A (strictLogMap α_R ((1 : M_R), p.2)),
              -Finsupp.single ((1 : M_R), p.2) (strictLogMap α_R ((1 : M_R), p.2))) ∈ K :=
            Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_right _
              ⟨((1 : M_R), p.2), rfl⟩))
          simpa [strictLogMap] using hmem
        have hunit_scaled := Submodule.smul_mem K ((p.2⁻¹ : Aˣ) : A) hunit_rel
        have hcomb := Submodule.sub_mem K (Submodule.sub_mem K hunit_scaled hmul_rel) hbase_rel
        have heq : (((p.2⁻¹ : Aˣ) : A) • KaehlerDifferential.D R A (p.2 : A),
              (0 : M_R × Aˣ →₀ A)) - (0, Finsupp.single p 1) =
            ((p.2⁻¹ : Aˣ) : A) • (KaehlerDifferential.D R A (p.2 : A),
              -Finsupp.single ((1 : M_R), p.2) (p.2 : A)) -
            (0, Finsupp.single p 1 - Finsupp.single (p.1, (1 : Aˣ)) 1 -
              Finsupp.single ((1 : M_R), p.2) 1) -
            (0, Finsupp.single (p.1, (1 : Aˣ)) 1) := by
          apply Prod.ext
          · simp
          · simp only [Prod.snd_sub, Prod.smul_snd, zero_sub, smul_neg, Finsupp.smul_single,
              smul_eq_mul, Units.inv_mul]
            abel
        rw [heq]
        exact hcomb
  exact ⟨hleft.injective, hright.surjective⟩

private lemma trivial_base_logKaehler_properties
    (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (q : R) :
    (∃ e : LogKaehlerDifferential R A PUnit.{1} (Multiplicative ℕ)
          (divisorLogMap (algebraMap R A q)) 1 ≃ₗ[A]
        KaehlerDifferential R A × (A ⧸ Ideal.span ({algebraMap R A q} : Set A)),
      (∀ ω, e (toLogKaehler R A PUnit.{1} (Multiplicative ℕ)
          (divisorLogMap (algebraMap R A q)) 1 ω) = (ω, 0)) ∧
      e (dlog R A PUnit.{1} (Multiplicative ℕ)
          (divisorLogMap (algebraMap R A q)) 1 (Multiplicative.ofAdd 1)) = (0, 1)) ∧
    (algebraMap R A q) • dlog R A PUnit.{1} (Multiplicative ℕ)
        (divisorLogMap (algebraMap R A q)) 1 (Multiplicative.ofAdd 1) = 0 ∧
    (¬ IsUnit (algebraMap R A q) →
      dlog R A PUnit.{1} (Multiplicative ℕ)
          (divisorLogMap (algebraMap R A q)) 1 (Multiplicative.ofAdd 1) ≠ 0 ∧
      ¬ Function.Surjective (toLogKaehler R A PUnit.{1} (Multiplicative ℕ)
          (divisorLogMap (algebraMap R A q)) 1)) := by
  let I : Ideal A := Ideal.span ({algebraMap R A q} : Set A)
  let K := logKaehlerRelSubmodule R A PUnit.{1} (Multiplicative ℕ)
    (divisorLogMap (algebraMap R A q)) 1
  let lin2 : (Multiplicative ℕ →₀ A) →ₗ[A] (A ⧸ I) :=
    Finsupp.linearCombination A (fun n : Multiplicative ℕ =>
      (Ideal.Quotient.mk I) ((Multiplicative.toAdd n : ℕ) : A))
  let toProd : (KaehlerDifferential R A × (Multiplicative ℕ →₀ A)) →ₗ[A]
      (KaehlerDifferential R A × (A ⧸ I)) :=
    LinearMap.prodMap LinearMap.id lin2
  let fwd : LogKaehlerDifferential R A PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (algebraMap R A q)) 1 →ₗ[A]
      KaehlerDifferential R A × (A ⧸ I) :=
    Submodule.liftQ K toProd (by
      change logKaehlerRelSubmodule R A PUnit.{1} (Multiplicative ℕ)
        (divisorLogMap (algebraMap R A q)) 1 ≤ LinearMap.ker toProd
      rw [logKaehlerRelSubmodule, Submodule.span_le]
      rintro x ((⟨⟨m₁, m₂⟩, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩)
      · change toProd (0, Finsupp.single (m₁ * m₂) 1 - Finsupp.single m₁ 1 - Finsupp.single m₂ 1) = 0
        apply Prod.ext
        · simp [toProd]
        · simp [toProd, lin2, map_sub, toAdd_mul, Nat.cast_add]
      · change toProd (KaehlerDifferential.D R A ((algebraMap R A q) ^ Multiplicative.toAdd m),
            -Finsupp.single m ((algebraMap R A q) ^ Multiplicative.toAdd m)) = 0
        apply Prod.ext
        · simp only [toProd, LinearMap.prodMap_apply, LinearMap.id_apply, Prod.fst_zero]
          rw [← map_pow]
          exact Derivation.map_algebraMap _ _
        · simp only [toProd, LinearMap.prodMap_apply, map_neg, Finsupp.linearCombination_single,
            lin2, Prod.snd_zero, neg_eq_zero]
          cases hm : Multiplicative.toAdd m with
          | zero => simp
          | succ k =>
            have hmem : (algebraMap R A q) ^ (k + 1) ∈ I := by
              rw [pow_succ']
              exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
            have hzero : Ideal.Quotient.mk I ((algebraMap R A q) ^ (k + 1)) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr hmem
            change ((algebraMap R A q) ^ (k + 1)) • Ideal.Quotient.mk I ((k + 1 : ℕ) : A) = 0
            rw [Algebra.smul_def]
            change Ideal.Quotient.mk I ((algebraMap R A q) ^ (k + 1)) * _ = 0
            rw [hzero, zero_mul]
      · change toProd (0, Finsupp.single (1 : Multiplicative ℕ) 1) = 0
        apply Prod.ext
        · simp [toProd]
        · simp [toProd, lin2])
  let δ1 : LogKaehlerDifferential R A PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (algebraMap R A q)) 1 :=
    dlog R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1
      (Multiplicative.ofAdd 1)
  have hqδ : (algebraMap R A q) • δ1 = 0 := by
    have hmem : (KaehlerDifferential.D R A (divisorLogMap (algebraMap R A q) (Multiplicative.ofAdd 1)),
        -Finsupp.single (Multiplicative.ofAdd 1)
          (divisorLogMap (algebraMap R A q) (Multiplicative.ofAdd 1))) ∈ K :=
      Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_right _
        ⟨Multiplicative.ofAdd 1, rfl⟩))
    simp only [divisorLogMap, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, pow_one,
      Derivation.map_algebraMap] at hmem
    have hmem' := Submodule.neg_mem K hmem
    have heq : (algebraMap R A q) • ((0 : KaehlerDifferential R A),
        Finsupp.single (Multiplicative.ofAdd 1) (1 : A)) =
        -((0 : KaehlerDifferential R A),
          -Finsupp.single (Multiplicative.ofAdd 1) (algebraMap R A q)) := by
      apply Prod.ext
      · simp
      · change (algebraMap R A q) • Finsupp.single (Multiplicative.ofAdd 1) (1 : A) =
          -(-Finsupp.single (Multiplicative.ofAdd 1) (algebraMap R A q))
        rw [neg_neg, Finsupp.smul_single, smul_eq_mul, mul_one]
    change Submodule.Quotient.mk ((algebraMap R A q) • ((0 : KaehlerDifferential R A),
      Finsupp.single (Multiplicative.ofAdd 1) (1 : A))) = 0
    rw [Submodule.Quotient.mk_eq_zero, heq]
    exact hmem'
  let qMap : (A ⧸ I) →ₗ[A]
      LogKaehlerDifferential R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1 :=
    Submodule.liftQ I ((LinearMap.id (R := A) (M := A)).smulRight δ1) (by
      change Ideal.span ({algebraMap R A q} : Set A) ≤ _
      rw [Submodule.span_le]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [hqδ])
  let bwd : (KaehlerDifferential R A × (A ⧸ I)) →ₗ[A]
      LogKaehlerDifferential R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1 :=
    (toLogKaehler R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1).coprod qMap
  have hdlog_nat : ∀ n : ℕ,
      dlog R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1
        (Multiplicative.ofAdd n) = (n : A) • δ1 := by
    intro n
    induction n with
    | zero =>
      have h1 : ((0 : KaehlerDifferential R A),
          Finsupp.single (1 : Multiplicative ℕ) 1) ∈ K :=
        Submodule.subset_span (Set.mem_union_right _ ⟨PUnit.unit, rfl⟩)
      simp only [dlog, Nat.cast_zero, zero_smul]
      change Submodule.Quotient.mk ((0 : KaehlerDifferential R A),
        Finsupp.single (1 : Multiplicative ℕ) 1) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact h1
    | succ k ih =>
      have hadd : ((0 : KaehlerDifferential R A),
          Finsupp.single (Multiplicative.ofAdd k * Multiplicative.ofAdd 1) (1 : A) -
          Finsupp.single (Multiplicative.ofAdd k) 1 -
          Finsupp.single (Multiplicative.ofAdd 1) 1) ∈ K :=
        Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_left _
          ⟨(Multiplicative.ofAdd k, Multiplicative.ofAdd 1), rfl⟩))
      have hq : dlog R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1
            (Multiplicative.ofAdd (k + 1)) -
          dlog R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1
            (Multiplicative.ofAdd k) - δ1 = 0 := by
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        simpa [ofAdd_add] using hadd
      have hq' : dlog R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1
            (Multiplicative.ofAdd (k + 1)) =
          dlog R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1
            (Multiplicative.ofAdd k) + δ1 := by
        rw [← sub_eq_zero, sub_add_eq_sub_sub]; exact hq
      rw [hq', ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  let e : LogKaehlerDifferential R A PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (algebraMap R A q)) 1 ≃ₗ[A]
      KaehlerDifferential R A × (A ⧸ I) :=
    LinearEquiv.ofLinearMap fwd bwd
      (by
        apply LinearMap.ext
        rintro ⟨ω, y⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        change fwd (toLogKaehler _ _ _ _ _ _ ω + qMap (Ideal.Quotient.mk I a)) =
          (ω, Ideal.Quotient.mk I a)
        rw [map_add]
        have h1 : fwd (toLogKaehler R A PUnit.{1} (Multiplicative ℕ)
            (divisorLogMap (algebraMap R A q)) 1 ω) = (ω, 0) := by
          simp [fwd, toLogKaehler, toProd]
        have h2 : fwd (qMap (Ideal.Quotient.mk I a)) = (0, Ideal.Quotient.mk I a) := by
          have hqa : qMap (Ideal.Quotient.mk I a) = a • δ1 := rfl
          rw [hqa, map_smul]
          apply Prod.ext
          · simp [fwd, δ1, dlog, toProd]
          · simp [fwd, δ1, dlog, toProd, lin2, Algebra.smul_def]
        rw [h1, h2]
        apply Prod.ext <;> simp)
      (by
        apply Submodule.linearMap_qext K
        apply LinearMap.ext
        rintro ⟨ω, g⟩
        have hsplit : (ω, g) = (ω, 0) + (0, g) := by ext <;> simp
        rw [hsplit]
        clear hsplit
        change bwd (fwd (Submodule.Quotient.mk ((ω, 0) + (0, g)))) =
          Submodule.Quotient.mk ((ω, 0) + (0, g))
        rw [Submodule.Quotient.mk_add, map_add, map_add]
        congr 1
        · simp [fwd, bwd, toLogKaehler, toProd]
        · clear ω
          induction g using Finsupp.induction_linear with
          | zero =>
            change bwd (fwd 0) = 0
            simp
          | add g₁ g₂ ih₁ ih₂ =>
            have : ((0 : KaehlerDifferential R A), g₁ + g₂) = (0, g₁) + (0, g₂) := by
              ext <;> simp
            rw [this, Submodule.Quotient.mk_add, map_add, map_add, ih₁, ih₂]
          | single m a =>
            have hsm : ((0 : KaehlerDifferential R A), Finsupp.single m a) =
                a • ((0 : KaehlerDifferential R A), Finsupp.single m (1 : A)) := by
              ext <;> simp [Finsupp.smul_single]
            rw [hsm, Submodule.Quotient.mk_smul, map_smul, map_smul]
            congr 1
            have hm : Submodule.Quotient.mk (p := K)
                ((0 : KaehlerDifferential R A), Finsupp.single m (1 : A)) =
                dlog R A PUnit.{1} (Multiplicative ℕ) (divisorLogMap (algebraMap R A q)) 1 m := rfl
            rw [hm]
            have : m = Multiplicative.ofAdd (Multiplicative.toAdd m) := (ofAdd_toAdd m).symm
            rw [this, hdlog_nat]
            have hf : fwd (((Multiplicative.toAdd m : ℕ) : A) • δ1) =
                (0, Ideal.Quotient.mk I ((Multiplicative.toAdd m : ℕ) : A)) := by
              rw [map_smul]
              apply Prod.ext
              · simp [fwd, δ1, dlog, toProd]
              · simp [fwd, δ1, dlog, toProd, lin2, Algebra.smul_def]
            rw [hf]
            change toLogKaehler _ _ _ _ _ _ 0 + qMap (Ideal.Quotient.mk I _) = _
            rw [map_zero, zero_add]
            rfl)
  have he_to : ∀ ω, e (toLogKaehler R A PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (algebraMap R A q)) 1 ω) = (ω, 0) := fun ω => by
    change fwd (toLogKaehler R A PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (algebraMap R A q)) 1 ω) = (ω, 0)
    simp [fwd, toLogKaehler, toProd]
  have he_δ : e δ1 = (0, 1) := by
    change fwd δ1 = (0, 1)
    apply Prod.ext
    · simp [fwd, δ1, dlog, toProd]
    · simp [fwd, δ1, dlog, toProd, lin2]
  refine ⟨⟨e, he_to, he_δ⟩, hqδ, ?_⟩
  intro hnu
  have h1ne : (1 : A ⧸ I) ≠ 0 := by
    intro h0
    have hmem : (1 : A) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnu ⟨⟨algebraMap R A q, c, hc.symm, by rw [mul_comm]; exact hc.symm⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · intro h0
    apply h1ne
    have := congr_arg (fun z => (e z).2) h0
    rw [he_δ, map_zero] at this
    exact this
  · intro hsurj
    obtain ⟨ω, hω⟩ := hsurj δ1
    apply h1ne
    have := congr_arg (fun z => (e z).2) hω
    rw [he_to, he_δ] at this
    exact this.symm

private lemma poly_cusp_logKaehler_equiv (k : Type u) [CommRing k] :
    ∃ e : LogKaehlerDifferential k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
          (divisorLogMap (Polynomial.X : Polynomial k)) 1 ≃ₗ[Polynomial k] Polynomial k,
      e (dlog k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
          (divisorLogMap (Polynomial.X : Polynomial k)) 1 (Multiplicative.ofAdd 1)) = 1 ∧
      e (toLogKaehler k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
          (divisorLogMap (Polynomial.X : Polynomial k)) 1
          (KaehlerDifferential.D k (Polynomial k) Polynomial.X)) = Polynomial.X := by
  let K := logKaehlerRelSubmodule k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
    (divisorLogMap (Polynomial.X : Polynomial k)) 1
  let map2 : (Multiplicative ℕ →₀ Polynomial k) →ₗ[Polynomial k] Polynomial k :=
    Finsupp.linearCombination (Polynomial k)
      (fun n : Multiplicative ℕ => ((Multiplicative.toAdd n : ℕ) : Polynomial k))
  let toP : (KaehlerDifferential k (Polynomial k) × (Multiplicative ℕ →₀ Polynomial k)) →ₗ[Polynomial k]
      Polynomial k :=
    { toFun := fun x => Polynomial.X * KaehlerDifferential.polynomialEquiv k x.1 + map2 x.2
      map_add' := fun x y => by
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        ring
      map_smul' := fun r x => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_eq_mul]
        ring }
  let fwd : LogKaehlerDifferential k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (Polynomial.X : Polynomial k)) 1 →ₗ[Polynomial k] Polynomial k :=
    Submodule.liftQ K toP (by
      dsimp only [K, logKaehlerRelSubmodule]
      rw [Submodule.span_le]
      rintro x ((⟨⟨m₁, m₂⟩, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩)
      · change Polynomial.X * KaehlerDifferential.polynomialEquiv k 0 +
            map2 (Finsupp.single (m₁ * m₂) 1 - Finsupp.single m₁ 1 - Finsupp.single m₂ 1) = 0
        simp [map2, map_sub, toAdd_mul, Nat.cast_add]
      · change Polynomial.X * KaehlerDifferential.polynomialEquiv k
            (KaehlerDifferential.D k (Polynomial k)
              ((Polynomial.X : Polynomial k) ^ Multiplicative.toAdd m)) +
            map2 (-Finsupp.single m ((Polynomial.X : Polynomial k) ^ Multiplicative.toAdd m)) = 0
        have hD : KaehlerDifferential.polynomialEquiv k
            (KaehlerDifferential.D k (Polynomial k)
              ((Polynomial.X : Polynomial k) ^ Multiplicative.toAdd m)) =
            Polynomial.derivative ((Polynomial.X : Polynomial k) ^ Multiplicative.toAdd m) :=
          KaehlerDifferential.polynomialEquiv_D k _
        have h2 : map2 (-Finsupp.single m ((Polynomial.X : Polynomial k) ^ Multiplicative.toAdd m)) =
            -(((Polynomial.X : Polynomial k) ^ Multiplicative.toAdd m) *
              ((Multiplicative.toAdd m : ℕ) : Polynomial k)) := by
          simp [map2, smul_eq_mul]
        rw [hD, h2, Polynomial.derivative_X_pow]
        cases Multiplicative.toAdd m with
        | zero => simp
        | succ n =>
          simp only [Nat.add_one_sub_one, pow_succ', map_natCast]
          ring
      · change Polynomial.X * KaehlerDifferential.polynomialEquiv k 0 +
            map2 (Finsupp.single (1 : Multiplicative ℕ) 1) = 0
        simp [map2])
  let δX : LogKaehlerDifferential k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (Polynomial.X : Polynomial k)) 1 :=
    dlog k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (Polynomial.X : Polynomial k)) 1 (Multiplicative.ofAdd 1)
  let bwd : Polynomial k →ₗ[Polynomial k]
      LogKaehlerDifferential k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
        (divisorLogMap (Polynomial.X : Polynomial k)) 1 :=
    (LinearMap.id (R := Polynomial k) (M := Polynomial k)).smulRight δX
  have hdX : toLogKaehler k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (Polynomial.X : Polynomial k)) 1
      (KaehlerDifferential.D k (Polynomial k) Polynomial.X) =
      (Polynomial.X : Polynomial k) • δX := by
    have hmem : (KaehlerDifferential.D k (Polynomial k) ((Polynomial.X : Polynomial k) ^ 1),
        -Finsupp.single (Multiplicative.ofAdd 1) ((Polynomial.X : Polynomial k) ^ 1)) ∈ K :=
      Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_right _
        ⟨Multiplicative.ofAdd 1, rfl⟩))
    rw [pow_one] at hmem
    change Submodule.Quotient.mk (KaehlerDifferential.D k (Polynomial k) Polynomial.X, 0) =
      Submodule.Quotient.mk ((Polynomial.X : Polynomial k) • (0, Finsupp.single (Multiplicative.ofAdd 1) 1))
    rw [Submodule.Quotient.eq]
    have heq : (KaehlerDifferential.D k (Polynomial k) Polynomial.X,
          (0 : Multiplicative ℕ →₀ Polynomial k)) -
        (Polynomial.X : Polynomial k) • (0, Finsupp.single (Multiplicative.ofAdd 1) (1 : Polynomial k)) =
        (KaehlerDifferential.D k (Polynomial k) Polynomial.X,
          -Finsupp.single (Multiplicative.ofAdd 1) (Polynomial.X : Polynomial k)) := by
      apply Prod.ext
      · simp
      · simp only [Prod.snd_sub, Prod.smul_snd, zero_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [heq]
    exact hmem
  have hdlog_nat : ∀ n : ℕ,
      dlog k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
        (divisorLogMap (Polynomial.X : Polynomial k)) 1
        (Multiplicative.ofAdd n) = (n : Polynomial k) • δX := by
    intro n
    induction n with
    | zero =>
      have h1 : ((0 : KaehlerDifferential k (Polynomial k)),
          Finsupp.single (1 : Multiplicative ℕ) (1 : Polynomial k)) ∈ K :=
        Submodule.subset_span (Set.mem_union_right _ ⟨PUnit.unit, rfl⟩)
      simp only [dlog, Nat.cast_zero, zero_smul]
      change Submodule.Quotient.mk ((0 : KaehlerDifferential k (Polynomial k)),
        Finsupp.single (1 : Multiplicative ℕ) 1) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact h1
    | succ m ih =>
      have hadd : ((0 : KaehlerDifferential k (Polynomial k)),
          Finsupp.single (Multiplicative.ofAdd m * Multiplicative.ofAdd 1) (1 : Polynomial k) -
          Finsupp.single (Multiplicative.ofAdd m) 1 -
          Finsupp.single (Multiplicative.ofAdd 1) 1) ∈ K :=
        Submodule.subset_span (Set.mem_union_left _ (Set.mem_union_left _
          ⟨(Multiplicative.ofAdd m, Multiplicative.ofAdd 1), rfl⟩))
      have hq : dlog k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
            (divisorLogMap (Polynomial.X : Polynomial k)) 1 (Multiplicative.ofAdd (m + 1)) -
          dlog k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
            (divisorLogMap (Polynomial.X : Polynomial k)) 1 (Multiplicative.ofAdd m) - δX = 0 := by
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        simpa [ofAdd_add] using hadd
      have hq' : dlog k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
            (divisorLogMap (Polynomial.X : Polynomial k)) 1 (Multiplicative.ofAdd (m + 1)) =
          dlog k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
            (divisorLogMap (Polynomial.X : Polynomial k)) 1 (Multiplicative.ofAdd m) + δX := by
        rw [← sub_eq_zero, sub_add_eq_sub_sub]; exact hq
      rw [hq', ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have hfwd_δ : fwd δX = 1 := by
    change Polynomial.X * KaehlerDifferential.polynomialEquiv k 0 +
      map2 (Finsupp.single (Multiplicative.ofAdd 1) 1) = 1
    simp [map2]
  have hfwd_dX : fwd (toLogKaehler k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (Polynomial.X : Polynomial k)) 1
      (KaehlerDifferential.D k (Polynomial k) Polynomial.X)) = Polynomial.X := by
    change Polynomial.X * KaehlerDifferential.polynomialEquiv k
      (KaehlerDifferential.D k (Polynomial k) Polynomial.X) + map2 0 = Polynomial.X
    have hD : KaehlerDifferential.polynomialEquiv k
        (KaehlerDifferential.D k (Polynomial k) Polynomial.X) = 1 := by
      rw [KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X]
    rw [hD, map_zero, add_zero, mul_one]
  let e : LogKaehlerDifferential k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
      (divisorLogMap (Polynomial.X : Polynomial k)) 1 ≃ₗ[Polynomial k] Polynomial k :=
    LinearEquiv.ofLinearMap fwd bwd
      (by
        apply LinearMap.ext
        intro p
        change fwd (p • δX) = p
        rw [map_smul, hfwd_δ, smul_eq_mul, mul_one])
      (by
        apply Submodule.linearMap_qext K
        apply LinearMap.ext
        rintro ⟨ω, g⟩
        have hsplit : (ω, g) = (ω, 0) + (0, g) := by ext <;> simp
        rw [hsplit]
        clear hsplit
        change bwd (fwd (Submodule.Quotient.mk ((ω, 0) + (0, g)))) =
          Submodule.Quotient.mk ((ω, 0) + (0, g))
        rw [Submodule.Quotient.mk_add, map_add, map_add]
        congr 1
        · have hω : ω = (KaehlerDifferential.polynomialEquiv k ω) •
              KaehlerDifferential.D k (Polynomial k) Polynomial.X :=
            ((KaehlerDifferential.polynomialEquiv k).symm_apply_apply ω).symm
          rw [hω]
          have hsm : ((KaehlerDifferential.polynomialEquiv k ω) •
              KaehlerDifferential.D k (Polynomial k) Polynomial.X,
              (0 : Multiplicative ℕ →₀ Polynomial k)) =
              (KaehlerDifferential.polynomialEquiv k ω) •
              (KaehlerDifferential.D k (Polynomial k) Polynomial.X, 0) := by
            ext <;> simp
          rw [hsm, Submodule.Quotient.mk_smul, map_smul, map_smul]
          congr 1
          change bwd (fwd (toLogKaehler k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
            (divisorLogMap (Polynomial.X : Polynomial k)) 1
            (KaehlerDifferential.D k (Polynomial k) Polynomial.X))) = _
          rw [hfwd_dX]
          exact hdX.symm
        · clear ω
          induction g using Finsupp.induction_linear with
          | zero =>
            change bwd (fwd 0) = 0
            simp
          | add g₁ g₂ ih₁ ih₂ =>
            have : ((0 : KaehlerDifferential k (Polynomial k)), g₁ + g₂) = (0, g₁) + (0, g₂) := by
              ext <;> simp
            rw [this, Submodule.Quotient.mk_add, map_add, map_add, ih₁, ih₂]
          | single m a =>
            have hsm : ((0 : KaehlerDifferential k (Polynomial k)), Finsupp.single m a) =
                a • ((0 : KaehlerDifferential k (Polynomial k)), Finsupp.single m (1 : Polynomial k)) := by
              ext <;> simp [Finsupp.smul_single]
            rw [hsm, Submodule.Quotient.mk_smul, map_smul, map_smul]
            congr 1
            have hm : Submodule.Quotient.mk (p := K)
                ((0 : KaehlerDifferential k (Polynomial k)), Finsupp.single m (1 : Polynomial k)) =
                dlog k (Polynomial k) PUnit.{1} (Multiplicative ℕ)
                  (divisorLogMap (Polynomial.X : Polynomial k)) 1 m := rfl
            rw [hm]
            have : m = Multiplicative.ofAdd (Multiplicative.toAdd m) := (ofAdd_toAdd m).symm
            rw [this, hdlog_nat, map_smul, hfwd_δ, smul_eq_mul, mul_one]
            rfl)
  exact ⟨e, hfwd_δ, hfwd_dX⟩

end Part1LogKaehler

/-! ### Part 2: Global scheme-theoretic sheaf comparison -/

section Part2SheafComparison

private lemma evalAtSection_left_inv
    {X G : Scheme.{u}} (π : G ⟶ X) (e : X ⟶ G) (he : e ≫ π = 𝟙 X)
    (ℱ : G.Modules)
    (τ : (Scheme.Modules.pullback π).obj ((Scheme.Modules.pullback e).obj ℱ) ≅ ℱ)
    (hnorm : (Scheme.Modules.pullback e).map τ.hom =
      (sectionPullbackIso π e he).hom.app ((Scheme.Modules.pullback e).obj ℱ)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _ τ.hom) ≫
      evalAtSection π e he ℱ = 𝟙 ((Scheme.Modules.pullback e).obj ℱ) := by
  let ℒ : X.Modules := (Scheme.Modules.pullback e).obj ℱ
  let adjπ := Scheme.Modules.pullbackPushforwardAdjunction π
  let adje := Scheme.Modules.pullbackPushforwardAdjunction e
  rw [Adjunction.homEquiv_unit]
  dsimp only [evalAtSection]
  have hnat : τ.hom ≫ adje.unit.app ℱ =
      adje.unit.app ((Scheme.Modules.pullback π).obj ℒ) ≫
        (Scheme.Modules.pushforward e).map ((Scheme.Modules.pullback e).map τ.hom) :=
    adje.unit.naturality τ.hom
  rw [Category.assoc, ← Functor.map_comp_assoc, hnat, Functor.map_comp_assoc, hnorm]
  have h1 : adjπ.unit.app ℒ ≫
      (Scheme.Modules.pushforward π).map (adje.unit.app ((Scheme.Modules.pullback π).obj ℒ)) ≫
      (Scheme.Modules.pushforward π).map
        ((Scheme.Modules.pushforward e).map ((sectionPullbackIso π e he).hom.app ℒ)) =
      (adjπ.comp adje).homEquiv ℒ ℒ ((sectionPullbackIso π e he).hom.app ℒ) := by
    rw [Adjunction.homEquiv_unit]
    simp [Adjunction.comp_unit, Category.assoc]
  rw [← Category.assoc, ← Category.assoc]
  have h1' : (adjπ.unit.app ℒ ≫
      (Scheme.Modules.pushforward π).map (adje.unit.app ((Scheme.Modules.pullback π).obj ℒ))) ≫
      (Scheme.Modules.pushforward π).map
        ((Scheme.Modules.pushforward e).map ((sectionPullbackIso π e he).hom.app ℒ)) =
      (adjπ.comp adje).homEquiv ℒ ℒ ((sectionPullbackIso π e he).hom.app ℒ) := by
    rw [Category.assoc, h1]
  rw [h1']
  have h2 := Adjunction.homEquiv_leftAdjointUniq_hom_app (adjπ.comp adje)
    (Adjunction.id.ofNatIsoRight (sectionPushforwardIso π e he).symm) ℒ
  dsimp only [Functor.id_obj] at h2
  change ((adjπ.comp adje).homEquiv ℒ ℒ
      (((adjπ.comp adje).leftAdjointUniq
        (Adjunction.id.ofNatIsoRight (sectionPushforwardIso π e he).symm)).hom.app ℒ)) ≫
      (sectionPushforwardIso π e he).hom.app ℒ = 𝟙 ℒ
  rw [h2]
  simp [Adjunction.ofNatIsoRight]

private lemma opensMap_final {X G : Scheme.{u}} (π : G ⟶ X) : (Opens.map π.base).Final := by
  constructor
  intro W
  let t : StructuredArrow W (Opens.map π.base) :=
    StructuredArrow.mk (Y := (⊤ : X.Opens)) (homOfLE le_top)
  let : ∀ Y : StructuredArrow W (Opens.map π.base), Unique (Y ⟶ t) := fun Y =>
    { default := StructuredArrow.homMk (homOfLE le_top) rfl
      uniq := fun f => by ext; apply Subsingleton.elim }
  have : HasTerminal (StructuredArrow W (Opens.map π.base)) := hasTerminal_of_unique t
  exact isConnected_of_hasTerminal _

private lemma pi_app_bijective
    {X G U G_U : Scheme.{u}}
    (π : G ⟶ X) (e : X ⟶ G) (j : U ⟶ X) (j_G : G_U ⟶ G) (π_U : G_U ⟶ U)
    (he : e ≫ π = 𝟙 X)
    [Flat π] [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    (hpb : IsPullback j_G π_U π j)
    (hU : ∀ W : U.Opens, Function.Bijective (π_U.app W))
    (V : X.Opens) :
    Function.Bijective (π.app V) := by
  have : IsSchemeTheoreticallyDominant j_G := IsSchemeTheoreticallyDominant.of_isPullback hpb.flip
  have : QuasiCompact j_G := MorphismProperty.of_isPullback hpb.flip inferInstance
  have heV : V ≤ e ⁻¹ᵁ (π ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, he]
    exact le_rfl
  have hleft : ∀ r : Γ(X, V), e.appLE (π ⁻¹ᵁ V) V heV (π.app V r) = r := by
    intro r
    have h1 : π.app V ≫ e.appLE (π ⁻¹ᵁ V) V heV =
        (e ≫ π).appLE V V (by rw [he]; exact le_rfl) := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    have h2 : (e ≫ π).appLE V V (by rw [he]; exact le_rfl) =
        Scheme.Hom.appLE (𝟙 X) V V le_rfl := by
      congr 1
    rw [← ConcreteCategory.comp_apply, h1, h2]
    change (X.presheaf.map (homOfLE (le_rfl : V ≤ V)).op) r = r
    have hhom : homOfLE (le_rfl : V ≤ V) = 𝟙 V := rfl
    rw [hhom, op_id, X.presheaf.map_id]
    rfl
  constructor
  · intro r₁ r₂ h
    have := congr_arg (e.appLE (π ⁻¹ᵁ V) V heV) h
    simpa [hleft] using this
  · intro f
    refine ⟨e.appLE (π ⁻¹ᵁ V) V heV f, ?_⟩
    apply j_G.app_injective (π ⁻¹ᵁ V)
    have hW : j_G ⁻¹ᵁ (π ⁻¹ᵁ V) = π_U ⁻¹ᵁ (j ⁻¹ᵁ V) := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hpb.w]
    let e_U : U ⟶ G_U := hpb.lift (j ≫ e) (𝟙 U)
      (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])
    have heU_jG : e_U ≫ j_G = j ≫ e := hpb.lift_fst _ _ _
    have heU_πU : e_U ≫ π_U = 𝟙 U := hpb.lift_snd _ _ _
    let fU : Γ(G_U, π_U ⁻¹ᵁ (j ⁻¹ᵁ V)) :=
      G_U.presheaf.map (eqToHom hW.symm).op (j_G.app (π ⁻¹ᵁ V) f)
    obtain ⟨u, hu⟩ := (hU (j ⁻¹ᵁ V)).2 fU
    have heUW : j ⁻¹ᵁ V ≤ e_U ⁻¹ᵁ (π_U ⁻¹ᵁ (j ⁻¹ᵁ V)) := by
      rw [← Scheme.Hom.comp_preimage, heU_πU]
      exact le_rfl
    have hu_eq : u = j.app V (e.appLE (π ⁻¹ᵁ V) V heV f) := by
      have h1 : e_U.appLE (π_U ⁻¹ᵁ (j ⁻¹ᵁ V)) (j ⁻¹ᵁ V) heUW (π_U.app (j ⁻¹ᵁ V) u) = u := by
        have hcomp : π_U.app (j ⁻¹ᵁ V) ≫ e_U.appLE (π_U ⁻¹ᵁ (j ⁻¹ᵁ V)) (j ⁻¹ᵁ V) heUW =
            (e_U ≫ π_U).appLE (j ⁻¹ᵁ V) (j ⁻¹ᵁ V) (by rw [heU_πU]; exact le_rfl) := by
          rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
        have hcomp2 : (e_U ≫ π_U).appLE (j ⁻¹ᵁ V) (j ⁻¹ᵁ V) (by rw [heU_πU]; exact le_rfl) =
            Scheme.Hom.appLE (𝟙 U) (j ⁻¹ᵁ V) (j ⁻¹ᵁ V) le_rfl := by
          congr 1
        rw [← ConcreteCategory.comp_apply, hcomp, hcomp2]
        change (U.presheaf.map (homOfLE (le_rfl : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ V)).op) u = u
        have hhom : homOfLE (le_rfl : j ⁻¹ᵁ V ≤ j ⁻¹ᵁ V) = 𝟙 (j ⁻¹ᵁ V) := rfl
        rw [hhom, op_id, U.presheaf.map_id]
        rfl
      rw [← h1, hu]
      have hle_ejG : j ⁻¹ᵁ V ≤ (e_U ≫ j_G) ⁻¹ᵁ (π ⁻¹ᵁ V) := by
        rw [Scheme.Hom.comp_preimage, hW]; exact heUW
      have h2 : j_G.app (π ⁻¹ᵁ V) ≫ G_U.presheaf.map (eqToHom hW.symm).op ≫
          e_U.appLE (π_U ⁻¹ᵁ (j ⁻¹ᵁ V)) (j ⁻¹ᵁ V) heUW =
          (e_U ≫ j_G).appLE (π ⁻¹ᵁ V) (j ⁻¹ᵁ V) hle_ejG := by
        rw [Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      have hle_je : j ⁻¹ᵁ V ≤ (j ≫ e) ⁻¹ᵁ (π ⁻¹ᵁ V) := by
        rw [← heU_jG]; exact hle_ejG
      have h3 : (j ≫ e).appLE (π ⁻¹ᵁ V) (j ⁻¹ᵁ V) hle_je =
          e.appLE (π ⁻¹ᵁ V) V heV ≫ j.app V := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      have h2' := congr_arg (fun φ => φ f) h2
      have h3' := congr_arg (fun φ => φ f) h3
      simp only [ConcreteCategory.comp_apply] at h2' h3'
      change e_U.appLE (π_U ⁻¹ᵁ (j ⁻¹ᵁ V)) (j ⁻¹ᵁ V) heUW
        (G_U.presheaf.map (eqToHom hW.symm).op (j_G.app (π ⁻¹ᵁ V) f)) = _
      rw [h2']
      have h4 : (e_U ≫ j_G).appLE (π ⁻¹ᵁ V) (j ⁻¹ᵁ V) hle_ejG =
          (j ≫ e).appLE (π ⁻¹ᵁ V) (j ⁻¹ᵁ V) hle_je := by
        congr 1
      rw [h4, h3']
    have hcomp_eq : π.app V ≫ j_G.app (π ⁻¹ᵁ V) ≫ G_U.presheaf.map (eqToHom hW.symm).op =
        j.app V ≫ π_U.app (j ⁻¹ᵁ V) := by
      have hL : (j_G ≫ π).appLE V (π_U ⁻¹ᵁ (j ⁻¹ᵁ V)) (by rw [Scheme.Hom.comp_preimage, hW]) =
          π.app V ≫ j_G.app (π ⁻¹ᵁ V) ≫ G_U.presheaf.map (eqToHom hW.symm).op := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map,
          Scheme.Hom.appLE_comp_appLE]
      have hR : (π_U ≫ j).appLE V (π_U ⁻¹ᵁ (j ⁻¹ᵁ V)) (by rw [Scheme.Hom.comp_preimage]) =
          j.app V ≫ π_U.app (j ⁻¹ᵁ V) := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      rw [← hL, ← hR]
      congr 1
      exact hpb.w
    have hfin : G_U.presheaf.map (eqToHom hW.symm).op
        (j_G.app (π ⁻¹ᵁ V) (π.app V (e.appLE (π ⁻¹ᵁ V) V heV f))) =
        G_U.presheaf.map (eqToHom hW.symm).op (j_G.app (π ⁻¹ᵁ V) f) := by
      have := congr_arg (fun φ => φ (e.appLE (π ⁻¹ᵁ V) V heV f)) hcomp_eq
      simp only [ConcreteCategory.comp_apply] at this
      rw [this, ← hu_eq, hu]
    exact (ConcreteCategory.bijective_of_isIso (G_U.presheaf.map (eqToHom hW.symm).op)).1 hfin

private lemma isIso_unit_app_unit {X G : Scheme.{u}} (π : G ⟶ X)
    (hπ : ∀ V : X.Opens, Function.Bijective (π.app V)) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app
      (SheafOfModules.unit X.ringCatSheaf : X.Modules)) := by
  have : (Opens.map π.base).Final := opensMap_final π
  let unitX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let unitG : G.Modules := SheafOfModules.unit G.ringCatSheaf
  let u : unitX ⟶ (Scheme.Modules.pushforward π).obj unitG :=
    SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom
  have h1 : IsIso u := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hπ V
  let p : (Scheme.Modules.pullback π).obj unitX ⟶ unitG :=
    ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _).symm u
  have hp_iso : IsIso p := by
    let S : Sheaf (Opens.grothendieckTopology X) RingCat.{u} := X.ringCatSheaf
    let R : Sheaf (Opens.grothendieckTopology G) RingCat.{u} := G.ringCatSheaf
    let φ : S ⟶ ((Opens.map π.base).sheafPushforwardContinuous RingCat.{u} _ _).obj R :=
      π.toRingCatSheafHom
    have : (SheafOfModules.pushforward φ).IsRightAdjoint :=
      inferInstanceAs (Scheme.Modules.pushforward π).IsRightAdjoint
    have hp_raw : IsIso (SheafOfModules.pullbackObjUnitToUnit φ) := inferInstance
    exact hp_raw
  have h3 : (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app unitX ≫
      (Scheme.Modules.pushforward π).map p = u := by
    change (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _ p = u
    exact Equiv.apply_symm_apply _ u
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app unitX ≫
      (Scheme.Modules.pushforward π).map p) := by
    rw [h3]; exact h1
  exact IsIso.of_isIso_comp_right
    ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app unitX)
    ((Scheme.Modules.pushforward π).map p)

private lemma isIso_restrict_unit_app {X G : Scheme.{u}} (π : G ⟶ X) (V : X.Opens) (ℒ : X.Modules)
    (hπ : ∀ W : X.Opens, Function.Bijective (π.app W))
    (htriv : Scheme.Modules.restrict ℒ V.ι ≅
      (SheafOfModules.unit V.toScheme.ringCatSheaf : V.toScheme.Modules)) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map
      ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app ℒ)) := by
  let π_V : (π ⁻¹ᵁ V).toScheme ⟶ V.toScheme := π ∣_ V
  have hcomm : π_V ≫ V.ι = (π ⁻¹ᵁ V).ι ≫ π := morphismRestrict_ι π V
  have hπV : ∀ W : V.toScheme.Opens, Function.Bijective (π_V.app W) := by
    intro W
    rw [morphismRestrict_app π V W]
    have hb2 : Function.Bijective (π.app (V.ι ''ᵁ W)) := hπ (V.ι ''ᵁ W)
    have hb3 : Function.Bijective
        (G.presheaf.map (eqToHom (image_morphismRestrict_preimage π V W)).op) := by
      rw [eqToHom_op]; exact ConcreteCategory.bijective_of_isIso _
    exact hb3.comp hb2
  let adjπ := Scheme.Modules.pullbackPushforwardAdjunction π
  let adjπV := Scheme.Modules.pullbackPushforwardAdjunction π_V
  let adjV := Scheme.Modules.restrictAdjunction V.ι
  let adjG := Scheme.Modules.restrictAdjunction (π ⁻¹ᵁ V).ι
  let Riso : Scheme.Modules.pushforward π_V ⋙ Scheme.Modules.pushforward V.ι ≅
      Scheme.Modules.pushforward (π ⁻¹ᵁ V).ι ⋙ Scheme.Modules.pushforward π :=
    Scheme.Modules.pushforwardComp π_V V.ι ≪≫
      Scheme.Modules.pushforwardCongr hcomm ≪≫
      (Scheme.Modules.pushforwardComp (π ⁻¹ᵁ V).ι π).symm
  let Liso : Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.pullback π_V ≅
      Scheme.Modules.pullback π ⋙ Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι :=
    (adjV.comp adjπV).leftAdjointUniq ((adjπ.comp adjG).ofNatIsoRight Riso.symm)
  let M₀ : G.Modules := (Scheme.Modules.pullback π).obj ℒ
  let α : (Scheme.Modules.restrictFunctor V.ι).obj ((Scheme.Modules.pushforward π).obj M₀) ⟶
      (Scheme.Modules.pushforward π_V).obj ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι).obj M₀) :=
    (adjV.homEquiv _ _).symm
      ((Scheme.Modules.pushforward π).map (adjG.unit.app M₀) ≫
        Riso.inv.app ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι).obj M₀))
  have hα_iso : IsIso α := by
    have h1 : α =
        (Scheme.Modules.restrictFunctor V.ι).map ((Scheme.Modules.pushforward π).map (adjG.unit.app M₀)) ≫
        (Scheme.Modules.restrictFunctor V.ι).map
          (Riso.inv.app ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι).obj M₀)) ≫
        adjV.counit.app ((Scheme.Modules.pushforward π_V).obj
          ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι).obj M₀)) := by
      rw [← Functor.map_comp_assoc]
      exact adjV.homEquiv_counit _ _ _
    rw [h1]
    have hunit_iso : IsIso ((Scheme.Modules.restrictFunctor V.ι).map
        ((Scheme.Modules.pushforward π).map (adjG.unit.app M₀))) := by
      rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
      intro W
      have heq : (π ⁻¹ᵁ V).ι ''ᵁ ((π ⁻¹ᵁ V).ι ⁻¹ᵁ (π ⁻¹ᵁ (V.ι ''ᵁ W))) = π ⁻¹ᵁ (V.ι ''ᵁ W) := by
        apply le_antisymm ((π ⁻¹ᵁ V).ι.image_preimage_le _)
        intro x hx
        have hxV : x ∈ π ⁻¹ᵁ V := by
          obtain ⟨y, _, hyx⟩ := hx
          change π x ∈ V
          rw [← hyx]; exact y.2
        exact ⟨⟨x, hxV⟩, hx, rfl⟩
      have happ1 : ((Scheme.Modules.restrictFunctor V.ι).map
            ((Scheme.Modules.pushforward π).map (adjG.unit.app M₀))).app W =
          ((Scheme.Modules.pushforward π).map (adjG.unit.app M₀)).app (V.ι ''ᵁ W) := rfl
      rw [happ1, Scheme.Modules.pushforward_map_app,
        Scheme.Modules.restrictAdjunction_unit_app_app]
      have hhom : homOfLE ((π ⁻¹ᵁ V).ι.image_preimage_le (π ⁻¹ᵁ (V.ι ''ᵁ W))) = eqToHom heq := rfl
      rw [hhom, eqToHom_op]
      exact M₀.presheaf.map_isIso _
    have hcounit : IsIso (adjV.counit.app ((Scheme.Modules.pushforward π_V).obj
        ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι).obj M₀))) := inferInstance
    infer_instance
  have hsq :
      (Scheme.Modules.restrictFunctor V.ι).map (adjπ.unit.app ℒ) ≫ α =
      adjπV.unit.app ((Scheme.Modules.restrictFunctor V.ι).obj ℒ) ≫
        (Scheme.Modules.pushforward π_V).map (Liso.hom.app ℒ) := by
    apply (adjV.homEquiv ℒ
      ((Scheme.Modules.pushforward π_V).obj
        ((Scheme.Modules.restrictFunctor (π ⁻¹ᵁ V).ι).obj M₀))).injective
    have hL : adjV.homEquiv ℒ _
        ((Scheme.Modules.restrictFunctor V.ι).map (adjπ.unit.app ℒ) ≫ α) =
        adjπ.unit.app ℒ ≫ (Scheme.Modules.pushforward π).map (adjG.unit.app M₀) ≫
          Riso.inv.app _ := by
      rw [Adjunction.homEquiv_naturality_left]
      dsimp [α]
      rw [Equiv.apply_symm_apply]
    have hR : adjV.homEquiv ℒ _
        (adjπV.unit.app ((Scheme.Modules.restrictFunctor V.ι).obj ℒ) ≫
          (Scheme.Modules.pushforward π_V).map (Liso.hom.app ℒ)) =
        adjπ.unit.app ℒ ≫ (Scheme.Modules.pushforward π).map (adjG.unit.app M₀) ≫
          Riso.inv.app _ := by
      have h1 : adjV.homEquiv ℒ _
          (adjπV.unit.app ((Scheme.Modules.restrictFunctor V.ι).obj ℒ) ≫
            (Scheme.Modules.pushforward π_V).map (Liso.hom.app ℒ)) =
          (adjV.comp adjπV).homEquiv _ _ (Liso.hom.app ℒ) := by
        rw [Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_unit]
        rfl
      rw [h1]
      have h2 := Adjunction.homEquiv_leftAdjointUniq_hom_app (adjV.comp adjπV)
        ((adjπ.comp adjG).ofNatIsoRight Riso.symm) ℒ
      change (adjV.comp adjπV).homEquiv _ _
        (((adjV.comp adjπV).leftAdjointUniq ((adjπ.comp adjG).ofNatIsoRight Riso.symm)).hom.app ℒ) = _
      rw [h2]
      simp [Adjunction.ofNatIsoRight, Adjunction.comp_unit, Category.assoc]
      rfl
    exact hL.trans hR.symm
  have hunitV : IsIso (adjπV.unit.app ((Scheme.Modules.restrictFunctor V.ι).obj ℒ)) := by
    have hnat : htriv.hom ≫ adjπV.unit.app (SheafOfModules.unit V.toScheme.ringCatSheaf : V.toScheme.Modules) =
        adjπV.unit.app ((Scheme.Modules.restrictFunctor V.ι).obj ℒ) ≫
          (Scheme.Modules.pushforward π_V).map ((Scheme.Modules.pullback π_V).map htriv.hom) :=
      adjπV.unit.naturality htriv.hom
    have : IsIso htriv.hom := Iso.isIso_hom htriv
    have : IsIso (adjπV.unit.app (SheafOfModules.unit V.toScheme.ringCatSheaf : V.toScheme.Modules)) :=
      isIso_unit_app_unit π_V hπV
    have : IsIso ((Scheme.Modules.pullback π_V).map htriv.hom) :=
      (Scheme.Modules.pullback π_V).map_isIso htriv.hom
    have : IsIso ((Scheme.Modules.pushforward π_V).map ((Scheme.Modules.pullback π_V).map htriv.hom)) :=
      (Scheme.Modules.pushforward π_V).map_isIso _
    have : IsIso (adjπV.unit.app ((Scheme.Modules.restrictFunctor V.ι).obj ℒ) ≫
        (Scheme.Modules.pushforward π_V).map ((Scheme.Modules.pullback π_V).map htriv.hom)) := by
      rw [← hnat]
      infer_instance
    exact IsIso.of_isIso_comp_right (adjπV.unit.app ((Scheme.Modules.restrictFunctor V.ι).obj ℒ))
      ((Scheme.Modules.pushforward π_V).map ((Scheme.Modules.pullback π_V).map htriv.hom))
  have : IsIso ((Scheme.Modules.restrictFunctor V.ι).map (adjπ.unit.app ℒ) ≫ α) := by
    rw [hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right
    ((Scheme.Modules.restrictFunctor V.ι).map (adjπ.unit.app ℒ)) α

private lemma isIso_of_isIso_restrict_cover {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (hcov : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ IsIso ((Scheme.Modules.restrictFunctor V.ι).map φ)) :
    IsIso φ := by
  let M_S : TopCat.Sheaf Ab.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let N_S : TopCat.Sheaf Ab.{u} X := ⟨N.presheaf, N.isSheaf⟩
  let φS : M_S ⟶ N_S := ObjectProperty.homMk φ.mapPresheaf
  have : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map φS.hom) := by
    intro x
    obtain ⟨V, hxV, hV⟩ := hcov x
    let y : V.toScheme := ⟨x, hxV⟩
    have hnat := (Scheme.Modules.restrictStalkNatIso V.ι y).hom.naturality φ
    have hV' : IsIso ((Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.toPresheaf V.toScheme ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} y).map φ) := by
      change IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} y).map
        ((Scheme.Modules.toPresheaf V.toScheme).map ((Scheme.Modules.restrictFunctor V.ι).map φ)))
      have : IsIso ((Scheme.Modules.toPresheaf V.toScheme).map ((Scheme.Modules.restrictFunctor V.ι).map φ)) :=
        (Scheme.Modules.toPresheaf V.toScheme).map_isIso _
      exact (TopCat.Presheaf.stalkFunctor Ab.{u} y).map_isIso _
    have h1 : IsIso (((Scheme.Modules.restrictFunctor V.ι ⋙ Scheme.Modules.toPresheaf V.toScheme ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} y).map φ) ≫
        (Scheme.Modules.restrictStalkNatIso V.ι y).hom.app N) :=
      IsIso.comp_isIso
    have h2 : IsIso ((Scheme.Modules.restrictStalkNatIso V.ι y).hom.app M ≫
        (TopCat.Presheaf.stalkFunctor Ab.{u} x).map φS.hom) := by
      change IsIso ((Scheme.Modules.restrictStalkNatIso V.ι y).hom.app M ≫
        (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (V.ι y)).map φ)
      rw [← hnat]
      exact h1
    exact IsIso.of_isIso_comp_left ((Scheme.Modules.restrictStalkNatIso V.ι y).hom.app M)
      ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map φS.hom)
  have hS : IsIso φS := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso φS
  have : IsIso ((Scheme.Modules.toPresheaf X).map φ) := (TopCat.Sheaf.forget Ab.{u} X).map_isIso φS
  exact isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)

private lemma sheaf_comparison_iso
    {X G U G_U : Scheme.{u}}
    (π : G ⟶ X) (e : X ⟶ G) (j : U ⟶ X) (j_G : G_U ⟶ G) (π_U : G_U ⟶ U)
    (he : e ≫ π = 𝟙 X)
    [Flat π] [IsSchemeTheoreticallyDominant j] [QuasiCompact j]
    (hpb : IsPullback j_G π_U π j)
    (hU : ∀ W : U.Opens, Function.Bijective (π_U.app W))
    (ℱ : G.Modules)
    (hℒ : IsInvertibleSheaf ((Scheme.Modules.pullback e).obj ℱ))
    (τ : (Scheme.Modules.pullback π).obj ((Scheme.Modules.pullback e).obj ℱ) ≅ ℱ) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _ τ.hom) := by
  rw [Adjunction.homEquiv_unit]
  have hπ : ∀ V : X.Opens, Function.Bijective (π.app V) :=
    pi_app_bijective π e j j_G π_U he hpb hU
  have : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction π).unit.app
      ((Scheme.Modules.pullback e).obj ℱ)) := by
    apply isIso_of_isIso_restrict_cover
    intro x
    obtain ⟨V, hxV, ⟨htriv⟩⟩ := hℒ x
    exact ⟨V, hxV, isIso_restrict_unit_app π V _ hπ htriv⟩
  infer_instance

end Part2SheafComparison

/-! ### Part 3: Failure of arbitrary base change at a multiplicative cusp `G_{m, k}` -/

section Part3MultiplicativeCusp

private lemma laurentLogDerivation_C_mul_T (k : Type u) [CommRing k] (r : k) (t : ℤ) :
    laurentLogDerivation k (LaurentPolynomial.C r * LaurentPolynomial.T t) =
      (t : k) • (LaurentPolynomial.C r * LaurentPolynomial.T t) := by
  apply LaurentPolynomial.ext
  intro n
  change (n : k) * (LaurentPolynomial.C r * LaurentPolynomial.T t).coeff n =
    (t : k) * (LaurentPolynomial.C r * LaurentPolynomial.T t).coeff n
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change (n : k) * Finsupp.single t r n = (t : k) * Finsupp.single t r n
  by_cases h : t = n
  · subst h; rfl
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

private lemma laurentDiffCoord_invariantDiff (k : Type u) [CommRing k] :
    laurentDiffCoord k (laurentInvariantDiff k) = 1 := by
  simp only [laurentDiffCoord, laurentInvariantDiff, map_smul,
    Derivation.liftKaehlerDifferential_comp_D]
  have hT1 : (LaurentPolynomial.T 1 : LaurentPolynomial k) =
      LaurentPolynomial.C 1 * LaurentPolynomial.T 1 := by simp
  rw [hT1, laurentLogDerivation_C_mul_T]
  simp only [Int.cast_one, one_smul, map_one, one_mul, smul_eq_mul, ← LaurentPolynomial.T_add]
  simp

private lemma laurent_D_T (k : Type u) [CommRing k] (n : ℤ) :
    KaehlerDifferential.D k (LaurentPolynomial k) (LaurentPolynomial.T n) =
      ((n : k) • (LaurentPolynomial.T n : LaurentPolynomial k)) • laurentInvariantDiff k := by
  have hT1m1 : (LaurentPolynomial.T 1 : LaurentPolynomial k) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hTm11 : (LaurentPolynomial.T (-1) : LaurentPolynomial k) * LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]; simp
  have hD1 : KaehlerDifferential.D k (LaurentPolynomial k) (LaurentPolynomial.T 1) =
      (LaurentPolynomial.T 1 : LaurentPolynomial k) • laurentInvariantDiff k := by
    rw [laurentInvariantDiff, smul_smul, hT1m1, one_smul]
  have hneg1 : KaehlerDifferential.D k (LaurentPolynomial k) (LaurentPolynomial.T (-1)) =
      ((-1 : k) • (LaurentPolynomial.T (-1) : LaurentPolynomial k)) • laurentInvariantDiff k := by
    have h0 : KaehlerDifferential.D k (LaurentPolynomial k)
        ((LaurentPolynomial.T (-1) : LaurentPolynomial k) * LaurentPolynomial.T 1) = 0 := by
      rw [hTm11, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h0
    have h1 : (LaurentPolynomial.T 1 : LaurentPolynomial k) •
        KaehlerDifferential.D k (LaurentPolynomial k) (LaurentPolynomial.T (-1)) =
        -(laurentInvariantDiff k) :=
      eq_neg_of_add_eq_zero_right h0
    have h2 := congr_arg ((LaurentPolynomial.T (-1) : LaurentPolynomial k) • ·) h1
    rw [smul_smul, hTm11, one_smul, smul_neg] at h2
    rw [h2, neg_one_smul, neg_smul]
  induction n using Int.induction_on with
  | zero =>
    simp
  | succ m ih =>
    have hadd : (LaurentPolynomial.T (↑m + 1) : LaurentPolynomial k) =
        LaurentPolynomial.T (↑m) * LaurentPolynomial.T 1 := LaurentPolynomial.T_add _ _
    rw [hadd, Derivation.leibniz, ih, hD1, smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Algebra.smul_def, map_add, map_one]
    ring
  | pred m ih =>
    have hsub : (LaurentPolynomial.T (-(↑m) - 1) : LaurentPolynomial k) =
        LaurentPolynomial.T (-(↑m)) * LaurentPolynomial.T (-1) := by
      rw [← LaurentPolynomial.T_add, sub_eq_add_neg]
    rw [hsub, Derivation.leibniz, ih, hneg1, smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
      Algebra.smul_def, map_sub, map_neg, map_one]
    ring

private lemma laurentDiffCoord_bijective (k : Type u) [CommRing k] :
    Function.Bijective (laurentDiffCoord k) := by
  let invMap : LaurentPolynomial k →ₗ[LaurentPolynomial k]
      KaehlerDifferential k (LaurentPolynomial k) :=
    (LinearMap.id (R := LaurentPolynomial k) (M := LaurentPolynomial k)).smulRight
      (laurentInvariantDiff k)
  have hright : Function.RightInverse invMap (laurentDiffCoord k) := fun f => by
    change laurentDiffCoord k (f • laurentInvariantDiff k) = f
    rw [map_smul, laurentDiffCoord_invariantDiff, smul_eq_mul, mul_one]
  have hleft : Function.LeftInverse invMap (laurentDiffCoord k) := by
    intro ω
    have hspan : ω ∈ Submodule.span (LaurentPolynomial k)
        (Set.range (KaehlerDifferential.D k (LaurentPolynomial k))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨f, rfl⟩
      induction f using LaurentPolynomial.induction_on' with
      | C_mul_T m c =>
        have hD : KaehlerDifferential.D k (LaurentPolynomial k)
            (LaurentPolynomial.C c * LaurentPolynomial.T m) =
            (LaurentPolynomial.C c) •
              KaehlerDifferential.D k (LaurentPolynomial k) (LaurentPolynomial.T m) := by
          rw [Derivation.leibniz]
          have hC : KaehlerDifferential.D k (LaurentPolynomial k) (LaurentPolynomial.C c) = 0 :=
            Derivation.map_algebraMap _ _
          rw [hC, smul_zero, add_zero]
        rw [hD, laurent_D_T, map_smul, map_smul, map_smul, laurentDiffCoord_invariantDiff]
        change (LaurentPolynomial.C c) •
            ((((m : k) • (LaurentPolynomial.T m : LaurentPolynomial k)) *
              (1 : LaurentPolynomial k)) • laurentInvariantDiff k) =
          (LaurentPolynomial.C c) • (((m : k) • (LaurentPolynomial.T m : LaurentPolynomial k)) •
            laurentInvariantDiff k)
        rw [mul_one]
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, map_add, map_add, ih₁, ih₂]
    · simp
    · intro x y _ _ ihx ihy
      rw [map_add, map_add, ihx, ihy]
    · intro a x _ ihx
      rw [map_smul, map_smul, ihx]
  exact ⟨hleft.injective, hright.surjective⟩

private lemma kaehlerMapAlgHom_smul_D {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (f g : A) :
    kaehlerMapAlgHom φ (f • KaehlerDifferential.D k A g) =
      φ f • KaehlerDifferential.D k B (φ g) := by
  unfold kaehlerMapAlgHom
  dsimp only [LinearMap.restrictScalars_apply]
  let : Module A (KaehlerDifferential k B) := Module.compHom _ φ.toRingHom
  let : IsScalarTower k A (KaehlerDifferential k B) :=
    IsScalarTower.of_algebraMap_smul fun c x => by
      change (φ (algebraMap k A c)) • x = c • x
      rw [φ.commutes, algebraMap_smul]
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D]
  rfl

private lemma laurentTranslate_fixes_invariantDiff (k : Type u) [CommRing k] (u : kˣ) :
    kaehlerMapAlgHom (laurentTranslate k u) (laurentInvariantDiff k) = laurentInvariantDiff k := by
  let uUnit : (LaurentPolynomial k)ˣ :=
    Units.map LaurentPolynomial.C.toMonoidHom u *
      ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
        by rw [← LaurentPolynomial.T_add]; simp,
        by rw [← LaurentPolynomial.T_add]; simp⟩
  have hT1 : laurentTranslate k u (LaurentPolynomial.T 1) =
      LaurentPolynomial.C (u : k) * LaurentPolynomial.T 1 := by
    change LaurentPolynomial.eval₂ LaurentPolynomial.C uUnit (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
    rfl
  have hTm1 : laurentTranslate k u (LaurentPolynomial.T (-1)) =
      LaurentPolynomial.C ((u⁻¹ : kˣ) : k) * LaurentPolynomial.T (-1) := by
    change LaurentPolynomial.eval₂ LaurentPolynomial.C uUnit (LaurentPolynomial.T (-1)) = _
    rw [LaurentPolynomial.eval₂_T, zpow_neg_one]
    change (Units.val (uUnit⁻¹)) = _
    rw [mul_inv_rev, Units.val_mul, mul_comm]
    rfl
  rw [laurentInvariantDiff, kaehlerMapAlgHom_smul_D, hT1, hTm1, Derivation.leibniz]
  have hC : KaehlerDifferential.D k (LaurentPolynomial k) (LaurentPolynomial.C (u : k)) = 0 :=
    Derivation.map_algebraMap _ _
  rw [hC, smul_zero, add_zero, smul_smul]
  have hmul : (LaurentPolynomial.C ((u⁻¹ : kˣ) : k) * LaurentPolynomial.T (-1)) *
      LaurentPolynomial.C (u : k) = LaurentPolynomial.T (-1) := by
    rw [mul_right_comm, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [hmul]

private lemma laurentEvalOne_T (k : Type u) [CommRing k] (n : ℤ) :
    laurentEvalOne k (LaurentPolynomial.T n) = 1 := by
  change LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ) (LaurentPolynomial.T n) = 1
  rw [LaurentPolynomial.eval₂_T]
  simp

private lemma laurentEvalAtOneMap_comp_adjunction (k : Type u) [CommRing k]
    (x : laurentCotangentAtOne k) :
    laurentEvalAtOneMap k (laurentAdjunctionMap k x) = x := by
  let I : Ideal (LaurentPolynomial k) := RingHom.ker (laurentEvalOne k)
  let quotEval : (LaurentPolynomial k ⧸ I) →ₐ[k] k :=
    Ideal.Quotient.liftₐ I (laurentEvalOne k) (fun _ hx => hx)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | tmul q ω =>
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hω : ω = (laurentDiffCoord k ω) • laurentInvariantDiff k := by
      apply (laurentDiffCoord_bijective k).1
      rw [map_smul, laurentDiffCoord_invariantDiff, smul_eq_mul, mul_one]
    have hsub : ∀ p : LaurentPolynomial k,
        Ideal.Quotient.mk I p = Ideal.Quotient.mk I (LaurentPolynomial.C (laurentEvalOne k p)) := by
      intro p
      rw [Ideal.Quotient.eq]
      change laurentEvalOne k (p - LaurentPolynomial.C (laurentEvalOne k p)) = 0
      rw [map_sub]
      have hC : laurentEvalOne k (LaurentPolynomial.C (laurentEvalOne k p)) = laurentEvalOne k p := by
        change LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ) (LaurentPolynomial.C _) = _
        simp
      rw [hC, sub_self]
    have hadj : laurentAdjunctionMap k (Ideal.Quotient.mk I f ⊗ₜ[LaurentPolynomial k] ω) =
        (laurentEvalOne k f * laurentEvalOne k (laurentDiffCoord k ω)) • laurentInvariantDiff k := by
      change (quotEval (Ideal.Quotient.mk I f * Ideal.Quotient.mk I (laurentDiffCoord k ω))) •
          laurentInvariantDiff k = _
      rw [map_mul]
      rfl
    rw [hadj, map_smul]
    conv_rhs => rw [hω, ← TensorProduct.smul_tmul]
    change (laurentEvalOne k f * laurentEvalOne k (laurentDiffCoord k ω)) •
        ((1 : LaurentPolynomial k ⧸ I) ⊗ₜ[LaurentPolynomial k] laurentInvariantDiff k) =
      ((laurentDiffCoord k ω) • Ideal.Quotient.mk I f) ⊗ₜ[LaurentPolynomial k]
        laurentInvariantDiff k
    have hqeq : (laurentDiffCoord k ω) • Ideal.Quotient.mk I f =
        Ideal.Quotient.mk I (LaurentPolynomial.C (laurentEvalOne k f * laurentEvalOne k (laurentDiffCoord k ω))) := by
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk I (laurentDiffCoord k ω) * Ideal.Quotient.mk I f = _
      rw [← map_mul, hsub, map_mul, mul_comm]
    rw [hqeq]
    have hsm : Ideal.Quotient.mk I
        (LaurentPolynomial.C (laurentEvalOne k f * laurentEvalOne k (laurentDiffCoord k ω))) =
        (laurentEvalOne k f * laurentEvalOne k (laurentDiffCoord k ω)) • (1 : LaurentPolynomial k ⧸ I) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [hsm, TensorProduct.smul_tmul']

private lemma laurent_nonconstant_not_in_range (k : Type u) [CommRing k] [Nontrivial k]
    (n : ℤ) (hn : n ≠ 0) :
    (LaurentPolynomial.T n : LaurentPolynomial k) • laurentInvariantDiff k ∉
      LinearMap.range (laurentAdjunctionMap k) := by
  rintro ⟨x, hx⟩
  -- Every element in the image of laurentAdjunctionMap has constant laurentDiffCoord
  have hconst : ∀ y : laurentCotangentAtOne k,
      ∃ c : k, laurentDiffCoord k (laurentAdjunctionMap k y) = LaurentPolynomial.C c := by
    intro y
    refine ⟨Ideal.Quotient.liftₐ (RingHom.ker (laurentEvalOne k)) (laurentEvalOne k)
        (fun _ h => h) (laurentCotangentCoord k y), ?_⟩
    change laurentDiffCoord k
        ((Ideal.Quotient.liftₐ (RingHom.ker (laurentEvalOne k)) (laurentEvalOne k)
          (fun _ h => h) (laurentCotangentCoord k y)) • laurentInvariantDiff k) = _
    rw [(laurentDiffCoord k).map_smul_of_tower, laurentDiffCoord_invariantDiff,
      LaurentPolynomial.smul_eq_C_mul, mul_one]
  obtain ⟨c, hc⟩ := hconst x
  have hTn : laurentDiffCoord k ((LaurentPolynomial.T n : LaurentPolynomial k) •
      laurentInvariantDiff k) = LaurentPolynomial.T n := by
    rw [map_smul, laurentDiffCoord_invariantDiff, smul_eq_mul, mul_one]
  rw [hx, hTn] at hc
  have hcoeff := congr_arg (fun p : LaurentPolynomial k => p.coeff n) hc
  have hL : (LaurentPolynomial.T n : LaurentPolynomial k).coeff n = 1 := by
    simp [LaurentPolynomial.T_apply]
  have hR : (LaurentPolynomial.C c : LaurentPolynomial k).coeff n = 0 := by
    rw [← LaurentPolynomial.single_eq_C]
    change Finsupp.single (0 : ℤ) c n = 0
    exact Finsupp.single_eq_of_ne hn
  rw [hL, hR] at hcoeff
  exact one_ne_zero hcoeff

private noncomputable def laurentCotangentEquivSelf (k : Type u) [CommRing k] :
    laurentCotangentAtOne k ≃ₗ[k] k := by
  let I : Ideal (LaurentPolynomial k) := RingHom.ker (laurentEvalOne k)
  let quotEval : (LaurentPolynomial k ⧸ I) →ₐ[k] k :=
    Ideal.Quotient.liftₐ I (laurentEvalOne k) (fun _ h => h)
  let fwd : laurentCotangentAtOne k →ₗ[k] k :=
    quotEval.toLinearMap.comp ((laurentCotangentCoord k).restrictScalars k)
  let bwd : k →ₗ[k] laurentCotangentAtOne k :=
    (LinearMap.id (R := k) (M := k)).smulRight
      ((1 : LaurentPolynomial k ⧸ I) ⊗ₜ[LaurentPolynomial k] laurentInvariantDiff k)
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro c
    change quotEval (laurentCotangentCoord k (c • ((1 : LaurentPolynomial k ⧸ I) ⊗ₜ _))) = c
    rw [(laurentCotangentCoord k).map_smul_of_tower, map_smul]
    have h1 : quotEval (laurentCotangentCoord k
        ((1 : LaurentPolynomial k ⧸ I) ⊗ₜ[LaurentPolynomial k] laurentInvariantDiff k)) = 1 := by
      change quotEval (1 * Ideal.Quotient.mk I (laurentDiffCoord k (laurentInvariantDiff k))) = 1
      rw [laurentDiffCoord_invariantDiff, one_mul, map_one, map_one]
    rw [h1, smul_eq_mul, mul_one]
  · apply LinearMap.ext
    intro x
    have h1 := laurentEvalAtOneMap_comp_adjunction k x
    change (fwd x) • ((1 : LaurentPolynomial k ⧸ I) ⊗ₜ[LaurentPolynomial k] laurentInvariantDiff k) = x
    have h2 : laurentEvalAtOneMap k (laurentAdjunctionMap k x) =
        (fwd x) • ((1 : LaurentPolynomial k ⧸ I) ⊗ₜ[LaurentPolynomial k] laurentInvariantDiff k) := by
      change laurentEvalAtOneMap k ((fwd x) • laurentInvariantDiff k) = _
      rw [map_smul]
      rfl
    rw [← h2, h1]

private lemma laurent_basis_linearIndependent (k : Type u) [Field k] :
    LinearIndependent k
      (fun n : ℤ => (LaurentPolynomial.T n : LaurentPolynomial k) • laurentInvariantDiff k) := by
  rw [linearIndependent_iff']
  intro s g hsum n hn
  have hcoord := congr_arg (fun ω => (laurentDiffCoord k ω).coeff n) hsum
  simp only [map_zero, map_sum] at hcoord
  have hterm : ∀ m : ℤ,
      laurentDiffCoord k (g m • ((LaurentPolynomial.T m : LaurentPolynomial k) •
        laurentInvariantDiff k)) = LaurentPolynomial.C (g m) * LaurentPolynomial.T m := by
    intro m
    rw [(laurentDiffCoord k).map_smul_of_tower, map_smul, laurentDiffCoord_invariantDiff,
      smul_eq_mul, mul_one, LaurentPolynomial.smul_eq_C_mul]
  have hsum_eq : (∑ i ∈ s, laurentDiffCoord k (g i • ((LaurentPolynomial.T i : LaurentPolynomial k) •
      laurentInvariantDiff k))).coeff n =
      ∑ i ∈ s, (LaurentPolynomial.C (g i) * LaurentPolynomial.T i).coeff n := by
    have hlin : (∑ i ∈ s, laurentDiffCoord k (g i • ((LaurentPolynomial.T i : LaurentPolynomial k) •
        laurentInvariantDiff k))) =
        ∑ i ∈ s, LaurentPolynomial.C (g i) * LaurentPolynomial.T i :=
      Finset.sum_congr rfl fun i _ => hterm i
    rw [hlin]
    clear hlin hsum hcoord hn
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (LaurentPolynomial.C (g a) * LaurentPolynomial.T a).coeff n +
        (∑ x ∈ t, LaurentPolynomial.C (g x) * LaurentPolynomial.T x).coeff n = _
      rw [ih]
  rw [hsum_eq] at hcoord
  have hsingle : ∀ i ∈ s,
      (LaurentPolynomial.C (g i) * LaurentPolynomial.T i).coeff n = if i = n then g i else 0 := by
    intro i _
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    change Finsupp.single i (g i) n = if i = n then g i else 0
    exact Finsupp.single_apply
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' s n, if_pos hn] at hcoord
  exact hcoord

private lemma laurent_not_module_finite (k : Type u) [Field k] :
    ¬ Module.Finite k (KaehlerDifferential k (LaurentPolynomial k)) := by
  intro hfin
  have hZ : Finite ℤ := (laurent_basis_linearIndependent k).finite
  exact not_finite ℤ

private lemma laurent_not_equiv_baseChange_rank_one (k : Type u) [Field k]
    (R M : Type u) [CommRing R] [Algebra R k] [AddCommGroup M] [Module R M]
    (hM : Nonempty (M ≃ₗ[R] R)) :
    IsEmpty ((k ⊗[R] M) ≃ₗ[k] KaehlerDifferential k (LaurentPolynomial k)) := by
  constructor
  intro e
  obtain ⟨eM⟩ := hM
  let e1 : (k ⊗[R] M) ≃ₗ[k] (k ⊗[R] R) :=
    LinearEquiv.baseChange R k M R eM
  let e2 : (k ⊗[R] R) ≃ₗ[k] k :=
    Algebra.TensorProduct.rid R k k |>.toLinearEquiv
  have hfin_k : Module.Finite k k := inferInstance
  have hfin_t : Module.Finite k (k ⊗[R] M) :=
    Module.Finite.equiv (e1.trans e2).symm
  have hfin_Ω : Module.Finite k (KaehlerDifferential k (LaurentPolynomial k)) :=
    Module.Finite.equiv e
  exact laurent_not_module_finite k hfin_Ω

end Part3MultiplicativeCusp

/-! ### Part 4: Concrete nodal generalized elliptic curve family and Conrad section 4.4 dualizing sheaf -/

section Part4NodalFamilyAndDualizing

private lemma nodalWeierstrassFamily_Δ (k : Type u) [CommRing k] :
    (nodalWeierstrassFamily k).Δ = -PowerSeries.X * (1 + 432 * PowerSeries.X) := by
  simp [nodalWeierstrassFamily, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma nodalWeierstrassFamily_generic_isElliptic (k : Type u) [Field k] :
    ((nodalWeierstrassFamily k).map
      (algebraMap (PowerSeries k) (LaurentSeries k))).IsElliptic := by
  constructor
  rw [WeierstrassCurve.map_Δ, nodalWeierstrassFamily_Δ, map_mul, map_neg]
  have hX : IsUnit (algebraMap (PowerSeries k) (LaurentSeries k) PowerSeries.X) :=
    IsLocalization.map_units (LaurentSeries k) (⟨PowerSeries.X, 1, pow_one _⟩ :
      Submonoid.powers (PowerSeries.X : PowerSeries k))
  have h1 : IsUnit (1 + 432 * (PowerSeries.X : PowerSeries k)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  exact hX.neg.mul (h1.map (algebraMap (PowerSeries k) (LaurentSeries k)))

private lemma nodalSpecialFiber_Δ (k : Type u) [CommRing k] :
    (nodalSpecialFiber k).Δ = 0 := by
  rw [nodalSpecialFiber, WeierstrassCurve.map_Δ, nodalWeierstrassFamily_Δ]
  simp

private lemma nodalSpecialFiber_c₄ (k : Type u) [CommRing k] :
    (nodalSpecialFiber k).c₄ = 1 := by
  simp [nodalSpecialFiber, nodalWeierstrassFamily, WeierstrassCurve.map,
    WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

private lemma nodalSpecialFiber_node_eq (k : Type u) [CommRing k] :
    (nodalSpecialFiber k).toProjective.Equation ![0, 0, 1] := by
  rw [WeierstrassCurve.Projective.equation_iff]
  simp [nodalSpecialFiber, nodalWeierstrassFamily, WeierstrassCurve.map]

private lemma nodalSpecialFiber_node_singular (k : Type u) [CommRing k] :
    ¬ (nodalSpecialFiber k).toProjective.Nonsingular ![0, 0, 1] := by
  rw [WeierstrassCurve.Projective.nonsingular_iff]
  simp [nodalSpecialFiber, nodalWeierstrassFamily, WeierstrassCurve.map]

private lemma nodalSpecialFiber_nonsingular_iff (k : Type u) [Field k]
    (P : Fin 3 → k) (hEq : (nodalSpecialFiber k).toProjective.Equation P) (_hP0 : P ≠ 0) :
    (nodalSpecialFiber k).toProjective.Nonsingular P ↔ P 1 ≠ 0 := by
  rw [WeierstrassCurve.Projective.equation_iff] at hEq
  rw [WeierstrassCurve.Projective.nonsingular_iff, WeierstrassCurve.Projective.equation_iff]
  simp only [nodalSpecialFiber, nodalWeierstrassFamily, WeierstrassCurve.map,
    PowerSeries.constantCoeff_one, PowerSeries.constantCoeff_zero, PowerSeries.constantCoeff_X,
    one_mul, zero_mul, add_zero] at hEq ⊢
  constructor
  · rintro ⟨_, hpart⟩ hY
    have hX3 : P 0 ^ 3 = 0 := by
      rw [hY] at hEq
      have : -P 0 ^ 3 = 0 := by simpa using hEq
      exact neg_eq_zero.mp this
    have hX : P 0 = 0 := eq_zero_of_pow_eq_zero hX3
    rcases hpart with hx | hy | hz
    · apply hx; rw [hX, hY]; ring
    · apply hy; rw [hX, hY]; ring
    · apply hz; rw [hX, hY]; ring
  · intro hY
    refine ⟨hEq, Or.inr (Or.inr ?_)⟩
    intro hZ
    have hfac : P 1 * (P 1 + P 0) = 0 := by linear_combination hZ
    have hsum : P 1 + P 0 = 0 := (mul_eq_zero.mp hfac).resolve_left hY
    have hX3 : P 0 ^ 3 = 0 := by
      have : P 1 * (P 1 + P 0) * P 2 - P 0 ^ 3 = 0 := by linear_combination hEq
      rw [hsum, mul_zero, zero_mul, zero_sub, neg_eq_zero] at this
      exact this
    have hX : P 0 = 0 := eq_zero_of_pow_eq_zero hX3
    rw [hX, add_zero] at hsum
    exact hY hsum

private lemma nodalSmooth_equiv_laurent (k : Type u) [CommRing k] :
    ∃ e_nodal : NodalSmoothCoord k ≃ₐ[k] LaurentPolynomial k,
      (laurentEvalOne k).comp e_nodal.toAlgHom = nodalSmoothZeroSection k := by
  let p : MvPolynomial (Fin 2) k :=
    MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 0 ^ 3
  let I : Ideal (MvPolynomial (Fin 2) k) := Ideal.span ({p} : Set (MvPolynomial (Fin 2) k))
  let T1 : LaurentPolynomial k := LaurentPolynomial.T 1
  let Tm1 : LaurentPolynomial k := LaurentPolynomial.T (-1)
  have hTT : Tm1 * T1 = 1 := by
    change LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 = 1
    rw [← LaurentPolynomial.T_add]; simp
  let fwdPoly : MvPolynomial (Fin 2) k →ₐ[k] LaurentPolynomial k :=
    MvPolynomial.aeval (![Tm1 - 1, T1 * (Tm1 - 1) ^ 3] : Fin 2 → LaurentPolynomial k)
  have hfwd_ker : ∀ x ∈ I, fwdPoly x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [map_mul]
    have hp : fwdPoly p = 0 := by
      simp only [p, fwdPoly, map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : T1 * (Tm1 - 1) ^ 3 + (Tm1 - 1) * (T1 * (Tm1 - 1) ^ 3) =
          (Tm1 * T1) * (Tm1 - 1) ^ 3 := by ring
      rw [h1, hTT, one_mul, sub_self]
    rw [hp, zero_mul]
  let fwd : NodalSmoothCoord k →ₐ[k] LaurentPolynomial k :=
    Ideal.Quotient.liftₐ I fwdPoly hfwd_ker
  let u : NodalSmoothCoord k := Ideal.Quotient.mk I (MvPolynomial.X 0)
  let w : NodalSmoothCoord k := Ideal.Quotient.mk I (MvPolynomial.X 1)
  have hrel : w + u * w = u ^ 3 := by
    have h0 : Ideal.Quotient.mk I p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [p, map_sub, map_add, map_mul, map_pow] at h0
    exact sub_eq_zero.mp h0
  have hunit : (1 + u) * (1 - u + u ^ 2 - w) = 1 := by
    linear_combination -hrel
  let zUnit : (NodalSmoothCoord k)ˣ :=
    ⟨1 - u + u ^ 2 - w, 1 + u, by rw [mul_comm]; exact hunit, hunit⟩
  let bwd : LaurentPolynomial k →ₐ[k] NodalSmoothCoord k :=
    { toRingHom := LaurentPolynomial.eval₂ (algebraMap k (NodalSmoothCoord k)) zUnit
      commutes' := fun c => by
        change LaurentPolynomial.eval₂ (algebraMap k (NodalSmoothCoord k)) zUnit
          (LaurentPolynomial.C c) = algebraMap k (NodalSmoothCoord k) c
        simp }
  have hfwd_u : fwd u = Tm1 - 1 := by
    change fwdPoly (MvPolynomial.X 0) = Tm1 - 1
    simp [fwdPoly]
  have hfwd_w : fwd w = T1 * (Tm1 - 1) ^ 3 := by
    change fwdPoly (MvPolynomial.X 1) = T1 * (Tm1 - 1) ^ 3
    simp [fwdPoly]
  have hfb_T1 : fwd (bwd T1) = T1 := by
    have hb : bwd T1 = (zUnit : NodalSmoothCoord k) := by
      change LaurentPolynomial.eval₂ _ zUnit (LaurentPolynomial.T 1) = _
      rw [LaurentPolynomial.eval₂_T, zpow_one]
    rw [hb]
    change fwd (1 - u + u ^ 2 - w) = T1
    rw [map_sub, map_add, map_sub, map_one, map_pow, hfwd_u, hfwd_w]
    have hT2 : Tm1 ^ 2 * T1 = Tm1 := by
      calc Tm1 ^ 2 * T1 = Tm1 * (Tm1 * T1) := by ring
        _ = Tm1 := by rw [hTT, mul_one]
    have hT3 : Tm1 ^ 3 * T1 = Tm1 ^ 2 := by
      calc Tm1 ^ 3 * T1 = Tm1 ^ 2 * (Tm1 * T1) := by ring
        _ = Tm1 ^ 2 := by rw [hTT, mul_one]
    linear_combination -hT3 + 3 * hT2 - 3 * hTT
  have hfb_Tm1 : fwd (bwd Tm1) = Tm1 := by
    have hb : bwd Tm1 = ((zUnit⁻¹ : (NodalSmoothCoord k)ˣ) : NodalSmoothCoord k) := by
      change LaurentPolynomial.eval₂ _ zUnit (LaurentPolynomial.T (-1)) = _
      rw [LaurentPolynomial.eval₂_T, zpow_neg_one]
    rw [hb]
    change fwd (1 + u) = Tm1
    rw [map_add, map_one, hfwd_u]
    ring
  have hfb_T : ∀ n : ℤ, fwd (bwd (LaurentPolynomial.T n)) = LaurentPolynomial.T n := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, hfb_T1]
    | pred m ih =>
      have hsub : (LaurentPolynomial.T (-(↑m) - 1) : LaurentPolynomial k) =
          LaurentPolynomial.T (-(↑m)) * Tm1 := by
        change LaurentPolynomial.T (-(↑m) - 1) = LaurentPolynomial.T (-(↑m)) * LaurentPolynomial.T (-1)
        rw [← LaurentPolynomial.T_add, sub_eq_add_neg]
      rw [hsub, map_mul, map_mul, ih, hfb_Tm1]
  let e_nodal : NodalSmoothCoord k ≃ₐ[k] LaurentPolynomial k :=
    AlgEquiv.ofAlgHom fwd bwd
      (by
        apply AlgHom.ext
        intro f
        induction f using LaurentPolynomial.induction_on' with
        | C_mul_T m c =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul]
          have hC : fwd (bwd (LaurentPolynomial.C c)) = LaurentPolynomial.C c := by
            have h1 : bwd (LaurentPolynomial.C c) = algebraMap k (NodalSmoothCoord k) c :=
              bwd.commutes c
            rw [h1, fwd.commutes c]
            rfl
          rw [hC, hfb_T]
        | add f₁ f₂ ih₁ ih₂ =>
          simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at ih₁ ih₂ ⊢
          rw [ih₁, ih₂])
      (by
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i
        · change bwd (fwd u) = u
          rw [hfwd_u, map_sub, map_one]
          have hb : bwd Tm1 = ((zUnit⁻¹ : (NodalSmoothCoord k)ˣ) : NodalSmoothCoord k) := by
            change LaurentPolynomial.eval₂ _ zUnit (LaurentPolynomial.T (-1)) = _
            rw [LaurentPolynomial.eval₂_T, zpow_neg_one]
          rw [hb]
          change (1 + u) - 1 = u
          ring
        · change bwd (fwd w) = w
          rw [hfwd_w, map_mul, map_pow, map_sub, map_one]
          have hb1 : bwd T1 = (zUnit : NodalSmoothCoord k) := by
            change LaurentPolynomial.eval₂ _ zUnit (LaurentPolynomial.T 1) = _
            rw [LaurentPolynomial.eval₂_T, zpow_one]
          have hbm : bwd Tm1 = ((zUnit⁻¹ : (NodalSmoothCoord k)ˣ) : NodalSmoothCoord k) := by
            change LaurentPolynomial.eval₂ _ zUnit (LaurentPolynomial.T (-1)) = _
            rw [LaurentPolynomial.eval₂_T, zpow_neg_one]
          rw [hb1, hbm]
          change (1 - u + u ^ 2 - w) * ((1 + u) - 1) ^ 3 = w
          linear_combination -(1 - u + u ^ 2 - w) * hrel + w * hunit)
  refine ⟨e_nodal, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change laurentEvalOne k (fwd u) = nodalSmoothZeroSection k u
    rw [hfwd_u, map_sub, map_one, laurentEvalOne_T, sub_self]
    change 0 = MvPolynomial.aeval ![0, 0] (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
    simp
  · change laurentEvalOne k (fwd w) = nodalSmoothZeroSection k w
    rw [hfwd_w, map_mul, map_pow, map_sub, map_one, laurentEvalOne_T, laurentEvalOne_T]
    change (1 : k) * (1 - 1) ^ 3 =
      MvPolynomial.aeval ![0, 0] (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
    simp

private lemma rosenlicht_eq_span (k : Type u) [CommRing k] :
    rosenlichtDualizingSubmodule k = Submodule.span k {laurentInvariantDiff k} := by
  ext ω
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hω
    refine ⟨(laurentDiffCoord k ω).coeff 0, ?_⟩
    apply (laurentDiffCoord_bijective k).1
    rw [(laurentDiffCoord k).map_smul_of_tower, laurentDiffCoord_invariantDiff,
      LaurentPolynomial.smul_eq_C_mul, mul_one]
    apply LaurentPolynomial.ext
    intro n
    rw [← LaurentPolynomial.single_eq_C]
    change Finsupp.single (0 : ℤ) ((laurentDiffCoord k ω).coeff 0) n = (laurentDiffCoord k ω).coeff n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [Finsupp.single_eq_of_ne (ne_of_lt hn), hω.1 n hn]
    · simp
    · rw [Finsupp.single_eq_of_ne (ne_of_gt hn), hω.2 n hn]
  · rintro ⟨c, rfl⟩
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · rw [(laurentDiffCoord k).map_smul_of_tower, laurentDiffCoord_invariantDiff,
        LaurentPolynomial.smul_eq_C_mul, mul_one, ← LaurentPolynomial.single_eq_C]
      exact Finsupp.single_eq_of_ne (ne_of_lt hn)
    · rw [(laurentDiffCoord k).map_smul_of_tower, laurentDiffCoord_invariantDiff,
        LaurentPolynomial.smul_eq_C_mul, mul_one, ← LaurentPolynomial.single_eq_C]
      exact Finsupp.single_eq_of_ne (ne_of_gt hn)

private lemma rosenlicht_eq_range (k : Type u) [CommRing k] :
    rosenlichtDualizingSubmodule k = LinearMap.range (laurentAdjunctionMap k) := by
  rw [rosenlicht_eq_span]
  ext ω
  rw [Submodule.mem_span_singleton, LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨(laurentCotangentEquivSelf k).symm c, ?_⟩
    change (Ideal.Quotient.liftₐ (RingHom.ker (laurentEvalOne k)) (laurentEvalOne k)
        (fun _ h => h) (laurentCotangentCoord k ((laurentCotangentEquivSelf k).symm c))) •
        laurentInvariantDiff k = c • laurentInvariantDiff k
    have hinv := (laurentCotangentEquivSelf k).apply_symm_apply c
    exact congr_arg (· • laurentInvariantDiff k) hinv
  · rintro ⟨x, rfl⟩
    exact ⟨laurentCotangentEquivSelf k x, rfl⟩

private lemma rosenlicht_finrank_and_equiv (k : Type u) [Field k] :
    Module.finrank k (rosenlichtDualizingSubmodule k) = 1 ∧
    Nonempty (laurentCotangentAtOne k ≃ₗ[k] rosenlichtDualizingSubmodule k) := by
  let eRange : laurentCotangentAtOne k ≃ₗ[k] LinearMap.range (laurentAdjunctionMap k) :=
    LinearEquiv.ofInjective (laurentAdjunctionMap k)
      (Function.LeftInverse.injective (laurentEvalAtOneMap_comp_adjunction k))
  let eRos : laurentCotangentAtOne k ≃ₗ[k] rosenlichtDualizingSubmodule k :=
    eRange.trans (LinearEquiv.ofEq _ _ (rosenlicht_eq_range k).symm)
  have hfin1 : Module.finrank k (laurentCotangentAtOne k) = 1 := by
    rw [LinearEquiv.finrank_eq (laurentCotangentEquivSelf k), Module.finrank_self]
  refine ⟨?_, ⟨eRos⟩⟩
  rw [← LinearEquiv.finrank_eq eRos, hfin1]

end Part4NodalFamilyAndDualizing

end OMA.P_mo_230179

theorem OMA.solution : type_of% @OMA.S_mo_230179.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Relative logarithmic Kahler differentials
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact OMA.P_mo_230179.strict_surjective_logKaehler_bijective
    · exact OMA.P_mo_230179.strict_associated_logKaehler_bijective
    · exact OMA.P_mo_230179.trivial_base_logKaehler_properties
    · exact OMA.P_mo_230179.poly_cusp_logKaehler_equiv
  · -- Part 2: Global scheme-theoretic sheaf comparison
    refine ⟨?_, ?_⟩
    · intro X G π e he ℱ τ hnorm
      exact OMA.P_mo_230179.evalAtSection_left_inv π e he ℱ τ hnorm
    · intro X G U G_U π e j j_G π_U he hFlat hDom hQC hpb hU
      have hπ := OMA.P_mo_230179.pi_app_bijective π e j j_G π_U he hpb hU
      let uX : X.Modules := SheafOfModules.unit X.ringCatSheaf
      let uG : G.Modules := SheafOfModules.unit G.ringCatSheaf
      let uMap : uX ⟶ (Scheme.Modules.pushforward π).obj uG :=
        SheafOfModules.unitToPushforwardObjUnit π.toRingCatSheafHom
      have hunit : IsIso uMap := by
        rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
        intro V
        rw [ConcreteCategory.isIso_iff_bijective]
        exact hπ V
      refine ⟨hπ, hunit, ?_⟩
      intro ℱ hℒ τ
      have hiso := OMA.P_mo_230179.sheaf_comparison_iso π e j j_G π_U he hpb hU ℱ hℒ τ
      refine ⟨hiso, ?_⟩
      intro hnorm
      have hleft := OMA.P_mo_230179.evalAtSection_left_inv π e he ℱ τ hnorm
      let φ := (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _ τ.hom
      have hinv : OMA.S_mo_230179.evalAtSection π e he ℱ = inv φ := by
        rw [← Category.id_comp (OMA.S_mo_230179.evalAtSection π e he ℱ),
          ← IsIso.inv_hom_id (f := φ), Category.assoc, hleft, Category.comp_id]
      rw [hinv, IsIso.inv_hom_id]
  · -- Part 3: Failure of arbitrary base change at a multiplicative cusp
    refine ⟨?_, ?_⟩
    · intro k _
      refine ⟨OMA.P_mo_230179.laurentDiffCoord_bijective k,
        OMA.P_mo_230179.laurentDiffCoord_invariantDiff k,
        OMA.P_mo_230179.laurentTranslate_fixes_invariantDiff k,
        OMA.P_mo_230179.laurentEvalAtOneMap_comp_adjunction k,
        Function.LeftInverse.injective (OMA.P_mo_230179.laurentEvalAtOneMap_comp_adjunction k),
        ?_⟩
      intro _ n hn
      exact OMA.P_mo_230179.laurent_nonconstant_not_in_range k n hn
    · intro k _
      refine ⟨?_, OMA.P_mo_230179.laurent_basis_linearIndependent k,
        OMA.P_mo_230179.laurent_not_module_finite k,
        fun R M _ _ _ _ hM => OMA.P_mo_230179.laurent_not_equiv_baseChange_rank_one k R M hM⟩
      rw [LinearEquiv.finrank_eq (OMA.P_mo_230179.laurentCotangentEquivSelf k), Module.finrank_self]
  · -- Part 4: Concrete nodal generalized elliptic curve family & Conrad section 4.4 dualizing sheaf
    intro k _
    have hros := OMA.P_mo_230179.rosenlicht_finrank_and_equiv k
    exact ⟨OMA.P_mo_230179.nodalWeierstrassFamily_Δ k,
      OMA.P_mo_230179.nodalWeierstrassFamily_generic_isElliptic k,
      OMA.P_mo_230179.nodalSpecialFiber_Δ k,
      OMA.P_mo_230179.nodalSpecialFiber_c₄ k,
      OMA.P_mo_230179.nodalSpecialFiber_node_eq k,
      OMA.P_mo_230179.nodalSpecialFiber_node_singular k,
      OMA.P_mo_230179.nodalSpecialFiber_nonsingular_iff k,
      OMA.P_mo_230179.nodalSmooth_equiv_laurent k,
      OMA.P_mo_230179.rosenlicht_eq_span k,
      OMA.P_mo_230179.rosenlicht_eq_range k,
      hros.1, hros.2⟩
