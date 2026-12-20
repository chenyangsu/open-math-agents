import Mathlib

/-!
# Computation of relative class groups

Source: https://mathoverflow.net/questions/50926
Credit: @chenyangsu
Blueprint: @ihor-sokoliuk (note #667537), citing Henri Cohen,
*Advanced Topics in Computational Number Theory* (GTM 193, Springer, 2000),
Theorem 7.1.5(4) and Section 7.3.3.

For any extension `L / K` of number fields of degree `d = Module.finrank K L`:

1. Relative class group `Cl(L/K) = ker(N_{L/K} : Cl(O_L) -> Cl(O_K))` (Cohen Theorem 7.1.5(4)):
   - `classGroupNorm K L` is the ideal norm homomorphism `Cl(O_L) -> Cl(O_K)` induced by
     `Ideal.relNorm (O_K)`, and satisfies `N_{L/K} (i_{L/K} c) = c ^ d` where
     `i_{L/K} = ClassGroup.extendedHom (O_K) (O_L)`.
   - Both the kernel and cokernel of the canonical projection `Cl(L/K) -> Cl(O_L) / im(i_{L/K})`
     have exponent dividing `d`.
   - For every prime `p` coprime to `d`, the canonical projection restricts to a group
     isomorphism from the `p`-primary relative class group `Cl(L/K)[p^infty]` onto the
     `p`-primary cokernel `(Cl(O_L) / im(i_{L/K}))[p^infty]`, and the canonical product map
     `Cl(O_K)[p^infty] x Cl(L/K)[p^infty] -> Cl(O_L)[p^infty]` is a group isomorphism.

2. Cyclotomic extension `L = K(zeta_p)` (`IsCyclotomicExtension {p} K L`):
   - For every prime `p`, `d = [L : K]` divides `p - 1`, hence `Nat.Coprime p d` holds
     automatically, so the `p`-primary relative class group isomorphism and direct-product
     splitting hold unconditionally.

3. Relative units `U_rel(L/K) = { u in (O_L)^x | N_{L/K}(u) in mu(K) }` (Cohen Section 7.3.3):
   - Define the relative pseudo-unit homomorphism `psi(a) = a ^ d * (i(N_{L/K}(a)))⁻¹` on
     `(O_L)^x`, and let `pseudoRelUnits K L = mu(L) ⊔ im(psi)`.
   - Every relative pseudo-unit has norm `1`, so `pseudoRelUnits K L ≤ relativeUnits K L`.
   - Exact `d`-saturation: `u ∈ relativeUnits K L ↔ u ^ d ∈ pseudoRelUnits K L` for all `u`.
   - Exact relative unit rank: `rank K + finrank ℤ (Additive (relativeUnits K L)) = rank L`.
   - The quotient `relativeUnits K L ⧸ (pseudoRelUnits K L).subgroupOf (relativeUnits K L)`
     has exponent dividing `d`, is finite, and its cardinality divides `d ^ (rank L - rank K)`.
-/

open scoped NumberField nonZeroDivisors

namespace OMA.S_mo_50926

/-- The relative ideal norm restricted to nonzero integral ideals of `𝓞 L`. -/
noncomputable def idealRelNorm0 (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : (Ideal (𝓞 L))⁰ →* (Ideal (𝓞 K))⁰ where
  toFun I := ⟨Ideal.relNorm (𝓞 K) I.1,
    mem_nonZeroDivisors_iff_ne_zero.mpr (by
      rw [ne_eq, Ideal.zero_eq_bot, Ideal.relNorm_eq_bot_iff]
      exact mem_nonZeroDivisors_iff_ne_zero.mp I.2)⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top])
  map_mul' I J := Subtype.ext (map_mul (Ideal.relNorm (𝓞 K)) I.1 J.1)

/-- The ideal norm homomorphism `N_{L/K} : Cl(𝓞 L) →* Cl(𝓞 K)` induced by `Ideal.relNorm (𝓞 K)`. -/
noncomputable def classGroupNorm (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : ClassGroup (𝓞 L) →* ClassGroup (𝓞 K) :=
  have hwd : ∀ {I J : (Ideal (𝓞 L))⁰}, ClassGroup.mk0 I = ClassGroup.mk0 J →
      ClassGroup.mk0 (idealRelNorm0 K L I) = ClassGroup.mk0 (idealRelNorm0 K L J) := by
    intro I J h
    rw [ClassGroup.mk0_eq_mk0_iff] at h ⊢
    obtain ⟨a, b, ha, hb, hab⟩ := h
    refine ⟨Algebra.intNorm (𝓞 K) (𝓞 L) a, Algebra.intNorm (𝓞 K) (𝓞 L) b,
      (Algebra.intNorm_eq_zero (A := 𝓞 K) (B := 𝓞 L)).not.mpr ha,
      (Algebra.intNorm_eq_zero (A := 𝓞 K) (B := 𝓞 L)).not.mpr hb, ?_⟩
    have hnorm := congr_arg (Ideal.relNorm (𝓞 K)) hab
    simp only [map_mul, Ideal.relNorm_singleton] at hnorm
    exact hnorm
  QuotientGroup.lift (toPrincipalIdeal (𝓞 L) (FractionRing (𝓞 L))).range
    { toFun := fun I => ClassGroup.mk0 (idealRelNorm0 K L
        ⟨ClassGroup.integralRep I.1, ClassGroup.integralRep_mem_nonZeroDivisors I.ne_zero⟩)
      map_one' := by
        have h1 : ClassGroup.mk0
            ⟨ClassGroup.integralRep (1 : (FractionalIdeal (𝓞 L)⁰ (FractionRing (𝓞 L)))ˣ).1,
              ClassGroup.integralRep_mem_nonZeroDivisors
                (1 : (FractionalIdeal (𝓞 L)⁰ (FractionRing (𝓞 L)))ˣ).ne_zero⟩ =
            ClassGroup.mk0 (1 : (Ideal (𝓞 L))⁰) := by
          rw [ClassGroup.mk0_integralRep, map_one, map_one]
        simpa [map_one] using hwd h1
      map_mul' := fun I J => by
        have hm : ClassGroup.mk0
            ⟨ClassGroup.integralRep (I * J).1,
              ClassGroup.integralRep_mem_nonZeroDivisors (I * J).ne_zero⟩ =
            ClassGroup.mk0 (⟨ClassGroup.integralRep I.1,
                ClassGroup.integralRep_mem_nonZeroDivisors I.ne_zero⟩ *
              ⟨ClassGroup.integralRep J.1,
                ClassGroup.integralRep_mem_nonZeroDivisors J.ne_zero⟩) := by
          rw [ClassGroup.mk0_integralRep, map_mul, map_mul,
            ClassGroup.mk0_integralRep, ClassGroup.mk0_integralRep]
        simpa [map_mul] using hwd hm }
    (fun I hI => by
      have h1 : ClassGroup.mk0
          ⟨ClassGroup.integralRep I.1, ClassGroup.integralRep_mem_nonZeroDivisors I.ne_zero⟩ =
          ClassGroup.mk0 (1 : (Ideal (𝓞 L))⁰) := by
        rw [ClassGroup.mk0_integralRep, map_one, ← ClassGroup.Quot_mk_eq_mk]
        exact (QuotientGroup.eq_one_iff I).mpr hI
      simpa [map_one] using hwd h1)

/-- The relative class group `Cl(L/K) = ker(N_{L/K} : Cl(𝓞 L) → Cl(𝓞 K))`. -/
noncomputable def relativeClassGroup (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : Subgroup (ClassGroup (𝓞 L)) :=
  (classGroupNorm K L).ker

/-- The canonical projection from `Cl(L/K)` to the cokernel `Cl(𝓞 L) ⧸ im(i_{L/K})`. -/
noncomputable def relClassGroupToCoker (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] :
    relativeClassGroup K L →*
      ClassGroup (𝓞 L) ⧸ (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range :=
  (QuotientGroup.mk' (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range).comp
    (relativeClassGroup K L).subtype

/-- Restriction of the canonical projection `Cl(L/K) → Cl(𝓞 L) ⧸ im(i_{L/K})` to
`p`-primary components. -/
noncomputable def relClassGroupToCokerPrimary (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (p : ℕ) :
    CommGroup.primaryComponent (relativeClassGroup K L) p →*
      CommGroup.primaryComponent
        (ClassGroup (𝓞 L) ⧸ (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range) p :=
  ((relClassGroupToCoker K L).comp
    (CommGroup.primaryComponent (relativeClassGroup K L) p).subtype).codRestrict
    (CommGroup.primaryComponent _ p)
    (fun x => by
      obtain ⟨k, hk⟩ := x.2
      exact ⟨k, by
        change (relClassGroupToCoker K L x.1) ^ p ^ k = 1
        rw [← map_pow, hk, map_one]⟩)

/-- Canonical product map `Cl(𝓞 K)[p^∞] × Cl(L/K)[p^∞] → Cl(𝓞 L)[p^∞]` given by
`(c, r) ↦ i_{L/K}(c) * r`. -/
noncomputable def primarySplitHom (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (p : ℕ) :
    CommGroup.primaryComponent (ClassGroup (𝓞 K)) p ×
      CommGroup.primaryComponent (relativeClassGroup K L) p →*
      CommGroup.primaryComponent (ClassGroup (𝓞 L)) p where
  toFun cr :=
    ⟨ClassGroup.extendedHom (𝓞 K) (𝓞 L) cr.1.1 * cr.2.1.1, by
      obtain ⟨k1, hk1⟩ := cr.1.2
      obtain ⟨k2, hk2⟩ := cr.2.2
      refine ⟨k1 + k2, ?_⟩
      rw [mul_pow, ← map_pow, pow_add, pow_mul, hk1, one_pow, map_one, one_mul,
        mul_comm (p ^ k1), pow_mul]
      have h2 : (cr.2.1.1 : ClassGroup (𝓞 L)) ^ p ^ k2 = 1 := by
        simpa using congr_arg Subtype.val hk2
      rw [h2, one_pow]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    ac_rfl)

/-- The relative norm homomorphism on unit groups `(𝓞 L)ˣ →* (𝓞 K)ˣ`. -/
noncomputable def unitNorm (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : (𝓞 L)ˣ →* (𝓞 K)ˣ :=
  Units.map (RingOfIntegers.norm K)

/-- The canonical inclusion of unit groups `(𝓞 K)ˣ →* (𝓞 L)ˣ`. -/
noncomputable def unitExt (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : (𝓞 K)ˣ →* (𝓞 L)ˣ :=
  Units.map (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom

/-- The relative unit group `U_rel(L/K) = { u ∈ (𝓞 L)ˣ | N_{L/K}(u) ∈ μ(K) }`. -/
noncomputable def relativeUnits (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Subgroup (𝓞 L)ˣ :=
  (NumberField.Units.torsion K).comap (unitNorm K L)

/-- The relative pseudo-unit homomorphism `α ↦ α ^ [L : K] * (i(N_{L/K}(α)))⁻¹` on `(𝓞 L)ˣ`. -/
noncomputable def relPseudoUnitHom (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : (𝓞 L)ˣ →* (𝓞 L)ˣ where
  toFun u := u ^ Module.finrank K L * (unitExt K L (unitNorm K L u))⁻¹
  map_one' := by simp
  map_mul' u v := by
    simp only [mul_pow, map_mul, mul_inv]
    ac_rfl

/-- The subgroup of `(𝓞 L)ˣ` generated by roots of unity of `L` and relative pseudo-units. -/
noncomputable def pseudoRelUnits (K L : Type*) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] : Subgroup (𝓞 L)ˣ :=
  NumberField.Units.torsion L ⊔ (relPseudoUnitHom K L).range

theorem main :
    ∀ (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
      -- Part 1: Relative class group reduction (Cohen Theorem 7.1.5(4))
      (∀ I : (Ideal (𝓞 L))⁰,
        classGroupNorm K L (ClassGroup.mk0 I) = ClassGroup.mk0 (idealRelNorm0 K L I)) ∧
      (∀ c : ClassGroup (𝓞 K),
        classGroupNorm K L (ClassGroup.extendedHom (𝓞 K) (𝓞 L) c) = c ^ Module.finrank K L) ∧
      (∀ x : relativeClassGroup K L,
        (x : ClassGroup (𝓞 L)) ∈ (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range →
          x ^ Module.finrank K L = 1) ∧
      (∀ x : ClassGroup (𝓞 L),
        ∃ r : relativeClassGroup K L, ∃ c : ClassGroup (𝓞 K),
          x ^ Module.finrank K L = (r : ClassGroup (𝓞 L)) * ClassGroup.extendedHom (𝓞 K) (𝓞 L) c) ∧
      (∀ p : ℕ, p.Prime → Nat.Coprime p (Module.finrank K L) →
        Function.Bijective (relClassGroupToCokerPrimary K L p) ∧
        Function.Bijective (primarySplitHom K L p)) ∧
      -- Part 2: Unconditional cyclotomic application for L = K(zeta_p)
      (∀ p : ℕ, p.Prime → IsCyclotomicExtension {p} K L →
        Module.finrank K L ∣ p - 1 ∧
        Nat.Coprime p (Module.finrank K L) ∧
        Function.Bijective (relClassGroupToCokerPrimary K L p) ∧
        Function.Bijective (primarySplitHom K L p)) ∧
      -- Part 3: Relative units reduction (Cohen Section 7.3.3)
      (∀ u : (𝓞 L)ˣ, unitNorm K L (relPseudoUnitHom K L u) = 1) ∧
      pseudoRelUnits K L ≤ relativeUnits K L ∧
      (∀ u : (𝓞 L)ˣ, u ∈ relativeUnits K L ↔ u ^ Module.finrank K L ∈ pseudoRelUnits K L) ∧
      NumberField.Units.rank K + Module.finrank ℤ (Additive (relativeUnits K L)) =
        NumberField.Units.rank L ∧
      (∀ q : relativeUnits K L ⧸ (pseudoRelUnits K L).subgroupOf (relativeUnits K L),
        q ^ Module.finrank K L = 1) ∧
      Finite (relativeUnits K L ⧸ (pseudoRelUnits K L).subgroupOf (relativeUnits K L)) ∧
      Nat.card (relativeUnits K L ⧸ (pseudoRelUnits K L).subgroupOf (relativeUnits K L)) ∣
        Module.finrank K L ^ (NumberField.Units.rank L - NumberField.Units.rank K) := by
  sorry

end OMA.S_mo_50926
