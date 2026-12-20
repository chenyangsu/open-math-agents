import Mathlib

/-!
# Iwasawa Theoretic Interest in a Certain Type of Result (Quadratic Base Change of `SL_2(ℤ_p)` Extensions)

Source: https://mathoverflow.net/questions/315084
Credit: @chenyangsu (incorporating the community blueprint from @ihor-sokoliuk, desk note #748082)

MathOverflow 315084 recalls the constructions by Ohtani and Blondeau for the four odd primes
`p ∈ {107, 139, 271, 379}` of Galois extensions `E / ℚ(μ_{p^∞})`, Galois over `ℚ`, with
`Gal(E / ℚ(μ_{p^∞})) ≃ SL_2(ℤ_p)`, ramified above only finitely many rational primes, everywhere
tamely ramified, and unramified above `p`, and asks about generalizing such realizations to an
arbitrary quadratic field `K / ℚ`.

This formalizes the complete group-theoretic, infinite Galois-theoretic, and ramification
base-change theorem showing that every such realization over `ℚ(μ_{p^∞})` for any odd prime `p`
(in particular every `p ∈ {107, 139, 271, 379}`) automatically generalizes by base change
`E ↦ E K` to every quadratic field `K / ℚ`:

1. **Elementary transvections and absence of index-2 quotients in `SL_2(R)` and `SL_2(ℤ_p)`:**
   - Over every commutative local ring `R`, elementary upper and lower transvections generate
     `SL_2(R)`.
   - Whenever `2` is a unit in `R`, every transvection is a square in `SL_2(R)`; consequently
     every homomorphism `SL_2(R) →* G` into a group of exponent dividing `2` (in particular any
     group of order `2`) is trivial, and `SL_2(R)` admits no subgroup of index `2`.
   - Whenever `2` and `3` are both units in `R`, `SL_2(R)` is perfect (`commutator (SL_2(R)) = ⊤`).
   - In particular, for every odd prime `p`, `2` is a unit in `ℤ_p`, so `SL_2(ℤ_p)` is generated
     by elementary transvections, has no subgroup of index `2`, and admits no nontrivial
     homomorphism to any group of order `2`; for every prime `p ≥ 5` (including all four
     Ohtani-Blondeau primes `p ∈ {107, 139, 271, 379}`), `SL_2(ℤ_p)` is perfect.

2. **Infinite Galois base-change and ramification survival:**
   - For any field extension `Ω / F`, any (possibly infinite) Galois intermediate field `E / F`,
     and any intermediate field `K / F`:
     (a) the compositum `E ⊔ K` is Galois over `K`;
     (b) if `E ⊓ K = ⊥`, then `E` and `K` are linearly disjoint over `F` and the canonical
         restriction map `Gal((E ⊔ K) / K) →* Gal(E / F)` is a topological group isomorphism
         (`ContinuousMulEquiv` under the Krull topology);
     (c) if `K / F` is finite of degree `≤ 2` and `Gal(E / F)` admits no nontrivial homomorphism
         to a group of order `2`, then automatically `E ⊓ K = ⊥`, `E` and `K` are linearly
         disjoint over `F`, and `Gal((E ⊔ K) / K) ≃ₜ* Gal(E / F)`;
     (d) for every valuation subring `V` of `E ⊔ K` restricting to `V_E` on `E`, the restriction
         map embeds the inertia subgroup `I_V` into `I_{V_E}` and the wild ramification subgroup
         `R_V` into `R_{V_E}`, so unramifiedness and tame ramification survive base change.

3. **Quadratic base change of Ohtani-Blondeau `SL_2(ℤ_p)` realizations over `ℚ(μ_{p^∞})`:**
   - For every odd prime `p` (in particular `p ∈ {107, 139, 271, 379}`), every ambient field `Ω`
     over `ℚ`, every Galois extension `E / ℚ` containing `F = ℚ(μ_{p^∞})` with
     `Gal(E / F) ≃* SL_2(ℤ_p)`, and every quadratic field `K₀ / ℚ` (`[K₀ : ℚ] = 2`), setting
     `KF = F ⊔ K₀ = K₀(μ_{p^∞})` and `EK = E ⊔ K₀`:
     - `EK` is Galois over `ℚ`, over `K₀`, and over `KF`;
     - `E` and `KF` are disjoint and linearly disjoint over `F`;
     - `Gal(EK / KF) ≃ₜ* Gal(E / F)` and `Gal(EK / KF) ≃* SL_2(ℤ_p)`;
     - all three ramification properties (unramified outside a finite set `S` of rational primes,
       unramified above `p`, and everywhere tamely ramified) survive from `E / ℚ(μ_{p^∞})` to
       `EK / K₀(μ_{p^∞})`.
-/

namespace OMA.S_mo_315084

noncomputable section

/-- Upper elementary transvection `[[1, t], [0, 1]]` in `SL_2(R)`. -/
def upperTransvection {R : Type} [CommRing R] (t : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower elementary transvection `[[1, 0], [t, 1]]` in `SL_2(R)`. -/
def lowerTransvection {R : Type} [CommRing R] (t : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

/-- The set of all elementary upper and lower transvections in `SL_2(R)`. -/
def transvectionSet (R : Type) [CommRing R] :
    Set (Matrix.SpecialLinearGroup (Fin 2) R) :=
  Set.range upperTransvection ∪ Set.range lowerTransvection

/-- The compositum `E ⊔ K` viewed as an intermediate field of `Ω / K`. -/
def compositumOverRight {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) : IntermediateField K Ω :=
  IntermediateField.extendScalars (le_sup_right : K ≤ E ⊔ K)

/-- Canonical `F`-algebra embedding of `E` into the compositum `E ⊔ K` (viewed over `K`). -/
def embLeftToCompositum {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) : E →ₐ[F] compositumOverRight E K where
  toFun x := ⟨x.1, (le_sup_left : E ≤ E ⊔ K) x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Canonical restriction homomorphism `Gal((E ⊔ K) / K) →* Gal(E / F)` for a normal extension
`E / F` inside `Ω`. -/
def compositumRestrictHom {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E K : IntermediateField F Ω) [Normal F E] :
    (compositumOverRight E K ≃ₐ[K] compositumOverRight E K) →* (E ≃ₐ[F] E) where
  toFun σ :=
    AlgHom.restrictNormal'
      ((((compositumOverRight E K).val.restrictScalars F).comp
        (σ.toAlgHom.restrictScalars F)).comp (embLeftToCompositum E K)) E
  map_one' := by
    ext x
    exact AlgHom.restrictNormal_commutes
      ((((compositumOverRight E K).val.restrictScalars F).comp
        ((1 : compositumOverRight E K ≃ₐ[K] compositumOverRight E K).toAlgHom.restrictScalars F)).comp
        (embLeftToCompositum E K)) E x
  map_mul' σ τ := by
    ext x
    have h1 := AlgHom.restrictNormal_commutes
      ((((compositumOverRight E K).val.restrictScalars F).comp
        ((σ * τ).toAlgHom.restrictScalars F)).comp (embLeftToCompositum E K)) E x
    have hτ := AlgHom.restrictNormal_commutes
      ((((compositumOverRight E K).val.restrictScalars F).comp
        (τ.toAlgHom.restrictScalars F)).comp (embLeftToCompositum E K)) E x
    set y : E := AlgHom.restrictNormal'
      ((((compositumOverRight E K).val.restrictScalars F).comp
        (τ.toAlgHom.restrictScalars F)).comp (embLeftToCompositum E K)) E x
    have hσ := AlgHom.restrictNormal_commutes
      ((((compositumOverRight E K).val.restrictScalars F).comp
        (σ.toAlgHom.restrictScalars F)).comp (embLeftToCompositum E K)) E y
    have hy : (⟨y.1, (le_sup_left : E ≤ E ⊔ K) y.2⟩ : compositumOverRight E K) =
        τ ⟨x.1, (le_sup_left : E ≤ E ⊔ K) x.2⟩ := Subtype.ext hτ
    calc
      ((AlgHom.restrictNormal'
        ((((compositumOverRight E K).val.restrictScalars F).comp
          ((σ * τ).toAlgHom.restrictScalars F)).comp (embLeftToCompositum E K)) E x : E) : Ω)
          = (σ (τ ⟨x.1, (le_sup_left : E ≤ E ⊔ K) x.2⟩) : Ω) := h1
      _ = (σ ⟨y.1, (le_sup_left : E ≤ E ⊔ K) y.2⟩ : Ω) := by rw [← hy]
      _ = ((AlgHom.restrictNormal'
        ((((compositumOverRight E K).val.restrictScalars F).comp
          (σ.toAlgHom.restrictScalars F)).comp (embLeftToCompositum E K)) E y : E) : Ω) := hσ.symm

/-- Decomposition subgroup `D_V = {σ ∈ Gal(L / K) | σ(V) = V}` of a valuation subring `V`. -/
def decompositionSubgroup (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | V.comap σ.toRingHom = V}
  one_mem' := by
    ext x
    rfl
  mul_mem' {σ τ} hσ hτ := by
    ext x
    change σ (τ x) ∈ V ↔ x ∈ V
    exact (SetLike.ext_iff.mp hσ (τ x)).trans (SetLike.ext_iff.mp hτ x)
  inv_mem' {σ} hσ := by
    ext x
    change σ.symm x ∈ V ↔ x ∈ V
    have h1 : σ (σ.symm x) ∈ V ↔ σ.symm x ∈ V := SetLike.ext_iff.mp hσ (σ.symm x)
    simpa using h1.symm

/-- Inertia subgroup `I_V` of a valuation subring `V` in `Gal(L / K)`: automorphisms stabilizing
`V` and acting trivially on its residue field `V / m_V`. -/
def inertiaSubgroup (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | V.comap σ.toRingHom = V ∧ ∀ x ∈ V, σ x - x ∈ V.nonunits}
  one_mem' := ⟨by ext x; rfl, fun x _ => by
    change x - x ∈ V.nonunits
    rw [sub_self]
    exact V.nonunits.zero_mem⟩
  mul_mem' {σ τ} hσ hτ := by
    refine ⟨(decompositionSubgroup K V).mul_mem hσ.1 hτ.1, fun x hx => ?_⟩
    have hτx : τ x ∈ V := (SetLike.ext_iff.mp hτ.1 x).mpr hx
    have h1 : σ (τ x) - τ x ∈ V.nonunits := hσ.2 (τ x) hτx
    have h2 : τ x - x ∈ V.nonunits := hτ.2 x hx
    have heq : (σ * τ) x - x = (σ (τ x) - τ x) + (τ x - x) := by
      change σ (τ x) - x = _; ring
    rw [heq]
    exact V.nonunits.add_mem h1 h2
  inv_mem' {σ} hσ := by
    have hinvD : V.comap σ⁻¹.toRingHom = V := (decompositionSubgroup K V).inv_mem hσ.1
    refine ⟨hinvD, fun x hx => ?_⟩
    have hx' : σ.symm x ∈ V := (SetLike.ext_iff.mp hinvD x).mpr hx
    have h1 : σ (σ.symm x) - σ.symm x ∈ V.nonunits := hσ.2 (σ.symm x) hx'
    rw [AlgEquiv.apply_symm_apply] at h1
    have h2 : σ.symm x - x = -(x - σ.symm x) := by ring
    change σ.symm x - x ∈ V.nonunits
    rw [h2]
    exact V.nonunits.neg_mem h1

/-- Wild inertia (ramification) subgroup `R_V = G_1` of a valuation subring `V` in `Gal(L / K)`:
automorphisms stabilizing `V` such that `σ(x) / x - 1 ∈ m_V` for all `x ≠ 0`. -/
def ramificationSubgroup (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | V.comap σ.toRingHom = V ∧ ∀ x : L, x ≠ 0 → σ x * x⁻¹ - 1 ∈ V.nonunits}
  one_mem' := ⟨by ext x; rfl, fun x hx => by
    change x * x⁻¹ - 1 ∈ V.nonunits
    rw [mul_inv_cancel₀ hx, sub_self]
    exact V.nonunits.zero_mem⟩
  mul_mem' {σ τ} hσ hτ := by
    refine ⟨(decompositionSubgroup K V).mul_mem hσ.1 hτ.1, fun x hx => ?_⟩
    have hτx : τ x ≠ 0 := by intro h; exact hx (τ.injective (h.trans (map_zero τ).symm))
    set a := σ (τ x) * (τ x)⁻¹ - 1
    set b := τ x * x⁻¹ - 1
    have ha : a ∈ V.nonunits := hσ.2 (τ x) hτx
    have hb : b ∈ V.nonunits := hτ.2 x hx
    have heq : (σ * τ) x * x⁻¹ - 1 = a * b + a + b := by
      change σ (τ x) * x⁻¹ - 1 = (σ (τ x) * (τ x)⁻¹ - 1) * (τ x * x⁻¹ - 1) +
        (σ (τ x) * (τ x)⁻¹ - 1) + (τ x * x⁻¹ - 1)
      field_simp [hx, hτx]
      ring
    rw [heq]
    exact V.nonunits.add_mem (V.nonunits.add_mem (V.nonunits.mul_mem ha hb) ha) hb
  inv_mem' {σ} hσ := by
    have hinvD : V.comap σ⁻¹.toRingHom = V := (decompositionSubgroup K V).inv_mem hσ.1
    refine ⟨hinvD, fun x hx => ?_⟩
    have hy : σ.symm x ≠ 0 := by
      intro h; exact hx (σ.symm.injective (h.trans (map_zero σ.symm).symm))
    have ha : x * (σ.symm x)⁻¹ - 1 ∈ V.nonunits := by
      simpa using hσ.2 (σ.symm x) hy
    have hval_a : V.valuation (x * (σ.symm x)⁻¹ - 1) < 1 := V.mem_nonunits_iff.mp ha
    have hval_u : V.valuation (x * (σ.symm x)⁻¹) = 1 := by
      have hadd := V.valuation.map_add_eq_of_lt_left
        (x := (1 : L)) (y := x * (σ.symm x)⁻¹ - 1)
        (by rw [V.valuation.map_one]; exact hval_a)
      simpa [add_sub_cancel] using hadd
    have hval_inv : V.valuation (σ.symm x * x⁻¹) = 1 := by
      have hprod : (σ.symm x * x⁻¹) * (x * (σ.symm x)⁻¹) = 1 := by field_simp [hx, hy]
      have h1 : V.valuation (σ.symm x * x⁻¹) * V.valuation (x * (σ.symm x)⁻¹) = 1 := by
        rw [← map_mul, hprod, map_one]
      simpa [hval_u] using h1
    change σ.symm x * x⁻¹ - 1 ∈ V.nonunits
    rw [V.mem_nonunits_iff]
    have heq : σ.symm x * x⁻¹ - 1 = -(σ.symm x * x⁻¹) * (x * (σ.symm x)⁻¹ - 1) := by
      field_simp [hx, hy]; ring
    rw [heq, map_mul, Valuation.map_neg, hval_inv, one_mul]
    exact hval_a

/-- The `p^∞`-cyclotomic extension `ℚ(μ_{p^∞})` inside an ambient `ℚ`-field `Ω`. -/
def cyclotomicPInf (p : ℕ) (Ω : Type) [Field Ω] [Algebra ℚ Ω] : IntermediateField ℚ Ω :=
  IntermediateField.adjoin ℚ {ζ : Ω | ∃ n : ℕ, ζ ^ (p ^ n) = 1}

/-- A valuation subring `V` of a field `L` over `ℚ` lies over a rational prime `q` iff `q` is
prime and `V.valuation (q : L) < 1`. -/
def ValLiesOverNatPrime {L : Type} [Field L] [Algebra ℚ L]
    (V : ValuationSubring L) (q : ℕ) : Prop :=
  q.Prime ∧ V.valuation (algebraMap ℚ L (q : ℚ)) < 1

/-- The four odd primes `p ∈ {107, 139, 271, 379}` in Ohtani and Blondeau's constructions. -/
def ohtaniBlondeauPrimes : Finset ℕ :=
  {107, 139, 271, 379}

theorem main :
    -- Part 1: Elementary transvections and absence of index-2 quotients in SL_2(R) and SL_2(ℤ_p).
    ((∀ (R : Type) [CommRing R] [IsLocalRing R],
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
      (∀ p ∈ ohtaniBlondeauPrimes, p.Prime ∧ p ≠ 2 ∧ 5 ≤ p)) ∧
    -- Part 2: General infinite Galois base-change theorem and ramification survival.
    (∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω]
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
        (ramificationSubgroup F V_E = ⊥ → ramificationSubgroup K V = ⊥))) ∧
    -- Part 3: Quadratic base change of Ohtani-Blondeau SL_2(ℤ_p) extensions over ℚ(μ_{p^∞}).
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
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
        ∀ V : ValuationSubring EK_over_KF, ramificationSubgroup KF V = ⊥)) := by
  sorry

end

end OMA.S_mo_315084
