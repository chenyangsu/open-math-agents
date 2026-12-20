import OMAStatements.S_mo_406506

/-!
# Proof of mo-406506: Unramified constituent of Weil representation of U(2)

We construct the Weil representation Omega_{2,gamma} of U(W_2) on S(E) via the Bruhat
decomposition U(W_2) = B union B w N, prove its group homomorphism property using finite-sum
Fourier inversion and the exact unramified quadratic Gauss sum, show its unique irreducible
unramified subrepresentation is S(E)^{E^1}, and show that the Rallis map phi |-> (g |->
(Omega(g) phi)(0)) identifies S(E)^{E^1} with the unique irreducible unramified constituent
of Ind_B^{U(W_2)}(gamma).
-/

namespace Mo406506Proof

open OMA.S_mo_406506
open scoped ValuativeRel WithZero BigOperators Pointwise

/-! ### Section 1: Local field arithmetic and unramified quadratic extensions -/

section LocalFieldBasics

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

lemma valInt_eq_zero_iff (x : K) : valInt K x = 0 ↔ x = 0 := by
  simp [valInt]

lemma valInt_ne_zero {x : K} (hx : x ≠ 0) : valInt K x ≠ 0 :=
  (valInt_eq_zero_iff x).not.mpr hx

lemma valInt_le_one_iff (x : K) : valInt K x ≤ 1 ↔ x ∈ 𝒪[K] := by
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K x) ≤ 1 ↔
    ValuativeRel.valuation K x ≤ 1
  rw [← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)]
  exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.le_iff_le

lemma valInt_lt_one_iff (x : K) : valInt K x < 1 ↔ ValuativeRel.valuation K x < 1 := by
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K x) < 1 ↔
    ValuativeRel.valuation K x < 1
  rw [← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)]
  exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.lt_iff_lt

lemma valInt_add_le_max (x y : K) : valInt K (x + y) ≤ max (valInt K x) (valInt K y) := by
  have h := (ValuativeRel.valuation K).map_add x y
  have hmono := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.monotone
  rcases le_max_iff.mp h with h1 | h2
  · exact le_max_of_le_left (hmono h1)
  · exact le_max_of_le_right (hmono h2)

lemma valInt_neg (x : K) : valInt K (-x) = valInt K x := by
  simp [valInt]

lemma valInt_sub_le_max (x y : K) : valInt K (x - y) ≤ max (valInt K x) (valInt K y) := by
  rw [sub_eq_add_neg, ← valInt_neg y]
  exact valInt_add_le_max x (-y)

lemma valInt_add_eq_left {x y : K} (h : valInt K y < valInt K x) :
    valInt K (x + y) = valInt K x := by
  apply le_antisymm
  · exact (valInt_add_le_max x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have hx : x = (x + y) - y := by ring
    have hle : valInt K x ≤ max (valInt K (x + y)) (valInt K y) := by
      conv_lhs => rw [hx]
      exact valInt_sub_le_max (x + y) y
    exact not_lt_of_ge hle (max_lt hlt h)

lemma valInt_surjective : Function.Surjective (valInt K) :=
  (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).surjective.comp
    ValuativeRel.valuation_surjective

lemma exists_uniformizer (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    ∃ ϖ : K, valInt K ϖ = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
  valInt_surjective (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))

/-- The integer log of the discrete valuation (so `intLog K ϖ = -1` for a uniformizer `ϖ`). -/
noncomputable def intLog (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℤ :=
  match valInt K x with
  | 0 => 0
  | WithZero.coe n => Multiplicative.toAdd n

lemma valInt_eq_coe_intLog {x : K} (hx : x ≠ 0) :
    valInt K x = WithZero.coe (Multiplicative.ofAdd (intLog K x)) := by
  unfold intLog
  cases h : valInt K x with
  | zero => exact absurd ((valInt_eq_zero_iff x).mp h) hx
  | coe n => simp

lemma intLog_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    intLog K (x * y) = intLog K x + intLog K y := by
  have h := valInt_eq_coe_intLog (K := K) (mul_ne_zero hx hy)
  rw [map_mul, valInt_eq_coe_intLog hx, valInt_eq_coe_intLog hy, ← WithZero.coe_mul,
    ← ofAdd_add] at h
  exact (Multiplicative.ofAdd.injective (WithZero.coe_injective h)).symm

lemma intLog_one : intLog K (1 : K) = 0 := by
  have h := valInt_eq_coe_intLog (K := K) one_ne_zero
  rw [map_one] at h
  have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
  rw [h1] at h
  exact (Multiplicative.ofAdd.injective (WithZero.coe_injective h)).symm

lemma intLog_inv {x : K} (hx : x ≠ 0) : intLog K x⁻¹ = -intLog K x := by
  have h := intLog_mul (K := K) hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, intLog_one] at h
  omega

lemma intLog_pow {x : K} (hx : x ≠ 0) (n : ℕ) : intLog K (x ^ n) = (n : ℤ) * intLog K x := by
  induction n with
  | zero => simp [intLog_one]
  | succ k ih =>
    rw [pow_succ, intLog_mul (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

lemma intLog_zpow {x : K} (hx : x ≠ 0) (n : ℤ) : intLog K (x ^ n) = n * intLog K x := by
  cases n with
  | ofNat k => simpa using intLog_pow hx k
  | negSucc k =>
    rw [zpow_negSucc, intLog_inv (pow_ne_zero _ hx), intLog_pow hx, Int.negSucc_eq]
    push_cast
    ring

lemma intLog_neg (x : K) : intLog K (-x) = intLog K x := by
  simp [intLog, valInt_neg]

lemma intLog_eq_zero_of_valInt_eq_one {x : K} (hx : valInt K x = 1) : intLog K x = 0 := by
  have hne : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact zero_ne_one hx
  have h := valInt_eq_coe_intLog (K := K) hne
  rw [hx] at h
  have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
  rw [h1] at h
  exact (Multiplicative.ofAdd.injective (WithZero.coe_injective h)).symm

lemma valInt_eq_one_iff_intLog {x : K} (hx : x ≠ 0) : valInt K x = 1 ↔ intLog K x = 0 := by
  constructor
  · exact intLog_eq_zero_of_valInt_eq_one
  · intro h
    rw [valInt_eq_coe_intLog hx, h]
    rfl

lemma one_lt_card_residue (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : 1 < Nat.card 𝓀[K] := by
  have : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

lemma card_residue_pos (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := by
  exact_mod_cast (lt_trans Nat.zero_lt_one (one_lt_card_residue K))

lemma absVal_zero : absVal K 0 = 0 := by
  simp [absVal]

lemma absVal_eq_zpow {x : K} (hx : x ≠ 0) :
    absVal K x = (Nat.card 𝓀[K] : ℝ) ^ (intLog K x) := by
  unfold absVal
  rw [valInt_eq_coe_intLog hx]
  simp

lemma absVal_pos {x : K} (hx : x ≠ 0) : 0 < absVal K x := by
  rw [absVal_eq_zpow hx]
  exact zpow_pos (card_residue_pos K) _

lemma absVal_mul (x y : K) : absVal K (x * y) = absVal K x * absVal K y := by
  by_cases hx : x = 0
  · simp [hx, absVal_zero]
  by_cases hy : y = 0
  · simp [hy, absVal_zero]
  rw [absVal_eq_zpow (mul_ne_zero hx hy), absVal_eq_zpow hx, absVal_eq_zpow hy,
    intLog_mul hx hy, zpow_add₀ (ne_of_gt (card_residue_pos K))]

lemma absVal_inv (x : K) : absVal K x⁻¹ = (absVal K x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, absVal_zero]
  rw [absVal_eq_zpow (inv_ne_zero hx), absVal_eq_zpow hx, intLog_inv hx, zpow_neg]

lemma absVal_one : absVal K 1 = 1 := by
  rw [absVal_eq_zpow one_ne_zero, intLog_one, zpow_zero]

/-- The fractional ideal ball `ϖ^n 𝒪[K] = {x : K | valInt K x ≤ ofAdd (-n)}`. -/
def ballK (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℤ) : AddSubgroup K where
  carrier := { x | valInt K x ≤ WithZero.coe (Multiplicative.ofAdd (-n)) }
  zero_mem' := by simp
  add_mem' := fun hx hy => (valInt_add_le_max _ _).trans (max_le hx hy)
  neg_mem' := fun hx => by simpa [valInt_neg] using hx

lemma mem_ballK_iff (n : ℤ) (x : K) :
    x ∈ ballK K n ↔ valInt K x ≤ WithZero.coe (Multiplicative.ofAdd (-n)) := Iff.rfl

lemma mem_ballK_zero_iff (x : K) : x ∈ ballK K 0 ↔ x ∈ 𝒪[K] := by
  rw [mem_ballK_iff, neg_zero]
  exact valInt_le_one_iff x

lemma ballK_anti {m n : ℤ} (h : m ≤ n) : ballK K n ≤ ballK K m := by
  intro x hx
  rw [mem_ballK_iff] at hx ⊢
  refine hx.trans ?_
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (neg_le_neg h))

lemma mem_maximalIdeal_iff_valInt (x : 𝒪[K]) :
    x ∈ 𝓂[K] ↔ valInt K (x : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hxle : valInt K (x : K) ≤ 1 := (valInt_le_one_iff x.1).mpr x.2
  constructor
  · intro hnu
    refine lt_of_le_of_ne hxle ?_
    intro heq
    apply hnu
    have hx0 : (x : K) ≠ 0 := by intro h0; rw [h0, map_zero] at heq; exact zero_ne_one heq
    have hinv : (x : K)⁻¹ ∈ 𝒪[K] := by
      rw [← valInt_le_one_iff, map_inv₀, heq, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  · intro hlt hu
    rcases isUnit_iff_exists_inv.mp hu with ⟨y, hy⟩
    have h1 : valInt K ((x : K) * (y : K)) = 1 := by
      have := congrArg Subtype.val hy
      simp only [Subring.coe_mul, OneMemClass.coe_one] at this
      rw [this, map_one]
    rw [map_mul] at h1
    have hyle : valInt K (y : K) ≤ 1 := (valInt_le_one_iff y.1).mpr y.2
    have hprod_lt : valInt K (x : K) * valInt K (y : K) < 1 := by
      by_cases hy0 : (y : K) = 0
      · simp [hy0]
      · calc valInt K (x : K) * valInt K (y : K)
            < 1 * valInt K (y : K) := by
              rw [valInt_eq_coe_intLog hy0]
              cases hx0 : valInt K (x : K) with
              | zero => simp
              | coe nx =>
                rw [hx0] at hlt
                have h1' : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
                rw [h1', WithZero.coe_lt_coe] at hlt
                rw [one_mul, ← WithZero.coe_mul, WithZero.coe_lt_coe]
                exact mul_lt_of_lt_one_left' _ hlt
          _ = valInt K (y : K) := one_mul _
          _ ≤ 1 := hyle
    exact ne_of_lt hprod_lt h1

lemma mem_maximalIdeal_iff_ballK (x : 𝒪[K]) :
    x ∈ 𝓂[K] ↔ (x : K) ∈ ballK K 1 := by
  rw [mem_maximalIdeal_iff_valInt, mem_ballK_iff]
  by_cases hx : (x : K) = 0
  · simp [hx]
  rw [valInt_eq_coe_intLog hx]
  have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
  rw [h1, WithZero.coe_lt_coe, WithZero.coe_le_coe, Multiplicative.ofAdd_lt,
    Multiplicative.ofAdd_le]
  omega

lemma mul_mem_ballK {m n : ℤ} {x y : K} (hx : x ∈ ballK K m) (hy : y ∈ ballK K n) :
    x * y ∈ ballK K (m + n) := by
  rw [mem_ballK_iff] at hx hy ⊢
  rw [map_mul]
  calc valInt K x * valInt K y
      ≤ WithZero.coe (Multiplicative.ofAdd (-m)) * WithZero.coe (Multiplicative.ofAdd (-n)) :=
        mul_le_mul' hx hy
    _ = WithZero.coe (Multiplicative.ofAdd (-(m + n))) := by
        rw [← WithZero.coe_mul, ← ofAdd_add]
        congr 2
        omega

lemma mem_ballK_iff_exists_mul {ϖ : K}
    (hϖ : valInt K ϖ = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) (n : ℤ) (x : K) :
    x ∈ ballK K n ↔ ∃ y : 𝒪[K], x = ϖ ^ n * (y : K) := by
  have hϖ0 : ϖ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hϖn : valInt K (ϖ ^ n) = WithZero.coe (Multiplicative.ofAdd (-n)) := by
    rw [valInt_eq_coe_intLog (zpow_ne_zero n hϖ0), intLog_zpow hϖ0]
    have hlog : intLog K ϖ = -1 := by
      have := valInt_eq_coe_intLog hϖ0
      rw [hϖ] at this
      exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
    rw [hlog]
    congr 2
    ring
  constructor
  · intro hx
    rw [mem_ballK_iff, ← hϖn] at hx
    have hy : ϖ ^ (-n) * x ∈ 𝒪[K] := by
      rw [← valInt_le_one_iff, map_mul, zpow_neg, map_inv₀]
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr (valInt_ne_zero (zpow_ne_zero n hϖ0)))]
      simpa using hx
    refine ⟨⟨ϖ ^ (-n) * x, hy⟩, ?_⟩
    rw [← mul_assoc, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, one_mul]
  · rintro ⟨y, rfl⟩
    rw [mem_ballK_iff, map_mul, hϖn]
    have hy : valInt K (y : K) ≤ 1 := (valInt_le_one_iff _).mpr y.2
    simpa using mul_le_mul' (le_refl (WithZero.coe (Multiplicative.ofAdd (-n)))) hy

lemma mem_maximalIdeal_pow_iff {ϖ : K}
    (hϖ : valInt K ϖ = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) (n : ℕ) (x : 𝒪[K]) :
    x ∈ (𝓂[K] ^ n : Ideal 𝒪[K]) ↔ (x : K) ∈ ballK K (n : ℤ) := by
  have hϖ0 : ϖ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hϖ_mem : ϖ ∈ 𝒪[K] := by
    rw [← valInt_le_one_iff, hϖ]
    exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
  let π : 𝒪[K] := ⟨ϖ, hϖ_mem⟩
  have hm_eq : 𝓂[K] = Ideal.span {π} := by
    apply le_antisymm
    · intro y hy
      rw [Ideal.mem_span_singleton]
      rw [mem_maximalIdeal_iff_ballK, mem_ballK_iff_exists_mul hϖ 1] at hy
      rcases hy with ⟨z, hz⟩
      refine ⟨z, Subtype.ext ?_⟩
      simpa [π] using hz
    · rw [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal_iff_ballK, mem_ballK_iff]
      simp [π, hϖ]
  rw [hm_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, mem_ballK_iff_exists_mul hϖ n]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have := congrArg Subtype.val hz
    simpa [π] using this
  · rintro ⟨z, hz⟩
    refine ⟨z, Subtype.ext ?_⟩
    simpa [π] using hz

lemma sModEq_ideal_iff {R : Type*} [CommRing R] (I : Ideal R) (x y : R) :
    x ≡ y [SMOD (I • (⊤ : Submodule R R))] ↔ x - y ∈ I := by
  rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
  change x - y ∈ Ideal.map (RingHom.id R) I ↔ x - y ∈ I
  rw [Ideal.map_id]

/-- The quotient `ballK K k / ballK K (k + 1)` is equivalent to the residue field `𝓀[K]`. -/
noncomputable def ballKStepEquiv (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (k : ℤ) :
    (ballK K k ⧸ (ballK K (k + 1)).addSubgroupOf (ballK K k)) ≃ 𝓀[K] := by
  classical
  let ϖ : K := (exists_uniformizer K).choose
  have hϖ : valInt K ϖ = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) :=
    (exists_uniformizer K).choose_spec
  have hϖ0 : ϖ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hmul_mem : ∀ x : ballK K k, ϖ ^ (-k) * (x : K) ∈ 𝒪[K] := by
    intro x
    rcases (mem_ballK_iff_exists_mul hϖ k x.1).mp x.2 with ⟨y, hy⟩
    have : ϖ ^ (-k) * x.1 = y.1 := by
      rw [hy, ← mul_assoc, ← zpow_add₀ hϖ0]
      simp
    rw [this]
    exact y.2
  let f : ballK K k →+ 𝓀[K] :=
    { toFun := fun x => IsLocalRing.residue 𝒪[K] ⟨ϖ ^ (-k) * x.1, hmul_mem x⟩
      map_zero' := by
        have : (⟨ϖ ^ (-k) * (0 : K), hmul_mem 0⟩ : 𝒪[K]) = 0 := Subtype.ext (mul_zero _)
        change IsLocalRing.residue 𝒪[K] ⟨ϖ ^ (-k) * (0 : K), hmul_mem 0⟩ = 0
        rw [this, map_zero]
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        ext
        simp [mul_add] }
  have hker : f.ker = (ballK K (k + 1)).addSubgroupOf (ballK K k) := by
    ext x
    change IsLocalRing.residue 𝒪[K] ⟨ϖ ^ (-k) * x.1, hmul_mem x⟩ = 0 ↔ x.1 ∈ ballK K (k + 1)
    rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_ballK]
    constructor
    · intro hx
      rcases (mem_ballK_iff_exists_mul hϖ 1 _).mp hx with ⟨y, hy⟩
      rw [mem_ballK_iff_exists_mul hϖ (k + 1)]
      refine ⟨y, ?_⟩
      calc (x : K) = ϖ ^ k * (ϖ ^ (-k) * x.1) := by
            rw [← mul_assoc, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, one_mul]
        _ = ϖ ^ k * (ϖ ^ (1 : ℤ) * y.1) := by dsimp only at hy; rw [hy]
        _ = ϖ ^ (k + 1) * y.1 := by rw [← mul_assoc, ← zpow_add₀ hϖ0]
    · intro hx
      rcases (mem_ballK_iff_exists_mul hϖ (k + 1) _).mp hx with ⟨y, hy⟩
      rw [mem_ballK_iff_exists_mul hϖ 1]
      refine ⟨y, ?_⟩
      change ϖ ^ (-k) * x.1 = ϖ ^ (1 : ℤ) * y.1
      rw [hy, ← mul_assoc, ← zpow_add₀ hϖ0]
      have : -k + (k + 1) = 1 := by ring
      rw [this]
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective q
    refine ⟨⟨ϖ ^ k * y.1, (mem_ballK_iff_exists_mul hϖ k _).mpr ⟨y, rfl⟩⟩, ?_⟩
    change IsLocalRing.residue 𝒪[K] ⟨ϖ ^ (-k) * (ϖ ^ k * y.1), _⟩ = IsLocalRing.residue 𝒪[K] y
    congr 1
    ext
    dsimp only
    rw [← mul_assoc, ← zpow_add₀ hϖ0, neg_add_cancel, zpow_zero, one_mul]
  have e1 : (ballK K k ⧸ f.ker) ≃+ 𝓀[K] := QuotientAddGroup.quotientKerEquivOfSurjective f hsurj
  have e2 : (ballK K k ⧸ (ballK K (k + 1)).addSubgroupOf (ballK K k)) ≃+ (ballK K k ⧸ f.ker) :=
    QuotientAddGroup.quotientAddEquivOfEq hker.symm
  exact (e2.trans e1).toEquiv

lemma ballK_quot_finite_and_card (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (a : ℤ) (d : ℕ) :
    Finite (ballK K a ⧸ (ballK K (a + d)).addSubgroupOf (ballK K a)) ∧
    Nat.card (ballK K a ⧸ (ballK K (a + d)).addSubgroupOf (ballK K a)) = (Nat.card 𝓀[K]) ^ d := by
  induction d with
  | zero =>
    have htop : (ballK K (a + (0 : ℕ))).addSubgroupOf (ballK K a) = ⊤ := by
      ext x; simp [x.2]
    rw [htop]
    refine ⟨inferInstance, ?_⟩
    simp
  | succ n ih =>
    have hle1 : ballK K (a + (n + 1 : ℕ)) ≤ ballK K (a + (n : ℕ)) := ballK_anti (by omega)
    have hle2 : ballK K (a + (n : ℕ)) ≤ ballK K a := ballK_anti (by omega)
    let N := (ballK K (a + (n + 1 : ℕ))).addSubgroupOf (ballK K a)
    let M := (ballK K (a + (n : ℕ))).addSubgroupOf (ballK K a)
    have hNM : N ≤ M := fun x hx => hle1 hx
    let φ : (ballK K a ⧸ N) →+ (ballK K a ⧸ M) := QuotientAddGroup.map N M (AddMonoidHom.id _) hNM
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact ⟨QuotientAddGroup.mk x, rfl⟩
    have hker_equiv : φ.ker ≃+ (ballK K (a + (n : ℕ)) ⧸
        (ballK K ((a + (n : ℕ)) + 1)).addSubgroupOf (ballK K (a + (n : ℕ)))) := by
      let ψ : ballK K (a + (n : ℕ)) →+ φ.ker :=
        { toFun := fun x => ⟨QuotientAddGroup.mk ⟨x.1, hle2 x.2⟩, by
            change QuotientAddGroup.mk (s := M) ⟨x.1, hle2 x.2⟩ = 0
            rw [QuotientAddGroup.eq_zero_iff]
            exact x.2⟩
          map_zero' := by ext; rfl
          map_add' := fun x y => by ext; rfl }
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        have hx : x.1 ∈ ballK K (a + (n : ℕ)) := by
          change QuotientAddGroup.mk (s := M) x = 0 at hq
          rw [QuotientAddGroup.eq_zero_iff] at hq
          exact hq
        exact ⟨⟨x.1, hx⟩, rfl⟩
      have hψ_ker : ψ.ker = (ballK K ((a + (n : ℕ)) + 1)).addSubgroupOf (ballK K (a + (n : ℕ))) := by
        ext x
        rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
        change (⟨QuotientAddGroup.mk (s := N) ⟨x.1, hle2 x.2⟩, _⟩ : φ.ker) = 0 ↔
          x.1 ∈ ballK K ((a + (n : ℕ)) + 1)
        rw [Subtype.ext_iff, AddSubgroup.coe_zero, QuotientAddGroup.eq_zero_iff]
        change x.1 ∈ ballK K (a + (n + 1 : ℕ)) ↔ x.1 ∈ ballK K ((a + (n : ℕ)) + 1)
        have hadd : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by omega
        rw [hadd]
      exact ((QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)).symm
    have hker_fin : Finite φ.ker :=
      Finite.of_equiv 𝓀[K] (hker_equiv.toEquiv.trans (ballKStepEquiv K (a + (n : ℕ)))).symm
    have hker_card : Nat.card φ.ker = Nat.card 𝓀[K] :=
      Nat.card_congr (hker_equiv.toEquiv.trans (ballKStepEquiv K (a + (n : ℕ))))
    have : Finite (ballK K a ⧸ M) := ih.1
    have : Finite φ.ker := hker_fin
    have hq_equiv : ((ballK K a ⧸ N) ⧸ φ.ker) ≃+ (ballK K a ⧸ M) :=
      QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
    have : Finite ((ballK K a ⧸ N) ⧸ φ.ker) := Finite.of_equiv _ hq_equiv.symm.toEquiv
    have hcard_mul : Nat.card (ballK K a ⧸ N) =
        Nat.card ((ballK K a ⧸ N) ⧸ φ.ker) * Nat.card φ.ker :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
    have hfinN : Finite (ballK K a ⧸ N) := by
      have hpos : 0 < Nat.card ((ballK K a ⧸ N) ⧸ φ.ker) * Nat.card φ.ker :=
        Nat.mul_pos Nat.card_pos Nat.card_pos
      exact Nat.finite_of_card_ne_zero (by rw [hcard_mul]; omega)
    refine ⟨hfinN, ?_⟩
    rw [hcard_mul, Nat.card_congr hq_equiv.toEquiv, ih.2, hker_card, pow_succ]

end LocalFieldBasics

section UnramifiedQuadratic

variable {F E : Type}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

lemma gal_invol (hdeg : Module.finrank F E = 2) (σ : E ≃ₐ[F] E) (x : E) :
    σ (σ x) = x := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hfin : Finite (E →ₐ[F] E) := inferInstance
  have hfinAut : Finite (E ≃ₐ[F] E) :=
    Finite.of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
  have hcard : Nat.card (E ≃ₐ[F] E) ≤ 2 := by
    have h1 : Nat.card (E ≃ₐ[F] E) ≤ Nat.card (E →ₐ[F] E) :=
      Nat.card_le_card_of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
    have h2 : Nat.card (E →ₐ[F] E) ≤ Module.finrank F E := by
      simpa [Nat.card_eq_fintype_card] using card_algHom_le_finrank F E E
    omega
  have hpow : σ ^ 2 = 1 := by
    have hdvd : orderOf σ ∣ Nat.card (E ≃ₐ[F] E) := orderOf_dvd_natCard σ
    have hpos : 0 < orderOf σ := orderOf_pos σ
    have hle : orderOf σ ≤ 2 := (Nat.le_of_dvd Nat.card_pos hdvd).trans hcard
    interval_cases h : orderOf σ
    · have h1 : σ = 1 := orderOf_eq_one_iff.mp h
      simp [h1]
    · exact h ▸ pow_orderOf_eq_one σ
  have hx := congrArg (fun f : E ≃ₐ[F] E => f x) hpow
  simpa [pow_two] using hx

lemma gal_fixed_iff (hdeg : Module.finrank F E = 2) (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (x : E) : σ x = x ↔ ∃ t : F, algebraMap F E t = x := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  constructor
  · intro hx
    let S : Submodule F E := LinearMap.ker (σ.toLinearMap - LinearMap.id)
    let R : Submodule F E := Submodule.span F {(1 : E)}
    have hRS : R ≤ S := by
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨t, rfl⟩
      simp [S, Algebra.smul_def]
    have hRdim : Module.finrank F R = 1 := finrank_span_singleton one_ne_zero
    have hSne : S ≠ ⊤ := by
      intro htop
      apply hσ
      ext y
      have hy : y ∈ S := by rw [htop]; trivial
      simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
        LinearMap.id_apply, sub_eq_zero] at hy
      exact hy
    have hSlt : Module.finrank F S < Module.finrank F E := Submodule.finrank_lt hSne
    have hSle : Module.finrank F R ≤ Module.finrank F S := Submodule.finrank_mono hRS
    have hSeq : Module.finrank F R = Module.finrank F S := by omega
    have hReq : R = S := Submodule.eq_of_le_of_finrank_eq hRS hSeq
    have hxS : x ∈ S := by simp [S, hx]
    rw [← hReq] at hxS
    rcases Submodule.mem_span_singleton.mp hxS with ⟨t, ht⟩
    exact ⟨t, by simpa [Algebra.smul_def] using ht⟩
  · rintro ⟨t, rfl⟩
    exact σ.commutes t

lemma trace_and_norm_eq (hdeg : Module.finrank F E = 2) (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ0 : δ ≠ 0) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + σ x ∧
    algebraMap F E (Algebra.norm F x) = x * σ x := by
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hσδ : σ δ = -δ := eq_neg_of_add_eq_zero_right (add_comm δ (σ δ) ▸ hδ_skew)
  have hδ2_fix : σ (δ * δ) = δ * δ := by rw [map_mul, hσδ, neg_mul_neg]
  obtain ⟨d, hd⟩ := (gal_fixed_iff hdeg σ hσ (δ * δ)).mp hδ2_fix
  have hlin : LinearIndependent F ![((1 : E)), δ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one] at hg
    have hσg := congrArg σ hg
    rw [map_add, map_mul, σ.commutes, σ.commutes, hσδ, map_zero] at hσg
    have h1 : algebraMap F E (g 0 + g 0) = 0 := by
      rw [map_add]
      linear_combination hg + hσg
    have hg0 : g 0 = 0 := by
      have h2 : g 0 + g 0 = 0 := (algebraMap F E).injective (by simpa using h1)
      have : (2 : F) * g 0 = 0 := by rw [two_mul]; exact h2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hg1 : g 1 = 0 := by
      rw [hg0, map_zero, zero_add] at hg
      exact (algebraMap F E).injective (by
        simpa using (mul_eq_zero.mp hg).resolve_right hδ0)
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 2) F E :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by simp [hdeg])
  have hb0 : b 0 = 1 := by simp [b]
  have hb1 : b 1 = δ := by simp [b]
  let a0 := b.repr x 0
  let a1 := b.repr x 1
  have hx_eq : x = algebraMap F E a0 + algebraMap F E a1 * δ := by
    have hsum := (b.sum_repr x).symm
    rw [Fin.sum_univ_two, hb0, hb1] at hsum
    simpa [a0, a1, Algebra.smul_def] using hsum
  have hσx : σ x = algebraMap F E a0 - algebraMap F E a1 * δ := by
    rw [hx_eq, map_add, map_mul, σ.commutes, σ.commutes, hσδ]
    ring
  have hM : Algebra.leftMulMatrix b x = Matrix.of ![![a0, a1 * d], ![a1, a0]] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    fin_cases j
    · change b.repr (x * b 0) i = Matrix.of ![![a0, a1 * d], ![a1, a0]] i 0
      rw [hb0, mul_one]
      fin_cases i <;> simp [a0, a1]
    · change b.repr (x * b 1) i = Matrix.of ![![a0, a1 * d], ![a1, a0]] i 1
      rw [hb1]
      have hxδ : x * δ = algebraMap F E (a1 * d) + algebraMap F E a0 * δ := by
        rw [hx_eq, add_mul, mul_assoc, ← hd, map_mul]
        ring
      have hrepr : b.repr (x * δ) = Finsupp.equivFunOnFinite.symm ![a1 * d, a0] := by
        apply b.repr.symm.injective
        rw [LinearEquiv.symm_apply_apply, Module.Basis.repr_symm_apply,
          Finsupp.linearCombination_apply,
          Finsupp.sum_fintype _ _ (fun i => zero_smul F (b i))]
        rw [Fin.sum_univ_two, hb0, hb1]
        simpa [Algebra.smul_def] using hxδ
      fin_cases i <;> simp [hrepr]
  constructor
  · rw [Algebra.trace_eq_matrix_trace b, hM, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
    rw [hσx, hx_eq]
    ring
  · rw [Algebra.norm_eq_matrix_det b, hM, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul]
    rw [hσx, hx_eq, hd]
    ring

lemma valInt_gal (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (x : E) :
    valInt E (σ x) = valInt E x := by
  have hσ2 : ∀ y, σ (σ y) = y := gal_invol hdeg σ
  suffices h : ∀ y : E, ¬ valInt E (σ y) < valInt E y by
    rcases lt_trichotomy (valInt E (σ x)) (valInt E x) with hlt | heq | hgt
    · exact absurd hlt (h x)
    · exact heq
    · exact absurd (by simpa [hσ2] using hgt) (h (σ x))
  intro y hlt
  have hsum_val : valInt E (y + σ y) = valInt E y := valInt_add_eq_left hlt
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hlt
    exact lt_irrefl _ hlt
  have hsum_ne : y + σ y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hsum_val
    exact hy_ne ((valInt_eq_zero_iff y).mp hsum_val.symm)
  let z : E := y / (y + σ y)
  have hσsum : σ (y + σ y) = y + σ y := by rw [map_add, hσ2, add_comm]
  have hz_sum : z + σ z = 1 := by
    simp only [z, map_div₀, hσsum]
    rw [← add_div, div_self hsum_ne]
  have hz_val : valInt E z = 1 := by
    simp only [z, map_div₀, hsum_val]
    exact div_self (valInt_ne_zero hy_ne)
  have hσz_val : valInt E (σ z) < 1 := by
    simp only [z, map_div₀, hσsum, hsum_val]
    by_cases hσy0 : σ y = 0
    · simp [hσy0]
    · rw [valInt_eq_coe_intLog hσy0, valInt_eq_coe_intLog hy_ne] at hlt ⊢
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt] at hlt
      rw [← WithZero.coe_div, ← ofAdd_sub]
      exact WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega))
  have hprod_fix : σ (z * σ z) = z * σ z := by rw [map_mul, hσ2, mul_comm]
  obtain ⟨b, hb⟩ := (gal_fixed_iff hdeg σ hσ (z * σ z)).mp hprod_fix
  have hb_lt : valInt F b < 1 := by
    rw [← hunram, hb, map_mul, hz_val, one_mul]
    exact hσz_val
  have hb_int : b ∈ 𝒪[F] := (valInt_le_one_iff b).mp hb_lt.le
  let bO : 𝒪[F] := ⟨b, hb_int⟩
  have hbO_m : bO ∈ 𝓂[F] := (mem_maximalIdeal_iff_valInt bO).mpr hb_lt
  let a : ℕ → 𝒪[F] := Nat.rec 0 (fun _ prev => prev ^ 2 + bO)
  have ha_m : ∀ n, a n ∈ 𝓂[F] := by
    intro n
    induction n with
    | zero => exact zero_mem _
    | succ k ih =>
      change a k ^ 2 + bO ∈ 𝓂[F]
      rw [sq]
      exact add_mem (Ideal.mul_mem_left _ _ ih) hbO_m
  have ha_step : ∀ n, a (n + 1) - a n ∈ (𝓂[F] ^ (n + 1) : Ideal 𝒪[F]) := by
    intro n
    induction n with
    | zero =>
      simpa [a, pow_one] using hbO_m
    | succ k ih =>
      have hfac : a (k + 2) - a (k + 1) = (a (k + 1) + a k) * (a (k + 1) - a k) := by
        change (a (k + 1) ^ 2 + bO) - (a k ^ 2 + bO) = _
        ring
      rw [hfac, pow_succ']
      exact Ideal.mul_mem_mul (add_mem (ha_m (k + 1)) (ha_m k)) ih
  have ha_cauchy : ∀ {m n : ℕ}, m ≤ n →
      a m ≡ a n [SMOD (𝓂[F] ^ m • (⊤ : Submodule 𝒪[F] 𝒪[F]))] := by
    intro m n hmn
    rw [sModEq_ideal_iff]
    have hdiff : ∀ k, a m - a (m + k) ∈ (𝓂[F] ^ m : Ideal 𝒪[F]) := by
      intro k
      induction k with
      | zero => simp
      | succ j ih =>
        have : a m - a (m + (j + 1)) = (a m - a (m + j)) - (a (m + j + 1) - a (m + j)) := by ring
        rw [this]
        refine sub_mem ih ?_
        exact Ideal.pow_le_pow_right (by omega) (ha_step (m + j))
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hdiff k
  let _ := IsTopologicalAddGroup.rightUniformSpace F
  have _ := isUniformAddGroup_of_addCommGroup (G := F)
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (inferInstance : IsAdicComplete 𝓂[F] 𝒪[F]).toIsPrecomplete ha_cauchy
  have hL_eq : L ^ 2 - L + bO = 0 := by
    have hmem : ∀ n : ℕ, L ^ 2 - L + bO ∈ (𝓂[F] ^ n : Ideal 𝒪[F]) := by
      intro n
      have h1 : a n - L ∈ (𝓂[F] ^ n : Ideal 𝒪[F]) := (sModEq_ideal_iff _ _ _).mp (hL n)
      have h2 : a (n + 1) - L ∈ (𝓂[F] ^ n : Ideal 𝒪[F]) :=
        Ideal.pow_le_pow_right (Nat.le_succ n) ((sModEq_ideal_iff _ _ _).mp (hL (n + 1)))
      have hid : L ^ 2 - L + bO = (a (n + 1) - L) - (a n + L) * (a n - L) := by
        change L ^ 2 - L + bO = (a n ^ 2 + bO - L) - (a n + L) * (a n - L)
        ring
      rw [hid]
      exact sub_mem h2 (Ideal.mul_mem_left _ _ h1)
    obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
    by_contra hne
    have hval0 : ((L ^ 2 - L + bO : 𝒪[F]) : F) ≠ 0 := by
      intro h0
      exact hne (Subtype.ext h0)
    let k : ℕ := (-intLog F ((L ^ 2 - L + bO : 𝒪[F]) : F)).toNat + 1
    have hk := (mem_maximalIdeal_pow_iff hϖ k (L ^ 2 - L + bO)).mp (hmem k)
    rw [mem_ballK_iff, valInt_eq_coe_intLog hval0, WithZero.coe_le_coe,
      Multiplicative.ofAdd_le] at hk
    omega
  have hz_quad : (z - algebraMap F E L.1) * (z - algebraMap F E (1 - L.1)) = 0 := by
    have hLval : (L.1 : F) ^ 2 - L.1 + b = 0 := congrArg Subtype.val hL_eq
    have hLvalE : (algebraMap F E L.1) ^ 2 - algebraMap F E L.1 + algebraMap F E b = 0 := by
      simpa using congrArg (algebraMap F E) hLval
    have hzb : z ^ 2 - z + algebraMap F E b = 0 := by
      rw [hb]
      linear_combination z * hz_sum
    have hfac : (z - algebraMap F E L.1) * (z - algebraMap F E (1 - L.1)) =
        (z ^ 2 - z + algebraMap F E b) -
        ((algebraMap F E L.1) ^ 2 - algebraMap F E L.1 + algebraMap F E b) := by
      rw [map_sub, map_one]
      ring
    rw [hfac, hzb, hLvalE, sub_self]
  have hz_in_F : ∃ t : F, algebraMap F E t = z := by
    rcases mul_eq_zero.mp hz_quad with h1 | h2
    · exact ⟨L.1, (sub_eq_zero.mp h1).symm⟩
    · exact ⟨1 - L.1, (sub_eq_zero.mp h2).symm⟩
  have hσz_eq : σ z = z := (gal_fixed_iff hdeg σ hσ z).mpr hz_in_F
  rw [hσz_eq, hz_val] at hσz_val
  exact lt_irrefl 1 hσz_val

lemma card_residue_E (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x) :
    Nat.card 𝓀[E] = (Nat.card 𝓀[F]) ^ 2 := by
  classical
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  let _ := IsTopologicalAddGroup.rightUniformSpace F
  have _ := isUniformAddGroup_of_addCommGroup (G := F)
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
  have hϖE : valInt E (algebraMap F E ϖ) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    rw [hunram, hϖ]
  have hϖ0 : ϖ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  let ιO : 𝒪[F] →+* 𝒪[E] :=
    { toFun := fun x => ⟨algebraMap F E x.1, (valInt_le_one_iff _).mp (by
        rw [hunram]; exact (valInt_le_one_iff _).mpr x.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hιO_m : ∀ x : 𝒪[F], x ∈ 𝓂[F] → ιO x ∈ 𝓂[E] := by
    intro x hx
    rw [mem_maximalIdeal_iff_valInt] at hx ⊢
    change valInt E (algebraMap F E x.1) < 1
    rwa [hunram]
  let ιk : 𝓀[F] →+* 𝓀[E] := Ideal.quotientMap 𝓂[E] ιO (fun x hx => hιO_m x hx)
  letI : Algebra 𝓀[F] 𝓀[E] := ιk.toAlgebra
  have : Fintype 𝓀[E] := Fintype.ofFinite 𝓀[E]
  have : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  have : FiniteDimensional 𝓀[F] 𝓀[E] := inferInstance
  have hle : Module.finrank 𝓀[F] 𝓀[E] ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ Module.finrank 𝓀[F] 𝓀[E] := hgt
    let b := Module.finBasis 𝓀[F] 𝓀[E]
    let v : Fin 3 → 𝓀[E] := fun i => b ⟨i.1, lt_of_lt_of_le i.2 h3⟩
    have hv_lin : LinearIndependent 𝓀[F] v :=
      b.linearIndependent.comp _ (fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij))
    have hlift : ∀ i : Fin 3, ∃ u : 𝒪[E], IsLocalRing.residue 𝒪[E] u = v i :=
      fun i => IsLocalRing.residue_surjective (v i)
    choose u hu using hlift
    have hdep : ¬ LinearIndependent F (fun i : Fin 3 => (u i : E)) := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp [hdeg] at this
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hc_sum, i₀, hi₀⟩
    let S : Finset (Fin 3) := Finset.univ.filter (fun i => c i ≠ 0)
    have hS_ne : S.Nonempty := ⟨i₀, by simp [S, hi₀]⟩
    obtain ⟨j₀, hj₀S, hj₀max⟩ := Finset.exists_max_image S (fun i => intLog F (c i)) hS_ne
    have hcj0 : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    let d : Fin 3 → F := fun i => (c j₀)⁻¹ * c i
    have hd_int : ∀ i, d i ∈ 𝒪[F] := by
      intro i
      by_cases hci : c i = 0
      · simp [d, hci]
      · rw [← valInt_le_one_iff, map_mul, map_inv₀, valInt_eq_coe_intLog hcj0,
          valInt_eq_coe_intLog hci, ← WithZero.coe_inv, ← WithZero.coe_mul, ← ofAdd_neg,
          ← ofAdd_add]
        have hle' : intLog F (c i) ≤ intLog F (c j₀) :=
          hj₀max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
        exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
    have hd_j0 : d j₀ = 1 := inv_mul_cancel₀ hcj0
    have hd_sum : ∑ i : Fin 3, algebraMap F E (d i) * (u i : E) = 0 := by
      have := congrArg (fun z : E => algebraMap F E (c j₀)⁻¹ * z) hc_sum
      simp only [mul_zero, Finset.mul_sum, Algebra.smul_def] at this
      simpa [d, map_mul, mul_assoc] using this
    have hk_sum : ∑ i : Fin 3, (IsLocalRing.residue 𝒪[F] ⟨d i, hd_int i⟩) • v i = 0 := by
      have hO_sum : ∑ i : Fin 3, ιO ⟨d i, hd_int i⟩ * u i = 0 := by
        ext
        push_cast
        exact hd_sum
      have := congrArg (IsLocalRing.residue 𝒪[E]) hO_sum
      simp only [map_sum, map_mul, map_zero, hu] at this
      have hι_res : ∀ a : 𝒪[F], IsLocalRing.residue 𝒪[E] (ιO a) = ιk (IsLocalRing.residue 𝒪[F] a) :=
        fun _ => rfl
      simp only [hι_res] at this
      simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using this
    have hzero := (Fintype.linearIndependent_iff.mp hv_lin) _ hk_sum j₀
    have hone : IsLocalRing.residue 𝒪[F] ⟨d j₀, hd_int j₀⟩ = 1 := by
      change IsLocalRing.residue 𝒪[F] (⟨d j₀, hd_int j₀⟩ : 𝒪[F]) = IsLocalRing.residue 𝒪[F] 1
      congr 1; ext; exact hd_j0
    rw [hone] at hzero
    exact one_ne_zero hzero
  have hge : 2 ≤ Module.finrank 𝓀[F] 𝓀[E] := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Module.finrank 𝓀[F] 𝓀[E] := Module.finrank_pos
    have heq1 : Module.finrank 𝓀[F] 𝓀[E] = 1 := by omega
    have hιk_surj : Function.Surjective ιk := by
      intro z
      have htop : Submodule.span 𝓀[F] {(1 : 𝓀[E])} = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton one_ne_zero, heq1]
      have hz : z ∈ Submodule.span 𝓀[F] {(1 : 𝓀[E])} := by rw [htop]; trivial
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, hc⟩
      exact ⟨c, by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc⟩
    have hOE_sub : ∀ y : 𝒪[E], ∃ a : 𝒪[F], ιO a = y := by
      intro y
      have hstep : ∀ z : 𝒪[E], ∃ a : 𝒪[F], ∃ z' : 𝒪[E],
          z.1 = algebraMap F E a.1 + algebraMap F E ϖ * z'.1 := by
        intro z
        obtain ⟨c, hc⟩ := hιk_surj (IsLocalRing.residue 𝒪[E] z)
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        have hdiff : z - ιO a ∈ 𝓂[E] := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
          exact hc.symm
        rw [mem_maximalIdeal_iff_ballK, mem_ballK_iff_exists_mul hϖE 1] at hdiff
        rcases hdiff with ⟨z', hz'⟩
        refine ⟨a, z', ?_⟩
        have hz_eq : z.1 - algebraMap F E a.1 = algebraMap F E ϖ * z'.1 := by
          simpa [ιO] using hz'
        linear_combination hz_eq
      let seq : ℕ → 𝒪[F] × 𝒪[E] := Nat.rec (0, y) (fun _ p =>
        let h := hstep p.2
        (h.choose, h.choose_spec.choose))
      have hseq_spec : ∀ n, (seq n).2.1 =
          algebraMap F E (seq (n + 1)).1.1 + algebraMap F E ϖ * (seq (n + 1)).2.1 :=
        fun n => (hstep (seq n).2).choose_spec.choose_spec
      let ϖO : 𝒪[F] := ⟨ϖ, (valInt_le_one_iff ϖ).mp (by
        rw [hϖ]; exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega)))⟩
      let S : ℕ → 𝒪[F] := fun n => ∑ k ∈ Finset.range n, ϖO ^ k * (seq (k + 1)).1
      have hS_rem : ∀ n, y.1 - algebraMap F E (S n).1 = algebraMap F E (ϖ ^ n) * (seq n).2.1 := by
        intro n
        induction n with
        | zero => simp [S, seq]
        | succ k ih =>
          rw [show S (k + 1) = S k + ϖO ^ k * (seq (k + 1)).1 from by simp [S, Finset.sum_range_succ]]
          simp only [Subring.coe_add, Subring.coe_mul, SubmonoidClass.coe_pow, map_add, map_mul,
            map_pow, ϖO]
          have hs := hseq_spec k
          rw [map_pow] at ih
          rw [pow_succ]
          linear_combination ih + algebraMap F E ϖ ^ k * hs
      have hS_cauchy : ∀ {m n : ℕ}, m ≤ n →
          S m ≡ S n [SMOD (𝓂[F] ^ m • (⊤ : Submodule 𝒪[F] 𝒪[F]))] := by
        intro m n hmn
        rw [sModEq_ideal_iff, mem_maximalIdeal_pow_iff hϖ m]
        have hdiff : ((S m - S n : 𝒪[F]) : F) = -∑ k ∈ Finset.Ico m n, ϖ ^ k * (seq (k + 1)).1.1 := by
          have : S n = S m + ∑ k ∈ Finset.Ico m n, ϖO ^ k * (seq (k + 1)).1 := by
            simp only [S]
            rw [Finset.sum_range_add_sum_Ico _ hmn]
          have hval := congrArg Subtype.val this
          simp only [Subring.coe_add, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
            SubmonoidClass.coe_pow, ϖO] at hval
          rw [AddSubgroupClass.coe_sub]
          linear_combination -hval
        rw [hdiff]
        refine neg_mem (AddSubgroup.sum_mem _ fun k hk => ?_)
        have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
        have hmem1 : ϖ ^ k ∈ ballK F (m : ℤ) := by
          rw [mem_ballK_iff, map_pow, hϖ, ← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]
          exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
        have hmem2 : (seq (k + 1)).1.1 ∈ ballK F 0 := (mem_ballK_zero_iff _).mpr (seq (k + 1)).1.2
        simpa using mul_mem_ballK hmem1 hmem2
      obtain ⟨L, hL⟩ :=
        IsPrecomplete.prec (inferInstance : IsAdicComplete 𝓂[F] 𝒪[F]).toIsPrecomplete hS_cauchy
      refine ⟨L, Subtype.ext ?_⟩
      by_contra hne
      have hne0 : y.1 - algebraMap F E L.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      let n : ℕ := (-intLog E (y.1 - algebraMap F E L.1)).toNat + 1
      have h1 : (S n - L : F) ∈ ballK F (n : ℤ) :=
        (mem_maximalIdeal_pow_iff hϖ n _).mp ((sModEq_ideal_iff _ _ _).mp (hL n))
      have h1E : algebraMap F E (S n).1 - algebraMap F E L.1 ∈ ballK E (n : ℤ) := by
        rw [← map_sub, mem_ballK_iff, hunram]
        exact h1
      have h2E : y.1 - algebraMap F E (S n).1 ∈ ballK E (n : ℤ) := by
        rw [hS_rem n, mem_ballK_iff_exists_mul hϖE n]
        exact ⟨(seq n).2, by simp [map_pow]⟩
      have htot : y.1 - algebraMap F E L.1 ∈ ballK E (n : ℤ) := by
        have : y.1 - algebraMap F E L.1 =
            (y.1 - algebraMap F E (S n).1) + (algebraMap F E (S n).1 - algebraMap F E L.1) := by ring
        rw [this]
        exact add_mem h2E h1E
      rw [mem_ballK_iff, valInt_eq_coe_intLog hne0, WithZero.coe_le_coe,
        Multiplicative.ofAdd_le] at htot
      omega
    have hE_eq_F : ∀ x : E, ∃ t : F, algebraMap F E t = x := by
      intro x
      by_cases hx0 : x = 0
      · exact ⟨0, by simp [hx0]⟩
      let k : ℤ := intLog E x
      have hx_mem : algebraMap F E (ϖ ^ k) * x ∈ 𝒪[E] := by
        rw [← valInt_le_one_iff, map_mul, map_zpow₀, valInt_eq_coe_intLog hx0]
        have hϖE0 : algebraMap F E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hϖ0
        have hlog : intLog E (algebraMap F E ϖ) = -1 := by
          have := valInt_eq_coe_intLog hϖE0
          rw [hϖE] at this
          exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
        rw [valInt_eq_coe_intLog (zpow_ne_zero k hϖE0), intLog_zpow hϖE0, hlog]
        rw [← WithZero.coe_mul, ← ofAdd_add]
        have : k * -1 + k = 0 := by ring
        rw [this]
        exact le_rfl
      obtain ⟨a, ha⟩ := hOE_sub ⟨algebraMap F E (ϖ ^ k) * x, hx_mem⟩
      refine ⟨ϖ ^ (-k) * a.1, ?_⟩
      have ha' : algebraMap F E a.1 = algebraMap F E (ϖ ^ k) * x := congrArg Subtype.val ha
      rw [map_mul, ha', ← mul_assoc, ← map_mul, ← zpow_add₀ hϖ0, neg_add_cancel, zpow_zero,
        map_one, one_mul]
    have hfin1 : Module.finrank F E = 1 := by
      have htop : Submodule.span F {(1 : E)} = ⊤ := by
        ext x
        simp only [Submodule.mem_top, iff_true, Submodule.mem_span_singleton, Algebra.smul_def,
          mul_one]
        exact hE_eq_F x
      rw [← finrank_top F E, ← htop, finrank_span_singleton one_ne_zero]
    omega
  have heq2 : Module.finrank 𝓀[F] 𝓀[E] = 2 := le_antisymm hle hge
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := 𝓀[F]) (V := 𝓀[E]), heq2]

lemma sqrt_absVal_E (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    {x : E} (hx : x ≠ 0) :
    Real.sqrt (absVal E x) = (Nat.card 𝓀[F] : ℝ) ^ (intLog E x) := by
  rw [absVal_eq_zpow hx, card_residue_E hdeg hunram]
  push_cast
  rw [← zpow_natCast, ← zpow_mul,
    show ((2 : ℕ) : ℤ) * intLog E x = intLog E x * 2 from by push_cast; ring,
    zpow_mul, zpow_two,
    Real.sqrt_mul_self (le_of_lt (zpow_pos (card_residue_pos F) _))]

lemma intLog_norm (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ0 : δ ≠ 0) {x : E} (hx : x ≠ 0) :
    intLog F (Algebra.norm F x) = 2 * intLog E x := by
  have hnormE : algebraMap F E (Algebra.norm F x) = x * σ x :=
    (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 x).2
  have hσx : σ x ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hx
  have hnx : Algebra.norm F x ≠ 0 := by
    intro h0
    have := congrArg (algebraMap F E) h0
    rw [map_zero, hnormE] at this
    exact mul_ne_zero hx hσx this
  have hv1 := valInt_eq_coe_intLog (K := F) hnx
  rw [← hunram, hnormE, map_mul, valInt_gal hdeg hunram σ hσ x, valInt_eq_coe_intLog hx,
    ← WithZero.coe_mul, ← ofAdd_add] at hv1
  have := Multiplicative.ofAdd.injective (WithZero.coe_injective hv1)
  omega

lemma absVal_norm (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ0 : δ ≠ 0) (x : E) :
    absVal F (Algebra.norm F x) = absVal E x := by
  by_cases hx : x = 0
  · subst hx
    have h0 : Algebra.norm F (0 : E) = 0 :=
      (algebraMap F E).injective (by
        rw [(trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 0).2, zero_mul, map_zero])
    simp [h0, absVal_zero]
  have hσx : σ x ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hx
  have hnx : Algebra.norm F x ≠ 0 := by
    intro h0
    have := congrArg (algebraMap F E) h0
    rw [map_zero, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 x).2] at this
    exact mul_ne_zero hx hσx this
  rw [absVal_eq_zpow hnx, absVal_eq_zpow hx, intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hx,
    card_residue_E hdeg hunram]
  push_cast
  rw [← zpow_natCast, ← zpow_mul]
  congr 1

lemma exists_trace_unit (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ0 : δ ≠ 0) :
    ∃ α : 𝒪[E], valInt F (Algebra.trace F E α.1) = 1 := by
  classical
  have : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  have : Fintype 𝓀[E] := Fintype.ofFinite 𝓀[E]
  by_cases h2 : valInt F (2 : F) = 1
  · refine ⟨1, ?_⟩
    have htr1 : Algebra.trace F E (1 : E) = 2 := by
      have h1 := (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 1).1
      rw [map_one σ] at h1
      have h2' : algebraMap F E (2 : F) = (1 : E) + 1 := by
        rw [← one_add_one_eq_two, map_add, map_one]
      exact (algebraMap F E).injective (h1.trans h2'.symm)
    simpa [htr1] using h2
  · have h2le : valInt F (2 : F) ≤ 1 := by
      have h1 : valInt F (1 : F) ≤ 1 := by rw [map_one]
      simpa [one_add_one_eq_two] using (valInt_add_le_max (1 : F) 1).trans (max_le h1 h1)
    have h2m : (⟨2, (valInt_le_one_iff 2).mp h2le⟩ : 𝒪[F]) ∈ 𝓂[F] :=
      (mem_maximalIdeal_iff_valInt _).mpr (lt_of_le_of_ne h2le h2)
    have hchar2 : (2 : 𝓀[F]) = 0 := by
      have h0 := (IsLocalRing.residue_eq_zero_iff (⟨2, (valInt_le_one_iff 2).mp h2le⟩ : 𝒪[F])).mpr h2m
      have h2eq : (⟨2, (valInt_le_one_iff 2).mp h2le⟩ : 𝒪[F]) = 2 := by ext; rfl
      rw [h2eq, map_ofNat] at h0
      exact h0
    let ιO : 𝒪[F] →+* 𝒪[E] :=
      { toFun := fun x => ⟨algebraMap F E x.1, (valInt_le_one_iff _).mp (by
          rw [hunram]; exact (valInt_le_one_iff _).mpr x.2)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    let ιk : 𝓀[F] →+* 𝓀[E] := Ideal.quotientMap 𝓂[E] ιO (fun x hx => by
      rw [Ideal.mem_comap, mem_maximalIdeal_iff_valInt]
      rw [mem_maximalIdeal_iff_valInt] at hx
      change valInt E (algebraMap F E x.1) < 1
      rwa [hunram])
    have hnot_surj : ¬ Function.Surjective ιk := by
      intro hsurj
      have hcard_le : Nat.card 𝓀[E] ≤ Nat.card 𝓀[F] := Nat.card_le_card_of_surjective ιk hsurj
      have hsq := card_residue_E hdeg hunram
      have hgt1 := one_lt_card_residue F
      nlinarith
    have hex : ∃ z : 𝓀[E], ∀ c : 𝓀[F], ιk c ≠ z := by
      by_contra h
      push Not at h
      exact hnot_surj h
    obtain ⟨z, hz⟩ := hex
    obtain ⟨α, hα⟩ := IsLocalRing.residue_surjective z
    refine ⟨α, ?_⟩
    have htr_int : Algebra.trace F E α.1 ∈ 𝒪[F] := by
      rw [← valInt_le_one_iff, ← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 α.1).1]
      refine (valInt_add_le_max _ _).trans (max_le ?_ ?_)
      · exact (valInt_le_one_iff _).mpr α.2
      · rw [valInt_gal hdeg hunram σ hσ]; exact (valInt_le_one_iff _).mpr α.2
    have hnm_int : Algebra.norm F α.1 ∈ 𝒪[F] := by
      rw [← valInt_le_one_iff, ← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 α.1).2,
        map_mul, valInt_gal hdeg hunram σ hσ]
      exact mul_le_one' ((valInt_le_one_iff _).mpr α.2) ((valInt_le_one_iff _).mpr α.2)
    by_contra hne1
    have hlt1 : valInt F (Algebra.trace F E α.1) < 1 :=
      lt_of_le_of_ne ((valInt_le_one_iff _).mpr htr_int) hne1
    have htr_m : (⟨Algebra.trace F E α.1, htr_int⟩ : 𝒪[F]) ∈ 𝓂[F] :=
      (mem_maximalIdeal_iff_valInt _).mpr hlt1
    have hquadO : α * α - ιO ⟨Algebra.trace F E α.1, htr_int⟩ * α +
        ιO ⟨Algebra.norm F α.1, hnm_int⟩ = 0 := by
      ext
      have htn := trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 α.1
      change α.1 * α.1 - algebraMap F E (Algebra.trace F E α.1) * α.1 +
        algebraMap F E (Algebra.norm F α.1) = 0
      rw [htn.1, htn.2]
      ring
    have hquadk := congrArg (IsLocalRing.residue 𝒪[E]) hquadO
    simp only [map_add, map_sub, map_mul, map_zero, hα] at hquadk
    have htr0 : IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.trace F E α.1, htr_int⟩) = 0 := by
      change ιk (IsLocalRing.residue 𝒪[F] ⟨Algebra.trace F E α.1, htr_int⟩) = 0
      rw [(IsLocalRing.residue_eq_zero_iff (⟨Algebra.trace F E α.1, htr_int⟩ : 𝒪[F])).mpr htr_m,
        map_zero]
    rw [htr0, zero_mul, sub_zero] at hquadk
    have hchar2E : (2 : 𝓀[E]) = 0 := by
      have := congrArg ιk hchar2
      simpa only [map_ofNat, map_zero] using this
    have hsq_inj : Function.Injective (fun c : 𝓀[F] => c ^ 2) := by
      intro c₁ c₂ hsq
      dsimp only at hsq
      have hsub : (c₁ - c₂) ^ 2 = 0 := by
        have : (c₁ - c₂) ^ 2 = c₁ ^ 2 - c₂ ^ 2 - 2 * c₁ * c₂ + 2 * c₂ ^ 2 := by ring
        rw [this, hsq, sub_self, hchar2]
        ring
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
    have hsq_surj : Function.Surjective (fun c : 𝓀[F] => c ^ 2) :=
      Finite.injective_iff_surjective.mp hsq_inj
    obtain ⟨c, hc⟩ := hsq_surj (IsLocalRing.residue 𝒪[F] ⟨Algebra.norm F α.1, hnm_int⟩)
    have hzsq : (z - ιk c) ^ 2 = 0 := by
      have hnm_eq : IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.norm F α.1, hnm_int⟩) = (ιk c) ^ 2 := by
        change ιk (IsLocalRing.residue 𝒪[F] ⟨Algebra.norm F α.1, hnm_int⟩) = (ιk c) ^ 2
        rw [← hc, map_pow]
      have h1 : z * z + (ιk c) ^ 2 = 0 := by rwa [← hnm_eq]
      have h2 : (z - ιk c) ^ 2 = (z * z + (ιk c) ^ 2) - 2 * z * ιk c := by ring
      rw [h2, h1, hchar2E]
      ring
    exact hz c (sub_eq_zero.mp (sq_eq_zero_iff.mp hzsq)).symm

lemma trace_surj_integers (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ0 : δ ≠ 0) (c : 𝒪[F]) :
    ∃ v : 𝒪[E], Algebra.trace F E v.1 = c.1 := by
  obtain ⟨α, hα⟩ := exists_trace_unit hdeg hunram σ hσ δ hδ_skew hδ0
  have ht0 : Algebra.trace F E α.1 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hα; exact zero_ne_one hα
  have hinv_int : (Algebra.trace F E α.1)⁻¹ ∈ 𝒪[F] := by
    rw [← valInt_le_one_iff, map_inv₀, hα, inv_one]
  let u : F := (Algebra.trace F E α.1)⁻¹ * c.1
  have hu_int : u ∈ 𝒪[F] := mul_mem hinv_int c.2
  have hv_int : algebraMap F E u * α.1 ∈ 𝒪[E] := by
    rw [← valInt_le_one_iff, map_mul, hunram]
    exact mul_le_one' ((valInt_le_one_iff _).mpr hu_int) ((valInt_le_one_iff _).mpr α.2)
  refine ⟨⟨algebraMap F E u * α.1, hv_int⟩, ?_⟩
  change Algebra.trace F E (algebraMap F E u * α.1) = c.1
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  simp only [u]
  field_simp [ht0]

lemma norm_surj_one_add (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ0 : δ ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) {u : F} (hu : u - 1 ∈ ballK F (k : ℤ)) :
    ∃ y : E, y - 1 ∈ ballK E (k : ℤ) ∧ Algebra.norm F y = u := by
  let _ := IsTopologicalAddGroup.rightUniformSpace E
  have _ := isUniformAddGroup_of_addCommGroup (G := E)
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
  have hϖE : valInt E (algebraMap F E ϖ) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    rw [hunram, hϖ]
  have hstep : ∀ (n : ℕ) (y : 𝒪[E]),
      y.1 - 1 ∈ ballK E (k : ℤ) → u - Algebra.norm F y.1 ∈ ballK F ((k + n : ℕ) : ℤ) →
      ∃ y' : 𝒪[E], y'.1 - y.1 ∈ ballK E ((k + n : ℕ) : ℤ) ∧
        y'.1 - 1 ∈ ballK E (k : ℤ) ∧
        u - Algebra.norm F y'.1 ∈ ballK F ((k + n + 1 : ℕ) : ℤ) := by
    intro n y hy1 hrem
    have hy_unit : valInt E y.1 = 1 := by
      have : y.1 = 1 + (y.1 - 1) := by ring
      rw [this]
      have hlt : valInt E (y.1 - 1) < valInt E (1 : E) := by
        rw [map_one]
        exact lt_of_le_of_lt hy1 (WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
      rw [valInt_add_eq_left hlt, map_one]
    have hny_unit : valInt F (Algebra.norm F y.1) = 1 := by
      rw [← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y.1).2, map_mul,
        valInt_gal hdeg hunram σ hσ, hy_unit, mul_one]
    have hny0 : Algebra.norm F y.1 ≠ 0 := by
      intro h0; rw [h0, map_zero] at hny_unit; exact zero_ne_one hny_unit
    have hratio : u * (Algebra.norm F y.1)⁻¹ - 1 ∈ ballK F ((k + n : ℕ) : ℤ) := by
      have : u * (Algebra.norm F y.1)⁻¹ - 1 =
          (u - Algebra.norm F y.1) * (Algebra.norm F y.1)⁻¹ := by
        field_simp [hny0]
      rw [this]
      have hinv0 : (Algebra.norm F y.1)⁻¹ ∈ ballK F 0 := by
        rw [mem_ballK_zero_iff, ← valInt_le_one_iff, map_inv₀, hny_unit, inv_one]
      simpa using mul_mem_ballK hrem hinv0
    rcases (mem_ballK_iff_exists_mul hϖ ((k + n : ℕ) : ℤ) _).mp hratio with ⟨c, hc⟩
    obtain ⟨v, hv⟩ := trace_surj_integers hdeg hunram σ hσ δ hδ_skew hδ0 c
    let w : E := 1 + algebraMap F E (ϖ ^ (k + n)) * v.1
    have hw_sub : w - 1 ∈ ballK E ((k + n : ℕ) : ℤ) := by
      have : w - 1 = algebraMap F E (ϖ ^ (k + n)) * v.1 := by simp [w]
      rw [this, mem_ballK_iff_exists_mul hϖE ((k + n : ℕ) : ℤ)]
      exact ⟨v, by rw [zpow_natCast, map_pow]⟩
    have hw_int : w ∈ 𝒪[E] := by
      have : w = 1 + (w - 1) := by ring
      rw [this]
      exact add_mem (one_mem _) ((mem_ballK_zero_iff _).mp (ballK_anti (by omega) hw_sub))
    let y' : 𝒪[E] := ⟨y.1 * w, mul_mem y.2 hw_int⟩
    refine ⟨y', ?_, ?_, ?_⟩
    · have : y'.1 - y.1 = y.1 * (w - 1) := by simp [y']; ring
      rw [this]
      simpa using mul_mem_ballK ((mem_ballK_zero_iff _).mpr y.2) hw_sub
    · have : y'.1 - 1 = (y.1 - 1) + y.1 * (w - 1) := by simp [y']; ring
      rw [this]
      refine add_mem hy1 (ballK_anti (m := (k : ℤ)) (n := ((k + n : ℕ) : ℤ)) (by omega) ?_)
      simpa using mul_mem_ballK ((mem_ballK_zero_iff _).mpr y.2) hw_sub
    · have hNw : Algebra.norm F w =
          1 + ϖ ^ (k + n) * c.1 + ϖ ^ (2 * (k + n)) * Algebra.norm F v.1 := by
        apply (algebraMap F E).injective
        have htn := trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 w
        have htnv := trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 v.1
        rw [htn.2]
        simp only [w, map_add, map_mul, map_pow, map_one, σ.commutes]
        rw [← hv]
        have htrv : algebraMap F E (Algebra.trace F E v.1) = v.1 + σ v.1 := htnv.1
        have hnmv : algebraMap F E (Algebra.norm F v.1) = v.1 * σ v.1 := htnv.2
        rw [htrv, hnmv, two_mul, pow_add]
        ring
      have hNy' : Algebra.norm F y'.1 = Algebra.norm F y.1 * Algebra.norm F w := by
        simp [y', map_mul]
      have hdiff : u - Algebra.norm F y'.1 =
          - (Algebra.norm F y.1 * (ϖ ^ (2 * (k + n)) * Algebra.norm F v.1)) := by
        have hu_eq : u = Algebra.norm F y.1 * (1 + ϖ ^ (k + n) * c.1) := by
          have hc' : u * (Algebra.norm F y.1)⁻¹ = 1 + ϖ ^ (k + n) * c.1 := by
            have := congrArg (· + 1) hc
            simp only [sub_add_cancel, zpow_natCast] at this
            rw [this, add_comm]
          calc u = u * (Algebra.norm F y.1)⁻¹ * Algebra.norm F y.1 := by field_simp [hny0]
            _ = (1 + ϖ ^ (k + n) * c.1) * Algebra.norm F y.1 := by rw [hc']
            _ = Algebra.norm F y.1 * (1 + ϖ ^ (k + n) * c.1) := mul_comm _ _
        rw [hNy', hNw, hu_eq]
        ring
      rw [hdiff]
      refine neg_mem ?_
      have hny_ball : Algebra.norm F y.1 ∈ ballK F 0 := by
        rw [mem_ballK_zero_iff, ← valInt_le_one_iff, hny_unit]
      have hnv_ball : Algebra.norm F v.1 ∈ ballK F 0 := by
        rw [mem_ballK_zero_iff, ← valInt_le_one_iff, ← hunram,
          (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 v.1).2, map_mul,
          valInt_gal hdeg hunram σ hσ]
        exact mul_le_one' ((valInt_le_one_iff _).mpr v.2) ((valInt_le_one_iff _).mpr v.2)
      have hpow_ball : ϖ ^ (2 * (k + n)) ∈ ballK F ((k + n + 1 : ℕ) : ℤ) := by
        rw [mem_ballK_iff, map_pow, hϖ, ← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul]
        exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr (by omega))
      have h1 := mul_mem_ballK hpow_ball hnv_ball
      have h2 := mul_mem_ballK hny_ball h1
      simpa using h2
  let P : ℕ → Type := fun n =>
    { y : 𝒪[E] // y.1 - 1 ∈ ballK E (k : ℤ) ∧ u - Algebra.norm F y.1 ∈ ballK F ((k + n : ℕ) : ℤ) }
  have hbase : u - Algebra.norm F (1 : E) ∈ ballK F ((k + 0 : ℕ) : ℤ) := by
    simpa [map_one] using hu
  let seq : (n : ℕ) → P n := Nat.rec ⟨1, by simp, hbase⟩ (fun n p =>
    let h := hstep n p.1 p.2.1 p.2.2
    ⟨h.choose, h.choose_spec.2.1, h.choose_spec.2.2⟩)
  have hseq_diff : ∀ n, (seq (n + 1)).1.1 - (seq n).1.1 ∈ ballK E ((k + n : ℕ) : ℤ) :=
    fun n => (hstep n (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.1
  let f : ℕ → 𝒪[E] := fun n => (seq n).1
  have hf_cauchy : ∀ {m n : ℕ}, m ≤ n →
      f m ≡ f n [SMOD (𝓂[E] ^ m • (⊤ : Submodule 𝒪[E] 𝒪[E]))] := by
    intro m n hmn
    rw [sModEq_ideal_iff, mem_maximalIdeal_pow_iff hϖE m]
    have hdiff : ∀ j, (f m).1 - (f (m + j)).1 ∈ ballK E (m : ℤ) := by
      intro j
      induction j with
      | zero => simp
      | succ r ih =>
        have : (f m).1 - (f (m + (r + 1))).1 =
            ((f m).1 - (f (m + r)).1) - ((f (m + r + 1)).1 - (f (m + r)).1) := by ring
        rw [this]
        exact sub_mem ih (ballK_anti (by omega) (hseq_diff (m + r)))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hdiff j
  obtain ⟨L, hL⟩ :=
    IsPrecomplete.prec (inferInstance : IsAdicComplete 𝓂[E] 𝒪[E]).toIsPrecomplete hf_cauchy
  refine ⟨L.1, ?_, ?_⟩
  · have hLk : (f k).1 - L.1 ∈ ballK E (k : ℤ) :=
      (mem_maximalIdeal_pow_iff hϖE k _).mp ((sModEq_ideal_iff _ _ _).mp (hL k))
    have : L.1 - 1 = ((f k).1 - 1) - ((f k).1 - L.1) := by ring
    rw [this]
    exact sub_mem (seq k).2.1 hLk
  · by_contra hne
    have hne0 : u - Algebra.norm F L.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let n : ℕ := (-intLog F (u - Algebra.norm F L.1)).toNat + 1
    have hLn : (f n).1 - L.1 ∈ ballK E (n : ℤ) :=
      (mem_maximalIdeal_pow_iff hϖE n _).mp ((sModEq_ideal_iff _ _ _).mp (hL n))
    have hNdiff : Algebra.norm F (f n).1 - Algebra.norm F L.1 ∈ ballK F (n : ℤ) := by
      rw [mem_ballK_iff, ← hunram, map_sub,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 (f n).1).2,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 L.1).2]
      have hid : (f n).1 * σ (f n).1 - L.1 * σ L.1 =
          ((f n).1 - L.1) * σ (f n).1 + L.1 * σ ((f n).1 - L.1) := by
        rw [map_sub]; ring
      rw [hid]
      refine (valInt_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [map_mul, valInt_gal hdeg hunram σ hσ]
        exact (mul_le_mul' hLn ((valInt_le_one_iff _).mpr (f n).2)).trans (by simp)
      · rw [map_mul, valInt_gal hdeg hunram σ hσ]
        exact (mul_le_mul' ((valInt_le_one_iff _).mpr L.2) hLn).trans (by simp)
    have htot : u - Algebra.norm F L.1 ∈ ballK F (n : ℤ) := by
      have : u - Algebra.norm F L.1 =
          (u - Algebra.norm F (f n).1) + (Algebra.norm F (f n).1 - Algebra.norm F L.1) := by ring
      rw [this]
      exact add_mem (ballK_anti (by omega) (seq n).2.2) hNdiff
    rw [mem_ballK_iff, valInt_eq_coe_intLog hne0, WithZero.coe_le_coe,
      Multiplicative.ofAdd_le] at htot
    omega

lemma norm_surj_units (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    {u : F} (hu : valInt F u = 1) :
    ∃ y : E, valInt E y = 1 ∧ Algebra.norm F y = u := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  haveI : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  haveI : Fintype 𝓀[E] := Fintype.ofFinite 𝓀[E]
  let ιO : 𝒪[F] →+* 𝒪[E] :=
    { toFun := fun x => ⟨algebraMap F E x.1, (valInt_le_one_iff _).mp (by
        rw [hunram]; exact (valInt_le_one_iff _).mpr x.2)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  let ιk : 𝓀[F] →+* 𝓀[E] := Ideal.quotientMap 𝓂[E] ιO (fun x hx => by
    rw [Ideal.mem_comap, mem_maximalIdeal_iff_valInt]
    rw [mem_maximalIdeal_iff_valInt] at hx
    change valInt E (algebraMap F E x.1) < 1
    rwa [hunram])
  letI : Algebra 𝓀[F] 𝓀[E] := ιk.toAlgebra
  have hfin2 : Module.finrank 𝓀[F] 𝓀[E] = 2 := by
    have hcard := card_residue_E hdeg hunram
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := 𝓀[F]) (V := 𝓀[E])] at hcard
    have hgt1 : 1 < Fintype.card 𝓀[F] := by
      have := one_lt_card_residue F; rwa [Nat.card_eq_fintype_card] at this
    exact Nat.pow_right_injective hgt1 hcard
  let q : ℕ := Fintype.card 𝓀[F]
  have hqE : Fintype.card 𝓀[E] = q ^ 2 := by
    have := card_residue_E hdeg hunram
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  have hq1 : 1 < q := by
    have := one_lt_card_residue F
    rwa [Nat.card_eq_fintype_card] at this
  let σO : 𝒪[E] →+* 𝒪[E] :=
    { toFun := fun z => ⟨σ z.1, (valInt_le_one_iff _).mp (by
        rw [valInt_gal hdeg hunram σ hσ]; exact (valInt_le_one_iff _).mpr z.2)⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1) }
  let σk_ring : 𝓀[E] →+* 𝓀[E] := Ideal.quotientMap 𝓂[E] σO (fun z hz => by
    rw [Ideal.mem_comap, mem_maximalIdeal_iff_valInt]
    rw [mem_maximalIdeal_iff_valInt] at hz
    change valInt E (σ z.1) < 1
    rwa [valInt_gal hdeg hunram σ hσ])
  let σk : 𝓀[E] →ₐ[𝓀[F]] 𝓀[E] :=
    { toRingHom := σk_ring
      commutes' := fun c => by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
        change IsLocalRing.residue 𝒪[E] (σO (ιO a)) = IsLocalRing.residue 𝒪[E] (ιO a)
        congr 1; ext; exact σ.commutes a.1 }
  have hσk_ne : σk ≠ AlgHom.id 𝓀[F] 𝓀[E] := by
    intro hid
    have hσk_id : ∀ z : 𝓀[E], σk_ring z = z :=
      fun z => congrArg (fun f : 𝓀[E] →ₐ[𝓀[F]] 𝓀[E] => f z) hid
    by_cases h2 : (2 : 𝓀[E]) = 0
    · obtain ⟨α, hα⟩ := exists_trace_unit hdeg hunram σ hσ δ hδ_skew hδ0
      have htr_eq : IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.trace F E α.1, (valInt_le_one_iff _).mp hα.le⟩) =
          IsLocalRing.residue 𝒪[E] α + σk_ring (IsLocalRing.residue 𝒪[E] α) := by
        change _ = IsLocalRing.residue 𝒪[E] α + IsLocalRing.residue 𝒪[E] (σO α)
        rw [← map_add]; congr 1; ext
        exact (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 α.1).1
      rw [hσk_id, ← two_mul, h2, zero_mul] at htr_eq
      have htr_m : ιO ⟨Algebra.trace F E α.1, (valInt_le_one_iff _).mp hα.le⟩ ∈ 𝓂[E] :=
        (IsLocalRing.residue_eq_zero_iff _).mp htr_eq
      rw [mem_maximalIdeal_iff_valInt] at htr_m
      change valInt E (algebraMap F E (Algebra.trace F E α.1)) < 1 at htr_m
      rw [hunram, hα] at htr_m
      exact lt_irrefl 1 htr_m
    · let δO : 𝒪[E] := ⟨δ, (valInt_le_one_iff _).mp hδ_unit.le⟩
      have hδ_add : IsLocalRing.residue 𝒪[E] δO + σk_ring (IsLocalRing.residue 𝒪[E] δO) = 0 := by
        change IsLocalRing.residue 𝒪[E] δO + IsLocalRing.residue 𝒪[E] (σO δO) = 0
        rw [← map_add]
        have : δO + σO δO = 0 := Subtype.ext hδ_skew
        rw [this, map_zero]
      rw [hσk_id, ← two_mul] at hδ_add
      have hδk0 : IsLocalRing.residue 𝒪[E] δO = 0 := (mul_eq_zero.mp hδ_add).resolve_left h2
      have hδm : δO ∈ 𝓂[E] := (IsLocalRing.residue_eq_zero_iff δO).mp hδk0
      rw [mem_maximalIdeal_iff_valInt] at hδm
      exact lt_irrefl 1 (hδ_unit ▸ hδm)
  obtain ⟨p, hp_prime, k_exp, hk_pos, hq_eq⟩ : ∃ p, Nat.Prime p ∧ ∃ k : ℕ, 0 < k ∧ q = p ^ k := by
    have : Fact (Nat.Prime (ringChar 𝓀[F])) := ⟨CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])⟩
    obtain ⟨n, hcard⟩ := FiniteField.card 𝓀[F] (ringChar 𝓀[F])
    exact ⟨ringChar 𝓀[F], Fact.out, n, n.pos, hcard.2⟩
  have hcharpE : CharP 𝓀[E] p := by
    have hcharpF : CharP 𝓀[F] p := by
      have hpr := CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])
      have hdvd : ringChar 𝓀[F] ∣ q := by
        have : Fact (Nat.Prime (ringChar 𝓀[F])) := ⟨hpr⟩
        obtain ⟨n, hcard⟩ := FiniteField.card 𝓀[F] (ringChar 𝓀[F])
        change ringChar 𝓀[F] ∣ Fintype.card 𝓀[F]
        rw [hcard.2]; exact dvd_pow_self _ (Nat.ne_of_gt n.pos)
      have heq : ringChar 𝓀[F] = p := by
        rw [hq_eq] at hdvd
        exact (Nat.prime_dvd_prime_iff_eq hpr hp_prime).mp (hpr.dvd_of_dvd_pow hdvd)
      rw [← heq]
      exact ringChar.charP 𝓀[F]
    exact (RingHom.charP_iff_charP ιk p).mp hcharpF
  let frob_ring : 𝓀[E] →+* 𝓀[E] :=
    { toFun := fun z => z ^ q
      map_one' := one_pow q
      map_mul' := fun x y => mul_pow x y q
      map_zero' := zero_pow (by omega)
      map_add' := fun x y => by
        rw [hq_eq]
        have : Fact (Nat.Prime p) := ⟨hp_prime⟩
        have := hcharpE
        exact add_pow_char_pow x y p k_exp }
  let frob : 𝓀[E] →ₐ[𝓀[F]] 𝓀[E] :=
    { toRingHom := frob_ring
      commutes' := fun c => by
        change (ιk c) ^ Fintype.card 𝓀[F] = ιk c
        rw [← map_pow, FiniteField.pow_card] }
  have hfrob_ne : frob ≠ AlgHom.id 𝓀[F] 𝓀[E] := by
    intro hid
    have hall : ∀ z : 𝓀[E], z ^ q - z = 0 := fun z => by
      have := congrArg (fun f : 𝓀[E] →ₐ[𝓀[F]] 𝓀[E] => f z) hid
      exact sub_eq_zero.mpr this
    let P : Polynomial 𝓀[E] := Polynomial.X ^ q - Polynomial.X
    have hP0 : P ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun f => Polynomial.coeff f q) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, ite_true] at hcoeff
      have : (1 : ℕ) ≠ q := by omega
      simp [this] at hcoeff
    have hdegP : P.natDegree ≤ q := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le q
      · exact (Polynomial.natDegree_X_le).trans (by omega)
    have hroots : ∀ z : 𝓀[E], z ∈ P.roots := fun z => by
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X]
      exact hall z
    have hcard_le : Fintype.card 𝓀[E] ≤ P.roots.card := by
      have hsub : (Finset.univ : Finset 𝓀[E]).val ≤ P.roots :=
        (Multiset.le_iff_subset (Finset.nodup _)).mpr (fun z _ => hroots z)
      exact Multiset.card_le_card hsub
    have hcard_deg : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    nlinarith [hqE, hq1, hcard_le, hcard_deg, hdegP]
  have hσk_eq_frob : σk = frob := by
    have hcard_le : Fintype.card (𝓀[E] →ₐ[𝓀[F]] 𝓀[E]) ≤ 2 := by
      rw [← Nat.card_eq_fintype_card, ← hfin2]
      exact card_algHom_le_finrank 𝓀[F] 𝓀[E] 𝓀[E]
    by_contra hne
    have h3 : ({AlgHom.id 𝓀[F] 𝓀[E], frob, σk} : Finset (𝓀[E] →ₐ[𝓀[F]] 𝓀[E])).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm hne]
      · simp [Ne.symm hfrob_ne, Ne.symm hσk_ne]
    have hle' : ({AlgHom.id 𝓀[F] 𝓀[E], frob, σk} : Finset (𝓀[E] →ₐ[𝓀[F]] 𝓀[E])).card ≤
        Fintype.card (𝓀[E] →ₐ[𝓀[F]] 𝓀[E]) := Finset.card_le_univ _
    omega
  have hnorm_res : ∀ y : 𝒪[E],
      ιk (IsLocalRing.residue 𝒪[F] ⟨Algebra.norm F y.1, by
        rw [← valInt_le_one_iff, ← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y.1).2,
          map_mul, valInt_gal hdeg hunram σ hσ]
        exact mul_le_one' ((valInt_le_one_iff _).mpr y.2) ((valInt_le_one_iff _).mpr y.2)⟩) =
      (IsLocalRing.residue 𝒪[E] y) ^ (q + 1) := by
    intro y
    have hnm_mem : Algebra.norm F y.1 ∈ 𝒪[F] := by
      rw [← valInt_le_one_iff, ← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y.1).2,
        map_mul, valInt_gal hdeg hunram σ hσ]
      exact mul_le_one' ((valInt_le_one_iff _).mpr y.2) ((valInt_le_one_iff _).mpr y.2)
    change IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.norm F y.1, hnm_mem⟩) = _
    have h1 : IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.norm F y.1, hnm_mem⟩) =
        IsLocalRing.residue 𝒪[E] y * σk (IsLocalRing.residue 𝒪[E] y) := by
      change _ = IsLocalRing.residue 𝒪[E] y * IsLocalRing.residue 𝒪[E] (σO y)
      rw [← map_mul]; congr 1; ext
      exact (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y.1).2
    rw [h1, hσk_eq_frob]
    change IsLocalRing.residue 𝒪[E] y * (IsLocalRing.residue 𝒪[E] y) ^ q = _
    rw [pow_succ']
  let Nbar : 𝓀[E]ˣ →* 𝓀[F]ˣ :=
    { toFun := fun z =>
        let y : 𝒪[E] := (IsLocalRing.residue_surjective (z : 𝓀[E])).choose
        Units.mk0
          (IsLocalRing.residue 𝒪[F] ⟨Algebra.norm F y.1, by
            rw [← valInt_le_one_iff, ← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y.1).2,
              map_mul, valInt_gal hdeg hunram σ hσ]
            exact mul_le_one' ((valInt_le_one_iff _).mpr y.2) ((valInt_le_one_iff _).mpr y.2)⟩)
          (by
            intro h0
            have h1 := congrArg ιk h0
            rw [map_zero, hnorm_res, (IsLocalRing.residue_surjective (z : 𝓀[E])).choose_spec] at h1
            exact pow_ne_zero (q + 1) z.ne_zero h1)
      map_one' := by
        ext
        apply ιk.injective
        simp only [Units.val_one, map_one, Units.val_mk0]
        rw [hnorm_res, (IsLocalRing.residue_surjective ((1 : 𝓀[E]ˣ) : 𝓀[E])).choose_spec,
          Units.val_one, one_pow]
      map_mul' := fun z₁ z₂ => by
        ext
        apply ιk.injective
        simp only [Units.val_mul, map_mul, Units.val_mk0]
        rw [hnorm_res, hnorm_res, hnorm_res,
          (IsLocalRing.residue_surjective ((z₁ * z₂ : 𝓀[E]ˣ) : 𝓀[E])).choose_spec,
          (IsLocalRing.residue_surjective (z₁ : 𝓀[E])).choose_spec,
          (IsLocalRing.residue_surjective (z₂ : 𝓀[E])).choose_spec, Units.val_mul, mul_pow] }
  have hNbar_apply : ∀ z : 𝓀[E]ˣ, ιk (Nbar z : 𝓀[F]) = (z : 𝓀[E]) ^ (q + 1) := by
    intro z
    dsimp only [Nbar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0]
    rw [hnorm_res, (IsLocalRing.residue_surjective (z : 𝓀[E])).choose_spec]
  haveI : Fintype 𝓀[E]ˣ := Fintype.ofFinite 𝓀[E]ˣ
  haveI : Fintype 𝓀[F]ˣ := Fintype.ofFinite 𝓀[F]ˣ
  haveI : Fintype Nbar.ker := Fintype.ofFinite Nbar.ker
  haveI : Fintype Nbar.range := Fintype.ofFinite Nbar.range
  have hker_card : Fintype.card Nbar.ker ≤ q + 1 := by
    let P : Polynomial 𝓀[E] := Polynomial.X ^ (q + 1) - 1
    have hP0 : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f => Polynomial.coeff f (q + 1)) h0
      simp [P, Polynomial.coeff_one] at hc
    have hdegP : P.natDegree ≤ q + 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_X_pow_le (q + 1)
      · simp
    have hroots : ∀ z : Nbar.ker, ((z.1 : 𝓀[E]ˣ) : 𝓀[E]) ∈ P.roots := by
      intro z
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero, ← hNbar_apply]
      have hz : Nbar z.1 = 1 := z.2
      rw [hz, Units.val_one, map_one]
    have hinj : Function.Injective (fun z : Nbar.ker => ((z.1 : 𝓀[E]ˣ) : 𝓀[E])) :=
      fun _ _ h => Subtype.ext (Units.ext h)
    calc Fintype.card Nbar.ker
        = (Finset.univ.image (fun z : Nbar.ker => ((z.1 : 𝓀[E]ˣ) : 𝓀[E]))).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      _ ≤ P.roots.card := by
          refine Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr ?_)
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
          exact hroots z
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ q + 1 := hdegP
  have hNbar_surj : Function.Surjective Nbar := by
    have hrange_mul := Subgroup.card_mul_index Nbar.ker
    have heq_range : Fintype.card Nbar.range = Nbar.ker.index := by
      rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange Nbar).symm.toEquiv
    have hcardE : Fintype.card 𝓀[E]ˣ = q ^ 2 - 1 := by
      rw [← hqE]
      convert Fintype.card_units (α := 𝓀[E])
    have hcardF : Fintype.card 𝓀[F]ˣ = q - 1 := by
      change Fintype.card 𝓀[F]ˣ = Fintype.card 𝓀[F] - 1
      convert Fintype.card_units (α := 𝓀[F])
    have hmul : Fintype.card Nbar.ker * Fintype.card Nbar.range = q ^ 2 - 1 := by
      rw [heq_range, ← hcardE]
      simpa [Nat.card_eq_fintype_card] using hrange_mul
    have hge : q - 1 ≤ Fintype.card Nbar.range := by
      have hfac : (q + 1) * (q - 1) = q ^ 2 - 1 := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
        ring
      by_contra hlt
      push Not at hlt
      have : Fintype.card Nbar.ker * Fintype.card Nbar.range < (q + 1) * (q - 1) := by
        nlinarith [hker_card, hlt]
      omega
    have hle : Fintype.card Nbar.range ≤ Fintype.card 𝓀[F]ˣ := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have htop : Nbar.range = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      omega
    intro c
    have hc : c ∈ Nbar.range := by rw [htop]; trivial
    exact hc
  have hu_int : u ∈ 𝒪[F] := (valInt_le_one_iff u).mp hu.le
  let uO : 𝒪[F] := ⟨u, hu_int⟩
  have hu_res0 : IsLocalRing.residue 𝒪[F] uO ≠ 0 := by
    intro h0
    have hm := (IsLocalRing.residue_eq_zero_iff uO).mp h0
    rw [mem_maximalIdeal_iff_valInt] at hm
    exact lt_irrefl 1 (hu ▸ hm)
  obtain ⟨z, hz⟩ := hNbar_surj (Units.mk0 (IsLocalRing.residue 𝒪[F] uO) hu_res0)
  obtain ⟨y₀, hy₀⟩ := IsLocalRing.residue_surjective (z : 𝓀[E])
  have hy₀_unit : valInt E y₀.1 = 1 := by
    by_contra hne
    have hlt : valInt E y₀.1 < 1 := lt_of_le_of_ne ((valInt_le_one_iff _).mpr y₀.2) hne
    have hm : y₀ ∈ 𝓂[E] := (mem_maximalIdeal_iff_valInt _).mpr hlt
    have h0 : IsLocalRing.residue 𝒪[E] y₀ = 0 :=
      (IsLocalRing.residue_eq_zero_iff y₀).mpr hm
    rw [hy₀] at h0
    exact z.ne_zero h0
  have hny₀_unit : valInt F (Algebra.norm F y₀.1) = 1 := by
    rw [← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y₀.1).2, map_mul,
      valInt_gal hdeg hunram σ hσ, hy₀_unit, mul_one]
  have hny₀0 : Algebra.norm F y₀.1 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hny₀_unit; exact zero_ne_one hny₀_unit
  have hny₀_int : Algebra.norm F y₀.1 ∈ 𝒪[F] := (valInt_le_one_iff _).mp hny₀_unit.le
  have hcong : u - Algebra.norm F y₀.1 ∈ ballK F 1 := by
    rw [← mem_maximalIdeal_iff_ballK (⟨u - Algebra.norm F y₀.1, sub_mem hu_int hny₀_int⟩ : 𝒪[F]),
      ← IsLocalRing.residue_eq_zero_iff]
    have hsub : IsLocalRing.residue 𝒪[F] (⟨u - Algebra.norm F y₀.1, sub_mem hu_int hny₀_int⟩ : 𝒪[F]) =
        IsLocalRing.residue 𝒪[F] uO - IsLocalRing.residue 𝒪[F] ⟨Algebra.norm F y₀.1, hny₀_int⟩ := by
      rw [← map_sub]; congr 1
    rw [hsub, sub_eq_zero]
    apply ιk.injective
    have hz' : ιk (IsLocalRing.residue 𝒪[F] uO) = (z : 𝓀[E]) ^ (q + 1) := by
      have := congrArg (fun x : 𝓀[F]ˣ => ιk (x : 𝓀[F])) hz
      rw [hNbar_apply] at this
      exact this.symm
    rw [hz', hnorm_res, hy₀]
  have hratio : u * (Algebra.norm F y₀.1)⁻¹ - 1 ∈ ballK F (1 : ℕ) := by
    have : u * (Algebra.norm F y₀.1)⁻¹ - 1 = (u - Algebra.norm F y₀.1) * (Algebra.norm F y₀.1)⁻¹ := by
      field_simp [hny₀0]
    rw [this]
    have hinv0 : (Algebra.norm F y₀.1)⁻¹ ∈ ballK F 0 := by
      rw [mem_ballK_zero_iff, ← valInt_le_one_iff, map_inv₀, hny₀_unit, inv_one]
    simpa using mul_mem_ballK hcong hinv0
  obtain ⟨y₁, hy₁_sub, hy₁_norm⟩ :=
    norm_surj_one_add hdeg hunram σ hσ δ hδ_skew hδ0 1 le_rfl hratio
  have hy₁_unit : valInt E y₁ = 1 := by
    have : y₁ = 1 + (y₁ - 1) := by ring
    rw [this]
    have hlt : valInt E (y₁ - 1) < valInt E (1 : E) := by
      rw [map_one]
      exact lt_of_le_of_lt hy₁_sub (WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
    rw [valInt_add_eq_left hlt, map_one]
  refine ⟨y₀.1 * y₁, ?_, ?_⟩
  · rw [map_mul, hy₀_unit, hy₁_unit, mul_one]
  · rw [map_mul, hy₁_norm]
    field_simp [hny₀0]

lemma quadChar_eq_neg_one_zpow (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1) (x : Fˣ) :
    quadChar F E x = (-1 : ℂ) ^ (intLog F (x : F)) := by
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  unfold quadChar
  have hiff : (∃ y : Eˣ, Algebra.norm F (y : E) = (x : F)) ↔ Even (intLog F (x : F)) := by
    constructor
    · rintro ⟨y, hy⟩
      have hlog := intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 y.ne_zero
      rw [hy] at hlog
      exact ⟨intLog E (y : E), by omega⟩
    · rintro ⟨k, hk⟩
      obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
      have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
      have hϖ_log : intLog F ϖ = -1 := by
        have := valInt_eq_coe_intLog hϖ0
        rw [hϖ] at this
        exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
      let u : F := (x : F) * ϖ ^ (2 * k)
      have hu_unit : valInt F u = 1 := by
        rw [valInt_eq_one_iff_intLog (mul_ne_zero x.ne_zero (zpow_ne_zero _ hϖ0)),
          intLog_mul x.ne_zero (zpow_ne_zero _ hϖ0), intLog_zpow hϖ0, hϖ_log]
        omega
      obtain ⟨y₁, hy₁_unit, hy₁_norm⟩ :=
        norm_surj_units hdeg hunram σ hσ δ hδ_skew hδ_unit hu_unit
      have hy₁0 : y₁ ≠ 0 := by intro h0; rw [h0, map_zero] at hy₁_unit; exact zero_ne_one hy₁_unit
      let y : E := algebraMap F E (ϖ ^ (-k)) * y₁
      have hy0 : y ≠ 0 := mul_ne_zero
        ((map_ne_zero_iff _ (algebraMap F E).injective).mpr (zpow_ne_zero _ hϖ0)) hy₁0
      refine ⟨Units.mk0 y hy0, ?_⟩
      change Algebra.norm F (algebraMap F E (ϖ ^ (-k)) * y₁) = (x : F)
      rw [map_mul, hy₁_norm]
      have hnorm_alg : Algebra.norm F (algebraMap F E (ϖ ^ (-k))) = (ϖ ^ (-k)) ^ 2 := by
        apply (algebraMap F E).injective
        rw [(trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).2, σ.commutes, map_pow, sq]
      rw [hnorm_alg, ← zpow_natCast, ← zpow_mul]
      simp only [u]
      rw [mul_left_comm, ← zpow_add₀ hϖ0]
      have : -k * (2 : ℕ) + 2 * k = 0 := by push_cast; ring
      rw [this, zpow_zero, mul_one]
  by_cases hev : Even (intLog F (x : F))
  · rw [if_pos (hiff.mpr hev)]
    exact (hev.neg_one_zpow (α := ℂ)).symm
  · rw [if_neg (fun h => hev (hiff.mp h))]
    have hodd : Odd (intLog F (x : F)) := Int.not_even_iff_odd.mp hev
    exact (hodd.neg_one_zpow (α := ℂ)).symm

lemma gamma_eq_neg_one_zpow (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x)
    (a : Eˣ) :
    γ a = (-1 : ℂ) ^ (intLog E (a : E)) := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hϖ_log : intLog F ϖ = -1 := by
    have := valInt_eq_coe_intLog hϖ0
    rw [hϖ] at this
    exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
  have hϖE0 : algebraMap F E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hϖ0
  have hϖE_log : intLog E (algebraMap F E ϖ) = -1 := by
    have := valInt_eq_coe_intLog hϖE0
    rw [hunram, hϖ] at this
    exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
  let k : ℤ := intLog E (a : E)
  let ϖu : Fˣ := Units.mk0 ϖ hϖ0
  let ϖEu : Eˣ := Units.map (algebraMap F E).toMonoidHom ϖu
  let u : Eˣ := a * ϖEu ^ k
  have hu_unit : valInt E (u : E) = 1 := by
    rw [valInt_eq_one_iff_intLog u.ne_zero]
    have huval : (u : E) = (a : E) * (algebraMap F E ϖ) ^ k := by
      simp [u, ϖEu, ϖu]
    rw [huval, intLog_mul a.ne_zero (zpow_ne_zero k hϖE0), intLog_zpow hϖE0, hϖE_log]
    omega
  have ha_eq : a = u * ϖEu ^ (-k) := by
    simp only [u, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  conv_lhs => rw [ha_eq]
  rw [map_mul, hγ_unram u hu_unit, one_mul, map_zpow,
    hγ_res ϖu, quadChar_eq_neg_one_zpow hdeg hunram σ hσ δ hδ_skew hδ_unit ϖu]
  have hϖu_val : (ϖu : F) = ϖ := rfl
  rw [hϖu_val, hϖ_log, ← zpow_mul]
  have : (-1 : ℤ) * (-k) = k := by ring
  rw [this]

end UnramifiedQuadratic

/-! ### Section 2: Haar integral bridge, Schwartz space, Fourier inversion, and Gauss sum -/

section HaarAndFourier

variable {F E : Type}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

lemma isOpen_ballK {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℤ) : IsOpen (ballK K n : Set K) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  have _ := isUniformAddGroup_of_addCommGroup (G := K)
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer K
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hpre : (ballK K n : Set K) = (fun x : K => ϖ ^ (-n) * x) ⁻¹' (𝒪[K] : Set K) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, mem_ballK_iff_exists_mul hϖ n]
    constructor
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc, ← zpow_add₀ hϖ0, neg_add_cancel, zpow_zero, one_mul]
      exact y.2
    · intro hx
      refine ⟨⟨ϖ ^ (-n) * x, hx⟩, ?_⟩
      rw [← mul_assoc, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, one_mul]
  rw [hpre]
  exact (Valued.isOpen_integer K).preimage (continuous_const.mul continuous_id)

lemma isClosed_ballK {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℤ) : IsClosed (ballK K n : Set K) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace K
  have _ := isUniformAddGroup_of_addCommGroup (G := K)
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer K
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hpre : (ballK K n : Set K) = (fun x : K => ϖ ^ (-n) * x) ⁻¹' (𝒪[K] : Set K) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, mem_ballK_iff_exists_mul hϖ n]
    constructor
    · rintro ⟨y, rfl⟩
      rw [← mul_assoc, ← zpow_add₀ hϖ0, neg_add_cancel, zpow_zero, one_mul]
      exact y.2
    · intro hx
      refine ⟨⟨ϖ ^ (-n) * x, hx⟩, ?_⟩
      rw [← mul_assoc, ← zpow_add₀ hϖ0, add_neg_cancel, zpow_zero, one_mul]
  rw [hpre]
  exact (Valued.isClosed_integer K).preimage (continuous_const.mul continuous_id)

lemma isCompact_ballK {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℤ) : IsCompact (ballK K n : Set K) := by
  let r : ValuativeRel.ValueGroupWithZero K :=
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm
      (WithZero.coe (Multiplicative.ofAdd (-n)))
  have hset : (ballK K n : Set K) = { x : K | ValuativeRel.valuation K x ≤ r } := by
    ext x
    change valInt K x ≤ WithZero.coe (Multiplicative.ofAdd (-n)) ↔
      ValuativeRel.valuation K x ≤ r
    have h1 : WithZero.coe (Multiplicative.ofAdd (-n)) =
        IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K r := by simp [r]
    rw [h1]
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.le_iff_le
  rw [hset]
  exact IsNonarchimedeanLocalField.isCompact_closedBall K r

lemma exists_ballK_subset_nhds {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {s : Set K} (hs : s ∈ nhds (0 : K)) :
    ∃ N : ℕ, (ballK K (N : ℤ) : Set K) ⊆ s := by
  obtain ⟨r, hr, hrs⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp hs
  let r' : ℤᵐ⁰ := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K r
  have hr'0 : r' ≠ 0 := by
    intro h0
    apply hr
    have := congrArg (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm h0
    simpa [r'] using this
  cases hr'eq : r' with
  | zero => exact absurd hr'eq hr'0
  | coe m =>
    let N : ℕ := (-Multiplicative.toAdd m).toNat + 1
    refine ⟨N, fun x hx => hrs ?_⟩
    have hlt : valInt K x < r' := by
      rw [hr'eq]
      have hx' : valInt K x ≤ WithZero.coe (Multiplicative.ofAdd (-(N : ℤ))) := hx
      exact lt_of_le_of_lt hx' (WithZero.coe_lt_coe.mpr (by
        rw [← ofAdd_toAdd m, Multiplicative.ofAdd_lt]
        omega))
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.lt_iff_lt.mp hlt

lemma mem_schwartz_iff {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (f : K → ℂ) :
    f ∈ Schwartz K ↔
      ∃ M N : ℕ,
        (∀ y : K, y ∉ ballK K (-(M : ℤ)) → f y = 0) ∧
        (∀ y z : K, z ∈ ballK K (N : ℤ) → f (y + z) = f y) := by
  classical
  constructor
  · rintro ⟨hloc, hcomp⟩
    have hcov : tsupport f ⊆ ⋃ m : ℕ, (ballK K (-(m : ℤ)) : Set K) := by
      intro x _
      rw [Set.mem_iUnion]
      by_cases hx : x = 0
      · exact ⟨0, by simp [hx]⟩
      · refine ⟨(intLog K x).toNat, ?_⟩
        rw [SetLike.mem_coe, mem_ballK_iff, valInt_eq_coe_intLog hx, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le]
        omega
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun m : ℕ => (ballK K (-(m : ℤ)) : Set K))
      (fun m => isOpen_ballK _) hcov
    let M : ℕ := t.sup id
    have hsupp : ∀ y : K, y ∉ ballK K (-(M : ℤ)) → f y = 0 := by
      intro y hy
      by_contra hne
      have hyt : y ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hne)
      have hyu := ht hyt
      rw [Set.mem_iUnion₂] at hyu
      rcases hyu with ⟨m, hm, hym⟩
      have hmM : m ≤ M := Finset.le_sup (f := id) hm
      exact hy (ballK_anti (by omega) hym)
    have hloc_ball : ∀ y : K, ∃ n : ℕ, ∀ z ∈ ballK K (n : ℤ), f (y + z) = f y := by
      intro y
      have hpre : (fun z => y + z) ⁻¹' (f ⁻¹' {f y}) ∈ nhds (0 : K) := by
        have hopen : IsOpen (f ⁻¹' {f y}) := hloc {f y}
        have hmem : y ∈ f ⁻¹' {f y} := rfl
        have hcont : Continuous (fun z : K => y + z) := continuous_const.add continuous_id
        exact (hopen.preimage hcont).mem_nhds (by simpa using hmem)
      obtain ⟨n, hn⟩ := exists_ballK_subset_nhds hpre
      exact ⟨n, fun z hz => hn hz⟩
    choose n_of hn_of using hloc_ball
    have hcompM : IsCompact (ballK K (-(M : ℤ)) : Set K) := isCompact_ballK _
    have hcov2 : (ballK K (-(M : ℤ)) : Set K) ⊆
        ⋃ y : ballK K (-(M : ℤ)), (fun z => z - y.1) ⁻¹' (ballK K (n_of y.1 : ℤ) : Set K) := by
      intro y hy
      rw [Set.mem_iUnion]
      exact ⟨⟨y, hy⟩, by simp⟩
    obtain ⟨s, hs⟩ := hcompM.elim_finite_subcover
      (fun y : ballK K (-(M : ℤ)) => (fun z => z - y.1) ⁻¹' (ballK K (n_of y.1 : ℤ) : Set K))
      (fun y => (isOpen_ballK _).preimage (continuous_id.sub continuous_const)) hcov2
    let N : ℕ := max M (s.sup (fun y => n_of y.1))
    refine ⟨M, N, hsupp, fun y z hz => ?_⟩
    by_cases hyM : y ∈ ballK K (-(M : ℤ))
    · have hyu := hs hyM
      rw [Set.mem_iUnion₂] at hyu
      rcases hyu with ⟨y₀, hy₀s, hy₀⟩
      have hle : n_of y₀.1 ≤ N := le_trans (Finset.le_sup (f := fun y : ballK K (-(M : ℤ)) => n_of y.1) hy₀s) (le_max_right _ _)
      have hz' : z ∈ ballK K (n_of y₀.1 : ℤ) := ballK_anti (by omega) hz
      have hy0_eq : f y = f y₀.1 := by
        have h1 : y = y₀.1 + (y - y₀.1) := by ring
        rw [h1]
        exact hn_of y₀.1 (y - y₀.1) hy₀
      have hyz_eq : f (y + z) = f y₀.1 := by
        have h1 : y + z = y₀.1 + ((y - y₀.1) + z) := by ring
        rw [h1]
        exact hn_of y₀.1 _ (add_mem hy₀ hz')
      rw [hyz_eq, hy0_eq]
    · have hzM : z ∈ ballK K (-(M : ℤ)) := ballK_anti (by omega) hz
      have hyzM : y + z ∉ ballK K (-(M : ℤ)) := by
        intro hmem
        have : y = (y + z) - z := by ring
        rw [this] at hyM
        exact hyM (sub_mem hmem hzM)
      rw [hsupp y hyM, hsupp (y + z) hyzM]
  · rintro ⟨M, N, hsupp, hinv⟩
    constructor
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have hmem : (fun y => y - x) ⁻¹' (ballK K (N : ℤ) : Set K) ∈ nhds x :=
        ((isOpen_ballK _).preimage (continuous_id.sub continuous_const)).mem_nhds (by simp)
      filter_upwards [hmem] with y hy
      have : y = x + (y - x) := by ring
      rw [this]
      exact hinv x (y - x) hy
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_ballK (-(M : ℤ))) ?_
      intro y hy
      by_contra hnot
      exact Function.mem_support.mp hy (hsupp y hnot)

lemma haar_ballE_measure_nat (N : ℕ) :
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    MeasureTheory.Measure.addHaarMeasure (compactInt E) (ballK E (N : ℤ) : Set E) =
      ((Nat.card 𝓀[E] : ENNReal) ^ N)⁻¹ := by
  classical
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let μ := MeasureTheory.Measure.addHaarMeasure (compactInt E)
  have hμ0 : μ (ballK E 0 : Set E) = 1 := by
    have hset : (ballK E 0 : Set E) = (compactInt E : Set E) := by
      ext x; exact mem_ballK_zero_iff x
    rw [hset]
    exact MeasureTheory.Measure.addHaarMeasure_self
  let Q := ballK E 0 ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E 0)
  have hQ_fc := ballK_quot_finite_and_card E 0 N
  haveI : Finite Q := by simpa [Q] using hQ_fc.1
  haveI : Fintype Q := Fintype.ofFinite Q
  have hQ_card : Fintype.card Q = (Nat.card 𝓀[E]) ^ N := by
    rw [← Nat.card_eq_fintype_card]
    simpa [Q] using hQ_fc.2
  have hunion : (ballK E 0 : Set E) =
      ⋃ q ∈ (Finset.univ : Finset Q),
        ((Quotient.out q : ballK E 0).1 +ᵥ (ballK E (N : ℤ) : Set E)) := by
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_vadd_set,
      vadd_eq_add]
    constructor
    · intro hx
      let q : Q := QuotientAddGroup.mk ⟨x, hx⟩
      refine ⟨q, x - (Quotient.out q).1, ?_, by ring⟩
      have hmk : QuotientAddGroup.mk (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E 0))
          (⟨x, hx⟩ - Quotient.out q) = 0 := by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
      rw [QuotientAddGroup.eq_zero_iff] at hmk
      exact hmk
    · rintro ⟨q, z, hz, rfl⟩
      exact add_mem (Quotient.out q).2 (ballK_anti (by omega) hz)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Q) : Set Q)
      (fun q => (Quotient.out q : ballK E 0).1 +ᵥ (ballK E (N : ℤ) : Set E)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hxeq⟩
    simp only [vadd_eq_add] at hxeq
    apply hne
    have hdiff : (Quotient.out q₁).1 - (Quotient.out q₂).1 ∈ ballK E (N : ℤ) := by
      have : (Quotient.out q₁).1 - (Quotient.out q₂).1 = z₂ - z₁ := by linear_combination -hxeq
      rw [this]
      exact sub_mem hz₂ hz₁
    have hmk : QuotientAddGroup.mk (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E 0))
        (Quotient.out q₁ - Quotient.out q₂) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      exact hdiff
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq',
      sub_eq_zero] at hmk
    exact hmk
  have hmeas : ∀ q : Q,
      MeasurableSet ((Quotient.out q : ballK E 0).1 +ᵥ (ballK E (N : ℤ) : Set E)) := fun q =>
    ((isOpen_ballK (K := E) (N : ℤ)).vadd _).measurableSet
  have hsum : μ (ballK E 0 : Set E) =
      ∑ q : Q, μ ((Quotient.out q : ballK E 0).1 +ᵥ (ballK E (N : ℤ) : Set E)) := by
    rw [hunion, MeasureTheory.measure_biUnion_finset hdisj (fun q _ => hmeas q)]
  have hvadd : ∀ q : Q,
      μ ((Quotient.out q : ballK E 0).1 +ᵥ (ballK E (N : ℤ) : Set E)) =
        μ (ballK E (N : ℤ) : Set E) := fun q =>
    MeasureTheory.measure_vadd μ _ _
  simp_rw [hvadd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hQ_card, hμ0] at hsum
  have hq0 : ((Nat.card 𝓀[E] : ENNReal) ^ N) ≠ 0 := by
    refine pow_ne_zero N ?_
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_card_residue E)))
  have hqtop : ((Nat.card 𝓀[E] : ENNReal) ^ N) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  calc μ (ballK E (N : ℤ) : Set E)
      = ((Nat.card 𝓀[E] : ENNReal) ^ N)⁻¹ * (((Nat.card 𝓀[E] : ENNReal) ^ N) *
          μ (ballK E (N : ℤ) : Set E)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 hqtop, one_mul]
    _ = ((Nat.card 𝓀[E] : ENNReal) ^ N)⁻¹ * 1 := by
        have hsum' : ((Nat.card 𝓀[E] : ENNReal) ^ N) * μ (ballK E (N : ℤ) : Set E) = 1 := by
          simpa [Nat.cast_pow] using hsum.symm
        rw [hsum']
    _ = ((Nat.card 𝓀[E] : ENNReal) ^ N)⁻¹ := mul_one _

lemma haarIntegral_eq_finset_sum (f : E → ℂ) (M N : ℕ)
    (hsupp : ∀ y : E, y ∉ ballK E (-(M : ℤ)) → f y = 0)
    (hinv : ∀ y z : E, z ∈ ballK E (N : ℤ) → f (y + z) = f y)
    [Fintype (ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))] :
    haarIntegral E f =
      ((Nat.card 𝓀[E] : ℂ) ^ N)⁻¹ *
        ∑ q : ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))),
          f (Quotient.out q).1 := by
  classical
  unfold haarIntegral
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let μ := MeasureTheory.Measure.addHaarMeasure (compactInt E)
  let Q := ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))
  have h1 : ∫ z : E, f z ∂μ = ∫ z in (ballK E (-(M : ℤ)) : Set E), f z ∂μ :=
    (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  have hunion : (ballK E (-(M : ℤ)) : Set E) =
      ⋃ q ∈ (Finset.univ : Finset Q),
        ((Quotient.out q : ballK E (-(M : ℤ))).1 +ᵥ (ballK E (N : ℤ) : Set E)) := by
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · intro hx
      let q : Q := QuotientAddGroup.mk ⟨x, hx⟩
      refine ⟨q, x - (Quotient.out q).1, ?_, by ring⟩
      have hmk : QuotientAddGroup.mk
          (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
          (⟨x, hx⟩ - Quotient.out q) = 0 := by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
      rw [QuotientAddGroup.eq_zero_iff] at hmk
      exact hmk
    · rintro ⟨q, z, hz, rfl⟩
      exact add_mem (Quotient.out q).2 (ballK_anti (by omega) hz)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset Q) : Set Q)
      (fun q => (Quotient.out q : ballK E (-(M : ℤ))).1 +ᵥ (ballK E (N : ℤ) : Set E)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hxeq⟩
    simp only [vadd_eq_add] at hxeq
    apply hne
    have hdiff : (Quotient.out q₁).1 - (Quotient.out q₂).1 ∈ ballK E (N : ℤ) := by
      have : (Quotient.out q₁).1 - (Quotient.out q₂).1 = z₂ - z₁ := by linear_combination -hxeq
      rw [this]
      exact sub_mem hz₂ hz₁
    have hmk : QuotientAddGroup.mk
        (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
        (Quotient.out q₁ - Quotient.out q₂) = 0 := by
      rw [QuotientAddGroup.eq_zero_iff]
      exact hdiff
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq',
      sub_eq_zero] at hmk
    exact hmk
  have hmeas : ∀ q : Q,
      MeasurableSet ((Quotient.out q : ballK E (-(M : ℤ))).1 +ᵥ (ballK E (N : ℤ) : Set E)) :=
    fun q => ((isOpen_ballK (K := E) (N : ℤ)).vadd _).measurableSet
  have hμN : μ (ballK E (N : ℤ) : Set E) = ((Nat.card 𝓀[E] : ENNReal) ^ N)⁻¹ :=
    haar_ballE_measure_nat N
  have hμN_lt : μ (ballK E (N : ℤ) : Set E) < ⊤ := by
    rw [hμN]
    exact ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (pow_ne_zero N
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_card_residue E))))))
  have hconst_on : ∀ q : Q,
      Set.EqOn f (fun _ => f (Quotient.out q).1)
        ((Quotient.out q : ballK E (-(M : ℤ))).1 +ᵥ (ballK E (N : ℤ) : Set E)) := by
    intro q x hx
    rcases Set.mem_vadd_set.mp hx with ⟨z, hz, rfl⟩
    exact hinv _ z hz
  have hint : ∀ q : Q,
      MeasureTheory.IntegrableOn f
        ((Quotient.out q : ballK E (-(M : ℤ))).1 +ᵥ (ballK E (N : ℤ) : Set E)) μ := by
    intro q
    refine (MeasureTheory.integrableOn_const (C := f (Quotient.out q).1) (hs := ?_)).congr_fun
      (hconst_on q).symm (hmeas q)
    rw [MeasureTheory.measure_vadd]
    exact hμN_lt.ne
  rw [h1, hunion, MeasureTheory.integral_biUnion_finset (Finset.univ : Finset Q)
    (fun q _ => hmeas q) hdisj (fun q _ => hint q)]
  have hterm : ∀ q : Q,
      ∫ z in ((Quotient.out q : ballK E (-(M : ℤ))).1 +ᵥ (ballK E (N : ℤ) : Set E)), f z ∂μ =
        ((Nat.card 𝓀[E] : ℂ) ^ N)⁻¹ * f (Quotient.out q).1 := by
    intro q
    rw [MeasureTheory.setIntegral_congr_fun (hmeas q) (hconst_on q),
      MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
      MeasureTheory.measure_vadd, hμN, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, Complex.real_smul]
    push_cast
    rfl
  simp_rw [hterm, ← Finset.mul_sum]
  rfl

lemma haarIntegral_add (f g : Schwartz E) :
    haarIntegral E (fun z => f.1 z + g.1 z) = haarIntegral E f.1 + haarIntegral E g.1 := by
  classical
  obtain ⟨M₁, N₁, hs₁, hi₁⟩ := (mem_schwartz_iff f.1).mp f.2
  obtain ⟨M₂, N₂, hs₂, hi₂⟩ := (mem_schwartz_iff g.1).mp g.2
  let M := max M₁ M₂
  let N := max N₁ N₂
  have hfc := ballK_quot_finite_and_card E (-(M : ℤ)) (M + N)
  have hadd_eq : -(M : ℤ) + ((M + N : ℕ) : ℤ) = (N : ℤ) := by omega
  haveI : Finite (ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))) := by
    simpa [hadd_eq] using hfc.1
  haveI : Fintype (ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))) :=
    Fintype.ofFinite _
  have hs₁' : ∀ y, y ∉ ballK E (-(M : ℤ)) → f.1 y = 0 :=
    fun y hy => hs₁ y (fun h => hy (ballK_anti (by omega) h))
  have hs₂' : ∀ y, y ∉ ballK E (-(M : ℤ)) → g.1 y = 0 :=
    fun y hy => hs₂ y (fun h => hy (ballK_anti (by omega) h))
  have hi₁' : ∀ y z, z ∈ ballK E (N : ℤ) → f.1 (y + z) = f.1 y :=
    fun y z hz => hi₁ y z (ballK_anti (by omega) hz)
  have hi₂' : ∀ y z, z ∈ ballK E (N : ℤ) → g.1 (y + z) = g.1 y :=
    fun y z hz => hi₂ y z (ballK_anti (by omega) hz)
  rw [haarIntegral_eq_finset_sum _ M N (fun y hy => by simp [hs₁' y hy, hs₂' y hy])
      (fun y z hz => by simp [hi₁' y z hz, hi₂' y z hz]),
    haarIntegral_eq_finset_sum f.1 M N hs₁' hi₁',
    haarIntegral_eq_finset_sum g.1 M N hs₂' hi₂', Finset.sum_add_distrib, mul_add]

lemma haarIntegral_smul (c : ℂ) (f : Schwartz E) :
    haarIntegral E (fun z => c * f.1 z) = c * haarIntegral E f.1 := by
  classical
  obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
  have hfc := ballK_quot_finite_and_card E (-(M : ℤ)) (M + N)
  have hadd_eq : -(M : ℤ) + ((M + N : ℕ) : ℤ) = (N : ℤ) := by omega
  haveI : Finite (ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))) := by
    simpa [hadd_eq] using hfc.1
  haveI : Fintype (ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))) :=
    Fintype.ofFinite _
  rw [haarIntegral_eq_finset_sum _ M N (fun y hy => by simp [hs y hy])
      (fun y z hz => by simp [hi y z hz]),
    haarIntegral_eq_finset_sum f.1 M N hs hi, ← Finset.mul_sum]
  ring

lemma haarIntegral_translate (f : Schwartz E) (c : E) :
    haarIntegral E (fun z => f.1 (z + c)) = haarIntegral E f.1 := by
  classical
  obtain ⟨M₀, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
  let M : ℕ := max M₀ (if c = 0 then 0 else (intLog E c).toNat)
  have hcM : c ∈ ballK E (-(M : ℤ)) := by
    by_cases hc : c = 0
    · simp [hc]
    · rw [mem_ballK_iff, valInt_eq_coe_intLog hc, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
      simp only [M, hc, ite_false]
      omega
  have hfc := ballK_quot_finite_and_card E (-(M : ℤ)) (M + N)
  have hadd_eq : -(M : ℤ) + ((M + N : ℕ) : ℤ) = (N : ℤ) := by omega
  let Q := ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))
  haveI : Finite Q := by simpa [Q, hadd_eq] using hfc.1
  haveI : Fintype Q := Fintype.ofFinite Q
  have hs' : ∀ y, y ∉ ballK E (-(M : ℤ)) → f.1 y = 0 :=
    fun y hy => hs y (fun h => hy (ballK_anti (by omega) h))
  have hs_tr : ∀ y, y ∉ ballK E (-(M : ℤ)) → f.1 (y + c) = 0 := by
    intro y hy
    apply hs'
    intro hmem
    have : y = (y + c) - c := by ring
    rw [this] at hy
    exact hy (sub_mem hmem hcM)
  have hi_tr : ∀ y z, z ∈ ballK E (N : ℤ) → f.1 ((y + z) + c) = f.1 (y + c) := by
    intro y z hz
    have : y + z + c = (y + c) + z := by ring
    rw [this]
    exact hi (y + c) z hz
  rw [haarIntegral_eq_finset_sum _ M N hs_tr hi_tr, haarIntegral_eq_finset_sum f.1 M N hs' hi]
  congr 1
  let cQ : Q := QuotientAddGroup.mk ⟨c, hcM⟩
  refine Fintype.sum_equiv (Equiv.addRight cQ) _ _ (fun q => ?_)
  have hdiff : ((Quotient.out q).1 + c) - (Quotient.out (q + cQ)).1 ∈ ballK E (N : ℤ) := by
    have hmk : QuotientAddGroup.mk
        (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
        ((Quotient.out q + ⟨c, hcM⟩) - Quotient.out (q + cQ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
        QuotientAddGroup.out_eq', sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at hmk
    exact hmk
  have : (Quotient.out q).1 + c =
      (Quotient.out (q + cQ)).1 + (((Quotient.out q).1 + c) - (Quotient.out (q + cQ)).1) := by
    ring
  change f.1 ((Quotient.out q).1 + c) = f.1 (Quotient.out (q + cQ)).1
  rw [this]
  exact hi _ _ hdiff

lemma haarIntegral_mul_scale (f : Schwartz E) {a : E} (ha : a ≠ 0) :
    haarIntegral E (fun z => f.1 (a * z)) = ((absVal E a : ℝ) : ℂ)⁻¹ * haarIntegral E f.1 := by
  classical
  obtain ⟨M₀, N₀, hs₀, hi₀⟩ := (mem_schwartz_iff f.1).mp f.2
  let k : ℤ := intLog E a
  let M : ℕ := max M₀ (M₀ + k.natAbs)
  let N : ℕ := max N₀ (N₀ + k.natAbs)
  let M' : ℕ := (M - k).toNat
  let N' : ℕ := (N + k).toNat
  have hM' : (M' : ℤ) = (M : ℤ) - k := by omega
  have hN' : (N' : ℤ) = (N : ℤ) + k := by omega
  have ha_ball : ∀ (r : ℤ) (z : E), a * z ∈ ballK E r ↔ z ∈ ballK E (r + k) := by
    intro r z
    simp only [mem_ballK_iff, map_mul, valInt_eq_coe_intLog ha]
    by_cases hz : z = 0
    · simp [hz]
    · rw [valInt_eq_coe_intLog hz, ← WithZero.coe_mul, ← ofAdd_add, WithZero.coe_le_coe,
        WithZero.coe_le_coe, Multiplicative.ofAdd_le, Multiplicative.ofAdd_le]
      omega
  have hs : ∀ y, y ∉ ballK E (-(M : ℤ)) → f.1 y = 0 :=
    fun y hy => hs₀ y (fun h => hy (ballK_anti (by omega) h))
  have hi : ∀ y z, z ∈ ballK E (N : ℤ) → f.1 (y + z) = f.1 y :=
    fun y z hz => hi₀ y z (ballK_anti (by omega) hz)
  have hs' : ∀ y, y ∉ ballK E (-(M' : ℤ)) → f.1 (a * y) = 0 := by
    intro y hy
    apply hs
    intro hmem
    apply hy
    have h1 := (ha_ball (-(M : ℤ)) y).mp hmem
    have heq : -(M : ℤ) + k = -(M' : ℤ) := by omega
    rwa [heq] at h1
  have hi' : ∀ y z, z ∈ ballK E (N' : ℤ) → f.1 (a * (y + z)) = f.1 (a * y) := by
    intro y z hz
    rw [mul_add]
    apply hi
    rw [ha_ball, ← hN']
    exact hz
  let Q := ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))
  let Q' := ballK E (-(M' : ℤ)) ⧸ (ballK E (N' : ℤ)).addSubgroupOf (ballK E (-(M' : ℤ)))
  have hfc := ballK_quot_finite_and_card E (-(M : ℤ)) (M + N)
  have hfc' := ballK_quot_finite_and_card E (-(M' : ℤ)) (M' + N')
  have hadd_eq : -(M : ℤ) + ((M + N : ℕ) : ℤ) = (N : ℤ) := by omega
  have hadd_eq' : -(M' : ℤ) + ((M' + N' : ℕ) : ℤ) = (N' : ℤ) := by omega
  haveI : Finite Q := by simpa [Q, hadd_eq] using hfc.1
  haveI : Finite Q' := by simpa [Q', hadd_eq'] using hfc'.1
  haveI : Fintype Q := Fintype.ofFinite Q
  haveI : Fintype Q' := Fintype.ofFinite Q'
  rw [haarIntegral_eq_finset_sum _ M' N' hs' hi', haarIntegral_eq_finset_sum f.1 M N hs hi]
  -- Multiplication by a induces an equivalence Q' ≃ Q
  have hmap_mem : ∀ z : ballK E (-(M' : ℤ)), a * z.1 ∈ ballK E (-(M : ℤ)) := by
    intro z
    rw [ha_ball]
    have : -(M : ℤ) + k = -(M' : ℤ) := by omega
    rw [this]
    exact z.2
  have hinv_mem : ∀ z : ballK E (-(M : ℤ)), a⁻¹ * z.1 ∈ ballK E (-(M' : ℤ)) := by
    intro z
    have h1 : a * (a⁻¹ * z.1) ∈ ballK E (-(M : ℤ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]; exact z.2
    have h2 := (ha_ball (-(M : ℤ)) (a⁻¹ * z.1)).mp h1
    have : -(M : ℤ) + k = -(M' : ℤ) := by omega
    rwa [this] at h2
  let φ : ballK E (-(M' : ℤ)) →+ ballK E (-(M : ℤ)) :=
    { toFun := fun z => ⟨a * z.1, hmap_mem z⟩
      map_zero' := Subtype.ext (mul_zero a)
      map_add' := fun x y => Subtype.ext (mul_add a x.1 y.1) }
  let ψ_inv : ballK E (-(M : ℤ)) →+ ballK E (-(M' : ℤ)) :=
    { toFun := fun z => ⟨a⁻¹ * z.1, hinv_mem z⟩
      map_zero' := Subtype.ext (mul_zero a⁻¹)
      map_add' := fun x y => Subtype.ext (mul_add a⁻¹ x.1 y.1) }
  let eQ : Q' ≃ Q :=
    { toFun := QuotientAddGroup.map _ _ φ (fun z hz => by
        change a * z.1 ∈ ballK E (N : ℤ)
        rw [ha_ball, ← hN']; exact hz)
      invFun := QuotientAddGroup.map _ _ ψ_inv (fun z hz => by
        change a⁻¹ * z.1 ∈ ballK E (N' : ℤ)
        rw [hN', ← ha_ball, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
        exact hz)
      left_inv := fun q => by
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
        change QuotientAddGroup.mk ⟨a⁻¹ * (a * z.1), _⟩ = QuotientAddGroup.mk z
        congr 1; ext; simp [← mul_assoc, inv_mul_cancel₀ ha]
      right_inv := fun q => by
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
        change QuotientAddGroup.mk ⟨a * (a⁻¹ * z.1), _⟩ = QuotientAddGroup.mk z
        congr 1; ext; simp [← mul_assoc, mul_inv_cancel₀ ha] }
  have hsum_eq : ∑ q : Q', f.1 (a * (Quotient.out q).1) = ∑ q : Q, f.1 (Quotient.out q).1 := by
    refine Fintype.sum_equiv eQ _ _ (fun q => ?_)
    have hdiff : a * (Quotient.out q).1 - (Quotient.out (eQ q)).1 ∈ ballK E (N : ℤ) := by
      have hmk : QuotientAddGroup.mk (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
          (φ (Quotient.out q) - Quotient.out (eQ q)) = 0 := by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq']
        have h1 : QuotientAddGroup.mk (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
            (φ (Quotient.out q)) = eQ (QuotientAddGroup.mk (Quotient.out q)) := rfl
        rw [h1, QuotientAddGroup.out_eq', sub_self]
      rw [QuotientAddGroup.eq_zero_iff] at hmk
      exact hmk
    have : a * (Quotient.out q).1 =
        (Quotient.out (eQ q)).1 + (a * (Quotient.out q).1 - (Quotient.out (eQ q)).1) := by ring
    rw [this]
    exact hi _ _ hdiff
  rw [hsum_eq, ← mul_assoc]
  congr 1
  rw [absVal_eq_zpow ha]
  have hq0 : (Nat.card 𝓀[E] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_card_residue E)))
  have hcast : (((Nat.card 𝓀[E] : ℝ) ^ k : ℝ) : ℂ) = (Nat.card 𝓀[E] : ℂ) ^ k := by
    rw [Complex.ofReal_zpow, Complex.ofReal_natCast]
  rw [hcast, ← zpow_natCast, ← zpow_natCast, hN', zpow_add₀ hq0, mul_inv, mul_comm]

lemma haarIntegral_gal (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (f : Schwartz E) :
    haarIntegral E (fun z => f.1 (σ z)) = haarIntegral E f.1 := by
  classical
  have hσ2 : ∀ y, σ (σ y) = y := gal_invol hdeg σ
  have hσ_val : ∀ y, valInt E (σ y) = valInt E y := valInt_gal hdeg hunram σ hσ
  obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
  have hσ_ball : ∀ (r : ℤ) (y : E), σ y ∈ ballK E r ↔ y ∈ ballK E r := by
    intro r y; simp only [mem_ballK_iff, hσ_val]
  let Q := ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))
  have hfc := ballK_quot_finite_and_card E (-(M : ℤ)) (M + N)
  have hadd_eq : -(M : ℤ) + ((M + N : ℕ) : ℤ) = (N : ℤ) := by omega
  haveI : Finite Q := by simpa [Q, hadd_eq] using hfc.1
  haveI : Fintype Q := Fintype.ofFinite Q
  have hs' : ∀ y, y ∉ ballK E (-(M : ℤ)) → f.1 (σ y) = 0 :=
    fun y hy => hs (σ y) (fun h => hy ((hσ_ball _ y).mp h))
  have hi' : ∀ y z, z ∈ ballK E (N : ℤ) → f.1 (σ (y + z)) = f.1 (σ y) := by
    intro y z hz
    rw [map_add]
    exact hi (σ y) (σ z) ((hσ_ball _ z).mpr hz)
  rw [haarIntegral_eq_finset_sum _ M N hs' hi', haarIntegral_eq_finset_sum f.1 M N hs hi]
  congr 1
  let φ : ballK E (-(M : ℤ)) →+ ballK E (-(M : ℤ)) :=
    { toFun := fun z => ⟨σ z.1, (hσ_ball _ z.1).mpr z.2⟩
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1) }
  let eQ : Q ≃ Q :=
    { toFun := QuotientAddGroup.map _ _ φ (fun z hz => by
        change σ z.1 ∈ ballK E (N : ℤ); exact (hσ_ball _ z.1).mpr hz)
      invFun := QuotientAddGroup.map _ _ φ (fun z hz => by
        change σ z.1 ∈ ballK E (N : ℤ); exact (hσ_ball _ z.1).mpr hz)
      left_inv := fun q => by
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
        change QuotientAddGroup.mk ⟨σ (σ z.1), _⟩ = QuotientAddGroup.mk z
        congr 1; ext; exact hσ2 z.1
      right_inv := fun q => by
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
        change QuotientAddGroup.mk ⟨σ (σ z.1), _⟩ = QuotientAddGroup.mk z
        congr 1; ext; exact hσ2 z.1 }
  refine Fintype.sum_equiv eQ _ _ (fun q => ?_)
  have hdiff : σ (Quotient.out q).1 - (Quotient.out (eQ q)).1 ∈ ballK E (N : ℤ) := by
    have hmk : QuotientAddGroup.mk (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
        (φ (Quotient.out q) - Quotient.out (eQ q)) = 0 := by
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq']
      have h1 : QuotientAddGroup.mk (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
          (φ (Quotient.out q)) = eQ (QuotientAddGroup.mk (Quotient.out q)) := rfl
      rw [h1, QuotientAddGroup.out_eq', sub_self]
    rw [QuotientAddGroup.eq_zero_iff] at hmk
    exact hmk
  have : σ (Quotient.out q).1 =
      (Quotient.out (eQ q)).1 + (σ (Quotient.out q).1 - (Quotient.out (eQ q)).1) := by ring
  rw [this]
  exact hi _ _ hdiff

/-- Canonical inclusion `ballK K b ⧸ ballK K c → ballK K a ⧸ ballK K c` for `a ≤ b`. -/
noncomputable def ballKQuotEmb {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {a b c : ℤ} (hab : a ≤ b) :
    (ballK K b ⧸ (ballK K c).addSubgroupOf (ballK K b)) →
    (ballK K a ⧸ (ballK K c).addSubgroupOf (ballK K a)) :=
  fun q => Quotient.liftOn' q
    (fun z => QuotientAddGroup.mk (s := (ballK K c).addSubgroupOf (ballK K a))
      ⟨z.1, ballK_anti hab z.2⟩)
    (fun z₁ z₂ hz => by
      have hdiff : -z₁ + z₂ ∈ (ballK K c).addSubgroupOf (ballK K b) :=
        (QuotientAddGroup.leftRel_apply).mp hz
      exact QuotientAddGroup.eq.mpr hdiff)

lemma ballKQuotEmb_injective {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {a b c : ℤ} (hab : a ≤ b) :
    Function.Injective (ballKQuotEmb (K := K) (c := c) hab) := by
  intro q₁ q₂ heq
  obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
  have h1 : -(⟨x₁.1, ballK_anti hab x₁.2⟩ : ballK K a) + ⟨x₂.1, ballK_anti hab x₂.2⟩ ∈
      (ballK K c).addSubgroupOf (ballK K a) := QuotientAddGroup.eq.mp heq
  exact QuotientAddGroup.eq.mpr h1

open Classical in
lemma haarIntegral_indicator_ballE (k : ℤ) :
    haarIntegral E (fun z => if z ∈ ballK E k then (1 : ℂ) else 0) =
      (Nat.card 𝓀[E] : ℂ) ^ (-k) := by
  let M : ℕ := (-k).toNat
  let N : ℕ := k.toNat
  have hMk : -(M : ℤ) ≤ k := by omega
  have hNk : k ≤ (N : ℤ) := by omega
  have hs : ∀ y : E, y ∉ ballK E (-(M : ℤ)) → (if y ∈ ballK E k then (1 : ℂ) else 0) = 0 := by
    intro y hy
    rw [if_neg (fun h => hy (ballK_anti hMk h))]
  have hi : ∀ y z : E, z ∈ ballK E (N : ℤ) →
      (if y + z ∈ ballK E k then (1 : ℂ) else 0) = (if y ∈ ballK E k then (1 : ℂ) else 0) := by
    intro y z hz
    have hzk : z ∈ ballK E k := ballK_anti hNk hz
    have hiff : y + z ∈ ballK E k ↔ y ∈ ballK E k :=
      ⟨fun h => by
        have h1 : y = (y + z) - z := by ring
        rw [h1]; exact sub_mem h hzk,
       fun h => add_mem h hzk⟩
    simp [hiff]
  let Q := ballK E (-(M : ℤ)) ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))
  have hfc := ballK_quot_finite_and_card E (-(M : ℤ)) (M + N)
  have hadd_eq : -(M : ℤ) + ((M + N : ℕ) : ℤ) = (N : ℤ) := by omega
  haveI : Finite Q := by simpa [Q, hadd_eq] using hfc.1
  haveI : Fintype Q := Fintype.ofFinite Q
  rw [haarIntegral_eq_finset_sum _ M N hs hi]
  let S : Finset Q := Finset.univ.filter (fun q => (Quotient.out q).1 ∈ ballK E k)
  have hsum : ∑ q : Q, (if (Quotient.out q).1 ∈ ballK E k then (1 : ℂ) else 0) = (S.card : ℂ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  -- S is in bijection with ballK E k ⧸ ballK E N
  let Qk := ballK E k ⧸ (ballK E (N : ℤ)).addSubgroupOf (ballK E k)
  have hd : k + ((N - k).toNat : ℤ) = (N : ℤ) := by omega
  have hfck := ballK_quot_finite_and_card E k (N - k).toNat
  rw [hd] at hfck
  have : Finite Qk := hfck.1
  haveI : Fintype Qk := Fintype.ofFinite Qk
  have hQk_card : Fintype.card Qk = (Nat.card 𝓀[E]) ^ (N - k).toNat := by
    rw [← Nat.card_eq_fintype_card]; exact hfck.2
  have hS_card : S.card = Fintype.card Qk := by
    let emb : Qk → Q := ballKQuotEmb hMk
    have hemb_inj : Function.Injective emb := ballKQuotEmb_injective hMk
    have hS_eq : S = Finset.univ.image emb := by
      ext q
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hq
        refine ⟨QuotientAddGroup.mk ⟨(Quotient.out q).1, hq⟩, ?_⟩
        exact QuotientAddGroup.out_eq' q
      · rintro ⟨qk, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective qk
        have hdiff : (Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1 ∈ ballK E (N : ℤ) := by
          have hmk : QuotientAddGroup.mk
              (s := (ballK E (N : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
              (Quotient.out (emb (QuotientAddGroup.mk x)) - ⟨x.1, ballK_anti hMk x.2⟩) = 0 := by
            rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq']
            exact sub_self _
          rw [QuotientAddGroup.eq_zero_iff] at hmk
          exact hmk
        have : (Quotient.out (emb (QuotientAddGroup.mk x))).1 =
            x.1 + ((Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1) := by ring
        rw [this]
        exact add_mem x.2 (ballK_anti hNk hdiff)
    rw [hS_eq, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
  rw [hS_card, hQk_card]
  have hq0 : (Nat.card 𝓀[E] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_card_residue E)))
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]
  congr 1
  omega

lemma psi_unitary (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1) (x : F) :
    star (ψ x) = ψ (-x) ∧ ‖ψ x‖ = 1 := by
  have hp_prime : Nat.Prime (ringChar 𝓀[F]) := CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])
  let p : ℕ := ringChar 𝓀[F]
  have hp_val : valInt F (p : F) < 1 := by
    have hp_int : (p : F) ∈ 𝒪[F] := natCast_mem 𝒪[F] p
    rw [← mem_maximalIdeal_iff_valInt ⟨(p : F), hp_int⟩, ← IsLocalRing.residue_eq_zero_iff]
    have hpeq : (⟨(p : F), hp_int⟩ : 𝒪[F]) = (p : 𝒪[F]) := by ext; simp
    rw [hpeq, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp_log : intLog F (p : F) ≤ -1 := by
    rw [valInt_eq_coe_intLog hp0] at hp_val
    have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
    rw [h1, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt] at hp_val
    omega
  have hex : ∃ n : ℕ, (p : F) ^ n * x ∈ 𝒪[F] := by
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    refine ⟨(intLog F x).toNat, ?_⟩
    rw [← valInt_le_one_iff, map_mul, map_pow, valInt_eq_coe_intLog hp0, valInt_eq_coe_intLog hx0,
      ← WithZero.coe_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← WithZero.coe_mul, ← ofAdd_add]
    have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
    rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
    have hle_toNat : intLog F x ≤ ((intLog F x).toNat : ℤ) := by omega
    nlinarith
  obtain ⟨n, hn⟩ := hex
  have hpow : (ψ x) ^ (p ^ n) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow]
    exact hψ_triv _ hn
  have hnorm_pow : ‖ψ x‖ ^ (p ^ n) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm1 : ‖ψ x‖ = 1 := by
    have hpos : 0 < p ^ n := pow_pos hp_prime.pos n
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖ψ x‖ ^ (p ^ n) < 1 ^ (p ^ n) :=
        pow_lt_pow_left₀ hlt (norm_nonneg _) (Nat.ne_of_gt hpos)
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl 1 this
    · have : 1 ^ (p ^ n) < ‖ψ x‖ ^ (p ^ n) :=
        pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hpos)
      rw [one_pow, hnorm_pow] at this
      exact lt_irrefl 1 this
  refine ⟨?_, hnorm1⟩
  have hmul : ψ x * star (ψ x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hnorm1, Complex.ofReal_one, one_pow]
  have hmul2 : ψ x * ψ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne0 : ψ x ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm1; exact zero_ne_one hnorm1
  exact mul_left_cancel₀ hne0 (hmul.trans hmul2.symm)

/-- Lift an additive character on an abelian group `G` that vanishes on `H` to `G ⧸ H`. -/
noncomputable def liftAddChar {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (χ : AddChar G ℂ) (hH : ∀ x ∈ H, χ x = 1) : AddChar (G ⧸ H) ℂ where
  toFun q := Quotient.liftOn' q χ (fun a b hab => by
    change χ a = χ b
    have hdiff : -a + b ∈ H := (QuotientAddGroup.leftRel_apply).mp hab
    have hb : b = a + (-a + b) := by abel
    conv_rhs => rw [hb]
    rw [AddChar.map_add_eq_mul, hH _ hdiff, mul_one])
  map_zero_eq_one' := χ.map_zero_eq_one
  map_add_eq_mul' := fun q₁ q₂ => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    exact χ.map_add_eq_mul a b

lemma liftAddChar_mk {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (χ : AddChar G ℂ) (hH : ∀ x ∈ H, χ x = 1) (a : G) :
    liftAddChar H χ hH (QuotientAddGroup.mk a) = χ a := rfl

lemma addChar_sum_orthog {A : Type*} [AddCommGroup A] [Fintype A] (χ : AddChar A ℂ) :
    ∑ a : A, χ a = if ∀ a : A, χ a = 1 then (Fintype.card A : ℂ) else 0 := by
  classical
  by_cases h : ∀ a : A, χ a = 1
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨a₀, ha₀⟩
    have hshift : χ a₀ * ∑ a : A, χ a = ∑ a : A, χ a := by
      rw [Finset.mul_sum]
      simp_rw [← AddChar.map_add_eq_mul]
      exact Fintype.sum_equiv (Equiv.addLeft a₀) _ _ (fun _ => rfl)
    have hsub : (χ a₀ - 1) * ∑ a : A, χ a = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha₀)

lemma psi_triv_on_ballF_iff (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (k : ℤ) (y : F) :
    (∀ u ∈ ballK F k, ψ (u * y) = 1) ↔ y ∈ ballK F (-k) := by
  constructor
  · intro hall
    by_contra hnot
    rw [mem_ballK_iff, neg_neg] at hnot
    push Not at hnot
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hnot; exact not_lt_of_ge zero_le hnot
    rw [valInt_eq_coe_intLog hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt] at hnot
    obtain ⟨x₀, hx₀_val, hx₀_ne⟩ := hψ_nontriv
    have hx₀0 : x₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hx₀_val; exact WithZero.zero_ne_coe hx₀_val
    have hx₀_log : intLog F x₀ = 1 := by
      have := valInt_eq_coe_intLog hx₀0
      rw [hx₀_val] at this
      exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
    let u : F := x₀ * y⁻¹
    have hu_mem : u ∈ ballK F k := by
      rw [mem_ballK_iff, valInt_eq_coe_intLog (mul_ne_zero hx₀0 (inv_ne_zero hy0)),
        intLog_mul hx₀0 (inv_ne_zero hy0), intLog_inv hy0, hx₀_log, WithZero.coe_le_coe,
        Multiplicative.ofAdd_le]
      omega
    have h1 := hall u hu_mem
    have huy : u * y = x₀ := by simp [u, mul_assoc, inv_mul_cancel₀ hy0]
    rw [huy] at h1
    exact hx₀_ne h1
  · intro hy u hu
    apply hψ_triv
    rw [← mem_ballK_zero_iff]
    have hmul := mul_mem_ballK hu hy
    simpa using hmul

lemma dual_lattice_ballE (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (k : ℤ) (y : E) :
    (∀ u ∈ ballK E k, ψ (Algebra.trace F E (δ * y * σ u)) = 1) ↔ y ∈ ballK E (-k) := by
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hϖE : valInt E (algebraMap F E ϖ) = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) := by
    rw [hunram, hϖ]
  constructor
  · intro hall
    by_contra hnot
    rw [mem_ballK_iff, neg_neg] at hnot
    push Not at hnot
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero] at hnot; exact not_lt_of_ge zero_le hnot
    rw [valInt_eq_coe_intLog hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt] at hnot
    obtain ⟨x₀, hx₀_val, hx₀_ne⟩ := hψ_nontriv
    have hx₀0 : x₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hx₀_val; exact WithZero.zero_ne_coe hx₀_val
    have hϖ_log : intLog F ϖ = -1 := by
      have := valInt_eq_coe_intLog hϖ0
      rw [hϖ] at this
      exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
    have hx₀_log : intLog F x₀ = 1 := by
      have := valInt_eq_coe_intLog hx₀0
      rw [hx₀_val] at this
      exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
    have hc_int : ϖ * x₀ ∈ 𝒪[F] := by
      rw [← valInt_le_one_iff, valInt_eq_coe_intLog (mul_ne_zero hϖ0 hx₀0),
        intLog_mul hϖ0 hx₀0, hϖ_log, hx₀_log]
      simp
    obtain ⟨v, hv⟩ := trace_surj_integers hdeg hunram σ hσ δ hδ_skew hδ0 ⟨ϖ * x₀, hc_int⟩
    let u : E := σ (algebraMap F E ϖ⁻¹ * v.1 * (δ * y)⁻¹)
    have hu_mem : u ∈ ballK E k := by
      rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]
      by_cases hv0 : v.1 = 0
      · simp [hv0]
      · have hϖE0 : algebraMap F E ϖ ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F E).injective).mpr hϖ0
        have hϖE_log : intLog E (algebraMap F E ϖ) = -1 := by
          have := valInt_eq_coe_intLog hϖE0; rw [hϖE] at this
          exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
        have hδ_log : intLog E δ = 0 := intLog_eq_zero_of_valInt_eq_one hδ_unit
        have hv_log : intLog E v.1 ≤ 0 := by
          have := (valInt_le_one_iff _).mpr v.2
          rw [valInt_eq_coe_intLog hv0] at this
          have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
          rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le] at this
          exact this
        have hne : algebraMap F E ϖ⁻¹ * v.1 * (δ * y)⁻¹ ≠ 0 :=
          mul_ne_zero (mul_ne_zero ((map_ne_zero_iff _ (algebraMap F E).injective).mpr
            (inv_ne_zero hϖ0)) hv0) (inv_ne_zero (mul_ne_zero hδ0 hy0))
        have hϖEinv_ne : algebraMap F E ϖ⁻¹ ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F E).injective).mpr (inv_ne_zero hϖ0)
        rw [valInt_eq_coe_intLog hne,
          intLog_mul (mul_ne_zero hϖEinv_ne hv0) (inv_ne_zero (mul_ne_zero hδ0 hy0)),
          intLog_mul hϖEinv_ne hv0, map_inv₀, intLog_inv hϖE0,
          intLog_inv (mul_ne_zero hδ0 hy0), intLog_mul hδ0 hy0, hϖE_log, hδ_log,
          WithZero.coe_le_coe, Multiplicative.ofAdd_le]
        omega
    have h1 := hall u hu_mem
    have hσu : σ u = algebraMap F E ϖ⁻¹ * v.1 * (δ * y)⁻¹ := gal_invol hdeg σ _
    have hprod : δ * y * σ u = algebraMap F E ϖ⁻¹ * v.1 := by
      rw [hσu]
      have hδy : δ * y ≠ 0 := mul_ne_zero hδ0 hy0
      field_simp [hδy]
    rw [hprod, ← Algebra.smul_def, map_smul, smul_eq_mul, hv] at h1
    have hsimp : ϖ⁻¹ * (ϖ * x₀) = x₀ := by field_simp [hϖ0]
    rw [hsimp] at h1
    exact hx₀_ne h1
  · intro hy u hu
    apply hψ_triv
    rw [← valInt_le_one_iff, ← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).1]
    have hmem : δ * y * σ u ∈ 𝒪[E] := by
      rw [← mem_ballK_zero_iff]
      have hδ0' : δ ∈ ballK E 0 := (mem_ballK_zero_iff _).mpr ((valInt_le_one_iff _).mp hδ_unit.le)
      have hσu : σ u ∈ ballK E k := by rwa [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]
      have h1 := mul_mem_ballK hδ0' hy
      have h2 := mul_mem_ballK h1 hσu
      simpa using h2
    refine (valInt_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (valInt_le_one_iff _).mpr hmem
    · rw [valInt_gal hdeg hunram σ hσ]; exact (valInt_le_one_iff _).mpr hmem

/-- Pointwise Fourier transform on `E` with respect to `ψ(-Tr(δ * y * σ(z)))`. -/
noncomputable def fourierFun (σ : E ≃ₐ[F] E) (ψ : AddChar F ℂ) (δ : E)
    (f : E → ℂ) (y : E) : ℂ :=
  haarIntegral E (fun z => f z * ψ (-Algebra.trace F E (δ * y * σ z)))

lemma fourierFun_support_and_inv (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (f : E → ℂ) (M N : ℕ)
    (hsupp : ∀ y : E, y ∉ ballK E (-(M : ℤ)) → f y = 0)
    (hinv : ∀ y z : E, z ∈ ballK E (N : ℤ) → f (y + z) = f y) :
    (∀ y : E, y ∉ ballK E (-(N : ℤ)) → fourierFun σ ψ δ f y = 0) ∧
    (∀ y w : E, w ∈ ballK E (M : ℤ) → fourierFun σ ψ δ f (y + w) = fourierFun σ ψ δ f y) := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  have hphase_triv : ∀ (k : ℤ) (a b : E), a ∈ ballK E (-k) → b ∈ ballK E k →
      ψ (-Algebra.trace F E (δ * a * σ b)) = 1 := by
    intro k a b ha hb
    rw [AddChar.map_neg_eq_inv, inv_eq_one]
    exact (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit k a).mpr ha b hb
  constructor
  · intro y hy
    unfold fourierFun
    have hnot : ¬ ∀ u ∈ ballK E (N : ℤ), ψ (Algebra.trace F E (δ * y * σ u)) = 1 := by
      intro h
      exact hy ((dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit N y).mp h)
    push Not at hnot
    rcases hnot with ⟨u, huN, hu_ne⟩
    have hf_mem : (fun z => f z * ψ (-Algebra.trace F E (δ * y * σ z))) ∈ Schwartz E := by
      rw [mem_schwartz_iff]
      let K : ℕ := max N (if y = 0 then 0 else (intLog E y).toNat)
      refine ⟨M, K, fun z hz => by simp [hsupp z hz], fun z w hw => ?_⟩
      have hwN : w ∈ ballK E (N : ℤ) := ballK_anti (by omega) hw
      have hyK : y ∈ ballK E (-(K : ℤ)) := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
          simp only [K, hy0, ite_false]; omega
      rw [hinv z w hwN, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul,
        hphase_triv K y w hyK hw, mul_one]
    have htr := haarIntegral_translate ⟨_, hf_mem⟩ u
    have heq : (fun z => f (z + u) * ψ (-Algebra.trace F E (δ * y * σ (z + u)))) =
        (fun z => ψ (-Algebra.trace F E (δ * y * σ u)) *
          (f z * ψ (-Algebra.trace F E (δ * y * σ z)))) := by
      ext z
      rw [hinv z u huN, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul]
      ring
    change haarIntegral E (fun z => f (z + u) * ψ (-Algebra.trace F E (δ * y * σ (z + u)))) =
      haarIntegral E (fun z => f z * ψ (-Algebra.trace F E (δ * y * σ z))) at htr
    rw [heq, haarIntegral_smul _ ⟨_, hf_mem⟩] at htr
    have hne1 : ψ (-Algebra.trace F E (δ * y * σ u)) ≠ 1 := by
      rw [AddChar.map_neg_eq_inv]
      intro hinv1
      exact hu_ne (inv_eq_one.mp hinv1)
    have hsub : (ψ (-Algebra.trace F E (δ * y * σ u)) - 1) *
        haarIntegral E (fun z => f z * ψ (-Algebra.trace F E (δ * y * σ z))) = 0 := by
      linear_combination htr
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)
  · intro y w hw
    unfold fourierFun
    congr 1
    ext z
    by_cases hz : z ∈ ballK E (-(M : ℤ))
    · have htr_eq : δ * (y + w) * σ z = δ * y * σ z + δ * w * σ z := by ring
      rw [htr_eq, map_add, neg_add, AddChar.map_add_eq_mul]
      have h1 : ψ (-Algebra.trace F E (δ * w * σ z)) = 1 := by
        have hw' : w ∈ ballK E (-(-(M : ℤ))) := by simpa using hw
        exact hphase_triv (-(M : ℤ)) w z hw' hz
      rw [h1, mul_one]
    · simp [hsupp z hz]

/-- The Fourier transform linear endomorphism on `Schwartz E`. -/
noncomputable def fourierOp (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1) :
    Schwartz E →ₗ[ℂ] Schwartz E where
  toFun f := ⟨fourierFun σ ψ δ f.1, by
    obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
    rw [mem_schwartz_iff]
    exact ⟨N, M, fourierFun_support_and_inv hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
      f.1 M N hs hi⟩⟩
  map_add' f g := by
    classical
    ext y
    change haarIntegral E (fun z => (f.1 z + g.1 z) * ψ (-Algebra.trace F E (δ * y * σ z))) =
      haarIntegral E (fun z => f.1 z * ψ (-Algebra.trace F E (δ * y * σ z))) +
      haarIntegral E (fun z => g.1 z * ψ (-Algebra.trace F E (δ * y * σ z)))
    have hmem : ∀ h : Schwartz E, (fun z => h.1 z * ψ (-Algebra.trace F E (δ * y * σ z))) ∈ Schwartz E := by
      intro h
      obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff h.1).mp h.2
      rw [mem_schwartz_iff]
      let K : ℕ := max N (if y = 0 then 0 else (intLog E y).toNat)
      refine ⟨M, K, fun z hz => by simp [hs z hz], fun z w hw => ?_⟩
      have hwN : w ∈ ballK E (N : ℤ) := ballK_anti (by omega) hw
      have hyK : y ∈ ballK E (-(K : ℤ)) := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
          simp only [K, hy0, ite_false]; omega
      rw [hi z w hwN, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul]
      simp_rw [AddChar.map_neg_eq_inv]
      have h1 : ψ (Algebra.trace F E (δ * y * σ w)) = 1 :=
        (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit K y).mpr hyK w hw
      rw [h1, inv_one, mul_one]
    have heq : (fun z => (f.1 z + g.1 z) * ψ (-Algebra.trace F E (δ * y * σ z))) =
        (fun z => f.1 z * ψ (-Algebra.trace F E (δ * y * σ z)) +
          g.1 z * ψ (-Algebra.trace F E (δ * y * σ z))) := by ext z; ring
    rw [heq]
    exact haarIntegral_add ⟨_, hmem f⟩ ⟨_, hmem g⟩
  map_smul' c f := by
    classical
    ext y
    change haarIntegral E (fun z => (c * f.1 z) * ψ (-Algebra.trace F E (δ * y * σ z))) =
      c * haarIntegral E (fun z => f.1 z * ψ (-Algebra.trace F E (δ * y * σ z)))
    have hmem : (fun z => f.1 z * ψ (-Algebra.trace F E (δ * y * σ z))) ∈ Schwartz E := by
      obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
      rw [mem_schwartz_iff]
      let K : ℕ := max N (if y = 0 then 0 else (intLog E y).toNat)
      refine ⟨M, K, fun z hz => by simp [hs z hz], fun z w hw => ?_⟩
      have hwN : w ∈ ballK E (N : ℤ) := ballK_anti (by omega) hw
      have hyK : y ∈ ballK E (-(K : ℤ)) := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
          simp only [K, hy0, ite_false]; omega
      rw [hi z w hwN, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul]
      simp_rw [AddChar.map_neg_eq_inv]
      have h1 : ψ (Algebra.trace F E (δ * y * σ w)) = 1 :=
        (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit K y).mpr hyK w hw
      rw [h1, inv_one, mul_one]
    have heq : (fun z => (c * f.1 z) * ψ (-Algebra.trace F E (δ * y * σ z))) =
        (fun z => c * (f.1 z * ψ (-Algebra.trace F E (δ * y * σ z)))) := by ext z; ring
    rw [heq]
    exact haarIntegral_smul c ⟨_, hmem⟩

lemma trace_skew_symm (hdeg : Module.finrank F E = 2) (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ0 : δ ≠ 0) (u v : E) :
    Algebra.trace F E (δ * u * σ v) = -Algebra.trace F E (δ * v * σ u) := by
  have hσ2 : ∀ x, σ (σ x) = x := gal_invol hdeg σ
  have hσδ : σ δ = -δ := eq_neg_of_add_eq_zero_right (add_comm δ (σ δ) ▸ hδ_skew)
  apply (algebraMap F E).injective
  rw [map_neg, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).1,
    (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).1]
  simp only [map_mul, hσδ, hσ2]
  ring

lemma fourierOp_fourierOp (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (f : Schwartz E) :
    fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
      (fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit f) = f := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  obtain ⟨M₀, N₀, hs₀, hi₀⟩ := (mem_schwartz_iff f.1).mp f.2
  let R : ℕ := max M₀ N₀
  have hs : ∀ y, y ∉ ballK E (-(R : ℤ)) → f.1 y = 0 :=
    fun y hy => hs₀ y (fun h => hy (ballK_anti (by omega) h))
  have hi : ∀ y z, z ∈ ballK E (R : ℤ) → f.1 (y + z) = f.1 y :=
    fun y z hz => hi₀ y z (ballK_anti (by omega) hz)
  have hhat := fourierFun_support_and_inv hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
    f.1 R R hs hi
  have hhat2 := fourierFun_support_and_inv hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
    (fourierFun σ ψ δ f.1) R R hhat.1 hhat.2
  ext y₀
  change fourierFun σ ψ δ (fourierFun σ ψ δ f.1) y₀ = f.1 y₀
  by_cases hy₀ : y₀ ∈ ballK E (-(R : ℤ))
  · let Q := ballK E (-(R : ℤ)) ⧸ (ballK E (R : ℤ)).addSubgroupOf (ballK E (-(R : ℤ)))
    have hfc := ballK_quot_finite_and_card E (-(R : ℤ)) (R + R)
    have hadd_eq : -(R : ℤ) + ((R + R : ℕ) : ℤ) = (R : ℤ) := by omega
    haveI : Finite Q := by simpa [Q, hadd_eq] using hfc.1
    haveI : Fintype Q := Fintype.ofFinite Q
    have hQ_card : Fintype.card Q = (Nat.card 𝓀[E]) ^ (R + R) := by
      rw [← Nat.card_eq_fintype_card]; simpa [Q, hadd_eq] using hfc.2
    have hphase_triv : ∀ (a b : E), a ∈ ballK E (-(R : ℤ)) → b ∈ ballK E (R : ℤ) →
        ψ (-Algebra.trace F E (δ * a * σ b)) = 1 := fun a b ha hb => by
      rw [AddChar.map_neg_eq_inv, inv_eq_one]
      exact (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit R a).mpr ha b hb
    have houter : fourierFun σ ψ δ (fourierFun σ ψ δ f.1) y₀ =
        ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
          ∑ qu : Q, fourierFun σ ψ δ f.1 (Quotient.out qu).1 *
            ψ (-Algebra.trace F E (δ * y₀ * σ (Quotient.out qu).1)) := by
      apply haarIntegral_eq_finset_sum _ R R
      · intro u hu; simp [hhat.1 u hu]
      · intro u w hw
        rw [hhat.2 u w hw, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul,
          hphase_triv y₀ w hy₀ hw, mul_one]
    have hinner : ∀ u : E, u ∈ ballK E (-(R : ℤ)) →
        fourierFun σ ψ δ f.1 u =
        ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
          ∑ qz : Q, f.1 (Quotient.out qz).1 * ψ (-Algebra.trace F E (δ * u * σ (Quotient.out qz).1)) := by
      intro u hu
      apply haarIntegral_eq_finset_sum _ R R
      · intro z hz; simp [hs z hz]
      · intro z w hw
        rw [hi z w hw, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul,
          hphase_triv u w hu hw, mul_one]
    rw [houter]
    have hsub1 : ∑ qu : Q, fourierFun σ ψ δ f.1 (Quotient.out qu).1 *
          ψ (-Algebra.trace F E (δ * y₀ * σ (Quotient.out qu).1)) =
        ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
          ∑ qz : Q, f.1 (Quotient.out qz).1 *
            ∑ qu : Q, ψ (Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y₀ - (Quotient.out qz).1))) := by
      calc ∑ qu : Q, fourierFun σ ψ δ f.1 (Quotient.out qu).1 *
              ψ (-Algebra.trace F E (δ * y₀ * σ (Quotient.out qu).1))
          = ∑ qu : Q, (((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
              ∑ qz : Q, f.1 (Quotient.out qz).1 *
                ψ (-Algebra.trace F E (δ * (Quotient.out qu).1 * σ (Quotient.out qz).1))) *
              ψ (-Algebra.trace F E (δ * y₀ * σ (Quotient.out qu).1)) := by
            refine Finset.sum_congr rfl fun qu _ => ?_
            rw [hinner _ (Quotient.out qu).2]
        _ = ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
              ∑ qu : Q, ∑ qz : Q, f.1 (Quotient.out qz).1 *
                ψ (Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y₀ - (Quotient.out qz).1))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun qu _ => ?_
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun qz _ => ?_
            rw [mul_assoc (f.1 (Quotient.out qz).1), ← ψ.map_add_eq_mul]
            congr 2
            rw [trace_skew_symm hdeg σ hσ δ hδ_skew hδ0 y₀ (Quotient.out qu).1, neg_neg,
              map_sub, mul_sub, map_sub]
            ring
        _ = ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
              ∑ qz : Q, f.1 (Quotient.out qz).1 *
                ∑ qu : Q, ψ (Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y₀ - (Quotient.out qz).1))) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun qz _ => (Finset.mul_sum _ _ _).symm
    rw [hsub1]
    let qy₀ : Q := QuotientAddGroup.mk ⟨y₀, hy₀⟩
    have horth : ∀ qz : Q,
        ∑ qu : Q, ψ (Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y₀ - (Quotient.out qz).1))) =
        if qz = qy₀ then (Fintype.card Q : ℂ) else 0 := by
      intro qz
      let d : E := y₀ - (Quotient.out qz).1
      have hd_mem : d ∈ ballK E (-(R : ℤ)) := sub_mem hy₀ (Quotient.out qz).2
      let χ₀ : AddChar (ballK E (-(R : ℤ))) ℂ :=
        { toFun := fun u => ψ (Algebra.trace F E (δ * u.1 * σ d))
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun u₁ u₂ => by
            change ψ (Algebra.trace F E (δ * (u₁.1 + u₂.1) * σ d)) = _
            rw [mul_add, add_mul, map_add, AddChar.map_add_eq_mul] }
      let χ : AddChar Q ℂ := liftAddChar _ χ₀ (fun u hu => by
        change ψ (Algebra.trace F E (δ * u.1 * σ d)) = 1
        rw [trace_skew_symm hdeg σ hσ δ hδ_skew hδ0 u.1 d, AddChar.map_neg_eq_inv, inv_eq_one]
        exact (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit R d).mpr hd_mem u.1 hu)
      have hχ_eq : ∀ qu : Q,
          ψ (Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y₀ - (Quotient.out qz).1))) = χ qu := by
        intro qu
        conv_rhs => rw [← QuotientAddGroup.out_eq' qu]
        rfl
      simp_rw [hχ_eq]
      rw [addChar_sum_orthog χ]
      have hiff : (∀ qu : Q, χ qu = 1) ↔ qz = qy₀ := by
        constructor
        · intro hall
          have hdR : d ∈ ballK E (R : ℤ) := by
            have hallE : ∀ u ∈ ballK E (-(R : ℤ)), ψ (Algebra.trace F E (δ * d * σ u)) = 1 := by
              intro u hu
              have h1 := hall (QuotientAddGroup.mk ⟨u, hu⟩)
              change ψ (Algebra.trace F E (δ * u * σ d)) = 1 at h1
              rw [trace_skew_symm hdeg σ hσ δ hδ_skew hδ0 d u, AddChar.map_neg_eq_inv, h1, inv_one]
            have := (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit (-(R : ℤ)) d).mp hallE
            simpa using this
          have hmk : QuotientAddGroup.mk
              (s := (ballK E (R : ℤ)).addSubgroupOf (ballK E (-(R : ℤ))))
              (⟨y₀, hy₀⟩ - Quotient.out qz) = 0 := by
            rw [QuotientAddGroup.eq_zero_iff]; exact hdR
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_eq_zero] at hmk
          exact hmk.symm
        · rintro rfl qu
          obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective qu
          change ψ (Algebra.trace F E (δ * u.1 * σ (y₀ - (Quotient.out qy₀).1))) = 1
          have hdR : y₀ - (Quotient.out qy₀).1 ∈ ballK E (R : ℤ) := by
            have hmk : QuotientAddGroup.mk
                (s := (ballK E (R : ℤ)).addSubgroupOf (ballK E (-(R : ℤ))))
                (⟨y₀, hy₀⟩ - Quotient.out qy₀) = 0 := by
              rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
            rw [QuotientAddGroup.eq_zero_iff] at hmk
            exact hmk
          exact (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit R u.1).mpr u.2 _ hdR
      by_cases hqz : qz = qy₀
      · rw [if_pos (hiff.mpr hqz), if_pos hqz]
      · rw [if_neg (fun h => hqz (hiff.mp h)), if_neg hqz]
    simp_rw [horth]
    have hsum_delta :
        ∑ qz : Q, f.1 (Quotient.out qz).1 * (if qz = qy₀ then (Fintype.card Q : ℂ) else 0) =
        f.1 (Quotient.out qy₀).1 * (Fintype.card Q : ℂ) := by
      rw [Finset.sum_eq_single qy₀]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ qy₀) h
    rw [hsum_delta, hQ_card, pow_add, Nat.cast_mul, Nat.cast_pow]
    have hq0 : (Nat.card 𝓀[E] : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_card_residue E)))
    have hfq : f.1 (Quotient.out qy₀).1 = f.1 y₀ := by
      have hdR : (Quotient.out qy₀).1 - y₀ ∈ ballK E (R : ℤ) := by
        have hmk : QuotientAddGroup.mk
            (s := (ballK E (R : ℤ)).addSubgroupOf (ballK E (-(R : ℤ))))
            (Quotient.out qy₀ - ⟨y₀, hy₀⟩) = 0 := by
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
        rw [QuotientAddGroup.eq_zero_iff] at hmk
        exact hmk
      have : (Quotient.out qy₀).1 = y₀ + ((Quotient.out qy₀).1 - y₀) := by ring
      rw [this]
      exact hi y₀ _ hdR
    rw [hfq]
    field_simp [pow_ne_zero R hq0]
  · rw [hhat2.1 y₀ hy₀, hs y₀ hy₀]

lemma fourierOp_inner (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (f₁ f₂ : Schwartz E) :
    haarIntegral E (fun y =>
      (fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit f₁).1 y *
      star ((fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit f₂).1 y)) =
    haarIntegral E (fun y => f₁.1 y * star (f₂.1 y)) := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  obtain ⟨M₁, N₁, hs₁, hi₁⟩ := (mem_schwartz_iff f₁.1).mp f₁.2
  obtain ⟨M₂, N₂, hs₂, hi₂⟩ := (mem_schwartz_iff f₂.1).mp f₂.2
  let R : ℕ := max (max M₁ N₁) (max M₂ N₂)
  have hs₁' : ∀ y, y ∉ ballK E (-(R : ℤ)) → f₁.1 y = 0 :=
    fun y hy => hs₁ y (fun h => hy (ballK_anti (by omega) h))
  have hi₁' : ∀ y z, z ∈ ballK E (R : ℤ) → f₁.1 (y + z) = f₁.1 y :=
    fun y z hz => hi₁ y z (ballK_anti (by omega) hz)
  have hs₂' : ∀ y, y ∉ ballK E (-(R : ℤ)) → f₂.1 y = 0 :=
    fun y hy => hs₂ y (fun h => hy (ballK_anti (by omega) h))
  have hi₂' : ∀ y z, z ∈ ballK E (R : ℤ) → f₂.1 (y + z) = f₂.1 y :=
    fun y z hz => hi₂ y z (ballK_anti (by omega) hz)
  have hhat₁ := fourierFun_support_and_inv hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
    f₁.1 R R hs₁' hi₁'
  have hhat₂ := fourierFun_support_and_inv hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
    f₂.1 R R hs₂' hi₂'
  let Q := ballK E (-(R : ℤ)) ⧸ (ballK E (R : ℤ)).addSubgroupOf (ballK E (-(R : ℤ)))
  have hfc := ballK_quot_finite_and_card E (-(R : ℤ)) (R + R)
  have hadd_eq : -(R : ℤ) + ((R + R : ℕ) : ℤ) = (R : ℤ) := by omega
  haveI : Finite Q := by simpa [Q, hadd_eq] using hfc.1
  haveI : Fintype Q := Fintype.ofFinite Q
  have hQ_card : Fintype.card Q = (Nat.card 𝓀[E]) ^ (R + R) := by
    rw [← Nat.card_eq_fintype_card]; simpa [Q, hadd_eq] using hfc.2
  have hphase_triv : ∀ (a b : E), a ∈ ballK E (-(R : ℤ)) → b ∈ ballK E (R : ℤ) →
      ψ (-Algebra.trace F E (δ * a * σ b)) = 1 := fun a b ha hb => by
    rw [AddChar.map_neg_eq_inv, inv_eq_one]
    exact (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit R a).mpr ha b hb
  have hinner : ∀ (g : E → ℂ),
      (∀ y, y ∉ ballK E (-(R : ℤ)) → g y = 0) →
      (∀ y z, z ∈ ballK E (R : ℤ) → g (y + z) = g y) →
      ∀ u : E, u ∈ ballK E (-(R : ℤ)) →
      fourierFun σ ψ δ g u =
        ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
          ∑ qz : Q, g (Quotient.out qz).1 * ψ (-Algebra.trace F E (δ * u * σ (Quotient.out qz).1)) := by
    intro g hsg hig u hu
    apply haarIntegral_eq_finset_sum _ R R
    · intro z hz; simp [hsg z hz]
    · intro z w hw
      rw [hig z w hw, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul,
        hphase_triv u w hu hw, mul_one]
  change haarIntegral E (fun y => fourierFun σ ψ δ f₁.1 y * star (fourierFun σ ψ δ f₂.1 y)) = _
  rw [haarIntegral_eq_finset_sum _ R R
      (fun y hy => by simp [hhat₁.1 y hy])
      (fun y w hw => by simp [hhat₁.2 y w hw, hhat₂.2 y w hw]),
    haarIntegral_eq_finset_sum _ R R
      (fun y hy => by simp [hs₁' y hy])
      (fun y w hw => by simp [hi₁' y w hw, hi₂' y w hw])]
  have hstar_q : star (((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹) = ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ := by
    simp
  have hsum_expand :
      ∑ qy : Q, fourierFun σ ψ δ f₁.1 (Quotient.out qy).1 *
        star (fourierFun σ ψ δ f₂.1 (Quotient.out qy).1) =
      (((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ * ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹) *
        ∑ q₁ : Q, ∑ q₂ : Q, f₁.1 (Quotient.out q₁).1 * star (f₂.1 (Quotient.out q₂).1) *
          ∑ qy : Q, ψ (Algebra.trace F E (δ * (Quotient.out qy).1 *
            σ ((Quotient.out q₂).1 - (Quotient.out q₁).1))) := by
    calc ∑ qy : Q, fourierFun σ ψ δ f₁.1 (Quotient.out qy).1 *
            star (fourierFun σ ψ δ f₂.1 (Quotient.out qy).1)
        = ∑ qy : Q, (((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
            ∑ q₁ : Q, f₁.1 (Quotient.out q₁).1 *
              ψ (-Algebra.trace F E (δ * (Quotient.out qy).1 * σ (Quotient.out q₁).1))) *
            (((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ *
              ∑ q₂ : Q, star (f₂.1 (Quotient.out q₂).1) *
                ψ (Algebra.trace F E (δ * (Quotient.out qy).1 * σ (Quotient.out q₂).1))) := by
          refine Finset.sum_congr rfl fun qy _ => ?_
          rw [hinner f₁.1 hs₁' hi₁' _ (Quotient.out qy).2,
            hinner f₂.1 hs₂' hi₂' _ (Quotient.out qy).2, star_mul', hstar_q, star_sum]
          congr 2
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [star_mul', (psi_unitary ψ hψ_triv _).1, neg_neg, mul_comm]
      _ = (((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ * ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹) *
            ∑ qy : Q, ∑ q₁ : Q, ∑ q₂ : Q,
              f₁.1 (Quotient.out q₁).1 * star (f₂.1 (Quotient.out q₂).1) *
                ψ (Algebra.trace F E (δ * (Quotient.out qy).1 *
                  σ ((Quotient.out q₂).1 - (Quotient.out q₁).1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun qy _ => ?_
          have hmul : ∀ (a b c d : ℂ), (a * b) * (c * d) = (a * c) * (b * d) := fun _ _ _ _ => by ring
          rw [hmul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          have : (f₁.1 (Quotient.out q₁).1 *
                ψ (-Algebra.trace F E (δ * (Quotient.out qy).1 * σ (Quotient.out q₁).1))) *
              (star (f₂.1 (Quotient.out q₂).1) *
                ψ (Algebra.trace F E (δ * (Quotient.out qy).1 * σ (Quotient.out q₂).1))) =
              f₁.1 (Quotient.out q₁).1 * star (f₂.1 (Quotient.out q₂).1) *
                (ψ (-Algebra.trace F E (δ * (Quotient.out qy).1 * σ (Quotient.out q₁).1)) *
                 ψ (Algebra.trace F E (δ * (Quotient.out qy).1 * σ (Quotient.out q₂).1))) := by ring
          rw [this, ← AddChar.map_add_eq_mul]
          congr 2
          rw [map_sub, mul_sub, map_sub]
          ring
      _ = (((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹ * ((Nat.card 𝓀[E] : ℂ) ^ R)⁻¹) *
            ∑ q₁ : Q, ∑ q₂ : Q, f₁.1 (Quotient.out q₁).1 * star (f₂.1 (Quotient.out q₂).1) *
              ∑ qy : Q, ψ (Algebra.trace F E (δ * (Quotient.out qy).1 *
                σ ((Quotient.out q₂).1 - (Quotient.out q₁).1))) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q₂ _ => (Finset.mul_sum _ _ _).symm
  rw [hsum_expand]
  have horth : ∀ q₁ q₂ : Q,
      ∑ qy : Q, ψ (Algebra.trace F E (δ * (Quotient.out qy).1 *
        σ ((Quotient.out q₂).1 - (Quotient.out q₁).1))) =
      if q₂ = q₁ then (Fintype.card Q : ℂ) else 0 := by
    intro q₁ q₂
    let d : E := (Quotient.out q₂).1 - (Quotient.out q₁).1
    have hd_mem : d ∈ ballK E (-(R : ℤ)) := sub_mem (Quotient.out q₂).2 (Quotient.out q₁).2
    let χ₀ : AddChar (ballK E (-(R : ℤ))) ℂ :=
      { toFun := fun u => ψ (Algebra.trace F E (δ * u.1 * σ d))
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun u₁ u₂ => by
          change ψ (Algebra.trace F E (δ * (u₁.1 + u₂.1) * σ d)) = _
          rw [mul_add, add_mul, map_add, AddChar.map_add_eq_mul] }
    let χ : AddChar Q ℂ := liftAddChar _ χ₀ (fun u hu => by
      change ψ (Algebra.trace F E (δ * u.1 * σ d)) = 1
      rw [trace_skew_symm hdeg σ hσ δ hδ_skew hδ0 u.1 d, AddChar.map_neg_eq_inv, inv_eq_one]
      exact (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit R d).mpr hd_mem u.1 hu)
    have hχ_eq : ∀ qy : Q, ψ (Algebra.trace F E (δ * (Quotient.out qy).1 *
        σ ((Quotient.out q₂).1 - (Quotient.out q₁).1))) = χ qy := by
      intro qy
      conv_rhs => rw [← QuotientAddGroup.out_eq' qy]
      rfl
    simp_rw [hχ_eq]
    rw [addChar_sum_orthog χ]
    have hiff : (∀ qy : Q, χ qy = 1) ↔ q₂ = q₁ := by
      constructor
      · intro hall
        have hdR : d ∈ ballK E (R : ℤ) := by
          have hallE : ∀ u ∈ ballK E (-(R : ℤ)), ψ (Algebra.trace F E (δ * d * σ u)) = 1 := by
            intro u hu
            have h1 := hall (QuotientAddGroup.mk ⟨u, hu⟩)
            change ψ (Algebra.trace F E (δ * u * σ d)) = 1 at h1
            rw [trace_skew_symm hdeg σ hσ δ hδ_skew hδ0 d u, AddChar.map_neg_eq_inv, h1, inv_one]
          have := (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit (-(R : ℤ)) d).mp hallE
          simpa using this
        have hmk : QuotientAddGroup.mk
            (s := (ballK E (R : ℤ)).addSubgroupOf (ballK E (-(R : ℤ))))
            (Quotient.out q₂ - Quotient.out q₁) = 0 := by
          rw [QuotientAddGroup.eq_zero_iff]; exact hdR
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq',
          sub_eq_zero] at hmk
        exact hmk
      · rintro rfl qy
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective qy
        change ψ (Algebra.trace F E (δ * u.1 * σ ((Quotient.out q₂).1 - (Quotient.out q₂).1))) = 1
        simp
    by_cases heq : q₂ = q₁
    · rw [if_pos (hiff.mpr heq), if_pos heq]
    · rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]
  simp_rw [horth]
  have hcollapse :
      ∑ q₁ : Q, ∑ q₂ : Q, f₁.1 (Quotient.out q₁).1 * star (f₂.1 (Quotient.out q₂).1) *
        (if q₂ = q₁ then (Fintype.card Q : ℂ) else 0) =
      (Fintype.card Q : ℂ) * ∑ q₁ : Q, f₁.1 (Quotient.out q₁).1 * star (f₂.1 (Quotient.out q₁).1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    have h1 : ∑ q₂ : Q, f₁.1 (Quotient.out q₁).1 * star (f₂.1 (Quotient.out q₂).1) *
        (if q₂ = q₁ then (Fintype.card Q : ℂ) else 0) =
        f₁.1 (Quotient.out q₁).1 * star (f₂.1 (Quotient.out q₁).1) * (Fintype.card Q : ℂ) := by
      rw [Finset.sum_eq_single q₁]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ q₁) h
    rw [h1]; ring
  rw [hcollapse, hQ_card, pow_add, Nat.cast_mul, Nat.cast_pow]
  have hq0 : (Nat.card 𝓀[E] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_card_residue E)))
  have hpow0 : (Nat.card 𝓀[E] : ℂ) ^ R ≠ 0 := pow_ne_zero R hq0
  field_simp [hpow0]
  rfl

open Classical in
/-- Cardinality of unit cosets `{ q ∈ 𝒪[K] ⧸ ballK K n | valInt K (out q) = 1 }` for `n ≥ 1`. -/
lemma ballK_units_card (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) (hn : 1 ≤ n)
    [Fintype (ballK K 0 ⧸ (ballK K (n : ℤ)).addSubgroupOf (ballK K 0))]
    [Fintype { q : ballK K 0 ⧸ (ballK K (n : ℤ)).addSubgroupOf (ballK K 0) //
      valInt K (Quotient.out q).1 = 1 }] :
    Fintype.card { q : ballK K 0 ⧸ (ballK K (n : ℤ)).addSubgroupOf (ballK K 0) //
      valInt K (Quotient.out q).1 = 1 } =
    (Nat.card 𝓀[K]) ^ n - (Nat.card 𝓀[K]) ^ (n - 1) := by
  let Q := ballK K 0 ⧸ (ballK K (n : ℤ)).addSubgroupOf (ballK K 0)
  let U := { q : Q // valInt K (Quotient.out q).1 = 1 }
  have hfc := ballK_quot_finite_and_card K 0 n
  have hQ_card : Fintype.card Q = (Nat.card 𝓀[K]) ^ n := by
    rw [← Nat.card_eq_fintype_card]; simpa [Q] using hfc.2
  have hsplit : Fintype.card Q =
      Fintype.card U + (Finset.univ.filter (fun q : Q => (Quotient.out q).1 ∈ ballK K 1)).card := by
    have hcomp : ∀ q : Q, valInt K (Quotient.out q).1 = 1 ↔ (Quotient.out q).1 ∉ ballK K 1 := by
      intro q
      have hle : valInt K (Quotient.out q).1 ≤ 1 :=
        (valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp (Quotient.out q).2)
      rw [← mem_maximalIdeal_iff_ballK ⟨(Quotient.out q).1, (mem_ballK_zero_iff _).mp (Quotient.out q).2⟩,
        mem_maximalIdeal_iff_valInt]
      exact ⟨fun h1 hlt => lt_irrefl 1 (h1 ▸ hlt), fun hnot => le_antisymm hle (not_lt.mp hnot)⟩
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q))
      (p := fun q : Q => (Quotient.out q).1 ∈ ballK K 1)
    rw [Finset.card_univ, add_comm] at h1
    rw [← h1]
    congr 1
    rw [Fintype.card_subtype]
    congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (hcomp q).symm
  let Q1 := ballK K 1 ⧸ (ballK K (n : ℤ)).addSubgroupOf (ballK K 1)
  have hfc1 := ballK_quot_finite_and_card K 1 (n - 1)
  have hd1 : (1 : ℤ) + ((n - 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  rw [hd1] at hfc1
  have : Finite Q1 := hfc1.1
  haveI : Fintype Q1 := Fintype.ofFinite Q1
  have hQ1_card : Fintype.card Q1 = (Nat.card 𝓀[K]) ^ (n - 1) := by
    rw [← Nat.card_eq_fintype_card]; exact hfc1.2
  have hfilt1 : (Finset.univ.filter (fun q : Q => (Quotient.out q).1 ∈ ballK K 1)).card =
      Fintype.card Q1 := by
    let emb : Q1 → Q := ballKQuotEmb (show (0 : ℤ) ≤ 1 by omega)
    have hinj : Function.Injective emb := ballKQuotEmb_injective (show (0 : ℤ) ≤ 1 by omega)
    have hset : Finset.univ.filter (fun q : Q => (Quotient.out q).1 ∈ ballK K 1) =
        Finset.univ.image emb := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hq
        refine ⟨QuotientAddGroup.mk ⟨(Quotient.out q).1, hq⟩, ?_⟩
        exact QuotientAddGroup.out_eq' q
      · rintro ⟨q1, rfl⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q1
        have hdiff : (Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1 ∈ ballK K (n : ℤ) := by
          have hmk : QuotientAddGroup.mk (s := (ballK K (n : ℤ)).addSubgroupOf (ballK K 0))
              (Quotient.out (emb (QuotientAddGroup.mk x)) - ⟨x.1, ballK_anti (by omega) x.2⟩) = 0 := by
            rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq']
            exact sub_self _
          rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
        have : (Quotient.out (emb (QuotientAddGroup.mk x))).1 =
            x.1 + ((Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1) := by ring
        rw [this]
        exact add_mem x.2 (ballK_anti (by omega) hdiff)
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  rw [hfilt1, hQ1_card, hQ_card] at hsplit
  exact eq_tsub_of_add_eq hsplit.symm

open Classical in
/-- Shell integral over units `𝒪[E]ˣ` of `ψ(a * N(v))` for `intLog F a ≥ 1`. -/
lemma gauss_unit_shell_integral (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    {a : F} (ha : a ≠ 0) (ha_log : 1 ≤ intLog F a) :
    haarIntegral E (fun v => if valInt E v = 1 then ψ (a * Algebra.norm F v) else 0) =
      if intLog F a = 1 then -((Nat.card 𝓀[F] : ℂ)⁻¹ + ((Nat.card 𝓀[F] : ℂ) ^ 2)⁻¹) else 0 := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  let n : ℕ := (intLog F a).toNat
  have hn_pos : 1 ≤ n := by omega
  have hn_eq : (n : ℤ) = intLog F a := by omega
  have ha_ball : a ∈ ballK F (-(n : ℤ)) := by
    rw [mem_ballK_iff, valInt_eq_coe_intLog ha, neg_neg, hn_eq]
  have hN_inv : ∀ v w : E, v ∈ ballK E 0 → w ∈ ballK E (n : ℤ) →
      ψ (a * Algebra.norm F (v + w)) = ψ (a * Algebra.norm F v) := by
    intro v w hv hw
    have hdiff : Algebra.norm F (v + w) - Algebra.norm F v ∈ ballK F (n : ℤ) := by
      rw [mem_ballK_iff, ← hunram, map_sub,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 (v + w)).2,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 v).2, map_add]
      have hid : (v + w) * (σ v + σ w) - v * σ v = v * σ w + w * σ v + w * σ w := by ring
      rw [hid]
      have hw0 : w ∈ ballK E 0 := ballK_anti (by omega) hw
      have hσv : σ v ∈ ballK E 0 := by rwa [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]
      have hσw : σ w ∈ ballK E (n : ℤ) := by rwa [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]
      have h1 : v * σ w ∈ ballK E (n : ℤ) := by simpa using mul_mem_ballK hv hσw
      have h2 : w * σ v ∈ ballK E (n : ℤ) := by simpa using mul_mem_ballK hw hσv
      have h3 : w * σ w ∈ ballK E (n : ℤ) := by simpa using mul_mem_ballK hw0 hσw
      exact add_mem (add_mem h1 h2) h3
    have hprod : a * (Algebra.norm F (v + w) - Algebra.norm F v) ∈ 𝒪[F] := by
      rw [← mem_ballK_zero_iff]
      simpa using mul_mem_ballK ha_ball hdiff
    have heq : a * Algebra.norm F (v + w) =
        a * Algebra.norm F v + a * (Algebra.norm F (v + w) - Algebra.norm F v) := by ring
    rw [heq, AddChar.map_add_eq_mul, hψ_triv _ hprod, mul_one]
  let QE := ballK E 0 ⧸ (ballK E (n : ℤ)).addSubgroupOf (ballK E 0)
  let QF := ballK F 0 ⧸ (ballK F (n : ℤ)).addSubgroupOf (ballK F 0)
  have hfcE := ballK_quot_finite_and_card E 0 n
  have hfcF := ballK_quot_finite_and_card F 0 n
  haveI : Finite QE := by simpa [QE] using hfcE.1
  haveI : Finite QF := by simpa [QF] using hfcF.1
  haveI : Fintype QE := Fintype.ofFinite QE
  haveI : Fintype QF := Fintype.ofFinite QF
  have hQE_card : Fintype.card QE = (Nat.card 𝓀[E]) ^ n := by
    rw [← Nat.card_eq_fintype_card]; simpa [QE] using hfcE.2
  have hQF_card : Fintype.card QF = (Nat.card 𝓀[F]) ^ n := by
    rw [← Nat.card_eq_fintype_card]; simpa [QF] using hfcF.2
  have hsupp : ∀ v : E, v ∉ ballK E (-(0 : ℕ)) →
      (if valInt E v = 1 then ψ (a * Algebra.norm F v) else 0) = 0 := by
    intro v hv
    rw [if_neg]
    intro h1
    apply hv
    rw [Nat.cast_zero, neg_zero, mem_ballK_zero_iff, ← valInt_le_one_iff, h1]
  have hinv_fn : ∀ v w : E, w ∈ ballK E (n : ℤ) →
      (if valInt E (v + w) = 1 then ψ (a * Algebra.norm F (v + w)) else 0) =
      (if valInt E v = 1 then ψ (a * Algebra.norm F v) else 0) := by
    intro v w hw
    have hwlt : valInt E w < 1 :=
      lt_of_le_of_lt hw (WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
    by_cases hv1 : valInt E v = 1
    · have hvw1 : valInt E (v + w) = 1 := by
        rw [valInt_add_eq_left (hv1.symm ▸ hwlt), hv1]
      rw [if_pos hvw1, if_pos hv1]
      exact hN_inv v w ((mem_ballK_zero_iff _).mpr ((valInt_le_one_iff _).mp hv1.le)) hw
    · have hvw1 : valInt E (v + w) ≠ 1 := by
        intro h1
        apply hv1
        have : v = (v + w) + (-w) := by ring
        rw [this, valInt_add_eq_left (by rw [valInt_neg, h1]; exact hwlt), h1]
      rw [if_neg hvw1, if_neg hv1]
  haveI : Fintype (ballK E (-(0 : ℕ)) ⧸ (ballK E (n : ℤ)).addSubgroupOf (ballK E (-(0 : ℕ)))) := by
    simpa [QE] using (inferInstance : Fintype QE)
  have hhaar := haarIntegral_eq_finset_sum
    (fun v => if valInt E v = 1 then ψ (a * Algebra.norm F v) else 0) 0 n hsupp hinv_fn
  -- Work with the quotient rings R_E = 𝒪[E] / 𝓂[E]^n and R_F = 𝒪[F] / 𝓂[F]^n via QE, QF!
  -- Actually even simpler: define multiplication on the subtype of units in QE and QF!
  let UE := { q : QE // valInt E (Quotient.out q).1 = 1 }
  let UF := { q : QF // valInt F (Quotient.out q).1 = 1 }
  haveI : Fintype UE := Fintype.ofFinite UE
  haveI : Fintype UF := Fintype.ofFinite UF
  have hval_mk_E : ∀ (x : ballK E 0), valInt E (Quotient.out (QuotientAddGroup.mk
      (s := (ballK E (n : ℤ)).addSubgroupOf (ballK E 0)) x)).1 = 1 ↔ valInt E x.1 = 1 := by
    intro x
    let qx : QE := QuotientAddGroup.mk x
    have hdiff : (Quotient.out qx).1 - x.1 ∈ ballK E (n : ℤ) := by
      have hmk : QuotientAddGroup.mk (s := (ballK E (n : ℤ)).addSubgroupOf (ballK E 0))
          (Quotient.out qx - x) = 0 := by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
      rw [QuotientAddGroup.eq_zero_iff] at hmk
      exact hmk
    have hdlt : valInt E ((Quotient.out qx).1 - x.1) < 1 :=
      lt_of_le_of_lt hdiff (WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
    change valInt E (Quotient.out qx).1 = 1 ↔ valInt E x.1 = 1
    constructor
    · intro h1
      have : x.1 = (Quotient.out qx).1 + (-((Quotient.out qx).1 - x.1)) := by ring
      rw [this, valInt_add_eq_left (by rw [valInt_neg, h1]; exact hdlt), h1]
    · intro h1
      have : (Quotient.out qx).1 = x.1 + ((Quotient.out qx).1 - x.1) := by ring
      rw [this, valInt_add_eq_left (h1.symm ▸ hdlt), h1]
  have hval_mk_F : ∀ (x : ballK F 0), valInt F (Quotient.out (QuotientAddGroup.mk
      (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0)) x)).1 = 1 ↔ valInt F x.1 = 1 := by
    intro x
    let qx : QF := QuotientAddGroup.mk x
    have hdiff : (Quotient.out qx).1 - x.1 ∈ ballK F (n : ℤ) := by
      have hmk : QuotientAddGroup.mk (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0))
          (Quotient.out qx - x) = 0 := by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
      rw [QuotientAddGroup.eq_zero_iff] at hmk
      exact hmk
    have hdlt : valInt F ((Quotient.out qx).1 - x.1) < 1 :=
      lt_of_le_of_lt hdiff (WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
    change valInt F (Quotient.out qx).1 = 1 ↔ valInt F x.1 = 1
    constructor
    · intro h1
      have : x.1 = (Quotient.out qx).1 + (-((Quotient.out qx).1 - x.1)) := by ring
      rw [this, valInt_add_eq_left (by rw [valInt_neg, h1]; exact hdlt), h1]
    · intro h1
      have : (Quotient.out qx).1 = x.1 + ((Quotient.out qx).1 - x.1) := by ring
      rw [this, valInt_add_eq_left (h1.symm ▸ hdlt), h1]
  -- Define norm map φ : UE → UF and prove all fibers have equal size!
  have hnorm_mem0 : ∀ x : ballK E 0, Algebra.norm F x.1 ∈ ballK F 0 := by
    intro x
    rw [mem_ballK_zero_iff, ← valInt_le_one_iff, ← hunram,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 x.1).2, map_mul,
      valInt_gal hdeg hunram σ hσ]
    exact mul_le_one' ((valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp x.2))
      ((valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp x.2))
  have hnorm_unit : ∀ x : E, valInt E x = 1 → valInt F (Algebra.norm F x) = 1 := by
    intro x hx
    rw [← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 x).2, map_mul,
      valInt_gal hdeg hunram σ hσ, hx, mul_one]
  let φ : UE → UF := fun q =>
    ⟨QuotientAddGroup.mk ⟨Algebra.norm F (Quotient.out q.1).1, hnorm_mem0 (Quotient.out q.1)⟩,
      (hval_mk_F _).mpr (hnorm_unit _ q.2)⟩
  -- For any u₀ ∈ UF, multiplication by a unit y₀ with N(y₀) = u₀ bijects fiber(1) with fiber(u₀)!
  have hfiber_card : ∀ u : UF,
      (Finset.univ.filter (fun q : UE => φ q = u)).card =
      (Finset.univ.filter (fun q : UE => φ q = ⟨QuotientAddGroup.mk ⟨1, by simp [mem_ballK_zero_iff]⟩,
        (hval_mk_F _).mpr (map_one _)⟩)).card := by
    intro u
    obtain ⟨y₀, hy₀_unit, hy₀_norm⟩ :=
      norm_surj_units hdeg hunram σ hσ δ hδ_skew hδ_unit u.2
    have hy₀0 : y₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hy₀_unit; exact zero_ne_one hy₀_unit
    have hy₀_mem : y₀ ∈ ballK E 0 := (mem_ballK_zero_iff _).mpr ((valInt_le_one_iff _).mp hy₀_unit.le)
    have hy₀inv_mem : y₀⁻¹ ∈ ballK E 0 := by
      rw [mem_ballK_zero_iff, ← valInt_le_one_iff, map_inv₀, hy₀_unit, inv_one]
    let mulY : UE → UE := fun q =>
      ⟨QuotientAddGroup.mk ⟨y₀ * (Quotient.out q.1).1, by simpa using mul_mem_ballK hy₀_mem (Quotient.out q.1).2⟩,
        (hval_mk_E _).mpr (by rw [map_mul, hy₀_unit, q.2, one_mul])⟩
    let mulYinv : UE → UE := fun q =>
      ⟨QuotientAddGroup.mk ⟨y₀⁻¹ * (Quotient.out q.1).1, by simpa using mul_mem_ballK hy₀inv_mem (Quotient.out q.1).2⟩,
        (hval_mk_E _).mpr (by rw [map_mul, map_inv₀, hy₀_unit, inv_one, q.2, one_mul])⟩
    have hmul_congr : ∀ (a : E) (ha : a ∈ ballK E 0) (q : QE),
        (Quotient.out (QuotientAddGroup.mk
          (s := (ballK E (n : ℤ)).addSubgroupOf (ballK E 0))
          ⟨a * (Quotient.out q).1, by simpa using mul_mem_ballK ha (Quotient.out q).2⟩)).1 -
        a * (Quotient.out q).1 ∈ ballK E (n : ℤ) := by
      intro a ha q
      let z : ballK E 0 := ⟨a * (Quotient.out q).1, by simpa using mul_mem_ballK ha (Quotient.out q).2⟩
      let qz : QE := QuotientAddGroup.mk z
      have hmk : QuotientAddGroup.mk (s := (ballK E (n : ℤ)).addSubgroupOf (ballK E 0))
          (Quotient.out qz - z) = 0 := by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
      rw [QuotientAddGroup.eq_zero_iff] at hmk
      exact hmk
    have hN_cong : ∀ (x₁ x₂ : ballK E 0), x₁.1 - x₂.1 ∈ ballK E (n : ℤ) →
        Algebra.norm F x₁.1 - Algebra.norm F x₂.1 ∈ ballK F (n : ℤ) := by
      intro x₁ x₂ hdiff
      rw [mem_ballK_iff, ← hunram, map_sub,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 x₁.1).2,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 x₂.1).2]
      have hid : x₁.1 * σ x₁.1 - x₂.1 * σ x₂.1 =
          (x₁.1 - x₂.1) * σ x₁.1 + x₂.1 * σ (x₁.1 - x₂.1) := by rw [map_sub]; ring
      rw [hid]
      have h1 : (x₁.1 - x₂.1) * σ x₁.1 ∈ ballK E (n : ℤ) := by
        have hσ1 : σ x₁.1 ∈ ballK E 0 := by
          rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact x₁.2
        simpa using mul_mem_ballK hdiff hσ1
      have h2 : x₂.1 * σ (x₁.1 - x₂.1) ∈ ballK E (n : ℤ) := by
        have hσd : σ (x₁.1 - x₂.1) ∈ ballK E (n : ℤ) := by
          rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hdiff
        simpa using mul_mem_ballK x₂.2 hσd
      exact add_mem h1 h2
    have hleft : ∀ q : UE, mulYinv (mulY q) = q := by
      intro q
      apply Subtype.ext
      have h1 := hmul_congr y₀ hy₀_mem q.1
      have hdiff : y₀⁻¹ * (Quotient.out (mulY q).1).1 - (Quotient.out q.1).1 ∈ ballK E (n : ℤ) := by
        have : y₀⁻¹ * (Quotient.out (mulY q).1).1 - (Quotient.out q.1).1 =
            y₀⁻¹ * ((Quotient.out (mulY q).1).1 - y₀ * (Quotient.out q.1).1) := by
          field_simp [hy₀0]
        rw [this]
        simpa using mul_mem_ballK hy₀inv_mem h1
      have hmk : QuotientAddGroup.mk (s := (ballK E (n : ℤ)).addSubgroupOf (ballK E 0))
          (⟨y₀⁻¹ * (Quotient.out (mulY q).1).1, by simpa using mul_mem_ballK hy₀inv_mem (Quotient.out (mulY q).1).2⟩ -
           Quotient.out q.1) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]; exact hdiff
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_eq_zero] at hmk
      exact hmk
    have hright : ∀ q : UE, mulY (mulYinv q) = q := by
      intro q
      apply Subtype.ext
      have h1 := hmul_congr y₀⁻¹ hy₀inv_mem q.1
      have hdiff : y₀ * (Quotient.out (mulYinv q).1).1 - (Quotient.out q.1).1 ∈ ballK E (n : ℤ) := by
        have : y₀ * (Quotient.out (mulYinv q).1).1 - (Quotient.out q.1).1 =
            y₀ * ((Quotient.out (mulYinv q).1).1 - y₀⁻¹ * (Quotient.out q.1).1) := by
          field_simp [hy₀0]
        rw [this]
        simpa using mul_mem_ballK hy₀_mem h1
      have hmk : QuotientAddGroup.mk (s := (ballK E (n : ℤ)).addSubgroupOf (ballK E 0))
          (⟨y₀ * (Quotient.out (mulYinv q).1).1, by simpa using mul_mem_ballK hy₀_mem (Quotient.out (mulYinv q).1).2⟩ -
           Quotient.out q.1) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]; exact hdiff
      rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_eq_zero] at hmk
      exact hmk
    let u1 : UF := ⟨QuotientAddGroup.mk ⟨1, by simp [mem_ballK_zero_iff]⟩,
      (hval_mk_F _).mpr (map_one _)⟩
    have hmap_fib : ∀ q : UE, φ q = u1 ↔ φ (mulY q) = u := by
      intro q
      have h1 := hmul_congr y₀ hy₀_mem q.1
      have hN1 : Algebra.norm F (Quotient.out (mulY q).1).1 -
          (Quotient.out u.1).1 * Algebra.norm F (Quotient.out q.1).1 ∈ ballK F (n : ℤ) := by
        have h := hN_cong (Quotient.out (mulY q).1)
          ⟨y₀ * (Quotient.out q.1).1, by simpa using mul_mem_ballK hy₀_mem (Quotient.out q.1).2⟩ h1
        simpa [map_mul, hy₀_norm] using h
      have huinv_mem : (Quotient.out u.1).1⁻¹ ∈ ballK F 0 := by
        rw [mem_ballK_zero_iff, ← valInt_le_one_iff, map_inv₀, u.2, inv_one]
      have hu0 : (Quotient.out u.1).1 ≠ 0 := by
        have hu2 := u.2
        intro h0; rw [h0, map_zero] at hu2; exact zero_ne_one hu2
      constructor
      · intro hq
        apply Subtype.ext
        have hq' : Algebra.norm F (Quotient.out q.1).1 - 1 ∈ ballK F (n : ℤ) := by
          have := congrArg Subtype.val hq
          change QuotientAddGroup.mk (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0)) _ =
            QuotientAddGroup.mk _ at this
          rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff] at this
          exact this
        have hdiff : Algebra.norm F (Quotient.out (mulY q).1).1 - (Quotient.out u.1).1 ∈ ballK F (n : ℤ) := by
          have : Algebra.norm F (Quotient.out (mulY q).1).1 - (Quotient.out u.1).1 =
              (Algebra.norm F (Quotient.out (mulY q).1).1 -
                (Quotient.out u.1).1 * Algebra.norm F (Quotient.out q.1).1) +
              (Quotient.out u.1).1 * (Algebra.norm F (Quotient.out q.1).1 - 1) := by ring
          rw [this]
          exact add_mem hN1 (by simpa using mul_mem_ballK (Quotient.out u.1).2 hq')
        have hmk : QuotientAddGroup.mk (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0))
            (⟨Algebra.norm F (Quotient.out (mulY q).1).1, hnorm_mem0 _⟩ - Quotient.out u.1) = 0 := by
          rw [QuotientAddGroup.eq_zero_iff]; exact hdiff
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_eq_zero] at hmk
        exact hmk
      · intro hq
        apply Subtype.ext
        have hq' : Algebra.norm F (Quotient.out (mulY q).1).1 - (Quotient.out u.1).1 ∈ ballK F (n : ℤ) := by
          have := congrArg Subtype.val hq
          change QuotientAddGroup.mk (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0)) _ = u.1 at this
          rw [← QuotientAddGroup.out_eq' u.1, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
            QuotientAddGroup.eq_zero_iff] at this
          exact this
        have hdiff : Algebra.norm F (Quotient.out q.1).1 - 1 ∈ ballK F (n : ℤ) := by
          have : Algebra.norm F (Quotient.out q.1).1 - 1 =
              (Quotient.out u.1).1⁻¹ *
                ((Algebra.norm F (Quotient.out (mulY q).1).1 - (Quotient.out u.1).1) -
                 (Algebra.norm F (Quotient.out (mulY q).1).1 -
                   (Quotient.out u.1).1 * Algebra.norm F (Quotient.out q.1).1)) := by
            field_simp [hu0]; ring
          rw [this]
          simpa using mul_mem_ballK huinv_mem (sub_mem hq' hN1)
        have hmk : QuotientAddGroup.mk (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0))
            (⟨Algebra.norm F (Quotient.out q.1).1, hnorm_mem0 _⟩ - ⟨1, by simp [mem_ballK_zero_iff]⟩) = 0 := by
          rw [QuotientAddGroup.eq_zero_iff]; exact hdiff
        rw [QuotientAddGroup.mk_sub, sub_eq_zero] at hmk
        exact hmk
    refine Finset.card_bij (fun q _ => mulYinv q) (fun q hq => ?_) (fun q₁ _ q₂ _ heq => ?_) (fun q hq => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact (hmap_fib (mulYinv q)).mpr (by rw [hright]; exact hq)
    · calc q₁ = mulY (mulYinv q₁) := (hright q₁).symm
        _ = mulY (mulYinv q₂) := by rw [heq]
        _ = q₂ := hright q₂
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨mulY q, ?_, hleft q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hmap_fib q).mp hq
  let u1 : UF := ⟨QuotientAddGroup.mk ⟨1, by simp [mem_ballK_zero_iff]⟩,
    (hval_mk_F _).mpr (map_one _)⟩
  let c_fib : ℕ := (Finset.univ.filter (fun q : UE => φ q = u1)).card
  have hcard_mul : Fintype.card UE = c_fib * Fintype.card UF := by
    have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset UE))
      (t := (Finset.univ : Finset UF)) (f := φ) (fun _ _ => Finset.mem_univ _)
    simp_rw [hfiber_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hpart
    rw [hpart, mul_comm]
  have hcard_UE : Fintype.card UE = (Nat.card 𝓀[E]) ^ n - (Nat.card 𝓀[E]) ^ (n - 1) :=
    ballK_units_card E n hn_pos
  have hcard_UF : Fintype.card UF = (Nat.card 𝓀[F]) ^ n - (Nat.card 𝓀[F]) ^ (n - 1) :=
    ballK_units_card F n hn_pos
  have hsum_push :
      ∑ q : QE, (if valInt E (Quotient.out q).1 = 1 then ψ (a * Algebra.norm F (Quotient.out q).1) else 0) =
      (c_fib : ℂ) * ∑ u : UF, ψ (a * (Quotient.out u.1).1) := by
    have h1 : ∑ q : QE, (if valInt E (Quotient.out q).1 = 1 then
          ψ (a * Algebra.norm F (Quotient.out q).1) else 0) =
        ∑ q : UE, ψ (a * (Quotient.out (φ q).1).1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      symm
      refine Finset.sum_bij (fun (q : UE) _ => q.1) (fun q _ => by simp [q.2])
        (fun _ _ _ _ h => Subtype.ext h) (fun q hq => ⟨⟨q, (Finset.mem_filter.mp hq).2⟩, Finset.mem_univ _, rfl⟩)
        (fun q _ => ?_)
      have hdiff : (Quotient.out (φ q).1).1 - Algebra.norm F (Quotient.out q.1).1 ∈ ballK F (n : ℤ) := by
        have hmk : QuotientAddGroup.mk (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0))
            (Quotient.out (φ q).1 - ⟨Algebra.norm F (Quotient.out q.1).1, hnorm_mem0 _⟩) = 0 := by
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
        rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
      have hprod : a * ((Quotient.out (φ q).1).1 - Algebra.norm F (Quotient.out q.1).1) ∈ 𝒪[F] := by
        rw [← mem_ballK_zero_iff]; simpa using mul_mem_ballK ha_ball hdiff
      have : a * (Quotient.out (φ q).1).1 =
          a * Algebra.norm F (Quotient.out q.1).1 +
          a * ((Quotient.out (φ q).1).1 - Algebra.norm F (Quotient.out q.1).1) := by ring
      rw [this, AddChar.map_add_eq_mul, hψ_triv _ hprod, mul_one]
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hconst : ∑ q ∈ Finset.univ.filter (fun q : UE => φ q = u),
          ψ (a * (Quotient.out (φ q).1).1) =
        ∑ _q ∈ Finset.univ.filter (fun q : UE => φ q = u), ψ (a * (Quotient.out u.1).1) :=
      Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card u]
  have hsum_UF : ∑ u : UF, ψ (a * (Quotient.out u.1).1) = if n = 1 then -1 else 0 := by
    let χF₀ : AddChar (ballK F 0) ℂ :=
      { toFun := fun x => ψ (a * x.1)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x₁ x₂ => by
          change ψ (a * (x₁.1 + x₂.1)) = _; rw [mul_add, AddChar.map_add_eq_mul] }
    let χF : AddChar QF ℂ := liftAddChar _ χF₀ (fun x hx => by
      change ψ (a * x.1) = 1
      exact hψ_triv _ ((mem_ballK_zero_iff _).mp (by simpa using mul_mem_ballK ha_ball hx)))
    have hχF_eq : ∀ q : QF, ψ (a * (Quotient.out q).1) = χF q := fun q => by
      conv_rhs => rw [← QuotientAddGroup.out_eq' q]
      rfl
    have htot0 : ∑ q : QF, ψ (a * (Quotient.out q).1) = 0 := by
      simp_rw [hχF_eq]
      rw [addChar_sum_orthog χF, if_neg]
      intro hall
      have h0 : a ∈ ballK F 0 := by
        have := (psi_triv_on_ballF_iff ψ hψ_triv hψ_nontriv 0 a).mp (fun u hu => by
          have h1 := hall (QuotientAddGroup.mk ⟨u, hu⟩)
          have h1' : ψ (a * u) = 1 := h1
          rwa [mul_comm])
        simpa using this
      rw [mem_ballK_iff, valInt_eq_coe_intLog ha, neg_zero] at h0
      have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
      have : intLog F a ≤ 0 := by
        rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le] at h0; exact h0
      omega
    have hsplit_sum : ∑ q : QF, ψ (a * (Quotient.out q).1) =
        (∑ u : UF, ψ (a * (Quotient.out u.1).1)) +
        ∑ q ∈ Finset.univ.filter (fun q : QF => (Quotient.out q).1 ∈ ballK F 1),
          ψ (a * (Quotient.out q).1) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset QF))
        (p := fun q : QF => (Quotient.out q).1 ∈ ballK F 1)
        (f := fun q => ψ (a * (Quotient.out q).1))).symm
      rw [h1, add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun (u : UF) _ => u.1) (fun u _ => ?_)
        (fun _ _ _ _ h => Subtype.ext h) (fun q hq => ?_) (fun _ _ => rfl)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h1'
        have hlt : valInt F (Quotient.out u.1).1 < 1 :=
          (mem_maximalIdeal_iff_valInt ⟨_, (mem_ballK_zero_iff _).mp (Quotient.out u.1).2⟩).mp
            ((mem_maximalIdeal_iff_ballK _).mpr h1')
        exact lt_irrefl 1 (u.2 ▸ hlt)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have h1' : valInt F (Quotient.out q).1 = 1 := by
          have hle : valInt F (Quotient.out q).1 ≤ 1 :=
            (valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp (Quotient.out q).2)
          refine le_antisymm hle (not_lt.mp fun hlt => hq ?_)
          exact (mem_maximalIdeal_iff_ballK ⟨_, (mem_ballK_zero_iff _).mp (Quotient.out q).2⟩).mp
            ((mem_maximalIdeal_iff_valInt _).mpr hlt)
        exact ⟨⟨q, h1'⟩, Finset.mem_univ _, rfl⟩
    let Q1 := ballK F 1 ⧸ (ballK F (n : ℤ)).addSubgroupOf (ballK F 1)
    have hfc1 := ballK_quot_finite_and_card F 1 (n - 1)
    have hd1 : (1 : ℤ) + ((n - 1 : ℕ) : ℤ) = (n : ℤ) := by omega
    rw [hd1] at hfc1
    have : Finite Q1 := hfc1.1
    haveI : Fintype Q1 := Fintype.ofFinite Q1
    let χ1₀ : AddChar (ballK F 1) ℂ :=
      { toFun := fun x => ψ (a * x.1)
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x₁ x₂ => by
          change ψ (a * (x₁.1 + x₂.1)) = _; rw [mul_add, AddChar.map_add_eq_mul] }
    let χ1 : AddChar Q1 ℂ := liftAddChar _ χ1₀ (fun x hx => by
      change ψ (a * x.1) = 1
      exact hψ_triv _ ((mem_ballK_zero_iff _).mp (by simpa using mul_mem_ballK ha_ball hx)))
    have hsum1 : ∑ q ∈ Finset.univ.filter (fun q : QF => (Quotient.out q).1 ∈ ballK F 1),
          ψ (a * (Quotient.out q).1) = ∑ q : Q1, χ1 q := by
      let emb : Q1 → QF := ballKQuotEmb (show (0 : ℤ) ≤ 1 by omega)
      have hinj : Function.Injective emb := ballKQuotEmb_injective (show (0 : ℤ) ≤ 1 by omega)
      symm
      refine Finset.sum_bij (fun (q : Q1) _ => emb q) (fun q _ => ?_)
        (fun _ _ _ _ h => hinj h) (fun q hq => ?_) (fun q _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        have hdiff : (Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1 ∈ ballK F (n : ℤ) := by
          have hmk : QuotientAddGroup.mk (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0))
              (Quotient.out (emb (QuotientAddGroup.mk x)) - ⟨x.1, ballK_anti (by omega) x.2⟩) = 0 := by
            rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq']
            exact sub_self _
          rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
        have : (Quotient.out (emb (QuotientAddGroup.mk x))).1 =
            x.1 + ((Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1) := by ring
        rw [this]; exact add_mem x.2 (ballK_anti (by omega) hdiff)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨QuotientAddGroup.mk ⟨(Quotient.out q).1, hq⟩, Finset.mem_univ _, ?_⟩
        exact QuotientAddGroup.out_eq' q
      · obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        change ψ (a * x.1) = ψ (a * (Quotient.out (emb (QuotientAddGroup.mk x))).1)
        have hdiff : (Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1 ∈ ballK F (n : ℤ) := by
          have hmk : QuotientAddGroup.mk (s := (ballK F (n : ℤ)).addSubgroupOf (ballK F 0))
              (Quotient.out (emb (QuotientAddGroup.mk x)) - ⟨x.1, ballK_anti (by omega) x.2⟩) = 0 := by
            rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq']
            exact sub_self _
          rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
        have htriv : ψ (a * ((Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1)) = 1 :=
          hψ_triv _ ((mem_ballK_zero_iff _).mp (by simpa using mul_mem_ballK ha_ball hdiff))
        have : a * (Quotient.out (emb (QuotientAddGroup.mk x))).1 =
            a * x.1 + a * ((Quotient.out (emb (QuotientAddGroup.mk x))).1 - x.1) := by ring
        rw [this, AddChar.map_add_eq_mul, htriv, mul_one]
    rw [hsum1, addChar_sum_orthog χ1] at hsplit_sum
    have hiff1 : (∀ q : Q1, χ1 q = 1) ↔ n = 1 := by
      constructor
      · intro hall
        have ha1 : a ∈ ballK F (-1) := (psi_triv_on_ballF_iff ψ hψ_triv hψ_nontriv 1 a).mp (fun u hu => by
          have h1 := hall (QuotientAddGroup.mk ⟨u, hu⟩)
          have h1' : ψ (a * u) = 1 := h1
          rwa [mul_comm])
        rw [mem_ballK_iff, valInt_eq_coe_intLog ha, neg_neg, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le] at ha1
        omega
      · intro hn1 q
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
        have ha1 : a ∈ ballK F (-1) := by simpa [hn1] using ha_ball
        exact hψ_triv _ ((mem_ballK_zero_iff _).mp (by simpa using mul_mem_ballK ha1 x.2))
    by_cases hn1 : n = 1
    · rw [if_pos (hiff1.mpr hn1)] at hsplit_sum
      have hQ1_1 : Fintype.card Q1 = 1 := by
        rw [← Nat.card_eq_fintype_card]; simpa [Q1, hn1] using hfc1.2
      rw [hQ1_1, Nat.cast_one, htot0] at hsplit_sum
      rw [if_pos hn1]
      linear_combination -hsplit_sum
    · rw [if_neg (fun h => hn1 (hiff1.mp h)), add_zero, htot0] at hsplit_sum
      rw [if_neg hn1]
      exact hsplit_sum.symm
  rw [hhaar]
  have hsum_cast :
      ∑ q : ballK E (-(0 : ℕ)) ⧸ (ballK E (n : ℤ)).addSubgroupOf (ballK E (-(0 : ℕ))),
        (if valInt E (Quotient.out q).1 = 1 then ψ (a * Algebra.norm F (Quotient.out q).1) else 0) =
      (c_fib : ℂ) * (if n = 1 then (-1 : ℂ) else 0) := by
    convert hsum_push.trans (by rw [hsum_UF]) using 1
    congr 1; ext q; simp
  rw [hsum_cast]
  by_cases hn1 : intLog F a = 1
  · have hn_one : n = 1 := by omega
    rw [if_pos hn1, if_pos hn_one]
    have hqF_gt : 1 < Nat.card 𝓀[F] := one_lt_card_residue F
    have hqE_eq : Nat.card 𝓀[E] = (Nat.card 𝓀[F]) ^ 2 := card_residue_E hdeg hunram
    have hcfib_eq : c_fib = Nat.card 𝓀[F] + 1 := by
      rw [hn_one, pow_one, Nat.sub_self, pow_zero] at hcard_UE hcard_UF
      rw [hqE_eq] at hcard_UE
      rw [hcard_UE, hcard_UF] at hcard_mul
      have hfac : (Nat.card 𝓀[F] + 1) * (Nat.card 𝓀[F] - 1) = (Nat.card 𝓀[F]) ^ 2 - 1 := by
        zify [show 1 ≤ Nat.card 𝓀[F] by omega, show 1 ≤ (Nat.card 𝓀[F]) ^ 2 by nlinarith]
        ring
      have hne0 : Nat.card 𝓀[F] - 1 ≠ 0 := by omega
      exact mul_right_cancel₀ hne0 (hcard_mul.symm.trans hfac.symm)
    rw [hn_one, pow_one, hcfib_eq, hqE_eq]
    have hqF0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hqF0]
  · have hn_ne : n ≠ 1 := by omega
    rw [if_neg hn1, if_neg hn_ne]
    simp

open Classical in
/-- The exact unramified quadratic Gauss sum:
`∫_{ballE (-R)} ψ(t * N(v)) dv = ω_{E/F}(t) * |t|_F⁻¹` for `R ≥ -intLog F t`. -/
lemma gauss_sum_eq (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    {t : F} (ht : t ≠ 0) (R : ℕ) (hR : -(R : ℤ) ≤ intLog F t) :
    haarIntegral E (fun v => if v ∈ ballK E (-(R : ℤ)) then ψ (t * Algebra.norm F v) else 0) =
      quadChar F E (Units.mk0 t ht) * ((absVal F t : ℝ) : ℂ)⁻¹ := by
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  -- Step 1: Shell-by-shell evaluation for `intLog F t ∈ {0, 1}`!
  have hbase : ∀ (s : F) (hs : s ≠ 0) (M : ℕ), intLog F s = 0 ∨ intLog F s = 1 →
      haarIntegral E (fun v => if v ∈ ballK E (-(M : ℤ)) then ψ (s * Algebra.norm F v) else 0) =
        if intLog F s = 0 then 1 else -((Nat.card 𝓀[F] : ℂ)⁻¹) := by
    intro s hs M hs01
    have hmem_ball_psi : ∀ (k : ℤ),
        (fun v : E => if v ∈ ballK E k then ψ (s * Algebra.norm F v) else 0) ∈ Schwartz E := by
      intro k
      rw [mem_schwartz_iff]
      let M' : ℕ := (-k).toNat
      let N' : ℕ := max (k.toNat) (M' + 2)
      refine ⟨M', N', fun y hy => if_neg (fun h => hy (ballK_anti (by omega) h)), fun y z hz => ?_⟩
      have hzk : z ∈ ballK E k := ballK_anti (m := k) (n := (N' : ℤ)) (by omega) hz
      have hiff : y + z ∈ ballK E k ↔ y ∈ ballK E k :=
        ⟨fun h => by
          have h1 : y = (y + z) - z := by ring
          rw [h1]; exact sub_mem h hzk,
         fun h => add_mem h hzk⟩
      by_cases hyk : y ∈ ballK E k
      · rw [if_pos (hiff.mpr hyk), if_pos hyk]
        have hyM : y ∈ ballK E (-(M' : ℤ)) := ballK_anti (by omega) hyk
        have hs_ball : s ∈ ballK F (-1) := by
          rw [mem_ballK_iff, valInt_eq_coe_intLog hs, neg_neg, WithZero.coe_le_coe,
            Multiplicative.ofAdd_le]
          omega
        have hdiff : Algebra.norm F (y + z) - Algebra.norm F y ∈ ballK F 1 := by
          rw [mem_ballK_iff, ← hunram, map_sub,
            (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 (y + z)).2,
            (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y).2, map_add]
          have hid : (y + z) * (σ y + σ z) - y * σ y = y * σ z + z * σ y + z * σ z := by ring
          rw [hid]
          have hσy : σ y ∈ ballK E (-(M' : ℤ)) := by
            rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hyM
          have hσz : σ z ∈ ballK E (N' : ℤ) := by
            rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hz
          have h1 : y * σ z ∈ ballK E 1 := ballK_anti (by omega) (mul_mem_ballK hyM hσz)
          have h2 : z * σ y ∈ ballK E 1 := ballK_anti (by omega) (mul_mem_ballK hz hσy)
          have h3 : z * σ z ∈ ballK E 1 := ballK_anti (by omega) (mul_mem_ballK hz hσz)
          exact add_mem (add_mem h1 h2) h3
        have hprod : s * (Algebra.norm F (y + z) - Algebra.norm F y) ∈ 𝒪[F] := by
          rw [← mem_ballK_zero_iff]; simpa using mul_mem_ballK hs_ball hdiff
        have : s * Algebra.norm F (y + z) =
            s * Algebra.norm F y + s * (Algebra.norm F (y + z) - Algebra.norm F y) := by ring
        rw [this, AddChar.map_add_eq_mul, hψ_triv _ hprod, mul_one]
      · rw [if_neg (fun h => hyk (hiff.mp h)), if_neg hyk]
    induction M with
    | zero =>
      simp only [Nat.cast_zero, neg_zero]
      rcases hs01 with hs0 | hs1
      · rw [if_pos hs0]
        have heq : (fun v : E => if v ∈ ballK E 0 then ψ (s * Algebra.norm F v) else 0) =
            (fun v : E => if v ∈ ballK E 0 then (1 : ℂ) else 0) := by
          ext v
          by_cases hv : v ∈ ballK E 0
          · rw [if_pos hv, if_pos hv]
            apply hψ_triv
            rw [← valInt_le_one_iff, map_mul, valInt_eq_coe_intLog hs, hs0]
            have hnv : valInt F (Algebra.norm F v) ≤ 1 := by
              rw [← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 v).2, map_mul,
                valInt_gal hdeg hunram σ hσ]
              exact mul_le_one' ((valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp hv))
                ((valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp hv))
            simpa using hnv
          · rw [if_neg hv, if_neg hv]
        rw [heq, haarIntegral_indicator_ballE 0]
        simp
      · rw [if_neg (by omega)]
        -- Split ballE 0 into ballE 1 and {valInt E v = 1}
        let f1 : Schwartz E := ⟨fun v => if v ∈ ballK E 1 then (1 : ℂ) else 0, by
          rw [mem_schwartz_iff]
          refine ⟨0, 1, fun y hy => if_neg (fun h => hy (ballK_anti (by omega) h)), fun y z hz => ?_⟩
          have hiff : y + z ∈ ballK E 1 ↔ y ∈ ballK E 1 :=
            ⟨fun h => by
              have hy : y = (y + z) - z := by ring
              rw [hy]; exact sub_mem h (by simpa using hz),
             fun h => add_mem h (by simpa using hz)⟩
          simp [hiff]⟩
        let fU : Schwartz E := ⟨fun v => if valInt E v = 1 then ψ (s * Algebra.norm F v) else 0, by
          have heq : (fun v : E => if valInt E v = 1 then ψ (s * Algebra.norm F v) else 0) =
              (fun v => (if v ∈ ballK E 0 then ψ (s * Algebra.norm F v) else 0) -
                (if v ∈ ballK E 1 then ψ (s * Algebra.norm F v) else 0)) := by
            ext v
            by_cases hv0 : v ∈ ballK E 0
            · by_cases hv1 : v ∈ ballK E 1
              · have hne1 : valInt E v ≠ 1 := ne_of_lt
                  ((mem_maximalIdeal_iff_valInt ⟨v, (mem_ballK_zero_iff _).mp hv0⟩).mp
                    ((mem_maximalIdeal_iff_ballK _).mpr hv1))
                simp [hv0, hv1, hne1]
              · have heq1 : valInt E v = 1 := by
                  have hle : valInt E v ≤ 1 := (valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp hv0)
                  exact le_antisymm hle (not_lt.mp fun hlt => hv1
                    ((mem_maximalIdeal_iff_ballK ⟨v, (mem_ballK_zero_iff _).mp hv0⟩).mp
                      ((mem_maximalIdeal_iff_valInt _).mpr hlt)))
                simp [hv0, hv1, heq1]
            · have hv1 : v ∉ ballK E 1 := fun h => hv0 (ballK_anti (by omega) h)
              have hne1 : valInt E v ≠ 1 := fun h => hv0 ((mem_ballK_zero_iff _).mpr ((valInt_le_one_iff _).mp h.le))
              simp [hv0, hv1, hne1]
          rw [heq]
          exact sub_mem (hmem_ball_psi 0) (hmem_ball_psi 1)⟩
        have hadd_eq : (fun v : E => if v ∈ ballK E 0 then ψ (s * Algebra.norm F v) else 0) =
            (fun v => f1.1 v + fU.1 v) := by
          ext v
          by_cases hv0 : v ∈ ballK E 0
          · by_cases hv1 : v ∈ ballK E 1
            · have hne1 : valInt E v ≠ 1 := ne_of_lt
                ((mem_maximalIdeal_iff_valInt ⟨v, (mem_ballK_zero_iff _).mp hv0⟩).mp
                  ((mem_maximalIdeal_iff_ballK _).mpr hv1))
              have hpsi1 : ψ (s * Algebra.norm F v) = 1 := by
                apply hψ_triv
                rw [← mem_ballK_zero_iff]
                have hs_b : s ∈ ballK F (-1) := by
                  rw [mem_ballK_iff, valInt_eq_coe_intLog hs, hs1, neg_neg]
                have hnv : Algebra.norm F v ∈ ballK F 2 := by
                  rw [mem_ballK_iff, ← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 v).2]
                  have hσv : σ v ∈ ballK E 1 := by
                    rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hv1
                  exact mul_mem_ballK hv1 hσv
                exact ballK_anti (by omega) (mul_mem_ballK hs_b hnv)
              simp [f1, fU, hv0, hv1, hne1, hpsi1]
            · have heq1 : valInt E v = 1 := by
                have hle : valInt E v ≤ 1 := (valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp hv0)
                exact le_antisymm hle (not_lt.mp fun hlt => hv1
                  ((mem_maximalIdeal_iff_ballK ⟨v, (mem_ballK_zero_iff _).mp hv0⟩).mp
                    ((mem_maximalIdeal_iff_valInt _).mpr hlt)))
              simp [f1, fU, hv0, hv1, heq1]
          · have hv1 : v ∉ ballK E 1 := fun h => hv0 (ballK_anti (by omega) h)
            have hne1 : valInt E v ≠ 1 := fun h => hv0 ((mem_ballK_zero_iff _).mpr ((valInt_le_one_iff _).mp h.le))
            simp [f1, fU, hv0, hv1, hne1]
        rw [hadd_eq, haarIntegral_add f1 fU]
        have hf1_val : haarIntegral E f1.1 = ((Nat.card 𝓀[F] : ℂ) ^ 2)⁻¹ := by
          change haarIntegral E (fun v => if v ∈ ballK E 1 then (1 : ℂ) else 0) = _
          rw [haarIntegral_indicator_ballE 1, card_residue_E hdeg hunram]
          simp [zpow_neg, zpow_one]
        have hfU_val := gauss_unit_shell_integral hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
          hs (by omega)
        rw [if_pos hs1] at hfU_val
        rw [hf1_val, hfU_val]
        ring
    | succ k ih =>
      -- Shell ballE (-(k+1)) \ ballE (-k) has integral 0 by scaling to unit shell!
      obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
      have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
      have hϖ_log : intLog F ϖ = -1 := by
        have := valInt_eq_coe_intLog hϖ0; rw [hϖ] at this
        exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
      have hϖE0 : algebraMap F E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hϖ0
      have hϖE_log : intLog E (algebraMap F E ϖ) = -1 := by
        have := valInt_eq_coe_intLog hϖE0; rw [hunram, hϖ] at this
        exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
      let a : F := s * ϖ ^ (-2 * ((k + 1 : ℕ) : ℤ))
      have ha0 : a ≠ 0 := mul_ne_zero hs (zpow_ne_zero _ hϖ0)
      have ha_log : intLog F a = intLog F s + 2 * ((k + 1 : ℕ) : ℤ) := by
        rw [intLog_mul hs (zpow_ne_zero _ hϖ0), intLog_zpow hϖ0, hϖ_log]
        ring
      have hshell_eq : ∀ v : E,
          (if valInt E v = 1 then ψ (a * Algebra.norm F v) else 0) =
          (if algebraMap F E (ϖ ^ (-((k + 1 : ℕ) : ℤ))) * v ∈ ballK E (-((k + 1 : ℕ) : ℤ)) then
            ψ (s * Algebra.norm F (algebraMap F E (ϖ ^ (-((k + 1 : ℕ) : ℤ))) * v)) else 0) -
          (if algebraMap F E (ϖ ^ (-((k + 1 : ℕ) : ℤ))) * v ∈ ballK E (-(k : ℤ)) then
            ψ (s * Algebra.norm F (algebraMap F E (ϖ ^ (-((k + 1 : ℕ) : ℤ))) * v)) else 0) := by
        intro v
        let c : E := algebraMap F E (ϖ ^ (-((k + 1 : ℕ) : ℤ)))
        have hc0 : c ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr (zpow_ne_zero _ hϖ0)
        have hc_log : intLog E c = (k + 1 : ℕ) := by
          simp only [c, map_zpow₀]
          rw [intLog_zpow hϖE0, hϖE_log]; ring
        have hN_c : Algebra.norm F c = ϖ ^ (-2 * ((k + 1 : ℕ) : ℤ)) := by
          apply (algebraMap F E).injective
          rw [(trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 c).2, σ.commutes]
          simp only [c, map_zpow₀, ← zpow_add₀ hϖE0]
          congr 1; ring
        have hN_cv : s * Algebra.norm F (c * v) = a * Algebra.norm F v := by
          rw [map_mul, hN_c, ← mul_assoc]
        have hiff1 : c * v ∈ ballK E (-((k + 1 : ℕ) : ℤ)) ↔ v ∈ ballK E 0 := by
          by_cases hv : v = 0
          · simp [hv]
          · simp only [mem_ballK_iff, valInt_eq_coe_intLog (mul_ne_zero hc0 hv),
              valInt_eq_coe_intLog hv, intLog_mul hc0 hv, hc_log, WithZero.coe_le_coe,
              Multiplicative.ofAdd_le]
            omega
        have hiff2 : c * v ∈ ballK E (-(k : ℤ)) ↔ v ∈ ballK E 1 := by
          by_cases hv : v = 0
          · simp [hv]
          · simp only [mem_ballK_iff, valInt_eq_coe_intLog (mul_ne_zero hc0 hv),
              valInt_eq_coe_intLog hv, intLog_mul hc0 hv, hc_log, WithZero.coe_le_coe,
              Multiplicative.ofAdd_le]
            omega
        change (if valInt E v = 1 then ψ (a * Algebra.norm F v) else 0) =
          (if c * v ∈ ballK E (-((k + 1 : ℕ) : ℤ)) then ψ (s * Algebra.norm F (c * v)) else 0) -
          (if c * v ∈ ballK E (-(k : ℤ)) then ψ (s * Algebra.norm F (c * v)) else 0)
        rw [hiff1, hiff2, hN_cv]
        by_cases hv0 : v ∈ ballK E 0
        · by_cases hv1 : v ∈ ballK E 1
          · have hne1 : valInt E v ≠ 1 := ne_of_lt
              ((mem_maximalIdeal_iff_valInt ⟨v, (mem_ballK_zero_iff _).mp hv0⟩).mp
                ((mem_maximalIdeal_iff_ballK _).mpr hv1))
            simp [hv0, hv1, hne1]
          · have heq1 : valInt E v = 1 := by
              have hle : valInt E v ≤ 1 := (valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp hv0)
              exact le_antisymm hle (not_lt.mp fun hlt => hv1
                ((mem_maximalIdeal_iff_ballK ⟨v, (mem_ballK_zero_iff _).mp hv0⟩).mp
                  ((mem_maximalIdeal_iff_valInt _).mpr hlt)))
            simp [hv0, hv1, heq1]
        · have hv1 : v ∉ ballK E 1 := fun h => hv0 (ballK_anti (by omega) h)
          have hne1 : valInt E v ≠ 1 := fun h => hv0 ((mem_ballK_zero_iff _).mpr ((valInt_le_one_iff _).mp h.le))
          simp [hv0, hv1, hne1]
      have hshell0 := gauss_unit_shell_integral hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
        ha0 (by omega)
      rw [if_neg (by omega)] at hshell0
      let c : E := algebraMap F E (ϖ ^ (-((k + 1 : ℕ) : ℤ)))
      have hc0 : c ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr (zpow_ne_zero _ hϖ0)
      let g1 : Schwartz E := ⟨_, hmem_ball_psi (-((k + 1 : ℕ) : ℤ))⟩
      let g2 : Schwartz E := ⟨_, hmem_ball_psi (-(k : ℤ))⟩
      have hsub_mem : (fun v => g1.1 (c * v) - g2.1 (c * v)) =
          (fun v => (g1 - g2).1 (c * v)) := by ext v; rfl
      have hscale := haarIntegral_mul_scale (g1 - g2) hc0
      have hfun_eq : (fun v => if valInt E v = 1 then ψ (a * Algebra.norm F v) else 0) =
          (fun v => (g1 - g2).1 (c * v)) := by ext v; exact hshell_eq v
      rw [hfun_eq, hscale] at hshell0
      have hne_abs : ((absVal E c : ℝ) : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (absVal_pos hc0)))
      have hdiff0 : haarIntegral E (g1 - g2).1 = 0 := (mul_eq_zero.mp hshell0).resolve_left hne_abs
      have hadd := haarIntegral_add (g1 - g2) g2
      have hsimp : (fun z => (g1 - g2).1 z + g2.1 z) = g1.1 := by ext z; simp [g1, g2]
      rw [hsimp, hdiff0, zero_add] at hadd
      exact hadd.trans ih
  -- Step 2: General t ∈ Fˣ by scaling v ↦ ϖ^m * v and u ∈ 𝒪[F]ˣ = N(𝒪[E]ˣ)!
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hϖ_log : intLog F ϖ = -1 := by
    have := valInt_eq_coe_intLog hϖ0; rw [hϖ] at this
    exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
  have hϖE0 : algebraMap F E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hϖ0
  have hϖE_log : intLog E (algebraMap F E ϖ) = -1 := by
    have := valInt_eq_coe_intLog hϖE0; rw [hunram, hϖ] at this
    exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
  let m : ℤ := (intLog F t) / 2
  let r : ℤ := (intLog F t) % 2
  have hmr : 2 * m + r = intLog F t := by
    have := Int.emod_add_mul_ediv (intLog F t) 2
    omega
  have hr01 : r = 0 ∨ r = 1 := by
    have h0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
    have h2 : r < 2 := Int.emod_lt_of_pos _ (by norm_num)
    omega
  let c : E := algebraMap F E (ϖ ^ m)
  have hc0 : c ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr (zpow_ne_zero m hϖ0)
  have hc_log : intLog E c = -m := by
    simp only [c, map_zpow₀]; rw [intLog_zpow hϖE0, hϖE_log]; ring
  let s : F := t * ϖ ^ (2 * m)
  have hs0 : s ≠ 0 := mul_ne_zero ht (zpow_ne_zero _ hϖ0)
  have hs_log : intLog F s = r := by
    rw [intLog_mul ht (zpow_ne_zero _ hϖ0), intLog_zpow hϖ0, hϖ_log]
    omega
  have hRM : 0 ≤ (R : ℤ) + m := by omega
  let M : ℕ := ((R : ℤ) + m).toNat
  have hM_eq : (M : ℤ) = (R : ℤ) + m := by omega
  have hmem_t : (fun v : E => if v ∈ ballK E (-(R : ℤ)) then ψ (t * Algebra.norm F v) else 0) ∈ Schwartz E := by
    rw [mem_schwartz_iff]
    let N' : ℕ := R + (intLog F t).natAbs + 2
    refine ⟨R, N', fun y hy => if_neg hy, fun y z hz => ?_⟩
    have hzR : z ∈ ballK E (-(R : ℤ)) := ballK_anti (by omega) hz
    have hiff : y + z ∈ ballK E (-(R : ℤ)) ↔ y ∈ ballK E (-(R : ℤ)) :=
      ⟨fun h => by
        have h1 : y = (y + z) - z := by ring
        rw [h1]; exact sub_mem h hzR,
       fun h => add_mem h hzR⟩
    by_cases hy : y ∈ ballK E (-(R : ℤ))
    · rw [if_pos (hiff.mpr hy), if_pos hy]
      have ht_ball : t ∈ ballK F (-((intLog F t).natAbs : ℤ)) := by
        rw [mem_ballK_iff, valInt_eq_coe_intLog ht, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
        omega
      have hdiff : Algebra.norm F (y + z) - Algebra.norm F y ∈ ballK F ((intLog F t).natAbs : ℤ) := by
        rw [mem_ballK_iff, ← hunram, map_sub,
          (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 (y + z)).2,
          (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y).2, map_add]
        have hid : (y + z) * (σ y + σ z) - y * σ y = y * σ z + z * σ y + z * σ z := by ring
        rw [hid]
        have hσy : σ y ∈ ballK E (-(R : ℤ)) := by
          rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hy
        have hσz : σ z ∈ ballK E (N' : ℤ) := by
          rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hz
        exact add_mem (add_mem (ballK_anti (by omega) (mul_mem_ballK hy hσz))
          (ballK_anti (by omega) (mul_mem_ballK hz hσy)))
          (ballK_anti (by omega) (mul_mem_ballK hz hσz))
      have hprod : t * (Algebra.norm F (y + z) - Algebra.norm F y) ∈ 𝒪[F] := by
        rw [← mem_ballK_zero_iff]; simpa using mul_mem_ballK ht_ball hdiff
      have : t * Algebra.norm F (y + z) =
          t * Algebra.norm F y + t * (Algebra.norm F (y + z) - Algebra.norm F y) := by ring
      rw [this, AddChar.map_add_eq_mul, hψ_triv _ hprod, mul_one]
    · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy]
  have hscale := haarIntegral_mul_scale ⟨_, hmem_t⟩ hc0
  have hfun_scale : (fun v : E => if c * v ∈ ballK E (-(R : ℤ)) then ψ (t * Algebra.norm F (c * v)) else 0) =
      (fun v : E => if v ∈ ballK E (-(M : ℤ)) then ψ (s * Algebra.norm F v) else 0) := by
    ext v
    have hiff : c * v ∈ ballK E (-(R : ℤ)) ↔ v ∈ ballK E (-(M : ℤ)) := by
      by_cases hv : v = 0
      · simp [hv]
      · simp only [mem_ballK_iff, valInt_eq_coe_intLog (mul_ne_zero hc0 hv),
          valInt_eq_coe_intLog hv, intLog_mul hc0 hv, hc_log, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le]
        omega
    have hNc : Algebra.norm F c = ϖ ^ (2 * m) := by
      apply (algebraMap F E).injective
      rw [(trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 c).2, σ.commutes]
      simp only [c, map_zpow₀, ← zpow_add₀ hϖE0]
      congr 1; ring
    rw [hiff, (Algebra.norm F).map_mul, hNc, ← mul_assoc]
  have hbase_s := hbase s hs0 M (hs_log ▸ hr01)
  change haarIntegral E (fun v => if c * v ∈ ballK E (-(R : ℤ)) then
      ψ (t * Algebra.norm F (c * v)) else 0) = _ at hscale
  rw [hfun_scale, hbase_s] at hscale
  have habs_c : ((absVal E c : ℝ) : ℂ) = ((Nat.card 𝓀[F] : ℂ) ^ (-2 * m)) := by
    rw [absVal_eq_zpow hc0, hc_log, card_residue_E hdeg hunram]
    push_cast
    rw [← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring
  have habs_c0 : ((absVal E c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (absVal_pos hc0))
  have hI_eq : haarIntegral E (fun v => if v ∈ ballK E (-(R : ℤ)) then ψ (t * Algebra.norm F v) else 0) =
      ((absVal E c : ℝ) : ℂ) * (if intLog F s = 0 then 1 else -((Nat.card 𝓀[F] : ℂ)⁻¹)) := by
    calc haarIntegral E (fun v => if v ∈ ballK E (-(R : ℤ)) then ψ (t * Algebra.norm F v) else 0)
        = ((absVal E c : ℝ) : ℂ) * (((absVal E c : ℝ) : ℂ)⁻¹ *
            haarIntegral E (fun v => if v ∈ ballK E (-(R : ℤ)) then ψ (t * Algebra.norm F v) else 0)) := by
          rw [← mul_assoc, mul_inv_cancel₀ habs_c0, one_mul]
      _ = ((absVal E c : ℝ) : ℂ) * (if intLog F s = 0 then 1 else -((Nat.card 𝓀[F] : ℂ)⁻¹)) := by
          rw [← hscale]
  rw [hI_eq, habs_c, quadChar_eq_neg_one_zpow hdeg hunram σ hσ δ hδ_skew hδ_unit, absVal_eq_zpow ht]
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_card_residue F)))
  have hcast : (((Nat.card 𝓀[F] : ℝ) ^ intLog F t : ℝ) : ℂ) = (Nat.card 𝓀[F] : ℂ) ^ intLog F t := by
    rw [Complex.ofReal_zpow, Complex.ofReal_natCast]
  change _ = (-1 : ℂ) ^ intLog F t * ((((Nat.card 𝓀[F] : ℝ) ^ intLog F t : ℝ) : ℂ))⁻¹
  rw [hcast, ← zpow_neg]
  rcases hr01 with hr0 | hr1
  · have hs0' : intLog F s = 0 := by omega
    have ht_ev : intLog F t = 2 * m := by omega
    rw [if_pos hs0', mul_one, ht_ev, (show Even (2 * m) from ⟨m, by omega⟩).neg_one_zpow (α := ℂ),
      one_mul]
    congr 1; ring
  · have hs1' : intLog F s = 1 := by omega
    have ht_odd : intLog F t = 2 * m + 1 := by omega
    rw [if_neg (by omega), ht_odd, (show Odd (2 * m + 1) from ⟨m, by omega⟩).neg_one_zpow (α := ℂ)]
    rw [mul_neg, neg_one_mul, ← zpow_neg_one, ← zpow_add₀ hq0]
    congr 2; ring

end HaarAndFourier

section BruhatAndWeilRep

variable {F E : Type}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

lemma u2_ext {σ : E ≃ₐ[F] E} {g₁ g₂ : U2 σ}
    (h : ∀ i j : Fin 2, g₁.1.1 i j = g₂.1.1 i j) : g₁ = g₂ := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact h i j

/-- Explicit entries of `g⁻¹` for `g ∈ U2 σ`: `g⁻¹ = J * σ(g)ᵀ * J`. -/
lemma u2_inv_entries {σ : E ≃ₐ[F] E} (g : U2 σ) :
    g⁻¹.1.1 0 0 = σ (g.1.1 1 1) ∧
    g⁻¹.1.1 0 1 = σ (g.1.1 0 1) ∧
    g⁻¹.1.1 1 0 = σ (g.1.1 1 0) ∧
    g⁻¹.1.1 1 1 = σ (g.1.1 0 0) := by
  have he00 := g.2 ![1, 0] ![1, 0]
  have he11 := g.2 ![0, 1] ![0, 1]
  have he01 := g.2 ![1, 0] ![0, 1]
  have he10 := g.2 ![0, 1] ![1, 0]
  simp only [hermForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add, map_one, map_zero] at he00 he11 he01 he10
  let A' : Matrix (Fin 2) (Fin 2) E :=
    Matrix.of ![![σ (g.1.1 1 1), σ (g.1.1 0 1)], ![σ (g.1.1 1 0), σ (g.1.1 0 0)]]
  have hmul : A' * g.1.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [A', Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue,
        Fin.reduceEq, ite_true, ite_false]
      first | linear_combination he01
            | linear_combination he11
            | linear_combination he00
            | linear_combination he10
  have hinv_eq : g⁻¹.1.1 = A' := by
    have h1 : g.1.1 * g⁻¹.1.1 = 1 := by
      have h : (g * g⁻¹).1.1 = (1 : Matrix (Fin 2) (Fin 2) E) := by simp
      exact h
    calc g⁻¹.1.1 = 1 * g⁻¹.1.1 := (Matrix.one_mul _).symm
      _ = (A' * g.1.1) * g⁻¹.1.1 := by rw [hmul]
      _ = A' * (g.1.1 * g⁻¹.1.1) := Matrix.mul_assoc _ _ _
      _ = A' * 1 := by rw [h1]
      _ = A' := Matrix.mul_one _
  rw [hinv_eq]
  simp [A']

/-- Column and row hermitian identities for `g ∈ U2 σ`. -/
lemma u2_entry_eqs {σ : E ≃ₐ[F] E} (g : U2 σ) :
    (g.1.1 0 0 * σ (g.1.1 1 0) + g.1.1 1 0 * σ (g.1.1 0 0) = 0) ∧
    (g.1.1 0 1 * σ (g.1.1 1 1) + g.1.1 1 1 * σ (g.1.1 0 1) = 0) ∧
    (g.1.1 0 0 * σ (g.1.1 1 1) + g.1.1 1 0 * σ (g.1.1 0 1) = 1) ∧
    (g.1.1 0 0 * σ (g.1.1 1 1) + g.1.1 0 1 * σ (g.1.1 1 0) = 1) ∧
    (g.1.1 0 0 * σ (g.1.1 0 1) + g.1.1 0 1 * σ (g.1.1 0 0) = 0) ∧
    (g.1.1 1 0 * σ (g.1.1 1 1) + g.1.1 1 1 * σ (g.1.1 1 0) = 0) ∧
    (g.1.1 1 0 * σ (g.1.1 0 1) + g.1.1 1 1 * σ (g.1.1 0 0) = 1) := by
  have hi := u2_inv_entries g
  have hL : g⁻¹.1.1 * g.1.1 = 1 := by
    have h : (g⁻¹ * g).1.1 = (1 : Matrix (Fin 2) (Fin 2) E) := by simp
    exact h
  have hR : g.1.1 * g⁻¹.1.1 = 1 := by
    have h : (g * g⁻¹).1.1 = (1 : Matrix (Fin 2) (Fin 2) E) := by simp
    exact h
  have hL00 := congrFun (congrFun hL 0) 0
  have hL01 := congrFun (congrFun hL 0) 1
  have hL10 := congrFun (congrFun hL 1) 0
  have hR00 := congrFun (congrFun hR 0) 0
  have hR01 := congrFun (congrFun hR 0) 1
  have hR10 := congrFun (congrFun hR 1) 0
  have hR11 := congrFun (congrFun hR 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hi.1, hi.2.1, hi.2.2.1,
    hi.2.2.2, Fin.isValue, Fin.reduceEq, ite_true, ite_false] at hL00 hL01 hL10 hR00 hR01 hR10 hR11
  refine ⟨?_, ?_, ?_, hR00, hR01, hR10, hR11⟩
  · linear_combination hL10
  · linear_combination hL01
  · linear_combination hL00

lemma u2_bruhat_cell0_aux (hdeg : Module.finrank F E = 2) {σ : E ≃ₐ[F] E}
    (g : U2 σ) (hc : g.1.1 1 0 = 0) :
    g.1.1 0 0 ≠ 0 ∧
    (g.1.1 0 0)⁻¹ * g.1.1 0 1 + σ ((g.1.1 0 0)⁻¹ * g.1.1 0 1) = 0 ∧
    g.1.1 1 1 = (σ (g.1.1 0 0))⁻¹ := by
  have he := u2_entry_eqs g
  have hσ2 : ∀ x, σ (σ x) = x := gal_invol hdeg σ
  have h1 : g.1.1 0 0 * σ (g.1.1 1 1) = 1 := by simpa [hc] using he.2.2.1
  have ha0 : g.1.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hσa0 : σ (g.1.1 0 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha0
  have hd : g.1.1 1 1 = (σ (g.1.1 0 0))⁻¹ := by
    have h1' : σ (g.1.1 0 0) * g.1.1 1 1 = 1 := by
      have := congrArg σ h1
      simpa [map_mul, hσ2] using this
    exact eq_inv_of_mul_eq_one_right h1'
  have hskew : (g.1.1 0 0)⁻¹ * g.1.1 0 1 + σ ((g.1.1 0 0)⁻¹ * g.1.1 0 1) = 0 := by
    rw [map_mul, map_inv₀]
    field_simp [ha0, hσa0]
    linear_combination he.2.2.2.2.1
  exact ⟨ha0, hskew, hd⟩

lemma u2_bruhat_cell0 (hdeg : Module.finrank F E = 2) {σ : E ≃ₐ[F] E}
    (g : U2 σ) (hc : g.1.1 1 0 = 0) :
    g = torusElem σ hdeg (Units.mk0 (g.1.1 0 0) (u2_bruhat_cell0_aux hdeg g hc).1) *
      unipElem σ ((g.1.1 0 0)⁻¹ * g.1.1 0 1) (u2_bruhat_cell0_aux hdeg g hc).2.1 := by
  have haux := u2_bruhat_cell0_aux hdeg g hc
  apply u2_ext
  intro i j
  change g.1.1 i j = ((torusElem σ hdeg _).1.1 * (unipElem σ _ _).1.1) i j
  fin_cases i <;> fin_cases j
  · simp only [torusElem, unipElem, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_mk0, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  · simp only [torusElem, unipElem, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_mk0, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [haux.1]
  · simp only [torusElem, unipElem, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_mk0, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    exact hc
  · simp only [torusElem, unipElem, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_mk0, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    exact haux.2.2

lemma u2_bruhat_cell1_aux {σ : E ≃ₐ[F] E} (g : U2 σ) (hc : g.1.1 1 0 ≠ 0) :
    g.1.1 0 0 * (g.1.1 1 0)⁻¹ + σ (g.1.1 0 0 * (g.1.1 1 0)⁻¹) = 0 ∧
    (g.1.1 1 0)⁻¹ * g.1.1 1 1 + σ ((g.1.1 1 0)⁻¹ * g.1.1 1 1) = 0 ∧
    (σ (g.1.1 1 0))⁻¹ ≠ 0 ∧
    g.1.1 0 1 = (σ (g.1.1 1 0))⁻¹ + g.1.1 0 0 * (g.1.1 1 0)⁻¹ * g.1.1 1 1 := by
  have he := u2_entry_eqs g
  have hσc0 : σ (g.1.1 1 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hc
  have hx : g.1.1 0 0 * (g.1.1 1 0)⁻¹ + σ (g.1.1 0 0 * (g.1.1 1 0)⁻¹) = 0 := by
    rw [map_mul, map_inv₀]
    field_simp [hc, hσc0]
    linear_combination he.1
  have hy : (g.1.1 1 0)⁻¹ * g.1.1 1 1 + σ ((g.1.1 1 0)⁻¹ * g.1.1 1 1) = 0 := by
    rw [map_mul, map_inv₀]
    field_simp [hc, hσc0]
    linear_combination he.2.2.2.2.2.1
  have hb : g.1.1 0 1 = (σ (g.1.1 1 0))⁻¹ + g.1.1 0 0 * (g.1.1 1 0)⁻¹ * g.1.1 1 1 := by
    field_simp [hc, hσc0]
    linear_combination g.1.1 1 0 * he.2.2.2.1 - g.1.1 0 0 * he.2.2.2.2.2.1
  exact ⟨hx, hy, inv_ne_zero hσc0, hb⟩

lemma u2_bruhat_cell1 (hdeg : Module.finrank F E = 2) {σ : E ≃ₐ[F] E}
    (g : U2 σ) (hc : g.1.1 1 0 ≠ 0) :
    g = unipElem σ (g.1.1 0 0 * (g.1.1 1 0)⁻¹) (u2_bruhat_cell1_aux g hc).1 *
      torusElem σ hdeg (Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1) *
      weylElem σ *
      unipElem σ ((g.1.1 1 0)⁻¹ * g.1.1 1 1) (u2_bruhat_cell1_aux g hc).2.1 := by
  have haux := u2_bruhat_cell1_aux g hc
  have hσ2 : ∀ x, σ (σ x) = x := gal_invol hdeg σ
  apply u2_ext
  intro i j
  change g.1.1 i j =
    ((((unipElem σ _ _).1.1 * (torusElem σ hdeg _).1.1) * (weylElem σ).1.1) *
      (unipElem σ _ _).1.1) i j
  fin_cases i <;> fin_cases j
  · simp only [torusElem, unipElem, weylElem, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_mk0, map_inv₀, hσ2, inv_inv, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hc]
  · simp only [torusElem, unipElem, weylElem, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_mk0, map_inv₀, hσ2, inv_inv, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    rw [haux.2.2.2]; field_simp [hc, (map_ne_zero_iff σ σ.injective).mpr hc]; ring
  · simp only [torusElem, unipElem, weylElem, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_mk0, map_inv₀, hσ2, inv_inv, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  · simp only [torusElem, unipElem, weylElem, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Units.val_mk0, map_inv₀, hσ2, inv_inv, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hc]

/-- Skew-symmetric trace identities: for `b + σ b = 0`, `t = 2⁻¹ Tr(δ b)` lifts to `δ b`. -/
lemma skew_trace_eq (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    {b : E} (hb : b + σ b = 0) :
    algebraMap F E ((2 : F)⁻¹ * Algebra.trace F E (δ * b)) = δ * b ∧
    (∀ y : E, (2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y)) =
      ((2 : F)⁻¹ * Algebra.trace F E (δ * b)) * Algebra.norm F y) ∧
    (b ≠ 0 → (2 : F)⁻¹ * Algebra.trace F E (δ * b) ≠ 0 ∧
      intLog F ((2 : F)⁻¹ * Algebra.trace F E (δ * b)) = intLog E b) := by
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  have hσδ : σ δ = -δ := eq_neg_of_add_eq_zero_right (add_comm δ (σ δ) ▸ hδ_skew)
  have hσb : σ b = -b := eq_neg_of_add_eq_zero_right (add_comm b (σ b) ▸ hb)
  have hσ2 : ∀ x, σ (σ x) = x := gal_invol hdeg σ
  have h2E : (2 : E) ≠ 0 := two_ne_zero
  have h1 : algebraMap F E ((2 : F)⁻¹ * Algebra.trace F E (δ * b)) = δ * b := by
    rw [map_mul, map_inv₀, map_ofNat, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).1,
      map_mul, hσδ, hσb, neg_mul_neg]
    field_simp [h2E]; ring
  have h2 : ∀ y : E, (2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y)) =
      ((2 : F)⁻¹ * Algebra.trace F E (δ * b)) * Algebra.norm F y := by
    intro y
    apply (algebraMap F E).injective
    have hL : algebraMap F E ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) =
        δ * b * (y * σ y) := by
      rw [map_mul, map_inv₀, map_ofNat, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).1,
        map_mul, map_mul, map_mul, hσδ, hσb, hσ2, neg_mul_neg]
      field_simp [h2E]; ring
    have hR : algebraMap F E (((2 : F)⁻¹ * Algebra.trace F E (δ * b)) * Algebra.norm F y) =
        δ * b * (y * σ y) := by
      rw [map_mul, h1, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y).2]
    exact hL.trans hR.symm
  refine ⟨h1, h2, fun hb0 => ?_⟩
  have hδb0 : δ * b ≠ 0 := mul_ne_zero hδ0 hb0
  have ht0 : (2 : F)⁻¹ * Algebra.trace F E (δ * b) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1; exact hδb0 h1.symm
  refine ⟨ht0, ?_⟩
  have hv : valInt F ((2 : F)⁻¹ * Algebra.trace F E (δ * b)) = valInt E (δ * b) := by
    rw [← hunram, h1]
  rw [valInt_eq_coe_intLog ht0, (valInt E).map_mul, hδ_unit, one_mul, valInt_eq_coe_intLog hb0] at hv
  exact Multiplicative.ofAdd.injective (WithZero.coe_injective hv)

/-- Torus operator `T_op a` on `Schwartz E`. -/
noncomputable def T_op (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (γ : Eˣ →* ℂ) (a : Eˣ) : Schwartz E →ₗ[ℂ] Schwartz E where
  toFun f :=
    ⟨fun y => γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * f.1 (σ (a : E) * y), by
      obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
      rw [mem_schwartz_iff]
      let k : ℕ := (intLog E (a : E)).natAbs
      have ha0 : (a : E) ≠ 0 := a.ne_zero
      have hσa0 : σ (a : E) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha0
      have hσa_log : intLog E (σ (a : E)) = intLog E (a : E) := by
        have hv : valInt E (σ (a : E)) = valInt E (a : E) := valInt_gal hdeg hunram σ hσ (a : E)
        rw [valInt_eq_coe_intLog hσa0, valInt_eq_coe_intLog ha0] at hv
        exact Multiplicative.ofAdd.injective (WithZero.coe_injective hv)
      refine ⟨M + k, N + k, fun y hy => ?_, fun y z hz => ?_⟩
      · have hy' : σ (a : E) * y ∉ ballK E (-(M : ℤ)) := by
          intro hmem
          apply hy
          by_cases hy0 : y = 0
          · simp [hy0]
          · rw [mem_ballK_iff, valInt_eq_coe_intLog (mul_ne_zero hσa0 hy0), intLog_mul hσa0 hy0,
              hσa_log, WithZero.coe_le_coe, Multiplicative.ofAdd_le] at hmem
            rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
            omega
        rw [hs _ hy', mul_zero]
      · have hσaz : σ (a : E) * z ∈ ballK E (N : ℤ) := by
          by_cases hz0 : z = 0
          · simp [hz0]
          · rw [mem_ballK_iff, valInt_eq_coe_intLog hz0, WithZero.coe_le_coe,
              Multiplicative.ofAdd_le] at hz
            rw [mem_ballK_iff, valInt_eq_coe_intLog (mul_ne_zero hσa0 hz0), intLog_mul hσa0 hz0,
              hσa_log, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
            omega
        rw [mul_add, hi _ _ hσaz]⟩
  map_add' f g := by
    apply Subtype.ext; ext y
    change γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * (f.1 (σ (a : E) * y) + g.1 (σ (a : E) * y)) =
      γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * f.1 (σ (a : E) * y) +
      γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * g.1 (σ (a : E) * y)
    ring
  map_smul' c f := by
    apply Subtype.ext; ext y
    change γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * (c * f.1 (σ (a : E) * y)) =
      c * (γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * f.1 (σ (a : E) * y))
    ring

lemma T_op_one (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (γ : Eˣ →* ℂ) :
    T_op hdeg hunram σ hσ γ 1 = LinearMap.id := by
  ext f y
  change γ 1 * ((Real.sqrt (absVal E (1 : E)) : ℝ) : ℂ) * f.1 (σ 1 * y) = f.1 y
  simp [absVal_one]

lemma T_op_mul (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (γ : Eˣ →* ℂ) (a b : Eˣ) :
    T_op hdeg hunram σ hσ γ (a * b) =
      (T_op hdeg hunram σ hσ γ a).comp (T_op hdeg hunram σ hσ γ b) := by
  ext f y
  change γ (a * b) * ((Real.sqrt (absVal E ((a : E) * (b : E))) : ℝ) : ℂ) *
      f.1 (σ ((a : E) * (b : E)) * y) =
    γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) *
      (γ b * ((Real.sqrt (absVal E (b : E)) : ℝ) : ℂ) * f.1 (σ (b : E) * (σ (a : E) * y)))
  have habs_a : 0 ≤ absVal E (a : E) := le_of_lt (absVal_pos a.ne_zero)
  rw [map_mul, absVal_mul, Real.sqrt_mul habs_a, Complex.ofReal_mul, map_mul]
  have hmul : σ (a : E) * σ (b : E) * y = σ (b : E) * (σ (a : E) * y) := by ring
  rw [hmul]
  ring

/-- Unipotent operator `N_op b hb` on `Schwartz E`. -/
noncomputable def N_op (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (b : E) (hb : b + σ b = 0) : Schwartz E →ₗ[ℂ] Schwartz E where
  toFun f :=
    ⟨fun y => ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) * f.1 y, by
      classical
      obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
      rw [mem_schwartz_iff]
      have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
      have hst := skew_trace_eq hdeg hunram σ hσ δ hδ_skew hδ_unit hb
      let t : F := (2 : F)⁻¹ * Algebra.trace F E (δ * b)
      let k : ℕ := if t = 0 then 0 else (intLog F t).natAbs
      let N' : ℕ := max N (M + k + 2)
      refine ⟨M, N', fun y hy => by rw [hs y hy, mul_zero], fun y z hz => ?_⟩
      have hzN : z ∈ ballK E (N : ℤ) := ballK_anti (by omega) hz
      rw [hi y z hzN]
      by_cases hy : y ∈ ballK E (-(M : ℤ))
      · rw [hst.2.1 (y + z), hst.2.1 y]
        have ht_ball : t ∈ ballK F (-(k : ℤ)) := by
          by_cases ht0 : t = 0
          · simp [ht0]
          · rw [mem_ballK_iff, valInt_eq_coe_intLog ht0, WithZero.coe_le_coe,
              Multiplicative.ofAdd_le]
            simp only [k, ht0, ite_false]; omega
        have hdiff : Algebra.norm F (y + z) - Algebra.norm F y ∈ ballK F (k : ℤ) := by
          rw [mem_ballK_iff, ← hunram, map_sub,
            (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 (y + z)).2,
            (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y).2, map_add]
          have hid : (y + z) * (σ y + σ z) - y * σ y = y * σ z + z * σ y + z * σ z := by ring
          rw [hid]
          have hσy : σ y ∈ ballK E (-(M : ℤ)) := by
            rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hy
          have hσz : σ z ∈ ballK E (N' : ℤ) := by
            rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hz
          exact add_mem (add_mem (ballK_anti (by omega) (mul_mem_ballK hy hσz))
            (ballK_anti (by omega) (mul_mem_ballK hz hσy)))
            (ballK_anti (by omega) (mul_mem_ballK hz hσz))
        have hprod : t * (Algebra.norm F (y + z) - Algebra.norm F y) ∈ 𝒪[F] := by
          rw [← mem_ballK_zero_iff]; simpa using mul_mem_ballK ht_ball hdiff
        have hsum : t * Algebra.norm F (y + z) =
            t * Algebra.norm F y + t * (Algebra.norm F (y + z) - Algebra.norm F y) := by ring
        rw [hsum, AddChar.map_add_eq_mul, hψ_triv _ hprod, mul_one]
      · rw [hs y hy, mul_zero, mul_zero]⟩
  map_add' f g := by
    apply Subtype.ext; ext y
    change ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) * (f.1 y + g.1 y) =
      ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) * f.1 y +
      ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) * g.1 y
    ring
  map_smul' c f := by
    apply Subtype.ext; ext y
    change ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) * (c * f.1 y) =
      c * (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) * f.1 y)
    ring

lemma N_op_zero (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (h0 : (0 : E) + σ 0 = 0) :
    N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit 0 h0 = LinearMap.id := by
  ext f y
  change ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * 0 * (y * σ y))) * f.1 y = f.1 y
  simp

lemma N_op_add (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (b₁ b₂ : E) (hb₁ : b₁ + σ b₁ = 0) (hb₂ : b₂ + σ b₂ = 0) (hb12 : (b₁ + b₂) + σ (b₁ + b₂) = 0) :
    N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit (b₁ + b₂) hb12 =
      (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b₁ hb₁).comp
        (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b₂ hb₂) := by
  ext f y
  change ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * (b₁ + b₂) * (y * σ y))) * f.1 y =
    ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b₁ * (y * σ y))) *
      (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b₂ * (y * σ y))) * f.1 y)
  have h1 : δ * (b₁ + b₂) * (y * σ y) = δ * b₁ * (y * σ y) + δ * b₂ * (y * σ y) := by ring
  rw [h1, map_add, mul_add, AddChar.map_add_eq_mul, mul_assoc]

lemma N_op_congr (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    {b₁ b₂ : E} (h : b₁ = b₂) (hb₁ : b₁ + σ b₁ = 0) (hb₂ : b₂ + σ b₂ = 0) :
    N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b₁ hb₁ =
      N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b₂ hb₂ := by
  subst h; rfl

lemma T_op_N_op (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ) (a : Eˣ) (b : E) (hb : b + σ b = 0)
    (hab : ((a : E) * σ (a : E) * b) + σ ((a : E) * σ (a : E) * b) = 0) :
    (T_op hdeg hunram σ hσ γ a).comp (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b hb) =
    (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit ((a : E) * σ (a : E) * b) hab).comp
      (T_op hdeg hunram σ hσ γ a) := by
  have hσ2 : ∀ x, σ (σ x) = x := gal_invol hdeg σ
  ext f y
  change γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) *
      (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (σ (a : E) * y * σ (σ (a : E) * y)))) *
        f.1 (σ (a : E) * y)) =
    ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * ((a : E) * σ (a : E) * b) * (y * σ y))) *
      (γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * f.1 (σ (a : E) * y))
  have heq : δ * b * (σ (a : E) * y * σ (σ (a : E) * y)) =
      δ * ((a : E) * σ (a : E) * b) * (y * σ y) := by
    rw [map_mul, hσ2]; ring
  rw [heq]; ring

lemma W_op_T_op (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x)
    (a : Eˣ) :
    (fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit).comp
        (T_op hdeg hunram σ hσ γ a) =
      (T_op hdeg hunram σ hσ γ
        (Units.mk0 (σ (a : E))⁻¹ (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr a.ne_zero)))).comp
        (fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit) := by
  have hσ2 : ∀ x, σ (σ x) = x := gal_invol hdeg σ
  have ha0 : (a : E) ≠ 0 := a.ne_zero
  have hσa0 : σ (a : E) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha0
  let a' : Eˣ := Units.mk0 (σ (a : E))⁻¹ (inv_ne_zero hσa0)
  ext f y
  change haarIntegral E (fun z =>
      (γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * f.1 (σ (a : E) * z)) *
        ψ (-Algebra.trace F E (δ * y * σ z))) =
    γ a' * ((Real.sqrt (absVal E (a' : E)) : ℝ) : ℂ) *
      haarIntegral E (fun u => f.1 u * ψ (-Algebra.trace F E (δ * (σ (a' : E) * y) * σ u)))
  have hmem : (fun u : E => f.1 u * ψ (-Algebra.trace F E (δ * ((a : E)⁻¹ * y) * σ u))) ∈ Schwartz E := by
    classical
    obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
    rw [mem_schwartz_iff]
    let y' : E := (a : E)⁻¹ * y
    let K : ℕ := max N (if y' = 0 then 0 else (intLog E y').toNat)
    refine ⟨M, K, fun z hz => by simp [hs z hz], fun z w hw => ?_⟩
    have hwN : w ∈ ballK E (N : ℤ) := ballK_anti (by omega) hw
    have hyK : y' ∈ ballK E (-(K : ℤ)) := by
      by_cases hy0 : y' = 0
      · simp [hy0]
      · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
        simp only [K, hy0, ite_false]; omega
    rw [hi z w hwN, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul]
    simp_rw [AddChar.map_neg_eq_inv]
    have h1 : ψ (Algebra.trace F E (δ * y' * σ w)) = 1 :=
      (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit K y').mpr hyK w hw
    rw [h1, inv_one, mul_one]
  let g : Schwartz E := ⟨_, hmem⟩
  have hpull : (fun z => (γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * f.1 (σ (a : E) * z)) *
        ψ (-Algebra.trace F E (δ * y * σ z))) =
      (fun z => (γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ)) * g.1 (σ (a : E) * z)) := by
    ext z
    simp only [g]
    have htr : δ * ((a : E)⁻¹ * y) * σ (σ (a : E) * z) = δ * y * σ z := by
      rw [map_mul, hσ2]; field_simp [ha0]
    rw [htr]; ring
  have hscale_mem : (fun z => g.1 (σ (a : E) * z)) ∈ Schwartz E := by
    have h1 := (T_op hdeg hunram σ hσ (1 : Eˣ →* ℂ) a g).2
    have hne : ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (absVal_pos ha0)))
    have heq : (fun z => g.1 (σ (a : E) * z)) =
        (((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ)⁻¹) • (T_op hdeg hunram σ hσ (1 : Eˣ →* ℂ) a g).1 := by
      ext z
      change g.1 (σ (a : E) * z) =
        (((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ)⁻¹) *
          (1 * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * g.1 (σ (a : E) * z))
      field_simp [hne]
    rw [heq]
    exact (Schwartz E).smul_mem _ h1
  rw [hpull, haarIntegral_smul _ ⟨_, hscale_mem⟩, haarIntegral_mul_scale g hσa0]
  have hσa' : σ (a' : E) = (a : E)⁻¹ := by simp [a', map_inv₀, hσ2]
  have hγ_eq : γ a = γ a' := by
    rw [gamma_eq_neg_one_zpow hdeg hunram σ hσ δ hδ_skew hδ_unit γ hγ_unram hγ_res a,
      gamma_eq_neg_one_zpow hdeg hunram σ hσ δ hδ_skew hδ_unit γ hγ_unram hγ_res a']
    have hlog : intLog E (a' : E) = -intLog E (a : E) := by
      change intLog E (σ (a : E))⁻¹ = -intLog E (a : E)
      rw [intLog_inv hσa0]
      have hv : valInt E (σ (a : E)) = valInt E (a : E) := valInt_gal hdeg hunram σ hσ (a : E)
      rw [valInt_eq_coe_intLog hσa0, valInt_eq_coe_intLog ha0] at hv
      rw [Multiplicative.ofAdd.injective (WithZero.coe_injective hv)]
    rw [hlog, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have habs_σ : absVal E (σ (a : E)) = absVal E (a : E) := by
    simp only [absVal, valInt_gal hdeg hunram σ hσ]
  have habs_a' : absVal E (a' : E) = (absVal E (a : E))⁻¹ := by
    change absVal E (σ (a : E))⁻¹ = _
    rw [absVal_inv, habs_σ]
  have hconst : γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * ((absVal E (σ (a : E)) : ℝ) : ℂ)⁻¹ =
      γ a' * ((Real.sqrt (absVal E (a' : E)) : ℝ) : ℂ) := by
    rw [hγ_eq, habs_σ, habs_a', Real.sqrt_inv, Complex.ofReal_inv]
    have hpos : 0 < absVal E (a : E) := absVal_pos ha0
    have hsq : ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) *
        ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) = ((absVal E (a : E) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos)]
    have hsq0 : ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
    rw [← hsq]
    field_simp [hsq0]
  rw [← mul_assoc, hconst, hσa']

/-- The Bruhat operator relation:
`W_op ∘ N_op b ∘ W_op = N_op b⁻¹ ∘ T_op (-b⁻¹) ∘ W_op ∘ N_op b⁻¹` for `b ∈ E⁻ \ {0}`. -/
lemma bruhat_op (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x)
    {b : E} (hb0 : b ≠ 0) (hb : b + σ b = 0)
    (hbinv : b⁻¹ + σ b⁻¹ = 0) :
    (fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit).comp
      ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b hb).comp
        (fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit)) =
    (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b⁻¹ hbinv).comp
      ((T_op hdeg hunram σ hσ γ (Units.mk0 (-b⁻¹) (neg_ne_zero.mpr (inv_ne_zero hb0)))).comp
        ((fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit).comp
          (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b⁻¹ hbinv))) := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  have hσ2 : ∀ x, σ (σ x) = x := gal_invol hdeg σ
  have hσδ : σ δ = -δ := eq_neg_of_add_eq_zero_right (add_comm δ (σ δ) ▸ hδ_skew)
  have hσb : σ b = -b := eq_neg_of_add_eq_zero_right (add_comm b (σ b) ▸ hb)
  have hσbinv : σ b⁻¹ = -b⁻¹ := eq_neg_of_add_eq_zero_right (add_comm b⁻¹ (σ b⁻¹) ▸ hbinv)
  have hst_b := skew_trace_eq hdeg hunram σ hσ δ hδ_skew hδ_unit hb
  have hst_bi := skew_trace_eq hdeg hunram σ hσ δ hδ_skew hδ_unit hbinv
  let t : F := (2 : F)⁻¹ * Algebra.trace F E (δ * b)
  let s : F := (2 : F)⁻¹ * Algebra.trace F E (δ * b⁻¹)
  have ht0 : t ≠ 0 := (hst_b.2.2 hb0).1
  have ht_log : intLog F t = intLog E b := (hst_b.2.2 hb0).2
  have hs0 : s ≠ 0 := (hst_bi.2.2 (inv_ne_zero hb0)).1
  have hs_log : intLog F s = -intLog E b := by
    rw [(hst_bi.2.2 (inv_ne_zero hb0)).2, intLog_inv hb0]
  -- Algebraic completion-of-the-square identity in F!
  have hquad_id : ∀ (v y z : E),
      t * Algebra.norm F (v + b⁻¹ * (y - z)) +
        Algebra.trace F E (δ * (v + b⁻¹ * (y - z)) * σ (y - z)) =
      t * Algebra.norm F v + s * Algebra.norm F (y - z) := by
    intro v y z
    apply (algebraMap F E).injective
    have ht_mul : ∀ x : F, algebraMap F E (t * x) = δ * b * algebraMap F E x := fun x => by
      rw [map_mul (algebraMap F E) t x, hst_b.1]
    have hs_mul : ∀ x : F, algebraMap F E (s * x) = δ * b⁻¹ * algebraMap F E x := fun x => by
      rw [map_mul (algebraMap F E) s x, hst_bi.1]
    rw [map_add (algebraMap F E), map_add (algebraMap F E), ht_mul, ht_mul, hs_mul,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).2,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).2,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).2,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).1]
    simp only [map_add, map_mul, map_sub, hσδ, hσbinv, hσ2]
    field_simp [hb0]; ring
  have hrhs_phase : ∀ (y z : E),
      s * Algebra.norm F y + s * Algebra.norm F z -
        Algebra.trace F E (δ * (b⁻¹ * y) * σ z) = s * Algebra.norm F (y - z) := by
    intro y z
    apply (algebraMap F E).injective
    have hs_mul : ∀ x : F, algebraMap F E (s * x) = δ * b⁻¹ * algebraMap F E x := fun x => by
      rw [map_mul (algebraMap F E) s x, hst_bi.1]
    rw [map_sub (algebraMap F E), map_add (algebraMap F E), hs_mul, hs_mul, hs_mul,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y).2,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 z).2,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 (y - z)).2,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).1]
    simp only [map_mul, map_sub, hσδ, hσbinv, hσ2]
    ring
  -- Constant comparison: ω(t) * |t|_F⁻¹ = γ(-b⁻¹) * √|-b⁻¹|_E
  let u_tor : Eˣ := Units.mk0 (-b⁻¹) (neg_ne_zero.mpr (inv_ne_zero hb0))
  have hconst_gauss :
      quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ =
      γ u_tor * ((Real.sqrt (absVal E (u_tor : E)) : ℝ) : ℂ) := by
    rw [quadChar_eq_neg_one_zpow hdeg hunram σ hσ δ hδ_skew hδ_unit,
      gamma_eq_neg_one_zpow hdeg hunram σ hσ δ hδ_skew hδ_unit γ hγ_unram hγ_res u_tor,
      sqrt_absVal_E hdeg hunram u_tor.ne_zero, absVal_eq_zpow ht0]
    have hu_log : intLog E (u_tor : E) = -intLog E b := by
      change intLog E (-b⁻¹) = -intLog E b
      rw [intLog_neg, intLog_inv hb0]
    rw [Units.val_mk0, hu_log, ht_log]
    have hneg1 : (-1 : ℂ) ^ (-intLog E b) = (-1 : ℂ) ^ (intLog E b) := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    rw [hneg1]
    simp only [Complex.ofReal_inv, Complex.ofReal_zpow, Complex.ofReal_natCast, zpow_neg]
  ext f y
  obtain ⟨M₀, N₀, hs₀, hi₀⟩ := (mem_schwartz_iff f.1).mp f.2
  let k : ℕ := (intLog E b).natAbs
  let ky : ℕ := if y = 0 then 0 else (intLog E y).natAbs
  let R : ℕ := max M₀ N₀ + 2 * k + ky + 4
  let S : ℕ := R + 2 * k + 4
  have hyR : y ∈ ballK E (-(R : ℤ)) := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
      simp only [R, ky, hy0, ite_false]; omega
  have ht_ball : t ∈ ballK F (-(k : ℤ)) := by
    rw [mem_ballK_iff, valInt_eq_coe_intLog ht0, ht_log, WithZero.coe_le_coe,
      Multiplicative.ofAdd_le]
    omega
  have hs_ball : s ∈ ballK F (-(k : ℤ)) := by
    rw [mem_ballK_iff, valInt_eq_coe_intLog hs0, hs_log, WithZero.coe_le_coe,
      Multiplicative.ofAdd_le]
    omega
  have hbinv_ball : b⁻¹ ∈ ballK E (-(k : ℤ)) := by
    rw [mem_ballK_iff, valInt_eq_coe_intLog (inv_ne_zero hb0), intLog_inv hb0, WithZero.coe_le_coe,
      Multiplicative.ofAdd_le]
    omega
  -- Helper: norm difference for u ∈ ballE (-R), w ∈ ballE S lies in ballF (k + 4)
  have hnorm_diff : ∀ {u w : E}, u ∈ ballK E (-(R : ℤ)) → w ∈ ballK E (S : ℤ) →
      Algebra.norm F (u + w) - Algebra.norm F u ∈ ballK F (k : ℤ) := by
    intro u w hu hw
    rw [mem_ballK_iff, ← hunram, map_sub,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 (u + w)).2,
      (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 u).2, map_add]
    have hid : (u + w) * (σ u + σ w) - u * σ u = u * σ w + w * σ u + w * σ w := by ring
    rw [hid]
    have hσu : σ u ∈ ballK E (-(R : ℤ)) := by
      rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hu
    have hσw : σ w ∈ ballK E (S : ℤ) := by
      rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hw
    exact add_mem (add_mem (ballK_anti (by omega) (mul_mem_ballK hu hσw))
      (ballK_anti (by omega) (mul_mem_ballK hw hσu)))
      (ballK_anti (by omega) (mul_mem_ballK hw hσw))
  have hψ_t_inv : ∀ {u w : E}, u ∈ ballK E (-(R : ℤ)) → w ∈ ballK E (S : ℤ) →
      ψ (t * Algebra.norm F (u + w)) = ψ (t * Algebra.norm F u) := by
    intro u w hu hw
    have hprod : t * (Algebra.norm F (u + w) - Algebra.norm F u) ∈ 𝒪[F] := by
      rw [← mem_ballK_zero_iff]; simpa using mul_mem_ballK ht_ball (hnorm_diff hu hw)
    have hsum : t * Algebra.norm F (u + w) =
        t * Algebra.norm F u + t * (Algebra.norm F (u + w) - Algebra.norm F u) := by ring
    rw [hsum, AddChar.map_add_eq_mul, hψ_triv _ hprod, mul_one]
  have hψ_s_inv : ∀ {u w : E}, u ∈ ballK E (-(R : ℤ)) → w ∈ ballK E (S : ℤ) →
      ψ (s * Algebra.norm F (u + w)) = ψ (s * Algebra.norm F u) := by
    intro u w hu hw
    have hprod : s * (Algebra.norm F (u + w) - Algebra.norm F u) ∈ 𝒪[F] := by
      rw [← mem_ballK_zero_iff]; simpa using mul_mem_ballK hs_ball (hnorm_diff hu hw)
    have hsum : s * Algebra.norm F (u + w) =
        s * Algebra.norm F u + s * (Algebra.norm F (u + w) - Algebra.norm F u) := by ring
    rw [hsum, AddChar.map_add_eq_mul, hψ_triv _ hprod, mul_one]
  have hphase_triv : ∀ {a w : E}, a ∈ ballK E (-(R : ℤ)) → w ∈ ballK E (S : ℤ) →
      ψ (Algebra.trace F E (δ * a * σ w)) = 1 := by
    intro a w ha hw
    exact (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit S a).mpr
      (ballK_anti (by omega) ha) w hw
  -- Finite quotients Qu = ballE (-R) / ballE S and Qz = ballE (-M₀) / ballE S
  let Qu := ballK E (-(R : ℤ)) ⧸ (ballK E (S : ℤ)).addSubgroupOf (ballK E (-(R : ℤ)))
  let Qz := ballK E (-(M₀ : ℤ)) ⧸ (ballK E (S : ℤ)).addSubgroupOf (ballK E (-(M₀ : ℤ)))
  have hfc_u := ballK_quot_finite_and_card E (-(R : ℤ)) (R + S)
  have hadd_u : -(R : ℤ) + ((R + S : ℕ) : ℤ) = (S : ℤ) := by omega
  rw [hadd_u] at hfc_u
  have : Finite Qu := hfc_u.1
  haveI : Fintype Qu := Fintype.ofFinite Qu
  have hfc_z := ballK_quot_finite_and_card E (-(M₀ : ℤ)) (M₀ + S)
  have hadd_z : -(M₀ : ℤ) + ((M₀ + S : ℕ) : ℤ) = (S : ℤ) := by omega
  rw [hadd_z] at hfc_z
  have : Finite Qz := hfc_z.1
  haveI : Fintype Qz := Fintype.ofFinite Qz
  have hhat := fourierFun_support_and_inv hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
    f.1 M₀ N₀ hs₀ hi₀
  -- Step 1: Express LHS as finite double sum over Qu × Qz
  have hLHS_outer :
      haarIntegral E (fun u =>
        (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (u * σ u))) * fourierFun σ ψ δ f.1 u) *
          ψ (-Algebra.trace F E (δ * y * σ u))) =
      ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qu : Qu,
        (ψ (t * Algebra.norm F (Quotient.out qu).1) * fourierFun σ ψ δ f.1 (Quotient.out qu).1) *
          ψ (-Algebra.trace F E (δ * y * σ (Quotient.out qu).1)) := by
    have hfun : (fun u =>
        (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (u * σ u))) * fourierFun σ ψ δ f.1 u) *
          ψ (-Algebra.trace F E (δ * y * σ u))) =
        (fun u => (ψ (t * Algebra.norm F u) * fourierFun σ ψ δ f.1 u) *
          ψ (-Algebra.trace F E (δ * y * σ u))) := by
      ext u; rw [hst_b.2.1 u]
    rw [hfun]
    apply haarIntegral_eq_finset_sum _ R S
    · intro u hu
      have huN : u ∉ ballK E (-(N₀ : ℤ)) := fun h => hu (ballK_anti (by omega) h)
      simp [hhat.1 u huN]
    · intro u w hw
      have hwM : w ∈ ballK E (M₀ : ℤ) := ballK_anti (by omega) hw
      rw [hhat.2 u w hwM]
      by_cases hu : u ∈ ballK E (-(R : ℤ))
      · rw [hψ_t_inv hu hw, map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul,
          AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, hphase_triv hyR hw, inv_one, mul_one]
      · have huN : u ∉ ballK E (-(N₀ : ℤ)) := fun h => hu (ballK_anti (by omega) h)
        simp [hhat.1 u huN]
  have hinner_u : ∀ u : E, u ∈ ballK E (-(R : ℤ)) →
      fourierFun σ ψ δ f.1 u =
        ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz,
          f.1 (Quotient.out qz).1 * ψ (-Algebra.trace F E (δ * u * σ (Quotient.out qz).1)) := by
    intro u hu
    apply haarIntegral_eq_finset_sum _ M₀ S
    · intro z hz; simp [hs₀ z hz]
    · intro z w hw
      rw [hi₀ z w (ballK_anti (by omega) hw), map_add, mul_add, map_add, neg_add,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv,
        hphase_triv hu hw, inv_one, mul_one]
  -- Step 2: Evaluate inner u-sum for each fixed qz using translation + gauss_sum_eq
  have hgauss_fin :
      ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qv : Qu, ψ (t * Algebra.norm F (Quotient.out qv).1) =
        quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ := by
    have hg := gauss_sum_eq hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit ht0 R
      (by rw [ht_log]; omega)
    rw [← hg]
    symm
    have hhaar_g := haarIntegral_eq_finset_sum
      (fun v => if v ∈ ballK E (-(R : ℤ)) then ψ (t * Algebra.norm F v) else 0) R S
      (fun v hv => if_neg hv)
      (fun v w hw => by
        have hwR : w ∈ ballK E (-(R : ℤ)) := ballK_anti (by omega) hw
        have hiff : v + w ∈ ballK E (-(R : ℤ)) ↔ v ∈ ballK E (-(R : ℤ)) :=
          ⟨fun h => by
            have hv : v = (v + w) - w := by ring
            rw [hv]; exact sub_mem h hwR,
           fun h => add_mem h hwR⟩
        by_cases hv : v ∈ ballK E (-(R : ℤ))
        · rw [if_pos (hiff.mpr hv), if_pos hv, hψ_t_inv hv hw]
        · rw [if_neg (fun h => hv (hiff.mp h)), if_neg hv])
    rw [hhaar_g]
    congr 1
    refine Finset.sum_congr rfl fun qv _ => if_pos (Quotient.out qv).2
  have hu_sum_eval : ∀ qz : Qz,
      ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qu : Qu,
        ψ (t * Algebra.norm F (Quotient.out qu).1 +
          Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y - (Quotient.out qz).1))) =
      quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ *
        ψ (s * Algebra.norm F (y - (Quotient.out qz).1)) := by
    intro qz
    let z₀ : E := (Quotient.out qz).1
    have hz₀M : z₀ ∈ ballK E (-(M₀ : ℤ)) := (Quotient.out qz).2
    have hyz_ball : y - z₀ ∈ ballK E (-(max ky M₀ : ℤ)) :=
      sub_mem (by
        by_cases hy0 : y = 0
        · simp [hy0]
        · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
          simp only [ky, hy0, ite_false]; omega)
        (ballK_anti (by omega) hz₀M)
    have hc_mem : b⁻¹ * (y - z₀) ∈ ballK E (-(R : ℤ)) :=
      ballK_anti (by omega) (mul_mem_ballK hbinv_ball hyz_ball)
    let qc : Qu := QuotientAddGroup.mk ⟨b⁻¹ * (y - z₀), hc_mem⟩
    have hshift :
        ∑ qu : Qu, ψ (t * Algebra.norm F (Quotient.out qu).1 +
          Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y - z₀))) =
        (∑ qv : Qu, ψ (t * Algebra.norm F (Quotient.out qv).1)) *
          ψ (s * Algebra.norm F (y - z₀)) := by
      rw [Finset.sum_mul]
      symm
      refine Fintype.sum_equiv (Equiv.addRight qc) _ _ (fun qv => ?_)
      change ψ (t * Algebra.norm F (Quotient.out qv).1) * ψ (s * Algebra.norm F (y - z₀)) =
        ψ (t * Algebra.norm F (Quotient.out (qv + qc)).1 +
          Algebra.trace F E (δ * (Quotient.out (qv + qc)).1 * σ (y - z₀)))
      symm
      have hdiff : (Quotient.out (qv + qc)).1 - ((Quotient.out qv).1 + b⁻¹ * (y - z₀)) ∈ ballK E (S : ℤ) := by
        have hmk : QuotientAddGroup.mk (s := (ballK E (S : ℤ)).addSubgroupOf (ballK E (-(R : ℤ))))
            (Quotient.out (qv + qc) - (Quotient.out qv + ⟨b⁻¹ * (y - z₀), hc_mem⟩)) = 0 := by
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
            QuotientAddGroup.out_eq', sub_self]
        rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
      have hbase_mem : (Quotient.out qv).1 + b⁻¹ * (y - z₀) ∈ ballK E (-(R : ℤ)) :=
        add_mem (Quotient.out qv).2 hc_mem
      have heq_u : (Quotient.out (qv + qc)).1 =
          ((Quotient.out qv).1 + b⁻¹ * (y - z₀)) +
          ((Quotient.out (qv + qc)).1 - ((Quotient.out qv).1 + b⁻¹ * (y - z₀))) := by ring
      have htr_inv : ψ (Algebra.trace F E (δ * (Quotient.out (qv + qc)).1 * σ (y - z₀))) =
          ψ (Algebra.trace F E (δ * ((Quotient.out qv).1 + b⁻¹ * (y - z₀)) * σ (y - z₀))) := by
        rw [heq_u, mul_add, add_mul, map_add, AddChar.map_add_eq_mul]
        have h1 : ψ (Algebra.trace F E (δ * ((Quotient.out (qv + qc)).1 -
            ((Quotient.out qv).1 + b⁻¹ * (y - z₀))) * σ (y - z₀))) = 1 := by
          rw [trace_skew_symm hdeg σ hσ δ hδ_skew hδ0 _ (y - z₀), AddChar.map_neg_eq_inv,
            inv_eq_one]
          exact hphase_triv (ballK_anti (by omega) hyz_ball) hdiff
        rw [h1, mul_one]
      rw [AddChar.map_add_eq_mul, heq_u, hψ_t_inv hbase_mem hdiff, ← heq_u, htr_inv,
        ← AddChar.map_add_eq_mul, hquad_id (Quotient.out qv).1 y z₀, AddChar.map_add_eq_mul]
    rw [hshift, ← mul_assoc, hgauss_fin]
  -- Step 3: Express RHS as finite sum over Qz and match!
  have hRHS_sum :
      haarIntegral E (fun z =>
        (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b⁻¹ * (z * σ z))) * f.1 z) *
          ψ (-Algebra.trace F E (δ * (σ (u_tor : E) * y) * σ z))) =
      ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz,
        f.1 (Quotient.out qz).1 *
          ψ (s * Algebra.norm F (Quotient.out qz).1 -
            Algebra.trace F E (δ * (b⁻¹ * y) * σ (Quotient.out qz).1)) := by
    have hσu : σ (u_tor : E) = b⁻¹ := by
      change σ (-b⁻¹) = b⁻¹; rw [map_neg, hσbinv, neg_neg]
    have hfun : (fun z =>
        (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b⁻¹ * (z * σ z))) * f.1 z) *
          ψ (-Algebra.trace F E (δ * (σ (u_tor : E) * y) * σ z))) =
        (fun z => f.1 z * ψ (s * Algebra.norm F z - Algebra.trace F E (δ * (b⁻¹ * y) * σ z))) := by
      ext z
      rw [hst_bi.2.1 z, hσu, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    rw [hfun]
    apply haarIntegral_eq_finset_sum _ M₀ S
    · intro z hz; simp [hs₀ z hz]
    · intro z w hw
      rw [hi₀ z w (ballK_anti (by omega) hw)]
      by_cases hz : z ∈ ballK E (-(M₀ : ℤ))
      · have hzR : z ∈ ballK E (-(R : ℤ)) := ballK_anti (by omega) hz
        have hbyR : b⁻¹ * y ∈ ballK E (-(R : ℤ)) := by
          have hy_k : y ∈ ballK E (-(ky : ℤ)) := by
            by_cases hy0 : y = 0
            · simp [hy0]
            · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
              simp only [ky, hy0, ite_false]; omega
          exact ballK_anti (by omega) (mul_mem_ballK hbinv_ball hy_k)
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hψ_s_inv hzR hw,
          map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul,
          AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, hphase_triv hbyR hw, inv_one, mul_one,
          ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
      · simp [hs₀ z hz]
  -- Combine LHS and RHS!
  change haarIntegral E (fun u =>
      (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (u * σ u))) * fourierFun σ ψ δ f.1 u) *
        ψ (-Algebra.trace F E (δ * y * σ u))) =
    ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b⁻¹ * (y * σ y))) *
      (γ u_tor * ((Real.sqrt (absVal E (u_tor : E)) : ℝ) : ℂ) *
        haarIntegral E (fun z =>
          (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b⁻¹ * (z * σ z))) * f.1 z) *
            ψ (-Algebra.trace F E (δ * (σ (u_tor : E) * y) * σ z))))
  rw [hLHS_outer, hRHS_sum, hst_bi.2.1 y, ← hconst_gauss]
  have hLHS_expand :
      ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qu : Qu,
        (ψ (t * Algebra.norm F (Quotient.out qu).1) * fourierFun σ ψ δ f.1 (Quotient.out qu).1) *
          ψ (-Algebra.trace F E (δ * y * σ (Quotient.out qu).1)) =
      ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz, f.1 (Quotient.out qz).1 *
        (((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qu : Qu,
          ψ (t * Algebra.norm F (Quotient.out qu).1 +
            Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y - (Quotient.out qz).1)))) := by
    calc ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qu : Qu,
          (ψ (t * Algebra.norm F (Quotient.out qu).1) * fourierFun σ ψ δ f.1 (Quotient.out qu).1) *
            ψ (-Algebra.trace F E (δ * y * σ (Quotient.out qu).1))
        = ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qu : Qu,
            ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz, f.1 (Quotient.out qz).1 *
              ψ (t * Algebra.norm F (Quotient.out qu).1 +
                Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y - (Quotient.out qz).1))) := by
          congr 1
          refine Finset.sum_congr rfl fun qu _ => ?_
          rw [hinner_u _ (Quotient.out qu).2]
          have hpull : (ψ (t * Algebra.norm F (Quotient.out qu).1) *
                (((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz, f.1 (Quotient.out qz).1 *
                  ψ (-Algebra.trace F E (δ * (Quotient.out qu).1 * σ (Quotient.out qz).1)))) *
              ψ (-Algebra.trace F E (δ * y * σ (Quotient.out qu).1)) =
              ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ *
                ((∑ qz : Qz, f.1 (Quotient.out qz).1 *
                  ψ (-Algebra.trace F E (δ * (Quotient.out qu).1 * σ (Quotient.out qz).1))) *
                 (ψ (t * Algebra.norm F (Quotient.out qu).1) *
                  ψ (-Algebra.trace F E (δ * y * σ (Quotient.out qu).1)))) := by ring
          rw [hpull, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun qz _ => ?_
          have hrearr : f.1 (Quotient.out qz).1 *
              ψ (-Algebra.trace F E (δ * (Quotient.out qu).1 * σ (Quotient.out qz).1)) *
              (ψ (t * Algebra.norm F (Quotient.out qu).1) *
                ψ (-Algebra.trace F E (δ * y * σ (Quotient.out qu).1))) =
              f.1 (Quotient.out qz).1 *
                (ψ (t * Algebra.norm F (Quotient.out qu).1) *
                  (ψ (-Algebra.trace F E (δ * y * σ (Quotient.out qu).1)) *
                   ψ (-Algebra.trace F E (δ * (Quotient.out qu).1 * σ (Quotient.out qz).1)))) := by ring
          rw [hrearr, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
          congr 2
          rw [trace_skew_symm hdeg σ hσ δ hδ_skew hδ0 y (Quotient.out qu).1, neg_neg,
            map_sub, mul_sub, map_sub]
          ring
      _ = ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz, f.1 (Quotient.out qz).1 *
            (((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qu : Qu,
              ψ (t * Algebra.norm F (Quotient.out qu).1 +
                Algebra.trace F E (δ * (Quotient.out qu).1 * σ (y - (Quotient.out qz).1)))) := by
          congr 1
          rw [← Finset.mul_sum, Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun qz _ => ?_
          rw [← Finset.mul_sum]; ring
  rw [hLHS_expand]
  simp_rw [hu_sum_eval]
  have hRHS_rearr :
      ψ (s * Algebra.norm F y) *
        (quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ *
          (((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz,
            f.1 (Quotient.out qz).1 *
              ψ (s * Algebra.norm F (Quotient.out qz).1 -
                Algebra.trace F E (δ * (b⁻¹ * y) * σ (Quotient.out qz).1)))) =
      ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz,
        f.1 (Quotient.out qz).1 *
          (quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ *
            ψ (s * Algebra.norm F (y - (Quotient.out qz).1))) := by
    have h1 : ψ (s * Algebra.norm F y) *
        (quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ *
          (((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ * ∑ qz : Qz,
            f.1 (Quotient.out qz).1 *
              ψ (s * Algebra.norm F (Quotient.out qz).1 -
                Algebra.trace F E (δ * (b⁻¹ * y) * σ (Quotient.out qz).1)))) =
        ((Nat.card 𝓀[E] : ℂ) ^ S)⁻¹ *
          ((quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ *
            ψ (s * Algebra.norm F y)) * ∑ qz : Qz,
              f.1 (Quotient.out qz).1 *
                ψ (s * Algebra.norm F (Quotient.out qz).1 -
                  Algebra.trace F E (δ * (b⁻¹ * y) * σ (Quotient.out qz).1))) := by ring
    rw [h1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun qz _ => ?_
    have h2 : (quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ *
          ψ (s * Algebra.norm F y)) *
        (f.1 (Quotient.out qz).1 *
          ψ (s * Algebra.norm F (Quotient.out qz).1 -
            Algebra.trace F E (δ * (b⁻¹ * y) * σ (Quotient.out qz).1))) =
        f.1 (Quotient.out qz).1 *
          (quadChar F E (Units.mk0 t ht0) * ((absVal F t : ℝ) : ℂ)⁻¹ *
            (ψ (s * Algebra.norm F y) *
              ψ (s * Algebra.norm F (Quotient.out qz).1 -
                Algebra.trace F E (δ * (b⁻¹ * y) * σ (Quotient.out qz).1)))) := by ring
    rw [h2, ← ψ.map_add_eq_mul]
    congr 3
    have := hrhs_phase y (Quotient.out qz).1
    linear_combination this
  rw [hRHS_rearr]

/-- The Bruhat-cell linear map `weilFun g : Schwartz E →ₗ[ℂ] Schwartz E` for `g ∈ U2 σ`. -/
noncomputable def weilFun (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ) (g : U2 σ) : Schwartz E →ₗ[ℂ] Schwartz E :=
  open Classical in
  if hc : g.1.1 1 0 = 0 then
    (T_op hdeg hunram σ hσ γ (Units.mk0 (g.1.1 0 0) (u2_bruhat_cell0_aux hdeg g hc).1)).comp
      (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit
        ((g.1.1 0 0)⁻¹ * g.1.1 0 1) (u2_bruhat_cell0_aux hdeg g hc).2.1)
  else
    (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit
        (g.1.1 0 0 * (g.1.1 1 0)⁻¹) (u2_bruhat_cell1_aux g hc).1).comp
      ((T_op hdeg hunram σ hσ γ
          (Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1)).comp
        ((fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit).comp
          (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit
            ((g.1.1 1 0)⁻¹ * g.1.1 1 1) (u2_bruhat_cell1_aux g hc).2.1)))

lemma weilFun_torus_mul (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ) (a : Eˣ) (g : U2 σ) :
    weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ (torusElem σ hdeg a * g) =
      (T_op hdeg hunram σ hσ γ a).comp
        (weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ g) := by
  classical
  have hσ2 : ∀ x, σ (σ x) = x := gal_invol hdeg σ
  have ha0 : (a : E) ≠ 0 := a.ne_zero
  have hσa0 : σ (a : E) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha0
  have he00 : (torusElem σ hdeg a * g).1.1 0 0 = (a : E) * g.1.1 0 0 := by
    change ((torusElem σ hdeg a).1.1 * g.1.1) 0 0 = _
    simp [torusElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he01 : (torusElem σ hdeg a * g).1.1 0 1 = (a : E) * g.1.1 0 1 := by
    change ((torusElem σ hdeg a).1.1 * g.1.1) 0 1 = _
    simp [torusElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he10 : (torusElem σ hdeg a * g).1.1 1 0 = (σ (a : E))⁻¹ * g.1.1 1 0 := by
    change ((torusElem σ hdeg a).1.1 * g.1.1) 1 0 = _
    simp [torusElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he11 : (torusElem σ hdeg a * g).1.1 1 1 = (σ (a : E))⁻¹ * g.1.1 1 1 := by
    change ((torusElem σ hdeg a).1.1 * g.1.1) 1 1 = _
    simp [torusElem, Matrix.mul_apply, Fin.sum_univ_two]
  unfold weilFun
  by_cases hc : g.1.1 1 0 = 0
  · have hc' : (torusElem σ hdeg a * g).1.1 1 0 = 0 := by rw [he10, hc, mul_zero]
    rw [dif_pos hc', dif_pos hc]
    have hu_eq : Units.mk0 ((torusElem σ hdeg a * g).1.1 0 0)
        (u2_bruhat_cell0_aux hdeg (torusElem σ hdeg a * g) hc').1 =
        a * Units.mk0 (g.1.1 0 0) (u2_bruhat_cell0_aux hdeg g hc).1 := by
      ext; exact he00
    have hb_eq : ((torusElem σ hdeg a * g).1.1 0 0)⁻¹ * (torusElem σ hdeg a * g).1.1 0 1 =
        (g.1.1 0 0)⁻¹ * g.1.1 0 1 := by
      rw [he00, he01]; field_simp [ha0, (u2_bruhat_cell0_aux hdeg g hc).1]
    rw [hu_eq, T_op_mul, LinearMap.comp_assoc]
    congr 2
    exact N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hb_eq _ _
  · have hc' : (torusElem σ hdeg a * g).1.1 1 0 ≠ 0 := by
      rw [he10]; exact mul_ne_zero (inv_ne_zero hσa0) hc
    rw [dif_neg hc', dif_neg hc]
    have hx_eq : (torusElem σ hdeg a * g).1.1 0 0 * ((torusElem σ hdeg a * g).1.1 1 0)⁻¹ =
        (a : E) * σ (a : E) * (g.1.1 0 0 * (g.1.1 1 0)⁻¹) := by
      rw [he00, he10]; field_simp [hσa0, hc]
    have hu_eq : Units.mk0 (σ ((torusElem σ hdeg a * g).1.1 1 0))⁻¹
        (u2_bruhat_cell1_aux (torusElem σ hdeg a * g) hc').2.2.1 =
        a * Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1 := by
      ext
      change (σ ((torusElem σ hdeg a * g).1.1 1 0))⁻¹ = (a : E) * (σ (g.1.1 1 0))⁻¹
      rw [he10, map_mul, map_inv₀, hσ2]
      field_simp [ha0, (map_ne_zero_iff σ σ.injective).mpr hc]
    have hy_eq : ((torusElem σ hdeg a * g).1.1 1 0)⁻¹ * (torusElem σ hdeg a * g).1.1 1 1 =
        (g.1.1 1 0)⁻¹ * g.1.1 1 1 := by
      rw [he10, he11]; field_simp [hσa0, hc]
    have hskew_ax : (a : E) * σ (a : E) * (g.1.1 0 0 * (g.1.1 1 0)⁻¹) +
        σ ((a : E) * σ (a : E) * (g.1.1 0 0 * (g.1.1 1 0)⁻¹)) = 0 := by
      rw [← hx_eq]; exact (u2_bruhat_cell1_aux (torusElem σ hdeg a * g) hc').1
    rw [N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hx_eq _ hskew_ax,
      hu_eq, T_op_mul,
      N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hy_eq _ (u2_bruhat_cell1_aux g hc).2.1]
    have hTN := T_op_N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ a
      (g.1.1 0 0 * (g.1.1 1 0)⁻¹) (u2_bruhat_cell1_aux g hc).1 hskew_ax
    ext f y
    have hTN' := congrArg (fun L : Schwartz E →ₗ[ℂ] Schwartz E =>
      (L ((T_op hdeg hunram σ hσ γ (Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1))
        ((fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit)
          ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit
            ((g.1.1 1 0)⁻¹ * g.1.1 1 1) (u2_bruhat_cell1_aux g hc).2.1) f)))).1 y) hTN
    exact hTN'.symm

lemma weilFun_unip_mul (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ) (x : E) (hx : x + σ x = 0) (g : U2 σ) :
    weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ (unipElem σ x hx * g) =
      (N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit x hx).comp
        (weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ g) := by
  classical
  have hσ2 : ∀ z, σ (σ z) = z := gal_invol hdeg σ
  have he00 : (unipElem σ x hx * g).1.1 0 0 = g.1.1 0 0 + x * g.1.1 1 0 := by
    change ((unipElem σ x hx).1.1 * g.1.1) 0 0 = _
    simp [unipElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he01 : (unipElem σ x hx * g).1.1 0 1 = g.1.1 0 1 + x * g.1.1 1 1 := by
    change ((unipElem σ x hx).1.1 * g.1.1) 0 1 = _
    simp [unipElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he10 : (unipElem σ x hx * g).1.1 1 0 = g.1.1 1 0 := by
    change ((unipElem σ x hx).1.1 * g.1.1) 1 0 = _
    simp [unipElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he11 : (unipElem σ x hx * g).1.1 1 1 = g.1.1 1 1 := by
    change ((unipElem σ x hx).1.1 * g.1.1) 1 1 = _
    simp [unipElem, Matrix.mul_apply, Fin.sum_univ_two]
  unfold weilFun
  by_cases hc : g.1.1 1 0 = 0
  · have hc' : (unipElem σ x hx * g).1.1 1 0 = 0 := by rw [he10, hc]
    rw [dif_pos hc', dif_pos hc]
    have haux := u2_bruhat_cell0_aux hdeg g hc
    have ha0 : g.1.1 0 0 ≠ 0 := haux.1
    have hσa0 : σ (g.1.1 0 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha0
    have he00' : (unipElem σ x hx * g).1.1 0 0 = g.1.1 0 0 := by rw [he00, hc, mul_zero, add_zero]
    have hu_eq : Units.mk0 ((unipElem σ x hx * g).1.1 0 0)
        (u2_bruhat_cell0_aux hdeg (unipElem σ x hx * g) hc').1 =
        Units.mk0 (g.1.1 0 0) ha0 := by ext; exact he00'
    let a : Eˣ := Units.mk0 (g.1.1 0 0) ha0
    let x' : E := ((a : E) * σ (a : E))⁻¹ * x
    have hx' : x' + σ x' = 0 := by
      simp only [x', map_mul, map_inv₀, hσ2]
      have : ((a : E) * σ (a : E))⁻¹ * x + (σ (a : E) * (a : E))⁻¹ * σ x =
          ((a : E) * σ (a : E))⁻¹ * (x + σ x) := by ring
      rw [this, hx, mul_zero]
    have hax'_eq : (a : E) * σ (a : E) * x' = x := by
      simp only [x']; field_simp [ha0, hσa0]
    have hax' : (a : E) * σ (a : E) * x' + σ ((a : E) * σ (a : E) * x') = 0 := by
      rw [hax'_eq]; exact hx
    have hb_eq : ((unipElem σ x hx * g).1.1 0 0)⁻¹ * (unipElem σ x hx * g).1.1 0 1 =
        x' + (g.1.1 0 0)⁻¹ * g.1.1 0 1 := by
      rw [he00', he01, haux.2.2]
      simp only [x', a, Units.val_mk0]
      field_simp [ha0, hσa0]; ring
    have hb12 : (x' + (g.1.1 0 0)⁻¹ * g.1.1 0 1) + σ (x' + (g.1.1 0 0)⁻¹ * g.1.1 0 1) = 0 := by
      rw [← hb_eq]; exact (u2_bruhat_cell0_aux hdeg (unipElem σ x hx * g) hc').2.1
    rw [hu_eq, N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hb_eq _ hb12,
      N_op_add hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit x' _ hx' haux.2.1 hb12,
      ← LinearMap.comp_assoc,
      T_op_N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ a x' hx' hax',
      N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hax'_eq hax' hx,
      LinearMap.comp_assoc]
  · have hc' : (unipElem σ x hx * g).1.1 1 0 ≠ 0 := by rw [he10]; exact hc
    rw [dif_neg hc', dif_neg hc]
    have hx_eq : (unipElem σ x hx * g).1.1 0 0 * ((unipElem σ x hx * g).1.1 1 0)⁻¹ =
        x + g.1.1 0 0 * (g.1.1 1 0)⁻¹ := by
      rw [he00, he10]; field_simp [hc]; ring
    have hx12 : (x + g.1.1 0 0 * (g.1.1 1 0)⁻¹) + σ (x + g.1.1 0 0 * (g.1.1 1 0)⁻¹) = 0 := by
      rw [← hx_eq]; exact (u2_bruhat_cell1_aux (unipElem σ x hx * g) hc').1
    have hu_eq : Units.mk0 (σ ((unipElem σ x hx * g).1.1 1 0))⁻¹
        (u2_bruhat_cell1_aux (unipElem σ x hx * g) hc').2.2.1 =
        Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1 := by
      ext; change (σ ((unipElem σ x hx * g).1.1 1 0))⁻¹ = (σ (g.1.1 1 0))⁻¹; rw [he10]
    have hy_eq : ((unipElem σ x hx * g).1.1 1 0)⁻¹ * (unipElem σ x hx * g).1.1 1 1 =
        (g.1.1 1 0)⁻¹ * g.1.1 1 1 := by rw [he10, he11]
    rw [N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hx_eq _ hx12,
      N_op_add hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit x _ hx (u2_bruhat_cell1_aux g hc).1 hx12,
      hu_eq,
      N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hy_eq _ (u2_bruhat_cell1_aux g hc).2.1,
      LinearMap.comp_assoc]

lemma weilFun_weyl_mul (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x)
    (g : U2 σ) :
    weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ (weylElem σ * g) =
      (fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit).comp
        (weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ g) := by
  classical
  have hσ2 : ∀ z, σ (σ z) = z := gal_invol hdeg σ
  have he00 : (weylElem σ * g).1.1 0 0 = g.1.1 1 0 := by
    change ((weylElem σ).1.1 * g.1.1) 0 0 = _
    simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he01 : (weylElem σ * g).1.1 0 1 = g.1.1 1 1 := by
    change ((weylElem σ).1.1 * g.1.1) 0 1 = _
    simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he10 : (weylElem σ * g).1.1 1 0 = g.1.1 0 0 := by
    change ((weylElem σ).1.1 * g.1.1) 1 0 = _
    simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
  have he11 : (weylElem σ * g).1.1 1 1 = g.1.1 0 1 := by
    change ((weylElem σ).1.1 * g.1.1) 1 1 = _
    simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
  unfold weilFun
  by_cases hc : g.1.1 1 0 = 0
  · have haux0 := u2_bruhat_cell0_aux hdeg g hc
    have hc' : (weylElem σ * g).1.1 1 0 ≠ 0 := by rw [he10]; exact haux0.1
    rw [dif_neg hc', dif_pos hc]
    have hx0 : (weylElem σ * g).1.1 0 0 * ((weylElem σ * g).1.1 1 0)⁻¹ = 0 := by
      rw [he00, hc, zero_mul]
    have hu_eq : Units.mk0 (σ ((weylElem σ * g).1.1 1 0))⁻¹
        (u2_bruhat_cell1_aux (weylElem σ * g) hc').2.2.1 =
        Units.mk0 (σ (g.1.1 0 0))⁻¹
          (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr haux0.1)) := by
      ext; change (σ ((weylElem σ * g).1.1 1 0))⁻¹ = (σ (g.1.1 0 0))⁻¹; rw [he10]
    have hy_eq : ((weylElem σ * g).1.1 1 0)⁻¹ * (weylElem σ * g).1.1 1 1 =
        (g.1.1 0 0)⁻¹ * g.1.1 0 1 := by rw [he10, he11]
    rw [N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hx0 _ (by simp),
      N_op_zero, LinearMap.id_comp, hu_eq,
      N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hy_eq _ haux0.2.1]
    have hWT := W_op_T_op hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res
      (Units.mk0 (g.1.1 0 0) haux0.1)
    apply LinearMap.ext; intro f
    have h1 := (congrArg (fun L : Schwartz E →ₗ[ℂ] Schwartz E =>
      L ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit
        ((g.1.1 0 0)⁻¹ * g.1.1 0 1) haux0.2.1) f)) hWT).symm
    have hu_same : Units.mk0 (σ (g.1.1 0 0))⁻¹
        (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr haux0.1)) =
        Units.mk0 (σ ((Units.mk0 (g.1.1 0 0) haux0.1 : Eˣ) : E))⁻¹
          (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr (Units.mk0 (g.1.1 0 0) haux0.1).ne_zero)) := by
      ext; simp
    simpa only [LinearMap.comp_apply, hu_same] using h1
  · by_cases ha : g.1.1 0 0 = 0
    · have hc' : (weylElem σ * g).1.1 1 0 = 0 := by rw [he10, ha]
      rw [dif_pos hc', dif_neg hc]
      have hx0 : g.1.1 0 0 * (g.1.1 1 0)⁻¹ = 0 := by rw [ha, zero_mul]
      have hu_eq : Units.mk0 ((weylElem σ * g).1.1 0 0)
          (u2_bruhat_cell0_aux hdeg (weylElem σ * g) hc').1 =
          Units.mk0 (σ ((Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1 : Eˣ) : E))⁻¹
            (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr (u2_bruhat_cell1_aux g hc).2.2.1)) := by
        ext
        change (weylElem σ * g).1.1 0 0 = (σ (σ (g.1.1 1 0))⁻¹)⁻¹
        rw [he00, map_inv₀, hσ2, inv_inv]
      have hy_eq : ((weylElem σ * g).1.1 0 0)⁻¹ * (weylElem σ * g).1.1 0 1 =
          (g.1.1 1 0)⁻¹ * g.1.1 1 1 := by rw [he00, he01]
      rw [N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hx0 _ (by simp),
        N_op_zero, LinearMap.id_comp, hu_eq,
        N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hy_eq _ (u2_bruhat_cell1_aux g hc).2.1]
      have hWT := W_op_T_op hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res
        (Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1)
      apply LinearMap.ext; intro f
      simp only [LinearMap.comp_apply]
      have h1 := congrArg (fun L : Schwartz E →ₗ[ℂ] Schwartz E =>
        L ((fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit)
          ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit
            ((g.1.1 1 0)⁻¹ * g.1.1 1 1) (u2_bruhat_cell1_aux g hc).2.1) f))) hWT
      simp only [LinearMap.comp_apply] at h1
      rw [h1, fourierOp_fourierOp]
    · -- Both g 1 0 ≠ 0 and g 0 0 ≠ 0: apply bruhat_op!
      have hc' : (weylElem σ * g).1.1 1 0 ≠ 0 := by rw [he10]; exact ha
      rw [dif_neg hc', dif_neg hc]
      have haux1 := u2_bruhat_cell1_aux g hc
      have hσc0 : σ (g.1.1 1 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hc
      have hσa0 : σ (g.1.1 0 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha
      let b : E := g.1.1 0 0 * (g.1.1 1 0)⁻¹
      have hb0 : b ≠ 0 := mul_ne_zero ha (inv_ne_zero hc)
      have hb : b + σ b = 0 := haux1.1
      have hbinv : b⁻¹ + σ b⁻¹ = 0 := by
        have hσb : σ b = -b := eq_neg_of_add_eq_zero_right (add_comm b (σ b) ▸ hb)
        rw [map_inv₀, hσb, inv_neg, add_neg_cancel]
      let uc : Eˣ := Units.mk0 (g.1.1 1 0) hc
      have hT_c_eq : Units.mk0 (σ (g.1.1 1 0))⁻¹ haux1.2.2.1 =
          Units.mk0 (σ (uc : E))⁻¹ (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr uc.ne_zero)) := by
        ext; rfl
      let b' : E := ((uc : E) * σ (uc : E))⁻¹ * b⁻¹
      have hb'_skew : b' + σ b' = 0 := by
        have hbinv' : b⁻¹ + (σ b)⁻¹ = 0 := by simpa [map_inv₀] using hbinv
        simp only [b', map_mul, map_inv₀, hσ2]
        have : ((uc : E) * σ (uc : E))⁻¹ * b⁻¹ + (σ (uc : E) * (uc : E))⁻¹ * (σ b)⁻¹ =
            ((uc : E) * σ (uc : E))⁻¹ * (b⁻¹ + (σ b)⁻¹) := by ring
        rw [this, hbinv', mul_zero]
      have hcb'_eq : (uc : E) * σ (uc : E) * b' = b⁻¹ := by
        simp only [b']; field_simp [hc, hσc0]
      have hcb'_skew : (uc : E) * σ (uc : E) * b' + σ ((uc : E) * σ (uc : E) * b') = 0 := by
        rw [hcb'_eq]; exact hbinv
      have h1_eq : (weylElem σ * g).1.1 0 0 * ((weylElem σ * g).1.1 1 0)⁻¹ = b⁻¹ := by
        rw [he00, he10]; simp only [b]; field_simp [ha, hc]
      have h2_eq : Units.mk0 (σ ((weylElem σ * g).1.1 1 0))⁻¹
          (u2_bruhat_cell1_aux (weylElem σ * g) hc').2.2.1 =
          Units.mk0 (-b⁻¹) (neg_ne_zero.mpr (inv_ne_zero hb0)) *
            Units.mk0 (σ (uc : E))⁻¹ (inv_ne_zero ((map_ne_zero_iff σ σ.injective).mpr uc.ne_zero)) := by
        ext
        change (σ ((weylElem σ * g).1.1 1 0))⁻¹ = (-b⁻¹) * (σ (g.1.1 1 0))⁻¹
        rw [he10]
        have he := u2_entry_eqs g
        simp only [b]
        field_simp [ha, hc, hσa0, hσc0]
        linear_combination he.1
      have hb'y_skew : (b' + (g.1.1 1 0)⁻¹ * g.1.1 1 1) + σ (b' + (g.1.1 1 0)⁻¹ * g.1.1 1 1) = 0 := by
        rw [map_add]; linear_combination hb'_skew + haux1.2.1
      have h3_eq : ((weylElem σ * g).1.1 1 0)⁻¹ * (weylElem σ * g).1.1 1 1 =
          b' + (g.1.1 1 0)⁻¹ * g.1.1 1 1 := by
        rw [he10, he11, haux1.2.2.2]
        simp only [b', b, uc, Units.val_mk0]
        field_simp [ha, hc, hσc0]
      -- Apply all operator identities directly at a vector f!
      have hWT := W_op_T_op hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res uc
      have hBr := bruhat_op hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res hb0 hb hbinv
      have hTN := T_op_N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ uc b' hb'_skew hcb'_skew
      rw [N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hcb'_eq hcb'_skew hbinv] at hTN
      have hNadd := N_op_add hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b' ((g.1.1 1 0)⁻¹ * g.1.1 1 1)
        hb'_skew haux1.2.1 hb'y_skew
      rw [N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit h1_eq _ hbinv,
        h2_eq, T_op_mul,
        N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit h3_eq _ hb'y_skew,
        hNadd, hT_c_eq]
      apply LinearMap.ext; intro f
      simp only [LinearMap.comp_apply]
      have hstep1 := congrArg (fun L : Schwartz E →ₗ[ℂ] Schwartz E =>
        L ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit ((g.1.1 1 0)⁻¹ * g.1.1 1 1) haux1.2.1) f)) hWT
      have hstep2 := congrArg (fun L : Schwartz E →ₗ[ℂ] Schwartz E =>
        L ((T_op hdeg hunram σ hσ γ uc)
          ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit ((g.1.1 1 0)⁻¹ * g.1.1 1 1) haux1.2.1) f))) hBr
      have hstep3 := congrArg (fun L : Schwartz E →ₗ[ℂ] Schwartz E =>
        L ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit ((g.1.1 1 0)⁻¹ * g.1.1 1 1) haux1.2.1) f)) hTN
      have hstep4 := congrArg (fun L : Schwartz E →ₗ[ℂ] Schwartz E =>
        L ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit b' hb'_skew)
          ((N_op hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit ((g.1.1 1 0)⁻¹ * g.1.1 1 1) haux1.2.1) f))) hWT
      simp only [LinearMap.comp_apply] at hstep1 hstep2 hstep3 hstep4
      rw [← hstep1, hstep2, ← hstep3, hstep4]

lemma weilFun_mul (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x)
    (h g : U2 σ) :
    weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ (h * g) =
      (weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ h).comp
        (weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ g) := by
  classical
  by_cases hc : h.1.1 1 0 = 0
  · conv_lhs => rw [u2_bruhat_cell0 hdeg h hc, mul_assoc]
    rw [weilFun_torus_mul, weilFun_unip_mul, ← LinearMap.comp_assoc]
    congr 1
    unfold weilFun
    rw [dif_pos hc]
  · conv_lhs => rw [u2_bruhat_cell1 hdeg h hc, mul_assoc, mul_assoc, mul_assoc]
    rw [weilFun_unip_mul, weilFun_torus_mul,
      weilFun_weyl_mul hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res,
      weilFun_unip_mul]
    simp only [← LinearMap.comp_assoc]
    congr 1
    unfold weilFun
    rw [dif_neg hc]
    simp only [LinearMap.comp_assoc]

/-- The constructed Weil representation `Ω_{2,γ}` of `U(W_2)` on `Schwartz E`. -/
noncomputable def weilRep (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x) :
    Representation ℂ (U2 σ) (Schwartz E) where
  toFun g := weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ g
  map_one' := by
    classical
    unfold weilFun
    have h10 : (1 : U2 σ).1.1 1 0 = 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) E) 1 0 = 0; simp
    have h00 : (1 : U2 σ).1.1 0 0 = 1 := by
      change (1 : Matrix (Fin 2) (Fin 2) E) 0 0 = 1; simp
    have h01 : (1 : U2 σ).1.1 0 1 = 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) E) 0 1 = 0; simp
    rw [dif_pos h10]
    have hu1 : Units.mk0 ((1 : U2 σ).1.1 0 0) (u2_bruhat_cell0_aux hdeg 1 h10).1 = 1 := by
      ext; exact h00
    have hb0 : ((1 : U2 σ).1.1 0 0)⁻¹ * (1 : U2 σ).1.1 0 1 = 0 := by rw [h00, h01]; simp
    rw [hu1, T_op_one, N_op_congr hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit hb0 _ (by simp),
      N_op_zero, LinearMap.id_comp]
    rfl
  map_mul' h g := by
    change weilFun _ _ _ _ _ _ _ _ _ _ _ (h * g) =
      (weilFun _ _ _ _ _ _ _ _ _ _ _ h).comp (weilFun _ _ _ _ _ _ _ _ _ _ _ g)
    exact weilFun_mul hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res h g

lemma weilRep_isWeilRep (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x) :
    IsWeilRep σ hdeg ψ δ γ
      (weilRep hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res) := by
  let Ω := weilRep hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res
  have h1 : Ω 1 = 1 := Ω.map_one
  refine ⟨?_, ?_, ?_⟩
  · intro a f y
    have h := weilFun_torus_mul hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ a 1
    rw [mul_one] at h
    have h1' : weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ 1 = LinearMap.id := h1
    rw [h1', LinearMap.comp_id] at h
    change (weilFun _ _ _ _ _ _ _ _ _ _ _ (torusElem σ hdeg a) f).1 y = _
    rw [h]; rfl
  · intro b hb f y
    have h := weilFun_unip_mul hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ b hb 1
    rw [mul_one] at h
    have h1' : weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ 1 = LinearMap.id := h1
    rw [h1', LinearMap.comp_id] at h
    change (weilFun _ _ _ _ _ _ _ _ _ _ _ (unipElem σ b hb) f).1 y = _
    rw [h]; rfl
  · intro f y
    have h := weilFun_weyl_mul hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res 1
    rw [mul_one] at h
    have h1' : weilFun hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ 1 = LinearMap.id := h1
    rw [h1', LinearMap.comp_id] at h
    change (weilFun _ _ _ _ _ _ _ _ _ _ _ (weylElem σ) f).1 y = _
    rw [h]; rfl

lemma isWeilRep_unique (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x)
    {Ω : Representation ℂ (U2 σ) (Schwartz E)}
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω) :
    Ω = weilRep hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res := by
  let Ω₀ := weilRep hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res
  have hW : IsWeilRep σ hdeg ψ δ γ Ω₀ :=
    weilRep_isWeilRep hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res
  have hT : ∀ a : Eˣ, Ω (torusElem σ hdeg a) = Ω₀ (torusElem σ hdeg a) := fun a => by
    ext f y; rw [hΩ.1 a f y, hW.1 a f y]
  have hN : ∀ (b : E) (hb : b + σ b = 0), Ω (unipElem σ b hb) = Ω₀ (unipElem σ b hb) := fun b hb => by
    ext f y; rw [hΩ.2.1 b hb f y, hW.2.1 b hb f y]
  have hWe : Ω (weylElem σ) = Ω₀ (weylElem σ) := by
    ext f y; rw [hΩ.2.2 f y, hW.2.2 f y]
  apply MonoidHom.ext
  intro g
  by_cases hc : g.1.1 1 0 = 0
  · calc Ω g = Ω (torusElem σ hdeg (Units.mk0 (g.1.1 0 0) (u2_bruhat_cell0_aux hdeg g hc).1) *
          unipElem σ ((g.1.1 0 0)⁻¹ * g.1.1 0 1) (u2_bruhat_cell0_aux hdeg g hc).2.1) :=
          congrArg Ω (u2_bruhat_cell0 hdeg g hc)
      _ = Ω₀ (torusElem σ hdeg (Units.mk0 (g.1.1 0 0) (u2_bruhat_cell0_aux hdeg g hc).1) *
          unipElem σ ((g.1.1 0 0)⁻¹ * g.1.1 0 1) (u2_bruhat_cell0_aux hdeg g hc).2.1) := by
          rw [Ω.map_mul, Ω₀.map_mul, hT, hN]
      _ = Ω₀ g :=
          congrArg Ω₀ (u2_bruhat_cell0 hdeg g hc).symm
  · calc Ω g = Ω (unipElem σ (g.1.1 0 0 * (g.1.1 1 0)⁻¹) (u2_bruhat_cell1_aux g hc).1 *
          torusElem σ hdeg (Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1) *
          weylElem σ *
          unipElem σ ((g.1.1 1 0)⁻¹ * g.1.1 1 1) (u2_bruhat_cell1_aux g hc).2.1) :=
          congrArg Ω (u2_bruhat_cell1 hdeg g hc)
      _ = Ω₀ (unipElem σ (g.1.1 0 0 * (g.1.1 1 0)⁻¹) (u2_bruhat_cell1_aux g hc).1 *
          torusElem σ hdeg (Units.mk0 (σ (g.1.1 1 0))⁻¹ (u2_bruhat_cell1_aux g hc).2.2.1) *
          weylElem σ *
          unipElem σ ((g.1.1 1 0)⁻¹ * g.1.1 1 1) (u2_bruhat_cell1_aux g hc).2.1) := by
          rw [Ω.map_mul, Ω.map_mul, Ω.map_mul, Ω₀.map_mul, Ω₀.map_mul, Ω₀.map_mul, hN, hT, hWe, hN]
      _ = Ω₀ g :=
          congrArg Ω₀ (u2_bruhat_cell1 hdeg g hc).symm

end BruhatAndWeilRep

section UnramifiedConstituent

variable {F E : Type}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

lemma mem_K_U2_iff (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (g : U2 σ) :
    g ∈ K_U2 σ ↔ ∀ i j : Fin 2, g.1.1 i j ∈ 𝒪[E] := by
  constructor
  · exact fun hg => hg.1
  · intro hg
    refine ⟨hg, fun i j => ?_⟩
    have hi := u2_inv_entries g
    have hσ_mem : ∀ x : E, x ∈ 𝒪[E] → σ x ∈ 𝒪[E] := fun x hx => by
      rw [← valInt_le_one_iff, valInt_gal hdeg hunram σ hσ, valInt_le_one_iff]; exact hx
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]; rw [hi.1]; exact hσ_mem _ (hg 1 1)
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; rw [hi.2.1]; exact hσ_mem _ (hg 0 1)
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; rw [hi.2.2.1]; exact hσ_mem _ (hg 1 0)
    · simp only [Fin.mk_one, Fin.isValue]; rw [hi.2.2.2]; exact hσ_mem _ (hg 0 0)

lemma torusElem_mem_K_U2 (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) {a : Eˣ} (ha : valInt E (a : E) = 1) :
    torusElem σ hdeg a ∈ K_U2 σ := by
  rw [mem_K_U2_iff hdeg hunram σ hσ]
  intro i j
  fin_cases i <;> fin_cases j <;>
  · simp only [torusElem, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    first | exact zero_mem 𝒪[E]
          | exact (valInt_le_one_iff _).mp ha.le
          | (rw [← valInt_le_one_iff, map_inv₀, valInt_gal hdeg hunram σ hσ, ha, inv_one])

lemma unipElem_mem_K_U2 (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) {b : E} (hb : b + σ b = 0) (hbO : b ∈ 𝒪[E]) :
    unipElem σ b hb ∈ K_U2 σ := by
  rw [mem_K_U2_iff hdeg hunram σ hσ]
  intro i j
  fin_cases i <;> fin_cases j <;>
  · simp only [unipElem, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    first | exact one_mem 𝒪[E] | exact zero_mem 𝒪[E] | exact hbO

lemma weylElem_mem_K_U2 (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) :
    weylElem σ ∈ K_U2 σ := by
  rw [mem_K_U2_iff hdeg hunram σ hσ]
  intro i j
  fin_cases i <;> fin_cases j <;>
  · simp only [weylElem, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    first | exact one_mem 𝒪[E] | exact zero_mem 𝒪[E]

lemma weylElem_mul_weylElem {σ : E ≃ₐ[F] E} : weylElem σ * weylElem σ = 1 := by
  apply u2_ext; intro i j
  change ((weylElem σ).1.1 * (weylElem σ).1.1) i j = (1 : Matrix (Fin 2) (Fin 2) E) i j
  fin_cases i <;> fin_cases j <;>
    simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]

/-- Lower-triangular unipotent matrix `w * n(y) * w = ![![1, 0], ![y, 1]]`. -/
lemma lower_unip_entries {σ : E ≃ₐ[F] E} (y : E) (hy : y + σ y = 0) :
    (weylElem σ * unipElem σ y hy * weylElem σ).1.1 0 0 = 1 ∧
    (weylElem σ * unipElem σ y hy * weylElem σ).1.1 0 1 = 0 ∧
    (weylElem σ * unipElem σ y hy * weylElem σ).1.1 1 0 = y ∧
    (weylElem σ * unipElem σ y hy * weylElem σ).1.1 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · change (((weylElem σ).1.1 * (unipElem σ y hy).1.1) * (weylElem σ).1.1) _ _ = _
    simp [weylElem, unipElem, Matrix.mul_apply, Fin.sum_univ_two]

/-- Factorization of any `k ∈ K_U2 σ` with `valInt E (k 0 0) = 1` into `w * n(y) * w * m(a) * n(x)`. -/
lemma K_U2_factor_unit00 (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    {k : U2 σ} (hk : k ∈ K_U2 σ) (ha_unit : valInt E (k.1.1 0 0) = 1) :
    ∃ (a : Eˣ) (x y : E) (hx : x + σ x = 0) (hy : y + σ y = 0),
      (a : E) = k.1.1 0 0 ∧ x = (k.1.1 0 0)⁻¹ * k.1.1 0 1 ∧ y = k.1.1 1 0 * (k.1.1 0 0)⁻¹ ∧
      valInt E (a : E) = 1 ∧ x ∈ 𝒪[E] ∧ y ∈ 𝒪[E] ∧
      k = weylElem σ * unipElem σ y hy * weylElem σ * torusElem σ hdeg a * unipElem σ x hx := by
  have he := u2_entry_eqs k
  have ha0 : k.1.1 0 0 ≠ 0 := by intro h0; rw [h0, map_zero] at ha_unit; exact zero_ne_one ha_unit
  have hσa0 : σ (k.1.1 0 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha0
  let a : Eˣ := Units.mk0 (k.1.1 0 0) ha0
  let x : E := (k.1.1 0 0)⁻¹ * k.1.1 0 1
  let y : E := k.1.1 1 0 * (k.1.1 0 0)⁻¹
  have hx : x + σ x = 0 := by
    simp only [x, map_mul, map_inv₀]
    field_simp [ha0, hσa0]
    linear_combination he.2.2.2.2.1
  have hy : y + σ y = 0 := by
    simp only [y, map_mul, map_inv₀]
    field_simp [ha0, hσa0]
    linear_combination he.1
  have hainv_O : (k.1.1 0 0)⁻¹ ∈ 𝒪[E] := by
    rw [← valInt_le_one_iff, map_inv₀, ha_unit, inv_one]
  have hxO : x ∈ 𝒪[E] := mul_mem hainv_O (hk.1 0 1)
  have hyO : y ∈ 𝒪[E] := mul_mem (hk.1 1 0) hainv_O
  have hk11 : k.1.1 1 1 = y * k.1.1 0 1 + (σ (k.1.1 0 0))⁻¹ := by
    simp only [y]
    field_simp [ha0, hσa0]
    linear_combination k.1.1 0 0 * he.2.2.2.2.2.2 - k.1.1 1 0 * he.2.2.2.2.1
  refine ⟨a, x, y, hx, hy, rfl, rfl, rfl, ha_unit, hxO, hyO, ?_⟩
  have hlu := lower_unip_entries y hy
  apply u2_ext; intro i j
  change k.1.1 i j =
    ((((weylElem σ * unipElem σ y hy * weylElem σ).1.1 * (torusElem σ hdeg a).1.1) *
      (unipElem σ x hx).1.1)) i j
  fin_cases i <;> fin_cases j
  · dsimp only
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      hlu.1, hlu.2.1, hlu.2.2.1, hlu.2.2.2]
    simp only [torusElem, unipElem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, Units.val_mk0, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add]
  · dsimp only
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      hlu.1, hlu.2.1, hlu.2.2.1, hlu.2.2.2]
    simp only [torusElem, unipElem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, x, Units.val_mk0, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [ha0]
  · dsimp only
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      hlu.1, hlu.2.1, hlu.2.2.1, hlu.2.2.2]
    simp only [torusElem, unipElem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, y, Units.val_mk0, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [ha0]
  · dsimp only
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      hlu.1, hlu.2.1, hlu.2.2.1, hlu.2.2.2]
    simp only [torusElem, unipElem, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, x, y, Units.val_mk0, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add]
    rw [hk11]; simp only [y]; field_simp [ha0, hσa0]

/-- Induction principle on `K_U2 σ`: generated by integral torus, integral unipotent, and `weylElem`. -/
lemma K_U2_ind (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (P : U2 σ → Prop)
    (hmul : ∀ g₁ g₂, P g₁ → P g₂ → P (g₁ * g₂))
    (hT : ∀ a : Eˣ, valInt E (a : E) = 1 → P (torusElem σ hdeg a))
    (hN : ∀ (b : E) (hb : b + σ b = 0), b ∈ 𝒪[E] → P (unipElem σ b hb))
    (hW : P (weylElem σ))
    {k : U2 σ} (hk : k ∈ K_U2 σ) : P k := by
  have hcase : ∀ {k' : U2 σ}, k' ∈ K_U2 σ → valInt E (k'.1.1 0 0) = 1 → P k' := by
    intro k' hk' ha_unit
    obtain ⟨a, x, y, hx, hy, _, _, _, ha1, hxO, hyO, heq⟩ :=
      K_U2_factor_unit00 hdeg hunram σ hσ hk' ha_unit
    rw [heq]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hW (hN y hy hyO)) hW) (hT a ha1)) (hN x hx hxO)
  by_cases ha : valInt E (k.1.1 0 0) = 1
  · exact hcase hk ha
  · have hle_a : valInt E (k.1.1 0 0) < 1 :=
      lt_of_le_of_ne ((valInt_le_one_iff _).mpr (hk.1 0 0)) ha
    have hc_unit : valInt E (k.1.1 1 0) = 1 := by
      have hle_c : valInt E (k.1.1 1 0) ≤ 1 := (valInt_le_one_iff _).mpr (hk.1 1 0)
      refine le_antisymm hle_c (not_lt.mp fun hlt_c => ?_)
      have he := (u2_entry_eqs k).2.2.1
      have h1 : valInt E (k.1.1 0 0 * σ (k.1.1 1 1)) < 1 := by
        rw [map_mul, valInt_gal hdeg hunram σ hσ]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((valInt_le_one_iff _).mpr (hk.1 1 1))) hle_a
      have h2 : valInt E (k.1.1 1 0 * σ (k.1.1 0 1)) < 1 := by
        rw [map_mul, valInt_gal hdeg hunram σ hσ]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((valInt_le_one_iff _).mpr (hk.1 0 1))) hlt_c
      have hsum : valInt E (1 : E) < 1 := by
        rw [← he]
        exact lt_of_le_of_lt (valInt_add_le_max _ _) (max_lt h1 h2)
      rw [map_one] at hsum
      exact lt_irrefl 1 hsum
    let k' : U2 σ := weylElem σ * k
    have hk' : k' ∈ K_U2 σ := (K_U2 σ).mul_mem (weylElem_mem_K_U2 hdeg hunram σ hσ) hk
    have hk'00 : k'.1.1 0 0 = k.1.1 1 0 := by
      change ((weylElem σ).1.1 * k.1.1) 0 0 = _
      simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
    have hPk' : P k' := hcase hk' (hk'00.symm ▸ hc_unit)
    have hkeq : k = weylElem σ * k' := by simp [k', ← mul_assoc, weylElem_mul_weylElem]
    rw [hkeq]
    exact hmul _ _ hW hPk'

/-- Iwasawa decomposition `U(W_2) = B * K`. -/
lemma u2_iwasawa (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (g : U2 σ) :
    ∃ (b : Borel σ) (k : K_U2 σ), g = b.1 * k.1 := by
  have hcase : ∀ g' : U2 σ, valInt E (g'.1.1 1 0) ≤ valInt E (g'.1.1 1 1) →
      ∃ (b : Borel σ) (k : K_U2 σ), g' = b.1 * k.1 := by
    intro g' hle
    have he := u2_entry_eqs g'
    have hd0 : g'.1.1 1 1 ≠ 0 := by
      intro hd0
      have hc0 : g'.1.1 1 0 = 0 := by
        rw [hd0, map_zero, nonpos_iff_eq_zero, valInt_eq_zero_iff] at hle; exact hle
      have h1 := he.2.2.2.2.2.2
      rw [hc0, hd0, zero_mul, zero_mul, add_zero] at h1
      exact zero_ne_one h1
    have hσd0 : σ (g'.1.1 1 1) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hd0
    let x : E := g'.1.1 1 0 * (g'.1.1 1 1)⁻¹
    have hx : x + σ x = 0 := by
      simp only [x, map_mul, map_inv₀]
      field_simp [hd0, hσd0]
      linear_combination he.2.2.2.2.2.1
    have hxO : x ∈ 𝒪[E] := by
      rw [← valInt_le_one_iff, map_mul, map_inv₀]
      have hvd : valInt E (g'.1.1 1 1) ≠ 0 := valInt_ne_zero hd0
      calc valInt E (g'.1.1 1 0) * (valInt E (g'.1.1 1 1))⁻¹
          ≤ valInt E (g'.1.1 1 1) * (valInt E (g'.1.1 1 1))⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hvd
    let k : U2 σ := weylElem σ * unipElem σ x hx * weylElem σ
    have hk : k ∈ K_U2 σ :=
      (K_U2 σ).mul_mem ((K_U2 σ).mul_mem (weylElem_mem_K_U2 hdeg hunram σ hσ)
        (unipElem_mem_K_U2 hdeg hunram σ hσ hx hxO)) (weylElem_mem_K_U2 hdeg hunram σ hσ)
    have hkinv : k⁻¹ = weylElem σ * unipElem σ (-x) (by rw [map_neg]; linear_combination -hx) * weylElem σ := by
      apply u2_ext; intro i j
      have hlu := lower_unip_entries x hx
      have hlu' := lower_unip_entries (-x) (by rw [map_neg]; linear_combination -hx)
      have hinv := u2_inv_entries k
      have hσx : σ x = -x := eq_neg_of_add_eq_zero_right (add_comm x (σ x) ▸ hx)
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue]; rw [hinv.1, hlu.2.2.2, map_one, hlu'.1]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]; rw [hinv.2.1, hlu.2.1, map_zero, hlu'.2.1]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
        conv_lhs => rw [hinv.2.2.1, hlu.2.2.1, hσx]
        rw [hlu'.2.2.1]
      · simp only [Fin.mk_one, Fin.isValue]; rw [hinv.2.2.2, hlu.1, map_one, hlu'.2.2.2]
    have hb : g' * k⁻¹ ∈ Borel σ := by
      change (g'.1.1 * k⁻¹.1.1) 1 0 = 0
      rw [hkinv]
      have hlu' := lower_unip_entries (-x) (by rw [map_neg]; linear_combination -hx)
      rw [Matrix.mul_apply, Fin.sum_univ_two, hlu'.1, hlu'.2.2.1]
      simp only [x]; field_simp [hd0]; ring
    exact ⟨⟨g' * k⁻¹, hb⟩, ⟨k, hk⟩, by simp⟩
  by_cases hle : valInt E (g.1.1 1 0) ≤ valInt E (g.1.1 1 1)
  · exact hcase g hle
  · let g' : U2 σ := g * weylElem σ
    have hg'10 : g'.1.1 1 0 = g.1.1 1 1 := by
      change (g.1.1 * (weylElem σ).1.1) 1 0 = _
      simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
    have hg'11 : g'.1.1 1 1 = g.1.1 1 0 := by
      change (g.1.1 * (weylElem σ).1.1) 1 1 = _
      simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨b, k, hbk⟩ := hcase g' (by rw [hg'10, hg'11]; exact le_of_lt (not_le.mp hle))
    refine ⟨b, ⟨k.1 * weylElem σ, (K_U2 σ).mul_mem k.2 (weylElem_mem_K_U2 hdeg hunram σ hσ)⟩, ?_⟩
    calc g = g' * weylElem σ := by simp [g', mul_assoc, weylElem_mul_weylElem]
      _ = b.1 * (k.1 * weylElem σ) := by rw [hbk, mul_assoc]

/-- Principal congruence subgroup `K_r = { g ∈ K_U2 σ | g ≡ 1 mod ballK E r }`. -/
def congSubgroup (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (r : ℕ) : Subgroup (U2 σ) where
  carrier := { g | g ∈ K_U2 σ ∧ ∀ i j : Fin 2, (g.1.1 - 1) i j ∈ ballK E (r : ℤ) }
  one_mem' := ⟨(K_U2 σ).one_mem, fun i j => by
    change ((1 : Matrix (Fin 2) (Fin 2) E) - 1) i j ∈ ballK E (r : ℤ)
    simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨(K_U2 σ).mul_mem ha.1 hb.1, fun i j => ?_⟩
    change (a.1.1 * b.1.1 - 1) i j ∈ ballK E (r : ℤ)
    have hdecomp : a.1.1 * b.1.1 - 1 = (a.1.1 - 1) * b.1.1 + (b.1.1 - 1) := by noncomm_ring
    rw [hdecomp, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hmulO : ∀ k : Fin 2, (a.1.1 - 1) i k * b.1.1 k j ∈ ballK E (r : ℤ) := fun k => by
      simpa using mul_mem_ballK (ha.2 i k) ((mem_ballK_zero_iff _).mpr (hb.1.1 k j))
    exact add_mem (add_mem (hmulO 0) (hmulO 1)) (hb.2 i j)
  inv_mem' := by
    intro a ha
    refine ⟨(K_U2 σ).inv_mem ha.1, fun i j => ?_⟩
    have hi := u2_inv_entries a
    have hσ_ball : ∀ x : E, x ∈ ballK E (r : ℤ) → σ x ∈ ballK E (r : ℤ) := fun x hx => by
      rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hx
    change a⁻¹.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ ballK E (r : ℤ)
    fin_cases i <;> fin_cases j
    · simp only [hi.1, Matrix.one_apply_eq, Fin.zero_eta, Fin.isValue]
      have h1 := hσ_ball _ (ha.2 1 1)
      simpa [map_sub, map_one] using h1
    · simp only [hi.2.1, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), sub_zero,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
      have h1 := hσ_ball _ (ha.2 0 1)
      simpa [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] using h1
    · simp only [hi.2.2.1, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
      have h1 := hσ_ball _ (ha.2 1 0)
      simpa [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] using h1
    · simp only [hi.2.2.2, Matrix.one_apply_eq, Fin.mk_one, Fin.isValue]
      have h1 := hσ_ball _ (ha.2 0 0)
      simpa [map_sub, map_one] using h1

lemma congSubgroup_le_K_U2 (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (r : ℕ) :
    congSubgroup hdeg hunram σ hσ r ≤ K_U2 σ := fun _ hg => hg.1

lemma isOpen_congSubgroup (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (r : ℕ) :
    IsOpen (congSubgroup hdeg hunram σ hσ r : Set (U2 σ)) := by
  have hset : (congSubgroup hdeg hunram σ hσ r : Set (U2 σ)) =
      ⋂ i : Fin 2, ⋂ j : Fin 2,
        ((fun g : U2 σ => g.1.1 i j) ⁻¹' (ballK E 0 : Set E) ∩
         (fun g : U2 σ => g.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) E) i j) ⁻¹' (ballK E (r : ℤ) : Set E)) := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    change (g ∈ K_U2 σ ∧ ∀ i j, (g.1.1 - 1) i j ∈ ballK E (r : ℤ)) ↔ _
    rw [mem_K_U2_iff hdeg hunram σ hσ]
    simp only [mem_ballK_zero_iff, Matrix.sub_apply]
    constructor
    · intro h i j; exact ⟨h.1 i j, h.2 i j⟩
    · intro h; exact ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have hcont_mat : Continuous (fun g : U2 σ => (g.1.1 : Fin 2 → Fin 2 → E)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hcont : Continuous (fun g : U2 σ => g.1.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hcont_mat)
  exact ((isOpen_ballK (K := E) 0).preimage hcont).inter
    ((isOpen_ballK (K := E) (r : ℤ)).preimage (hcont.sub continuous_const))

lemma exists_congSubgroup_le_of_isOpen (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (U : Subgroup (U2 σ)) (hU : IsOpen (U : Set (U2 σ))) :
    ∃ r : ℕ, 1 ≤ r ∧ congSubgroup hdeg hunram σ hσ r ≤ U := by
  have hnhds : (U : Set (U2 σ)) ∈ nhds (1 : U2 σ) := hU.mem_nhds U.one_mem
  have htop : (nhds (1 : U2 σ)) = Filter.comap (fun g : U2 σ => (g.1.1, MulOpposite.op g⁻¹.1.1))
      (nhds ((1 : Matrix (Fin 2) (Fin 2) E), MulOpposite.op (1 : Matrix (Fin 2) (Fin 2) E))) := by
    rw [nhds_induced, nhds_induced, Filter.comap_comap]
    have hfun : (Units.embedProduct (Matrix (Fin 2) (Fin 2) E) ∘ Subtype.val : U2 σ → _) =
        (fun g : U2 σ => (g.1.1, MulOpposite.op g⁻¹.1.1)) := funext fun _ => rfl
    rw [hfun]
    rfl
  rw [htop, Filter.mem_comap] at hnhds
  rcases hnhds with ⟨t, ht, hsub⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at ht
  rcases ht with ⟨s₁, hs₁, s₂, hs₂, hs12⟩
  have hs₂' : (MulOpposite.op ⁻¹' s₂ : Set (Matrix (Fin 2) (Fin 2) E)) ∈
      nhds (1 : Matrix (Fin 2) (Fin 2) E) :=
    MulOpposite.continuous_op.continuousAt hs₂
  have hmat : ∀ (s : Set (Fin 2 → Fin 2 → E)),
      s ∈ nhds (fun i j : Fin 2 => if i = j then (1 : E) else 0) →
      ∃ r : ℕ, ∀ A : Matrix (Fin 2) (Fin 2) E, (∀ i j, (A - 1) i j ∈ ballK E (r : ℤ)) → A ∈ s := by
    intro s hs
    rw [nhds_pi, Filter.mem_pi] at hs
    rcases hs with ⟨I, _, t_row, ht_row, hsub_row⟩
    have hrow : ∀ i : Fin 2, ∃ r_i : ℕ, ∀ v : Fin 2 → E,
        (∀ j, v j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ ballK E (r_i : ℤ)) → v ∈ t_row i := by
      intro i
      have hti := ht_row i
      rw [nhds_pi, Filter.mem_pi] at hti
      rcases hti with ⟨J, _, t_col, ht_col, hsub_col⟩
      have hcol : ∀ j : Fin 2, ∃ r_j : ℕ,
          ∀ x : E, x - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ ballK E (r_j : ℤ) → x ∈ t_col j := by
        intro j
        have hshift : (fun z : E => z + (1 : Matrix (Fin 2) (Fin 2) E) i j) ⁻¹' t_col j ∈ nhds (0 : E) := by
          have hc : Continuous (fun z : E => z + (1 : Matrix (Fin 2) (Fin 2) E) i j) :=
            continuous_id.add continuous_const
          exact hc.continuousAt.preimage_mem_nhds (by
            simpa [zero_add, Matrix.one_apply] using ht_col j)
        obtain ⟨n, hn⟩ := exists_ballK_subset_nhds hshift
        refine ⟨n, fun x hx => ?_⟩
        have hmem := hn hx
        simpa [sub_add_cancel] using hmem
      choose r_j hr_j using hcol
      refine ⟨max (r_j 0) (r_j 1), fun v hv => hsub_col fun j _ => ?_⟩
      fin_cases j
      · exact hr_j 0 _ (ballK_anti (by omega) (hv 0))
      · exact hr_j 1 _ (ballK_anti (by omega) (hv 1))
    choose r_i hr_i using hrow
    refine ⟨max (r_i 0) (r_i 1), fun A hA => hsub_row fun i _ => ?_⟩
    fin_cases i
    · exact hr_i 0 (A 0) (fun j => ballK_anti (by omega) (hA 0 j))
    · exact hr_i 1 (A 1) (fun j => ballK_anti (by omega) (hA 1 j))
  have hs₁' : (s₁ : Set (Fin 2 → Fin 2 → E)) ∈ nhds (fun i j : Fin 2 => if i = j then (1 : E) else 0) := hs₁
  have hs₂_pi : (MulOpposite.op ⁻¹' s₂ : Set (Fin 2 → Fin 2 → E)) ∈
      nhds (fun i j : Fin 2 => if i = j then (1 : E) else 0) := hs₂'
  obtain ⟨r₁, hr₁⟩ := hmat s₁ hs₁'
  obtain ⟨r₂, hr₂⟩ := hmat (MulOpposite.op ⁻¹' s₂) hs₂_pi
  refine ⟨max (max r₁ r₂) 1, by omega, fun g hg => ?_⟩
  have hg1 : g.1.1 ∈ s₁ := hr₁ g.1.1 (fun i j => ballK_anti (by omega) (hg.2 i j))
  have hginv := (congSubgroup hdeg hunram σ hσ (max (max r₁ r₂) 1)).inv_mem hg
  have hg2 : MulOpposite.op g⁻¹.1.1 ∈ s₂ := hr₂ g⁻¹.1.1 (fun i j => ballK_anti (by omega) (hginv.2 i j))
  exact hsub (hs12 ⟨hg1, hg2⟩)

lemma congSubgroup_finite_index (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl) (r : ℕ) :
    Finite (K_U2 σ ⧸ (congSubgroup hdeg hunram σ hσ r).subgroupOf (K_U2 σ)) := by
  let Q := ballK E 0 ⧸ (ballK E (r : ℤ)).addSubgroupOf (ballK E 0)
  have hfc := ballK_quot_finite_and_card E 0 r
  haveI : Finite Q := by simpa [Q] using hfc.1
  let H := (congSubgroup hdeg hunram σ hσ r).subgroupOf (K_U2 σ)
  let φ : K_U2 σ ⧸ H → (Fin 2 → Fin 2 → Q) := fun q =>
    Quotient.liftOn' q
      (fun k i j => QuotientAddGroup.mk (s := (ballK E (r : ℤ)).addSubgroupOf (ballK E 0))
        ⟨k.1.1.1 i j, (mem_ballK_zero_iff _).mpr (k.2.1 i j)⟩)
      (fun k₁ k₂ hk => by
        have hmem : k₁⁻¹ * k₂ ∈ H := (QuotientGroup.leftRel_apply).mp hk
        ext i j
        have hdiff : k₂.1.1.1 i j - k₁.1.1.1 i j ∈ ballK E (r : ℤ) := by
          have hmul : k₂.1.1.1 - k₁.1.1.1 = k₁.1.1.1 * ((k₁⁻¹ * k₂).1.1.1 - 1) := by
            have : k₁.1.1.1 * (k₁⁻¹ * k₂).1.1.1 = k₂.1.1.1 := by
              change (k₁ * (k₁⁻¹ * k₂)).1.1.1 = k₂.1.1.1; simp
            rw [mul_sub, mul_one, this]
          rw [← Matrix.sub_apply, hmul, Matrix.mul_apply, Fin.sum_univ_two]
          have hterm : ∀ l : Fin 2, k₁.1.1.1 i l * ((k₁⁻¹ * k₂).1.1.1 - 1) l j ∈ ballK E (r : ℤ) :=
            fun l => by simpa using mul_mem_ballK ((mem_ballK_zero_iff _).mpr (k₁.2.1 i l)) (hmem.2 l j)
          exact add_mem (hterm 0) (hterm 1)
        exact QuotientAddGroup.eq.mpr (by
          change -k₁.1.1.1 i j + k₂.1.1.1 i j ∈ ballK E (r : ℤ)
          simpa [sub_eq_add_neg, add_comm] using hdiff))
  have hinj : Function.Injective φ := by
    intro q₁ q₂ heq
    obtain ⟨k₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨k₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    apply QuotientGroup.eq.mpr
    refine ⟨(K_U2 σ).mul_mem ((K_U2 σ).inv_mem k₁.2) k₂.2, fun i j => ?_⟩
    have hdiff : ∀ l m : Fin 2, (k₂.1.1.1 - k₁.1.1.1) l m ∈ ballK E (r : ℤ) := fun l m => by
      have hlm : QuotientAddGroup.mk (s := (ballK E (r : ℤ)).addSubgroupOf (ballK E 0))
          ⟨k₁.1.1.1 l m, (mem_ballK_zero_iff _).mpr (k₁.2.1 l m)⟩ =
          QuotientAddGroup.mk ⟨k₂.1.1.1 l m, (mem_ballK_zero_iff _).mpr (k₂.2.1 l m)⟩ :=
        congrFun (congrFun heq l) m
      have h1 : -(⟨k₁.1.1.1 l m, (mem_ballK_zero_iff _).mpr (k₁.2.1 l m)⟩ : ballK E 0) +
          ⟨k₂.1.1.1 l m, (mem_ballK_zero_iff _).mpr (k₂.2.1 l m)⟩ ∈
          (ballK E (r : ℤ)).addSubgroupOf (ballK E 0) := QuotientAddGroup.eq.mp hlm
      have h2 : -k₁.1.1.1 l m + k₂.1.1.1 l m ∈ ballK E (r : ℤ) := h1
      simpa [sub_eq_add_neg, add_comm] using h2
    have hdecomp : (k₁⁻¹ * k₂).1.1.1 - 1 = k₁⁻¹.1.1.1 * (k₂.1.1.1 - k₁.1.1.1) := by
      have h1 : k₁⁻¹.1.1.1 * k₁.1.1.1 = 1 := by
        change (k₁⁻¹ * k₁).1.1.1 = (1 : Matrix (Fin 2) (Fin 2) E); simp
      rw [mul_sub, h1]
      rfl
    change ((k₁⁻¹ * k₂).1.1.1 - 1) i j ∈ ballK E (r : ℤ)
    rw [hdecomp, Matrix.mul_apply, Fin.sum_univ_two]
    have hterm : ∀ l : Fin 2, k₁⁻¹.1.1.1 i l * (k₂.1.1.1 - k₁.1.1.1) l j ∈ ballK E (r : ℤ) :=
      fun l => by simpa using mul_mem_ballK ((mem_ballK_zero_iff _).mpr (k₁.2.2 i l)) (hdiff l j)
    exact add_mem (hterm 0) (hterm 1)
  exact Finite.of_injective φ hinj

/-- Every Schwartz function is fixed by `congSubgroup r` for sufficiently large `r`. -/
lemma exists_congSubgroup_fixes_schwartz (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω) (f : Schwartz E) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ g ∈ congSubgroup hdeg hunram σ hσ r, Ω g f = f := by
  obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
  let r : ℕ := 2 * max M N + 1
  refine ⟨r, by omega, fun k hk => ?_⟩
  have h10 : k.1.1 0 0 - 1 ∈ ballK E (r : ℤ) := by simpa using hk.2 0 0
  have ha_unit : valInt E (k.1.1 0 0) = 1 := by
    have hlt : valInt E (k.1.1 0 0 - 1) < 1 :=
      lt_of_le_of_lt h10 (WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
    have : k.1.1 0 0 = 1 + (k.1.1 0 0 - 1) := by ring
    rw [this, valInt_add_eq_left (by rw [map_one]; exact hlt), map_one]
  obtain ⟨a, x, y, hx, hy, ha_eq, hx_eq, hy_eq, ha1, _, _, hfac⟩ :=
    K_U2_factor_unit00 hdeg hunram σ hσ hk.1 ha_unit
  have hx_ball : x ∈ ballK E (r : ℤ) := by
    rw [hx_eq]
    have hainv : (k.1.1 0 0)⁻¹ ∈ ballK E 0 := by
      rw [mem_ballK_zero_iff, ← valInt_le_one_iff, map_inv₀, ha_unit, inv_one]
    have h01 : k.1.1 0 1 ∈ ballK E (r : ℤ) := by simpa using hk.2 0 1
    simpa using mul_mem_ballK hainv h01
  have hy_ball : y ∈ ballK E (r : ℤ) := by
    rw [hy_eq]
    have hainv : (k.1.1 0 0)⁻¹ ∈ ballK E 0 := by
      rw [mem_ballK_zero_iff, ← valInt_le_one_iff, map_inv₀, ha_unit, inv_one]
    have h10' : k.1.1 1 0 ∈ ballK E (r : ℤ) := by simpa using hk.2 1 0
    simpa using mul_mem_ballK h10' hainv
  have hN_fixes : ∀ (g : Schwartz E) (Mg : ℕ) (b : E) (hb : b + σ b = 0),
      (∀ z, z ∉ ballK E (-(Mg : ℤ)) → g.1 z = 0) → b ∈ ballK E (2 * (Mg : ℤ)) →
      Ω (unipElem σ b hb) g = g := by
    intro g Mg b hb hsg hb_ball
    apply Subtype.ext; ext z
    rw [hΩ.2.1 b hb g z]
    by_cases hz : z ∈ ballK E (-(Mg : ℤ))
    · have hst := skew_trace_eq hdeg hunram σ hσ δ hδ_skew hδ_unit hb
      rw [hst.2.1 z]
      have harg : ((2 : F)⁻¹ * Algebra.trace F E (δ * b)) * Algebra.norm F z ∈ 𝒪[F] := by
        rw [← valInt_le_one_iff, ← hunram, map_mul, hst.1,
          (trace_and_norm_eq hdeg σ hσ δ hδ_skew
            (by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit) z).2]
        have hσz : σ z ∈ ballK E (-(Mg : ℤ)) := by
          rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hz
        have hδO : δ ∈ ballK E 0 := (mem_ballK_zero_iff _).mpr ((valInt_le_one_iff _).mp hδ_unit.le)
        have hprod : δ * b * (z * σ z) ∈ ballK E 0 :=
          ballK_anti (by omega) (mul_mem_ballK (mul_mem_ballK hδO hb_ball) (mul_mem_ballK hz hσz))
        exact (valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp hprod)
      rw [hψ_triv _ harg, one_mul]
    · rw [hsg z hz, mul_zero]
  have hNx : Ω (unipElem σ x hx) f = f := hN_fixes f M x hx hs (ballK_anti (by omega) hx_ball)
  have hTa : Ω (torusElem σ hdeg a) f = f := by
    apply Subtype.ext; ext z
    rw [hΩ.1 a f z, hγ_unram a ha1, one_mul]
    have habs : absVal E (a : E) = 1 := by
      rw [absVal_eq_zpow a.ne_zero, intLog_eq_zero_of_valInt_eq_one ha1, zpow_zero]
    rw [habs, Real.sqrt_one, Complex.ofReal_one, one_mul]
    have hσa1 : σ (a : E) - 1 ∈ ballK E (r : ℤ) := by
      have : σ (a : E) - 1 = σ ((a : E) - 1) := by rw [map_sub, map_one]
      rw [this, mem_ballK_iff, valInt_gal hdeg hunram σ hσ, ha_eq]
      exact h10
    by_cases hz : z ∈ ballK E (-(M : ℤ))
    · have hdiff : (σ (a : E) - 1) * z ∈ ballK E (N : ℤ) :=
        ballK_anti (by omega) (mul_mem_ballK hσa1 hz)
      have heq : σ (a : E) * z = z + (σ (a : E) - 1) * z := by ring
      rw [heq, hi z _ hdiff]
    · have hσaz : σ (a : E) * z ∉ ballK E (-(M : ℤ)) := by
        intro hmem
        apply hz
        rw [mem_ballK_iff] at hmem ⊢
        rwa [map_mul, valInt_gal hdeg hunram σ hσ, ha1, one_mul] at hmem
      rw [hs _ hσaz, hs z hz]
  have hhat := fourierFun_support_and_inv hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
    f.1 M N hs hi
  have hWf_eq : Ω (weylElem σ) f =
      fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit f := by
    apply Subtype.ext; ext z; exact hΩ.2.2 f z
  have hNyWf : Ω (unipElem σ y hy) (Ω (weylElem σ) f) = Ω (weylElem σ) f := by
    apply hN_fixes (Ω (weylElem σ) f) N y hy
    · intro z hz; rw [hWf_eq]; exact hhat.1 z hz
    · exact ballK_anti (by omega) hy_ball
  rw [hfac, map_mul, map_mul, map_mul, map_mul]
  change Ω (weylElem σ) (Ω (unipElem σ y hy) (Ω (weylElem σ)
    (Ω (torusElem σ hdeg a) (Ω (unipElem σ x hx) f)))) = f
  rw [hNx, hTa, hNyWf]
  have hww : Ω (weylElem σ) (Ω (weylElem σ) f) = f := by
    change (Ω (weylElem σ) * Ω (weylElem σ)) f = f
    rw [← map_mul, weylElem_mul_weylElem, map_one]; rfl
  exact hww

/-- `K`-averaging operator on vectors fixed by `congSubgroup r`. -/
noncomputable def avgK (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ (U2 σ) V) (r : ℕ) (v : V) : V :=
  letI : Finite (K_U2 σ ⧸ (congSubgroup hdeg hunram σ hσ r).subgroupOf (K_U2 σ)) :=
    congSubgroup_finite_index hdeg hunram σ hσ r
  letI : Fintype (K_U2 σ ⧸ (congSubgroup hdeg hunram σ hσ r).subgroupOf (K_U2 σ)) :=
    Fintype.ofFinite _
  ((Fintype.card (K_U2 σ ⧸ (congSubgroup hdeg hunram σ hσ r).subgroupOf (K_U2 σ)) : ℂ)⁻¹) •
    ∑ q : K_U2 σ ⧸ (congSubgroup hdeg hunram σ hσ r).subgroupOf (K_U2 σ), ρ (Quotient.out q).1 v

lemma avgK_mem (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {ρ : Representation ℂ (U2 σ) V} (U : Subrepresentation ρ) (r : ℕ) {v : V} (hv : v ∈ U) :
    avgK hdeg hunram σ hσ ρ r v ∈ U := by
  unfold avgK
  refine U.toSubmodule.smul_mem _ (U.toSubmodule.sum_mem fun q _ => ?_)
  exact U.apply_mem_toSubmodule _ hv

lemma avgK_K_fixed (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ (U2 σ) V) (r : ℕ) {v : V}
    (hfix : ∀ g ∈ congSubgroup hdeg hunram σ hσ r, ρ g v = v) (k : K_U2 σ) :
    ρ k.1 (avgK hdeg hunram σ hσ ρ r v) = avgK hdeg hunram σ hσ ρ r v := by
  unfold avgK
  let H := (congSubgroup hdeg hunram σ hσ r).subgroupOf (K_U2 σ)
  haveI : Finite (K_U2 σ ⧸ H) := congSubgroup_finite_index hdeg hunram σ hσ r
  letI : Fintype (K_U2 σ ⧸ H) := Fintype.ofFinite _
  rw [map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (MulAction.toPerm k) _ _ (fun q => ?_)
  have hrel : (Quotient.out (k • q))⁻¹ * (k * Quotient.out q) ∈ H := by
    rw [← QuotientGroup.eq]
    have h1 : QuotientGroup.mk (s := H) (k * Quotient.out q) = k • q := by
      change k • QuotientGroup.mk (s := H) (Quotient.out q) = k • q
      rw [QuotientGroup.out_eq']
    rw [QuotientGroup.out_eq', h1]
  have hmul : k.1 * (Quotient.out q).1 =
      (Quotient.out (k • q)).1 * ((Quotient.out (k • q))⁻¹ * (k * Quotient.out q)).1 := by
    have : k * Quotient.out q = Quotient.out (k • q) * ((Quotient.out (k • q))⁻¹ * (k * Quotient.out q)) := by
      group
    exact congrArg Subtype.val this
  change ρ k.1 (ρ (Quotient.out q).1 v) = ρ (Quotient.out (k • q)).1 v
  have hrel' : ((Quotient.out (k • q))⁻¹ * (k * Quotient.out q)).1 ∈
      congSubgroup hdeg hunram σ hσ r := hrel
  rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply, hfix _ hrel']

lemma avgK_map (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    {V W : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    {ρ : Representation ℂ (U2 σ) V} {τ : Representation ℂ (U2 σ) W}
    (Φ : Representation.IntertwiningMap ρ τ) (r : ℕ) (v : V) :
    Φ (avgK hdeg hunram σ hσ ρ r v) = avgK hdeg hunram σ hσ τ r (Φ v) := by
  unfold avgK
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have h := congrArg (fun L : V →ₗ[ℂ] W => L v) (Φ.isIntertwining' (Quotient.out q).1)
  exact h

lemma avgK_eq_self_of_K_fixed (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ (U2 σ) V) (r : ℕ) {v : V}
    (hK : ∀ k : K_U2 σ, ρ k.1 v = v) :
    avgK hdeg hunram σ hσ ρ r v = v := by
  unfold avgK
  let H := (congSubgroup hdeg hunram σ hσ r).subgroupOf (K_U2 σ)
  haveI : Finite (K_U2 σ ⧸ H) := congSubgroup_finite_index hdeg hunram σ hσ r
  letI : Fintype (K_U2 σ ⧸ H) := Fintype.ofFinite _
  have hne : (Fintype.card (K_U2 σ ⧸ H) : ℂ) ≠ 0 := by
    have hpos : 0 < Fintype.card (K_U2 σ ⧸ H) := Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  have hconst : ∀ q : K_U2 σ ⧸ H, ρ (Quotient.out q).1 v = v := fun q => hK (Quotient.out q)
  simp_rw [hconst, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The spherical Schwartz function `φ₀ = 1_{𝒪[E]}`. -/
noncomputable def phi0 (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : Schwartz E :=
  open Classical in
  ⟨fun y => if y ∈ 𝒪[E] then (1 : ℂ) else 0, by
    rw [mem_schwartz_iff]
    refine ⟨0, 0, fun y hy => if_neg (by simpa [mem_ballK_zero_iff] using hy), fun y z hz => ?_⟩
    have hzO : z ∈ 𝒪[E] := (mem_ballK_zero_iff _).mp hz
    have hiff : y + z ∈ 𝒪[E] ↔ y ∈ 𝒪[E] :=
      ⟨fun h => by
        have hy : y = (y + z) - z := by ring
        rw [hy]; exact sub_mem h hzO,
       fun h => add_mem h hzO⟩
    by_cases hy : y ∈ 𝒪[E]
    · rw [if_pos (hiff.mpr hy), if_pos hy]
    · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy]⟩

lemma phi0_apply_zero : (phi0 E).1 0 = 1 := by
  classical
  change (if (0 : E) ∈ 𝒪[E] then (1 : ℂ) else 0) = 1
  simp [zero_mem]

lemma phi0_ne_zero : phi0 E ≠ 0 := by
  intro h0
  have := congrArg (fun f : Schwartz E => f.1 0) h0
  rw [phi0_apply_zero] at this
  exact one_ne_zero this

lemma phi0_K_fixed (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω) (k : K_U2 σ) :
    Ω k.1 (phi0 E) = phi0 E := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  refine K_U2_ind hdeg hunram σ hσ (fun g => Ω g (phi0 E) = phi0 E)
    (fun g₁ g₂ h₁ h₂ => by rw [map_mul, Module.End.mul_apply, h₂, h₁])
    (fun a ha1 => ?_) (fun b hb hbO => ?_) ?_ k.2
  · apply Subtype.ext; ext y
    rw [hΩ.1 a (phi0 E) y, hγ_unram a ha1, one_mul]
    have habs : absVal E (a : E) = 1 := by
      rw [absVal_eq_zpow a.ne_zero, intLog_eq_zero_of_valInt_eq_one ha1, zpow_zero]
    rw [habs, Real.sqrt_one, Complex.ofReal_one, one_mul]
    change (if σ (a : E) * y ∈ 𝒪[E] then (1 : ℂ) else 0) = if y ∈ 𝒪[E] then 1 else 0
    have hiff : σ (a : E) * y ∈ 𝒪[E] ↔ y ∈ 𝒪[E] := by
      rw [← valInt_le_one_iff, ← valInt_le_one_iff, map_mul, valInt_gal hdeg hunram σ hσ, ha1, one_mul]
    simp [hiff]
  · apply Subtype.ext; ext y
    rw [hΩ.2.1 b hb (phi0 E) y]
    change ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) *
        (if y ∈ 𝒪[E] then (1 : ℂ) else 0) = if y ∈ 𝒪[E] then 1 else 0
    by_cases hy : y ∈ 𝒪[E]
    · rw [if_pos hy, mul_one]
      have hst := skew_trace_eq hdeg hunram σ hσ δ hδ_skew hδ_unit hb
      rw [hst.2.1 y]
      apply hψ_triv
      rw [← valInt_le_one_iff, ← hunram, map_mul, hst.1,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y).2, map_mul, map_mul, map_mul,
        hδ_unit, one_mul, valInt_gal hdeg hunram σ hσ]
      exact mul_le_one' ((valInt_le_one_iff _).mpr hbO)
        (mul_le_one' ((valInt_le_one_iff _).mpr hy) ((valInt_le_one_iff _).mpr hy))
    · rw [if_neg hy, mul_zero]
  · apply Subtype.ext; ext y
    rw [hΩ.2.2 (phi0 E) y]
    change haarIntegral E (fun z => (if z ∈ 𝒪[E] then (1 : ℂ) else 0) *
        ψ (-Algebra.trace F E (δ * y * σ z))) = if y ∈ 𝒪[E] then (1 : ℂ) else 0
    by_cases hy : y ∈ 𝒪[E]
    · rw [if_pos hy]
      have hfun : (fun z : E => (if z ∈ 𝒪[E] then (1 : ℂ) else 0) *
            ψ (-Algebra.trace F E (δ * y * σ z))) =
          (fun z => if z ∈ ballK E 0 then (1 : ℂ) else 0) := by
        ext z
        by_cases hz : z ∈ 𝒪[E]
        · have hz0 : z ∈ ballK E 0 := (mem_ballK_zero_iff _).mpr hz
          have h1 : ψ (Algebra.trace F E (δ * y * σ z)) = 1 :=
            (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit 0 y).mpr
              ((mem_ballK_zero_iff _).mpr hy) z hz0
          rw [if_pos hz, if_pos hz0, one_mul, AddChar.map_neg_eq_inv, h1, inv_one]
        · have hz0 : z ∉ ballK E 0 := fun h => hz ((mem_ballK_zero_iff _).mp h)
          rw [if_neg hz, if_neg hz0, zero_mul]
      rw [hfun, haarIntegral_indicator_ballE 0]
      simp
    · rw [if_neg hy]
      have hy0 : y ≠ 0 := fun h0 => hy (h0 ▸ zero_mem 𝒪[E])
      let K : ℕ := (intLog E y).toNat
      have hyK : y ∈ ballK E (-(K : ℤ)) := by
        rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
        omega
      let Q := ballK E (-(0 : ℕ)) ⧸ (ballK E (K : ℤ)).addSubgroupOf (ballK E (-(0 : ℕ)))
      have hfc := ballK_quot_finite_and_card E (-(0 : ℕ)) (0 + K)
      have hadd0 : -((0 : ℕ) : ℤ) + (((0 + K : ℕ) : ℤ)) = (K : ℤ) := by omega
      rw [hadd0] at hfc
      have : Finite Q := hfc.1
      haveI : Fintype Q := Fintype.ofFinite Q
      rw [haarIntegral_eq_finset_sum _ 0 K
          (fun z hz => by
            have hzO : z ∉ 𝒪[E] := fun h => hz (by simpa [mem_ballK_zero_iff] using h)
            simp [hzO])
          (fun z w hw => by
            have hwO : w ∈ 𝒪[E] := (mem_ballK_zero_iff _).mp (ballK_anti (by omega) hw)
            have hiff : z + w ∈ 𝒪[E] ↔ z ∈ 𝒪[E] :=
              ⟨fun h => by
                have hz : z = (z + w) - w := by ring
                rw [hz]; exact sub_mem h hwO,
               fun h => add_mem h hwO⟩
            rw [map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul,
              AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv]
            have h1 : ψ (Algebra.trace F E (δ * y * σ w)) = 1 :=
              (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit K y).mpr
                hyK w hw
            rw [h1, inv_one, mul_one, ← AddChar.map_neg_eq_inv]
            simp [hiff])]
      let χ₀ : AddChar (ballK E (-(0 : ℕ))) ℂ :=
        { toFun := fun z => ψ (-Algebra.trace F E (δ * y * σ z.1))
          map_zero_eq_one' := by simp
          map_add_eq_mul' := fun z₁ z₂ => by
            change ψ (-Algebra.trace F E (δ * y * σ (z₁.1 + z₂.1))) = _
            rw [map_add, mul_add, map_add, neg_add, AddChar.map_add_eq_mul] }
      let χ : AddChar Q ℂ := liftAddChar _ χ₀ (fun z hz => by
        change ψ (-Algebra.trace F E (δ * y * σ z.1)) = 1
        rw [AddChar.map_neg_eq_inv, inv_eq_one]
        exact (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit K y).mpr
          hyK z.1 hz)
      have hterm : ∀ q : Q, (if (Quotient.out q).1 ∈ 𝒪[E] then (1 : ℂ) else 0) *
            ψ (-Algebra.trace F E (δ * y * σ (Quotient.out q).1)) = χ q := by
        intro q
        have hmem : (Quotient.out q).1 ∈ 𝒪[E] := (mem_ballK_zero_iff _).mp (by simpa using (Quotient.out q).2)
        rw [if_pos hmem, one_mul]
        conv_rhs => rw [← QuotientAddGroup.out_eq' q]
        rfl
      simp_rw [hterm]
      rw [addChar_sum_orthog χ, if_neg]
      · simp
      · intro hall
        apply hy
        have hball : y ∈ ballK E 0 :=
          (dual_lattice_ballE hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit 0 y).mp
            (fun z hz => by
              have hz' : z ∈ ballK E (-(0 : ℕ)) := by simpa using hz
              have h1 := hall (QuotientAddGroup.mk ⟨z, hz'⟩)
              change ψ (-Algebra.trace F E (δ * y * σ z)) = 1 at h1
              rwa [AddChar.map_neg_eq_inv, inv_eq_one] at h1)
        exact (mem_ballK_zero_iff _).mp hball

/-- Every `K`-fixed Schwartz function is a scalar multiple of `φ₀ = 1_{𝒪[E]}`. -/
lemma weil_K_fixed_eq_span_phi0 (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω)
    (f : Schwartz E) (hf : ∀ k : K_U2 σ, Ω k.1 f = f) :
    f = f.1 0 • phi0 E := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  have hσδ : σ δ = -δ := eq_neg_of_add_eq_zero_right (add_comm δ (σ δ) ▸ hδ_skew)
  have hδinvO : δ⁻¹ ∈ 𝒪[E] := by rw [← valInt_le_one_iff, map_inv₀, hδ_unit, inv_one]
  -- Step 1: f is supported in 𝒪[E] by unipotent invariance!
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hsupp0 : ∀ y : E, y ∉ ballK E 0 → f.1 y = 0 := by
    intro y hy
    by_contra hne
    have htriv_N : ∀ u ∈ ballK F 0, ψ (u * Algebra.norm F y) = 1 := by
      intro u hu
      let b : E := δ⁻¹ * algebraMap F E u
      have hb : b + σ b = 0 := by
        simp only [b, map_mul, map_inv₀, hσδ, σ.commutes, inv_neg]; ring
      have hbO : b ∈ 𝒪[E] := by
        have huE : algebraMap F E u ∈ 𝒪[E] := by
          rw [← valInt_le_one_iff, hunram, valInt_le_one_iff]; exact (mem_ballK_zero_iff _).mp hu
        exact mul_mem hδinvO huE
      have hfix := congrArg (fun h : Schwartz E => h.1 y)
        (hf ⟨unipElem σ b hb, unipElem_mem_K_U2 hdeg hunram σ hσ hb hbO⟩)
      rw [hΩ.2.1 b hb f y] at hfix
      have hst := skew_trace_eq hdeg hunram σ hσ δ hδ_skew hδ_unit hb
      rw [hst.2.1 y] at hfix
      have ht_eq : (2 : F)⁻¹ * Algebra.trace F E (δ * b) = u := by
        apply (algebraMap F E).injective
        rw [hst.1]; simp only [b]; field_simp [hδ0]
      rw [ht_eq] at hfix
      exact mul_right_cancel₀ hne (hfix.trans (one_mul _).symm)
    have hNy0 : Algebra.norm F y ∈ ballK F 0 := by
      simpa using (psi_triv_on_ballF_iff ψ hψ_triv hψ_nontriv 0 (Algebra.norm F y)).mp htriv_N
    apply hy
    rw [mem_ballK_zero_iff, ← valInt_le_one_iff]
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hNy_le : valInt F (Algebra.norm F y) ≤ 1 :=
        (valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp hNy0)
      rw [valInt_eq_coe_intLog (by
          intro h0; rw [Algebra.norm_eq_zero_iff] at h0; exact hy0 h0),
        intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hy0] at hNy_le
      have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le] at hNy_le
      rw [valInt_eq_coe_intLog hy0, h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
      omega
  -- Step 2: Since f = W_op f and f is supported in ballE 0, f is ballE 0-invariant!
  obtain ⟨_, N, _, hi⟩ := (mem_schwartz_iff f.1).mp f.2
  have hhat := fourierFun_support_and_inv hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
    f.1 0 N hsupp0 hi
  have hWfix : ∀ y : E, f.1 y = fourierFun σ ψ δ f.1 y := fun y => by
    have h := congrArg (fun h : Schwartz E => h.1 y)
      (hf ⟨weylElem σ, weylElem_mem_K_U2 hdeg hunram σ hσ⟩)
    rw [hΩ.2.2 f y] at h
    exact h.symm
  apply Subtype.ext; ext y
  change f.1 y = f.1 0 * (if y ∈ 𝒪[E] then (1 : ℂ) else 0)
  by_cases hy : y ∈ 𝒪[E]
  · rw [if_pos hy, mul_one, hWfix y, hWfix 0]
    have h1 := hhat.2 0 y ((mem_ballK_zero_iff _).mpr hy)
    simpa using h1
  · rw [if_neg hy, mul_zero]
    exact hsupp0 y (fun h => hy ((mem_ballK_zero_iff _).mp h))

/-- Standard `L²` Hermitian inner product on `Schwartz E`. -/
noncomputable def schwartzInner (f₁ f₂ : Schwartz E) : ℂ :=
  haarIntegral E (fun y => f₁.1 y * star (f₂.1 y))

lemma schwartzInner_add_left (f₁ f₂ g : Schwartz E) :
    schwartzInner (f₁ + f₂) g = schwartzInner f₁ g + schwartzInner f₂ g := by
  have hmem : ∀ h : Schwartz E, (fun y => h.1 y * star (g.1 y)) ∈ Schwartz E := fun h => by
    obtain ⟨M₁, N₁, hs₁, hi₁⟩ := (mem_schwartz_iff h.1).mp h.2
    obtain ⟨_, N₂, _, hi₂⟩ := (mem_schwartz_iff g.1).mp g.2
    rw [mem_schwartz_iff]
    refine ⟨M₁, max N₁ N₂, fun y hy => by simp [hs₁ y hy], fun y z hz => by
      simp [hi₁ y z (ballK_anti (by omega) hz), hi₂ y z (ballK_anti (by omega) hz)]⟩
  have heq : (fun y => (f₁ + f₂).1 y * star (g.1 y)) =
      (fun y => f₁.1 y * star (g.1 y) + f₂.1 y * star (g.1 y)) := by
    ext y; change (f₁.1 y + f₂.1 y) * star (g.1 y) = _; ring
  unfold schwartzInner; rw [heq]
  exact haarIntegral_add ⟨_, hmem f₁⟩ ⟨_, hmem f₂⟩

lemma schwartzInner_smul_left (c : ℂ) (f g : Schwartz E) :
    schwartzInner (c • f) g = c * schwartzInner f g := by
  have hmem : (fun y => f.1 y * star (g.1 y)) ∈ Schwartz E := by
    obtain ⟨M₁, N₁, hs₁, hi₁⟩ := (mem_schwartz_iff f.1).mp f.2
    obtain ⟨_, N₂, _, hi₂⟩ := (mem_schwartz_iff g.1).mp g.2
    rw [mem_schwartz_iff]
    refine ⟨M₁, max N₁ N₂, fun y hy => by simp [hs₁ y hy], fun y z hz => by
      simp [hi₁ y z (ballK_anti (by omega) hz), hi₂ y z (ballK_anti (by omega) hz)]⟩
  have heq : (fun y => (c • f).1 y * star (g.1 y)) =
      (fun y => c * (f.1 y * star (g.1 y))) := by
    ext y; change (c * f.1 y) * star (g.1 y) = _; ring
  unfold schwartzInner; rw [heq]
  exact haarIntegral_smul c ⟨_, hmem⟩

lemma schwartzInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Schwartz E) (g : Schwartz E) :
    schwartzInner (∑ i ∈ s, f i) g = ∑ i ∈ s, schwartzInner (f i) g := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold schwartzInner
    have h0 : (fun y => (0 : Schwartz E).1 y * star (g.1 y)) = fun _ => (0 : ℂ) := by
      ext y; change (0 : ℂ) * _ = 0; simp
    rw [h0]
    unfold haarIntegral; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, schwartzInner_add_left, ih]

/-- Unitarity of the Weil representation `Ω` for `schwartzInner`. -/
lemma weil_unitary (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ) (hγ_unit : ∀ a : Eˣ, ‖γ a‖ = 1)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω)
    (g : U2 σ) (f₁ f₂ : Schwartz E) :
    schwartzInner (Ω g f₁) (Ω g f₂) = schwartzInner f₁ f₂ := by
  have hT : ∀ (a : Eˣ) (h₁ h₂ : Schwartz E),
      schwartzInner (Ω (torusElem σ hdeg a) h₁) (Ω (torusElem σ hdeg a) h₂) = schwartzInner h₁ h₂ := by
    intro a h₁ h₂
    have ha0 : (a : E) ≠ 0 := a.ne_zero
    have hσa0 : σ (a : E) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha0
    have hprod_mem : (fun y => h₁.1 y * star (h₂.1 y)) ∈ Schwartz E := by
      obtain ⟨M₁, N₁, hs₁, hi₁⟩ := (mem_schwartz_iff h₁.1).mp h₁.2
      obtain ⟨_, N₂, _, hi₂⟩ := (mem_schwartz_iff h₂.1).mp h₂.2
      rw [mem_schwartz_iff]
      refine ⟨M₁, max N₁ N₂, fun y hy => by simp [hs₁ y hy], fun y z hz => by
        simp [hi₁ y z (ballK_anti (by omega) hz), hi₂ y z (ballK_anti (by omega) hz)]⟩
    let p : Schwartz E := ⟨_, hprod_mem⟩
    have hγmul : γ a * star (γ a) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hγ_unit a, Complex.ofReal_one, one_pow]
    have hsq : ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) *
        star ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) = ((absVal E (a : E) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt (absVal_pos ha0))]
    have hfun : (fun y => (Ω (torusElem σ hdeg a) h₁).1 y * star ((Ω (torusElem σ hdeg a) h₂).1 y)) =
        (fun y => ((absVal E (a : E) : ℝ) : ℂ) * p.1 (σ (a : E) * y)) := by
      ext y
      rw [hΩ.1 a h₁ y, hΩ.1 a h₂ y, star_mul', star_mul']
      have : (γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * h₁.1 (σ (a : E) * y)) *
          (star (γ a) * star ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * star (h₂.1 (σ (a : E) * y))) =
          (γ a * star (γ a)) * (((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) *
            star ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ)) * p.1 (σ (a : E) * y) := by
        simp only [p]; ring
      rw [this, hγmul, hsq, one_mul]
    have hscale_mem : (fun y => p.1 (σ (a : E) * y)) ∈ Schwartz E := by
      have h1 := (T_op hdeg hunram σ hσ (1 : Eˣ →* ℂ) a p).2
      have hne : ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (absVal_pos ha0)))
      have heq : (fun y => p.1 (σ (a : E) * y)) =
          (((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ)⁻¹) • (T_op hdeg hunram σ hσ (1 : Eˣ →* ℂ) a p).1 := by
        ext y
        change p.1 (σ (a : E) * y) = (((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ)⁻¹) *
          (1 * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * p.1 (σ (a : E) * y))
        field_simp [hne]
      rw [heq]; exact (Schwartz E).smul_mem _ h1
    unfold schwartzInner
    rw [hfun, haarIntegral_smul _ ⟨_, hscale_mem⟩, haarIntegral_mul_scale p hσa0]
    have habs_σ : absVal E (σ (a : E)) = absVal E (a : E) := by
      simp only [absVal, valInt_gal hdeg hunram σ hσ]
    have habs0 : ((absVal E (a : E) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (absVal_pos ha0))
    rw [habs_σ, ← mul_assoc, mul_inv_cancel₀ habs0, one_mul]
  have hN : ∀ (b : E) (hb : b + σ b = 0) (h₁ h₂ : Schwartz E),
      schwartzInner (Ω (unipElem σ b hb) h₁) (Ω (unipElem σ b hb) h₂) = schwartzInner h₁ h₂ := by
    intro b hb h₁ h₂
    unfold schwartzInner
    congr 1; ext y
    rw [hΩ.2.1 b hb h₁ y, hΩ.2.1 b hb h₂ y, star_mul']
    have hψ1 : ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) *
        star (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y)))) = 1 := by
      rw [(psi_unitary ψ hψ_triv _).1, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    have : ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) * h₁.1 y *
        (star (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y)))) * star (h₂.1 y)) =
        (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) *
          star (ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))))) *
          (h₁.1 y * star (h₂.1 y)) := by ring
    rw [this, hψ1, one_mul]
  have hW : ∀ (h₁ h₂ : Schwartz E),
      schwartzInner (Ω (weylElem σ) h₁) (Ω (weylElem σ) h₂) = schwartzInner h₁ h₂ := by
    intro h₁ h₂
    have heq1 : Ω (weylElem σ) h₁ =
        fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit h₁ := by
      apply Subtype.ext; ext y; exact hΩ.2.2 h₁ y
    have heq2 : Ω (weylElem σ) h₂ =
        fourierOp hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit h₂ := by
      apply Subtype.ext; ext y; exact hΩ.2.2 h₂ y
    rw [heq1, heq2]
    exact fourierOp_inner hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit h₁ h₂
  by_cases hc : g.1.1 1 0 = 0
  · conv_lhs => rw [u2_bruhat_cell0 hdeg g hc]
    rw [Ω.map_mul, Module.End.mul_apply, Module.End.mul_apply, hT, hN]
  · conv_lhs => rw [u2_bruhat_cell1 hdeg g hc]
    rw [Ω.map_mul, Ω.map_mul, Ω.map_mul]
    simp only [Module.End.mul_apply]
    rw [hN, hT, hW, hN]

/-- The `E¹`-invariant subrepresentation `W = S(E)^{E¹}` of the Weil representation `Ω`. -/
def W_subrep (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω) : Subrepresentation Ω where
  toSubmodule :=
    { carrier := { f | ∀ z : E, Algebra.norm F z = 1 → ∀ y : E, f.1 (z * y) = f.1 y }
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {f g} hf hg z hz y => by
        change f.1 (z * y) + g.1 (z * y) = f.1 y + g.1 y
        rw [hf z hz y, hg z hz y]
      smul_mem' := fun c f hf z hz y => by
        change c * f.1 (z * y) = c * f.1 y
        rw [hf z hz y] }
  apply_mem_toSubmodule := by
    have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
    have hT : ∀ (a : Eˣ) (f : Schwartz E),
        (∀ z, Algebra.norm F z = 1 → ∀ y, f.1 (z * y) = f.1 y) →
        ∀ z, Algebra.norm F z = 1 → ∀ y, (Ω (torusElem σ hdeg a) f).1 (z * y) = (Ω (torusElem σ hdeg a) f).1 y := by
      intro a f hf z hz y
      rw [hΩ.1 a f (z * y), hΩ.1 a f y]
      have : σ (a : E) * (z * y) = z * (σ (a : E) * y) := by ring
      rw [this, hf z hz]
    have hN : ∀ (b : E) (hb : b + σ b = 0) (f : Schwartz E),
        (∀ z, Algebra.norm F z = 1 → ∀ y, f.1 (z * y) = f.1 y) →
        ∀ z, Algebra.norm F z = 1 → ∀ y, (Ω (unipElem σ b hb) f).1 (z * y) = (Ω (unipElem σ b hb) f).1 y := by
      intro b hb f hf z hz y
      rw [hΩ.2.1 b hb f (z * y), hΩ.2.1 b hb f y, hf z hz y]
      have hzσz : z * σ z = 1 := by
        have h := (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 z).2
        rw [hz, map_one] at h; exact h.symm
      have : (z * y) * σ (z * y) = y * σ y := by
        rw [map_mul]; calc z * y * (σ z * σ y) = (z * σ z) * (y * σ y) := by ring
          _ = 1 * (y * σ y) := by rw [hzσz]
          _ = y * σ y := one_mul _
      rw [this]
    have hW : ∀ (f : Schwartz E),
        (∀ z, Algebra.norm F z = 1 → ∀ y, f.1 (z * y) = f.1 y) →
        ∀ z, Algebra.norm F z = 1 → ∀ y, (Ω (weylElem σ) f).1 (z * y) = (Ω (weylElem σ) f).1 y := by
      classical
      intro f hf z hz y
      rw [hΩ.2.2 f (z * y), hΩ.2.2 f y]
      have hz0 : z ≠ 0 := fun h0 => by
        have h := (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 z).2
        rw [hz, h0, zero_mul, map_one] at h; exact one_ne_zero h
      have hzσz : z * σ z = 1 := by
        have h := (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 z).2
        rw [hz, map_one] at h; exact h.symm
      have habs_z : absVal E z = 1 := by
        have hlog := intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hz0
        rw [hz, intLog_one] at hlog
        rw [absVal_eq_zpow hz0, show intLog E z = 0 by omega, zpow_zero]
      have hmem : (fun u => f.1 u * ψ (-Algebra.trace F E (δ * (z * y) * σ u))) ∈ Schwartz E := by
        obtain ⟨M, N, hs, hi⟩ := (mem_schwartz_iff f.1).mp f.2
        rw [mem_schwartz_iff]
        let y' : E := z * y
        let ky' : ℕ := if y' = 0 then 0 else (intLog E y').natAbs
        let K : ℕ := max N (ky' + 1)
        refine ⟨M, K, fun u hu => by simp [hs u hu], fun u w hw => ?_⟩
        rw [hi u w (ballK_anti (by omega) hw), map_add, mul_add, map_add, neg_add,
          AddChar.map_add_eq_mul]
        have htr : Algebra.trace F E (δ * y' * σ w) ∈ 𝒪[F] := by
          rw [← valInt_le_one_iff, ← hunram, (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).1]
          have h1 : valInt E (δ * y' * σ w) ≤ 1 := by
            have hy'_ball : y' ∈ ballK E (-(ky' : ℤ)) := by
              by_cases hy0 : y' = 0
              · simp [hy0]
              · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
                simp only [ky', hy0, ite_false]; omega
            have hσw : σ w ∈ ballK E (K : ℤ) := by
              rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hw
            have hδO : δ ∈ ballK E 0 := (mem_ballK_zero_iff _).mpr ((valInt_le_one_iff _).mp hδ_unit.le)
            exact (valInt_le_one_iff _).mpr ((mem_ballK_zero_iff _).mp
              (ballK_anti (by omega) (mul_mem_ballK (mul_mem_ballK hδO hy'_ball) hσw)))
          have h2 : valInt E (σ (δ * y' * σ w)) ≤ 1 := by
            rw [valInt_gal hdeg hunram σ hσ]; exact h1
          exact le_trans (valInt_add_le_max _ _) (max_le h1 h2)
        rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, hψ_triv _ htr, inv_one, mul_one,
          ← AddChar.map_neg_eq_inv]
      have hscale := haarIntegral_mul_scale ⟨_, hmem⟩ hz0
      rw [habs_z, Complex.ofReal_one, inv_one, one_mul] at hscale
      rw [← hscale]
      congr 1; ext v
      change f.1 (z * v) * ψ (-Algebra.trace F E (δ * (z * y) * σ (z * v))) =
        f.1 v * ψ (-Algebra.trace F E (δ * y * σ v))
      rw [hf z hz v, map_mul σ z v]
      have : δ * (z * y) * (σ z * σ v) = δ * y * σ v := by
        calc δ * (z * y) * (σ z * σ v) = (z * σ z) * (δ * y * σ v) := by ring
          _ = 1 * (δ * y * σ v) := by rw [hzσz]
          _ = δ * y * σ v := one_mul _
      rw [this]
    intro g f hf
    by_cases hc : g.1.1 1 0 = 0
    · rw [u2_bruhat_cell0 hdeg g hc, map_mul, Module.End.mul_apply]
      exact hT _ _ (hN _ _ _ hf)
    · rw [u2_bruhat_cell1 hdeg g hc, map_mul, map_mul, map_mul]
      simp only [Module.End.mul_apply]
      exact hN _ _ _ (hT _ _ (hW _ (hN _ _ _ hf)))

lemma phi0_mem_W (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω) :
    phi0 E ∈ W_subrep hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ := by
  classical
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  intro z hz y
  have hz0 : z ≠ 0 := fun h0 => by
    have h := (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 z).2
    rw [hz, h0, zero_mul, map_one] at h; exact one_ne_zero h
  have hz_unit : valInt E z = 1 := by
    have hlog := intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hz0
    rw [hz, intLog_one] at hlog
    exact (valInt_eq_one_iff_intLog hz0).mpr (by omega)
  change (if z * y ∈ 𝒪[E] then (1 : ℂ) else 0) = if y ∈ 𝒪[E] then 1 else 0
  have hiff : z * y ∈ 𝒪[E] ↔ y ∈ 𝒪[E] := by
    rw [← valInt_le_one_iff, ← valInt_le_one_iff, map_mul, hz_unit, one_mul]
  simp [hiff]

/-- Key structural lemma for `W`: an `E¹`-invariant Schwartz function supported in `ballE (-M)`
and `ballE s`-invariant depends only on `N(y) mod ballF (2*s + 2*M + 2)`. -/
lemma W_depends_only_on_norm_mod (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    {f : Schwartz E}
    (hfW : ∀ z : E, Algebra.norm F z = 1 → ∀ y : E, f.1 (z * y) = f.1 y)
    {M s : ℕ} (hs_pos : 1 ≤ s)
    (hi : ∀ y z : E, z ∈ ballK E (s : ℤ) → f.1 (y + z) = f.1 y)
    {y y' : E} (hy : y ∈ ballK E (-(M : ℤ)))
    (hNdiff : Algebra.norm F y' - Algebra.norm F y ∈ ballK F ((3 * s + 2 * M + 2 : ℕ) : ℤ)) :
    f.1 y' = f.1 y := by
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  by_cases hys : y ∈ ballK E (s : ℤ)
  · have hNy : Algebra.norm F y ∈ ballK F ((2 * s : ℕ) : ℤ) := by
      by_cases hy0 : y = 0
      · have h0 : Algebra.norm F (0 : E) = 0 := by
          apply (algebraMap F E).injective
          rw [(trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 0).2, zero_mul, map_zero]
        rw [hy0, h0]; exact zero_mem _
      · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le] at hys
        have hNy0 : Algebra.norm F y ≠ 0 := fun h => hy0 ((Algebra.norm_eq_zero_iff (R := F)).mp h)
        rw [mem_ballK_iff, valInt_eq_coe_intLog hNy0,
          intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hy0, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le]
        omega
    have hNy' : Algebra.norm F y' ∈ ballK F ((2 * s : ℕ) : ℤ) := by
      have : Algebra.norm F y' = Algebra.norm F y + (Algebra.norm F y' - Algebra.norm F y) := by ring
      rw [this]
      exact add_mem hNy (ballK_anti (by omega) hNdiff)
    have hy's : y' ∈ ballK E (s : ℤ) := by
      by_cases hy'0 : y' = 0
      · simp [hy'0]
      · have hNy'0 : Algebra.norm F y' ≠ 0 := fun h => hy'0 ((Algebra.norm_eq_zero_iff (R := F)).mp h)
        rw [mem_ballK_iff, valInt_eq_coe_intLog hNy'0,
          intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hy'0, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le] at hNy'
        rw [mem_ballK_iff, valInt_eq_coe_intLog hy'0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
        omega
    calc f.1 y' = f.1 (0 + y') := by rw [zero_add]
      _ = f.1 0 := hi 0 y' hy's
      _ = f.1 (0 + y) := (hi 0 y hys).symm
      _ = f.1 y := by rw [zero_add]
  · have hy0 : y ≠ 0 := fun h0 => hys (h0 ▸ zero_mem _)
    have hNy0 : Algebra.norm F y ≠ 0 := fun h => hy0 ((Algebra.norm_eq_zero_iff (R := F)).mp h)
    have hy_gt : -(s : ℤ) < intLog E y := by
      by_contra hle; push Not at hle
      apply hys
      rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
      exact hle
    let d : F := (Algebra.norm F y' - Algebra.norm F y) * (Algebra.norm F y)⁻¹
    have hd_mem : d ∈ ballK F ((M + s + 1 : ℕ) : ℤ) := by
      by_cases hdiff0 : Algebra.norm F y' - Algebra.norm F y = 0
      · simp [d, hdiff0]
      · rw [mem_ballK_iff, valInt_eq_coe_intLog hdiff0, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le] at hNdiff
        have hd0 : d ≠ 0 := mul_ne_zero hdiff0 (inv_ne_zero hNy0)
        rw [mem_ballK_iff, valInt_eq_coe_intLog hd0, intLog_mul hdiff0 (inv_ne_zero hNy0),
          intLog_inv hNy0, intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hy0, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le]
        omega
    obtain ⟨w, hw_ball, hw_norm⟩ :=
      norm_surj_one_add hdeg hunram σ hσ δ hδ_skew hδ0 (M + s + 1) (by omega)
        (show (1 + d) - 1 ∈ ballK F ((M + s + 1 : ℕ) : ℤ) by simpa using hd_mem)
    have hw_val : valInt E (w - 1) < 1 :=
      lt_of_le_of_lt hw_ball (WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
    have hw_unit : valInt E w = 1 := by
      have : w = 1 + (w - 1) := by ring
      rw [this, valInt_add_eq_left (by rw [map_one]; exact hw_val), map_one]
    have hw0 : w ≠ 0 := by intro h0; rw [h0, map_zero] at hw_unit; exact zero_ne_one hw_unit
    have hNw_eq : Algebra.norm F w = Algebra.norm F y' * (Algebra.norm F y)⁻¹ := by
      rw [hw_norm]; simp only [d]; field_simp [hNy0]; ring
    have hNy'0 : Algebra.norm F y' ≠ 0 := by
      have hlt : valInt F (Algebra.norm F y' - Algebra.norm F y) < valInt F (Algebra.norm F y) := by
        rw [valInt_eq_coe_intLog hNy0, intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hy0]
        exact lt_of_le_of_lt hNdiff (WithZero.coe_lt_coe.mpr (Multiplicative.ofAdd_lt.mpr (by omega)))
      have heq : Algebra.norm F y' = Algebra.norm F y + (Algebra.norm F y' - Algebra.norm F y) := by ring
      intro h0
      have hv := valInt_add_eq_left hlt
      rw [← heq, h0, map_zero] at hv
      exact valInt_ne_zero hNy0 hv.symm
    let z : E := y' * (w * y)⁻¹
    have hNinv : Algebra.norm F (w * y)⁻¹ = (Algebra.norm F (w * y))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, inv_mul_cancel₀ (mul_ne_zero hw0 hy0), map_one]
    have hz_norm : Algebra.norm F z = 1 := by
      simp only [z, map_mul, hNinv, hNw_eq]
      field_simp [hNy0, hNy'0]
    have hy'_eq : y' = z * (w * y) := by
      simp only [z]; field_simp [hw0, hy0]
    have hwy_diff : (w - 1) * y ∈ ballK E (s : ℤ) :=
      ballK_anti (by omega) (mul_mem_ballK hw_ball hy)
    have hwy_eq : w * y = y + (w - 1) * y := by ring
    calc f.1 y' = f.1 (z * (w * y)) := by rw [hy'_eq]
      _ = f.1 (w * y) := hfW z hz_norm (w * y)
      _ = f.1 (y + (w - 1) * y) := by rw [hwy_eq]
      _ = f.1 y := hi y _ hwy_diff

open Classical in
/-- Finite character-sum orthogonality on `ballK F (-r) ⧸ ballK F (2*M)`. -/
lemma ballF_char_sum_orthog (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (M r : ℕ)
    [Fintype (ballK F (-(r : ℤ)) ⧸ (ballK F ((2 * M : ℕ) : ℤ)).addSubgroupOf (ballK F (-(r : ℤ))))]
    (d : F) (hd : d ∈ ballK F (-((2 * M : ℕ) : ℤ))) :
    ∑ qt : ballK F (-(r : ℤ)) ⧸ (ballK F ((2 * M : ℕ) : ℤ)).addSubgroupOf (ballK F (-(r : ℤ))),
      ψ ((Quotient.out qt).1 * d) =
    if d ∈ ballK F (r : ℤ) then
      (Fintype.card (ballK F (-(r : ℤ)) ⧸ (ballK F ((2 * M : ℕ) : ℤ)).addSubgroupOf (ballK F (-(r : ℤ)))) : ℂ)
    else 0 := by
  let QF := ballK F (-(r : ℤ)) ⧸ (ballK F ((2 * M : ℕ) : ℤ)).addSubgroupOf (ballK F (-(r : ℤ)))
  let χ₀ : AddChar (ballK F (-(r : ℤ))) ℂ :=
    { toFun := fun t => ψ (t.1 * d)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun t₁ t₂ => by
        change ψ ((t₁.1 + t₂.1) * d) = _; rw [add_mul, AddChar.map_add_eq_mul] }
  let χ : AddChar QF ℂ := liftAddChar _ χ₀ (fun t ht => by
    change ψ (t.1 * d) = 1
    have ht' : t.1 ∈ ballK F ((2 * M : ℕ) : ℤ) := ht
    have h0 : ((2 * M : ℕ) : ℤ) + -((2 * M : ℕ) : ℤ) = 0 := by omega
    have htd := mul_mem_ballK ht' hd
    rw [h0] at htd
    exact hψ_triv _ ((mem_ballK_zero_iff _).mp htd))
  have hχ_eq : ∀ qt : QF, ψ ((Quotient.out qt).1 * d) = χ qt := fun qt => by
    conv_rhs => rw [← QuotientAddGroup.out_eq' qt]
    exact (liftAddChar_mk _ χ₀ _ (Quotient.out qt)).symm
  simp_rw [hχ_eq]
  rw [addChar_sum_orthog χ]
  have hiff : (∀ qt : QF, χ qt = 1) ↔ d ∈ ballK F (r : ℤ) := by
    constructor
    · intro hall
      have h1 := (psi_triv_on_ballF_iff ψ hψ_triv hψ_nontriv (-(r : ℤ)) d).mp (fun u hu => by
        have hq := hall (QuotientAddGroup.mk ⟨u, hu⟩)
        change ψ (u * d) = 1 at hq
        exact hq)
      have hrr : -(-(r : ℤ)) = (r : ℤ) := neg_neg _
      rwa [hrr] at h1
    · intro hdr qt
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective qt
      change ψ (t.1 * d) = 1
      have h0 : -(r : ℤ) + (r : ℤ) = 0 := by omega
      have ht' : t.1 ∈ ballK F (-(r : ℤ)) := t.2
      have htd := mul_mem_ballK ht' hdr
      rw [h0] at htd
      exact hψ_triv _ ((mem_ballK_zero_iff _).mp htd)
  by_cases hdr : d ∈ ballK F (r : ℤ)
  · rw [if_pos (hiff.mpr hdr), if_pos hdr]
  · rw [if_neg (fun h => hdr (hiff.mp h)), if_neg hdr]

open Classical in
/-- Scaling `φ₀` by `ϖ_F^M` via the torus gives a nonzero scalar multiple of `1_{ballE (-M)}`. -/
lemma torus_phi0_ballE (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E)
    (ψ : AddChar F ℂ) (δ : E)
    (γ : Eˣ →* ℂ) (hγ_unit : ∀ a : Eˣ, ‖γ a‖ = 1)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω) (M : ℕ) :
    ∃ (aM : Eˣ) (cM : ℂ), cM ≠ 0 ∧
      ∀ y : E, (Ω (torusElem σ hdeg aM) (phi0 E)).1 y =
        if y ∈ ballK E (-(M : ℤ)) then cM else 0 := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
  have hϖ0 : ϖ ≠ 0 := by intro h0; rw [h0, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  have hϖE0 : algebraMap F E ϖ ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hϖ0
  have hϖE_log : intLog E (algebraMap F E ϖ) = -1 := by
    have := valInt_eq_coe_intLog hϖE0; rw [hunram, hϖ] at this
    exact (Multiplicative.ofAdd.injective (WithZero.coe_injective this)).symm
  let aM : Eˣ := Units.mk0 (algebraMap F E ϖ ^ (M : ℤ)) (zpow_ne_zero _ hϖE0)
  let cM : ℂ := γ aM * ((Real.sqrt (absVal E (aM : E)) : ℝ) : ℂ)
  have hcM0 : cM ≠ 0 := mul_ne_zero
    (by intro h0; have := hγ_unit aM; rw [h0, norm_zero] at this; exact zero_ne_one this)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (absVal_pos aM.ne_zero))))
  refine ⟨aM, cM, hcM0, fun y => ?_⟩
  rw [hΩ.1 aM (phi0 E) y]
  change cM * (if σ (aM : E) * y ∈ 𝒪[E] then (1 : ℂ) else 0) = if y ∈ ballK E (-(M : ℤ)) then cM else 0
  have hiff : σ (aM : E) * y ∈ 𝒪[E] ↔ y ∈ ballK E (-(M : ℤ)) := by
    have hσa : σ (aM : E) = (algebraMap F E ϖ) ^ (M : ℤ) := by
      simp only [aM, Units.val_mk0, map_zpow₀, σ.commutes]
    rw [hσa]
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [← valInt_le_one_iff, mem_ballK_iff, valInt_eq_coe_intLog (mul_ne_zero (zpow_ne_zero _ hϖE0) hy0),
        intLog_mul (zpow_ne_zero _ hϖE0) hy0, intLog_zpow hϖE0, hϖE_log, valInt_eq_coe_intLog hy0]
      have h1 : (1 : ℤᵐ⁰) = WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) := rfl
      rw [h1, WithZero.coe_le_coe, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
        Multiplicative.ofAdd_le]
      omega
  by_cases hy : y ∈ ballK E (-(M : ℤ))
  · rw [if_pos (hiff.mpr hy), if_pos hy, mul_one]
  · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy, mul_zero]

/-- Step A of irreducibility: every nonzero subrepresentation of `W` contains `φ₀`. -/
lemma W_subrep_contains_phi0 (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ) (hγ_unit : ∀ a : Eˣ, ‖γ a‖ = 1)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω)
    (S : Subrepresentation
      (W_subrep hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ).toRepresentation)
    (hSbot : S ≠ ⊥) :
    (⟨phi0 E, phi0_mem_W hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ⟩ :
      (W_subrep hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ).toSubmodule) ∈ S := by
  classical
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  let W := W_subrep hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  have hσδ : σ δ = -δ := eq_neg_of_add_eq_zero_right (add_comm δ (σ δ) ▸ hδ_skew)
  let phi0W : W.toSubmodule := ⟨phi0 E, phi0_mem_W hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ⟩
  have hex_ne : ∃ f : W.toSubmodule, f ∈ S ∧ f ≠ 0 := by
    by_contra hall; push Not at hall
    apply hSbot
    ext f; constructor
    · intro hf; exact hall f hf
    · intro hf; change f = 0 at hf; rw [hf]; exact S.toSubmodule.zero_mem
  rcases hex_ne with ⟨f, hfS, hf0⟩
  have hy₀_ex : ∃ y₀ : E, f.1.1 y₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hf0 (Subtype.ext (Subtype.ext (funext hall)))
  rcases hy₀_ex with ⟨y₀, hy₀_ne⟩
  obtain ⟨M₀, s₀, hs₀, hi₀⟩ := (mem_schwartz_iff f.1.1).mp f.1.2
  let M : ℕ := max M₀ 1
  let s : ℕ := max s₀ 1
  have hs : ∀ y, y ∉ ballK E (-(M : ℤ)) → f.1.1 y = 0 :=
    fun y hy => hs₀ y (fun h => hy (ballK_anti (by omega) h))
  have hi : ∀ y z, z ∈ ballK E (s : ℤ) → f.1.1 (y + z) = f.1.1 y :=
    fun y z hz => hi₀ y z (ballK_anti (by omega) hz)
  have hy₀M : y₀ ∈ ballK E (-(M : ℤ)) := by
    by_contra hnot; exact hy₀_ne (hs y₀ hnot)
  -- Step A1: There exists t ∈ F with ∫ ψ(t * N(y)) * f(y) dy ≠ 0!
  have hex_t : ∃ t : F, haarIntegral E (fun y => ψ (t * Algebra.norm F y) * f.1.1 y) ≠ 0 := by
    by_contra hall; push Not at hall
    let r : ℕ := 3 * s + 2 * M + 2
    let QF := ballK F (-(r : ℤ)) ⧸ (ballK F ((2 * M : ℕ) : ℤ)).addSubgroupOf (ballK F (-(r : ℤ)))
    have hfcF := ballK_quot_finite_and_card F (-(r : ℤ)) (r + 2 * M)
    have haddF : -(r : ℤ) + ((r + 2 * M : ℕ) : ℤ) = ((2 * M : ℕ) : ℤ) := by omega
    rw [haddF] at hfcF
    have : Finite QF := hfcF.1
    haveI : Fintype QF := Fintype.ofFinite QF
    let c₀ : F := Algebra.norm F y₀
    let N_int : ℕ := r + M + 2
    let QE := ballK E (-(M : ℤ)) ⧸ (ballK E (N_int : ℤ)).addSubgroupOf (ballK E (-(M : ℤ)))
    have hfcE := ballK_quot_finite_and_card E (-(M : ℤ)) (M + N_int)
    have haddE : -(M : ℤ) + ((M + N_int : ℕ) : ℤ) = (N_int : ℤ) := by omega
    rw [haddE] at hfcE
    have : Finite QE := hfcE.1
    haveI : Fintype QE := Fintype.ofFinite QE
    have hterm_sum : ∀ qt : QF,
        haarIntegral E (fun y => ψ ((Quotient.out qt).1 * Algebra.norm F y) * f.1.1 y) =
        ((Nat.card 𝓀[E] : ℂ) ^ N_int)⁻¹ * ∑ qe : QE,
          ψ ((Quotient.out qt).1 * Algebra.norm F (Quotient.out qe).1) * f.1.1 (Quotient.out qe).1 := by
      intro qt
      apply haarIntegral_eq_finset_sum _ M N_int
      · intro y hy; rw [hs y hy, mul_zero]
      · intro y w hw
        rw [hi y w (ballK_anti (by omega) hw)]
        by_cases hy : y ∈ ballK E (-(M : ℤ))
        · have hNdiff : Algebra.norm F (y + w) - Algebra.norm F y ∈ ballK F (r : ℤ) := by
            rw [mem_ballK_iff, ← hunram, map_sub,
              (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 (y + w)).2,
              (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y).2, map_add]
            have hid : (y + w) * (σ y + σ w) - y * σ y = y * σ w + w * σ y + w * σ w := by ring
            rw [hid]
            have hσy : σ y ∈ ballK E (-(M : ℤ)) := by
              rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hy
            have hσw : σ w ∈ ballK E (N_int : ℤ) := by
              rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hw
            exact add_mem (add_mem (ballK_anti (by omega) (mul_mem_ballK hy hσw))
              (ballK_anti (by omega) (mul_mem_ballK hw hσy)))
              (ballK_anti (by omega) (mul_mem_ballK hw hσw))
          have hprod : (Quotient.out qt).1 * (Algebra.norm F (y + w) - Algebra.norm F y) ∈ 𝒪[F] := by
            rw [← mem_ballK_zero_iff]; simpa using mul_mem_ballK (Quotient.out qt).2 hNdiff
          have : (Quotient.out qt).1 * Algebra.norm F (y + w) =
              (Quotient.out qt).1 * Algebra.norm F y +
              (Quotient.out qt).1 * (Algebra.norm F (y + w) - Algebra.norm F y) := by ring
          rw [this, AddChar.map_add_eq_mul, hψ_triv _ hprod, mul_one]
        · rw [hs y hy, mul_zero, mul_zero]
    have hzero_double :
        ∑ qe : QE, f.1.1 (Quotient.out qe).1 *
          ∑ qt : QF, ψ ((Quotient.out qt).1 * (Algebra.norm F (Quotient.out qe).1 - c₀)) = 0 := by
      have h0 : ∑ qt : QF, ψ (-(Quotient.out qt).1 * c₀) *
          (((Nat.card 𝓀[E] : ℂ) ^ N_int)⁻¹ * ∑ qe : QE,
            ψ ((Quotient.out qt).1 * Algebra.norm F (Quotient.out qe).1) * f.1.1 (Quotient.out qe).1) = 0 := by
        refine Finset.sum_eq_zero fun qt _ => ?_
        rw [← hterm_sum qt, hall (Quotient.out qt).1, mul_zero]
      have hqE0 : ((Nat.card 𝓀[E] : ℂ) ^ N_int)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_trans Nat.zero_lt_one (one_lt_card_residue E)))))
      have hrearr :
          ∑ qt : QF, ψ (-(Quotient.out qt).1 * c₀) *
            (((Nat.card 𝓀[E] : ℂ) ^ N_int)⁻¹ * ∑ qe : QE,
              ψ ((Quotient.out qt).1 * Algebra.norm F (Quotient.out qe).1) * f.1.1 (Quotient.out qe).1) =
          ((Nat.card 𝓀[E] : ℂ) ^ N_int)⁻¹ * ∑ qe : QE, f.1.1 (Quotient.out qe).1 *
            ∑ qt : QF, ψ ((Quotient.out qt).1 * (Algebra.norm F (Quotient.out qe).1 - c₀)) := by
        calc _ = ((Nat.card 𝓀[E] : ℂ) ^ N_int)⁻¹ * ∑ qt : QF, ∑ qe : QE,
              f.1.1 (Quotient.out qe).1 *
                ψ ((Quotient.out qt).1 * (Algebra.norm F (Quotient.out qe).1 - c₀)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun qt _ => ?_
              have : ψ (-(Quotient.out qt).1 * c₀) * (((Nat.card 𝓀[E] : ℂ) ^ N_int)⁻¹ *
                  ∑ qe : QE, ψ ((Quotient.out qt).1 * Algebra.norm F (Quotient.out qe).1) *
                    f.1.1 (Quotient.out qe).1) =
                  ((Nat.card 𝓀[E] : ℂ) ^ N_int)⁻¹ * (ψ (-(Quotient.out qt).1 * c₀) *
                  ∑ qe : QE, ψ ((Quotient.out qt).1 * Algebra.norm F (Quotient.out qe).1) *
                    f.1.1 (Quotient.out qe).1) := by ring
              rw [this, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun qe _ => ?_
              have : ψ (-(Quotient.out qt).1 * c₀) *
                  (ψ ((Quotient.out qt).1 * Algebra.norm F (Quotient.out qe).1) *
                    f.1.1 (Quotient.out qe).1) =
                  f.1.1 (Quotient.out qe).1 *
                    (ψ (-(Quotient.out qt).1 * c₀) *
                     ψ ((Quotient.out qt).1 * Algebra.norm F (Quotient.out qe).1)) := by ring
              rw [this, ← ψ.map_add_eq_mul]
              congr 2; ring
          _ = _ := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun qe _ => (Finset.mul_sum _ _ _).symm
      rw [hrearr] at h0
      exact (mul_eq_zero.mp h0).resolve_left hqE0
    have hnorm_in_ball : ∀ y : E, y ∈ ballK E (-(M : ℤ)) →
        Algebra.norm F y ∈ ballK F (-((2 * M : ℕ) : ℤ)) := by
      intro y hy
      by_cases hy0 : y = 0
      · have h0 : Algebra.norm F (0 : E) = 0 := by
          apply (algebraMap F E).injective
          rw [(trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 0).2, zero_mul, map_zero]
        rw [hy0, h0]; exact zero_mem _
      · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le] at hy
        have hNy0 : Algebra.norm F y ≠ 0 := fun h => hy0 ((Algebra.norm_eq_zero_iff (R := F)).mp h)
        rw [mem_ballK_iff, valInt_eq_coe_intLog hNy0,
          intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hy0, WithZero.coe_le_coe,
          Multiplicative.ofAdd_le]
        omega
    have hcoll : ∑ qe : QE, f.1.1 (Quotient.out qe).1 *
          (if Algebra.norm F (Quotient.out qe).1 - c₀ ∈ ballK F (r : ℤ) then
            (Fintype.card QF : ℂ) else 0) = 0 := by
      conv_rhs => rw [← hzero_double]
      refine Finset.sum_congr rfl fun qe _ => ?_
      congr 1
      exact (ballF_char_sum_orthog ψ hψ_triv hψ_nontriv M r _
        (sub_mem (hnorm_in_ball _ (Quotient.out qe).2) (hnorm_in_ball y₀ hy₀M))).symm
    let S_hit : Finset QE := Finset.univ.filter
      (fun qe : QE => Algebra.norm F (Quotient.out qe).1 - c₀ ∈ ballK F (r : ℤ))
    have hcoll2 : (S_hit.card : ℂ) * (f.1.1 y₀ * (Fintype.card QF : ℂ)) = 0 := by
      rw [← hcoll]
      have h1 : ∑ qe : QE, f.1.1 (Quotient.out qe).1 *
          (if Algebra.norm F (Quotient.out qe).1 - c₀ ∈ ballK F (r : ℤ) then
            (Fintype.card QF : ℂ) else 0) =
          ∑ qe ∈ S_hit, f.1.1 (Quotient.out qe).1 * (Fintype.card QF : ℂ) := by
        simp_rw [mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rfl
      rw [h1]
      have hconst : ∑ qe ∈ S_hit, f.1.1 (Quotient.out qe).1 * (Fintype.card QF : ℂ) =
          ∑ _qe ∈ S_hit, f.1.1 y₀ * (Fintype.card QF : ℂ) := by
        refine Finset.sum_congr rfl fun qe hqe => ?_
        have hNdiff : Algebra.norm F (Quotient.out qe).1 - Algebra.norm F y₀ ∈ ballK F (r : ℤ) :=
          (Finset.mem_filter.mp hqe).2
        rw [W_depends_only_on_norm_mod hdeg hunram σ hσ δ hδ_skew hδ_unit f.2 (by omega) hi hy₀M hNdiff]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hhit_nonempty : S_hit.Nonempty := by
      let qy₀ : QE := QuotientAddGroup.mk ⟨y₀, hy₀M⟩
      refine ⟨qy₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hdiff : (Quotient.out qy₀).1 - y₀ ∈ ballK E (N_int : ℤ) := by
        have hmk : QuotientAddGroup.mk
            (s := (ballK E (N_int : ℤ)).addSubgroupOf (ballK E (-(M : ℤ))))
            (Quotient.out qy₀ - ⟨y₀, hy₀M⟩) = 0 := by
          rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
        rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
      have hy_eq : (Quotient.out qy₀).1 = y₀ + ((Quotient.out qy₀).1 - y₀) := by ring
      rw [hy_eq, mem_ballK_iff, ← hunram, map_sub,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 _).2,
        (trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 y₀).2, map_add]
      have hid : (y₀ + ((Quotient.out qy₀).1 - y₀)) * (σ y₀ + σ ((Quotient.out qy₀).1 - y₀)) -
          y₀ * σ y₀ =
          y₀ * σ ((Quotient.out qy₀).1 - y₀) + ((Quotient.out qy₀).1 - y₀) * σ y₀ +
          ((Quotient.out qy₀).1 - y₀) * σ ((Quotient.out qy₀).1 - y₀) := by ring
      rw [hid]
      have hσy : σ y₀ ∈ ballK E (-(M : ℤ)) := by
        rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hy₀M
      have hσd : σ ((Quotient.out qy₀).1 - y₀) ∈ ballK E (N_int : ℤ) := by
        rw [mem_ballK_iff, valInt_gal hdeg hunram σ hσ]; exact hdiff
      exact add_mem (add_mem (ballK_anti (by omega) (mul_mem_ballK hy₀M hσd))
        (ballK_anti (by omega) (mul_mem_ballK hdiff hσy)))
        (ballK_anti (by omega) (mul_mem_ballK hdiff hσd))
    have hcard_hit0 : (S_hit.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hhit_nonempty.card_pos)
    have hcard_QF0 : (Fintype.card QF : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨0⟩))
    exact mul_ne_zero hcard_hit0 (mul_ne_zero hy₀_ne hcard_QF0) hcoll2
  -- Step A2: Use hex_t to get g₀ ∈ U2 σ with ⟨Ω g₀ f, phi0⟩ ≠ 0, then K-average!
  rcases hex_t with ⟨t, ht_ne⟩
  obtain ⟨aM, cM, hcM0, haM⟩ := torus_phi0_ballE hdeg hunram σ ψ δ γ hγ_unit Ω hΩ M
  let b : E := δ⁻¹ * algebraMap F E t
  have hb : b + σ b = 0 := by
    simp only [b, map_mul, map_inv₀, hσδ, σ.commutes, inv_neg]; ring
  have hNb : ∀ y : E, (Ω (unipElem σ b hb) f.1).1 y = ψ (t * Algebra.norm F y) * f.1.1 y := by
    intro y
    rw [hΩ.2.1 b hb f.1 y]
    have hst := skew_trace_eq hdeg hunram σ hσ δ hδ_skew hδ_unit hb
    rw [hst.2.1 y]
    have ht_eq : (2 : F)⁻¹ * Algebra.trace F E (δ * b) = t := by
      apply (algebraMap F E).injective
      rw [hst.1]; simp only [b]; field_simp [hδ0]
    rw [ht_eq]
  let g₀ : U2 σ := (torusElem σ hdeg aM)⁻¹ * unipElem σ b hb
  let f₁ : W.toSubmodule := W.toRepresentation g₀ f
  have hf₁S : f₁ ∈ S := S.apply_mem_toSubmodule g₀ hfS
  have hinner_ne : schwartzInner f₁.1 (phi0 E) ≠ 0 := by
    have h1 : schwartzInner (Ω g₀ f.1) (phi0 E) =
        schwartzInner (Ω (unipElem σ b hb) f.1) (Ω (torusElem σ hdeg aM) (phi0 E)) := by
      have := weil_unitary hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
        γ hγ_unit Ω hΩ (torusElem σ hdeg aM) (Ω g₀ f.1) (phi0 E)
      rw [← this]
      congr 1
      change Ω (torusElem σ hdeg aM) (Ω ((torusElem σ hdeg aM)⁻¹ * unipElem σ b hb) f.1) = _
      rw [← Module.End.mul_apply, ← Ω.map_mul, mul_inv_cancel_left]
    change schwartzInner (Ω g₀ f.1) (phi0 E) ≠ 0
    rw [h1]
    have hfun : (fun y => (Ω (unipElem σ b hb) f.1).1 y * star ((Ω (torusElem σ hdeg aM) (phi0 E)).1 y)) =
        (fun y => star cM * (ψ (t * Algebra.norm F y) * f.1.1 y)) := by
      ext y
      rw [hNb y, haM y]
      by_cases hy : y ∈ ballK E (-(M : ℤ))
      · rw [if_pos hy]; ring
      · rw [if_neg hy, hs y hy, mul_zero, zero_mul, mul_zero]
    have hmem_psi : (fun y => ψ (t * Algebra.norm F y) * f.1.1 y) ∈ Schwartz E := by
      have : (fun y => ψ (t * Algebra.norm F y) * f.1.1 y) = (Ω (unipElem σ b hb) f.1).1 := by
        ext y; exact (hNb y).symm
      rw [this]; exact (Ω (unipElem σ b hb) f.1).2
    unfold schwartzInner
    rw [hfun, haarIntegral_smul (star cM) ⟨_, hmem_psi⟩]
    exact mul_ne_zero (star_ne_zero.mpr hcM0) ht_ne
  obtain ⟨r₁, _, hr₁⟩ := exists_congSubgroup_fixes_schwartz hdeg hunram σ hσ ψ hψ_triv hψ_nontriv
    δ hδ_skew hδ_unit γ hγ_unram Ω hΩ f₁.1
  let f_avg : W.toSubmodule := avgK hdeg hunram σ hσ W.toRepresentation r₁ f₁
  have hf_avg_S : f_avg ∈ S := avgK_mem hdeg hunram σ hσ S r₁ hf₁S
  have hf_avg_K : ∀ k : K_U2 σ, Ω k.1 f_avg.1 = f_avg.1 := fun k => by
    have hfixW : ∀ g ∈ congSubgroup hdeg hunram σ hσ r₁, W.toRepresentation g f₁ = f₁ :=
      fun g hg => Subtype.ext (hr₁ g hg)
    exact congrArg Subtype.val (avgK_K_fixed hdeg hunram σ hσ W.toRepresentation r₁ hfixW k)
  have hf_avg_span : f_avg.1 = f_avg.1.1 0 • phi0 E :=
    weil_K_fixed_eq_span_phi0 hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ Ω hΩ
      f_avg.1 hf_avg_K
  have hf_avg_inner : schwartzInner f_avg.1 (phi0 E) = schwartzInner f₁.1 (phi0 E) := by
    have hval : f_avg.1 = avgK hdeg hunram σ hσ Ω r₁ f₁.1 := by
      unfold f_avg avgK
      simp [W, Subrepresentation.toRepresentation]
    rw [hval]
    unfold avgK
    let H := (congSubgroup hdeg hunram σ hσ r₁).subgroupOf (K_U2 σ)
    haveI : Finite (K_U2 σ ⧸ H) := congSubgroup_finite_index hdeg hunram σ hσ r₁
    letI : Fintype (K_U2 σ ⧸ H) := Fintype.ofFinite _
    rw [schwartzInner_smul_left, schwartzInner_sum_left]
    have hterm : ∀ q : K_U2 σ ⧸ H,
        schwartzInner (Ω (Quotient.out q).1 f₁.1) (phi0 E) = schwartzInner f₁.1 (phi0 E) := by
      intro q
      conv_lhs => rw [← phi0_K_fixed hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram Ω hΩ
        (Quotient.out q)]
      exact weil_unitary hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unit Ω hΩ
        (Quotient.out q).1 f₁.1 (phi0 E)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card (K_U2 σ ⧸ H) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩))
    field_simp [hne]
  have hc0 : f_avg.1.1 0 ≠ 0 := by
    intro h0
    rw [hf_avg_span, h0, zero_smul] at hf_avg_inner
    have hz : schwartzInner (0 : Schwartz E) (phi0 E) = 0 := by
      unfold schwartzInner haarIntegral
      have : (fun y => (0 : Schwartz E).1 y * star ((phi0 E).1 y)) = fun _ => (0 : ℂ) := by
        ext y; change (0 : ℂ) * _ = 0; simp
      rw [this]; simp
    rw [hz] at hf_avg_inner
    exact hinner_ne hf_avg_inner.symm
  let c : ℂ := f_avg.1.1 0
  have hphi0_eq : phi0W = c⁻¹ • f_avg := by
    apply Subtype.ext
    change phi0 E = c⁻¹ • f_avg.1
    rw [hf_avg_span]
    change phi0 E = c⁻¹ • (c • phi0 E)
    rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
  change phi0W ∈ S
  rw [hphi0_eq]
  exact S.toSubmodule.smul_mem _ hf_avg_S

/-- Irreducibility of `W = S(E)^{E¹}` as a `U(W_2)`-representation. -/
lemma W_isIrreducible (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ) (hγ_unit : ∀ a : Eˣ, ‖γ a‖ = 1)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω) :
    IsSimpleOrder (Subrepresentation
      (W_subrep hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ).toRepresentation) := by
  classical
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  let W := W_subrep hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ
  have hδ0 : δ ≠ 0 := by intro h0; rw [h0, map_zero] at hδ_unit; exact zero_ne_one hδ_unit
  have hσδ : σ δ = -δ := eq_neg_of_add_eq_zero_right (add_comm δ (σ δ) ▸ hδ_skew)
  let phi0W : W.toSubmodule := ⟨phi0 E, phi0_mem_W hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ⟩
  have hphi0W_ne : phi0W ≠ 0 := fun h => phi0_ne_zero (congrArg Subtype.val h)
  haveI : Nontrivial (Subrepresentation W.toRepresentation) :=
    ⟨⟨⊥, ⊤, fun hbot => by
      have hmem : phi0W ∈ (⊥ : Subrepresentation W.toRepresentation) := by rw [hbot]; trivial
      exact hphi0W_ne hmem⟩⟩
  refine ⟨fun S => ?_⟩
  · by_cases hSbot : S = ⊥
    · exact Or.inl hSbot
    · right
      have hphi0_in_S : phi0W ∈ S :=
        W_subrep_contains_phi0 hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
          γ hγ_unit hγ_unram Ω hΩ S hSbot
      -- Step B: Every f ∈ W is a finite linear combination of U(W_2)-translates of phi0W, hence in S!
      ext f
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨M₀, s₀, hs₀, hi₀⟩ := (mem_schwartz_iff f.1.1).mp f.1.2
      let M : ℕ := max M₀ 1
      let s : ℕ := max s₀ 1
      have hs : ∀ y, y ∉ ballK E (-(M : ℤ)) → f.1.1 y = 0 :=
        fun y hy => hs₀ y (fun h => hy (ballK_anti (by omega) h))
      have hi : ∀ y z, z ∈ ballK E (s : ℤ) → f.1.1 (y + z) = f.1.1 y :=
        fun y z hz => hi₀ y z (ballK_anti (by omega) hz)
      let r : ℕ := 3 * s + 2 * M + 2
      let QF := ballK F (-(r : ℤ)) ⧸ (ballK F ((2 * M : ℕ) : ℤ)).addSubgroupOf (ballK F (-(r : ℤ)))
      let QN := ballK F (-((2 * M : ℕ) : ℤ)) ⧸ (ballK F (r : ℤ)).addSubgroupOf (ballK F (-((2 * M : ℕ) : ℤ)))
      have hfcF := ballK_quot_finite_and_card F (-(r : ℤ)) (r + 2 * M)
      have haddF : -(r : ℤ) + ((r + 2 * M : ℕ) : ℤ) = ((2 * M : ℕ) : ℤ) := by omega
      rw [haddF] at hfcF
      have : Finite QF := hfcF.1
      haveI : Fintype QF := Fintype.ofFinite QF
      have hfcN := ballK_quot_finite_and_card F (-((2 * M : ℕ) : ℤ)) (2 * M + r)
      have haddN : -((2 * M : ℕ) : ℤ) + ((2 * M + r : ℕ) : ℤ) = (r : ℤ) := by omega
      rw [haddN] at hfcN
      have : Finite QN := hfcN.1
      haveI : Fintype QN := Fintype.ofFinite QN
      obtain ⟨aM, cM, hcM0, haM⟩ := torus_phi0_ballE hdeg hunram σ ψ δ γ hγ_unit Ω hΩ M
      let hM : W.toSubmodule := W.toRepresentation (torusElem σ hdeg aM) phi0W
      have hhM_S : hM ∈ S := S.apply_mem_toSubmodule _ hphi0_in_S
      let valN : QN → ℂ := fun qn =>
        if hex : ∃ y : E, y ∈ ballK E (-(M : ℤ)) ∧ Algebra.norm F y - (Quotient.out qn).1 ∈ ballK F (r : ℤ) then
          f.1.1 (Classical.choose hex)
        else 0
      let b_of : QF → E := fun qt => δ⁻¹ * algebraMap F E (Quotient.out qt).1
      have hb_of : ∀ qt : QF, b_of qt + σ (b_of qt) = 0 := fun qt => by
        simp only [b_of, map_mul, map_inv₀, hσδ, σ.commutes, inv_neg]; ring
      let g_lin : W.toSubmodule :=
        ((Fintype.card QF : ℂ) * cM)⁻¹ • ∑ qt : QF,
          (∑ qn : QN, valN qn * ψ (-(Quotient.out qt).1 * (Quotient.out qn).1)) •
            W.toRepresentation (unipElem σ (b_of qt) (hb_of qt)) hM
      have hg_in_S : g_lin ∈ S :=
        S.toSubmodule.smul_mem _ (S.toSubmodule.sum_mem fun qt _ =>
          S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule _ hhM_S))
      have hf_eq_g : f = g_lin := by
        apply Subtype.ext; apply Subtype.ext; ext y
        have hsum_eval : ∀ (L : Finset QF) (Ffn : QF → W.toSubmodule),
            (∑ qt ∈ L, Ffn qt).1.1 y = ∑ qt ∈ L, (Ffn qt).1.1 y := by
          intro L Ffn
          induction L using Finset.induction with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change (Ffn a).1.1 y + (∑ qt ∈ s, Ffn qt).1.1 y = _
            rw [ih]
        have hg_val : g_lin.1.1 y =
            ((Fintype.card QF : ℂ) * cM)⁻¹ * ∑ qt : QF,
              (∑ qn : QN, valN qn * ψ (-(Quotient.out qt).1 * (Quotient.out qn).1)) *
                (ψ ((Quotient.out qt).1 * Algebra.norm F y) * (if y ∈ ballK E (-(M : ℤ)) then cM else 0)) := by
          change ((Fintype.card QF : ℂ) * cM)⁻¹ *
              (∑ qt : QF, (∑ qn : QN, valN qn * ψ (-(Quotient.out qt).1 * (Quotient.out qn).1)) •
                W.toRepresentation (unipElem σ (b_of qt) (hb_of qt)) hM).1.1 y = _
          rw [hsum_eval]
          congr 1; refine Finset.sum_congr rfl fun qt _ => ?_
          change _ * (Ω (unipElem σ (b_of qt) (hb_of qt)) hM.1).1 y = _
          rw [hΩ.2.1 (b_of qt) (hb_of qt) hM.1 y]
          have hst := skew_trace_eq hdeg hunram σ hσ δ hδ_skew hδ_unit (hb_of qt)
          rw [hst.2.1 y]
          have ht_eq : (2 : F)⁻¹ * Algebra.trace F E (δ * b_of qt) = (Quotient.out qt).1 := by
            apply (algebraMap F E).injective
            rw [hst.1]; simp only [b_of]; field_simp [hδ0]
          rw [ht_eq]
          change _ * (_ * (Ω (torusElem σ hdeg aM) (phi0 E)).1 y) = _
          rw [haM y]
        rw [hg_val]
        by_cases hy : y ∈ ballK E (-(M : ℤ))
        · rw [if_pos hy]
          have hNy_mem : Algebra.norm F y ∈ ballK F (-((2 * M : ℕ) : ℤ)) := by
            by_cases hy0 : y = 0
            · have h0 : Algebra.norm F (0 : E) = 0 := by
                apply (algebraMap F E).injective
                rw [(trace_and_norm_eq hdeg σ hσ δ hδ_skew hδ0 0).2, zero_mul, map_zero]
              rw [hy0, h0]; exact zero_mem _
            · rw [mem_ballK_iff, valInt_eq_coe_intLog hy0, WithZero.coe_le_coe,
                Multiplicative.ofAdd_le] at hy
              have hNy0 : Algebra.norm F y ≠ 0 := fun h => hy0 ((Algebra.norm_eq_zero_iff (R := F)).mp h)
              rw [mem_ballK_iff, valInt_eq_coe_intLog hNy0,
                intLog_norm hdeg hunram σ hσ δ hδ_skew hδ0 hy0, WithZero.coe_le_coe,
                Multiplicative.ofAdd_le]
              omega
          let qy : QN := QuotientAddGroup.mk ⟨Algebra.norm F y, hNy_mem⟩
          have hswap :
              ∑ qt : QF, (∑ qn : QN, valN qn * ψ (-(Quotient.out qt).1 * (Quotient.out qn).1)) *
                (ψ ((Quotient.out qt).1 * Algebra.norm F y) * cM) =
              cM * ∑ qn : QN, valN qn *
                ∑ qt : QF, ψ ((Quotient.out qt).1 * (Algebra.norm F y - (Quotient.out qn).1)) := by
            calc _ = cM * ∑ qt : QF, ∑ qn : QN, valN qn *
                  ψ ((Quotient.out qt).1 * (Algebra.norm F y - (Quotient.out qn).1)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun qt _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun qn _ => ?_
                  have : valN qn * ψ (-(Quotient.out qt).1 * (Quotient.out qn).1) *
                      (ψ ((Quotient.out qt).1 * Algebra.norm F y) * cM) =
                      cM * (valN qn * (ψ (-(Quotient.out qt).1 * (Quotient.out qn).1) *
                        ψ ((Quotient.out qt).1 * Algebra.norm F y))) := by ring
                  rw [this, ← ψ.map_add_eq_mul]
                  congr 3; ring
              _ = _ := by
                  congr 1; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun qn _ => (Finset.mul_sum _ _ _).symm
          rw [hswap]
          have hinner_N : ∀ qn : QN,
              ∑ qt : QF, ψ ((Quotient.out qt).1 * (Algebra.norm F y - (Quotient.out qn).1)) =
              if qn = qy then (Fintype.card QF : ℂ) else 0 := by
            intro qn
            rw [ballF_char_sum_orthog ψ hψ_triv hψ_nontriv M r _ (sub_mem hNy_mem (Quotient.out qn).2)]
            have hiff_q : Algebra.norm F y - (Quotient.out qn).1 ∈ ballK F (r : ℤ) ↔ qn = qy := by
              constructor
              · intro hdr
                have hmk : QuotientAddGroup.mk
                    (s := (ballK F (r : ℤ)).addSubgroupOf (ballK F (-((2 * M : ℕ) : ℤ))))
                    (⟨Algebra.norm F y, hNy_mem⟩ - Quotient.out qn) = 0 := by
                  rw [QuotientAddGroup.eq_zero_iff]; exact hdr
                rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_eq_zero] at hmk
                exact hmk.symm
              · rintro rfl
                have hmk : QuotientAddGroup.mk
                    (s := (ballK F (r : ℤ)).addSubgroupOf (ballK F (-((2 * M : ℕ) : ℤ))))
                    (⟨Algebra.norm F y, hNy_mem⟩ - Quotient.out qy) = 0 := by
                  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
                rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
            by_cases hq : qn = qy
            · rw [if_pos (hiff_q.mpr hq), if_pos hq]
            · rw [if_neg (fun h => hq (hiff_q.mp h)), if_neg hq]
          simp_rw [hinner_N]
          have hsum_delta : ∑ qn : QN, valN qn * (if qn = qy then (Fintype.card QF : ℂ) else 0) =
              valN qy * (Fintype.card QF : ℂ) := by
            rw [Finset.sum_eq_single qy]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ qy) h
          rw [hsum_delta]
          have hval_qy : valN qy = f.1.1 y := by
            have hex : ∃ y' : E, y' ∈ ballK E (-(M : ℤ)) ∧
                Algebra.norm F y' - (Quotient.out qy).1 ∈ ballK F (r : ℤ) := by
              refine ⟨y, hy, ?_⟩
              have hmk : QuotientAddGroup.mk
                  (s := (ballK F (r : ℤ)).addSubgroupOf (ballK F (-((2 * M : ℕ) : ℤ))))
                  (⟨Algebra.norm F y, hNy_mem⟩ - Quotient.out qy) = 0 := by
                rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
              rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
            simp only [valN, dif_pos hex]
            have hspec := Classical.choose_spec hex
            have hNdiff : Algebra.norm F (Classical.choose hex) - Algebra.norm F y ∈ ballK F (r : ℤ) := by
              have hqy_diff : Algebra.norm F y - (Quotient.out qy).1 ∈ ballK F (r : ℤ) := by
                have hmk : QuotientAddGroup.mk
                    (s := (ballK F (r : ℤ)).addSubgroupOf (ballK F (-((2 * M : ℕ) : ℤ))))
                    (⟨Algebra.norm F y, hNy_mem⟩ - Quotient.out qy) = 0 := by
                  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', sub_self]
                rw [QuotientAddGroup.eq_zero_iff] at hmk; exact hmk
              have : Algebra.norm F (Classical.choose hex) - Algebra.norm F y =
                  (Algebra.norm F (Classical.choose hex) - (Quotient.out qy).1) -
                  (Algebra.norm F y - (Quotient.out qy).1) := by ring
              rw [this]; exact sub_mem hspec.2 hqy_diff
            exact W_depends_only_on_norm_mod hdeg hunram σ hσ δ hδ_skew hδ_unit f.2 (by omega) hi hy hNdiff
          have hQF0 : (Fintype.card QF : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨0⟩))
          rw [hval_qy]
          field_simp [hQF0, hcM0]
        · rw [if_neg hy, hs y hy]
          simp
      rw [hf_eq_g]
      exact hg_in_S

/-- Subquotient `U / ⊥` is canonically equivalent to `U.toRepresentation`. -/
noncomputable def subquotientBotEquiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (U : Subrepresentation ρ) :
    U.toRepresentation.Equiv (subquotientRep (⊥ : Subrepresentation ρ) U bot_le) := by
  let Sbot : Submodule ℂ U.toSubmodule := (⊥ : Subrepresentation ρ).toSubmodule.comap U.toSubmodule.subtype
  have hSbot : Sbot = ⊥ := by
    ext x
    simp only [Sbot, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  let Φ : Representation.IntertwiningMap U.toRepresentation (subquotientRep ⊥ U bot_le) :=
    { toLinearMap := Submodule.mkQ Sbot
      isIntertwining' := fun g => by ext x; rfl }
  have hbij : Function.Bijective Φ := by
    refine ⟨fun x₁ x₂ h => ?_, Submodule.Quotient.mk_surjective Sbot⟩
    change Submodule.Quotient.mk x₁ = Submodule.Quotient.mk x₂ at h
    rw [Submodule.Quotient.eq, hSbot, Submodule.mem_bot, sub_eq_zero] at h
    exact h
  exact Φ.ofBijective hbij

lemma isIrreducible_of_equiv {G V W : Type*} [Group G] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
    (e : ρ.Equiv τ) [h : IsSimpleOrder (Subrepresentation ρ)] :
    IsSimpleOrder (Subrepresentation τ) := by
  haveI : Nontrivial (Subrepresentation τ) :=
    ⟨⟨⊥, ⊤, fun hbot => by
      have hne : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
      apply hne
      ext v
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hv : e v ∈ (⊥ : Subrepresentation τ) := by rw [hbot]; trivial
      change e v = 0 at hv
      have hv0 : v = 0 := e.toLinearEquiv.injective (hv.trans (map_zero e.toLinearEquiv).symm)
      rw [hv0]; exact (⊥ : Subrepresentation ρ).toSubmodule.zero_mem⟩⟩
  refine ⟨fun S => ?_⟩
  · let S' : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule.comap e.toLinearMap
        apply_mem_toSubmodule := fun g v hv => by
          change e (ρ g v) ∈ S.toSubmodule
          have hcomm := congrArg (fun L : V →ₗ[ℂ] W => L v) (e.isIntertwining' g)
          change e (ρ g v) = τ g (e v) at hcomm
          rw [hcomm]
          exact S.apply_mem_toSubmodule g hv }
    rcases IsSimpleOrder.eq_bot_or_eq_top S' with hbot | htop
    · left
      ext w
      constructor
      · intro hw
        let v : V := e.toLinearEquiv.symm w
        have hv : v ∈ S' := by
          change e.toLinearEquiv (e.toLinearEquiv.symm w) ∈ S.toSubmodule
          rw [e.toLinearEquiv.apply_symm_apply]
          exact hw
        rw [hbot] at hv
        have hv0 : v = 0 := hv
        have hw0 : w = 0 := by
          calc w = e.toLinearEquiv v := (e.toLinearEquiv.apply_symm_apply w).symm
            _ = e.toLinearEquiv 0 := by rw [hv0]
            _ = 0 := map_zero _
        rw [hw0]; exact (⊥ : Subrepresentation τ).toSubmodule.zero_mem
      · intro hw; change w = 0 at hw; rw [hw]; exact S.toSubmodule.zero_mem
    · right
      ext w
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      let v : V := e.toLinearEquiv.symm w
      have hv : v ∈ S' := by rw [htop]; trivial
      change e.toLinearEquiv (e.toLinearEquiv.symm w) ∈ S.toSubmodule at hv
      rwa [e.toLinearEquiv.apply_symm_apply] at hv

/-- The Rallis intertwiner `R : Ω → Ind_B^{U(W_2)}(γ)` given by `(R f)(g) = (Ω(g) f)(0)`. -/
noncomputable def rallisMap (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω) :
    Representation.IntertwiningMap Ω (parabolicInd σ γ) where
  toLinearMap :=
    { toFun := fun f =>
        ⟨fun g => (Ω g f).1 0,
          ⟨fun b g => by
            have hb_fac := u2_bruhat_cell0 hdeg b.1 b.2
            have ha_eq : Units.mk0 (b.1.1.1 0 0) (u2_bruhat_cell0_aux hdeg b.1 b.2).1 = borelTopLeft σ b := by
              ext; rfl
            dsimp only
            rw [hb_fac, ha_eq, mul_assoc, Ω.map_mul, Ω.map_mul, Module.End.mul_apply,
              Module.End.mul_apply, hΩ.1, mul_zero, hΩ.2.1]
            simp,
           by
            obtain ⟨r, _, hr⟩ := exists_congSubgroup_fixes_schwartz hdeg hunram σ hσ ψ hψ_triv
              hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram Ω hΩ f
            refine ⟨congSubgroup hdeg hunram σ hσ r, isOpen_congSubgroup hdeg hunram σ hσ r,
              fun g u hu => ?_⟩
            dsimp only
            rw [Ω.map_mul, Module.End.mul_apply, hr u hu]⟩⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; ext g
        change (Ω g (f₁ + f₂)).1 0 = (Ω g f₁).1 0 + (Ω g f₂).1 0
        rw [map_add]; rfl
      map_smul' := fun c f => by
        apply Subtype.ext; ext g
        change (Ω g (c • f)).1 0 = c * (Ω g f).1 0
        rw [map_smul]; rfl }
  isIntertwining' h := by
    apply LinearMap.ext; intro f
    apply Subtype.ext; ext g
    change (Ω g (Ω h f)).1 0 = (Ω (g * h) f).1 0
    rw [Ω.map_mul, Module.End.mul_apply]

lemma parabolicInd_K_fixed_eq_span (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
    (hψ_nontriv : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
    (δ : E) (hδ_skew : δ + σ δ = 0) (hδ_unit : valInt E δ = 1)
    (γ : Eˣ →* ℂ)
    (hγ_unram : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
    (Ω : Representation ℂ (U2 σ) (Schwartz E))
    (hΩ : IsWeilRep σ hdeg ψ δ γ Ω)
    (Φ : ParabolicIndSpace σ γ) (hΦ : ∀ k : K_U2 σ, parabolicInd σ γ k.1 Φ = Φ) :
    Φ = Φ.1 1 • rallisMap hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram Ω hΩ (phi0 E) := by
  let R := rallisMap hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram Ω hΩ
  have hR0_K : ∀ k : K_U2 σ, parabolicInd σ γ k.1 (R (phi0 E)) = R (phi0 E) := fun k => by
    have hcomm := congrArg (fun L : Schwartz E →ₗ[ℂ] ParabolicIndSpace σ γ => L (phi0 E)) (R.isIntertwining' k.1)
    change R (Ω k.1 (phi0 E)) = parabolicInd σ γ k.1 (R (phi0 E)) at hcomm
    rw [← hcomm, phi0_K_fixed hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram Ω hΩ k]
  have hR0_1 : (R (phi0 E)).1 1 = 1 := by
    change (Ω 1 (phi0 E)).1 0 = 1
    rw [Ω.map_one]; exact phi0_apply_zero
  apply Subtype.ext; ext g
  obtain ⟨b, k, rfl⟩ := u2_iwasawa hdeg hunram σ hσ g
  have hΦk : Φ.1 (b.1 * k.1) = Φ.1 b.1 := by
    have := congrArg (fun Ψ : ParabolicIndSpace σ γ => Ψ.1 b.1) (hΦ k)
    exact this
  have hR0k : (R (phi0 E)).1 (b.1 * k.1) = (R (phi0 E)).1 b.1 := by
    have := congrArg (fun Ψ : ParabolicIndSpace σ γ => Ψ.1 b.1) (hR0_K k)
    exact this
  change Φ.1 (b.1 * k.1) = Φ.1 1 * (R (phi0 E)).1 (b.1 * k.1)
  rw [hΦk, hR0k]
  have hb1 : b.1 = b.1 * 1 := (mul_one _).symm
  rw [hb1, Φ.2.1 b 1, (R (phi0 E)).2.1 b 1, hR0_1, mul_one]
  ring

/-- Master subquotient uniqueness lemma: for any smooth representation `ρ` of `U(W_2)` with
1-dimensional `K`-invariants `ℂ • v₀` and an irreducible subrepresentation `W` containing `v₀`,
every irreducible unramified subquotient `U / L` of `ρ` is equivalent to `W`. -/
lemma subquotient_equiv_of_irred_spherical (hdeg : Module.finrank F E = 2)
    (hunram : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ AlgEquiv.refl)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (U2 σ) V)
    (hsmooth : ∀ v : V, ∃ r : ℕ, ∀ g ∈ congSubgroup hdeg hunram σ hσ r, ρ g v = v)
    (v₀ : V) (hv₀_ne : v₀ ≠ 0)
    (hK_dim : ∀ v : V, (∀ k : K_U2 σ, ρ k.1 v = v) → ∃ c : ℂ, v = c • v₀)
    (W : Subrepresentation ρ) [hW_irred : IsSimpleOrder (Subrepresentation W.toRepresentation)]
    (hv₀_W : v₀ ∈ W)
    (L U : Subrepresentation ρ) (hLU : L ≤ U)
    (hconst : IsUnramifiedConstituent (K_U2 σ) ρ L U hLU) :
    Nonempty (W.toRepresentation.Equiv (subquotientRep L U hLU)) := by
  haveI : Representation.IsIrreducible (subquotientRep L U hLU) := hconst.1
  haveI : @Representation.IsIrreducible (U2 σ) ℂ W.toSubmodule _ _ _ _ W.toRepresentation := hW_irred
  rcases hconst.2 with ⟨q, hq_ne, hq_K⟩
  let S_L : Submodule ℂ U.toSubmodule := L.toSubmodule.comap U.toSubmodule.subtype
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S_L q
  obtain ⟨r, hr⟩ := hsmooth u.1
  let π : Representation.IntertwiningMap U.toRepresentation (subquotientRep L U hLU) :=
    { toLinearMap := Submodule.mkQ S_L
      isIntertwining' := fun g => by ext x; rfl }
  let u_avg : U.toSubmodule := avgK hdeg hunram σ hσ U.toRepresentation r u
  have hu_avg_val : u_avg.1 = avgK hdeg hunram σ hσ ρ r u.1 := by
    unfold u_avg avgK; simp [Subrepresentation.toRepresentation]
  have hu_avg_K : ∀ k : K_U2 σ, ρ k.1 u_avg.1 = u_avg.1 := fun k => by
    rw [hu_avg_val]
    exact avgK_K_fixed hdeg hunram σ hσ ρ r hr k
  have hπ_avg : π u_avg = Submodule.Quotient.mk u := by
    rw [avgK_map hdeg hunram σ hσ π r u]
    exact avgK_eq_self_of_K_fixed hdeg hunram σ hσ (subquotientRep L U hLU) r hq_K
  obtain ⟨c, hc⟩ := hK_dim u_avg.1 hu_avg_K
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    have hu0 : u_avg = 0 := Subtype.ext hc
    rw [hu0, map_zero] at hπ_avg
    exact hq_ne hπ_avg.symm
  have hv₀_U : v₀ ∈ U := by
    have : v₀ = c⁻¹ • u_avg.1 := by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [this]; exact U.toSubmodule.smul_mem _ u_avg.2
  have hv₀_notL : v₀ ∉ L := by
    intro hvL
    have hu_avg_L : u_avg ∈ S_L := by
      change u_avg.1 ∈ L.toSubmodule
      rw [hc]; exact L.toSubmodule.smul_mem c hvL
    have h0 : π u_avg = 0 := (Submodule.Quotient.mk_eq_zero S_L).mpr hu_avg_L
    rw [hπ_avg] at h0
    exact hq_ne h0
  -- Since v₀ ∈ W ∩ U and W is irreducible, W ≤ U!
  have hWU : W ≤ U := by
    let SU : Subrepresentation W.toRepresentation :=
      { toSubmodule := U.toSubmodule.comap W.toSubmodule.subtype
        apply_mem_toSubmodule := fun g w hw => U.apply_mem_toSubmodule g hw }
    have hSU_ne : SU ≠ ⊥ := by
      intro hbot
      have hmem : (⟨v₀, hv₀_W⟩ : W.toSubmodule) ∈ (⊥ : Subrepresentation W.toRepresentation) := by
        rw [← hbot]; exact hv₀_U
      exact hv₀_ne (congrArg Subtype.val hmem)
    have hSU_top : SU = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top SU).resolve_left hSU_ne
    intro w hw
    have : (⟨w, hw⟩ : W.toSubmodule) ∈ SU := by rw [hSU_top]; trivial
    exact this
  let Φ : Representation.IntertwiningMap W.toRepresentation (subquotientRep L U hLU) :=
    { toLinearMap :=
        { toFun := fun w => Submodule.Quotient.mk ⟨w.1, hWU w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      isIntertwining' := fun g => by ext w; rfl }
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have hv0 : Φ ⟨v₀, hv₀_W⟩ = 0 := by rw [h0]; rfl
    have hvL : v₀ ∈ L := (Submodule.Quotient.mk_eq_zero S_L).mp hv0
    exact hv₀_notL hvL
  have hbij : Function.Bijective Φ :=
    (Representation.IsIrreducible.bijective_or_eq_zero Φ).resolve_right hΦ_ne
  exact ⟨Φ.ofBijective hbij⟩

end UnramifiedConstituent

end Mo406506Proof

theorem OMA.solution : type_of% @OMA.S_mo_406506.main := by
  intro F E _ _ _ _ _ _ _ _ _ _ _ hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit
    γ hγ_unit hγ_unram hγ_res
  open OMA.S_mo_406506 Mo406506Proof in
  refine ⟨⟨weilRep hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res,
    weilRep_isWeilRep hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram hγ_res⟩,
    fun Ω hΩ => ?_⟩
  let W := W_subrep hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ
  haveI hW_irred : IsSimpleOrder (Subrepresentation W.toRepresentation) :=
    W_isIrreducible hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unit hγ_unram Ω hΩ
  have hphi0_W : phi0 E ∈ W :=
    phi0_mem_W hdeg hunram σ hσ ψ hψ_triv δ hδ_skew hδ_unit γ Ω hΩ
  have hphi0_K : ∀ k : K_U2 σ, Ω k.1 (phi0 E) = phi0 E :=
    phi0_K_fixed hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram Ω hΩ
  -- Part 1: W is an irreducible unramified subrepresentation of Ω containing all K-fixed vectors
  have hW_const : IsUnramifiedConstituent (K_U2 σ) Ω ⊥ W bot_le := by
    let eBot := subquotientBotEquiv W
    refine ⟨isIrreducible_of_equiv eBot, eBot ⟨phi0 E, hphi0_W⟩, ?_, fun k => ?_⟩
    · intro h0
      have : (⟨phi0 E, hphi0_W⟩ : W.toSubmodule) = 0 :=
        eBot.toLinearEquiv.injective (h0.trans (map_zero eBot.toLinearEquiv).symm)
      exact phi0_ne_zero (congrArg Subtype.val this)
    · have hcomm := congrArg (fun L => L ⟨phi0 E, hphi0_W⟩) (eBot.isIntertwining' k.1)
      change eBot (W.toRepresentation k.1 ⟨phi0 E, hphi0_W⟩) =
        subquotientRep ⊥ W bot_le k.1 (eBot ⟨phi0 E, hphi0_W⟩) at hcomm
      rw [← hcomm]
      congr 1; exact Subtype.ext (hphi0_K k)
  have hW_allK : ∀ f : Schwartz E, (∀ k : K_U2 σ, Ω k.1 f = f) → f ∈ W := by
    intro f hf
    rw [weil_K_fixed_eq_span_phi0 hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ Ω hΩ f hf]
    exact W.toSubmodule.smul_mem _ hphi0_W
  -- Part 2: W' = range(R|_W) is an irreducible unramified subrepresentation of parabolicInd
  let R := rallisMap hdeg hunram σ hσ ψ hψ_triv hψ_nontriv δ hδ_skew hδ_unit γ hγ_unram Ω hΩ
  let RW : Representation.IntertwiningMap W.toRepresentation (parabolicInd σ γ) :=
    { toLinearMap := R.toLinearMap.comp W.toSubmodule.subtype
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro w
        exact congrArg (fun L : Schwartz E →ₗ[ℂ] ParabolicIndSpace σ γ => L w.1) (R.isIntertwining' g) }
  have hR_phi0_ne : R (phi0 E) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun Φ : ParabolicIndSpace σ γ => Φ.1 1) h0
    change (Ω 1 (phi0 E)).1 0 = 0 at h1
    rw [Ω.map_one, Module.End.one_apply, phi0_apply_zero] at h1
    exact one_ne_zero h1
  have hRW_inj : Function.Injective RW := by
    have hker_ne_top : RW.ker ≠ ⊤ := by
      intro htop
      have hmem : (⟨phi0 E, hphi0_W⟩ : W.toSubmodule) ∈ RW.ker := by rw [htop]; trivial
      exact hR_phi0_ne hmem
    have hker_bot : RW.ker = ⊥ := (IsSimpleOrder.eq_bot_or_eq_top RW.ker).resolve_right hker_ne_top
    intro w₁ w₂ heq
    have hsub : w₁ - w₂ ∈ RW.ker := by
      change RW.toLinearMap (w₁ - w₂) = 0
      rw [map_sub RW.toLinearMap w₁ w₂]
      exact sub_eq_zero.mpr heq
    rw [hker_bot] at hsub
    change w₁ - w₂ = 0 at hsub
    exact sub_eq_zero.mp hsub
  let W' : Subrepresentation (parabolicInd σ γ) := RW.range
  let RW_to_W' : Representation.IntertwiningMap W.toRepresentation W'.toRepresentation :=
    { toLinearMap :=
        { toFun := fun w => ⟨RW w, ⟨w, rfl⟩⟩
          map_add' := fun w₁ w₂ => Subtype.ext (map_add RW w₁ w₂)
          map_smul' := fun c w => Subtype.ext (map_smul RW c w) }
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro w
        apply Subtype.ext
        exact congrArg (fun L : W.toSubmodule →ₗ[ℂ] ParabolicIndSpace σ γ => L w) (RW.isIntertwining' g) }
  have hRW_bij : Function.Bijective RW_to_W' :=
    ⟨fun w₁ w₂ h => hRW_inj (congrArg Subtype.val h),
     fun ⟨_, w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  let eWW' : W.toRepresentation.Equiv W'.toRepresentation := RW_to_W'.ofBijective hRW_bij
  haveI hW'_irred : IsSimpleOrder (Subrepresentation W'.toRepresentation) :=
    isIrreducible_of_equiv eWW'
  have hR_phi0_W' : R (phi0 E) ∈ W' := ⟨⟨phi0 E, hphi0_W⟩, rfl⟩
  have hR_phi0_K : ∀ k : K_U2 σ, parabolicInd σ γ k.1 (R (phi0 E)) = R (phi0 E) := fun k => by
    have hcomm := congrArg (fun L : Schwartz E →ₗ[ℂ] ParabolicIndSpace σ γ => L (phi0 E)) (R.isIntertwining' k.1)
    change R (Ω k.1 (phi0 E)) = parabolicInd σ γ k.1 (R (phi0 E)) at hcomm
    rw [← hcomm, hphi0_K k]
  have hW'_const : IsUnramifiedConstituent (K_U2 σ) (parabolicInd σ γ) ⊥ W' bot_le := by
    let eBot' := subquotientBotEquiv W'
    refine ⟨isIrreducible_of_equiv eBot', eBot' ⟨R (phi0 E), hR_phi0_W'⟩, ?_, fun k => ?_⟩
    · intro h0
      have : (⟨R (phi0 E), hR_phi0_W'⟩ : W'.toSubmodule) = 0 :=
        eBot'.toLinearEquiv.injective (h0.trans (map_zero eBot'.toLinearEquiv).symm)
      exact hR_phi0_ne (congrArg Subtype.val this)
    · have hcomm := congrArg (fun L => L ⟨R (phi0 E), hR_phi0_W'⟩) (eBot'.isIntertwining' k.1)
      change eBot' (W'.toRepresentation k.1 ⟨R (phi0 E), hR_phi0_W'⟩) =
        subquotientRep ⊥ W' bot_le k.1 (eBot' ⟨R (phi0 E), hR_phi0_W'⟩) at hcomm
      rw [← hcomm]
      congr 1; exact Subtype.ext (hR_phi0_K k)
  -- Part 3: Uniqueness and equivalence of all irreducible unramified constituents!
  refine ⟨⟨W, hW_const, hW_allK⟩, ⟨⊥, W', bot_le, hW'_const⟩, ?_⟩
  intro L₁ U₁ h₁ L₂ U₂ h₂ hconst₁ hconst₂
  have hsmooth_Ω : ∀ f : Schwartz E, ∃ r : ℕ, ∀ g ∈ congSubgroup hdeg hunram σ hσ r, Ω g f = f := by
    intro f
    obtain ⟨r, _, hr⟩ := exists_congSubgroup_fixes_schwartz hdeg hunram σ hσ ψ hψ_triv hψ_nontriv
      δ hδ_skew hδ_unit γ hγ_unram Ω hΩ f
    exact ⟨r, hr⟩
  have hsmooth_Ind : ∀ Φ : ParabolicIndSpace σ γ,
      ∃ r : ℕ, ∀ g ∈ congSubgroup hdeg hunram σ hσ r, parabolicInd σ γ g Φ = Φ := by
    intro Φ
    rcases Φ.2.2 with ⟨U, hU, hinv⟩
    obtain ⟨r, _, hr⟩ := exists_congSubgroup_le_of_isOpen hdeg hunram σ hσ U hU
    refine ⟨r, fun g hg => ?_⟩
    apply Subtype.ext; ext x
    exact hinv x g (hr hg)
  obtain ⟨e₁⟩ := subquotient_equiv_of_irred_spherical hdeg hunram σ hσ Ω hsmooth_Ω
    (phi0 E) phi0_ne_zero
    (fun f hf => ⟨f.1 0, weil_K_fixed_eq_span_phi0 hdeg hunram σ hσ ψ hψ_triv hψ_nontriv
      δ hδ_skew hδ_unit γ Ω hΩ f hf⟩)
    W hphi0_W L₁ U₁ h₁ hconst₁
  obtain ⟨e₂⟩ := subquotient_equiv_of_irred_spherical hdeg hunram σ hσ (parabolicInd σ γ) hsmooth_Ind
    (R (phi0 E)) hR_phi0_ne
    (fun Φ hΦ => ⟨Φ.1 1, parabolicInd_K_fixed_eq_span hdeg hunram σ hσ ψ hψ_triv hψ_nontriv
      δ hδ_skew hδ_unit γ hγ_unram Ω hΩ Φ hΦ⟩)
    W' hR_phi0_W' L₂ U₂ h₂ hconst₂
  exact ⟨e₁.symm.trans (eWW'.trans e₂)⟩
