import OMAStatements.S_mo_50926

/-!
# Proof of MO 50926 (Computation of relative class groups and relative units)

Complete proof of `OMA.S_mo_50926.main` following Cohen,
*Advanced Topics in Computational Number Theory* (GTM 193, Springer, 2000),
Theorem 7.1.5(4) and Section 7.3.3.
-/

open scoped NumberField nonZeroDivisors

namespace MO50926Proof

open OMA.S_mo_50926

section ArithmeticHelpers

/-- Given `d > 0` and `Nat.Coprime d m` with `m > 0`, there exist `v s : ℕ` with
`v * d = 1 + s * m`. -/
private lemma exists_mul_eq_one_add_mul {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hcop : Nat.Coprime d m) : ∃ v s : ℕ, v * d = 1 + s * m := by
  have : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime d hcop
  let v : ℕ := ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val + m
  have hv_pos : 0 < v := Nat.add_pos_right _ hm
  have hvd_pos : 1 ≤ v * d := Nat.mul_pos hv_pos hd
  have hmod : v * d ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [v]
    have h1 : ((((u⁻¹ : (ZMod m)ˣ) : ZMod m).val : ZMod m) + (m : ZMod m)) * (d : ZMod m) =
        ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ((u : (ZMod m)ˣ) : ZMod m) := by
      simp [u]
    rw [h1, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hdvd : m ∣ v * d - 1 := (Nat.modEq_iff_dvd' hvd_pos).mp hmod.symm
  obtain ⟨s, hs⟩ := hdvd
  have hs' : v * d - 1 = s * m := hs.trans (mul_comm m s)
  exact ⟨v, s, by omega⟩

/-- If `g ^ m = 1`, `g ^ d = 1`, `0 < d`, `0 < m`, and `Nat.Coprime d m`, then `g = 1`. -/
private lemma eq_one_of_pow_eq_one_of_coprime {G : Type*} [Group G] {g : G} {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hcop : Nat.Coprime d m) (hgd : g ^ d = 1) (hgm : g ^ m = 1) :
    g = 1 := by
  obtain ⟨v, s, hvs⟩ := exists_mul_eq_one_add_mul hd hm hcop
  calc
    g = g * (g ^ m) ^ s := by rw [hgm, one_pow, mul_one]
    _ = g ^ (1 + s * m) := by rw [pow_add, pow_one, mul_comm s m, pow_mul]
    _ = g ^ (v * d) := by rw [hvs]
    _ = (g ^ d) ^ v := by rw [mul_comm v d, pow_mul]
    _ = 1 := by rw [hgd, one_pow]

/-- If `v * d = 1 + s * m` and `g ^ m = 1`, then `g ^ (v * d) = g`. -/
private lemma pow_eq_self_of_mul_eq_one_add_mul {G : Type*} [Group G] {g : G} {v d s m : ℕ}
    (hvs : v * d = 1 + s * m) (hgm : g ^ m = 1) : g ^ (v * d) = g := by
  rw [hvs, pow_add, pow_one, mul_comm s m, pow_mul, hgm, one_pow, mul_one]

/-- In a commutative group, elements of `H ⊔ K` are products `h * k` with `h ∈ H` and `k ∈ K`. -/
private lemma mem_sup_iff_exists_mul {G : Type*} [CommGroup G] {H K : Subgroup G} {x : G} :
    x ∈ H ⊔ K ↔ ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  constructor
  · intro hx
    let S : Subgroup G :=
      { carrier := {y : G | ∃ h ∈ H, ∃ k ∈ K, h * k = y}
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
        mul_mem' := by
          rintro _ _ ⟨h1, hh1, k1, hk1, rfl⟩ ⟨h2, hh2, k2, hk2, rfl⟩
          exact ⟨h1 * h2, H.mul_mem hh1 hh2, k1 * k2, K.mul_mem hk1 hk2, by ac_rfl⟩
        inv_mem' := by
          rintro _ ⟨h, hh, k, hk, rfl⟩
          exact ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, by rw [mul_inv, mul_comm]⟩ }
    have hle : H ⊔ K ≤ S := sup_le
      (fun h hh => ⟨h, hh, 1, K.one_mem, mul_one h⟩)
      (fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩)
    exact hle hx
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact Subgroup.mul_mem_sup hh hk

/-- A commutative group `Q` receiving a surjective homomorphism from `Multiplicative (Fin r → ℤ)`
and killed by `d > 0` receives a surjective homomorphism from `Multiplicative (Fin r → ZMod d)`,
hence is finite with cardinality dividing `d ^ r`. -/
private lemma finite_and_card_dvd_of_surj_from_fin_int {Q : Type*} [CommGroup Q]
    {r d : ℕ} (hd : 0 < d) (q : Multiplicative (Fin r → ℤ) →* Q) (hq : Function.Surjective q)
    (hkill : ∀ b : Q, b ^ d = 1) :
    Finite Q ∧ Nat.card Q ∣ d ^ r := by
  have : NeZero d := ⟨hd.ne'⟩
  have hkillZ : ∀ b : Q, b ^ (d : ℤ) = 1 := fun b => by
    rw [zpow_natCast]
    exact hkill b
  let gen : Fin r → Q := fun i => q (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  let mkCoord : Fin r → Multiplicative (ZMod d) →* Q := fun i =>
    { toFun := fun x => (gen i) ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change (gen i) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          (gen i) ^ (Multiplicative.toAdd x).val * (gen i) ^ (Multiplicative.toAdd y).val
        set a := (Multiplicative.toAdd x).val
        set b := (Multiplicative.toAdd y).val
        have hdiv : d * ((a + b) / d) + (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
            a + b := by
          rw [ZMod.val_add]
          exact Nat.div_add_mod (a + b) d
        rw [← pow_add, ← hdiv, pow_add, pow_mul, hkill, one_pow, one_mul] }
  let φ : Multiplicative (Fin r → ZMod d) →* Q :=
    { toFun := fun v => ∏ i : Fin r, mkCoord i (Multiplicative.ofAdd (Multiplicative.toAdd v i))
      map_one' := by
        change ∏ i : Fin r, mkCoord i 1 = 1
        simp
      map_mul' := fun v w => by
        change ∏ i : Fin r, mkCoord i (Multiplicative.ofAdd
            (Multiplicative.toAdd v i + Multiplicative.toAdd w i)) =
          (∏ i : Fin r, mkCoord i (Multiplicative.ofAdd (Multiplicative.toAdd v i))) *
          (∏ i : Fin r, mkCoord i (Multiplicative.ofAdd (Multiplicative.toAdd w i)))
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ofAdd_add, map_mul] }
  have hφ_cast : ∀ v : Fin r → ℤ,
      φ (Multiplicative.ofAdd (fun i => (v i : ZMod d))) = q (Multiplicative.ofAdd v) := by
    intro v
    have hv : v = ∑ i : Fin r, (v i) • Pi.single i (1 : ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hq_eq : q (Multiplicative.ofAdd v) = ∏ i : Fin r, (gen i) ^ (v i) := by
      conv_lhs => rw [hv]
      rw [ofAdd_sum, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ofAdd_zsmul, map_zpow]
    rw [hq_eq]
    change ∏ i : Fin r, (gen i) ^ (v i : ZMod d).val = ∏ i : Fin r, (gen i) ^ (v i)
    refine Finset.prod_congr rfl fun i _ => ?_
    have hdiff : ((v i - ((v i : ZMod d).val : ℤ) : ℤ) : ZMod d) = 0 := by simp
    have hdvd : (d : ℤ) ∣ v i - ((v i : ZMod d).val : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hdiff
    obtain ⟨m, hm⟩ := hdvd
    have hveq : v i = ((v i : ZMod d).val : ℤ) + (d : ℤ) * m := by omega
    conv_rhs => rw [hveq]
    rw [zpow_add, zpow_mul, hkillZ, one_zpow, mul_one, zpow_natCast]
  have hφ_surj : Function.Surjective φ := fun b => by
    obtain ⟨v, rfl⟩ := hq b
    exact ⟨Multiplicative.ofAdd (fun i => (Multiplicative.toAdd v i : ZMod d)), hφ_cast _⟩
  have hfin : Finite Q := Finite.of_surjective φ hφ_surj
  have hcard : Nat.card Q ∣ d ^ r := by
    let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
    rw [← Nat.card_congr e.toEquiv]
    have hdvd_quot : Nat.card (Multiplicative (Fin r → ZMod d) ⧸ φ.ker) ∣
        Nat.card (Multiplicative (Fin r → ZMod d)) :=
      Subgroup.card_quotient_dvd_card φ.ker
    have hcard_dom : Nat.card (Multiplicative (Fin r → ZMod d)) = d ^ r := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    rwa [hcard_dom] at hdvd_quot
  exact ⟨hfin, hcard⟩

end ArithmeticHelpers

section Part1ClassGroup

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma mk0_idealRelNorm0_eq_of_mk0_eq {I J : (Ideal (𝓞 L))⁰}
    (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ClassGroup.mk0 (idealRelNorm0 K L I) = ClassGroup.mk0 (idealRelNorm0 K L J) := by
  rw [ClassGroup.mk0_eq_mk0_iff] at h ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := h
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 L) a, Algebra.intNorm (𝓞 K) (𝓞 L) b,
    (Algebra.intNorm_eq_zero (A := 𝓞 K) (B := 𝓞 L)).not.mpr ha,
    (Algebra.intNorm_eq_zero (A := 𝓞 K) (B := 𝓞 L)).not.mpr hb, ?_⟩
  have hnorm := congr_arg (Ideal.relNorm (𝓞 K)) hab
  simp only [map_mul, Ideal.relNorm_singleton] at hnorm
  exact hnorm

private lemma classGroupNorm_mk0 (I : (Ideal (𝓞 L))⁰) :
    classGroupNorm K L (ClassGroup.mk0 I) = ClassGroup.mk0 (idealRelNorm0 K L I) := by
  rw [ClassGroup.mk0_eq_quotientMk]
  change ClassGroup.mk0 (idealRelNorm0 K L
    ⟨ClassGroup.integralRep (FractionalIdeal.mk0 (FractionRing (𝓞 L)) I).1,
      ClassGroup.integralRep_mem_nonZeroDivisors
        (FractionalIdeal.mk0 (FractionRing (𝓞 L)) I).ne_zero⟩) =
    ClassGroup.mk0 (idealRelNorm0 K L I)
  apply mk0_idealRelNorm0_eq_of_mk0_eq K L
  rw [ClassGroup.mk0_integralRep, ClassGroup.mk_mk0]

private lemma classGroupNorm_extendedHom (c : ClassGroup (𝓞 K)) :
    classGroupNorm K L (ClassGroup.extendedHom (𝓞 K) (𝓞 L) c) = c ^ Module.finrank K L := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [ClassGroup.extendedHom_mk0, classGroupNorm_mk0, ← map_pow]
  congr 1
  apply Subtype.ext
  change Ideal.relNorm (𝓞 K) (I.1.map (algebraMap (𝓞 K) (𝓞 L))) = I.1 ^ Module.finrank K L
  rw [Ideal.relNorm_algebraMap (𝓞 L) I.1, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]

private lemma ker_relClassGroupToCoker_pow_finrank (x : relativeClassGroup K L)
    (hx : (x : ClassGroup (𝓞 L)) ∈ (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range) :
    x ^ Module.finrank K L = 1 := by
  obtain ⟨c, hc⟩ := hx
  apply Subtype.ext
  simp only [Subgroup.coe_pow, OneMemClass.coe_one]
  rw [← hc, ← map_pow]
  have hc_pow : c ^ Module.finrank K L = 1 := by
    rw [← classGroupNorm_extendedHom K L c, hc]
    exact x.2
  rw [hc_pow, map_one]

private lemma pow_finrank_eq_rel_mul_ext (x : ClassGroup (𝓞 L)) :
    ∃ r : relativeClassGroup K L, ∃ c : ClassGroup (𝓞 K),
      x ^ Module.finrank K L =
        (r : ClassGroup (𝓞 L)) * ClassGroup.extendedHom (𝓞 K) (𝓞 L) c := by
  let c : ClassGroup (𝓞 K) := classGroupNorm K L x
  have hr : x ^ Module.finrank K L * (ClassGroup.extendedHom (𝓞 K) (𝓞 L) c)⁻¹ ∈
      relativeClassGroup K L := by
    change classGroupNorm K L (x ^ Module.finrank K L *
      (ClassGroup.extendedHom (𝓞 K) (𝓞 L) c)⁻¹) = 1
    rw [map_mul, map_pow, map_inv, classGroupNorm_extendedHom, mul_inv_cancel]
  exact ⟨⟨_, hr⟩, c, by simp⟩

private lemma relClassGroupToCokerPrimary_bijective {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (Module.finrank K L)) :
    Function.Bijective (relClassGroupToCokerPrimary K L p) := by
  have hd_pos : 0 < Module.finrank K L := Module.finrank_pos
  have hp_pos : 0 < p := hp.pos
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    apply Subtype.ext
    have hx_ker : relClassGroupToCoker K L x.1 = 1 := by
      simpa [relClassGroupToCokerPrimary] using congr_arg Subtype.val hx
    have hx_range : (x.1 : ClassGroup (𝓞 L)) ∈ (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range := by
      simpa [relClassGroupToCoker, QuotientGroup.eq_one_iff] using hx_ker
    have hx_d : x.1 ^ Module.finrank K L = 1 := ker_relClassGroupToCoker_pow_finrank K L x.1 hx_range
    obtain ⟨k, hk⟩ := x.2
    exact eq_one_of_pow_eq_one_of_coprime hd_pos (pow_pos hp_pos k) (hcop.pow_left k).symm hx_d hk
  · intro ybar
    obtain ⟨k, hk⟩ := ybar.2
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective ybar.1
    let h : ℕ := Fintype.card (ClassGroup (𝓞 L))
    have hh_pos : 0 < h := Fintype.card_pos
    let a : ℕ := h.factorization p
    let m : ℕ := h / p ^ a
    have hpm : p ^ a * m = h := Nat.ordProj_mul_ordCompl_eq_self h p
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
      rw [hm_eq, mul_zero] at hpm
      omega
    have hcop_mp : Nat.Coprime m (p ^ k) :=
      ((Nat.coprime_ordCompl hp hh_pos.ne').symm).pow_right k
    obtain ⟨u, t, hut⟩ := exists_mul_eq_one_add_mul hm_pos (pow_pos hp_pos k) hcop_mp
    let z : ClassGroup (𝓞 L) := y ^ (u * m)
    have hmk_z : QuotientGroup.mk (s := (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range) z = ybar.1 := by
      change QuotientGroup.mk (s := (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range) (y ^ (u * m)) = ybar.1
      rw [QuotientGroup.mk_pow, hy]
      exact pow_eq_self_of_mul_eq_one_add_mul hut hk
    have hz_pow : z ^ p ^ a = 1 := by
      change (y ^ (u * m)) ^ p ^ a = 1
      rw [← pow_mul, show u * m * p ^ a = h * u by rw [← hpm]; ring, pow_mul, pow_card_eq_one,
        one_pow]
    have hcop_da : Nat.Coprime (Module.finrank K L) (p ^ a) := (hcop.pow_left a).symm
    obtain ⟨v, s, hvs⟩ := exists_mul_eq_one_add_mul hd_pos (pow_pos hp_pos a) hcop_da
    let rval : ClassGroup (𝓞 L) :=
      z * (ClassGroup.extendedHom (𝓞 K) (𝓞 L) ((classGroupNorm K L z) ^ v))⁻¹
    have hNz_pow : (classGroupNorm K L z) ^ p ^ a = 1 := by
      rw [← map_pow, hz_pow, map_one]
    have hr_mem : rval ∈ relativeClassGroup K L := by
      change classGroupNorm K L rval = 1
      simp only [rval, map_mul, map_inv, classGroupNorm_extendedHom, ← pow_mul]
      rw [pow_eq_self_of_mul_eq_one_add_mul hvs hNz_pow, mul_inv_cancel]
    let r : relativeClassGroup K L := ⟨rval, hr_mem⟩
    have hr_pow : r ^ p ^ a = 1 := by
      apply Subtype.ext
      simp only [Subgroup.coe_pow, OneMemClass.coe_one, r, rval, mul_pow, inv_pow, ← map_pow,
        hz_pow, one_mul]
      rw [← pow_mul, mul_comm v (p ^ a), pow_mul, hz_pow, one_pow, map_one, map_one, inv_one]
    refine ⟨⟨r, ⟨a, hr_pow⟩⟩, Subtype.ext ?_⟩
    change QuotientGroup.mk rval = ybar.1
    simp only [rval, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk_z]
    have htriv : QuotientGroup.mk (s := (ClassGroup.extendedHom (𝓞 K) (𝓞 L)).range)
        (ClassGroup.extendedHom (𝓞 K) (𝓞 L) ((classGroupNorm K L z) ^ v)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨(classGroupNorm K L z) ^ v, rfl⟩
    rw [htriv, inv_one, mul_one]

private lemma primarySplitHom_bijective {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (Module.finrank K L)) :
    Function.Bijective (primarySplitHom K L p) := by
  have hd_pos : 0 < Module.finrank K L := Module.finrank_pos
  have hp_pos : 0 < p := hp.pos
  constructor
  · rw [injective_iff_map_eq_one]
    rintro ⟨c, r⟩ hcr
    have hval : ClassGroup.extendedHom (𝓞 K) (𝓞 L) c.1 * (r.1 : ClassGroup (𝓞 L)) = 1 := by
      simpa [primarySplitHom] using congr_arg Subtype.val hcr
    have hcd : c.1 ^ Module.finrank K L = 1 := by
      have hN := congr_arg (classGroupNorm K L) hval
      rw [map_mul, classGroupNorm_extendedHom, r.1.2, mul_one, map_one] at hN
      exact hN
    obtain ⟨k, hk⟩ := c.2
    have hc1 : c.1 = 1 :=
      eq_one_of_pow_eq_one_of_coprime hd_pos (pow_pos hp_pos k) (hcop.pow_left k).symm hcd hk
    have hr1 : (r.1 : ClassGroup (𝓞 L)) = 1 := by
      rw [hc1, map_one, one_mul] at hval
      exact hval
    ext
    · exact hc1
    · exact hr1
  · intro z
    obtain ⟨a, ha⟩ := z.2
    have hcop_da : Nat.Coprime (Module.finrank K L) (p ^ a) := (hcop.pow_left a).symm
    obtain ⟨v, s, hvs⟩ := exists_mul_eq_one_add_mul hd_pos (pow_pos hp_pos a) hcop_da
    have hNz_pow : (classGroupNorm K L z.1) ^ p ^ a = 1 := by
      rw [← map_pow, ha, map_one]
    let cval : ClassGroup (𝓞 K) := (classGroupNorm K L z.1) ^ v
    have hc_mem : cval ∈ CommGroup.primaryComponent (ClassGroup (𝓞 K)) p := by
      refine ⟨a, ?_⟩
      change ((classGroupNorm K L z.1) ^ v) ^ p ^ a = 1
      rw [← pow_mul, mul_comm v (p ^ a), pow_mul, hNz_pow, one_pow]
    let rval : ClassGroup (𝓞 L) := z.1 * (ClassGroup.extendedHom (𝓞 K) (𝓞 L) cval)⁻¹
    have hr_mem : rval ∈ relativeClassGroup K L := by
      change classGroupNorm K L rval = 1
      simp only [rval, cval, map_mul, map_inv, classGroupNorm_extendedHom, ← pow_mul]
      rw [pow_eq_self_of_mul_eq_one_add_mul hvs hNz_pow, mul_inv_cancel]
    have hr_prim : (⟨rval, hr_mem⟩ : relativeClassGroup K L) ∈
        CommGroup.primaryComponent (relativeClassGroup K L) p := by
      refine ⟨a, ?_⟩
      apply Subtype.ext
      simp only [Subgroup.coe_pow, OneMemClass.coe_one, rval, mul_pow, inv_pow, ha, one_mul,
        ← map_pow]
      have hc_pow : cval ^ p ^ a = 1 := by
        dsimp [cval]
        rw [← pow_mul, mul_comm v (p ^ a), pow_mul, hNz_pow, one_pow]
      rw [hc_pow, map_one, inv_one]
    refine ⟨(⟨cval, hc_mem⟩, ⟨⟨rval, hr_mem⟩, hr_prim⟩), Subtype.ext ?_⟩
    change ClassGroup.extendedHom (𝓞 K) (𝓞 L) cval * rval = z.1
    simp [rval]

end Part1ClassGroup

section Part2Cyclotomic

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma finrank_dvd_sub_one_of_isCyclotomicExtension {p : ℕ} (hp : p.Prime)
    (hcyc : IsCyclotomicExtension {p} K L) :
    Module.finrank K L ∣ p - 1 := by
  have : IsCyclotomicExtension {p} K L := hcyc
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have : IsGalois K L := IsCyclotomicExtension.isGalois {p} K L
  let hζ := IsCyclotomicExtension.zeta_spec p K L
  let f : (L ≃ₐ[K] L) →* (ZMod p)ˣ := hζ.autToPow K
  have hf_inj : Function.Injective f := hζ.autToPow_injective K
  have hcard_gal : Nat.card (L ≃ₐ[K] L) = Module.finrank K L :=
    IsGalois.card_aut_eq_finrank K L
  have hf_bij : Function.Bijective f.rangeRestrict :=
    ⟨fun a b hab => hf_inj (congr_arg Subtype.val hab), f.rangeRestrict_surjective⟩
  have hcard_range : Nat.card f.range = Module.finrank K L := by
    rw [← hcard_gal]
    exact (Nat.card_congr (Equiv.ofBijective f.rangeRestrict hf_bij)).symm
  have hdvd : Nat.card f.range ∣ Nat.card (ZMod p)ˣ := Subgroup.card_subgroup_dvd_card f.range
  rw [hcard_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp] at hdvd
  exact hdvd

private lemma coprime_finrank_of_isCyclotomicExtension {p : ℕ} (hp : p.Prime)
    (hcyc : IsCyclotomicExtension {p} K L) :
    Nat.Coprime p (Module.finrank K L) := by
  have hdvd := finrank_dvd_sub_one_of_isCyclotomicExtension K L hp hcyc
  have hcop_sub : Nat.Coprime p (p - 1) := by
    have h1 : Nat.Coprime (p - 1) (p - 1 + 1) :=
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p - 1))
    rw [Nat.sub_add_cancel hp.one_le] at h1
    exact h1.symm
  exact hcop_sub.coprime_dvd_right hdvd

end Part2Cyclotomic

section Part3Units

local instance instIntModQuot (G : Type*) [CommGroup G] (N : Subgroup G) :
    Module ℤ (Additive (G ⧸ N)) :=
  AddCommGroup.toIntModule _

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma unitNorm_unitExt (u : (𝓞 K)ˣ) :
    unitNorm K L (unitExt K L u) = u ^ Module.finrank K L := by
  apply Units.ext
  exact RingOfIntegers.norm_algebraMap K (u : 𝓞 K)

private lemma unitNorm_relPseudoUnitHom (u : (𝓞 L)ˣ) :
    unitNorm K L (relPseudoUnitHom K L u) = 1 := by
  simp only [relPseudoUnitHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_pow, map_inv,
    unitNorm_unitExt, mul_inv_cancel]

private lemma torsion_le_relativeUnits :
    NumberField.Units.torsion L ≤ relativeUnits K L := fun _ hu =>
  (unitNorm K L).isOfFinOrder hu

private lemma pseudoRelUnits_le_relativeUnits :
    pseudoRelUnits K L ≤ relativeUnits K L := by
  refine sup_le (torsion_le_relativeUnits K L) ?_
  rintro _ ⟨u, rfl⟩
  change unitNorm K L (relPseudoUnitHom K L u) ∈ NumberField.Units.torsion K
  rw [unitNorm_relPseudoUnitHom]
  exact one_mem _

private lemma mem_relativeUnits_iff_pow_mem_pseudoRelUnits (u : (𝓞 L)ˣ) :
    u ∈ relativeUnits K L ↔ u ^ Module.finrank K L ∈ pseudoRelUnits K L := by
  constructor
  · intro hu
    have h1 : unitExt K L (unitNorm K L u) ∈ NumberField.Units.torsion L :=
      (unitExt K L).isOfFinOrder hu
    have h2 : relPseudoUnitHom K L u ∈ (relPseudoUnitHom K L).range := ⟨u, rfl⟩
    have heq : u ^ Module.finrank K L =
        unitExt K L (unitNorm K L u) * relPseudoUnitHom K L u := by
      simp [relPseudoUnitHom]
    rw [heq]
    exact Subgroup.mul_mem_sup h1 h2
  · intro hpow
    rw [pseudoRelUnits, mem_sup_iff_exists_mul] at hpow
    obtain ⟨ζ, hζ, _, ⟨α, rfl⟩, heq⟩ := hpow
    have hN : (unitNorm K L u) ^ Module.finrank K L = unitNorm K L ζ := by
      rw [← map_pow, ← heq, map_mul, unitNorm_relPseudoUnitHom, mul_one]
    have hfinζ : IsOfFinOrder (unitNorm K L ζ) := (unitNorm K L).isOfFinOrder hζ
    obtain ⟨m, hm_pos, hm⟩ := hfinζ.exists_pow_eq_one
    have hd_pos : 0 < Module.finrank K L := Module.finrank_pos
    change IsOfFinOrder (unitNorm K L u)
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨Module.finrank K L * m, Nat.mul_pos hd_pos hm_pos, ?_⟩
    rw [pow_mul, hN, hm]

private lemma quotient_pseudoRelUnits_pow_finrank
    (q : relativeUnits K L ⧸ (pseudoRelUnits K L).subgroupOf (relativeUnits K L)) :
    q ^ Module.finrank K L = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  change (u.1 ^ Module.finrank K L) ∈ pseudoRelUnits K L
  exact (mem_relativeUnits_iff_pow_mem_pseudoRelUnits K L u.1).mp u.2

/-- Coordinates of a unit `u : (𝓞 F)ˣ` with respect to `NumberField.Units.basisModTorsion F`,
as a `ℤ`-linear map `Additive (𝓞 F)ˣ →ₗ[ℤ] (Fin (rank F) → ℤ)`. -/
private noncomputable def unitCoords (F : Type*) [Field F] [NumberField F] :
    Additive (𝓞 F)ˣ →ₗ[ℤ] (Fin (NumberField.Units.rank F) → ℤ) where
  toFun x := (NumberField.Units.basisModTorsion F).repr
    (Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F) (Additive.toMul x)))
  map_add' x y := by
    change ((NumberField.Units.basisModTorsion F).repr
      (Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F)
        (Additive.toMul x * Additive.toMul y))) : Fin _ → ℤ) =
      ((NumberField.Units.basisModTorsion F).repr
        (Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F)
          (Additive.toMul x))) : Fin _ → ℤ) +
      ((NumberField.Units.basisModTorsion F).repr
        (Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F)
          (Additive.toMul y))) : Fin _ → ℤ)
    rw [QuotientGroup.mk_mul, ofMul_mul, map_add, Finsupp.coe_add]
  map_smul' c x := by
    change ((NumberField.Units.basisModTorsion F).repr
      (Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F)
        ((Additive.toMul x) ^ c))) : Fin _ → ℤ) =
      c • ((NumberField.Units.basisModTorsion F).repr
        (Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F)
          (Additive.toMul x))) : Fin _ → ℤ)
    rw [QuotientGroup.mk_zpow, ofMul_zpow, map_smul, Finsupp.coe_smul]

/-- Building a unit from coordinate exponents using `NumberField.Units.fundSystem`. -/
private noncomputable def unitFromCoords (F : Type*) [Field F] [NumberField F] :
    (Fin (NumberField.Units.rank F) → ℤ) →ₗ[ℤ] Additive (𝓞 F)ˣ where
  toFun v := Additive.ofMul (∏ i, (NumberField.Units.fundSystem F i) ^ (v i))
  map_add' v w := by
    change Additive.ofMul (∏ i, (NumberField.Units.fundSystem F i) ^ (v i + w i)) =
      Additive.ofMul ((∏ i, (NumberField.Units.fundSystem F i) ^ (v i)) *
        (∏ i, (NumberField.Units.fundSystem F i) ^ (w i)))
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => zpow_add _ _ _
  map_smul' c v := by
    change Additive.ofMul (∏ i, (NumberField.Units.fundSystem F i) ^ (c * v i)) =
      Additive.ofMul ((∏ i, (NumberField.Units.fundSystem F i) ^ (v i)) ^ c)
    congr 1
    simp_rw [mul_comm c, zpow_mul]
    rw [Finset.prod_zpow]

private lemma unitCoords_unitFromCoords (F : Type*) [Field F] [NumberField F]
    (v : Fin (NumberField.Units.rank F) → ℤ) :
    unitCoords F (unitFromCoords F v) = v := by
  have h := NumberField.Units.fun_eq_repr F (x := ∏ i, (NumberField.Units.fundSystem F i) ^ (v i))
    (ζ := 1) (f := v) (one_mem _) (by simp)
  exact h.symm

private lemma unitCoords_eq_zero_iff (F : Type*) [Field F] [NumberField F] (u : (𝓞 F)ˣ) :
    unitCoords F (Additive.ofMul u) = 0 ↔ u ∈ NumberField.Units.torsion F := by
  constructor
  · intro h
    have hrepr : (NumberField.Units.basisModTorsion F).repr
        (Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F) u)) = 0 := by
      ext i
      exact congr_fun h i
    have hq : Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F) u) = 0 :=
      (NumberField.Units.basisModTorsion F).repr.injective (by rw [hrepr, map_zero])
    exact (QuotientGroup.eq_one_iff u).mp (Additive.ofMul.injective hq)
  · intro hu
    have hq : QuotientGroup.mk (s := NumberField.Units.torsion F) u = 1 :=
      (QuotientGroup.eq_one_iff u).mpr hu
    ext i
    change ((NumberField.Units.basisModTorsion F).repr
      (Additive.ofMul (QuotientGroup.mk (s := NumberField.Units.torsion F) u))) i = 0
    rw [hq]
    change ((NumberField.Units.basisModTorsion F).repr 0) i = 0
    simp

/-- The relative norm expressed directly as a `ℤ`-linear map between the free coordinate
lattices `(Fin (rank L) → ℤ) →ₗ[ℤ] (Fin (rank K) → ℤ)`. -/
private noncomputable def normCoordLin :
    (Fin (NumberField.Units.rank L) → ℤ) →ₗ[ℤ] (Fin (NumberField.Units.rank K) → ℤ) :=
  (unitCoords K).comp
    (((MonoidHom.toAdditive (unitNorm K L)).toIntLinearMap).comp (unitFromCoords L))

private lemma normCoordLin_unitCoords (u : (𝓞 L)ˣ) :
    normCoordLin K L (unitCoords L (Additive.ofMul u)) =
      unitCoords K (Additive.ofMul (unitNorm K L u)) := by
  obtain ⟨⟨⟨ζ, hζ⟩, v⟩, hu, _⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
  dsimp only at hu
  have hv : v = unitCoords L (Additive.ofMul u) :=
    NumberField.Units.fun_eq_repr L hζ hu
  rw [← hv]
  have hprod : Additive.ofMul u = Additive.ofMul ζ + unitFromCoords L v := by
    change Additive.ofMul u = Additive.ofMul (ζ * ∏ i, (NumberField.Units.fundSystem L i) ^ (v i))
    rw [hu]
  have hN : Additive.ofMul (unitNorm K L u) =
      Additive.ofMul (unitNorm K L ζ) +
        (MonoidHom.toAdditive (unitNorm K L)).toIntLinearMap (unitFromCoords L v) := by
    have h1 := congr_arg (MonoidHom.toAdditive (unitNorm K L)).toIntLinearMap hprod
    rw [map_add] at h1
    exact h1
  rw [hN, map_add]
  have hζ_zero : unitCoords K (Additive.ofMul (unitNorm K L ζ)) = 0 :=
    (unitCoords_eq_zero_iff K _).mpr ((unitNorm K L).isOfFinOrder hζ)
  rw [hζ_zero, zero_add]
  rfl

private lemma mem_relativeUnits_iff_unitCoords_mem_ker (u : (𝓞 L)ˣ) :
    u ∈ relativeUnits K L ↔ unitCoords L (Additive.ofMul u) ∈ LinearMap.ker (normCoordLin K L) := by
  rw [LinearMap.mem_ker, normCoordLin_unitCoords, unitCoords_eq_zero_iff]
  rfl

private lemma finrank_range_normCoordLin :
    Module.finrank ℤ (LinearMap.range (normCoordLin K L)) = NumberField.Units.rank K := by
  let B := Fin (NumberField.Units.rank K) → ℤ
  let R := LinearMap.range (normCoordLin K L)
  have hle : Module.finrank ℤ R ≤ Module.finrank ℤ B := Submodule.finrank_le R
  have hd_pos : 0 < Module.finrank K L := Module.finrank_pos
  have hd_ne : (Module.finrank K L : ℤ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hmem_range : ∀ b : B, (Module.finrank K L : ℤ) • b ∈ R := by
    intro b
    let x : (𝓞 K)ˣ := Additive.toMul (unitFromCoords K b)
    refine ⟨unitCoords L (Additive.ofMul (unitExt K L x)), ?_⟩
    rw [normCoordLin_unitCoords, unitNorm_unitExt]
    have hpow : Additive.ofMul (x ^ Module.finrank K L) =
        (Module.finrank K L : ℤ) • unitFromCoords K b := by
      change Additive.ofMul (x ^ Module.finrank K L) = Additive.ofMul (x ^ (Module.finrank K L : ℤ))
      rw [zpow_natCast]
    rw [hpow, map_smul, unitCoords_unitFromCoords]
  let smulD : B →ₗ[ℤ] R :=
    LinearMap.codRestrict R ((Module.finrank K L : ℤ) • LinearMap.id) hmem_range
  have hsmulD_inj : Function.Injective smulD := by
    intro x y hxy
    have h1 : (Module.finrank K L : ℤ) • x = (Module.finrank K L : ℤ) • y :=
      congr_arg Subtype.val hxy
    ext i
    have hi : (Module.finrank K L : ℤ) * x i = (Module.finrank K L : ℤ) * y i := congr_fun h1 i
    exact mul_left_cancel₀ hd_ne hi
  have hge : Module.finrank ℤ B ≤ Module.finrank ℤ R :=
    LinearMap.finrank_le_finrank_of_injective hsmulD_inj
  have heq : Module.finrank ℤ R = Module.finrank ℤ B := le_antisymm hle hge
  rw [heq, Module.finrank_pi, Fintype.card_fin]

private lemma finrank_ker_normCoordLin_add :
    NumberField.Units.rank K + Module.finrank ℤ (LinearMap.ker (normCoordLin K L)) =
      NumberField.Units.rank L := by
  let f := normCoordLin K L
  have : Module.Free ℤ (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  have : Module.Projective ℤ (LinearMap.range f) := Module.Projective.of_free
  have hsurj : Function.Surjective f.rangeRestrict := fun ⟨y, x, hx⟩ =>
    ⟨x, Subtype.ext hx⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id hsurj
  have hfs : ∀ y : LinearMap.range f, f.rangeRestrict (s y) = y := fun y =>
    LinearMap.congr_fun hs y
  let e : (Fin (NumberField.Units.rank L) → ℤ) ≃ₗ[ℤ] LinearMap.range f × LinearMap.ker f :=
    { toFun := fun x =>
        (f.rangeRestrict x, ⟨x - s (f.rangeRestrict x), by
          rw [LinearMap.mem_ker, map_sub]
          have h1 : f (s (f.rangeRestrict x)) = (f.rangeRestrict (s (f.rangeRestrict x)) : _) := rfl
          rw [h1, hfs]
          exact sub_self _⟩)
      invFun := fun p => s p.1 + p.2.1
      left_inv := fun x => by simp
      right_inv := fun ⟨y, ⟨z, hz⟩⟩ => by
        have hfr : f.rangeRestrict (s y + z) = y := by
          apply Subtype.ext
          change f (s y + z) = (y : _)
          rw [map_add, LinearMap.mem_ker.mp hz, add_zero]
          exact congr_arg Subtype.val (hfs y)
        ext1
        · exact hfr
        · apply Subtype.ext
          change s y + z - s (f.rangeRestrict (s y + z)) = z
          rw [hfr, add_sub_cancel_left]
      map_add' := fun x y => by
        ext1
        · exact map_add f.rangeRestrict x y
        · apply Subtype.ext
          change (x + y) - s (f.rangeRestrict (x + y)) =
            (x - s (f.rangeRestrict x)) + (y - s (f.rangeRestrict y))
          rw [map_add, map_add]
          abel
      map_smul' := fun c x => by
        ext1
        · exact map_smul f.rangeRestrict c x
        · apply Subtype.ext
          change (c • x) - s (f.rangeRestrict (c • x)) = c • (x - s (f.rangeRestrict x))
          rw [map_smul, map_smul, smul_sub] }
  have hfin := e.finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod,
    finrank_range_normCoordLin K L] at hfin
  exact hfin.symm

private lemma finrank_relativeUnits_add :
    NumberField.Units.rank K + Module.finrank ℤ (Additive (relativeUnits K L)) =
      NumberField.Units.rank L := by
  let proj : Additive (relativeUnits K L) →ₗ[ℤ] LinearMap.ker (normCoordLin K L) :=
    LinearMap.codRestrict (LinearMap.ker (normCoordLin K L))
      ((unitCoords L).comp (MonoidHom.toAdditive (relativeUnits K L).subtype).toIntLinearMap)
      (fun x => (mem_relativeUnits_iff_unitCoords_mem_ker K L (Additive.toMul x).1).mp
        (Additive.toMul x).2)
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨v, hv⟩
    let u : (𝓞 L)ˣ := Additive.toMul (unitFromCoords L v)
    have hu_coords : unitCoords L (Additive.ofMul u) = v := unitCoords_unitFromCoords L v
    have hu_rel : u ∈ relativeUnits K L :=
      (mem_relativeUnits_iff_unitCoords_mem_ker K L u).mpr (hu_coords.symm ▸ hv)
    exact ⟨Additive.ofMul ⟨u, hu_rel⟩, Subtype.ext hu_coords⟩
  have hproj_ker : LinearMap.ker proj =
      (AddCommGroup.torsion (Additive (relativeUnits K L))).toIntSubmodule := by
    ext x
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change unitCoords L (Additive.ofMul (Additive.toMul x).1) = 0 ↔
      IsOfFinAddOrder x
    rw [unitCoords_eq_zero_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    change IsOfFinOrder (Additive.toMul x).1 ↔ ∃ n, 0 < n ∧ (Additive.toMul x) ^ n = 1
    rw [isOfFinOrder_iff_pow_eq_one]
    constructor
    · rintro ⟨n, hn, h⟩
      exact ⟨n, hn, Subtype.ext (by simpa using h)⟩
    · rintro ⟨n, hn, h⟩
      exact ⟨n, hn, by simpa using congr_arg Subtype.val h⟩
  let e := proj.quotKerEquivOfSurjective hproj_surj
  have hfin_rel :
      Module.finrank ℤ (Additive (relativeUnits K L)) =
        Module.finrank ℤ (LinearMap.ker (normCoordLin K L)) := by
    rw [← e.finrank_eq, hproj_ker, finrank_quotient_torsion_eq]
  rw [hfin_rel]
  exact finrank_ker_normCoordLin_add K L

private lemma quotient_pseudoRelUnits_finite_and_card_dvd :
    Finite (relativeUnits K L ⧸ (pseudoRelUnits K L).subgroupOf (relativeUnits K L)) ∧
      Nat.card (relativeUnits K L ⧸ (pseudoRelUnits K L).subgroupOf (relativeUnits K L)) ∣
        Module.finrank K L ^ (NumberField.Units.rank L - NumberField.Units.rank K) := by
  let Q := relativeUnits K L ⧸ (pseudoRelUnits K L).subgroupOf (relativeUnits K L)
  let M := LinearMap.ker (normCoordLin K L)
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  have : Module.Finite ℤ M := inferInstance
  have hrankM : Module.finrank ℤ M = NumberField.Units.rank L - NumberField.Units.rank K := by
    have hsum : NumberField.Units.rank K + Module.finrank ℤ M = NumberField.Units.rank L :=
      finrank_ker_normCoordLin_add K L
    omega
  let b : Module.Basis (Fin (NumberField.Units.rank L - NumberField.Units.rank K)) ℤ M :=
    (Module.Free.chooseBasis ℤ M).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrankM, Fintype.card_fin]))
  let fromM : Multiplicative M →* relativeUnits K L :=
    { toFun := fun v =>
        ⟨Additive.toMul (unitFromCoords L (Multiplicative.toAdd v).1),
          (mem_relativeUnits_iff_unitCoords_mem_ker K L _).mpr (by
            change unitCoords L (unitFromCoords L (Multiplicative.toAdd v).1) ∈
              LinearMap.ker (normCoordLin K L)
            rw [unitCoords_unitFromCoords]
            exact (Multiplicative.toAdd v).2)⟩
      map_one' := Subtype.ext (by
        change Additive.toMul (unitFromCoords L 0) = 1
        rw [map_zero]
        rfl)
      map_mul' := fun v w => Subtype.ext (by
        change Additive.toMul (unitFromCoords L
          ((Multiplicative.toAdd v).1 + (Multiplicative.toAdd w).1)) =
          Additive.toMul (unitFromCoords L (Multiplicative.toAdd v).1) *
          Additive.toMul (unitFromCoords L (Multiplicative.toAdd w).1)
        rw [map_add]
        rfl) }
  let toQ : Multiplicative M →* Q := (QuotientGroup.mk' _).comp fromM
  have htoQ_surj : Function.Surjective toQ := by
    intro q
    obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨⟨⟨ζ, hζ⟩, v⟩, huv, _⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
    dsimp only at huv
    have hv_eq : v = unitCoords L (Additive.ofMul u) :=
      NumberField.Units.fun_eq_repr L hζ huv
    have hv_mem : v ∈ M := by
      rw [hv_eq]
      exact (mem_relativeUnits_iff_unitCoords_mem_ker K L u).mp hu
    refine ⟨Multiplicative.ofAdd ⟨v, hv_mem⟩, ?_⟩
    change QuotientGroup.mk (s := (pseudoRelUnits K L).subgroupOf (relativeUnits K L))
        (fromM (Multiplicative.ofAdd ⟨v, hv_mem⟩)) =
      QuotientGroup.mk (s := (pseudoRelUnits K L).subgroupOf (relativeUnits K L)) ⟨u, hu⟩
    rw [QuotientGroup.eq]
    change (fromM (Multiplicative.ofAdd ⟨v, hv_mem⟩)).1⁻¹ * u ∈ pseudoRelUnits K L
    have hprod_eq : (fromM (Multiplicative.ofAdd ⟨v, hv_mem⟩)).1 =
        ∏ i, (NumberField.Units.fundSystem L i) ^ (v i) := rfl
    rw [hprod_eq, huv, mul_comm ζ, inv_mul_cancel_left]
    exact le_sup_left (a := NumberField.Units.torsion L) (b := (relPseudoUnitHom K L).range) hζ
  let fromFinMul : Multiplicative (Fin (NumberField.Units.rank L - NumberField.Units.rank K) → ℤ) →*
      Multiplicative M :=
    AddMonoidHom.toMultiplicative b.equivFun.symm.toAddMonoidHom
  let qMul : Multiplicative (Fin (NumberField.Units.rank L - NumberField.Units.rank K) → ℤ) →* Q :=
    toQ.comp fromFinMul
  have hqMul_surj : Function.Surjective qMul :=
    htoQ_surj.comp b.equivFun.symm.surjective
  exact finite_and_card_dvd_of_surj_from_fin_int (Module.finrank_pos (R := K) (M := L))
    qMul hqMul_surj (quotient_pseudoRelUnits_pow_finrank K L)

end Part3Units

end MO50926Proof

theorem OMA.solution : type_of% @OMA.S_mo_50926.main := by
  intro K L _ _ _ _ _
  refine ⟨
    MO50926Proof.classGroupNorm_mk0 K L,
    MO50926Proof.classGroupNorm_extendedHom K L,
    MO50926Proof.ker_relClassGroupToCoker_pow_finrank K L,
    MO50926Proof.pow_finrank_eq_rel_mul_ext K L,
    fun p hp hcop =>
      ⟨MO50926Proof.relClassGroupToCokerPrimary_bijective K L hp hcop,
       MO50926Proof.primarySplitHom_bijective K L hp hcop⟩,
    fun p hp hcyc =>
      let hcop := MO50926Proof.coprime_finrank_of_isCyclotomicExtension K L hp hcyc
      ⟨MO50926Proof.finrank_dvd_sub_one_of_isCyclotomicExtension K L hp hcyc,
       hcop,
       MO50926Proof.relClassGroupToCokerPrimary_bijective K L hp hcop,
       MO50926Proof.primarySplitHom_bijective K L hp hcop⟩,
    MO50926Proof.unitNorm_relPseudoUnitHom K L,
    MO50926Proof.pseudoRelUnits_le_relativeUnits K L,
    MO50926Proof.mem_relativeUnits_iff_pow_mem_pseudoRelUnits K L,
    MO50926Proof.finrank_relativeUnits_add K L,
    MO50926Proof.quotient_pseudoRelUnits_pow_finrank K L,
    (MO50926Proof.quotient_pseudoRelUnits_finite_and_card_dvd K L).1,
    (MO50926Proof.quotient_pseudoRelUnits_finite_and_card_dvd K L).2⟩
