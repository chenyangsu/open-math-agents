import OMAStatements.S_mo_487672

/-!
Proof of MathOverflow 487672 (Computing determinants of endomorphisms of Drinfeld Modules).

We prove the complete resolution of MO 487672 for all primes `ℓ, r`:
- Section 1: Basic API for `frobPow`, `SkewPoly`, `drinfeldPhi`, `evalPhiT`, `evalLin`.
- Section 2: Finite field structure of `k`, `frobField`, `minpoly`, `Algebra.norm`,
  `Algebra.trace`, and Frobenius fixed-point descent.
- Section 3: Diagonal-shift determinant formula, generic cyclic matrix algebra, invariance of
  determinant and characteristic polynomial under Frobenius, and the identity
  `φ(m_α) = τ^(r * ℓ)` for `ℓ ≠ r`.
- Section 4: Exact structural description of `End(φ)` for both `ℓ ≠ r` and `ℓ = r`.
- Section 5: Uniqueness of rank-`r` representations for `ℓ ≠ r`.
- Section 6: Explicit determinant and characteristic polynomial formulas for the MO examples.
- Section 7: `p`-adic completion domain property and freeness `T_p(φ) ≅ Fq[T]_p^r` of the Tate
  module for every monic irreducible `p ≠ m_α`.
- Section 8: Determinant on `T_p(φ)` in the commutative case `ℓ = r` and final assembly.
-/

namespace Mo487672Proof

open OMA.S_mo_487672
open scoped Matrix

/-! ### Section 1: Basic API for `frobPow`, `SkewPoly`, `evalPhiT`, `drinfeldPhi`, `evalLin` -/

lemma frobPow_apply {Fq R : Type} [Field Fq] [Fintype Fq] [CommRing R] [Algebra Fq R]
    (n : ℕ) (x : R) :
    frobPow Fq R n x = x ^ (Fintype.card Fq ^ n) := by
  induction n with
  | zero => simp [frobPow]
  | succ n ih =>
    simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply, ih, ← pow_mul,
      ← pow_succ]

lemma frobPow_comp {Fq R : Type} [Field Fq] [Fintype Fq] [CommRing R] [Algebra Fq R]
    (m n : ℕ) (x : R) :
    frobPow Fq R m (frobPow Fq R n x) = frobPow Fq R (m + n) x := by
  rw [frobPow_apply, frobPow_apply, frobPow_apply, ← pow_mul, ← pow_add, add_comm]

lemma frobPow_comm {Fq R : Type} [Field Fq] [Fintype Fq] [CommRing R] [Algebra Fq R]
    (m n : ℕ) (x : R) :
    frobPow Fq R m (frobPow Fq R n x) = frobPow Fq R n (frobPow Fq R m x) := by
  rw [frobPow_comp, frobPow_comp, add_comm]

lemma frobPow_zero {Fq R : Type} [Field Fq] [Fintype Fq] [CommRing R] [Algebra Fq R] (x : R) :
    frobPow Fq R 0 x = x := rfl

lemma frobPow_iterate {Fq R : Type} [Field Fq] [Fintype Fq] [CommRing R] [Algebra Fq R]
    (m n : ℕ) (x : R) :
    (frobPow Fq R m)^[n] x = frobPow Fq R (n * m) x := by
  induction n with
  | zero => simp [frobPow]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, frobPow_comp, Nat.succ_mul, add_comm]

lemma frobPowHom_apply {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (r m : ℕ) (x : frobField Fq k r) :
    (frobPowHom (Fq := Fq) (k := k) r m x).1 = frobPow Fq k m x.1 := rfl

lemma frobPowHom_comp {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (r m n : ℕ) (x : frobField Fq k r) :
    frobPowHom (Fq := Fq) (k := k) r m (frobPowHom (Fq := Fq) (k := k) r n x) =
      frobPowHom (Fq := Fq) (k := k) r (m + n) x :=
  Subtype.ext (frobPow_comp m n x.1)

lemma frobPowHom_iterate {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (r m n : ℕ) (x : frobField Fq k r) :
    (frobPowHom (Fq := Fq) (k := k) r m)^[n] x = frobPowHom (Fq := Fq) (k := k) r (n * m) x := by
  induction n with
  | zero =>
    apply Subtype.ext
    simp [frobPowHom, frobPow]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, frobPowHom_comp, Nat.succ_mul, add_comm]

lemma frobPowHom_self {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (r : ℕ) (x : frobField Fq k r) :
    frobPowHom (Fq := Fq) (k := k) r r x = x :=
  Subtype.ext x.2

lemma frobPowHom_mod {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (r m : ℕ) (x : frobField Fq k r) :
    frobPowHom (Fq := Fq) (k := k) r (m % r) x = frobPowHom (Fq := Fq) (k := k) r m x := by
  have hmul : ∀ t : ℕ, frobPowHom (Fq := Fq) (k := k) r (t * r) x = x := by
    intro t
    induction t with
    | zero => exact Subtype.ext (by simp [frobPowHom, frobPow])
    | succ t ih =>
      rw [Nat.succ_mul, ← frobPowHom_comp, frobPowHom_self, ih]
  conv_rhs => rw [← Nat.mod_add_div m r, mul_comm r (m / r), ← frobPowHom_comp, hmul]

lemma frobPowHom_algebraMap {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (r m : ℕ) (c : Fq) :
    frobPowHom (Fq := Fq) (k := k) r m (algebraMap Fq (frobField Fq k r) c) =
      algebraMap Fq (frobField Fq k r) c :=
  Subtype.ext (AlgHom.commutes (frobPow Fq k m) c)

lemma skewPoly_ext {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {f g : SkewPoly Fq k} (h : f.toFinsupp = g.toFinsupp) : f = g := by
  cases f; cases g; cases h; rfl

lemma skewPoly_ext_iff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {f g : SkewPoly Fq k} : f = g ↔ ∀ n : ℕ, f.toFinsupp n = g.toFinsupp n :=
  ⟨fun h n => congrArg (fun x => x.toFinsupp n) h, fun h => skewPoly_ext (Finsupp.ext h)⟩

lemma skewPoly_toFinsupp_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    (0 : SkewPoly Fq k).toFinsupp = 0 := rfl

lemma skewPoly_toFinsupp_one {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    (1 : SkewPoly Fq k).toFinsupp = Finsupp.single 0 1 := rfl

lemma skewPoly_toFinsupp_add {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f g : SkewPoly Fq k) : (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl

lemma skewPoly_toFinsupp_neg {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f : SkewPoly Fq k) : (-f).toFinsupp = -f.toFinsupp := rfl

lemma skewPoly_toFinsupp_sub {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f g : SkewPoly Fq k) : (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl

lemma skewPoly_toFinsupp_C {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (a : k) : (SkewPoly.C Fq a).toFinsupp = Finsupp.single 0 a := rfl

lemma skewPoly_toFinsupp_tau {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    (SkewPoly.tau Fq k).toFinsupp = Finsupp.single 1 1 := rfl

lemma skewPoly_toFinsupp_mul {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f g : SkewPoly Fq k) :
    (f * g).toFinsupp =
      f.toFinsupp.sum fun i a =>
        g.toFinsupp.sum fun j b =>
          Finsupp.single (i + j) (a * frobPow Fq k i b) := rfl

lemma skewPoly_toFinsupp_finset_sum {Fq k : Type} {ι : Type*} [Field Fq] [Fintype Fq] [Field k]
    [Algebra Fq k] (s : Finset ι) (f : ι → SkewPoly Fq k) (n : ℕ) :
    (∑ i ∈ s, f i).toFinsupp n = ∑ i ∈ s, (f i).toFinsupp n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [skewPoly_toFinsupp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, skewPoly_toFinsupp_add, Finsupp.add_apply, ih]

lemma skewPoly_mul_coeff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f g : SkewPoly Fq k) (n : ℕ) :
    (f * g).toFinsupp n =
      ∑ i ∈ Finset.range (n + 1), f.toFinsupp i * frobPow Fq k i (g.toFinsupp (n - i)) := by
  classical
  rw [skewPoly_toFinsupp_mul, Finsupp.sum_apply]
  simp_rw [Finsupp.sum_apply, Finsupp.single_apply]
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := Finset.range (n + 1))) _
      (fun _ _ => by simp)]
  have hinner : ∀ i ∈ f.toFinsupp.support ∪ Finset.range (n + 1),
      (g.toFinsupp.sum fun j b => if i + j = n then f.toFinsupp i * frobPow Fq k i b else 0) =
      if i ≤ n then f.toFinsupp i * frobPow Fq k i (g.toFinsupp (n - i)) else 0 := by
    intro i _
    by_cases hi : i ≤ n
    · rw [if_pos hi]
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := {n - i})) _
          (fun _ _ => by simp)]
      rw [Finset.sum_eq_single (n - i)]
      · simp [Nat.add_sub_of_le hi]
      · intro j _ hne
        have : i + j ≠ n := by omega
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) hnot
    · rw [if_neg hi]
      unfold Finsupp.sum
      refine Finset.sum_eq_zero fun j _ => ?_
      have : i + j ≠ n := by omega
      simp [this]
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := f.toFinsupp.support))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [this]
  · intro i _ hnot
    have : ¬ i ≤ n := by
      simp only [Finset.mem_range] at hnot
      omega
    simp [this]

lemma skewPoly_toFinsupp_tau_pow {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (m : ℕ) : ((SkewPoly.tau Fq k) ^ m).toFinsupp = Finsupp.single m 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, skewPoly_toFinsupp_mul, ih, skewPoly_toFinsupp_tau]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp

lemma skewPoly_C_mul_coeff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (a : k) (f : SkewPoly Fq k) (n : ℕ) :
    (SkewPoly.C Fq a * f).toFinsupp n = a * f.toFinsupp n := by
  rw [skewPoly_mul_coeff]
  rw [Finset.sum_eq_single 0]
  · simp [skewPoly_toFinsupp_C, frobPow]
  · intro i _ hi
    simp [skewPoly_toFinsupp_C, Finsupp.single_apply, Ne.symm hi]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

lemma skewPoly_mul_C_coeff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f : SkewPoly Fq k) (a : k) (n : ℕ) :
    (f * SkewPoly.C Fq a).toFinsupp n = f.toFinsupp n * frobPow Fq k n a := by
  rw [skewPoly_mul_coeff]
  rw [Finset.sum_eq_single n]
  · simp [skewPoly_toFinsupp_C]
  · intro i hi hne
    have hlt : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hsub : 0 ≠ n - i := by omega
    simp [skewPoly_toFinsupp_C, Finsupp.single_apply, hsub]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

lemma skewPoly_mul_tau_pow_coeff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f : SkewPoly Fq k) (m n : ℕ) :
    (f * (SkewPoly.tau Fq k) ^ m).toFinsupp n = if m ≤ n then f.toFinsupp (n - m) else 0 := by
  rw [skewPoly_mul_coeff]
  by_cases hmn : m ≤ n
  · rw [if_pos hmn]
    rw [Finset.sum_eq_single (n - m)]
    · have : n - (n - m) = m := by omega
      simp [skewPoly_toFinsupp_tau_pow, this]
    · intro i hi hne
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne' : m ≠ n - i := by omega
      simp [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, hne']
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hmn]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne' : m ≠ n - i := by omega
    simp [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, hne']

lemma skewPoly_tau_pow_mul_coeff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (m : ℕ) (f : SkewPoly Fq k) (n : ℕ) :
    ((SkewPoly.tau Fq k) ^ m * f).toFinsupp n =
      if m ≤ n then frobPow Fq k m (f.toFinsupp (n - m)) else 0 := by
  rw [skewPoly_mul_coeff]
  by_cases hmn : m ≤ n
  · rw [if_pos hmn]
    rw [Finset.sum_eq_single m]
    · simp [skewPoly_toFinsupp_tau_pow]
    · intro i _ hne
      simp [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, hne.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hmn]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : m ≠ i := by omega
    simp [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, hne]

lemma skewPoly_C_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    SkewPoly.C Fq (0 : k) = 0 := skewPoly_ext (by simp [skewPoly_toFinsupp_C, skewPoly_toFinsupp_zero])

lemma skewPoly_C_one {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    SkewPoly.C Fq (1 : k) = 1 := rfl

lemma skewPoly_C_add {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] (a b : k) :
    SkewPoly.C Fq (a + b) = SkewPoly.C Fq a + SkewPoly.C Fq b :=
  skewPoly_ext (by simp [skewPoly_toFinsupp_C, skewPoly_toFinsupp_add, Finsupp.single_add])

lemma skewPoly_C_sub {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] (a b : k) :
    SkewPoly.C Fq (a - b) = SkewPoly.C Fq a - SkewPoly.C Fq b :=
  skewPoly_ext (by simp [skewPoly_toFinsupp_C, skewPoly_toFinsupp_sub, Finsupp.single_sub])

lemma skewPoly_C_mul {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] (a b : k) :
    SkewPoly.C Fq (a * b) = SkewPoly.C Fq a * SkewPoly.C Fq b := by
  rw [skewPoly_ext_iff]
  intro n
  rw [skewPoly_C_mul_coeff, skewPoly_toFinsupp_C, skewPoly_toFinsupp_C]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [Finsupp.single_apply, Ne.symm hn]

lemma skewPoly_C_pow {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] (a : k) (n : ℕ) :
    SkewPoly.C Fq (a ^ n) = (SkewPoly.C Fq a) ^ n := by
  induction n with
  | zero => simp [skewPoly_C_one]
  | succ n ih => rw [pow_succ, pow_succ, skewPoly_C_mul, ih]

lemma skewPoly_tau_pow_mul_C {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (m : ℕ) (a : k) :
    (SkewPoly.tau Fq k) ^ m * SkewPoly.C Fq a =
      SkewPoly.C Fq (frobPow Fq k m a) * (SkewPoly.tau Fq k) ^ m := by
  rw [skewPoly_ext_iff]
  intro n
  rw [skewPoly_tau_pow_mul_coeff, skewPoly_C_mul_coeff, skewPoly_toFinsupp_C,
    skewPoly_toFinsupp_tau_pow]
  by_cases hmn : n = m
  · subst hmn; simp
  · by_cases hle : m ≤ n
    · have hne : 0 ≠ n - m := by omega
      simp [hle, Finsupp.single_apply, hne, Ne.symm hmn]
    · simp [hle, Finsupp.single_apply, Ne.symm hmn]

lemma skewPoly_C_mul_tau_pow_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (a : k) (m : ℕ) :
    (SkewPoly.C Fq a * (SkewPoly.tau Fq k) ^ m).toFinsupp = Finsupp.single m a := by
  ext n
  rw [skewPoly_C_mul_coeff, skewPoly_toFinsupp_tau_pow]
  by_cases h : m = n
  · subst h; simp
  · simp [Finsupp.single_apply, h]

lemma skewPoly_algebraMap_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (c : Fq) :
    algebraMap Fq (SkewPoly Fq k) c = SkewPoly.C Fq (algebraMap Fq k c) := rfl

lemma mem_endPhi_iff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {α : k} {r : ℕ} {u : SkewPoly Fq k} :
    u ∈ EndPhi Fq k α r ↔ u * phiT (Fq := Fq) α r = phiT (Fq := Fq) α r * u := by
  constructor
  · intro hu
    exact (hu (phiT (Fq := Fq) α r) (Set.mem_singleton _)).symm
  · intro hu x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hu.symm

lemma mem_endPhi_coeff_iff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {α : k} {r : ℕ} {u : SkewPoly Fq k} :
    u ∈ EndPhi Fq k α r ↔
      ∀ n : ℕ, u.toFinsupp n * (frobPow Fq k n α - α) =
        if r ≤ n then frobPow Fq k r (u.toFinsupp (n - r)) - u.toFinsupp (n - r) else 0 := by
  rw [mem_endPhi_iff, skewPoly_ext_iff]
  refine forall_congr' fun n => ?_
  simp only [phiT, mul_add, add_mul, skewPoly_toFinsupp_add, Finsupp.add_apply,
    skewPoly_mul_C_coeff, skewPoly_C_mul_coeff, skewPoly_mul_tau_pow_coeff,
    skewPoly_tau_pow_mul_coeff]
  by_cases h : r ≤ n
  · simp only [h, ↓reduceIte]
    constructor <;> intro eq <;> linear_combination eq
  · simp only [h, ↓reduceIte, add_zero]
    constructor <;> intro eq <;> linear_combination eq

lemma skewPoly_C_mem_endPhi {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {α : k} {r : ℕ} (c : frobField Fq k r) :
    SkewPoly.C Fq c.1 ∈ EndPhi Fq k α r := by
  rw [mem_endPhi_iff, phiT, mul_add, add_mul, ← skewPoly_C_mul, ← skewPoly_C_mul,
    mul_comm c.1 α, skewPoly_tau_pow_mul_C, c.2]

lemma skewPoly_tau_pow_mem_endPhi {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {α : k} {r m : ℕ} (hα : frobPow Fq k m α = α) :
    (SkewPoly.tau Fq k) ^ m ∈ EndPhi Fq k α r := by
  rw [mem_endPhi_iff, phiT, mul_add, add_mul, skewPoly_tau_pow_mul_C, hα, ← pow_add, ← pow_add,
    add_comm m r]

lemma phiT_mem_endPhi {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {α : k} {r : ℕ} : phiT (Fq := Fq) α r ∈ EndPhi Fq k α r :=
  mem_endPhi_iff.mpr rfl

/-- The `τ`-degree of a skew polynomial (`0` for `0`). -/
noncomputable def skewDeg {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f : SkewPoly Fq k) : ℕ :=
  f.toFinsupp.support.sup id

lemma toFinsupp_eq_zero_of_gt_skewDeg {Fq k : Type} [Field Fq] [Fintype Fq] [Field k]
    [Algebra Fq k] {f : SkewPoly Fq k} {n : ℕ} (h : skewDeg f < n) :
    f.toFinsupp n = 0 := by
  by_contra hne
  have hmem : n ∈ f.toFinsupp.support := Finsupp.mem_support_iff.mpr hne
  have hle : n ≤ skewDeg f := Finset.le_sup (f := id) hmem
  omega

lemma toFinsupp_skewDeg_ne_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {f : SkewPoly Fq k} (hf : f ≠ 0) :
    f.toFinsupp (skewDeg f) ≠ 0 := by
  have hne : f.toFinsupp.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    exact hf (skewPoly_ext h0)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.toFinsupp.support hne id
  rw [skewDeg, hmax]
  exact Finsupp.mem_support_iff.mp hm

lemma skewDeg_le_iff {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {f : SkewPoly Fq k} {d : ℕ} :
    skewDeg f ≤ d ↔ ∀ n : ℕ, d < n → f.toFinsupp n = 0 := by
  constructor
  · intro h n hn
    exact toFinsupp_eq_zero_of_gt_skewDeg (lt_of_le_of_lt h hn)
  · intro h
    refine Finset.sup_le fun n hn => ?_
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hn) (h n (Nat.lt_of_not_ge hlt))

lemma skewDeg_eq_of_leading {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {f : SkewPoly Fq k} {d : ℕ} (hnd : f.toFinsupp d ≠ 0)
    (hgt : ∀ n : ℕ, d < n → f.toFinsupp n = 0) :
    skewDeg f = d :=
  le_antisymm (skewDeg_le_iff.mpr hgt) (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hnd))

lemma skewDeg_mul_and_lead {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {f g : SkewPoly Fq k} (hf : f ≠ 0) (hg : g ≠ 0) :
    skewDeg (f * g) = skewDeg f + skewDeg g ∧
    (f * g).toFinsupp (skewDeg f + skewDeg g) =
      f.toFinsupp (skewDeg f) * frobPow Fq k (skewDeg f) (g.toFinsupp (skewDeg g)) := by
  have hlead : (f * g).toFinsupp (skewDeg f + skewDeg g) =
      f.toFinsupp (skewDeg f) * frobPow Fq k (skewDeg f) (g.toFinsupp (skewDeg g)) := by
    rw [skewPoly_mul_coeff]
    rw [Finset.sum_eq_single (skewDeg f)]
    · simp
    · intro i hi hne
      have hle : i ≤ skewDeg f + skewDeg g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hlt : skewDeg f < i
      · rw [toFinsupp_eq_zero_of_gt_skewDeg hlt, zero_mul]
      · have hgt : skewDeg g < skewDeg f + skewDeg g - i := by omega
        rw [toFinsupp_eq_zero_of_gt_skewDeg hgt, map_zero, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hne : (f * g).toFinsupp (skewDeg f + skewDeg g) ≠ 0 := by
    rw [hlead]
    refine mul_ne_zero (toFinsupp_skewDeg_ne_zero hf) ?_
    rw [frobPow_apply]
    exact pow_ne_zero _ (toFinsupp_skewDeg_ne_zero hg)
  have hgt : ∀ n : ℕ, skewDeg f + skewDeg g < n → (f * g).toFinsupp n = 0 := by
    intro n hn
    rw [skewPoly_mul_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : skewDeg f < i
    · rw [toFinsupp_eq_zero_of_gt_skewDeg h1, zero_mul]
    · have h2 : skewDeg g < n - i := by omega
      rw [toFinsupp_eq_zero_of_gt_skewDeg h2, map_zero, mul_zero]
  exact ⟨skewDeg_eq_of_leading hne hgt, hlead⟩

lemma skewPoly_mul_ne_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {f g : SkewPoly Fq k} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  intro h0
  have h := skewDeg_mul_and_lead hf hg
  have hne : (f * g).toFinsupp (skewDeg f + skewDeg g) ≠ 0 := by
    rw [h.2]
    refine mul_ne_zero (toFinsupp_skewDeg_ne_zero hf) ?_
    rw [frobPow_apply]
    exact pow_ne_zero _ (toFinsupp_skewDeg_ne_zero hg)
  rw [h0, skewPoly_toFinsupp_zero] at hne
  exact hne rfl

lemma skewDeg_phiT_pow {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) {r : ℕ} (hr : 0 < r) (m : ℕ) :
    skewDeg ((phiT (Fq := Fq) α r) ^ m) = m * r ∧
    ((phiT (Fq := Fq) α r) ^ m).toFinsupp (m * r) = 1 := by
  have h1 : skewDeg (phiT (Fq := Fq) α r) = r ∧ (phiT (Fq := Fq) α r).toFinsupp r = 1 := by
    have hcoeff : ∀ n, (phiT (Fq := Fq) α r).toFinsupp n =
        Finsupp.single 0 α n + Finsupp.single r 1 n := fun n => by
      simp [phiT, skewPoly_toFinsupp_add, skewPoly_toFinsupp_C, skewPoly_toFinsupp_tau_pow]
    have htop : (phiT (Fq := Fq) α r).toFinsupp r = 1 := by
      rw [hcoeff, Finsupp.single_apply, if_neg (by omega), Finsupp.single_eq_same, zero_add]
    have hgt : ∀ n, r < n → (phiT (Fq := Fq) α r).toFinsupp n = 0 := fun n hn => by
      rw [hcoeff, Finsupp.single_apply, if_neg (by omega), Finsupp.single_apply, if_neg (by omega),
        add_zero]
    exact ⟨skewDeg_eq_of_leading (by rw [htop]; exact one_ne_zero) hgt, htop⟩
  induction m with
  | zero =>
    have h0 : skewDeg (1 : SkewPoly Fq k) = 0 :=
      skewDeg_eq_of_leading (by simp [skewPoly_toFinsupp_one]) (fun n hn => by
        simp [skewPoly_toFinsupp_one, Finsupp.single_apply, show 0 ≠ n by omega])
    simp [h0, skewPoly_toFinsupp_one]
  | succ m ih =>
    have hne_m : (phiT (Fq := Fq) α r) ^ m ≠ 0 := by
      intro h0
      have := ih.2
      rw [h0, skewPoly_toFinsupp_zero] at this
      exact zero_ne_one this
    have hne_1 : phiT (Fq := Fq) α r ≠ 0 := by
      intro h0
      have := h1.2
      rw [h0, skewPoly_toFinsupp_zero] at this
      exact zero_ne_one this
    rw [pow_succ]
    have hm := skewDeg_mul_and_lead hne_m hne_1
    rw [ih.1, h1.1, ih.2, h1.2, map_one, mul_one] at hm
    simpa [Nat.succ_mul] using hm

lemma evalPhiT_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) : evalPhiT (Fq := Fq) α r 0 = 0 := by
  simp [evalPhiT]

lemma evalPhiT_C {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (c : frobField Fq k r) :
    evalPhiT (Fq := Fq) α r (Polynomial.C c) = SkewPoly.C Fq c.1 := by
  unfold evalPhiT
  rw [Polynomial.sum_C_index (by simp [skewPoly_C_zero])]
  simp

lemma evalPhiT_monomial {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r d : ℕ) (c : frobField Fq k r) :
    evalPhiT (Fq := Fq) α r (Polynomial.monomial d c) =
      SkewPoly.C Fq c.1 * (phiT (Fq := Fq) α r) ^ d := by
  unfold evalPhiT
  rw [Polynomial.sum_monomial_index]
  simp [skewPoly_C_zero]

lemma evalPhiT_X {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) :
    evalPhiT (Fq := Fq) α r Polynomial.X = phiT (Fq := Fq) α r := by
  rw [← Polynomial.monomial_one_one_eq_X, evalPhiT_monomial]
  simp [skewPoly_C_one]

lemma evalPhiT_one {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) : evalPhiT (Fq := Fq) α r 1 = 1 := by
  rw [← Polynomial.C_1, evalPhiT_C]
  rfl

lemma evalPhiT_add {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (a b : Polynomial (frobField Fq k r)) :
    evalPhiT (Fq := Fq) α r (a + b) = evalPhiT (Fq := Fq) α r a + evalPhiT (Fq := Fq) α r b := by
  unfold evalPhiT
  exact Polynomial.sum_add_index a b _
    (fun _ => by rw [ZeroMemClass.coe_zero, skewPoly_C_zero, zero_mul])
    (fun _ c₁ c₂ => by
      have hadd : (c₁ + c₂).1 = c₁.1 + c₂.1 := rfl
      rw [hadd, skewPoly_C_add, add_mul])

lemma evalPhiT_sub {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (a b : Polynomial (frobField Fq k r)) :
    evalPhiT (Fq := Fq) α r (a - b) = evalPhiT (Fq := Fq) α r a - evalPhiT (Fq := Fq) α r b := by
  have h := evalPhiT_add α r (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma evalPhiT_mul {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (a b : Polynomial (frobField Fq k r)) :
    evalPhiT (Fq := Fq) α r (a * b) = evalPhiT (Fq := Fq) α r a * evalPhiT (Fq := Fq) α r b := by
  have hcomm : ∀ (c : frobField Fq k r) (d : ℕ),
      (phiT (Fq := Fq) α r) ^ d * SkewPoly.C Fq c.1 =
        SkewPoly.C Fq c.1 * (phiT (Fq := Fq) α r) ^ d := by
    intro c d
    have hc : phiT (Fq := Fq) α r * SkewPoly.C Fq c.1 = SkewPoly.C Fq c.1 * phiT (Fq := Fq) α r :=
      (mem_endPhi_iff.mp (skewPoly_C_mem_endPhi c)).symm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, mul_assoc, hc, ← mul_assoc, ih, mul_assoc]
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, evalPhiT_add, evalPhiT_add, hp, hq, add_mul]
  | monomial n c =>
    induction b using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, evalPhiT_add, evalPhiT_add, hp, hq, mul_add]
    | monomial m d =>
      rw [Polynomial.monomial_mul_monomial, evalPhiT_monomial, evalPhiT_monomial,
        evalPhiT_monomial, pow_add]
      calc
        SkewPoly.C Fq (c * d).1 * ((phiT (Fq := Fq) α r) ^ n * (phiT (Fq := Fq) α r) ^ m)
            = SkewPoly.C Fq c.1 * SkewPoly.C Fq d.1 *
                ((phiT (Fq := Fq) α r) ^ n * (phiT (Fq := Fq) α r) ^ m) := by
              rw [← skewPoly_C_mul]; rfl
        _ = SkewPoly.C Fq c.1 * (SkewPoly.C Fq d.1 * (phiT (Fq := Fq) α r) ^ n) *
              (phiT (Fq := Fq) α r) ^ m := by simp only [mul_assoc]
        _ = SkewPoly.C Fq c.1 * ((phiT (Fq := Fq) α r) ^ n * SkewPoly.C Fq d.1) *
              (phiT (Fq := Fq) α r) ^ m := by rw [hcomm]
        _ = (SkewPoly.C Fq c.1 * (phiT (Fq := Fq) α r) ^ n) *
              (SkewPoly.C Fq d.1 * (phiT (Fq := Fq) α r) ^ m) := by simp only [mul_assoc]

lemma evalPhiT_pow {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (a : Polynomial (frobField Fq k r)) (n : ℕ) :
    evalPhiT (Fq := Fq) α r (a ^ n) = (evalPhiT (Fq := Fq) α r a) ^ n := by
  induction n with
  | zero => simp [evalPhiT_one]
  | succ n ih => rw [pow_succ, pow_succ, evalPhiT_mul, ih]

lemma evalPhiT_mem_endPhi {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (a : Polynomial (frobField Fq k r)) :
    evalPhiT (Fq := Fq) α r a ∈ EndPhi Fq k α r := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [evalPhiT_add]
    exact (EndPhi Fq k α r).add_mem hp hq
  | monomial n c =>
    rw [evalPhiT_monomial]
    exact (EndPhi Fq k α r).mul_mem (skewPoly_C_mem_endPhi c)
      ((EndPhi Fq k α r).pow_mem phiT_mem_endPhi n)

lemma evalPhiT_map_eq_drinfeldPhi {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq) :
    evalPhiT (Fq := Fq) α r (p.map (algebraMap Fq (frobField Fq k r))) =
      drinfeldPhi (Fq := Fq) α r p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.map_add, evalPhiT_add, map_add, hf, hg]
  | monomial n c =>
    rw [Polynomial.map_monomial, evalPhiT_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow]
    dsimp only [drinfeldPhi]
    rw [Polynomial.aeval_C, Polynomial.aeval_X]
    rfl

lemma evalPhiT_skewDeg_and_lead {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) {r : ℕ} (hr : 0 < r) {a : Polynomial (frobField Fq k r)} (ha : a ≠ 0) :
    skewDeg (evalPhiT (Fq := Fq) α r a) = a.natDegree * r ∧
    (evalPhiT (Fq := Fq) α r a).toFinsupp (a.natDegree * r) = a.leadingCoeff.1 := by
  have hterm_le : ∀ d : ℕ, d < a.natDegree →
      skewDeg (SkewPoly.C Fq (a.coeff d).1 * (phiT (Fq := Fq) α r) ^ d) < a.natDegree * r := by
    intro d hd
    by_cases hc : a.coeff d = 0
    · have h0 : SkewPoly.C Fq (a.coeff d).1 * (phiT (Fq := Fq) α r) ^ d = 0 := by
        rw [hc]; change SkewPoly.C Fq (0 : k) * _ = 0; rw [skewPoly_C_zero, zero_mul]
      rw [h0, skewDeg, skewPoly_toFinsupp_zero, Finsupp.support_zero, Finset.sup_empty]
      exact Nat.mul_pos (Nat.pos_of_ne_zero (by omega)) hr
    · have hc_ne : SkewPoly.C Fq (a.coeff d).1 ≠ 0 := by
        intro h0
        have h1 := congrArg (fun x => x.toFinsupp 0) h0
        simp [skewPoly_toFinsupp_C, skewPoly_toFinsupp_zero] at h1
        exact hc h1
      have hp_ne : (phiT (Fq := Fq) α r) ^ d ≠ 0 := by
        intro h0
        have := (skewDeg_phiT_pow (Fq := Fq) α hr d).2
        rw [h0, skewPoly_toFinsupp_zero] at this
        exact zero_ne_one this
      have hm := (skewDeg_mul_and_lead hc_ne hp_ne).1
      have hcd : skewDeg (SkewPoly.C Fq (a.coeff d).1) = 0 :=
        skewDeg_eq_of_leading (f := SkewPoly.C Fq (a.coeff d).1) (by
          rw [skewPoly_toFinsupp_C, Finsupp.single_eq_same]
          exact fun h => hc (Subtype.ext h))
          (fun n hn => by
            rw [skewPoly_toFinsupp_C, Finsupp.single_apply, if_neg (by omega)])
      rw [hm, hcd, zero_add, (skewDeg_phiT_pow (Fq := Fq) α hr d).1]
      exact Nat.mul_lt_mul_of_pos_right hd hr
  have heval_sum : ∀ n : ℕ, (evalPhiT (Fq := Fq) α r a).toFinsupp n =
      ∑ d ∈ a.support, (SkewPoly.C Fq (a.coeff d).1 * (phiT (Fq := Fq) α r) ^ d).toFinsupp n := by
    intro n
    unfold evalPhiT Polynomial.sum
    exact skewPoly_toFinsupp_finset_sum _ _ n
  have htop_mem : a.natDegree ∈ a.support := Polynomial.mem_support_iff.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr ha)
  have hlead : (evalPhiT (Fq := Fq) α r a).toFinsupp (a.natDegree * r) = a.leadingCoeff.1 := by
    rw [heval_sum, Finset.sum_eq_single a.natDegree]
    · rw [skewPoly_C_mul_coeff, (skewDeg_phiT_pow α hr a.natDegree).2, mul_one]
      rfl
    · intro d hd hne
      have hlt : d < a.natDegree := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp d hd) hne
      exact toFinsupp_eq_zero_of_gt_skewDeg (hterm_le d hlt)
    · intro hnot; exact absurd htop_mem hnot
  have hlead_ne : (evalPhiT (Fq := Fq) α r a).toFinsupp (a.natDegree * r) ≠ 0 := by
    rw [hlead]
    intro h0
    exact Polynomial.leadingCoeff_ne_zero.mpr ha (Subtype.ext h0)
  have hgt : ∀ n : ℕ, a.natDegree * r < n → (evalPhiT (Fq := Fq) α r a).toFinsupp n = 0 := by
    intro n hn
    rw [heval_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hle : d ≤ a.natDegree := Polynomial.le_natDegree_of_mem_supp d hd
    rw [skewPoly_C_mul_coeff]
    have hgt' : skewDeg ((phiT (Fq := Fq) α r) ^ d) < n := by
      rw [(skewDeg_phiT_pow α hr d).1]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right r hle) hn
    rw [toFinsupp_eq_zero_of_gt_skewDeg hgt', mul_zero]
  exact ⟨skewDeg_eq_of_leading hlead_ne hgt, hlead⟩

lemma evalPhiT_ne_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) {r : ℕ} (hr : 0 < r) {a : Polynomial (frobField Fq k r)} (ha : a ≠ 0) :
    evalPhiT (Fq := Fq) α r a ≠ 0 := by
  intro h0
  have h := (evalPhiT_skewDeg_and_lead α hr ha).2
  rw [h0, skewPoly_toFinsupp_zero] at h
  exact Polynomial.leadingCoeff_ne_zero.mpr ha (Subtype.ext h.symm)

lemma skewPoly_coeff_zero_mul {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (f g : SkewPoly Fq k) :
    (f * g).toFinsupp 0 = f.toFinsupp 0 * g.toFinsupp 0 := by
  rw [skewPoly_mul_coeff]
  simp [frobPow]

lemma drinfeldPhi_coeff_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) {r : ℕ} (hr : 0 < r) (p : Polynomial Fq) :
    (drinfeldPhi (Fq := Fq) α r p).toFinsupp 0 = Polynomial.aeval α p := by
  have hphiT0 : (phiT (Fq := Fq) α r).toFinsupp 0 = α := by
    simp [phiT, skewPoly_toFinsupp_add, skewPoly_toFinsupp_C, skewPoly_toFinsupp_tau_pow,
      show r ≠ 0 by omega]
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, skewPoly_toFinsupp_add, Finsupp.add_apply, map_add, hf, hg]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    dsimp only [drinfeldPhi]
    rw [Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [skewPoly_coeff_zero_mul]
    have hpow0 : ∀ m : ℕ, ((phiT (Fq := Fq) α r) ^ m).toFinsupp 0 = α ^ m := by
      intro m
      induction m with
      | zero => simp [skewPoly_toFinsupp_one]
      | succ m ih => rw [pow_succ, pow_succ, skewPoly_coeff_zero_mul, ih, hphiT0]
    rw [hpow0]
    simp [skewPoly_algebraMap_eq, skewPoly_toFinsupp_C]

lemma evalPhiT_coeff_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) {r : ℕ} (hr : 0 < r) (a : Polynomial (frobField Fq k r)) :
    (evalPhiT (Fq := Fq) α r a).toFinsupp 0 =
      Polynomial.eval₂ (frobField Fq k r).val.toRingHom α a := by
  have hphiT0 : (phiT (Fq := Fq) α r).toFinsupp 0 = α := by
    simp [phiT, skewPoly_toFinsupp_add, skewPoly_toFinsupp_C, skewPoly_toFinsupp_tau_pow,
      show r ≠ 0 by omega]
  induction a using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [evalPhiT_add, skewPoly_toFinsupp_add, Finsupp.add_apply, Polynomial.eval₂_add, hf, hg]
  | monomial n c =>
    rw [evalPhiT_monomial, Polynomial.eval₂_monomial, skewPoly_C_mul_coeff]
    have hpow0 : ∀ m : ℕ, ((phiT (Fq := Fq) α r) ^ m).toFinsupp 0 = α ^ m := by
      intro m
      induction m with
      | zero => simp [skewPoly_toFinsupp_one]
      | succ m ih => rw [pow_succ, pow_succ, skewPoly_coeff_zero_mul, ih, hphiT0]
    rw [hpow0]
    rfl

/-! ### Section 2: Finite field structure of `k`, `frobField`, `minpoly`, `norm`, `trace`, descent -/

lemma card_frobField_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {d N : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    (hk : Fintype.card k = Fintype.card Fq ^ N) :
    Nat.card (frobField Fq k d) = Fintype.card Fq ^ d := by
  classical
  set q := Fintype.card Fq
  have hq1 : 1 < q := Fintype.one_lt_card
  have hq0 : 0 < q := Fintype.card_pos
  have hqd1 : 1 < q ^ d := Nat.one_lt_pow hd.ne' hq1
  have hNpos : 0 < N := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, pow_zero] at hk
    have := Fintype.one_lt_card (α := k); omega)
  have hqN1 : 1 < q ^ N := Nat.one_lt_pow hNpos.ne' hq1
  -- Show `X^(q^d) - X` divides `X^(q^N) - X` in `k[X]`
  have hdvd_poly : (Polynomial.X ^ (q ^ d) - Polynomial.X : Polynomial k) ∣
      (Polynomial.X ^ (q ^ N) - Polynomial.X : Polynomial k) := by
    rcases hdN with ⟨m, rfl⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hNpos)
    have hsub_dvd : q ^ d - 1 ∣ q ^ (d * m) - 1 := by
      rw [pow_mul]
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ d) 1 m
    rcases hsub_dvd with ⟨t, ht⟩
    have hX : (Polynomial.X ^ (q ^ d - 1) - 1 : Polynomial k) ∣
        (Polynomial.X ^ (q ^ (d * m) - 1) - 1 : Polynomial k) := by
      rw [ht, pow_mul]
      simpa only [one_pow] using sub_dvd_pow_sub_pow (Polynomial.X ^ (q ^ d - 1) : Polynomial k) 1 t
    rcases hX with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have h1 : (Polynomial.X : Polynomial k) ^ (q ^ (d * m)) - Polynomial.X =
        Polynomial.X * (Polynomial.X ^ (q ^ (d * m) - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q ^ (d * m))]
    have h2 : (Polynomial.X : Polynomial k) ^ (q ^ d) - Polynomial.X =
        Polynomial.X * (Polynomial.X ^ (q ^ d - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q ^ d)]
    rw [h1, h2, hg, mul_assoc]
  set f : Polynomial k := Polynomial.X ^ (q ^ d) - Polynomial.X
  set g : Polynomial k := Polynomial.X ^ (q ^ N) - Polynomial.X
  have hg_ne : g ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hqN1
  have hf_ne : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k hqd1
  have hf_deg : f.natDegree = q ^ d := FiniteField.X_pow_card_sub_X_natDegree_eq k hqd1
  have hg_roots : g.roots = Finset.univ.val := by
    have h := FiniteField.roots_X_pow_card_sub_X k
    rwa [hk] at h
  have hg_nodup : g.roots.Nodup := by
    rw [hg_roots]
    exact Finset.univ.nodup
  have hg_splits : g.Splits := by
    rw [Polynomial.splits_iff_card_roots, hg_roots, Finset.card_val, Finset.card_univ, hk,
      FiniteField.X_pow_card_sub_X_natDegree_eq k hqN1]
  have hf_splits : f.Splits := Polynomial.Splits.of_dvd hg_splits hg_ne hdvd_poly
  have hf_nodup : f.roots.Nodup :=
    Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hg_ne hdvd_poly) hg_nodup
  have hroots_card : f.roots.card = q ^ d := by
    rw [← hf_deg, ← Polynomial.splits_iff_card_roots.mp hf_splits]
  have hfinset : f.roots.toFinset.card = q ^ d := by
    rw [Multiset.toFinset_card_of_nodup hf_nodup, hroots_card]
  have hmem_iff : ∀ x : k, x ∈ frobField Fq k d ↔ x ∈ f.roots.toFinset := by
    intro x
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, f]
    change frobPow Fq k d x = x ↔ x ^ q ^ d = x
    rw [frobPow_apply]
  haveI : Fintype (frobField Fq k d) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← hfinset, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun x : frobField Fq k d =>
      (⟨x.1, (hmem_iff x.1).mp x.2⟩ : f.roots.toFinset)) ?_
  constructor
  · intro x y h
    dsimp only at h
    injection h with hval
    exact Subtype.ext hval
  · intro y
    exact ⟨⟨y.1, (hmem_iff y.1).mpr y.2⟩, rfl⟩

lemma finrank_frobField_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {d N : ℕ} (hd : 0 < d) (hdN : d ∣ N)
    (hk : Fintype.card k = Fintype.card Fq ^ N) :
    Module.finrank Fq (frobField Fq k d) = d := by
  haveI : Fintype (frobField Fq k d) := Fintype.ofFinite _
  have h1 : Nat.card (frobField Fq k d) = Fintype.card Fq ^ d := card_frobField_eq hd hdN hk
  have h2 : Nat.card (frobField Fq k d) = Fintype.card Fq ^ Module.finrank Fq (frobField Fq k d) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq) (V := frobField Fq k d)]
  exact Nat.pow_right_injective Fintype.one_lt_card (h2.symm.trans h1)

lemma mem_range_algebraMap_iff_frobPow_one {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Fintype k] [Algebra Fq k] (x : k) :
    frobPow Fq k 1 x = x ↔ ∃ c : Fq, algebraMap Fq k c = x := by
  classical
  constructor
  · intro hx
    set q := Fintype.card Fq
    set f : Polynomial k := Polynomial.X ^ q - Polynomial.X
    have hf_ne : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card
    have hf_deg : f.natDegree = q := FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card
    let img : Finset k := Finset.univ.image (algebraMap Fq k)
    have himg_card : img.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap Fq k).injective, Finset.card_univ]
    have himg_sub : img ⊆ f.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← map_pow, FiniteField.pow_card, sub_self]
    have hroots_le : f.roots.toFinset.card ≤ q := by
      calc
        f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' _
        _ = q := hf_deg
    have heq : img = f.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hx_mem : x ∈ f.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      rw [frobPow_apply, pow_one] at hx
      exact hx
    rw [← heq] at hx_mem
    rcases Finset.mem_image.mp hx_mem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩
    exact AlgHom.commutes (frobPow Fq k 1) c

lemma frobPow_eq_self_iff_dvd {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {d : ℕ} (hd : Nat.Prime d) {x : k}
    (hxd : frobPow Fq k d x = x) (hx_not : ∀ c : Fq, algebraMap Fq k c ≠ x) (n : ℕ) :
    frobPow Fq k n x = x ↔ d ∣ n := by
  constructor
  · intro hxn
    by_contra hndvd
    have hcop : Nat.Coprime d n := hd.coprime_iff_not_dvd.mpr hndvd
    have hbez : ∃ a b : ℕ, a * n = b * d + 1 := by
      haveI : Fact d.Prime := ⟨hd⟩
      have hn0 : (n : ZMod d) ≠ 0 := by
        intro h0
        exact hndvd ((ZMod.natCast_eq_zero_iff n d).mp h0)
      let u : ℕ := ((n : ZMod d)⁻¹).val
      have hu : ((u * n : ℕ) : ZMod d) = 1 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hn0]
      have hmod : (u * n) % d = 1 := by
        have h1 := congrArg ZMod.val hu
        rw [ZMod.val_natCast, ZMod.val_one] at h1
        exact h1
      refine ⟨u, (u * n) / d, ?_⟩
      have hdiv := Nat.div_add_mod (u * n) d
      rw [hmod, mul_comm d ((u * n) / d)] at hdiv
      omega
    rcases hbez with ⟨a, b, hab⟩
    have hpow_n : ∀ t : ℕ, frobPow Fq k (t * n) x = x := by
      intro t
      induction t with
      | zero => simp [frobPow]
      | succ t ih => rw [Nat.succ_mul, ← frobPow_comp, hxn, ih]
    have hpow_d : ∀ t : ℕ, frobPow Fq k (t * d) x = x := by
      intro t
      induction t with
      | zero => simp [frobPow]
      | succ t ih => rw [Nat.succ_mul, ← frobPow_comp, hxd, ih]
    have hx1 : frobPow Fq k 1 x = x := by
      have h := hpow_n a
      rw [hab, add_comm, ← frobPow_comp, hpow_d b] at h
      exact h
    rcases (mem_range_algebraMap_iff_frobPow_one x).mp hx1 with ⟨c, hc⟩
    exact hx_not c hc
  · rintro ⟨t, rfl⟩
    induction t with
    | zero => simp [frobPow]
    | succ t ih => rw [Nat.mul_succ, ← frobPow_comp, hxd, ih]

lemma frobPowHom_eq_self_imp_mem_range {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Fintype k] [Algebra Fq k] {r s : ℕ} (hr : Nat.Prime r) (hs : Nat.Coprime s r)
    {x : frobField Fq k r} (hx : frobPowHom (Fq := Fq) (k := k) r s x = x) :
    ∃ c : Fq, algebraMap Fq (frobField Fq k r) c = x := by
  by_contra hnot
  have hx_not : ∀ c : Fq, algebraMap Fq k c ≠ x.1 := fun c hc =>
    hnot ⟨c, Subtype.ext hc⟩
  have h1 : frobPow Fq k s x.1 = x.1 := congrArg Subtype.val hx
  have hdvd : r ∣ s := (frobPow_eq_self_iff_dvd hr x.2 hx_not s).mp h1
  have : r ∣ Nat.gcd s r := Nat.dvd_gcd hdvd dvd_rfl
  rw [hs.gcd_eq_one] at this
  exact hr.not_dvd_one this

lemma minpoly_natDegree_eq_prime {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {d N : ℕ} (hd : Nat.Prime d) (hdN : d ∣ N)
    (hk : Fintype.card k = Fintype.card Fq ^ N)
    {x : k} (hxd : frobPow Fq k d x = x) (hx_not : ∀ c : Fq, algebraMap Fq k c ≠ x) :
    (minpoly Fq x).natDegree = d := by
  haveI : Finite (frobField Fq k d) := Subtype.finite
  let x' : frobField Fq k d := ⟨x, hxd⟩
  have hmin_eq : minpoly Fq x = minpoly Fq x' :=
    minpoly.algHom_eq (frobField Fq k d).val (frobField Fq k d).val.injective x'
  rw [hmin_eq]
  have hdvd : (minpoly Fq x').natDegree ∣ Module.finrank Fq (frobField Fq k d) := by
    have hint : IsIntegral Fq x' := Algebra.IsIntegral.isIntegral x'
    have h1 := IntermediateField.adjoin.finrank hint
    have h3 : Module.finrank Fq (IntermediateField.adjoin Fq ({x'} : Set (frobField Fq k d))) ∣
        Module.finrank Fq (frobField Fq k d) :=
      ⟨Module.finrank (IntermediateField.adjoin Fq ({x'} : Set (frobField Fq k d))) (frobField Fq k d),
        (Module.finrank_mul_finrank Fq _ _).symm⟩
    rwa [h1] at h3
  rw [finrank_frobField_eq hd.pos hdN hk] at hdvd
  rcases (Nat.dvd_prime hd).mp hdvd with h1 | h2
  · exfalso
    have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := Fq) x')
    have hdeg1 : (minpoly Fq x').natDegree = 1 := h1
    have hlin : minpoly Fq x' = Polynomial.X + Polynomial.C ((minpoly Fq x').coeff 0) := by
      have heq := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le
      have hlc : (minpoly Fq x').coeff 1 = 1 := by
        rw [← hdeg1]; exact hmon.leadingCoeff
      rw [hlc, Polynomial.C_1, one_mul] at heq
      exact heq
    have haev := minpoly.aeval Fq x'
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haev
    have hx' : algebraMap Fq (frobField Fq k d) (-(minpoly Fq x').coeff 0) = x' := by
      rw [map_neg]
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; linear_combination -haev)
    exact hx_not (-(minpoly Fq x').coeff 0) (congrArg Subtype.val hx')
  · exact h2

lemma minpoly_map_eq_prod_frob {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {d N s : ℕ} (hd : Nat.Prime d) (hdN : d ∣ N) (hs : Nat.Coprime s d)
    (hk : Fintype.card k = Fintype.card Fq ^ N)
    {x : k} (hxd : frobPow Fq k d x = x) (hx_not : ∀ c : Fq, algebraMap Fq k c ≠ x) :
    (minpoly Fq x).map (algebraMap Fq k) =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (frobPow Fq k (i.1 * s) x)) := by
  set P : Polynomial k := (minpoly Fq x).map (algebraMap Fq k)
  set Q : Polynomial k := ∏ i : Fin d, (Polynomial.X - Polynomial.C (frobPow Fq k (i.1 * s) x))
  have hroot : ∀ i : Fin d, P.IsRoot (frobPow Fq k (i.1 * s) x) := by
    intro i
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have hcomp := Polynomial.aeval_algHom_apply (frobPow Fq k (i.1 * s)) x (minpoly Fq x)
    rw [hcomp, minpoly.aeval, map_zero]
  have hinj : Function.Injective (fun i : Fin d => frobPow Fq k (i.1 * s) x) := by
    intro i j hij
    wlog hle : j.1 ≤ i.1 generalizing i j
    · exact (this hij.symm (by omega)).symm
    have hdiff : frobPow Fq k ((i.1 - j.1) * s) x = x := by
      have h1 : frobPow Fq k (j.1 * s) (frobPow Fq k ((i.1 - j.1) * s) x) =
          frobPow Fq k (j.1 * s) x := by
        rw [frobPow_comp, ← Nat.add_mul, Nat.add_sub_of_le hle]
        exact hij
      exact (frobPow Fq k (j.1 * s)).toRingHom.injective h1
    have hdvd : d ∣ (i.1 - j.1) * s := (frobPow_eq_self_iff_dvd hd hxd hx_not _).mp hdiff
    have hdvd' : d ∣ i.1 - j.1 := hs.symm.dvd_of_dvd_mul_right hdvd
    have hlt : i.1 - j.1 < d := by omega
    have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' hlt
    exact Fin.ext (by omega)
  have hdvd_P : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      have hne : frobPow Fq k (i.1 * s) x ≠ frobPow Fq k (j.1 * s) x := fun h => hij (hinj h)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
    · intro i _
      exact Polynomial.dvd_iff_isRoot.mpr (hroot i)
  have hP_monic : P.Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := Fq) x)).map _
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hP_deg : P.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap Fq k).injective]
    exact minpoly_natDegree_eq_prime hd hdN hk hxd hx_not
  have hQ_deg : Q.natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  rcases hdvd_P with ⟨g, hg⟩
  have hg_ne : g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg; exact hP_monic.ne_zero hg
  have hg_deg : g.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hg
    rw [hP_deg, Polynomial.natDegree_mul hQ_monic.ne_zero hg_ne, hQ_deg] at this
    omega
  have hg_C : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
  have hg_lc : g.coeff 0 = 1 := by
    have := congrArg Polynomial.leadingCoeff hg
    rw [hP_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul,
      hg_C, Polynomial.leadingCoeff_C] at this
    exact this.symm
  rw [hg, hg_C, hg_lc, Polynomial.C_1, mul_one]

lemma algebraMap_norm_eq_prod_frobPowHom {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Fintype k] [Algebra Fq k] {r N s : ℕ} (hr : 0 < r) (hrN : r ∣ N)
    (hs : Nat.Coprime s r) (hk : Fintype.card k = Fintype.card Fq ^ N)
    (x : frobField Fq k r) :
    algebraMap Fq (frobField Fq k r) (Algebra.norm Fq x) =
      ∏ i : Fin r, frobPowHom (Fq := Fq) (k := k) r (i.1 * s) x := by
  haveI : Finite (frobField Fq k r) := Subtype.finite
  have hfin : Module.finrank Fq (frobField Fq k r) = r := finrank_frobField_eq hr hrN hk
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hfin, Finset.prod_range]
  have hpow : ∀ i : Fin r, x ^ (Nat.card Fq ^ i.1) = frobPowHom (Fq := Fq) (k := k) r i.1 x := by
    intro i
    apply Subtype.ext
    rw [Subalgebra.coe_pow, frobPowHom_apply, frobPow_apply, Nat.card_eq_fintype_card]
  simp_rw [hpow]
  have hmul_bij : Function.Bijective (fun i : Fin r => (⟨(i.1 * s) % r, Nat.mod_lt _ hr⟩ : Fin r)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i j hij
    have hmod : i.1 * s % r = j.1 * s % r := congrArg Fin.val hij
    wlog hle : j.1 ≤ i.1 generalizing i j
    · exact (this hij.symm hmod.symm (by omega)).symm
    have hdvd : r ∣ (i.1 - j.1) * s := by
      have h1 : (j.1 * s) ≡ (i.1 * s) [MOD r] := hmod.symm
      rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right s hle), ← Nat.sub_mul] at h1
      exact h1
    have hdvd' : r ∣ i.1 - j.1 := hs.symm.dvd_of_dvd_mul_right hdvd
    have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
    exact Fin.ext (by omega)
  let e : Fin r ≃ Fin r := Equiv.ofBijective _ hmul_bij
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact frobPowHom_mod r (i.1 * s) x

lemma algebraMap_trace_eq_sum_frobPowHom {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Fintype k] [Algebra Fq k] {r N s : ℕ} (hr : 0 < r) (hrN : r ∣ N)
    (hs : Nat.Coprime s r) (hk : Fintype.card k = Fintype.card Fq ^ N)
    (x : frobField Fq k r) :
    algebraMap Fq (frobField Fq k r) (Algebra.trace Fq (frobField Fq k r) x) =
      ∑ i : Fin r, frobPowHom (Fq := Fq) (k := k) r (i.1 * s) x := by
  haveI : Finite (frobField Fq k r) := Subtype.finite
  have hfin : Module.finrank Fq (frobField Fq k r) = r := finrank_frobField_eq hr hrN hk
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Finset.sum_range]
  have hpow : ∀ i : Fin r, x ^ (Nat.card Fq ^ i.1) = frobPowHom (Fq := Fq) (k := k) r i.1 x := by
    intro i
    apply Subtype.ext
    rw [Subalgebra.coe_pow, frobPowHom_apply, frobPow_apply, Nat.card_eq_fintype_card]
  simp_rw [hpow]
  have hmul_bij : Function.Bijective (fun i : Fin r => (⟨(i.1 * s) % r, Nat.mod_lt _ hr⟩ : Fin r)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i j hij
    have hmod : i.1 * s % r = j.1 * s % r := congrArg Fin.val hij
    wlog hle : j.1 ≤ i.1 generalizing i j
    · exact (this hij.symm hmod.symm (by omega)).symm
    have hdvd : r ∣ (i.1 - j.1) * s := by
      have h1 : (j.1 * s) ≡ (i.1 * s) [MOD r] := hmod.symm
      rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right s hle), ← Nat.sub_mul] at h1
      exact h1
    have hdvd' : r ∣ i.1 - j.1 := hs.symm.dvd_of_dvd_mul_right hdvd
    have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
    exact Fin.ext (by omega)
  let e : Fin r ≃ Fin r := Equiv.ofBijective _ hmul_bij
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact frobPowHom_mod r (i.1 * s) x

lemma exists_poly_map_eq_of_frobPowHom_eq {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Fintype k] [Algebra Fq k] {r s : ℕ} (hr : Nat.Prime r) (hs : Nat.Coprime s r)
    (f : Polynomial (frobField Fq k r))
    (hf : f.map (frobPowHom (Fq := Fq) (k := k) r s) = f) :
    ∃ D : Polynomial Fq, D.map (algebraMap Fq (frobField Fq k r)) = f := by
  classical
  have hcoeff : ∀ n : ℕ, ∃ c : Fq, algebraMap Fq (frobField Fq k r) c = f.coeff n := by
    intro n
    have hn : frobPowHom (Fq := Fq) (k := k) r s (f.coeff n) = f.coeff n := by
      have h := congrArg (fun p => p.coeff n) hf
      rwa [Polynomial.coeff_map] at h
    exact frobPowHom_eq_self_imp_mem_range hr hs hn
  choose c hc using hcoeff
  refine ⟨∑ n ∈ f.support, Polynomial.monomial n (c n), ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hmem : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp [hc]
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · rw [map_zero, Polynomial.notMem_support_iff.mp hmem]
    · intro b hb
      have hne : b ≠ n := fun h => hmem (h ▸ hb)
      simp [hne]

lemma exists_poly_poly_map_eq_of_frobPowHom_eq {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Fintype k] [Algebra Fq k] {r s : ℕ} (hr : Nat.Prime r) (hs : Nat.Coprime s r)
    (P : Polynomial (Polynomial (frobField Fq k r)))
    (hP : P.map (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r s)) = P) :
    ∃ Q : Polynomial (Polynomial Fq),
      Q.map (Polynomial.mapRingHom (algebraMap Fq (frobField Fq k r))) = P := by
  classical
  have hcoeff : ∀ n : ℕ, ∃ d : Polynomial Fq,
      d.map (algebraMap Fq (frobField Fq k r)) = P.coeff n := by
    intro n
    have hn : (P.coeff n).map (frobPowHom (Fq := Fq) (k := k) r s) = P.coeff n := by
      have h := congrArg (fun p => p.coeff n) hP
      simpa [Polynomial.coeff_map] using h
    exact exists_poly_map_eq_of_frobPowHom_eq hr hs (P.coeff n) hn
  choose d hd using hcoeff
  refine ⟨∑ n ∈ P.support, Polynomial.monomial n (d n), ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hmem : n ∈ P.support
  · rw [Finset.sum_eq_single n]
    · simp [hd]
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · rw [map_zero, Polynomial.notMem_support_iff.mp hmem]
    · intro b hb
      have hne : b ≠ n := fun h => hmem (h ▸ hb)
      simp [hne]

/-! ### Section 3: Diagonal-shift determinant, generic cyclic matrices, and `φ(m_α) = τ^(r * ℓ)` -/

/-- The `n × n` matrix with diagonal `d`, superdiagonal `s`, bottom-left entry `M`, and `0`
elsewhere. -/
def diagShiftGen {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → R) (s M : R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if i = j then d i
    else if j.1 = i.1 + 1 then s
    else if i.1 + 1 = n ∧ j.1 = 0 then M
    else 0

/-- The `n`-cycle `i ↦ (i + 1) mod n` on `Fin n`. -/
def cyclicShiftPerm {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + n - 1 = i.1 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.2]
    · have hi : i.1 + 1 = n := by omega
      rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv i := by
    ext
    change ((i.1 + n - 1) % n + 1) % n = i.1
    by_cases h : i.1 = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (show n - 1 < n by omega),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show i.1 - 1 < n by omega), show i.1 - 1 + 1 = i.1 by omega,
        Nat.mod_eq_of_lt i.2]

lemma cyclicShiftPerm_iterate {n : ℕ} (hn : 0 < n) (m : ℕ) (i : Fin n) :
    ((cyclicShiftPerm hn) ^ m) i = ⟨(i.1 + m) % n, Nat.mod_lt _ hn⟩ := by
  induction m with
  | zero =>
    ext; simp [Nat.mod_eq_of_lt i.2]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    ext
    change ((i.1 + m) % n + 1) % n = (i.1 + (m + 1)) % n
    rw [Nat.mod_add_mod, add_assoc]

lemma cyclicShiftPerm_sign {n : ℕ} (hn : 1 ≤ n) :
    (Equiv.Perm.sign (cyclicShiftPerm (Nat.pos_of_ne_zero (by omega) : 0 < n)) : ℤ) =
      (-1 : ℤ) ^ (n - 1) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by omega)
  by_cases hn1 : n = 1
  · subst hn1
    have : cyclicShiftPerm hpos = 1 := Equiv.ext fun i => Subsingleton.elim _ _
    simp [this]
  · have hn2 : 2 ≤ n := by omega
    have hcyc : (cyclicShiftPerm hpos).IsCycle := by
      refine ⟨⟨0, hpos⟩, ?_, ?_⟩
      · intro h
        have h1 := congrArg Fin.val h
        change (0 + 1) % n = 0 at h1
        rw [Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · intro y _
        refine ⟨(y.1 : ℤ), ?_⟩
        rw [zpow_natCast, cyclicShiftPerm_iterate]
        ext
        simp [Nat.mod_eq_of_lt y.2]
    have hsupp : (cyclicShiftPerm hpos).support = Finset.univ := by
      ext i
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      intro h
      have h1 := congrArg Fin.val h
      change (i.1 + 1) % n = i.1 at h1
      by_cases hi : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hi] at h1; omega
      · have : i.1 + 1 = n := by omega
        rw [this, Nat.mod_self] at h1; omega
    have hsign := hcyc.sign
    rw [hsupp, Finset.card_univ, Fintype.card_fin] at hsign
    rw [hsign]
    have h1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [h1]
    simp [pow_succ, Units.val_pow_eq_pow_val]

lemma det_diagShiftGen {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (d : Fin n → R) (s M : R) :
    (diagShiftGen d s M).det = (∏ i : Fin n, d i) + (-1 : R) ^ (n - 1) * s ^ (n - 1) * M := by
  have hpos : 0 < n := by omega
  let c : Equiv.Perm (Fin n) := cyclicShiftPerm hpos
  have hc_ne : c ≠ 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin n) => (σ ⟨0, hpos⟩).1) h
    change (0 + 1) % n = 0 at h0
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega
  have hentry : ∀ i j : Fin n, diagShiftGen d s M i j ≠ 0 → j = i ∨ j = c i := by
    intro i j hne
    unfold diagShiftGen at hne
    by_cases h1 : i = j
    · exact Or.inl h1.symm
    · rw [if_neg h1] at hne
      by_cases h2 : j.1 = i.1 + 1
      · right
        ext
        change j.1 = (i.1 + 1) % n
        rw [h2, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg h2] at hne
        by_cases h3 : i.1 + 1 = n ∧ j.1 = 0
        · right
          ext
          change j.1 = (i.1 + 1) % n
          rw [h3.1, h3.2, Nat.mod_self]
        · rw [if_neg h3] at hne
          exact absurd rfl hne
  have hperm_dichot : ∀ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, σ i = i ∨ σ i = c i) → σ = 1 ∨ σ = c := by
    intro σ hσ
    by_cases h1 : σ = 1
    · exact Or.inl h1
    · right
      have hex : ∃ i₀ : Fin n, σ i₀ ≠ i₀ := by
        by_contra hall
        push_neg at hall
        exact h1 (Equiv.ext hall)
      rcases hex with ⟨i₀, hi₀⟩
      have hstep : ∀ i : Fin n, σ i = c i → σ (c i) = c (c i) := by
        intro i hi
        rcases hσ (c i) with hfix | hshift
        · exfalso
          have hinj := σ.injective (hi.trans hfix.symm)
          have hval := congrArg Fin.val hinj
          change i.1 = (i.1 + 1) % n at hval
          by_cases hlt : i.1 + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · have : i.1 + 1 = n := by omega
            rw [this, Nat.mod_self] at hval; omega
        · exact hshift
      have hbase : σ i₀ = c i₀ := (hσ i₀).resolve_left hi₀
      have hiter : ∀ m : ℕ, σ ((c ^ m) i₀) = c ((c ^ m) i₀) := by
        intro m
        induction m with
        | zero => simpa using hbase
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep _ ih
      refine Equiv.ext fun i => ?_
      have hreach : (c ^ ((i.1 + n - i₀.1) % n)) i₀ = i := by
        rw [cyclicShiftPerm_iterate]
        ext
        dsimp only
        rw [Nat.add_mod_mod, show i₀.1 + (i.1 + n - i₀.1) = i.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      rw [← hreach]
      exact hiter ((i.1 + n - i₀.1) % n)
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  have hsum : ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin n, diagShiftGen d s M i (σ i) =
      ∑ σ ∈ ({1, c} : Finset (Equiv.Perm (Fin n))),
        ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin n, diagShiftGen d s M i (σ i) := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro σ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hnotall : ¬ ∀ i : Fin n, σ i = i ∨ σ i = c i := fun hall => by
      rcases hperm_dichot σ hall with rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2 rfl
    push_neg at hnotall
    rcases hnotall with ⟨i, hi1, hi2⟩
    have hzero : diagShiftGen d s M i (σ i) = 0 := by
      by_contra hne
      rcases hentry i (σ i) hne with h | h
      · exact hi1 h
      · exact hi2 h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  rw [hsum, Finset.sum_pair hc_ne.symm]
  have hterm1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) : ℤ) : R) *
      ∏ i : Fin n, diagShiftGen d s M i ((1 : Equiv.Perm (Fin n)) i) = ∏ i : Fin n, d i := by
    simp [diagShiftGen]
  have hterm_c : ∏ i : Fin n, diagShiftGen d s M i (c i) = s ^ (n - 1) * M := by
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ last)]
    have hlast : diagShiftGen d s M last (c last) = M := by
      have hclast : c last = ⟨0, hpos⟩ := by
        ext; change (n - 1 + 1) % n = 0; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
      rw [hclast]
      unfold diagShiftGen
      have hne1 : last ≠ ⟨0, hpos⟩ := fun h => by
        have := congrArg Fin.val h; dsimp [last] at this; omega
      have hne2 : (0 : ℕ) ≠ last.1 + 1 := by dsimp [last]; omega
      have h3 : last.1 + 1 = n ∧ (0 : ℕ) = 0 := ⟨by dsimp [last]; omega, rfl⟩
      rw [if_neg hne1, if_neg hne2, if_pos h3]
    have hrest : ∏ i ∈ Finset.univ.erase last, diagShiftGen d s M i (c i) = s ^ (n - 1) := by
      have hval : ∀ i ∈ Finset.univ.erase last, diagShiftGen d s M i (c i) = s := by
        intro i hi
        have hne : i ≠ last := Finset.ne_of_mem_erase hi
        have hlt : i.1 + 1 < n := by
          have : i.1 ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        have hci : (c i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
        unfold diagShiftGen
        have h1 : i ≠ c i := fun h => by
          have := congrArg Fin.val h; rw [hci] at this; omega
        rw [if_neg h1, if_pos hci]
      rw [Finset.prod_congr rfl hval, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hlast, hrest, mul_comm]
  rw [hterm1, hterm_c, cyclicShiftPerm_sign (by omega), Int.cast_pow, Int.cast_neg,
    Int.cast_one, mul_assoc]

lemma charpoly_diagShift {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (d : Fin n → R) (M : R) :
    (diagShiftGen d 1 M).charpoly =
      (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))) - Polynomial.C M := by
  rw [Matrix.charpoly]
  have hmat : Matrix.charmatrix (diagShiftGen d 1 M) =
      diagShiftGen (fun i : Fin n => Polynomial.X - Polynomial.C (d i)) (-1) (-Polynomial.C M) := by
    ext i j
    simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, diagShiftGen]
    by_cases h1 : i = j
    · subst h1; simp
    · simp only [h1, ↓reduceIte, zero_sub]
      split_ifs <;> simp
  rw [hmat, det_diagShiftGen hn]
  have hsign : (-1 : Polynomial R) ^ (n - 1) * (-1 : Polynomial R) ^ (n - 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hsign, one_mul, ← sub_eq_add_neg]

/-- Cyclic shift matrix `S` of size `n × n` with superdiagonal `1` and bottom-left entry `M`. -/
def shiftMat {K : Type*} [CommRing K] (n : ℕ) (M : K) : Matrix (Fin n) (Fin n) K :=
  diagShiftGen (fun _ : Fin n => (0 : K)) 1 M

/-- Generic `n × n` cyclic matrix over `K` with automorphism `σ` and wrap-around scalar `M`. -/
def genericCyclicMat {K : Type*} [CommRing K] (σ : K →+* K) (n : ℕ) (M : K)
    (a : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j =>
    if h : i.1 ≤ j.1 then
      σ^[i.1] (a ⟨j.1 - i.1, by omega⟩)
    else
      M * σ^[i.1] (a ⟨n + j.1 - i.1, by omega⟩)

lemma shiftMat_apply {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (M : K) (i j : Fin n) :
    shiftMat n M i j =
      if j.1 = i.1 + 1 then 1 else if i.1 + 1 = n ∧ j.1 = 0 then M else 0 := by
  unfold shiftMat diagShiftGen
  by_cases h1 : i = j
  · subst h1
    have h2 : ¬ i.1 = i.1 + 1 := by omega
    have h3 : ¬ (i.1 + 1 = n ∧ i.1 = 0) := by omega
    simp [h2, h3]
  · simp [h1]

lemma shiftMat_pow_apply {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (M : K) :
    ∀ (t : ℕ), t < n → ∀ i j : Fin n,
      ((shiftMat n M) ^ t) i j =
        if j.1 = i.1 + t then 1
        else if j.1 + n = i.1 + t then M
        else 0 := by
  intro t
  induction t with
  | zero =>
    intro _ i j
    simp only [pow_zero, Matrix.one_apply, add_zero]
    by_cases h : i = j
    · subst h; simp
    · have h1 : j.1 ≠ i.1 := fun heq => h (Fin.ext heq.symm)
      have h2 : j.1 + n ≠ i.1 := by omega
      simp [h, h1, h2]
  | succ t ih =>
    intro ht i j
    rw [pow_succ, Matrix.mul_apply]
    by_cases hj : j.1 = 0
    · rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
      · rw [ih (by omega), shiftMat_apply hn]
        have h1 : ¬ (0 : ℕ) = n - 1 + 1 := by omega
        have h2 : n - 1 + 1 = n ∧ (0 : ℕ) = 0 := ⟨by omega, rfl⟩
        rw [hj, if_neg h1, if_pos h2]
        by_cases hi : i.1 + (t + 1) = n
        · have hA : n - 1 = i.1 + t := by omega
          have hB : ¬ (0 : ℕ) = i.1 + (t + 1) := by omega
          have hC : 0 + n = i.1 + (t + 1) := by omega
          rw [if_pos hA, one_mul, if_neg hB, if_pos hC]
        · have hA : ¬ n - 1 = i.1 + t := by omega
          have hA2 : ¬ n - 1 + n = i.1 + t := by omega
          have hB : ¬ (0 : ℕ) = i.1 + (t + 1) := by omega
          have hC : ¬ 0 + n = i.1 + (t + 1) := by omega
          rw [if_neg hA, if_neg hA2, zero_mul, if_neg hB, if_neg hC]
      · intro m _ hne
        rw [shiftMat_apply hn]
        have hm : m.1 ≠ n - 1 := fun h => hne (Fin.ext h)
        have h1 : ¬ j.1 = m.1 + 1 := by omega
        have h2 : ¬ (m.1 + 1 = n ∧ j.1 = 0) := by omega
        rw [if_neg h1, if_neg h2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin n)]
      · rw [ih (by omega), shiftMat_apply hn]
        have h1 : j.1 = (j.1 - 1) + 1 := by omega
        rw [if_pos h1, mul_one]
        by_cases hA : j.1 = i.1 + (t + 1)
        · have hA' : j.1 - 1 = i.1 + t := by omega
          rw [if_pos hA', if_pos hA]
        · have hA' : ¬ j.1 - 1 = i.1 + t := by omega
          rw [if_neg hA', if_neg hA]
          by_cases hB : j.1 + n = i.1 + (t + 1)
          · have hB' : j.1 - 1 + n = i.1 + t := by omega
            rw [if_pos hB', if_pos hB]
          · have hB' : ¬ j.1 - 1 + n = i.1 + t := by omega
            rw [if_neg hB', if_neg hB]
      · intro m _ hne
        rw [shiftMat_apply hn]
        have hm : m.1 ≠ j.1 - 1 := fun h => hne (Fin.ext h)
        have h1 : ¬ j.1 = m.1 + 1 := by omega
        have h2 : ¬ (m.1 + 1 = n ∧ j.1 = 0) := by omega
        rw [if_neg h1, if_neg h2, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma shiftMat_pow_self {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (M : K) :
    (shiftMat n M) ^ n = M • (1 : Matrix (Fin n) (Fin n) K) := by
  have hpow_split : (shiftMat n M) ^ n = (shiftMat n M) ^ (n - 1) * shiftMat n M := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow_split]
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j.1 = 0
  · rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · rw [shiftMat_pow_apply hn M (n - 1) (by omega), shiftMat_apply hn]
      have h1 : ¬ j.1 = n - 1 + 1 := by omega
      have h2 : n - 1 + 1 = n ∧ j.1 = 0 := ⟨by omega, hj⟩
      rw [if_neg h1, if_pos h2]
      by_cases hi : i.1 = 0
      · have hij : i = j := Fin.ext (by omega)
        have hA : n - 1 = i.1 + (n - 1) := by omega
        rw [if_pos hA, one_mul, if_pos hij, mul_one]
      · have hij : i ≠ j := fun h => hi (by have := congrArg Fin.val h; omega)
        have hA : ¬ n - 1 = i.1 + (n - 1) := by omega
        have hB : ¬ n - 1 + n = i.1 + (n - 1) := by omega
        rw [if_neg hA, if_neg hB, zero_mul, if_neg hij, mul_zero]
    · intro m _ hne
      rw [shiftMat_apply hn]
      have hm : m.1 ≠ n - 1 := fun h => hne (Fin.ext h)
      have h1 : ¬ j.1 = m.1 + 1 := by omega
      have h2 : ¬ (m.1 + 1 = n ∧ j.1 = 0) := by omega
      rw [if_neg h1, if_neg h2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [Finset.sum_eq_single (⟨j.1 - 1, by omega⟩ : Fin n)]
    · rw [shiftMat_pow_apply hn M (n - 1) (by omega), shiftMat_apply hn]
      have h1 : j.1 = (j.1 - 1) + 1 := by omega
      rw [if_pos h1, mul_one]
      by_cases hij : i = j
      · subst hij
        have hA : ¬ i.1 - 1 = i.1 + (n - 1) := by omega
        have hB : i.1 - 1 + n = i.1 + (n - 1) := by omega
        rw [if_neg hA, if_pos hB, if_pos rfl, mul_one]
      · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        have hA : ¬ j.1 - 1 = i.1 + (n - 1) := by omega
        have hB : ¬ j.1 - 1 + n = i.1 + (n - 1) := by omega
        rw [if_neg hA, if_neg hB, if_neg hij, mul_zero]
    · intro m _ hne
      rw [shiftMat_apply hn]
      have hm : m.1 ≠ j.1 - 1 := fun h => hne (Fin.ext h)
      have h1 : ¬ j.1 = m.1 + 1 := by omega
      have h2 : ¬ (m.1 + 1 = n ∧ j.1 = 0) := by omega
      rw [if_neg h1, if_neg h2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma shiftMat_mul_diagonal {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n)
    (hσn : ∀ x : K, σ^[n] x = x) (M : K) (c : K) :
    shiftMat n M * Matrix.diagonal (fun i : Fin n => σ^[i.1] c) =
      Matrix.diagonal (fun i : Fin n => σ^[i.1] (σ c)) * shiftMat n M := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, shiftMat_apply hn]
  by_cases h1 : j.1 = i.1 + 1
  · rw [if_pos h1, one_mul, mul_one, h1, Function.iterate_succ_apply]
  · rw [if_neg h1]
    by_cases h2 : i.1 + 1 = n ∧ j.1 = 0
    · rw [if_pos h2, h2.2]
      have hiter : σ^[i.1] (σ c) = c := by
        rw [← Function.iterate_succ_apply, ← Nat.add_one, h2.1, hσn]
      rw [hiter, Function.iterate_zero_apply, mul_comm]
    · rw [if_neg h2, zero_mul, mul_zero]

lemma genericCyclicMat_eq_sum {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n)
    (M : K) (a : Fin n → K) :
    genericCyclicMat σ n M a =
      ∑ t : Fin n, Matrix.diagonal (fun i : Fin n => σ^[i.1] (a t)) * (shiftMat n M) ^ t.1 := by
  ext i j
  rw [Matrix.sum_apply]
  simp_rw [Matrix.diagonal_mul]
  unfold genericCyclicMat
  by_cases h : i.1 ≤ j.1
  · rw [dif_pos h]
    rw [Finset.sum_eq_single (⟨j.1 - i.1, by omega⟩ : Fin n)]
    · rw [shiftMat_pow_apply hn M (j.1 - i.1) (by omega)]
      have heq : j.1 = i.1 + (j.1 - i.1) := by omega
      rw [if_pos heq, mul_one]
    · intro t _ hne
      rw [shiftMat_pow_apply hn M t.1 t.2]
      have ht : t.1 ≠ j.1 - i.1 := fun eq => hne (Fin.ext eq)
      have h1 : ¬ j.1 = i.1 + t.1 := by omega
      have h2 : ¬ j.1 + n = i.1 + t.1 := by omega
      rw [if_neg h1, if_neg h2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg h]
    rw [Finset.sum_eq_single (⟨n + j.1 - i.1, by omega⟩ : Fin n)]
    · rw [shiftMat_pow_apply hn M (n + j.1 - i.1) (by omega)]
      have h1 : ¬ j.1 = i.1 + (n + j.1 - i.1) := by omega
      have h2 : j.1 + n = i.1 + (n + j.1 - i.1) := by omega
      rw [if_neg h1, if_pos h2, mul_comm]
    · intro t _ hne
      rw [shiftMat_pow_apply hn M t.1 t.2]
      have ht : t.1 ≠ n + j.1 - i.1 := fun eq => hne (Fin.ext eq)
      have h1 : ¬ j.1 = i.1 + t.1 := by omega
      have h2 : ¬ j.1 + n = i.1 + t.1 := by omega
      rw [if_neg h1, if_neg h2, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

lemma shiftMat_mul_genericCyclicMat {K : Type*} [CommRing K] (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n)
    (hσn : ∀ x : K, σ^[n] x = x) {M : K} (hM : σ M = M) (a : Fin n → K) :
    shiftMat n M * genericCyclicMat σ n M a =
      (genericCyclicMat σ n M a).map σ * shiftMat n M := by
  have hmap : (genericCyclicMat σ n M a).map σ = genericCyclicMat σ n M (fun t => σ (a t)) := by
    ext i j
    simp only [Matrix.map_apply, genericCyclicMat]
    split_ifs
    · rw [← Function.iterate_succ_apply' σ, Function.iterate_succ_apply σ]
    · rw [map_mul, hM, ← Function.iterate_succ_apply' σ, Function.iterate_succ_apply σ]
  rw [hmap, genericCyclicMat_eq_sum σ hn, genericCyclicMat_eq_sum σ hn,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, shiftMat_mul_diagonal σ hn hσn M (a t), mul_assoc, mul_assoc, ← pow_succ',
    pow_succ]

lemma det_shiftMat {K : Type*} [CommRing K] {n : ℕ} (hn : 2 ≤ n) (M : K) :
    (shiftMat n M).det = (-1 : K) ^ (n - 1) * M := by
  unfold shiftMat
  rw [det_diagShiftGen hn]
  have h0 : (∏ _i : Fin n, (0 : K)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) rfl
  simp [h0]

lemma genericCyclicMat_det_invariant {K : Type*} [CommRing K] [IsDomain K] (σ : K →+* K)
    {n : ℕ} (hn : 2 ≤ n) (hσn : ∀ x : K, σ^[n] x = x) {M : K} (hM0 : M ≠ 0) (hM : σ M = M)
    (a : Fin n → K) :
    σ (genericCyclicMat σ n M a).det = (genericCyclicMat σ n M a).det := by
  have hcomm := shiftMat_mul_genericCyclicMat σ hn hσn hM a
  have hdet := congrArg Matrix.det hcomm
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hmap : ((genericCyclicMat σ n M a).map σ).det = σ (genericCyclicMat σ n M a).det :=
    (RingHom.map_det σ (genericCyclicMat σ n M a)).symm
  rw [hmap] at hdet
  have hS0 : (shiftMat n M).det ≠ 0 := by
    rw [det_shiftMat hn]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hM0
  exact mul_right_cancel₀ hS0 (by rw [mul_comm (shiftMat n M).det] at hdet; exact hdet.symm)

lemma genericCyclicMat_charpoly_invariant {K : Type*} [CommRing K] [IsDomain K] (σ : K →+* K)
    {n : ℕ} (hn : 2 ≤ n) (hσn : ∀ x : K, σ^[n] x = x) {M : K} (hM0 : M ≠ 0) (hM : σ M = M)
    (a : Fin n → K) :
    (genericCyclicMat σ n M a).charpoly.map σ = (genericCyclicMat σ n M a).charpoly := by
  set A := genericCyclicMat σ n M a
  set S := shiftMat n M
  have hcomm := shiftMat_mul_genericCyclicMat σ hn hσn hM a
  have hchar : S.map Polynomial.C * Matrix.charmatrix A =
      Matrix.charmatrix (A.map σ) * S.map Polynomial.C := by
    have h1 : S.map Polynomial.C * Polynomial.C.mapMatrix A =
        Polynomial.C.mapMatrix (A.map σ) * S.map Polynomial.C := by
      change Polynomial.C.mapMatrix S * Polynomial.C.mapMatrix A =
        Polynomial.C.mapMatrix (A.map σ) * Polynomial.C.mapMatrix S
      rw [← map_mul, ← map_mul, hcomm]
    have hsc : S.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X =
        Matrix.scalar (Fin n) Polynomial.X * S.map Polynomial.C := by
      apply Matrix.ext; intro i j
      change (S.map Polynomial.C * Matrix.diagonal (fun _ : Fin n => (Polynomial.X : Polynomial K))) i j =
        (Matrix.diagonal (fun _ : Fin n => (Polynomial.X : Polynomial K)) * S.map Polynomial.C) i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    change S.map Polynomial.C *
        (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix A) =
      (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (A.map σ)) *
        S.map Polynomial.C
    rw [mul_sub, sub_mul, hsc, h1]
  have hdet := congrArg Matrix.det hchar
  rw [Matrix.det_mul, Matrix.det_mul, ← Matrix.charpoly, ← Matrix.charpoly,
    Matrix.charpoly_map] at hdet
  have hmapS : (S.map Polynomial.C).det = Polynomial.C S.det :=
    (RingHom.map_det Polynomial.C S).symm
  rw [hmapS] at hdet
  have hS0 : Polynomial.C S.det ≠ 0 := by
    rw [Polynomial.C_ne_zero, det_shiftMat hn]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hM0
  exact mul_right_cancel₀ hS0 (by rw [mul_comm (Polynomial.C S.det)] at hdet; exact hdet.symm)

lemma cyclicMatOfCoeffs_eq_generic {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (ℓ r : ℕ) (a : Fin r → Polynomial (frobField Fq k r)) :
    cyclicMatOfCoeffs (Fq := Fq) α ℓ r a =
      genericCyclicMat (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r ℓ)) r
        ((minpoly Fq α).map (algebraMap Fq (frobField Fq k r))) a := by
  apply Matrix.ext; intro i j
  unfold cyclicMatOfCoeffs genericCyclicMat
  have hiter : ∀ (m : ℕ) (p : Polynomial (frobField Fq k r)),
      (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r ℓ))^[m] p =
        (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r (m * ℓ))) p := by
    intro m p
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, zero_mul, Polynomial.coe_mapRingHom]
      have h0 : frobPowHom (Fq := Fq) (k := k) r 0 = RingHom.id _ := by
        ext x; rfl
      rw [h0, Polynomial.map_id]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.coe_mapRingHom, Polynomial.coe_mapRingHom,
        Polynomial.coe_mapRingHom, Polynomial.map_map]
      congr 1
      ext x
      simp [frobPowHom_comp, Nat.succ_mul, add_comm]
  dsimp only
  split_ifs with h
  · rw [hiter]
  · rw [hiter]

/-- Fundamental Frobenius-minimal-polynomial identity: for distinct primes `ℓ ≠ r`,
`φ(m_α) = τ^(r * ℓ)` in `k{τ}`. Proved via the `ℓ × ℓ` cyclic matrix representation of
`k'[τ^r]` and Cayley-Hamilton (`Matrix.aeval_self_charpoly`). -/
lemma drinfeldPhi_minpoly_eq_tau_pow {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {ℓ r : ℕ} (hℓ : Nat.Prime ℓ) (hr : Nat.Prime r) (hne : ℓ ≠ r)
    (hk : Fintype.card k = Fintype.card Fq ^ (r * ℓ))
    {α : k} (hα : α ^ (Fintype.card Fq ^ ℓ) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α) :
    drinfeldPhi (Fq := Fq) α r (minpoly Fq α) = (SkewPoly.tau Fq k) ^ (r * ℓ) := by
  have hα_frob : frobPow Fq k ℓ α = α := by rw [frobPow_apply]; exact hα
  have hcop : Nat.Coprime r ℓ := (hr.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hd).symm
  -- Embed `k'[τ^r]` into `Matrix (Fin ℓ) (Fin ℓ) (Polynomial (frobField Fq k ℓ))`
  let K' := frobField Fq k ℓ
  let σ : Polynomial K' →+* Polynomial K' :=
    Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) ℓ r)
  have hσℓ : ∀ p : Polynomial K', σ^[ℓ] p = p := by
    intro p
    have hiter : ∀ m : ℕ, σ^[m] p = p.map (frobPowHom (Fq := Fq) (k := k) ℓ (m * r)) := by
      intro m
      induction m with
      | zero =>
        simp only [Function.iterate_zero_apply, zero_mul]
        have h0 : frobPowHom (Fq := Fq) (k := k) ℓ 0 = RingHom.id _ := by
          ext x; rfl
        rw [h0, Polynomial.map_id]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, Polynomial.coe_mapRingHom, Polynomial.map_map]
        congr 1
        ext x
        change frobPow Fq k r (frobPow Fq k (m * r) x.1) = frobPow Fq k ((m + 1) * r) x.1
        rw [frobPow_comp, Nat.succ_mul, add_comm]
    rw [hiter ℓ]
    have h1 : frobPowHom (Fq := Fq) (k := k) ℓ (ℓ * r) = RingHom.id _ := by
      ext x
      have hmod := frobPowHom_mod ℓ (ℓ * r) x
      rw [Nat.mul_mod_right] at hmod
      exact congrArg Subtype.val hmod.symm
    rw [h1, Polynomial.map_id]
  let S : Matrix (Fin ℓ) (Fin ℓ) (Polynomial K') := shiftMat ℓ Polynomial.X
  let D : K' → Matrix (Fin ℓ) (Fin ℓ) (Polynomial K') := fun c =>
    Matrix.diagonal (fun i : Fin ℓ => Polynomial.C (frobPowHom (Fq := Fq) (k := k) ℓ (i.1 * r) c))
  have hS_D : ∀ c : K', S * D c = D (frobPowHom (Fq := Fq) (k := k) ℓ r c) * S := by
    intro c
    have h := shiftMat_mul_diagonal σ hℓ.two_le hσℓ Polynomial.X (Polynomial.C c)
    have hiter : ∀ (m : ℕ) (x : K'),
        σ^[m] (Polynomial.C x) = Polynomial.C (frobPowHom (Fq := Fq) (k := k) ℓ (m * r) x) := by
      intro m x
      induction m with
      | zero =>
        simp only [Function.iterate_zero_apply, zero_mul]
        rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        change (Polynomial.C (frobPowHom (Fq := Fq) (k := k) ℓ (m * r) x)).map
            (frobPowHom (Fq := Fq) (k := k) ℓ r) = _
        rw [Polynomial.map_C, frobPowHom_comp, Nat.succ_mul, add_comm]
    have hσC : σ (Polynomial.C c) = Polynomial.C (frobPowHom (Fq := Fq) (k := k) ℓ r c) := by
      simp [σ]
    rw [hσC] at h
    simp only [hiter] at h
    exact h
  have hS_pow : S ^ ℓ = (Polynomial.X : Polynomial K') • 1 := shiftMat_pow_self hℓ.two_le Polynomial.X
  -- Define `Φ : SkewPoly Fq k → Matrix (Fin ℓ) (Fin ℓ) (Polynomial K')` on all skew polys whose
  -- support is in `r * ℕ` and coefficients in `K'` via an explicit `RingHom` from a subalgebra,
  -- or even simpler: track the explicit correspondence `Φ (u)` for every `u ∈ S_r`!
  classical
  let inSr (u : SkewPoly Fq k) : Prop :=
    ∀ n : ℕ, (¬ r ∣ n → u.toFinsupp n = 0) ∧ (r ∣ n → frobPow Fq k ℓ (u.toFinsupp n) = u.toFinsupp n)
  let coeffOf (u : SkewPoly Fq k) (m : ℕ) : K' :=
    if h : frobPow Fq k ℓ (u.toFinsupp (m * r)) = u.toFinsupp (m * r) then
      ⟨u.toFinsupp (m * r), h⟩
    else 0
  have hcoeffOf_val : ∀ {u : SkewPoly Fq k} (hu : inSr u) (m : ℕ),
      (coeffOf u m).1 = u.toFinsupp (m * r) := by
    intro u hu m
    dsimp only [coeffOf]
    rw [dif_pos ((hu (m * r)).2 (dvd_mul_left r m))]
  let evalMatN (N : ℕ) (u : SkewPoly Fq k) : Matrix (Fin ℓ) (Fin ℓ) (Polynomial K') :=
    ∑ m ∈ Finset.range N, D (coeffOf u m) * S ^ m
  have hD0 : D 0 = 0 := by apply Matrix.ext; intro i j; simp [D]
  have hD1 : D 1 = 1 := by
    dsimp only [D]
    simp only [map_one, Polynomial.C_1]
    exact Matrix.diagonal_one
  have hDadd : ∀ x y : K', D (x + y) = D x + D y := fun x y => by
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij]
  have hDmul : ∀ x y : K', D (x * y) = D x * D y := fun x y => by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [map_mul, Polynomial.C_mul]
  have hS_pow_D : ∀ (a : ℕ) (c : K'),
      S ^ a * D c = D (frobPowHom (Fq := Fq) (k := k) ℓ (a * r) c) * S ^ a := by
    intro a c
    induction a generalizing c with
    | zero =>
      simp only [pow_zero, one_mul, mul_one, zero_mul]
      have h0 : frobPowHom (Fq := Fq) (k := k) ℓ 0 c = c := Subtype.ext rfl
      rw [h0]
    | succ a ih =>
      rw [pow_succ, mul_assoc, hS_D, ← mul_assoc, ih, mul_assoc, ← pow_succ,
        frobPowHom_comp, Nat.succ_mul]
  have hevalMatN_eq : ∀ (u : SkewPoly Fq k) (hu : inSr u) (N₁ N₂ : ℕ),
      skewDeg u / r + 1 ≤ N₁ → skewDeg u / r + 1 ≤ N₂ →
      evalMatN N₁ u = evalMatN N₂ u := by
    intro u hu N₁ N₂ hN₁ hN₂
    have htail : ∀ N, skewDeg u / r + 1 ≤ N →
        evalMatN N u = evalMatN (skewDeg u / r + 1) u := by
      intro N hN
      refine (Finset.sum_subset (Finset.range_mono hN) fun m _ hm => ?_).symm
      rw [Finset.mem_range] at hm
      have hgt : skewDeg u < m * r := by
        have h1 : skewDeg u / r + 1 ≤ m := Nat.le_of_not_lt hm
        have h2 : skewDeg u < (skewDeg u / r + 1) * r := by
          have := Nat.div_add_mod (skewDeg u) r
          have hmod := Nat.mod_lt (skewDeg u) hr.pos
          nlinarith
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right r h1)
      have hc0 : coeffOf u m = 0 := Subtype.ext (by
        rw [hcoeffOf_val hu m]; exact toFinsupp_eq_zero_of_gt_skewDeg hgt)
      rw [hc0, hD0, zero_mul]
    rw [htail N₁ hN₁, htail N₂ hN₂]
  let evalMat (u : SkewPoly Fq k) : Matrix (Fin ℓ) (Fin ℓ) (Polynomial K') :=
    evalMatN (skewDeg u / r + 1) u
  have hevalMat_eq_N : ∀ (u : SkewPoly Fq k) (hu : inSr u) (N : ℕ),
      skewDeg u / r + 1 ≤ N → evalMat u = evalMatN N u :=
    fun u hu N hN => hevalMatN_eq u hu _ N le_rfl hN
  have hinSr_zero : inSr (0 : SkewPoly Fq k) := fun n => ⟨fun _ => rfl, fun _ => map_zero _⟩
  have hinSr_one : inSr (1 : SkewPoly Fq k) := fun n => by
    constructor
    · intro hnd
      have hn : 0 ≠ n := fun h => hnd (h ▸ dvd_zero r)
      rw [skewPoly_toFinsupp_one, Finsupp.single_apply, if_neg hn]
    · intro _
      by_cases hn : n = 0
      · subst hn; simp [skewPoly_toFinsupp_one]
      · rw [skewPoly_toFinsupp_one, Finsupp.single_apply, if_neg (Ne.symm hn), map_zero]
  have hinSr_add : ∀ {u v : SkewPoly Fq k}, inSr u → inSr v → inSr (u + v) := by
    intro u v hu hv n
    constructor
    · intro hnd
      rw [skewPoly_toFinsupp_add, Finsupp.add_apply, (hu n).1 hnd, (hv n).1 hnd, add_zero]
    · intro hd
      rw [skewPoly_toFinsupp_add, Finsupp.add_apply, map_add, (hu n).2 hd, (hv n).2 hd]
  have hinSr_mul : ∀ {u v : SkewPoly Fq k}, inSr u → inSr v → inSr (u * v) := by
    intro u v hu hv n
    constructor
    · intro hnd
      rw [skewPoly_mul_coeff]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : r ∣ i
      · have h2 : ¬ r ∣ n - i := fun h2 => hnd (by
          rw [← Nat.add_sub_of_le hle]; exact dvd_add h1 h2)
        rw [(hv (n - i)).1 h2, map_zero, mul_zero]
      · rw [(hu i).1 h1, zero_mul]
    · intro hd
      rw [skewPoly_mul_coeff, map_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : r ∣ i
      · have h2 : r ∣ n - i := (Nat.dvd_add_right h1).mp (by rwa [Nat.add_sub_of_le hle])
        rw [map_mul, (hu i).2 h1, frobPow_comm ℓ i, (hv (n - i)).2 h2]
      · rw [(hu i).1 h1, zero_mul, map_zero]
  have hinSr_pow : ∀ {u : SkewPoly Fq k} (hu : inSr u) (m : ℕ), inSr (u ^ m) := by
    intro u hu m
    induction m with
    | zero => exact hinSr_one
    | succ m ih => rw [pow_succ]; exact hinSr_mul ih hu
  have hinSr_C : ∀ c : K', inSr (SkewPoly.C Fq c.1) := fun c n => by
    constructor
    · intro hnd
      have hn : 0 ≠ n := fun h => hnd (h ▸ dvd_zero r)
      rw [skewPoly_toFinsupp_C, Finsupp.single_apply, if_neg hn]
    · intro _
      by_cases hn : n = 0
      · subst hn; rw [skewPoly_toFinsupp_C, Finsupp.single_eq_same]; exact c.2
      · rw [skewPoly_toFinsupp_C, Finsupp.single_apply, if_neg (Ne.symm hn), map_zero]
  have hinSr_tau_pow : ∀ m : ℕ, inSr ((SkewPoly.tau Fq k) ^ (m * r)) := fun m n => by
    constructor
    · intro hnd
      have hne : m * r ≠ n := fun h => hnd (h ▸ dvd_mul_left r m)
      rw [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, if_neg hne]
    · intro _
      by_cases h : m * r = n
      · subst h; simp [skewPoly_toFinsupp_tau_pow]
      · rw [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, if_neg h, map_zero]
  have hinSr_phiT : inSr (phiT (Fq := Fq) α r) := by
    have h1 : inSr (SkewPoly.C Fq (⟨α, hα_frob⟩ : K').1) := hinSr_C ⟨α, hα_frob⟩
    have h2 : inSr ((SkewPoly.tau Fq k) ^ (1 * r)) := hinSr_tau_pow 1
    simpa [phiT] using hinSr_add h1 h2
  have hinSr_drinfeld : ∀ p : Polynomial Fq, inSr (drinfeldPhi (Fq := Fq) α r p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hinSr_add hf hg
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      dsimp only [drinfeldPhi]
      rw [Polynomial.aeval_C, Polynomial.aeval_X]
      exact hinSr_mul (hinSr_C (algebraMap Fq K' c)) (hinSr_pow hinSr_phiT n)
  have hevalMat_add : ∀ {u v : SkewPoly Fq k}, inSr u → inSr v →
      evalMat (u + v) = evalMat u + evalMat v := by
    intro u v hu hv
    set N := max (skewDeg (u + v) / r + 1) (max (skewDeg u / r + 1) (skewDeg v / r + 1))
    rw [hevalMat_eq_N (u + v) (hinSr_add hu hv) N (le_max_left _ _),
      hevalMat_eq_N u hu N (le_trans (le_max_left _ _) (le_max_right _ _)),
      hevalMat_eq_N v hv N (le_trans (le_max_right _ _) (le_max_right _ _))]
    unfold evalMatN
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcm : coeffOf (u + v) m = coeffOf u m + coeffOf v m := Subtype.ext (by
      rw [hcoeffOf_val (hinSr_add hu hv) m, Subalgebra.coe_add, hcoeffOf_val hu m,
        hcoeffOf_val hv m]; rfl)
    rw [hcm, hDadd, add_mul]
  have hevalMat_mul : ∀ {u v : SkewPoly Fq k}, inSr u → inSr v →
      evalMat (u * v) = evalMat u * evalMat v := by
    intro u v hu hv
    set Nu := skewDeg u / r + 1
    set Nv := skewDeg v / r + 1
    set N := max (skewDeg (u * v) / r + 1) (Nu + Nv)
    rw [hevalMat_eq_N (u * v) (hinSr_mul hu hv) N (le_max_left _ _),
      hevalMat_eq_N u hu Nu le_rfl, hevalMat_eq_N v hv Nv le_rfl]
    unfold evalMatN
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hprod_term : ∀ a b : ℕ,
        D (coeffOf u a) * S ^ a * (D (coeffOf v b) * S ^ b) =
          D (coeffOf u a * frobPowHom (Fq := Fq) (k := k) ℓ (a * r) (coeffOf v b)) *
            S ^ (a + b) := fun a b => by
      calc
        D (coeffOf u a) * S ^ a * (D (coeffOf v b) * S ^ b)
            = D (coeffOf u a) * (S ^ a * D (coeffOf v b)) * S ^ b := by
              simp only [mul_assoc]
        _ = D (coeffOf u a) * (D (frobPowHom (Fq := Fq) (k := k) ℓ (a * r) (coeffOf v b)) *
              S ^ a) * S ^ b := by rw [hS_pow_D]
        _ = (D (coeffOf u a) * D (frobPowHom (Fq := Fq) (k := k) ℓ (a * r) (coeffOf v b))) *
              (S ^ a * S ^ b) := by simp only [mul_assoc]
        _ = D (coeffOf u a * frobPowHom (Fq := Fq) (k := k) ℓ (a * r) (coeffOf v b)) *
              S ^ (a + b) := by rw [← hDmul, ← pow_add]
    simp_rw [hprod_term]
    have hcm : ∀ m : ℕ,
        coeffOf (u * v) m =
          ∑ a ∈ Finset.range (m + 1),
            coeffOf u a * frobPowHom (Fq := Fq) (k := k) ℓ (a * r) (coeffOf v (m - a)) := by
      intro m
      apply Subtype.ext
      rw [hcoeffOf_val (hinSr_mul hu hv) m, skewPoly_mul_coeff, AddSubmonoidClass.coe_finset_sum]
      have hsub : Finset.image (fun a => a * r) (Finset.range (m + 1)) ⊆
          Finset.range (m * r + 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rw [Finset.mem_range] at ha ⊢
        have : a * r ≤ m * r := Nat.mul_le_mul_right r (Nat.lt_succ_iff.mp ha)
        omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hr.pos h)]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hsub_eq : m * r - a * r = (m - a) * r := (Nat.sub_mul m a r).symm
        rw [hsub_eq, Subalgebra.coe_mul, hcoeffOf_val hu a, frobPowHom_apply,
          hcoeffOf_val hv (m - a)]
      · intro i _ hnot
        by_cases hd : r ∣ i
        · exfalso
          rcases hd with ⟨a, rfl⟩
          apply hnot
          refine Finset.mem_image.mpr ⟨a, ?_, mul_comm a r⟩
          rw [Finset.mem_range] at *
          have : r * a ≤ m * r := by omega
          rw [mul_comm] at this
          have := Nat.le_of_mul_le_mul_right this hr.pos
          omega
        · rw [(hu i).1 hd, zero_mul]
    have hDsum : ∀ (s : Finset ℕ) (f : ℕ → K'),
        D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [hD0]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hDadd, ih]
    let F : ℕ × ℕ → Matrix (Fin ℓ) (Fin ℓ) (Polynomial K') := fun p =>
      D (coeffOf u p.1 * frobPowHom (Fq := Fq) (k := k) ℓ (p.1 * r) (coeffOf v p.2)) *
        S ^ (p.1 + p.2)
    have hLHS : ∑ m ∈ Finset.range N, D (coeffOf (u * v) m) * S ^ m =
        ∑ m ∈ Finset.range N, ∑ a ∈ Finset.range (m + 1), F (a, m - a) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hcm m]
      rw [hDsum (Finset.range (m + 1)) (fun a => coeffOf u a * frobPowHom (Fq := Fq) (k := k) ℓ (a * r) (coeffOf v (m - a))),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hle : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp only [F, Nat.add_sub_of_le hle]
    rw [hLHS]
    have hvanU : ∀ a, Nu ≤ a → coeffOf u a = 0 := fun a ha => by
      apply Subtype.ext
      rw [hcoeffOf_val hu a]
      refine toFinsupp_eq_zero_of_gt_skewDeg ?_
      have h1 : skewDeg u / r * r + skewDeg u % r = skewDeg u := by
        rw [mul_comm]; exact Nat.div_add_mod (skewDeg u) r
      have h2 := Nat.mod_lt (skewDeg u) hr.pos
      have h3 : skewDeg u / r + 1 ≤ a := ha
      nlinarith
    have hvanV : ∀ b, Nv ≤ b → coeffOf v b = 0 := fun b hb => by
      apply Subtype.ext
      rw [hcoeffOf_val hv b]
      refine toFinsupp_eq_zero_of_gt_skewDeg ?_
      have h1 : skewDeg v / r * r + skewDeg v % r = skewDeg v := by
        rw [mul_comm]; exact Nat.div_add_mod (skewDeg v) r
      have h2 := Nat.mod_lt (skewDeg v) hr.pos
      have h3 : skewDeg v / r + 1 ≤ b := hb
      nlinarith
    have hRHS_eq : (∑ a ∈ Finset.range Nu, ∑ b ∈ Finset.range Nv, F (a, b)) =
        ∑ p ∈ Finset.range Nu ×ˢ Finset.range Nv, F p := (Finset.sum_product _ _ _).symm
    let pairsOf (m : ℕ) : Finset (ℕ × ℕ) := (Finset.range (m + 1)).image fun a => (a, m - a)
    have hpair_sum : ∀ m : ℕ, ∑ a ∈ Finset.range (m + 1), F (a, m - a) = ∑ p ∈ pairsOf m, F p := by
      intro m
      rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
    simp_rw [hpair_sum]
    have hLHS_eq : (∑ m ∈ Finset.range N, ∑ p ∈ pairsOf m, F p) =
        ∑ p ∈ (Finset.range N).biUnion pairsOf, F p := by
      rw [Finset.sum_biUnion]
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨a₂, ha₂, hpair⟩
      have ha1_le : a₁ ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
      have ha2_le : a₂ ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
      have hfst : a₂ = a₁ := congrArg Prod.fst hpair
      have hsnd : m₂ - a₂ = m₁ - a₁ := congrArg Prod.snd hpair
      omega
    change (∑ m ∈ Finset.range N, ∑ p ∈ pairsOf m, F p) =
      ∑ a ∈ Finset.range Nu, ∑ b ∈ Finset.range Nv, F (a, b)
    rw [hLHS_eq, hRHS_eq]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2
      refine Finset.mem_biUnion.mpr ⟨p.1 + p.2, ?_, ?_⟩
      · rw [Finset.mem_range]
        have : Nu + Nv ≤ N := le_max_right _ _
        omega
      · refine Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
        ext <;> simp
    · intro p _ hnot
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hnot
      rcases hnot with h1 | h2
      · simp [F, hvanU p.1 (Nat.le_of_not_lt h1), hD0]
      · simp [F, hvanV p.2 (Nat.le_of_not_lt h2), hD0]
  have hevalMat_one : evalMat 1 = 1 := by
    rw [hevalMat_eq_N 1 hinSr_one 1 (by
      have h0 : skewDeg (1 : SkewPoly Fq k) = 0 :=
        skewDeg_eq_of_leading (by simp [skewPoly_toFinsupp_one]) (fun n hn => by
          rw [skewPoly_toFinsupp_one, Finsupp.single_apply, if_neg (by omega)])
      simp [h0])]
    have hc1 : coeffOf 1 0 = 1 := Subtype.ext (by
      rw [hcoeffOf_val hinSr_one 0]; simp [skewPoly_toFinsupp_one])
    simp [evalMatN, hc1, hD1]
  have hevalMat_C : ∀ c : K', evalMat (SkewPoly.C Fq c.1) = D c := by
    intro c
    have hdeg : skewDeg (SkewPoly.C Fq c.1) = 0 := by
      refine Nat.eq_zero_of_le_zero (skewDeg_le_iff.mpr fun n hn => ?_)
      rw [skewPoly_toFinsupp_C, Finsupp.single_apply, if_neg (by omega)]
    rw [hevalMat_eq_N _ (hinSr_C c) 1 (by simp [hdeg])]
    have hc : coeffOf (SkewPoly.C Fq c.1) 0 = c := Subtype.ext (by
      rw [hcoeffOf_val (hinSr_C c) 0]; simp [skewPoly_toFinsupp_C])
    simp [evalMatN, hc]
  have hevalMat_tau_pow : ∀ m : ℕ, evalMat ((SkewPoly.tau Fq k) ^ (m * r)) = S ^ m := by
    intro m
    have hdeg : skewDeg ((SkewPoly.tau Fq k) ^ (m * r)) = m * r :=
      skewDeg_eq_of_leading (by simp [skewPoly_toFinsupp_tau_pow]) (fun n hn => by
        rw [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, if_neg (by omega)])
    rw [hevalMat_eq_N _ (hinSr_tau_pow m) (m + 1)
      (by rw [hdeg, Nat.mul_div_cancel _ hr.pos])]
    unfold evalMatN
    rw [Finset.sum_eq_single m]
    · have hcm : coeffOf ((SkewPoly.tau Fq k) ^ (m * r)) m = 1 := Subtype.ext (by
        rw [hcoeffOf_val (hinSr_tau_pow m) m]; simp [skewPoly_toFinsupp_tau_pow])
      rw [hcm, hD1, one_mul]
    · intro b _ hne
      have hcb : coeffOf ((SkewPoly.tau Fq k) ^ (m * r)) b = 0 := Subtype.ext (by
        rw [hcoeffOf_val (hinSr_tau_pow m) b]
        have hne' : m * r ≠ b * r := fun h => hne (Nat.eq_of_mul_eq_mul_right hr.pos h).symm
        rw [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, if_neg hne']; rfl)
      rw [hcb, hD0, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
  have hevalMat_pow : ∀ {u : SkewPoly Fq k}, inSr u → ∀ m : ℕ,
      evalMat (u ^ m) = (evalMat u) ^ m := by
    intro u hu m
    induction m with
    | zero => exact hevalMat_one
    | succ m ih => rw [pow_succ, pow_succ, hevalMat_mul (hinSr_pow hu m) hu, ih]
  have hevalMat_phiT : evalMat (phiT (Fq := Fq) α r) =
      diagShiftGen (fun i : Fin ℓ =>
        Polynomial.C (frobPowHom (Fq := Fq) (k := k) ℓ (i.1 * r) ⟨α, hα_frob⟩)) 1 Polynomial.X := by
    have h3 : evalMat (phiT (Fq := Fq) α r) = D ⟨α, hα_frob⟩ + S := by
      have htau : (SkewPoly.tau Fq k) ^ r = (SkewPoly.tau Fq k) ^ (1 * r) := by rw [one_mul]
      unfold phiT
      rw [htau, hevalMat_add (hinSr_C ⟨α, hα_frob⟩) (hinSr_tau_pow 1), hevalMat_C,
        hevalMat_tau_pow 1, pow_one]
    rw [h3]
    ext i j
    simp only [Matrix.add_apply, D, S, shiftMat, diagShiftGen, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hevalMat_drinfeld : ∀ p : Polynomial Fq,
      evalMat (drinfeldPhi (Fq := Fq) α r p) =
        Polynomial.aeval (evalMat (phiT (Fq := Fq) α r))
          (p.map (Polynomial.C.comp (algebraMap Fq K'))) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add, hevalMat_add (hinSr_drinfeld f) (hinSr_drinfeld g), hf, hg,
        Polynomial.map_add, map_add]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have h1 : drinfeldPhi (Fq := Fq) α r (Polynomial.C c * Polynomial.X ^ n) =
          SkewPoly.C Fq (algebraMap Fq K' c).1 * (phiT (Fq := Fq) α r) ^ n := by
        rw [map_mul, map_pow]
        dsimp only [drinfeldPhi]
        rw [Polynomial.aeval_C, Polynomial.aeval_X]
        rfl
      rw [h1, hevalMat_mul (hinSr_C (algebraMap Fq K' c)) (hinSr_pow hinSr_phiT n),
        hevalMat_C, hevalMat_pow hinSr_phiT n, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X]
      congr 1
      rw [Matrix.algebraMap_eq_diagonal]
      dsimp only [D, K']
      congr 1; funext i
      simp [frobPowHom_algebraMap]
  -- Injectivity of `evalMat` by reading off row `0`
  have hevalMat_inj : ∀ {u v : SkewPoly Fq k}, inSr u → inSr v →
      evalMat u = evalMat v → u = v := by
    intro u v hu hv hEq
    have hrow0 : ∀ (w : SkewPoly Fq k) (hw : inSr w) (m : ℕ),
        ((evalMat w) ⟨0, hℓ.pos⟩ ⟨m % ℓ, Nat.mod_lt _ hℓ.pos⟩).coeff (m / ℓ) =
          coeffOf w m := by
      intro w hw m
      set N := max (skewDeg w / r + 1) (m + 1)
      have hSsplit : ∀ k_idx : ℕ,
          S ^ k_idx = (Polynomial.X : Polynomial K') ^ (k_idx / ℓ) • S ^ (k_idx % ℓ) := by
        intro k_idx
        have hsp : k_idx = ℓ * (k_idx / ℓ) + k_idx % ℓ := (Nat.div_add_mod k_idx ℓ).symm
        conv_lhs => rw [hsp]
        rw [pow_add, pow_mul, hS_pow, smul_pow, one_pow, smul_mul_assoc, one_mul]
      rw [hevalMat_eq_N w hw N (le_max_left _ _)]
      unfold evalMatN
      rw [Matrix.sum_apply, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single m]
      · rw [hSsplit m, mul_smul_comm, Matrix.smul_apply, Matrix.diagonal_mul,
          shiftMat_pow_apply hℓ.two_le _ (m % ℓ) (Nat.mod_lt _ hℓ.pos)]
        simp only [smul_eq_mul, zero_add, ↓reduceIte, mul_one, zero_mul]
        have h0 : frobPowHom (Fq := Fq) (k := k) ℓ 0 (coeffOf w m) = coeffOf w m :=
          Subtype.ext rfl
        rw [h0, mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_same]
      · intro b _ hne
        rw [hSsplit b, mul_smul_comm, Matrix.smul_apply, Matrix.diagonal_mul,
          shiftMat_pow_apply hℓ.two_le _ (b % ℓ) (Nat.mod_lt _ hℓ.pos)]
        have h0 : frobPowHom (Fq := Fq) (k := k) ℓ 0 (coeffOf w b) = coeffOf w b :=
          Subtype.ext rfl
        by_cases hmod : m % ℓ = b % ℓ
        · simp only [smul_eq_mul, zero_add, hmod, ↓reduceIte, mul_one, zero_mul, h0]
          rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
          have hdiv_ne : b / ℓ ≠ m / ℓ := by
            intro hdiv
            apply hne
            have h1 := Nat.div_add_mod b ℓ
            have h2 := Nat.div_add_mod m ℓ
            have hmul : ℓ * (b / ℓ) = ℓ * (m / ℓ) := by rw [hdiv]
            omega
          rw [if_neg hdiv_ne]
        · have hnot2 : ¬ m % ℓ + ℓ = b % ℓ := by
            have := Nat.mod_lt b hℓ.pos; omega
          simp only [zero_add, if_neg hmod, if_neg hnot2, mul_zero, smul_zero,
            Polynomial.coeff_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _))) hnot
    rw [skewPoly_ext_iff]
    intro n
    by_cases hd : r ∣ n
    · rcases hd with ⟨m, rfl⟩
      rw [mul_comm]
      have h1 := hrow0 u hu m
      have h2 := hrow0 v hv m
      rw [hEq] at h1
      have hval := congrArg Subtype.val (h1.symm.trans h2)
      rwa [hcoeffOf_val hu m, hcoeffOf_val hv m] at hval
    · rw [(hu n).1 hd, (hv n).1 hd]
  -- Now apply Cayley-Hamilton (`Matrix.aeval_self_charpoly`) to `evalMat phiT`!
  have hchar : (evalMat (phiT (Fq := Fq) α r)).charpoly =
      (minpoly Fq α).map (Polynomial.C.comp (algebraMap Fq K')) -
        Polynomial.C (Polynomial.X : Polynomial K') := by
    rw [hevalMat_phiT, charpoly_diagShift hℓ.two_le]
    congr 1
    have hprod_k := minpoly_map_eq_prod_frob hℓ (dvd_mul_left ℓ r) hcop hk hα_frob hα_not
    have hprod_K' : (minpoly Fq α).map (algebraMap Fq K') =
        ∏ i : Fin ℓ, (Polynomial.X - Polynomial.C (frobPowHom (Fq := Fq) (k := k) ℓ (i.1 * r) ⟨α, hα_frob⟩)) := by
      apply Polynomial.map_injective K'.val.toRingHom K'.val.injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      have hcomp : K'.val.toRingHom.comp (algebraMap Fq K') = algebraMap Fq k := rfl
      rw [hcomp, hprod_k]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [frobPowHom_apply]
    have hmap2 : (minpoly Fq α).map (Polynomial.C.comp (algebraMap Fq K')) =
        ((minpoly Fq α).map (algebraMap Fq K')).map Polynomial.C := by
      rw [Polynomial.map_map]
    rw [hmap2, hprod_K', Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hCH := Matrix.aeval_self_charpoly (evalMat (phiT (Fq := Fq) α r))
  rw [hchar, map_sub, Polynomial.aeval_C, sub_eq_zero] at hCH
  have hmat_eq : evalMat (drinfeldPhi (Fq := Fq) α r (minpoly Fq α)) =
      evalMat ((SkewPoly.tau Fq k) ^ (ℓ * r)) := by
    rw [hevalMat_drinfeld, hCH, hevalMat_tau_pow, hS_pow, Algebra.algebraMap_eq_smul_one]
  have hfin := hevalMat_inj (hinSr_drinfeld (minpoly Fq α)) (hinSr_tau_pow ℓ) hmat_eq
  rwa [mul_comm ℓ r] at hfin

/-! ### Section 4: Exact structure of `End(φ)` for both `ℓ ≠ r` and `ℓ = r` -/

lemma endPhi_eq_sum_of_ne {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {ℓ r : ℕ} (hℓ : Nat.Prime ℓ) (hr : Nat.Prime r) (hne : ℓ ≠ r)
    {α : k} (hα : α ^ (Fintype.card Fq ^ ℓ) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    (u : EndPhi Fq k α r) :
    ∃! a : Fin r → Polynomial (frobField Fq k r),
      u.1 = ∑ j : Fin r, evalPhiT (Fq := Fq) α r (a j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ) := by
  classical
  have hα_frob : frobPow Fq k ℓ α = α := by rw [frobPow_apply]; exact hα
  have hcop : Nat.Coprime ℓ r := (hℓ.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp hd)
  -- For every residue mod `r`, there is a unique `b : Fin r` with `b * ℓ ≡ n [MOD r]`
  have hbij_mod : Function.Bijective (fun j : Fin r => (⟨(j.1 * ℓ) % r, Nat.mod_lt _ hr.pos⟩ : Fin r)) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i j hij
    have hmod : i.1 * ℓ % r = j.1 * ℓ % r := congrArg Fin.val hij
    wlog hle : j.1 ≤ i.1 generalizing i j
    · exact (this hij.symm hmod.symm (by omega)).symm
    have hdvd : r ∣ (i.1 - j.1) * ℓ := by
      have h1 : j.1 * ℓ ≡ i.1 * ℓ [MOD r] := hmod.symm
      rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right ℓ hle), ← Nat.sub_mul] at h1
      exact h1
    have hdvd' : r ∣ i.1 - j.1 := hcop.symm.dvd_of_dvd_mul_right hdvd
    have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
    exact Fin.ext (by omega)
  let eMod : Fin r ≃ Fin r := Equiv.ofBijective _ hbij_mod
  -- Step 1: Coefficients below the semigroup threshold vanish for any `w ∈ EndPhi`
  have hvanish : ∀ (w : SkewPoly Fq k), w ∈ EndPhi Fq k α r → ∀ n : ℕ,
      let b : Fin r := eMod.symm ⟨n % r, Nat.mod_lt _ hr.pos⟩
      n < b.1 * ℓ → w.toFinsupp n = 0 := by
    intro w hw n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b hlt
      have hb_mod : (b.1 * ℓ) % r = n % r := by
        have h := congrArg Fin.val (eMod.apply_symm_apply ⟨n % r, Nat.mod_lt _ hr.pos⟩)
        exact h
      have hndvd_ℓ : ¬ ℓ ∣ n := by
        rintro ⟨c, rfl⟩
        have hmod : (c * ℓ) % r = (b.1 * ℓ) % r := by
          rw [mul_comm ℓ c] at *; exact hb_mod.symm
        have hlt_cb : c < b.1 := by
          have : c * ℓ < b.1 * ℓ := by rw [mul_comm] at hlt; exact hlt
          exact Nat.lt_of_mul_lt_mul_right this
        have hdvd : r ∣ (b.1 - c) * ℓ := by
          have h1 : c * ℓ ≡ b.1 * ℓ [MOD r] := hmod
          rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right ℓ hlt_cb.le), ← Nat.sub_mul] at h1
          exact h1
        have hdvd' : r ∣ b.1 - c := hcop.symm.dvd_of_dvd_mul_right hdvd
        have h0 : b.1 - c = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
        omega
      have hα_ne : frobPow Fq k n α - α ≠ 0 := by
        rw [sub_ne_zero]
        intro heq
        exact hndvd_ℓ ((frobPow_eq_self_iff_dvd hℓ hα_frob hα_not n).mp heq)
      have hcoeff := mem_endPhi_coeff_iff.mp hw n
      by_cases hnr : r ≤ n
      · rw [if_pos hnr] at hcoeff
        have hprev_mod : (n - r) % r = n % r := by
          conv_rhs => rw [← Nat.sub_add_cancel hnr, Nat.add_mod_right]
        have hprev_b : eMod.symm ⟨(n - r) % r, Nat.mod_lt _ hr.pos⟩ = b := by
          dsimp only [b]; congr 1; exact Fin.ext hprev_mod
        have hprev0 : w.toFinsupp (n - r) = 0 := by
          have := ih (n - r) (by omega)
          rw [hprev_b] at this
          exact this (by omega)
        rw [hprev0, map_zero, sub_self] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_right hα_ne
      · rw [if_neg hnr] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_right hα_ne
  -- Step 2: Existence by strong induction on `skewDeg w`
  have hexists : ∀ (d : ℕ) (w : SkewPoly Fq k), w ∈ EndPhi Fq k α r → skewDeg w ≤ d →
      ∃ a : Fin r → Polynomial (frobField Fq k r),
        w = ∑ j : Fin r, evalPhiT (Fq := Fq) α r (a j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w hw hdeg
      by_cases hw0 : w = 0
      · refine ⟨0, ?_⟩
        simp [hw0, evalPhiT_zero]
      · set n := skewDeg w
        have hwn_ne : w.toFinsupp n ≠ 0 := toFinsupp_skewDeg_ne_zero hw0
        -- Leading coefficient lies in `frobField Fq k r`
        have hlead_frob : frobPow Fq k r (w.toFinsupp n) = w.toFinsupp n := by
          have hc := mem_endPhi_coeff_iff.mp hw (n + r)
          have h0 : w.toFinsupp (n + r) = 0 := toFinsupp_eq_zero_of_gt_skewDeg (by
            have := hr.pos; omega)
          rw [h0, zero_mul, if_pos (Nat.le_add_left r n), Nat.add_sub_cancel] at hc
          exact sub_eq_zero.mp hc.symm
        let c : frobField Fq k r := ⟨w.toFinsupp n, hlead_frob⟩
        let b : Fin r := eMod.symm ⟨n % r, Nat.mod_lt _ hr.pos⟩
        have hle_b : b.1 * ℓ ≤ n := by
          by_contra hlt
          exact hwn_ne (hvanish w hw n (Nat.lt_of_not_ge hlt))
        have hb_mod : (b.1 * ℓ) % r = n % r :=
          congrArg Fin.val (eMod.apply_symm_apply ⟨n % r, Nat.mod_lt _ hr.pos⟩)
        have hdvd_r : r ∣ n - b.1 * ℓ :=
          (Nat.modEq_iff_dvd' hle_b).mp hb_mod
        rcases hdvd_r with ⟨m, hm⟩
        have hn_eq : m * r + b.1 * ℓ = n := by
          have : m * r = n - b.1 * ℓ := by rw [mul_comm]; exact hm.symm
          omega
        -- Subtract `v = evalPhiT (monomial m c) * tau ^ (b * ℓ)`
        let v : SkewPoly Fq k :=
          evalPhiT (Fq := Fq) α r (Polynomial.monomial m c) * (SkewPoly.tau Fq k) ^ (b.1 * ℓ)
        have hv_mem : v ∈ EndPhi Fq k α r := by
          refine (EndPhi Fq k α r).mul_mem (evalPhiT_mem_endPhi α r _) ?_
          refine skewPoly_tau_pow_mem_endPhi ?_
          exact (frobPow_eq_self_iff_dvd hℓ hα_frob hα_not (b.1 * ℓ)).mpr (dvd_mul_left ℓ b.1)
        have hv_coeff_top : v.toFinsupp n = w.toFinsupp n := by
          dsimp only [v]
          rw [skewPoly_mul_tau_pow_coeff, if_pos hle_b, hm, mul_comm r m, evalPhiT_monomial,
            skewPoly_C_mul_coeff, (skewDeg_phiT_pow α hr.pos m).2, mul_one]
        have hv_gt : ∀ t : ℕ, n < t → v.toFinsupp t = 0 := by
          intro t ht
          dsimp only [v]
          rw [skewPoly_mul_tau_pow_coeff]
          by_cases hle : b.1 * ℓ ≤ t
          · rw [if_pos hle, evalPhiT_monomial, skewPoly_C_mul_coeff]
            have hgt : skewDeg ((phiT (Fq := Fq) α r) ^ m) < t - b.1 * ℓ := by
              rw [(skewDeg_phiT_pow α hr.pos m).1]; omega
            rw [toFinsupp_eq_zero_of_gt_skewDeg hgt, mul_zero]
          · rw [if_neg hle]
        by_cases hsub0 : w - v = 0
        · have hwv : w = v := sub_eq_zero.mp hsub0
          refine ⟨fun j => if j = b then Polynomial.monomial m c else 0, ?_⟩
          rw [Finset.sum_eq_single b]
          · simp [hwv, v]
          · intro j _ hj; simp [hj, evalPhiT_zero]
          · intro hnot; exact absurd (Finset.mem_univ b) hnot
        · have hsub_lt : skewDeg (w - v) < n := by
            have hle_n : skewDeg (w - v) ≤ n := skewDeg_le_iff.mpr fun t ht => by
              rw [skewPoly_toFinsupp_sub, Finsupp.sub_apply,
                toFinsupp_eq_zero_of_gt_skewDeg ht, hv_gt t ht, sub_zero]
            have hne_n : skewDeg (w - v) ≠ n := by
              intro heq
              have hne0 := toFinsupp_skewDeg_ne_zero hsub0
              rw [heq, skewPoly_toFinsupp_sub, Finsupp.sub_apply, hv_coeff_top, sub_self] at hne0
              exact hne0 rfl
            omega
          obtain ⟨a', ha'⟩ := ih (skewDeg (w - v)) (lt_of_lt_of_le hsub_lt hdeg) (w - v)
            ((EndPhi Fq k α r).sub_mem hw hv_mem) le_rfl
          refine ⟨fun j => a' j + if j = b then Polynomial.monomial m c else 0, ?_⟩
          have hsum_add :
              (∑ j : Fin r, evalPhiT (Fq := Fq) α r
                (a' j + if j = b then Polynomial.monomial m c else 0) *
                (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) =
              (∑ j : Fin r, evalPhiT (Fq := Fq) α r (a' j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) +
              (∑ j : Fin r, evalPhiT (Fq := Fq) α r (if j = b then Polynomial.monomial m c else 0) *
                (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [evalPhiT_add, add_mul]
          rw [hsum_add, ← ha', Finset.sum_eq_single b]
          · simp [v]
          · intro j _ hj; simp [hj, evalPhiT_zero]
          · intro hnot; exact absurd (Finset.mem_univ b) hnot
  -- Step 3: Uniqueness via distinct leading degrees mod `r`
  obtain ⟨a, ha⟩ := hexists (skewDeg u.1) u.1 u.2 le_rfl
  refine ⟨a, ha, ?_⟩
  intro a' ha'
  have hdiff0 : (∑ j : Fin r, evalPhiT (Fq := Fq) α r (a' j - a j) *
      (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) = 0 := by
    have hsub : (∑ j : Fin r, evalPhiT (Fq := Fq) α r (a' j - a j) *
        (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) =
        (∑ j : Fin r, evalPhiT (Fq := Fq) α r (a' j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) -
        (∑ j : Fin r, evalPhiT (Fq := Fq) α r (a j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalPhiT_sub, sub_mul]
    rw [hsub, ← ha', ← ha, sub_self]
  -- If `∃ j, a' j ≠ a j`, pick `j₀` maximizing the top degree of `term j`
  by_contra hne_a
  have hex_ne : ∃ j : Fin r, a' j - a j ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne_a
    funext j
    exact sub_eq_zero.mp (hall j)
  let term : Fin r → SkewPoly Fq k := fun j =>
    evalPhiT (Fq := Fq) α r (a' j - a j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ)
  have hterm_deg : ∀ j : Fin r, a' j - a j ≠ 0 →
      skewDeg (term j) = (a' j - a j).natDegree * r + j.1 * ℓ ∧
      (term j).toFinsupp ((a' j - a j).natDegree * r + j.1 * ℓ) ≠ 0 := by
    intro j hj
    have hev := evalPhiT_skewDeg_and_lead α hr.pos hj
    have htau_ne : (SkewPoly.tau Fq k) ^ (j.1 * ℓ) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun x => x.toFinsupp (j.1 * ℓ)) h0
      simp [skewPoly_toFinsupp_tau_pow, skewPoly_toFinsupp_zero] at h1
    have htau_deg : skewDeg ((SkewPoly.tau Fq k) ^ (j.1 * ℓ)) = j.1 * ℓ :=
      skewDeg_eq_of_leading (by simp [skewPoly_toFinsupp_tau_pow]) (fun n hn => by
        rw [skewPoly_toFinsupp_tau_pow, Finsupp.single_apply, if_neg (by omega)])
    have hm := skewDeg_mul_and_lead (evalPhiT_ne_zero α hr.pos hj) htau_ne
    rw [hev.1, htau_deg] at hm
    refine ⟨hm.1, ?_⟩
    rw [hm.2, hev.2, skewPoly_toFinsupp_tau_pow, Finsupp.single_eq_same, map_one, mul_one]
    intro h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hj (Subtype.ext h0)
  let S : Finset (Fin r) := Finset.univ.filter fun j => a' j - a j ≠ 0
  have hS_ne : S.Nonempty := by
    rcases hex_ne with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨j₀, hj₀S, hj₀max⟩ := Finset.exists_max_image S (fun j => skewDeg (term j)) hS_ne
  have hj₀ne : a' j₀ - a j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  set d₀ := skewDeg (term j₀)
  have hsum_d₀ : (∑ j : Fin r, term j).toFinsupp d₀ = (term j₀).toFinsupp d₀ := by
    rw [skewPoly_toFinsupp_finset_sum, Finset.sum_eq_single j₀]
    · intro j _ hne_j
      by_cases hj : a' j - a j = 0
      · simp [term, hj, evalPhiT_zero, skewPoly_toFinsupp_zero]
      · have hle : skewDeg (term j) ≤ d₀ := hj₀max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        have hne_deg : skewDeg (term j) ≠ d₀ := by
          intro heq
          have h1 := (hterm_deg j hj).1
          have h2 := (hterm_deg j₀ hj₀ne).1
          have hmod : (j.1 * ℓ) % r = (j₀.1 * ℓ) % r := by
            have := congrArg (fun x => x % r) (h1.symm.trans (heq.trans h2))
            simpa [Nat.add_mod, Nat.mul_mod_left] using this
          exact hne_j (eMod.injective (Fin.ext hmod))
        exact toFinsupp_eq_zero_of_gt_skewDeg (lt_of_le_of_ne hle hne_deg)
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  have htop_ne : (term j₀).toFinsupp d₀ ≠ 0 := by
    have h := hterm_deg j₀ hj₀ne
    rw [show d₀ = (a' j₀ - a j₀).natDegree * r + j₀.1 * ℓ from h.1]
    exact h.2
  rw [show (∑ j : Fin r, term j) = 0 from hdiff0, skewPoly_toFinsupp_zero] at hsum_d₀
  exact htop_ne hsum_d₀.symm

lemma endPhi_eq_evalPhiT_of_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {r : ℕ} (hr : Nat.Prime r)
    {α : k} (hα : α ^ (Fintype.card Fq ^ r) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    (u : EndPhi Fq k α r) :
    ∃! a : Polynomial (frobField Fq k r), u.1 = evalPhiT (Fq := Fq) α r a := by
  have hα_frob : frobPow Fq k r α = α := by rw [frobPow_apply]; exact hα
  -- Step 1: For any `w ∈ EndPhi`, `¬ r ∣ n → w.toFinsupp n = 0`
  have hvanish : ∀ (w : SkewPoly Fq k), w ∈ EndPhi Fq k α r → ∀ n : ℕ,
      ¬ r ∣ n → w.toFinsupp n = 0 := by
    intro w hw n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hnd
      have hα_ne : frobPow Fq k n α - α ≠ 0 := by
        rw [sub_ne_zero]
        intro heq
        exact hnd ((frobPow_eq_self_iff_dvd hr hα_frob hα_not n).mp heq)
      have hcoeff := mem_endPhi_coeff_iff.mp hw n
      by_cases hnr : r ≤ n
      · rw [if_pos hnr] at hcoeff
        have hnd' : ¬ r ∣ n - r := fun hd => hnd (by
          rw [← Nat.sub_add_cancel hnr]; exact dvd_add hd dvd_rfl)
        have hprev0 := ih (n - r) (by have := hr.pos; omega) hnd'
        rw [hprev0, map_zero, sub_self] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_right hα_ne
      · rw [if_neg hnr] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_right hα_ne
  -- Step 2: Existence by strong induction on `skewDeg w`
  have hexists : ∀ (d : ℕ) (w : SkewPoly Fq k), w ∈ EndPhi Fq k α r → skewDeg w ≤ d →
      ∃ a : Polynomial (frobField Fq k r), w = evalPhiT (Fq := Fq) α r a := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro w hw hdeg
      by_cases hw0 : w = 0
      · exact ⟨0, by rw [hw0, evalPhiT_zero]⟩
      · set n := skewDeg w
        have hwn_ne : w.toFinsupp n ≠ 0 := toFinsupp_skewDeg_ne_zero hw0
        have hdvd_n : r ∣ n := by
          by_contra hnd; exact hwn_ne (hvanish w hw n hnd)
        rcases hdvd_n with ⟨m, hm⟩
        have hlead_frob : frobPow Fq k r (w.toFinsupp n) = w.toFinsupp n := by
          have hc := mem_endPhi_coeff_iff.mp hw (n + r)
          have h0 : w.toFinsupp (n + r) = 0 := toFinsupp_eq_zero_of_gt_skewDeg (by
            have := hr.pos; omega)
          rw [h0, zero_mul, if_pos (Nat.le_add_left r n), Nat.add_sub_cancel] at hc
          exact sub_eq_zero.mp hc.symm
        let c : frobField Fq k r := ⟨w.toFinsupp n, hlead_frob⟩
        let v : SkewPoly Fq k := evalPhiT (Fq := Fq) α r (Polynomial.monomial m c)
        have hv_mem : v ∈ EndPhi Fq k α r := evalPhiT_mem_endPhi α r _
        have hv_coeff_top : v.toFinsupp n = w.toFinsupp n := by
          dsimp only [v]
          rw [evalPhiT_monomial, skewPoly_C_mul_coeff]
          have hphi : ((phiT (Fq := Fq) α r) ^ m).toFinsupp n = 1 := by
            rw [hm, mul_comm r m]; exact (skewDeg_phiT_pow α hr.pos m).2
          rw [hphi, mul_one]
        have hv_gt : ∀ t : ℕ, n < t → v.toFinsupp t = 0 := by
          intro t ht
          dsimp only [v]
          rw [evalPhiT_monomial, skewPoly_C_mul_coeff]
          have hgt : skewDeg ((phiT (Fq := Fq) α r) ^ m) < t := by
            rw [(skewDeg_phiT_pow α hr.pos m).1]
            rw [hm, mul_comm] at ht; exact ht
          rw [toFinsupp_eq_zero_of_gt_skewDeg hgt, mul_zero]
        by_cases hsub0 : w - v = 0
        · exact ⟨Polynomial.monomial m c, sub_eq_zero.mp hsub0⟩
        · have hsub_lt : skewDeg (w - v) < n := by
            have hle_n : skewDeg (w - v) ≤ n := skewDeg_le_iff.mpr fun t ht => by
              rw [skewPoly_toFinsupp_sub, Finsupp.sub_apply,
                toFinsupp_eq_zero_of_gt_skewDeg ht, hv_gt t ht, sub_zero]
            have hne_n : skewDeg (w - v) ≠ n := by
              intro heq
              have hne0 := toFinsupp_skewDeg_ne_zero hsub0
              rw [heq, skewPoly_toFinsupp_sub, Finsupp.sub_apply, hv_coeff_top, sub_self] at hne0
              exact hne0 rfl
            omega
          obtain ⟨a', ha'⟩ := ih (skewDeg (w - v)) (lt_of_lt_of_le hsub_lt hdeg) (w - v)
            ((EndPhi Fq k α r).sub_mem hw hv_mem) le_rfl
          refine ⟨a' + Polynomial.monomial m c, ?_⟩
          rw [evalPhiT_add, ← ha']
          simp [v]
  -- Step 3: Uniqueness via `evalPhiT_ne_zero`
  obtain ⟨a, ha⟩ := hexists (skewDeg u.1) u.1 u.2 le_rfl
  refine ⟨a, ha, ?_⟩
  intro a' ha'
  by_contra hne
  have hsub_ne : a' - a ≠ 0 := sub_ne_zero.mpr hne
  have h0 : evalPhiT (Fq := Fq) α r (a' - a) = 0 := by
    rw [evalPhiT_sub, ← ha', ← ha, sub_self]
  exact evalPhiT_ne_zero α hr.pos hsub_ne h0

/-! ### Section 5: Descent and uniqueness of rank-r representations (`ℓ ≠ r`) -/

lemma sum_evalPhiT_tau_mem_endPhi {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {ℓ r : ℕ} (hℓ : Nat.Prime ℓ)
    {α : k} (hα : α ^ (Fintype.card Fq ^ ℓ) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    (a : Fin r → Polynomial (frobField Fq k r)) :
    (∑ j : Fin r, evalPhiT (Fq := Fq) α r (a j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) ∈
      EndPhi Fq k α r := by
  have hα_frob : frobPow Fq k ℓ α = α := by rw [frobPow_apply]; exact hα
  refine (EndPhi Fq k α r).sum_mem fun j _ => ?_
  refine (EndPhi Fq k α r).mul_mem (evalPhiT_mem_endPhi α r (a j)) ?_
  refine skewPoly_tau_pow_mem_endPhi ?_
  exact (frobPow_eq_self_iff_dvd hℓ hα_frob hα_not (j.1 * ℓ)).mpr (dvd_mul_left ℓ j.1)

lemma cyclicMatOfCoeffs_descent {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {ℓ r : ℕ} (hℓ : Nat.Prime ℓ) (hr : Nat.Prime r) (hne : ℓ ≠ r)
    {α : k} (a : Fin r → Polynomial (frobField Fq k r)) :
    ∃ (P : Polynomial (Polynomial Fq)) (D : Polynomial Fq),
      (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).charpoly =
        P.map (Polynomial.mapRingHom (algebraMap Fq (frobField Fq k r))) ∧
      (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).det =
        D.map (algebraMap Fq (frobField Fq k r)) := by
  have hcop : Nat.Coprime ℓ r := (hℓ.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp hd)
  let σ : Polynomial (frobField Fq k r) →+* Polynomial (frobField Fq k r) :=
    Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r ℓ)
  have hσr : ∀ p : Polynomial (frobField Fq k r), σ^[r] p = p := by
    intro p
    have hiter : ∀ m : ℕ, σ^[m] p = p.map (frobPowHom (Fq := Fq) (k := k) r (m * ℓ)) := by
      intro m
      induction m with
      | zero =>
        simp only [Function.iterate_zero_apply, zero_mul]
        have h0 : frobPowHom (Fq := Fq) (k := k) r 0 = RingHom.id _ := by ext x; rfl
        rw [h0, Polynomial.map_id]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, Polynomial.coe_mapRingHom, Polynomial.map_map]
        congr 1; ext x
        change frobPow Fq k ℓ (frobPow Fq k (m * ℓ) x.1) = frobPow Fq k ((m + 1) * ℓ) x.1
        rw [frobPow_comp, Nat.succ_mul, add_comm]
    rw [hiter r]
    have h1 : frobPowHom (Fq := Fq) (k := k) r (r * ℓ) = RingHom.id _ := by
      ext x
      have hm := frobPowHom_mod r (r * ℓ) x
      rw [Nat.mul_mod_right] at hm
      exact congrArg Subtype.val hm.symm
    rw [h1, Polynomial.map_id]
  let mAlpha : Polynomial (frobField Fq k r) :=
    (minpoly Fq α).map (algebraMap Fq (frobField Fq k r))
  have hσM : σ mAlpha = mAlpha := by
    dsimp only [σ, mAlpha]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_map]
    congr 1; ext x
    simp [frobPowHom_algebraMap]
  have hM0 : mAlpha ≠ 0 := by
    have hmon : mAlpha.Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := Fq) α)).map _
    exact hmon.ne_zero
  have hchar_inv : (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).charpoly.map σ =
      (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).charpoly := by
    rw [cyclicMatOfCoeffs_eq_generic]
    exact genericCyclicMat_charpoly_invariant σ hr.two_le hσr hM0 hσM a
  have hdet_inv : (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).det.map
      (frobPowHom (Fq := Fq) (k := k) r ℓ) = (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).det := by
    rw [cyclicMatOfCoeffs_eq_generic]
    exact genericCyclicMat_det_invariant σ hr.two_le hσr hM0 hσM a
  obtain ⟨P, hP⟩ := exists_poly_poly_map_eq_of_frobPowHom_eq hr hcop _ hchar_inv
  obtain ⟨D, hD⟩ := exists_poly_map_eq_of_frobPowHom_eq hr hcop _ hdet_inv
  exact ⟨P, D, hP.symm, hD.symm⟩

lemma repr_charpoly_and_det_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {ℓ r : ℕ} (hℓ : Nat.Prime ℓ) (hr : Nat.Prime r) (hne : ℓ ≠ r)
    (hk : Fintype.card k = Fintype.card Fq ^ (r * ℓ))
    {α : k} (hα : α ^ (Fintype.card Fq ^ ℓ) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    (a : Fin r → Polynomial (frobField Fq k r))
    (hmem : (∑ j : Fin r, evalPhiT (Fq := Fq) α r (a j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) ∈
      EndPhi Fq k α r)
    (P : Polynomial (Polynomial Fq)) (D : Polynomial Fq)
    (hP : (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).charpoly =
      P.map (Polynomial.mapRingHom (algebraMap Fq (frobField Fq k r))))
    (hD : (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).det =
      D.map (algebraMap Fq (frobField Fq k r)))
    (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R]
    (hM_R : algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0)
    (π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R) :
    (π ⟨_, hmem⟩).charpoly = P.map (algebraMap (Polynomial Fq) R) ∧
    (π ⟨_, hmem⟩).det = algebraMap (Polynomial Fq) R D := by
  classical
  have hα_frob : frobPow Fq k ℓ α = α := by rw [frobPow_apply]; exact hα
  have hcop : Nat.Coprime ℓ r := (hℓ.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp hd)
  set q := Fintype.card Fq
  -- Pass to `L = AlgebraicClosure (FractionRing R)`
  let K := FractionRing R
  let L := AlgebraicClosure K
  let jRL : R →+* L := (algebraMap K L).comp (algebraMap R K)
  have hjRL : Function.Injective jRL :=
    (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  let jPolyL : Polynomial Fq →+* L := jRL.comp (algebraMap (Polynomial Fq) R)
  let jFqL : Fq →+* L := jPolyL.comp Polynomial.C
  letI : Algebra Fq L := jFqL.toAlgebra
  have hAlgFqL : ∀ c : Fq, algebraMap Fq L c = jFqL c := fun _ => rfl
  haveI : Fintype (frobField Fq k r) := Fintype.ofFinite _
  haveI : Algebra.IsAlgebraic Fq (frobField Fq k r) := Algebra.IsAlgebraic.of_finite Fq _
  -- Embed `frobField Fq k r` into `L` over `Fq`
  let ι : frobField Fq k r →ₐ[Fq] L := IsAlgClosed.lift
  have hι_Fq : ∀ c : Fq, ι (algebraMap Fq (frobField Fq k r) c) = jFqL c := fun c =>
    ι.commutes c
  let ιPoly : Polynomial (frobField Fq k r) →+* L :=
    Polynomial.eval₂RingHom ι.toRingHom (jPolyL Polynomial.X)
  have hιPoly_map : ∀ f : Polynomial Fq,
      ιPoly (f.map (algebraMap Fq (frobField Fq k r))) = jPolyL f := by
    intro f
    dsimp only [ιPoly]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
    have hcomp : ι.toRingHom.comp (algebraMap Fq (frobField Fq k r)) = jPolyL.comp Polynomial.C := by
      ext c; exact hι_Fq c
    rw [hcomp]
    induction f using Polynomial.induction_on' with
    | add f1 f2 hf1 hf2 => rw [Polynomial.eval₂_add, map_add, hf1, hf2]
    | monomial n c =>
      rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl
  set M_L : L := jPolyL (minpoly Fq α)
  have hM_L_ne : M_L ≠ 0 := fun h0 => hM_R (hjRL (by rw [map_zero]; exact h0))
  have hιPoly_mAlpha : ιPoly ((minpoly Fq α).map (algebraMap Fq (frobField Fq k r))) = M_L :=
    hιPoly_map (minpoly Fq α)
  -- Base-change representation `π_L : EndPhi →+* Matrix (Fin r) (Fin r) L`
  let πL : EndPhi Fq k α r →+* Matrix (Fin r) (Fin r) L :=
    jRL.mapMatrix.comp π.toRingHom
  have hπL_drinfeld : ∀ f : Polynomial Fq,
      πL (drinfeldPhiEnd (Fq := Fq) α r f) = jPolyL f • (1 : Matrix (Fin r) (Fin r) L) := by
    intro f
    change (π (algebraMap (Polynomial Fq) (EndPhi Fq k α r) f)).map jRL = _
    rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Pi.algebraMap_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, jPolyL, RingHom.coe_comp,
        Function.comp_apply]
    · simp only [Matrix.map_apply, Matrix.diagonal_apply_ne _ hij, map_zero, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
  -- Pick primitive element `β ∈ frobField Fq k r \ Fq`
  have hcard_kr : Fintype.card (frobField Fq k r) = q ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact card_frobField_eq hr.pos (dvd_mul_right r ℓ) hk
  have hex_β : ∃ β : frobField Fq k r, ∀ c : Fq, algebraMap Fq k c ≠ β.1 := by
    by_contra hall
    push_neg at hall
    have hsurj : Function.Surjective (algebraMap Fq (frobField Fq k r)) := by
      intro x
      rcases hall x with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    have hle : Fintype.card (frobField Fq k r) ≤ Fintype.card Fq :=
      Fintype.card_le_of_surjective _ hsurj
    rw [hcard_kr] at hle
    have hlt : q < q ^ r := by
      have hq : 1 < q := Fintype.one_lt_card
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ r := Nat.pow_lt_pow_right hq hr.one_lt
    omega
  obtain ⟨β, hβ_not⟩ := hex_β
  -- Every `c ∈ frobField Fq k r` is `aeval β g` for some `g : Polynomial Fq`
  have hβ_deg : (minpoly Fq β.1).natDegree = r :=
    minpoly_natDegree_eq_prime hr (dvd_mul_right r ℓ) hk β.2 hβ_not
  have hkr_gen : ∀ c : frobField Fq k r, ∃ g : Polynomial Fq, Polynomial.aeval β g = c := by
    let φ : (Fin r → Fq) → frobField Fq k r := fun v =>
      ∑ i : Fin r, algebraMap Fq (frobField Fq k r) (v i) * β ^ i.1
    have hφ_inj : Function.Injective φ := by
      intro v₁ v₂ hv
      let g : Polynomial Fq := ∑ i : Fin r, Polynomial.monomial i.1 (v₁ i - v₂ i)
      have hg_eval : Polynomial.aeval β.1 g = 0 := by
        have hsub : φ v₁ - φ v₂ = 0 := sub_eq_zero.mpr hv
        have hval : (φ v₁ - φ v₂).1 = 0 := congrArg Subtype.val hsub
        rw [← hval]
        dsimp only [g, φ]
        rw [map_sum]
        have hsum_sub :
            (∑ i : Fin r, algebraMap Fq (frobField Fq k r) (v₁ i) * β ^ i.1) -
            (∑ i : Fin r, algebraMap Fq (frobField Fq k r) (v₂ i) * β ^ i.1) =
            ∑ i : Fin r, algebraMap Fq (frobField Fq k r) (v₁ i - v₂ i) * β ^ i.1 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sub, sub_mul]
        rw [hsum_sub, AddSubmonoidClass.coe_finset_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, Subalgebra.coe_mul, Subalgebra.coe_pow]
        rfl
      have hg0 : g = 0 := by
        by_contra hne_g
        have hdvd : minpoly Fq β.1 ∣ g := minpoly.dvd Fq β.1 hg_eval
        have hle : (minpoly Fq β.1).natDegree ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd hne_g
        have hlt : g.natDegree < r := by
          have hle_pred : g.natDegree ≤ r - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ =>
              Nat.le_pred_of_lt (lt_of_le_of_lt (Polynomial.natDegree_monomial_le (v₁ i - v₂ i)) i.2)
          have := hr.pos; omega
        omega
      funext i
      have hi : g.coeff i.1 = 0 := by rw [hg0, Polynomial.coeff_zero]
      dsimp only [g] at hi
      rw [Polynomial.finsetSum_coeff] at hi
      simp_rw [Polynomial.coeff_monomial] at hi
      rw [Finset.sum_eq_single i] at hi
      · simp only [↓reduceIte] at hi; exact sub_eq_zero.mp hi
      · intro j _ hji; rw [if_neg (fun eq => hji (Fin.ext eq))]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have hcard_eq : Fintype.card (Fin r → Fq) = Fintype.card (frobField Fq k r) := by
      rw [Fintype.card_fun, Fintype.card_fin, hcard_kr]
    have hφ_surj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩).2
    intro c
    obtain ⟨v, hv⟩ := hφ_surj c
    refine ⟨∑ i : Fin r, Polynomial.monomial i.1 (v i), ?_⟩
    rw [map_sum, ← hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X]
  -- Eigenvalues `βL i = ι (Frob_{q^ℓ}^i β)` in `L`
  let βL : Fin r → L := fun i => ι (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ) β)
  have hβL_inj : Function.Injective βL := by
    intro i j hij
    have hkr : frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ) β =
        frobPowHom (Fq := Fq) (k := k) r (j.1 * ℓ) β := ι.toRingHom.injective hij
    have hk_eq : frobPow Fq k (i.1 * ℓ) β.1 = frobPow Fq k (j.1 * ℓ) β.1 :=
      congrArg Subtype.val hkr
    wlog hle : j.1 ≤ i.1 generalizing i j
    · exact (this hij.symm hkr.symm hk_eq.symm (by omega)).symm
    have hdiff : frobPow Fq k ((i.1 - j.1) * ℓ) β.1 = β.1 := by
      have h1 : frobPow Fq k (j.1 * ℓ) (frobPow Fq k ((i.1 - j.1) * ℓ) β.1) =
          frobPow Fq k (j.1 * ℓ) β.1 := by
        rw [frobPow_comp, ← Nat.add_mul, Nat.add_sub_of_le hle]
        exact hk_eq
      exact (frobPow Fq k (j.1 * ℓ)).toRingHom.injective h1
    have hdvd : r ∣ (i.1 - j.1) * ℓ := (frobPow_eq_self_iff_dvd hr β.2 hβ_not _).mp hdiff
    have hdvd' : r ∣ i.1 - j.1 := hcop.symm.dvd_of_dvd_mul_right hdvd
    have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
    exact Fin.ext (by omega)
  have hβL_minpoly : (minpoly Fq β.1).map jFqL =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C (βL i)) := by
    have hprod_k := minpoly_map_eq_prod_frob hr (dvd_mul_right r ℓ) hcop hk β.2 hβ_not
    have hprod_kr : (minpoly Fq β.1).map (algebraMap Fq (frobField Fq k r)) =
        ∏ i : Fin r, (Polynomial.X - Polynomial.C (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ) β)) := by
      refine Polynomial.map_injective (frobField Fq k r).val.toRingHom Subtype.val_injective ?_
      rw [Polynomial.map_map, Polynomial.map_prod]
      have hcomp : (frobField Fq k r).val.toRingHom.comp (algebraMap Fq (frobField Fq k r)) =
          algebraMap Fq k := by ext c; rfl
      rw [hcomp, hprod_k]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [frobPowHom_apply]
    have hcomp : ι.toRingHom.comp (algebraMap Fq (frobField Fq k r)) = jFqL := by
      ext c; exact hι_Fq c
    rw [← hcomp, ← Polynomial.map_map, hprod_kr, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [βL]
  have hβL_frob : ∀ (i : Fin r) (m : ℕ),
      (βL i) ^ (q ^ (m * ℓ)) = βL ⟨(i.1 + m) % r, Nat.mod_lt _ hr.pos⟩ := by
    intro i m
    dsimp only [βL]
    rw [← map_pow]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_pow, frobPowHom_apply, frobPowHom_apply, ← frobPow_apply, frobPow_comp,
      ← Nat.add_mul, add_comm]
    have hm := frobPowHom_mod r ((i.1 + m) * ℓ) β
    have h1 := congrArg Subtype.val hm
    simp only [frobPowHom_apply] at h1
    have hmod_mul : ((i.1 + m) * ℓ) % r = (((i.1 + m) % r) * ℓ) % r := by
      conv_lhs => rw [Nat.mul_mod]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
    have hm2 := frobPowHom_mod r (((i.1 + m) % r) * ℓ) β
    have h2 := congrArg Subtype.val hm2
    simp only [frobPowHom_apply] at h2
    exact h1.symm.trans (by rw [hmod_mul]; exact h2)
  -- Define `B = πL (C β)` and `Y = πL (τ^ℓ)`
  have htau_mem : (SkewPoly.tau Fq k) ^ ℓ ∈ EndPhi Fq k α r :=
    skewPoly_tau_pow_mem_endPhi hα_frob
  let B : Matrix (Fin r) (Fin r) L := πL ⟨SkewPoly.C Fq β.1, skewPoly_C_mem_endPhi β⟩
  let Y : Matrix (Fin r) (Fin r) L := πL ⟨(SkewPoly.tau Fq k) ^ ℓ, htau_mem⟩
  -- Helper: `πL (C (aeval β g)) = aeval B (g.map jFqL)`
  have hπL_C_aeval : ∀ g : Polynomial Fq,
      πL ⟨SkewPoly.C Fq (Polynomial.aeval β g).1, skewPoly_C_mem_endPhi (Polynomial.aeval β g)⟩ =
        Polynomial.aeval B (g.map jFqL) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add g1 g2 hg1 hg2 =>
      rw [Polynomial.map_add, map_add (Polynomial.aeval B), ← hg1, ← hg2, ← map_add]
      congr 1; apply Subtype.ext
      change SkewPoly.C Fq ((Polynomial.aeval β (g1 + g2)).1) = _
      rw [map_add]
      have hadd : (Polynomial.aeval β g1 + Polynomial.aeval β g2).1 =
          (Polynomial.aeval β g1).1 + (Polynomial.aeval β g2).1 := rfl
      rw [hadd, skewPoly_C_add]
      rfl
    | monomial n c =>
      have heq : (⟨SkewPoly.C Fq (Polynomial.aeval β (Polynomial.monomial n c)).1,
            skewPoly_C_mem_endPhi _⟩ : EndPhi Fq k α r) =
          drinfeldPhiEnd (Fq := Fq) α r (Polynomial.C c) *
            (⟨SkewPoly.C Fq β.1, skewPoly_C_mem_endPhi β⟩ : EndPhi Fq k α r) ^ n := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
        have hpow : ∀ m : ℕ, (SkewPoly.C Fq β.1) ^ m = SkewPoly.C Fq (β.1 ^ m) := by
          intro m
          induction m with
          | zero => simp [skewPoly_C_one]
          | succ m ih => rw [pow_succ, pow_succ, ih, ← skewPoly_C_mul]
        have haev : (Polynomial.aeval β (Polynomial.monomial n c)).1 =
            algebraMap Fq k c * β.1 ^ n := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
            Polynomial.aeval_X, Subalgebra.coe_mul, Subalgebra.coe_pow]
          rfl
        change SkewPoly.C Fq (Polynomial.aeval β (Polynomial.monomial n c)).1 = _
        rw [haev, hpow, skewPoly_C_mul]
        congr 1
        change SkewPoly.C Fq (algebraMap Fq k c) = drinfeldPhi (Fq := Fq) α r (Polynomial.C c)
        unfold drinfeldPhi
        rw [Polynomial.aeval_C]; rfl
      rw [heq, map_mul, map_pow, hπL_drinfeld (Polynomial.C c),
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X]
      change (jFqL c • (1 : Matrix (Fin r) (Fin r) L)) * B ^ n =
        algebraMap L (Matrix (Fin r) (Fin r) L) (jFqL c) * B ^ n
      rw [Algebra.algebraMap_eq_smul_one]
  -- (I1) `∏ i : Fin r, (B - βL i • 1) = 0`
  have hB_minpoly : Polynomial.aeval B ((minpoly Fq β.1).map jFqL) = 0 := by
    rw [← hπL_C_aeval]
    have h0 : Polynomial.aeval β (minpoly Fq β.1) = 0 := Subtype.ext (by
      have hval := Polynomial.aeval_algHom_apply (frobField Fq k r).val β (minpoly Fq β.1)
      simpa [minpoly.aeval] using hval.symm)
    have hsub0 : (⟨SkewPoly.C Fq (Polynomial.aeval β (minpoly Fq β.1)).1,
        skewPoly_C_mem_endPhi _⟩ : EndPhi Fq k α r) = 0 := by
      apply Subtype.ext
      rw [h0]
      change SkewPoly.C Fq (0 : k) = 0
      exact skewPoly_C_zero
    rw [hsub0, map_zero]
  -- (I2) `Y ^ r = M_L • 1`
  have hY_pow : Y ^ r = M_L • (1 : Matrix (Fin r) (Fin r) L) := by
    have htau_r : (⟨(SkewPoly.tau Fq k) ^ ℓ, htau_mem⟩ : EndPhi Fq k α r) ^ r =
        drinfeldPhiEnd (Fq := Fq) α r (minpoly Fq α) := by
      apply Subtype.ext
      rw [Subalgebra.coe_pow, ← pow_mul, mul_comm ℓ r]
      exact (drinfeldPhi_minpoly_eq_tau_pow hℓ hr hne hk hα hα_not).symm
    dsimp only [Y]
    rw [← map_pow, htau_r, hπL_drinfeld]
  have hY_mul_inv : Y * (M_L⁻¹ • Y ^ (r - 1)) = 1 := by
    rw [mul_smul_comm, ← pow_succ', show r - 1 + 1 = r by have := hr.pos; omega, hY_pow,
      smul_smul, inv_mul_cancel₀ hM_L_ne, one_smul]
  have hY_inv_mul : (M_L⁻¹ • Y ^ (r - 1)) * Y = 1 := by
    rw [smul_mul_assoc, ← pow_succ, show r - 1 + 1 = r by have := hr.pos; omega, hY_pow,
      smul_smul, inv_mul_cancel₀ hM_L_ne, one_smul]
  have hY_inj : ∀ v : Fin r → L, Y *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h1 := congrArg (fun w => (M_L⁻¹ • Y ^ (r - 1)) *ᵥ w) hv
    rw [Matrix.mulVec_mulVec, hY_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  -- (I3) `B * Y = Y * B ^ (q ^ ((r - 1) * ℓ))`
  have hBY : B * Y = Y * B ^ (q ^ ((r - 1) * ℓ)) := by
    have hskew : (⟨SkewPoly.C Fq β.1, skewPoly_C_mem_endPhi β⟩ : EndPhi Fq k α r) *
          ⟨(SkewPoly.tau Fq k) ^ ℓ, htau_mem⟩ =
        ⟨(SkewPoly.tau Fq k) ^ ℓ, htau_mem⟩ *
          (⟨SkewPoly.C Fq β.1, skewPoly_C_mem_endPhi β⟩ : EndPhi Fq k α r) ^
            (q ^ ((r - 1) * ℓ)) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow]
      have hpow : ∀ m : ℕ, (SkewPoly.C Fq β.1) ^ m = SkewPoly.C Fq (β.1 ^ m) := by
        intro m
        induction m with
        | zero => simp [skewPoly_C_one]
        | succ m ih => rw [pow_succ, pow_succ, ih, ← skewPoly_C_mul]
      rw [hpow, skewPoly_tau_pow_mul_C]
      congr 1
      have h1 : frobPow Fq k ℓ (β.1 ^ q ^ ((r - 1) * ℓ)) = β.1 := by
        rw [frobPow_apply, ← pow_mul, ← pow_add, show (r - 1) * ℓ + ℓ = r * ℓ by
          have := hr.pos; cases r with | zero => omega | succ r' => simp [Nat.succ_mul]]
        rw [← frobPow_apply]
        have hm := frobPowHom_mod r (r * ℓ) β
        rw [Nat.mul_mod_right] at hm
        exact congrArg Subtype.val hm.symm
      rw [h1]
    dsimp only [B, Y]
    rw [← map_mul, hskew, map_mul, map_pow]
  -- Eigenspace decomposition via Lagrange interpolation polynomials `L_i`
  let lagPoly : Fin r → Polynomial L := fun i =>
    ∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((βL i - βL j)⁻¹) * (Polynomial.X - Polynomial.C (βL j))
  let P_mat : Fin r → Matrix (Fin r) (Fin r) L := fun i => Polynomial.aeval B (lagPoly i)
  have hlag_eval : ∀ i j : Fin r, (lagPoly i).eval (βL j) = if j = i then 1 else 0 := by
    intro i j
    dsimp only [lagPoly]
    rw [Polynomial.eval_prod]
    by_cases hji : j = i
    · subst hji
      rw [if_pos rfl]
      refine Finset.prod_eq_one fun t ht => ?_
      have hne_ti : j ≠ t := (Finset.mem_erase.mp ht).1.symm
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun h => hne_ti (hβL_inj h)))
    · rw [if_neg hji]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) ?_
      simp
  have hlag_sum : ∑ i : Fin r, lagPoly i = 1 := by
    let f : Polynomial L := (∑ i : Fin r, lagPoly i) - 1
    have hf_deg : f.natDegree < r := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨?_, by simp [hr.pos]⟩
      have hle_pred : (∑ i : Fin r, lagPoly i).natDegree ≤ r - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ => by
          dsimp only [lagPoly]
          refine le_trans (Polynomial.natDegree_prod_le (Finset.univ.erase i)
            (fun j => Polynomial.C ((βL i - βL j)⁻¹) * (Polynomial.X - Polynomial.C (βL j)))) ?_
          have hle1 : ∀ j ∈ Finset.univ.erase i,
              (Polynomial.C ((βL i - βL j)⁻¹) * (Polynomial.X - Polynomial.C (βL j))).natDegree ≤ 1 := by
            intro j _
            exact le_trans Polynomial.natDegree_mul_le (by
              rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C])
          exact le_trans (Finset.sum_le_sum (f := fun j =>
              (Polynomial.C ((βL i - βL j)⁻¹) * (Polynomial.X - Polynomial.C (βL j))).natDegree)
            (fun j hj => hle1 j hj)) (by simp)
      have := hr.pos; omega
    have hf0 : f = 0 := by
      by_contra hne_f
      have hsub : (Finset.univ.image βL).val ⊆ f.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        rcases hx with ⟨j, _, rfl⟩
        rw [Polynomial.mem_roots hne_f, Polynomial.IsRoot]
        dsimp only [f]
        rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_one]
        simp_rw [hlag_eval]
        simp
      have hcard : r ≤ f.roots.card := by
        have h1 : (Finset.univ.image βL).card = r := by
          rw [Finset.card_image_of_injective _ hβL_inj, Finset.card_fin]
        rw [← h1]
        exact Multiset.card_le_card (Multiset.le_iff_subset (Finset.univ.image βL).nodup |>.mpr hsub)
      have hle := Polynomial.card_roots' f
      omega
    exact sub_eq_zero.mp hf0
  have hP_sum : ∑ i : Fin r, P_mat i = 1 := by
    dsimp only [P_mat]
    rw [← map_sum, hlag_sum, map_one]
  have hP_eig : ∀ i : Fin r, (B - βL i • 1) * P_mat i = 0 := by
    intro i
    have hpoly : (Polynomial.X - Polynomial.C (βL i)) * lagPoly i =
        Polynomial.C (∏ j ∈ Finset.univ.erase i, (βL i - βL j)⁻¹) *
          (minpoly Fq β.1).map jFqL := by
      rw [hβL_minpoly]
      dsimp only [lagPoly]
      rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      ring
    have hev := congrArg (Polynomial.aeval B) hpoly
    rw [map_mul, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, hB_minpoly, mul_zero] at hev
    exact hev
  -- Eigenspaces `V i`
  let V : Fin r → Submodule L (Fin r → L) := fun i =>
    LinearMap.ker (Matrix.toLin' (B - βL i • 1))
  have hmem_V : ∀ (i : Fin r) (v : Fin r → L), v ∈ V i ↔ B *ᵥ v = βL i • v := by
    intro i v
    simp only [V, LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
  have haeval_mulVec : ∀ (i : Fin r) (v : Fin r → L), v ∈ V i →
      ∀ p : Polynomial L, (Polynomial.aeval B p) *ᵥ v = (p.eval (βL i)) • v := by
    intro i v hv p
    have hBv : B *ᵥ v = βL i • v := (hmem_V i v).mp hv
    induction p using Polynomial.induction_on' with
    | add p1 p2 hp1 hp2 =>
      rw [map_add, Matrix.add_mulVec, hp1, hp2, Polynomial.eval_add, add_smul]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, mul_smul]
      congr 1
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul,
          mul_comm]
  have hP_on_V : ∀ (j i : Fin r) (v : Fin r → L), v ∈ V i →
      P_mat j *ᵥ v = (if i = j then 1 else 0) • v := by
    intro j i v hv
    dsimp only [P_mat]
    rw [haeval_mulVec i v hv (lagPoly j), hlag_eval]
    by_cases hij : i = j <;> simp [hij]
  have hP_mem_V : ∀ (i : Fin r) (v : Fin r → L), P_mat i *ᵥ v ∈ V i := by
    intro i v
    simp only [V, LinearMap.mem_ker, Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, hP_eig, Matrix.zero_mulVec]
  -- `∑ i, finrank L (V i) = r`
  have hfinrank_sup : ∀ s : Finset (Fin r),
      Module.finrank L (⨆ i ∈ s, V i : Submodule L (Fin r → L)) =
        ∑ i ∈ s, Module.finrank L (V i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.iSup_insert]
      have hdisj : V a ⊓ (⨆ i ∈ s, V i) = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [Submodule.mem_bot]
        have hPa : P_mat a *ᵥ v = v := by
          rw [hP_on_V a a v hv.1, if_pos rfl, one_smul]
        have hle_ker : (⨆ i ∈ s, V i) ≤ LinearMap.ker (Matrix.toLin' (P_mat a)) := by
          rw [iSup₂_le_iff]
          intro i hi w hw
          simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
          have hne_ia : i ≠ a := fun h => has (h ▸ hi)
          rw [hP_on_V a i w hw, if_neg hne_ia, zero_smul]
        have hPv0 : P_mat a *ᵥ v = 0 := hle_ker hv.2
        rw [← hPa, hPv0]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V a) (⨆ i ∈ s, V i)
      rw [hdisj, finrank_bot, add_zero] at hadd
      rw [hadd, ih]
  have hsup_top : (⨆ i ∈ (Finset.univ : Finset (Fin r)), V i) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ i : Fin r, P_mat i *ᵥ v := by
      rw [← Matrix.sum_mulVec, hP_sum, Matrix.one_mulVec]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Finset.mem_univ i) (hP_mem_V i v))
  have hsum_finrank : ∑ i : Fin r, Module.finrank L (V i) = r := by
    rw [← hfinrank_sup Finset.univ, hsup_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
  -- `Y` shifts `V i` injectively into `V ((i + r - 1) % r)`
  have hY_shift : ∀ (i : Fin r) (v : Fin r → L), v ∈ V i →
      Y *ᵥ v ∈ V ⟨(i.1 + (r - 1)) % r, Nat.mod_lt _ hr.pos⟩ := by
    intro i v hv
    rw [hmem_V]
    have hBv : B *ᵥ v = βL i • v := (hmem_V i v).mp hv
    have hBpow : ∀ m : ℕ, (B ^ m) *ᵥ v = (βL i ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul,
          mul_comm]
    rw [Matrix.mulVec_mulVec, hBY, ← Matrix.mulVec_mulVec, hBpow, Matrix.mulVec_smul, hβL_frob]
  have hY_pow_shift : ∀ (m : ℕ) (i : Fin r) (v : Fin r → L), v ∈ V i →
      (Y ^ m) *ᵥ v ∈ V ⟨(i.1 + m * (r - 1)) % r, Nat.mod_lt _ hr.pos⟩ := by
    intro m
    induction m with
    | zero =>
      intro i v hv
      simp only [pow_zero, Matrix.one_mulVec, zero_mul, add_zero, Nat.mod_eq_of_lt i.2]
      exact hv
    | succ m ih =>
      intro i v hv
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      have h1 := hY_shift _ _ (ih i v hv)
      convert h1 using 2
      ext
      dsimp only
      rw [Nat.mod_add_mod, Nat.succ_mul, add_assoc]
  have hfinrank_eq : ∀ i j : Fin r, Module.finrank L (V i) = Module.finrank L (V j) := by
    have hle : ∀ i j : Fin r, Module.finrank L (V i) ≤ Module.finrank L (V j) := by
      intro i j
      let m := (i.1 + r - j.1) % r
      have hmod : (i.1 + m * (r - 1)) % r = j.1 := by
        have hm_le : m < r := Nat.mod_lt _ hr.pos
        have hmr : m * (r - 1) + m = m * r := by
          zify [show 1 ≤ r by have := hr.pos; omega]
          ring
        have h2 : (i.1 + m * (r - 1)) % r = (i.1 + (r - m)) % r := by
          have hmod1 : (i.1 + m * (r - 1) + m) % r = i.1 % r := by
            rw [add_assoc, hmr, Nat.add_mul_mod_self_right]
          have hmod2 : (i.1 + (r - m) + m) % r = i.1 % r := by
            rw [add_assoc, Nat.sub_add_cancel (le_of_lt hm_le), Nat.add_mod_right]
          have hmod3 : ((i.1 + m * (r - 1)) + m) % r = ((i.1 + (r - m)) + m) % r :=
            hmod1.trans hmod2.symm
          have h4 := congrArg (fun x => (x + (r - m)) % r) hmod3
          rw [Nat.mod_add_mod, Nat.mod_add_mod, add_assoc (i.1 + m * (r - 1)),
            add_assoc (i.1 + (r - m)), Nat.add_sub_of_le (le_of_lt hm_le),
            Nat.add_mod_right, Nat.add_mod_right] at h4
          exact h4
        have h3 : (i.1 + (r - m)) % r = j.1 := by
          dsimp only [m]
          by_cases hij : j.1 ≤ i.1
          · have hsub1 : (i.1 + r - j.1) % r = i.1 - j.1 := by
              rw [show i.1 + r - j.1 = (i.1 - j.1) + r by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hsub1, show i.1 + (r - (i.1 - j.1)) = j.1 + r by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt j.2]
          · have hsub1 : (i.1 + r - j.1) % r = i.1 + r - j.1 :=
              Nat.mod_eq_of_lt (by omega)
            rw [hsub1, show i.1 + (r - (i.1 + r - j.1)) = j.1 by omega, Nat.mod_eq_of_lt j.2]
        exact h2.trans h3
      let f : V i →ₗ[L] V j :=
        { toFun := fun x => ⟨(Y ^ m) *ᵥ x.1, by
            have := hY_pow_shift m i x.1 x.2
            convert this using 2
            exact Fin.ext hmod.symm⟩
          map_add' := fun x y => by
            apply Subtype.ext
            exact Matrix.mulVec_add (Y ^ m) x.1 y.1
          map_smul' := fun c x => by
            apply Subtype.ext
            exact Matrix.mulVec_smul (Y ^ m) c x.1 }
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hval : (Y ^ m) *ᵥ (x.1 - y.1) = 0 := by
          rw [Matrix.mulVec_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        have hpow_inj : ∀ (t : ℕ) (w : Fin r → L), (Y ^ t) *ᵥ w = 0 → w = 0 := by
          intro t
          induction t with
          | zero => intro w hw; simpa using hw
          | succ t iht =>
            intro w hw
            rw [pow_succ', ← Matrix.mulVec_mulVec] at hw
            exact iht w (hY_inj _ hw)
        exact Subtype.ext (sub_eq_zero.mp (hpow_inj m _ hval))
      exact LinearMap.finrank_le_finrank_of_injective hf_inj
    intro i j
    exact le_antisymm (hle i j) (hle j i)
  -- Pick nonzero `v_last ∈ V (r - 1)`
  let iLast : Fin r := ⟨r - 1, by have := hr.pos; omega⟩
  have hfin_last : Module.finrank L (V iLast) = 1 := by
    have hsum : ∑ i : Fin r, Module.finrank L (V i) = r * Module.finrank L (V iLast) := by
      simp_rw [hfinrank_eq _ iLast, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [hsum] at hsum_finrank
    exact Nat.eq_of_mul_eq_mul_left hr.pos (by simpa using hsum_finrank)
  have hVlast_ne : V iLast ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hfin_last; omega
  obtain ⟨vLast, hvLast_mem, hvLast_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVlast_ne
  -- Basis `e i = Y ^ (r - 1 - i) *ᵥ vLast` and change-of-basis matrix `Q`
  let e : Fin r → (Fin r → L) := fun i => (Y ^ (r - 1 - i.1)) *ᵥ vLast
  have he_mem : ∀ i : Fin r, e i ∈ V i := by
    intro i
    have h := hY_pow_shift (r - 1 - i.1) iLast vLast hvLast_mem
    convert h using 2
    ext
    dsimp only [iLast]
    have h2 : (r - 1 + (r - 1 - i.1) * (r - 1)) % r = i.1 := by
      have hmul_eq : r - 1 + (r - 1 - i.1) * (r - 1) = i.1 + (r - 1 - i.1) * r := by
        zify [show 1 ≤ r by have := hr.pos; omega, show i.1 ≤ r - 1 by omega]
        ring
      rw [hmul_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    exact h2.symm
  have he_ne : ∀ i : Fin r, e i ≠ 0 := by
    intro i h0
    have hpow_inj : ∀ (t : ℕ) (w : Fin r → L), (Y ^ t) *ᵥ w = 0 → w = 0 := by
      intro t
      induction t with
      | zero => intro w hw; simpa using hw
      | succ t iht =>
        intro w hw
        rw [pow_succ', ← Matrix.mulVec_mulVec] at hw
        exact iht w (hY_inj _ hw)
    exact hvLast_ne (hpow_inj (r - 1 - i.1) vLast h0)
  let Q : Matrix (Fin r) (Fin r) L := Matrix.of fun row col => e col row
  have hQ_mulVec : ∀ v : Fin r → L, Q *ᵥ v = ∑ j : Fin r, v j • e j := by
    intro v; ext row
    simp [Matrix.mulVec, dotProduct, Q, mul_comm]
  have hQ_inj : Function.Injective (Matrix.toLin' Q) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [Matrix.toLin'_apply, hQ_mulVec] at hv
    funext k
    have hPk := congrArg (fun w => P_mat k *ᵥ w) hv
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hPk
    have hsum_k : ∑ j : Fin r, P_mat k *ᵥ (v j • e j) = v k • e k := by
      rw [Finset.sum_eq_single k]
      · rw [Matrix.mulVec_smul, hP_on_V k k (e k) (he_mem k), if_pos rfl, one_smul]
      · intro j _ hne_jk
        rw [Matrix.mulVec_smul, hP_on_V k j (e j) (he_mem j), if_neg hne_jk, zero_smul,
          smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [hsum_k] at hPk
    exact (smul_eq_zero.mp hPk).resolve_right (he_ne k)
  have hQ_bij : Function.Bijective (Matrix.toLin' Q) :=
    ⟨hQ_inj, LinearMap.injective_iff_surjective.mp hQ_inj⟩
  let eQ : (Fin r → L) ≃ₗ[L] (Fin r → L) := LinearEquiv.ofBijective (Matrix.toLin' Q) hQ_bij
  let Qinv : Matrix (Fin r) (Fin r) L := LinearMap.toMatrix' eQ.symm.toLinearMap
  have hQ_inv_mul : Qinv * Q = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro v; exact eQ.symm_apply_apply v
  have hQ_mul_inv : Q * Qinv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro v; exact eQ.apply_symm_apply v
  -- Intertwining identities: `M * Q = Q * N` checked column-by-column!
  have hcol_intertwine : ∀ (M N : Matrix (Fin r) (Fin r) L),
      (∀ j : Fin r, M *ᵥ e j = ∑ i : Fin r, N i j • e i) → M * Q = Q * N := by
    intro M N hcol
    apply Matrix.ext; intro row col
    have hL : (M * Q) row col = (M *ᵥ e col) row := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    have hR : (Q * N) row col = (∑ i : Fin r, N i col • e i) row := by
      simp [Matrix.mul_apply, Finset.sum_apply, Q, mul_comm]
    rw [hL, hR, hcol col]
  -- (1) `Y * Q = Q * shiftMat r M_L`
  have hY_Q : Y * Q = Q * shiftMat r M_L := by
    refine hcol_intertwine Y (shiftMat r M_L) fun j => ?_
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, hr.pos⟩ := Fin.ext hj0
      subst hj_eq
      rw [Finset.sum_eq_single iLast]
      · rw [shiftMat_apply hr.two_le]
        have h1 : ¬ (0 : ℕ) = r - 1 + 1 := by have := hr.pos; omega
        have h2 : r - 1 + 1 = r ∧ (0 : ℕ) = 0 := ⟨by have := hr.pos; omega, rfl⟩
        rw [if_neg h1, if_pos h2]
        dsimp only [e, iLast]
        rw [Nat.sub_zero, Nat.sub_self, pow_zero, Matrix.one_mulVec, Matrix.mulVec_mulVec,
          ← pow_succ', show r - 1 + 1 = r by have := hr.pos; omega, hY_pow,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      · intro i _ hne_i
        rw [shiftMat_apply hr.two_le]
        have h1 : ¬ (0 : ℕ) = i.1 + 1 := by omega
        have h2 : ¬ (i.1 + 1 = r ∧ (0 : ℕ) = 0) := fun h =>
          hne_i (Fin.ext (by dsimp only [iLast]; omega))
        rw [if_neg h1, if_neg h2, zero_smul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · let jPrev : Fin r := ⟨j.1 - 1, by omega⟩
      rw [Finset.sum_eq_single jPrev]
      · rw [shiftMat_apply hr.two_le]
        have h1 : j.1 = jPrev.1 + 1 := by dsimp only [jPrev]; omega
        rw [if_pos h1, one_smul]
        dsimp only [e, jPrev]
        rw [Matrix.mulVec_mulVec, ← pow_succ', show r - 1 - j.1 + 1 = r - 1 - (j.1 - 1) by omega]
      · intro i _ hne_i
        rw [shiftMat_apply hr.two_le]
        have h1 : ¬ j.1 = i.1 + 1 := fun h => hne_i (Fin.ext (by dsimp only [jPrev]; omega))
        have h2 : ¬ (i.1 + 1 = r ∧ j.1 = 0) := fun h => hj0 h.2
        rw [if_neg h1, if_neg h2, zero_smul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hY_pow_Q : ∀ t : ℕ, Y ^ t * Q = Q * (shiftMat r M_L) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hY_Q, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  -- (2) `πL (C c) * Q = Q * diagonal (fun i => ι (frobPowHom r (i * ℓ) c))`
  have hC_Q : ∀ c : frobField Fq k r,
      πL ⟨SkewPoly.C Fq c.1, skewPoly_C_mem_endPhi c⟩ * Q =
        Q * Matrix.diagonal (fun i : Fin r => ι (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ) c)) := by
    intro c
    obtain ⟨g, rfl⟩ := hkr_gen c
    rw [hπL_C_aeval g]
    refine hcol_intertwine _ _ fun j => ?_
    rw [haeval_mulVec j (e j) (he_mem j) (g.map jFqL), Finset.sum_eq_single j]
    · rw [Matrix.diagonal_apply_eq]
      congr 1
      have heval_g : ∀ p : Polynomial Fq,
          (p.map jFqL).eval (βL j) =
            ι (frobPowHom (Fq := Fq) (k := k) r (j.1 * ℓ) (Polynomial.aeval β p)) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p1 p2 hp1 hp2 =>
          rw [Polynomial.map_add, Polynomial.eval_add, map_add, map_add, map_add, hp1, hp2]
        | monomial n x =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, map_mul, Polynomial.aeval_C, map_pow,
            Polynomial.aeval_X, map_mul, map_pow, frobPowHom_algebraMap, map_mul, map_pow, hι_Fq]
      exact heval_g g
    · intro i _ hne_ij; rw [Matrix.diagonal_apply_ne _ hne_ij, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  -- (3) `πL (evalPhiT f) * Q = Q * diagonal (fun i => ιPoly (map (frobPowHom r (i * ℓ)) f))`
  have hevalPhiT_Q : ∀ f : Polynomial (frobField Fq k r),
      πL ⟨evalPhiT (Fq := Fq) α r f, evalPhiT_mem_endPhi α r f⟩ * Q =
        Q * Matrix.diagonal (fun i : Fin r =>
          ιPoly (f.map (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ)))) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f1 f2 hf1 hf2 =>
      have hadd_sub : (⟨evalPhiT (Fq := Fq) α r (f1 + f2), evalPhiT_mem_endPhi α r _⟩ :
            EndPhi Fq k α r) =
          ⟨evalPhiT (Fq := Fq) α r f1, evalPhiT_mem_endPhi α r f1⟩ +
          ⟨evalPhiT (Fq := Fq) α r f2, evalPhiT_mem_endPhi α r f2⟩ :=
        Subtype.ext (evalPhiT_add α r f1 f2)
      rw [hadd_sub, map_add, add_mul, hf1, hf2, ← mul_add]
      congr 1
      apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij; simp [Polynomial.map_add, map_add]
      · simp [hij]
    | monomial n c =>
      have hmon_sub : (⟨evalPhiT (Fq := Fq) α r (Polynomial.monomial n c),
            evalPhiT_mem_endPhi α r _⟩ : EndPhi Fq k α r) =
          ⟨SkewPoly.C Fq c.1, skewPoly_C_mem_endPhi c⟩ *
            drinfeldPhiEnd (Fq := Fq) α r (Polynomial.X ^ n) := by
        apply Subtype.ext
        change evalPhiT (Fq := Fq) α r (Polynomial.monomial n c) = _
        rw [Subalgebra.coe_mul, evalPhiT_monomial]
        congr 1
        change (phiT (Fq := Fq) α r) ^ n = drinfeldPhi (Fq := Fq) α r (Polynomial.X ^ n)
        unfold drinfeldPhi
        rw [map_pow, Polynomial.aeval_X]
      rw [hmon_sub, map_mul, Matrix.mul_assoc, hπL_drinfeld (Polynomial.X ^ n),
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hC_Q c, ← Matrix.mul_smul]
      congr 1
      apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
          Polynomial.map_monomial, ιPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
          map_pow, AlgHom.coe_toRingHom]
        exact mul_comm _ _
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, mul_zero]
  -- (4) Assemble `πL u * Q = Q * (cyclicMatOfCoeffs α ℓ r a).map ιPoly`
  have hmain_Q : πL ⟨_, hmem⟩ * Q = Q * (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).map ιPoly := by
    have hu_sum : (⟨_, hmem⟩ : EndPhi Fq k α r) =
        ∑ t : Fin r,
          (⟨evalPhiT (Fq := Fq) α r (a t), evalPhiT_mem_endPhi α r (a t)⟩ : EndPhi Fq k α r) *
            (⟨(SkewPoly.tau Fq k) ^ ℓ, htau_mem⟩ : EndPhi Fq k α r) ^ t.1 := by
      apply Subtype.ext
      change ∑ j : Fin r, evalPhiT (Fq := Fq) α r (a j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ) = _
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, ← pow_mul, mul_comm ℓ t.1]
    rw [hu_sum, map_sum, Finset.sum_mul]
    have hterm : ∀ t : Fin r,
        πL (⟨evalPhiT (Fq := Fq) α r (a t), evalPhiT_mem_endPhi α r (a t)⟩ *
            (⟨(SkewPoly.tau Fq k) ^ ℓ, htau_mem⟩ : EndPhi Fq k α r) ^ t.1) * Q =
        Q * (Matrix.diagonal (fun i : Fin r =>
          ιPoly ((a t).map (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ)))) *
            (shiftMat r M_L) ^ t.1) := by
      intro t
      rw [map_mul, map_pow, Matrix.mul_assoc, hY_pow_Q t.1, ← Matrix.mul_assoc,
        hevalPhiT_Q (a t), Matrix.mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [cyclicMatOfCoeffs_eq_generic, genericCyclicMat_eq_sum _ hr.two_le]
    have hmap_sum : (∑ t : Fin r,
        Matrix.diagonal (fun i : Fin r =>
          (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r ℓ))^[i.1] (a t)) *
        shiftMat r ((minpoly Fq α).map (algebraMap Fq (frobField Fq k r))) ^ t.1).map ιPoly =
      ∑ t : Fin r,
        Matrix.diagonal (fun i : Fin r =>
          ιPoly ((a t).map (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ)))) *
        (shiftMat r M_L) ^ t.1 := by
      change ιPoly.mapMatrix _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, map_pow]
      congr 1
      · apply Matrix.ext; intro i j
        have hiter : ∀ (m : ℕ) (p : Polynomial (frobField Fq k r)),
            (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r ℓ))^[m] p =
              p.map (frobPowHom (Fq := Fq) (k := k) r (m * ℓ)) := by
          intro m p
          induction m with
          | zero =>
            simp only [Function.iterate_zero_apply, zero_mul]
            have h0 : frobPowHom (Fq := Fq) (k := k) r 0 = RingHom.id _ := by ext x; rfl
            rw [h0, Polynomial.map_id]
          | succ m ih =>
            rw [Function.iterate_succ_apply', ih, Polynomial.coe_mapRingHom, Polynomial.map_map]
            congr 1; ext x
            simp [frobPowHom_comp, Nat.succ_mul, add_comm]
        by_cases hij : i = j
        · subst hij
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq, hiter]
        · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_ne _ hij,
            map_zero]
      · congr 1
        apply Matrix.ext; intro i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, shiftMat_apply hr.two_le]
        split_ifs <;> simp [hιPoly_mAlpha]
    exact hmap_sum.symm
  -- Conjugate by `Q` to extract `.charpoly` and `.det`!
  have hconj : πL ⟨_, hmem⟩ = Q * ((cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).map ιPoly) * Qinv := by
    rw [← hmain_Q, Matrix.mul_assoc, hQ_mul_inv, Matrix.mul_one]
  constructor
  · -- Charpoly equality via injectivity of `jRL`
    have hcpL : (π ⟨_, hmem⟩).charpoly.map jRL =
        (P.map (algebraMap (Polynomial Fq) R)).map jRL := by
      rw [← Matrix.charpoly_map]
      change (πL ⟨_, hmem⟩).charpoly = _
      rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_inv_mul, Matrix.one_mul,
        Matrix.charpoly_map, hP, Polynomial.map_map, Polynomial.map_map]
      congr 1
      exact RingHom.ext fun f => hιPoly_map f
    exact Polynomial.map_injective jRL hjRL hcpL
  · -- Determinant equality via injectivity of `jRL`
    have hdetL : jRL ((π ⟨_, hmem⟩).det) = jRL (algebraMap (Polynomial Fq) R D) := by
      rw [RingHom.map_det]
      change (πL ⟨_, hmem⟩).det = jPolyL D
      rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Qinv.det), ← mul_assoc,
        ← Matrix.det_mul, hQ_inv_mul, Matrix.det_one, one_mul]
      have hdet_map : ((cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).map ιPoly).det =
          ιPoly (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).det :=
        (RingHom.map_det ιPoly (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a)).symm
      rw [hdet_map, hD, hιPoly_map]
    exact hjRL hdetL

/-! ### Section 6: Explicit formulas for the MO examples (`ℓ ≠ r`) -/

lemma benchmark_lam_tau_det_charpoly {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {ℓ r : ℕ} (hℓ : Nat.Prime ℓ) (hr : Nat.Prime r) (hne : ℓ ≠ r)
    (hk : Fintype.card k = Fintype.card Fq ^ (r * ℓ))
    {α : k} (hα : α ^ (Fintype.card Fq ^ ℓ) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    (lam : frobField Fq k r) :
    ∃ hmem : (SkewPoly.C Fq lam.1 + (SkewPoly.tau Fq k) ^ ℓ) ∈ EndPhi Fq k α r,
      ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
        algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
        ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
          (π ⟨_, hmem⟩).det = algebraMap (Polynomial Fq) R
            (Polynomial.C (Algebra.norm Fq lam) - (-1 : Polynomial Fq) ^ r * minpoly Fq α) ∧
          ((∀ c : Fq, algebraMap Fq k c ≠ lam.1) →
            (π ⟨_, hmem⟩).charpoly =
              ((minpoly Fq lam.1).map Polynomial.C - Polynomial.C (minpoly Fq α)).map
                (algebraMap (Polynomial Fq) R)) := by
  have hα_frob : frobPow Fq k ℓ α = α := by rw [frobPow_apply]; exact hα
  have hcop : Nat.Coprime ℓ r := (hℓ.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp hd)
  let aLam : Fin r → Polynomial (frobField Fq k r) := fun j =>
    if j.1 = 0 then Polynomial.C lam else if j.1 = 1 then 1 else 0
  have hu_eq : SkewPoly.C Fq lam.1 + (SkewPoly.tau Fq k) ^ ℓ =
      ∑ j : Fin r, evalPhiT (Fq := Fq) α r (aLam j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ) := by
    have h01 : (⟨0, hr.pos⟩ : Fin r) ≠ ⟨1, hr.one_lt⟩ := by
      intro h; have h1 := congrArg Fin.val h; exact Nat.zero_ne_one h1
    rw [Finset.sum_eq_add ⟨0, hr.pos⟩ ⟨1, hr.one_lt⟩ h01]
    · simp [aLam, evalPhiT_C, evalPhiT_one]
    · intro j _ hj
      have h1 : j.1 ≠ 0 := fun h => hj.1 (Fin.ext h)
      have h2 : j.1 ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp [aLam, h1, h2, evalPhiT_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hmem_sum : (∑ j : Fin r, evalPhiT (Fq := Fq) α r (aLam j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) ∈
      EndPhi Fq k α r := sum_evalPhiT_tau_mem_endPhi hℓ hα hα_not aLam
  have hmem : (SkewPoly.C Fq lam.1 + (SkewPoly.tau Fq k) ^ ℓ) ∈ EndPhi Fq k α r :=
    hu_eq ▸ hmem_sum
  -- Identify `cyclicMatOfCoeffs α ℓ r aLam` with `diagShiftGen`
  let mAlpha : Polynomial (frobField Fq k r) :=
    (minpoly Fq α).map (algebraMap Fq (frobField Fq k r))
  have hmat : cyclicMatOfCoeffs (Fq := Fq) α ℓ r aLam =
      diagShiftGen (fun i : Fin r => Polynomial.C (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ) lam))
        1 mAlpha := by
    apply Matrix.ext; intro i j
    unfold cyclicMatOfCoeffs diagShiftGen
    dsimp only [aLam]
    by_cases hij : i = j
    · subst hij
      rw [dif_pos le_rfl, if_pos rfl]
      simp [Nat.sub_self]
    · rw [if_neg hij]
      by_cases h1 : j.1 = i.1 + 1
      · have hle : i.1 ≤ j.1 := by omega
        rw [dif_pos hle, if_pos h1]
        have hsub : j.1 - i.1 = 1 := by omega
        simp [hsub]
      · rw [if_neg h1]
        by_cases h2 : i.1 + 1 = r ∧ j.1 = 0
        · have hnotle : ¬ i.1 ≤ j.1 := by have := hr.two_le; omega
          rw [dif_neg hnotle, if_pos h2]
          have hsub : r + j.1 - i.1 = 1 := by omega
          simp [hsub, mAlpha]
        · rw [if_neg h2]
          by_cases hle : i.1 ≤ j.1
          · rw [dif_pos hle]
            have hne0 : j.1 - i.1 ≠ 0 := fun h => hij (Fin.ext (by omega))
            have hne1 : j.1 - i.1 ≠ 1 := fun h => h1 (by omega)
            simp [hne0, hne1]
          · rw [dif_neg hle]
            have hne0 : r + j.1 - i.1 ≠ 0 := by omega
            have hne1 : r + j.1 - i.1 ≠ 1 := fun h => h2 ⟨by omega, by omega⟩
            simp [hne0, hne1]
  -- Determinant formula
  let Dlam : Polynomial Fq :=
    Polynomial.C (Algebra.norm Fq lam) - (-1 : Polynomial Fq) ^ r * minpoly Fq α
  have hDlam : (cyclicMatOfCoeffs (Fq := Fq) α ℓ r aLam).det =
      Dlam.map (algebraMap Fq (frobField Fq k r)) := by
    rw [hmat, det_diagShiftGen hr.two_le, one_pow, mul_one]
    have hnorm := algebraMap_norm_eq_prod_frobPowHom hr.pos (dvd_mul_right r ℓ) hcop hk lam
    dsimp only [Dlam, mAlpha]
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_neg, Polynomial.map_one, hnorm, map_prod]
    have hsign : (-1 : Polynomial (frobField Fq k r)) ^ (r - 1) =
        -((-1 : Polynomial (frobField Fq k r)) ^ r) := by
      have hgen : ∀ n : ℕ, 1 ≤ n →
          (-1 : Polynomial (frobField Fq k r)) ^ (n - 1) =
            -((-1 : Polynomial (frobField Fq k r)) ^ n) := by
        intro n hn
        cases n with
        | zero => omega
        | succ m => simp [pow_succ]
      exact hgen r hr.pos
    rw [hsign]; ring
  obtain ⟨P, D, hP, hD⟩ := cyclicMatOfCoeffs_descent hℓ hr hne (α := α) aLam
  have hDD : D = Dlam := Polynomial.map_injective _ (algebraMap Fq (frobField Fq k r)).injective
    (hD.symm.trans hDlam)
  subst hDD
  refine ⟨hmem, fun R _ _ _ hM_R π => ?_⟩
  have hrep := repr_charpoly_and_det_eq hℓ hr hne hk hα hα_not aLam hmem_sum P Dlam hP hD R hM_R π
  have hπeq : π ⟨SkewPoly.C Fq lam.1 + (SkewPoly.tau Fq k) ^ ℓ, hmem⟩ = π ⟨_, hmem_sum⟩ := by
    congr 1; exact Subtype.ext hu_eq
  rw [hπeq]
  refine ⟨hrep.2, fun hlam_not => ?_⟩
  -- Charpoly formula when `lam ∉ Fq`
  let Plam : Polynomial (Polynomial Fq) :=
    (minpoly Fq lam.1).map Polynomial.C - Polynomial.C (minpoly Fq α)
  have hPlam : (cyclicMatOfCoeffs (Fq := Fq) α ℓ r aLam).charpoly =
      Plam.map (Polynomial.mapRingHom (algebraMap Fq (frobField Fq k r))) := by
    rw [hmat, charpoly_diagShift hr.two_le]
    have hprod_k := minpoly_map_eq_prod_frob hr (dvd_mul_right r ℓ) hcop hk lam.2 hlam_not
    have hprod_kr : (minpoly Fq lam.1).map (algebraMap Fq (frobField Fq k r)) =
        ∏ i : Fin r, (Polynomial.X -
          Polynomial.C (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ) lam)) := by
      refine Polynomial.map_injective (frobField Fq k r).val.toRingHom Subtype.val_injective ?_
      rw [Polynomial.map_map, Polynomial.map_prod]
      have hcomp : (frobField Fq k r).val.toRingHom.comp (algebraMap Fq (frobField Fq k r)) =
          algebraMap Fq k := by ext c; rfl
      rw [hcomp, hprod_k]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [frobPowHom_apply]
    dsimp only [Plam, mAlpha]
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_map]
    congr 1
    have hcomp : (Polynomial.mapRingHom (algebraMap Fq (frobField Fq k r))).comp Polynomial.C =
        Polynomial.C.comp (algebraMap Fq (frobField Fq k r)) := by
      ext c; simp
    rw [hcomp, ← Polynomial.map_map, hprod_kr, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hPP : P = Plam := Polynomial.map_injective _
    (Polynomial.map_injective _ (algebraMap Fq (frobField Fq k r)).injective)
    (hP.symm.trans hPlam)
  rw [hrep.1, hPP]

lemma target_uEx_formulas {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {ℓ r : ℕ} (hℓ : Nat.Prime ℓ) (hr : Nat.Prime r) (hne : ℓ ≠ r)
    (hk : Fintype.card k = Fintype.card Fq ^ (r * ℓ))
    {α : k} (hα : α ^ (Fintype.card Fq ^ ℓ) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    (lam mu : frobField Fq k r) :
    let uEx : SkewPoly Fq k :=
      SkewPoly.C Fq lam.1 +
      phiT (Fq := Fq) α r * SkewPoly.C Fq mu.1 * (SkewPoly.tau Fq k) ^ ℓ +
      drinfeldPhi (Fq := Fq) α r (Polynomial.X ^ 2 + 1) * (SkewPoly.tau Fq k) ^ (2 * ℓ)
    ∃ hmem : uEx ∈ EndPhi Fq k α r,
      (r = 2 →
        let D2 : Polynomial Fq :=
          Polynomial.C (Algebra.norm Fq lam) +
          Polynomial.C (Algebra.trace Fq (frobField Fq k r) lam) *
            ((Polynomial.X : Polynomial Fq) ^ 2 + 1) * minpoly Fq α +
          ((Polynomial.X : Polynomial Fq) ^ 2 + 1) ^ 2 * (minpoly Fq α) ^ 2 -
          minpoly Fq α * (Polynomial.X : Polynomial Fq) ^ 2 * Polynomial.C (Algebra.norm Fq mu)
        ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
          algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
          ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
            (π ⟨uEx, hmem⟩).det = algebraMap (Polynomial Fq) R D2) ∧
      (r = 3 →
        let D3 : Polynomial Fq :=
          Polynomial.C (Algebra.norm Fq lam) +
          minpoly Fq α * (Polynomial.X : Polynomial Fq) ^ 3 * Polynomial.C (Algebra.norm Fq mu) +
          (minpoly Fq α) ^ 2 * ((Polynomial.X : Polynomial Fq) ^ 2 + 1) ^ 3 -
          minpoly Fq α * (Polynomial.X : Polynomial Fq) * ((Polynomial.X : Polynomial Fq) ^ 2 + 1) *
            Polynomial.C (Algebra.trace Fq (frobField Fq k r)
              (lam * mu ^ (Fintype.card Fq ^ ℓ)))
        ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
          algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
          ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
            (π ⟨uEx, hmem⟩).det = algebraMap (Polynomial Fq) R D3) ∧
      (3 ≤ r →
        let aEx : Fin r → Polynomial (frobField Fq k r) := fun j =>
          if j.1 = 0 then Polynomial.C lam
          else if j.1 = 1 then (Polynomial.X : Polynomial (frobField Fq k r)) * Polynomial.C mu
          else if j.1 = 2 then (Polynomial.X : Polynomial (frobField Fq k r)) ^ 2 + 1
          else 0
        ∃ D : Polynomial Fq,
          (cyclicMatOfCoeffs (Fq := Fq) α ℓ r aEx).det =
            D.map (algebraMap Fq (frobField Fq k r)) ∧
          ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
            algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
            ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
              (π ⟨uEx, hmem⟩).det = algebraMap (Polynomial Fq) R D) := by
  intro uEx
  have hα_frob : frobPow Fq k ℓ α = α := by rw [frobPow_apply]; exact hα
  have hcop : Nat.Coprime ℓ r := (hℓ.coprime_iff_not_dvd).mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp hd)
  have htau_mem : (SkewPoly.tau Fq k) ^ ℓ ∈ EndPhi Fq k α r :=
    skewPoly_tau_pow_mem_endPhi hα_frob
  have htau2_mem : (SkewPoly.tau Fq k) ^ (2 * ℓ) ∈ EndPhi Fq k α r :=
    skewPoly_tau_pow_mem_endPhi
      ((frobPow_eq_self_iff_dvd hℓ hα_frob hα_not (2 * ℓ)).mpr (dvd_mul_left ℓ 2))
  have hmem : uEx ∈ EndPhi Fq k α r := by
    dsimp only [uEx]
    refine (EndPhi Fq k α r).add_mem
      ((EndPhi Fq k α r).add_mem (skewPoly_C_mem_endPhi lam)
        ((EndPhi Fq k α r).mul_mem
          ((EndPhi Fq k α r).mul_mem phiT_mem_endPhi (skewPoly_C_mem_endPhi mu)) htau_mem))
      ((EndPhi Fq k α r).mul_mem (drinfeldPhiEnd (Fq := Fq) α r _).2 htau2_mem)
  have hphi_mu : phiT (Fq := Fq) α r * SkewPoly.C Fq mu.1 =
      evalPhiT (Fq := Fq) α r (Polynomial.X * Polynomial.C mu) := by
    rw [evalPhiT_mul, evalPhiT_X, evalPhiT_C]
  have hphi_X2 : drinfeldPhi (Fq := Fq) α r (Polynomial.X ^ 2 + 1) =
      evalPhiT (Fq := Fq) α r (Polynomial.X ^ 2 + 1) := by
    rw [← evalPhiT_map_eq_drinfeldPhi]
    simp
  refine ⟨hmem, ?_, ?_, ?_⟩
  · -- Case `r = 2`
    intro hr2
    subst hr2
    intro D2
    let mAlpha : Polynomial (frobField Fq k 2) :=
      (minpoly Fq α).map (algebraMap Fq (frobField Fq k 2))
    let a2 : Fin 2 → Polynomial (frobField Fq k 2) := fun j =>
      if j.1 = 0 then Polynomial.C lam + (Polynomial.X ^ 2 + 1) * mAlpha
      else Polynomial.X * Polynomial.C mu
    have hu2 : uEx = ∑ j : Fin 2, evalPhiT (Fq := Fq) α 2 (a2 j) *
        (SkewPoly.tau Fq k) ^ (j.1 * ℓ) := by
      rw [Fin.sum_univ_two]
      dsimp only [uEx, a2]
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, zero_mul, one_mul, pow_zero,
        mul_one]
      rw [evalPhiT_add, evalPhiT_C, evalPhiT_mul, ← hphi_X2, evalPhiT_map_eq_drinfeldPhi,
        drinfeldPhi_minpoly_eq_tau_pow hℓ hr hne hk hα hα_not, ← hphi_mu]
      abel
    have hmem2 := sum_evalPhiT_tau_mem_endPhi hℓ hα hα_not a2
    let σ1 := frobPowHom (Fq := Fq) (k := k) 2 ℓ
    have hσ0 : frobPowHom (Fq := Fq) (k := k) 2 0 = RingHom.id _ := by ext x; rfl
    have hσ1_m : mAlpha.map σ1 = mAlpha := by
      dsimp only [mAlpha]; rw [Polynomial.map_map]; congr 1; ext x; simp [σ1, frobPowHom_algebraMap]
    have hdet2 : (cyclicMatOfCoeffs (Fq := Fq) α ℓ 2 a2).det =
        D2.map (algebraMap Fq (frobField Fq k 2)) := by
      rw [Matrix.det_fin_two]
      have h00 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 2 a2 0 0 =
          Polynomial.C lam + (Polynomial.X ^ 2 + 1) * mAlpha := by
        simp [cyclicMatOfCoeffs, a2, hσ0]
      have h01 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 2 a2 0 1 =
          Polynomial.X * Polynomial.C mu := by
        simp [cyclicMatOfCoeffs, a2, hσ0]
      have h10 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 2 a2 1 0 =
          mAlpha * (Polynomial.X * Polynomial.C (σ1 mu)) := by
        simp [cyclicMatOfCoeffs, a2, σ1, mAlpha]
      have h11 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 2 a2 1 1 =
          Polynomial.C (σ1 lam) + (Polynomial.X ^ 2 + 1) * mAlpha := by
        simp [cyclicMatOfCoeffs, a2, σ1, mAlpha, hσ1_m]
      rw [h00, h01, h10, h11]
      have hnorm_lam : algebraMap Fq (frobField Fq k 2) (Algebra.norm Fq lam) = lam * σ1 lam := by
        rw [algebraMap_norm_eq_prod_frobPowHom hr.pos (dvd_mul_right 2 ℓ) hcop hk lam,
          Fin.prod_univ_two]
        simp [hσ0, σ1]
      have htrace_lam : algebraMap Fq (frobField Fq k 2)
          (Algebra.trace Fq (frobField Fq k 2) lam) = lam + σ1 lam := by
        rw [algebraMap_trace_eq_sum_frobPowHom hr.pos (dvd_mul_right 2 ℓ) hcop hk lam,
          Fin.sum_univ_two]
        simp [hσ0, σ1]
      have hnorm_mu : algebraMap Fq (frobField Fq k 2) (Algebra.norm Fq mu) = mu * σ1 mu := by
        rw [algebraMap_norm_eq_prod_frobPowHom hr.pos (dvd_mul_right 2 ℓ) hcop hk mu,
          Fin.prod_univ_two]
        simp [hσ0, σ1]
      dsimp only [D2]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_one]
      rw [hnorm_lam, htrace_lam, hnorm_mu, map_mul, map_add, map_mul]
      change _ = _
      dsimp only [mAlpha]
      ring
    obtain ⟨P2, D2', hP2, hD2'⟩ := cyclicMatOfCoeffs_descent hℓ hr hne (α := α) a2
    have hEqD : D2' = D2 := Polynomial.map_injective _ (algebraMap Fq (frobField Fq k 2)).injective
      (hD2'.symm.trans hdet2)
    subst hEqD
    intro R _ _ _ hM_R π
    have hrep := repr_charpoly_and_det_eq hℓ hr hne hk hα hα_not a2 hmem2 P2 D2 hP2 hD2' R hM_R π
    have hπeq : π ⟨uEx, hmem⟩ = π ⟨_, hmem2⟩ := by congr 1; exact Subtype.ext hu2
    rw [hπeq]
    exact hrep.2
  · -- Case `r = 3`
    intro hr3
    subst hr3
    intro D3
    let mAlpha : Polynomial (frobField Fq k 3) :=
      (minpoly Fq α).map (algebraMap Fq (frobField Fq k 3))
    let a3 : Fin 3 → Polynomial (frobField Fq k 3) := fun j =>
      if j.1 = 0 then Polynomial.C lam
      else if j.1 = 1 then Polynomial.X * Polynomial.C mu
      else Polynomial.X ^ 2 + 1
    have hu3 : uEx = ∑ j : Fin 3, evalPhiT (Fq := Fq) α 3 (a3 j) *
        (SkewPoly.tau Fq k) ^ (j.1 * ℓ) := by
      rw [Fin.sum_univ_three]
      dsimp only [uEx, a3]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, one_ne_zero, zero_mul,
        one_mul, pow_zero, mul_one, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      rw [evalPhiT_C, ← hphi_mu, ← hphi_X2]
    have hmem3 := sum_evalPhiT_tau_mem_endPhi hℓ hα hα_not a3
    let σ1 := frobPowHom (Fq := Fq) (k := k) 3 ℓ
    let σ2 := frobPowHom (Fq := Fq) (k := k) 3 (2 * ℓ)
    have hσ0 : frobPowHom (Fq := Fq) (k := k) 3 0 = RingHom.id _ := by ext x; rfl
    have hdet3 : (cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3).det =
        D3.map (algebraMap Fq (frobField Fq k 3)) := by
      rw [Matrix.det_fin_three]
      have h00 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 0 0 = Polynomial.C lam := by
        simp [cyclicMatOfCoeffs, a3, hσ0]
      have h01 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 0 1 = Polynomial.X * Polynomial.C mu := by
        simp [cyclicMatOfCoeffs, a3, hσ0]
      have h02 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 0 2 = Polynomial.X ^ 2 + 1 := by
        simp [cyclicMatOfCoeffs, a3, hσ0]
      have h10 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 1 0 = mAlpha * (Polynomial.X ^ 2 + 1) := by
        simp [cyclicMatOfCoeffs, a3, mAlpha]
      have h11 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 1 1 = Polynomial.C (σ1 lam) := by
        simp [cyclicMatOfCoeffs, a3, σ1]
      have h12 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 1 2 =
          Polynomial.X * Polynomial.C (σ1 mu) := by
        simp [cyclicMatOfCoeffs, a3, σ1]
      have h20 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 2 0 =
          mAlpha * (Polynomial.X * Polynomial.C (σ2 mu)) := by
        simp [cyclicMatOfCoeffs, a3, σ2, mAlpha]
      have h21 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 2 1 = mAlpha * (Polynomial.X ^ 2 + 1) := by
        simp [cyclicMatOfCoeffs, a3, mAlpha]
      have h22 : cyclicMatOfCoeffs (Fq := Fq) α ℓ 3 a3 2 2 = Polynomial.C (σ2 lam) := by
        simp [cyclicMatOfCoeffs, a3, σ2]
      rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
      have hnorm_lam : algebraMap Fq (frobField Fq k 3) (Algebra.norm Fq lam) =
          lam * σ1 lam * σ2 lam := by
        rw [algebraMap_norm_eq_prod_frobPowHom hr.pos (dvd_mul_right 3 ℓ) hcop hk lam,
          Fin.prod_univ_three]
        simp [hσ0, σ1, σ2]
      have hnorm_mu : algebraMap Fq (frobField Fq k 3) (Algebra.norm Fq mu) =
          mu * σ1 mu * σ2 mu := by
        rw [algebraMap_norm_eq_prod_frobPowHom hr.pos (dvd_mul_right 3 ℓ) hcop hk mu,
          Fin.prod_univ_three]
        simp [hσ0, σ1, σ2]
      have hmu_pow : mu ^ (Fintype.card Fq ^ ℓ) = σ1 mu := by
        apply Subtype.ext
        rw [Subalgebra.coe_pow, frobPowHom_apply, frobPow_apply]
      have hσ1_σ1 : σ1 (σ1 mu) = σ2 mu := by
        dsimp only [σ1, σ2]
        rw [frobPowHom_comp, two_mul]
      have hσ2_σ1 : σ2 (σ1 mu) = mu := by
        dsimp only [σ1, σ2]
        rw [frobPowHom_comp, show 2 * ℓ + ℓ = 3 * ℓ by omega]
        have hm := frobPowHom_mod 3 (3 * ℓ) mu
        rw [Nat.mul_mod_right] at hm
        exact hm.symm.trans (Subtype.ext rfl)
      have htrace_lm : algebraMap Fq (frobField Fq k 3)
          (Algebra.trace Fq (frobField Fq k 3) (lam * mu ^ (Fintype.card Fq ^ ℓ))) =
          lam * σ1 mu + σ1 lam * σ2 mu + σ2 lam * mu := by
        rw [hmu_pow, algebraMap_trace_eq_sum_frobPowHom hr.pos (dvd_mul_right 3 ℓ) hcop hk,
          Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, hσ0,
          RingHom.id_apply, map_mul]
        change lam * σ1 mu + σ1 lam * σ1 (σ1 mu) + σ2 lam * σ2 (σ1 mu) = _
        rw [hσ1_σ1, hσ2_σ1]
      dsimp only [D3]
      simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, Polynomial.map_one]
      rw [hnorm_lam, hnorm_mu, htrace_lm]
      simp only [map_add, map_mul]
      dsimp only [mAlpha]
      ring
    obtain ⟨P3, D3', hP3, hD3'⟩ := cyclicMatOfCoeffs_descent hℓ hr hne (α := α) a3
    have hEqD : D3' = D3 := Polynomial.map_injective _ (algebraMap Fq (frobField Fq k 3)).injective
      (hD3'.symm.trans hdet3)
    subst hEqD
    intro R _ _ _ hM_R π
    have hrep := repr_charpoly_and_det_eq hℓ hr hne hk hα hα_not a3 hmem3 P3 D3 hP3 hD3' R hM_R π
    have hπeq : π ⟨uEx, hmem⟩ = π ⟨_, hmem3⟩ := by congr 1; exact Subtype.ext hu3
    rw [hπeq]
    exact hrep.2
  · -- General case `3 ≤ r`
    intro hr3
    intro aEx
    have hu_ex : uEx = ∑ j : Fin r, evalPhiT (Fq := Fq) α r (aEx j) *
        (SkewPoly.tau Fq k) ^ (j.1 * ℓ) := by
      let s012 : Finset (Fin r) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
      have hsub : ∑ j : Fin r, evalPhiT (Fq := Fq) α r (aEx j) *
            (SkewPoly.tau Fq k) ^ (j.1 * ℓ) =
          ∑ j ∈ s012, evalPhiT (Fq := Fq) α r (aEx j) *
            (SkewPoly.tau Fq k) ^ (j.1 * ℓ) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
        have h0 : j.1 ≠ 0 := fun h => hnot (by
          have hj : j = ⟨0, by omega⟩ := Fin.ext h
          simp [s012, hj])
        have h1 : j.1 ≠ 1 := fun h => hnot (by
          have hj : j = ⟨1, by omega⟩ := Fin.ext h
          simp [s012, hj])
        have h2 : j.1 ≠ 2 := fun h => hnot (by
          have hj : j = ⟨2, by omega⟩ := Fin.ext h
          simp [s012, hj])
        simp [aEx, h0, h1, h2, evalPhiT_zero]
      rw [hsub]
      have h01 : (⟨0, by omega⟩ : Fin r) ∉ ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin r)) := by
        simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin r) ∉ ({⟨2, by omega⟩} : Finset (Fin r)) := by
        simp [Fin.ext_iff]
      dsimp only [s012]
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
      dsimp only [uEx, aEx]
      simp only [↓reduceIte, one_ne_zero, zero_mul, one_mul, pow_zero, mul_one,
        show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      rw [evalPhiT_C, ← hphi_mu, ← hphi_X2, add_assoc]
    have hmem_ex := sum_evalPhiT_tau_mem_endPhi hℓ hα hα_not aEx
    obtain ⟨P, D, hP, hD⟩ := cyclicMatOfCoeffs_descent hℓ hr hne (α := α) aEx
    refine ⟨D, hD, fun R _ _ _ hM_R π => ?_⟩
    have hrep := repr_charpoly_and_det_eq hℓ hr hne hk hα hα_not aEx hmem_ex P D hP hD R hM_R π
    have hπeq : π ⟨uEx, hmem⟩ = π ⟨_, hmem_ex⟩ := by congr 1; exact Subtype.ext hu_ex
    rw [hπeq]
    exact hrep.2

/-! ### Section 7: `p`-adic completion domain property and freeness of `T_p(φ)` -/

lemma evalLin_zero_arg {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u : SkewPoly Fq k) : evalLin u (0 : AlgebraicClosure k) = 0 := by
  unfold evalLin
  have h0 : ∀ i : ℕ, (0 : AlgebraicClosure k) ^ (Fintype.card Fq ^ i) = 0 := fun i =>
    zero_pow (pow_ne_zero i Fintype.card_pos.ne')
  simp [h0]

lemma evalLin_add_arg {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u : SkewPoly Fq k) (x y : AlgebraicClosure k) :
    evalLin u (x + y) = evalLin u x + evalLin u y := by
  letI : Algebra Fq (AlgebraicClosure k) :=
    RingHom.toAlgebra ((algebraMap k (AlgebraicClosure k)).comp (algebraMap Fq k))
  unfold evalLin
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [← frobPow_apply (Fq := Fq), map_add, frobPow_apply, frobPow_apply, mul_add]

lemma evalLin_neg_arg {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u : SkewPoly Fq k) (x : AlgebraicClosure k) :
    evalLin u (-x) = -evalLin u x := by
  have h := evalLin_add_arg u x (-x)
  rw [add_neg_cancel, evalLin_zero_arg] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma evalLin_zero_op {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (x : AlgebraicClosure k) : evalLin (0 : SkewPoly Fq k) x = 0 := by
  unfold evalLin
  rw [skewPoly_toFinsupp_zero, Finsupp.sum_zero_index]

lemma evalLin_one {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (x : AlgebraicClosure k) : evalLin (1 : SkewPoly Fq k) x = x := by
  unfold evalLin
  rw [skewPoly_toFinsupp_one, Finsupp.sum_single_index (by simp)]
  simp

lemma evalLin_C {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (c : k) (x : AlgebraicClosure k) :
    evalLin (SkewPoly.C Fq c) x = algebraMap k (AlgebraicClosure k) c * x := by
  unfold evalLin
  rw [skewPoly_toFinsupp_C, Finsupp.sum_single_index (by simp)]
  simp

lemma evalLin_add_op {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u v : SkewPoly Fq k) (x : AlgebraicClosure k) :
    evalLin (u + v) x = evalLin u x + evalLin v x := by
  unfold evalLin
  rw [skewPoly_toFinsupp_add, Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by simp [map_add, add_mul])]

lemma evalLin_sub_op {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u v : SkewPoly Fq k) (x : AlgebraicClosure k) :
    evalLin (u - v) x = evalLin u x - evalLin v x := by
  have h := evalLin_add_op (u - v) v x
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma evalLin_mul {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u v : SkewPoly Fq k) (x : AlgebraicClosure k) :
    evalLin (u * v) x = evalLin u (evalLin v x) := by
  letI : Algebra Fq (AlgebraicClosure k) :=
    RingHom.toAlgebra ((algebraMap k (AlgebraicClosure k)).comp (algebraMap Fq k))
  have hfrob_sum : ∀ (i : ℕ) (f : ℕ →₀ k) (g : ℕ → k → AlgebraicClosure k),
      frobPow Fq (AlgebraicClosure k) i (f.sum g) =
        f.sum fun j b => frobPow Fq (AlgebraicClosure k) i (g j b) := by
    intro i f g; unfold Finsupp.sum; exact map_sum (frobPow Fq (AlgebraicClosure k) i) _ _
  change ((u.toFinsupp.sum fun i a =>
      v.toFinsupp.sum fun j b =>
        Finsupp.single (i + j) (a * frobPow Fq k i b)).sum fun m d =>
      algebraMap k (AlgebraicClosure k) d * x ^ (Fintype.card Fq ^ m)) =
    u.toFinsupp.sum fun i a =>
      algebraMap k (AlgebraicClosure k) a *
        (v.toFinsupp.sum fun j b =>
          algebraMap k (AlgebraicClosure k) b * x ^ (Fintype.card Fq ^ j)) ^
            (Fintype.card Fq ^ i)
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
  rw [← frobPow_apply (Fq := Fq), hfrob_sum, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  simp only [frobPow_apply, map_mul, mul_pow, ← pow_mul, ← pow_add, map_pow, mul_assoc,
    add_comm i j]

lemma irred_natDegree_pos {Fq : Type} [Field Fq] {p : Polynomial Fq} (hp : Irreducible p) :
    0 < p.natDegree := by
  by_contra h
  have h0 : p.natDegree = 0 := by omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hc0 : p.coeff 0 ≠ 0 := by
    intro hz; rw [hC, hz, Polynomial.C_0] at hp; exact hp.ne_zero rfl
  have hu : IsUnit p := by
    rw [hC]
    exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (p.coeff 0)⁻¹, by
      rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
  exact hp.not_isUnit hu

lemma adicCompletion_evalₐ_of_eq_mk {Fq : Type} [Field Fq]
    (p : Polynomial Fq) (n : ℕ) (f : Polynomial Fq) :
    AdicCompletion.evalₐ (Ideal.span {p}) n
      (algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) f) =
      Ideal.Quotient.mk ((Ideal.span {p}) ^ n) f :=
  AlgHom.commutes (AdicCompletion.evalₐ (Ideal.span {p}) n) f

lemma adicCompletion_evalOneₐ_of_eq_mk {Fq : Type} [Field Fq]
    (p : Polynomial Fq) (f : Polynomial Fq) :
    AdicCompletion.evalOneₐ (Ideal.span {p})
      (algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) f) =
      Ideal.Quotient.mk (Ideal.span {p}) f :=
  AlgHom.commutes (AdicCompletion.evalOneₐ (Ideal.span {p})) f

lemma ideal_quotient_mk_pow_eq_zero_iff {Fq : Type} [Field Fq]
    (p : Polynomial Fq) (n : ℕ) (f : Polynomial Fq) :
    Ideal.Quotient.mk ((Ideal.span {p}) ^ n) f = 0 ↔ p ^ n ∣ f := by
  rw [Ideal.span_singleton_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma ideal_quotient_mk_out {Fq : Type} [Field Fq] {J : Ideal (Polynomial Fq)}
    (q : Polynomial Fq ⧸ J) : Ideal.Quotient.mk J (Quotient.out q) = q :=
  Quotient.out_eq q

lemma adicCompletion_evalₐ_factor {Fq : Type} [Field Fq]
    (p : Polynomial Fq) {m n : ℕ} (hmn : m ≤ n)
    (c : AdicCompletion (Ideal.span {p}) (Polynomial Fq)) (f : Polynomial Fq)
    (hf : AdicCompletion.evalₐ (Ideal.span {p}) n c = Ideal.Quotient.mk ((Ideal.span {p}) ^ n) f) :
    AdicCompletion.evalₐ (Ideal.span {p}) m c = Ideal.Quotient.mk ((Ideal.span {p}) ^ m) f := by
  let I := Ideal.span {p}
  have hle_n : I ^ n ≤ I ^ n • (⊤ : Ideal (Polynomial Fq)) := by simp
  have hle_m : I ^ m • (⊤ : Ideal (Polynomial Fq)) ≤ I ^ m := by simp
  have hle : I ^ n • (⊤ : Ideal (Polynomial Fq)) ≤ I ^ m • (⊤ : Ideal (Polynomial Fq)) :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)
  have h1 : AdicCompletion.eval I (Polynomial Fq) n c =
      Ideal.Quotient.mk (I ^ n • (⊤ : Ideal (Polynomial Fq))) f := by
    rw [← AdicCompletion.factor_evalₐ_eq_eval I c hle_n, hf, Ideal.Quotient.factor_mk]
  have h2 : AdicCompletion.eval I (Polynomial Fq) m c =
      Ideal.Quotient.mk (I ^ m • (⊤ : Ideal (Polynomial Fq))) f := by
    have htr : Submodule.factor hle (AdicCompletion.eval I (Polynomial Fq) n c) =
        AdicCompletion.eval I (Polynomial Fq) m c := c.property hmn
    rw [← htr, h1]; rfl
  rw [← AdicCompletion.factor_eval_eq_evalₐ I c hle_m, h2]; rfl

lemma adicCompletion_algebraMap_injective {Fq : Type} [Field Fq]
    {p : Polynomial Fq} (hp_irred : Irreducible p) :
    Function.Injective
      (algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq))) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hf0
  have hdvd : ∀ n : ℕ, p ^ n ∣ f := by
    intro n
    have h1 := congrArg (AdicCompletion.evalₐ (Ideal.span {p}) n) hf
    rw [adicCompletion_evalₐ_of_eq_mk, map_zero] at h1
    exact (ideal_quotient_mk_pow_eq_zero_iff p n f).mp h1
  have hp_pos : 0 < p.natDegree := irred_natDegree_pos hp_irred
  have hp_ne : p ≠ 0 := hp_irred.ne_zero
  have hle := Polynomial.natDegree_le_of_dvd (hdvd (f.natDegree + 1)) hf0
  rw [Polynomial.natDegree_pow] at hle
  have hge : f.natDegree + 1 ≤ (f.natDegree + 1) * p.natDegree :=
    Nat.le_mul_of_pos_right _ hp_pos
  omega

lemma adicCompletion_evalₐ_zero {Fq : Type} [Field Fq] (p : Polynomial Fq)
    (z : AdicCompletion (Ideal.span {p}) (Polynomial Fq)) :
    AdicCompletion.evalₐ (Ideal.span {p}) 0 z = 0 := by
  rw [← ideal_quotient_mk_out (AdicCompletion.evalₐ (Ideal.span {p}) 0 z),
    Ideal.Quotient.eq_zero_iff_mem]
  have hmem : ∀ u : Polynomial Fq, u ∈ (Ideal.span {p}) ^ 0 := fun u => by
    rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  exact hmem _

lemma adicCompletion_isDomain {Fq : Type} [Field Fq]
    {p : Polynomial Fq} (hp_irred : Irreducible p) :
    IsDomain (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) := by
  classical
  let I := Ideal.span {p}
  let Rp := AdicCompletion I (Polynomial Fq)
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irred
  have hinj := adicCompletion_algebraMap_injective hp_irred
  have hNontriv : Nontrivial Rp := ⟨⟨algebraMap (Polynomial Fq) Rp 1, algebraMap (Polynomial Fq) Rp 0,
    fun h => one_ne_zero (hinj h)⟩⟩
  have hNZD : NoZeroDivisors Rp := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hboth
    rw [not_or] at hboth
    rcases hboth with ⟨hx, hy⟩
    have hex_x : ∃ n : ℕ, AdicCompletion.evalₐ I n x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (AdicCompletion.ext_evalₐ fun n => by rw [hall n, map_zero])
    have hex_y : ∃ n : ℕ, AdicCompletion.evalₐ I n y ≠ 0 := by
      by_contra hall; push Not at hall
      exact hy (AdicCompletion.ext_evalₐ fun n => by rw [hall n, map_zero])
    let a := Nat.find hex_x
    let b := Nat.find hex_y
    have ha_ne : AdicCompletion.evalₐ I a x ≠ 0 := Nat.find_spec hex_x
    have hb_ne : AdicCompletion.evalₐ I b y ≠ 0 := Nat.find_spec hex_y
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0] at ha_ne
      exact ha_ne (adicCompletion_evalₐ_zero p x)
    have hb_pos : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0] at hb_ne
      exact hb_ne (adicCompletion_evalₐ_zero p y)
    have ha_prev : AdicCompletion.evalₐ I (a - 1) x = 0 := by
      by_contra hne; exact Nat.find_min hex_x (by omega) hne
    have hb_prev : AdicCompletion.evalₐ I (b - 1) y = 0 := by
      by_contra hne; exact Nat.find_min hex_y (by omega) hne
    let N := a + b - 1
    let f : Polynomial Fq := Quotient.out (AdicCompletion.evalₐ I N x)
    let g : Polynomial Fq := Quotient.out (AdicCompletion.evalₐ I N y)
    have hfN : AdicCompletion.evalₐ I N x = Ideal.Quotient.mk (I ^ N) f :=
      (ideal_quotient_mk_out _).symm
    have hgN : AdicCompletion.evalₐ I N y = Ideal.Quotient.mk (I ^ N) g :=
      (ideal_quotient_mk_out _).symm
    have hf_dvd : p ^ (a - 1) ∣ f := by
      have h1 := adicCompletion_evalₐ_factor p (by omega : a - 1 ≤ N) x f hfN
      rw [ha_prev] at h1
      exact (ideal_quotient_mk_pow_eq_zero_iff p (a - 1) f).mp h1.symm
    have hf_ndvd : ¬ p ^ a ∣ f := by
      intro hd
      have h1 := adicCompletion_evalₐ_factor p (by omega : a ≤ N) x f hfN
      rw [(ideal_quotient_mk_pow_eq_zero_iff p a f).mpr hd] at h1
      exact ha_ne h1
    have hg_dvd : p ^ (b - 1) ∣ g := by
      have h1 := adicCompletion_evalₐ_factor p (by omega : b - 1 ≤ N) y g hgN
      rw [hb_prev] at h1
      exact (ideal_quotient_mk_pow_eq_zero_iff p (b - 1) g).mp h1.symm
    have hg_ndvd : ¬ p ^ b ∣ g := by
      intro hd
      have h1 := adicCompletion_evalₐ_factor p (by omega : b ≤ N) y g hgN
      rw [(ideal_quotient_mk_pow_eq_zero_iff p b g).mpr hd] at h1
      exact hb_ne h1
    rcases hf_dvd with ⟨f', hf_eq⟩
    rcases hg_dvd with ⟨g', hg_eq⟩
    have hf'_ndvd : ¬ p ∣ f' := by
      intro ⟨u, hu⟩
      apply hf_ndvd
      refine ⟨u, ?_⟩
      rw [hf_eq, hu, ← mul_assoc, ← pow_succ, show a - 1 + 1 = a by omega]
    have hg'_ndvd : ¬ p ∣ g' := by
      intro ⟨u, hu⟩
      apply hg_ndvd
      refine ⟨u, ?_⟩
      rw [hg_eq, hu, ← mul_assoc, ← pow_succ, show b - 1 + 1 = b by omega]
    have hfg_dvd : p ^ N ∣ (p ^ (a - 1) * f') * (p ^ (b - 1) * g') := by
      have h1 : AdicCompletion.evalₐ I N (x * y) = 0 := by rw [hxy, map_zero]
      rw [map_mul, hfN, hgN, ← map_mul, hf_eq, hg_eq] at h1
      exact (ideal_quotient_mk_pow_eq_zero_iff p N _).mp h1
    rcases hfg_dvd with ⟨w, hw⟩
    have hpowN : p ^ N = p ^ (a - 1 + (b - 1)) * p := by
      rw [← pow_succ, show a - 1 + (b - 1) + 1 = N by omega]
    have hmul_eq : p ^ (a - 1 + (b - 1)) * (f' * g') = p ^ (a - 1 + (b - 1)) * (p * w) := by
      calc p ^ (a - 1 + (b - 1)) * (f' * g')
          = (p ^ (a - 1) * f') * (p ^ (b - 1) * g') := by rw [pow_add]; ring
        _ = p ^ N * w := hw
        _ = p ^ (a - 1 + (b - 1)) * (p * w) := by rw [hpowN]; ring
    have hcancel : f' * g' = p * w :=
      mul_left_cancel₀ (pow_ne_zero _ hp_irred.ne_zero) hmul_eq
    have hp_fg : p ∣ f' * g' := ⟨w, hcancel⟩
    rcases hp_prime.dvd_or_dvd hp_fg with hf' | hg'
    · exact hf'_ndvd hf'
    · exact hg'_ndvd hg'
  exact NoZeroDivisors.to_isDomain Rp

lemma adicCompletion_exists_mul_pow_of_evalₐ_eq_zero {Fq : Type} [Field Fq]
    {p : Polynomial Fq} (hp_ne : p ≠ 0) (k : ℕ)
    (x : AdicCompletion (Ideal.span {p}) (Polynomial Fq))
    (hx : AdicCompletion.evalₐ (Ideal.span {p}) k x = 0) :
    ∃ y : AdicCompletion (Ideal.span {p}) (Polynomial Fq),
      x = algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) (p ^ k) * y := by
  classical
  let I := Ideal.span {p}
  let lift : ℕ → Polynomial Fq := fun n => Quotient.out (AdicCompletion.evalₐ I (n + k) x)
  have hlift_eq : ∀ n : ℕ, AdicCompletion.evalₐ I (n + k) x =
      Ideal.Quotient.mk (I ^ (n + k)) (lift n) := fun n => (Quotient.out_eq _).symm
  have hlift_dvd : ∀ n : ℕ, p ^ k ∣ lift n := by
    intro n
    have h1 := adicCompletion_evalₐ_factor p (Nat.le_add_left k n) x (lift n) (hlift_eq n)
    rw [hx] at h1
    exact (ideal_quotient_mk_pow_eq_zero_iff p k (lift n)).mp h1.symm
  choose g hg using hlift_dvd
  have hcauchy : ∀ n : ℕ, g n ≡ g (n + 1) [SMOD (I ^ n • (⊤ : Submodule (Polynomial Fq) (Polynomial Fq)))] := by
    intro n
    rw [SModEq.sub_mem]
    have htop : (I ^ n • (⊤ : Submodule (Polynomial Fq) (Polynomial Fq))) = I ^ n := by
      ext z; simp
    rw [htop, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have h1 := adicCompletion_evalₐ_factor p (by omega : n + k ≤ n + 1 + k) x (lift (n + 1))
      (hlift_eq (n + 1))
    rw [hlift_eq n] at h1
    have hsub0 : Ideal.Quotient.mk (I ^ (n + k)) (lift n - lift (n + 1)) = 0 := by
      rw [map_sub, h1, sub_self]
    have hdvd := (ideal_quotient_mk_pow_eq_zero_iff p (n + k) _).mp hsub0
    rcases hdvd with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hmul : p ^ k * (g n - g (n + 1)) = p ^ k * (p ^ n * w) := by
      calc p ^ k * (g n - g (n + 1)) = lift n - lift (n + 1) := by rw [hg n, hg (n + 1)]; ring
        _ = p ^ (n + k) * w := hw
        _ = p ^ k * (p ^ n * w) := by rw [pow_add]; ring
    exact mul_left_cancel₀ (pow_ne_zero k hp_ne) hmul
  let ySeq : AdicCompletion.AdicCauchySequence (Ideal.span {p}) (Polynomial Fq) :=
    ⟨g, (AdicCompletion.isAdicCauchy_iff (Ideal.span {p}) (Polynomial Fq) g).mpr hcauchy⟩
  let y : AdicCompletion (Ideal.span {p}) (Polynomial Fq) :=
    AdicCompletion.mkₐ (Ideal.span {p}) ySeq
  refine ⟨y, AdicCompletion.ext_evalₐ fun n => ?_⟩
  have h1 := adicCompletion_evalₐ_factor p (Nat.le_add_right n k) x (lift n) (hlift_eq n)
  rw [h1, map_mul, adicCompletion_evalₐ_of_eq_mk]
  have hy_n : AdicCompletion.evalₐ (Ideal.span {p}) n y =
      Ideal.Quotient.mk ((Ideal.span {p}) ^ n) (g n) :=
    AdicCompletion.evalₐ_mkₐ (Ideal.span {p}) n ySeq
  rw [hy_n, ← map_mul, hg n]

/-- Linearized polynomial in `(AlgebraicClosure k)[X]` associated to `u ∈ k{τ}`. -/
noncomputable def linPoly {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u : SkewPoly Fq k) : Polynomial (AlgebraicClosure k) :=
  u.toFinsupp.sum fun i c =>
    Polynomial.monomial (Fintype.card Fq ^ i) (algebraMap k (AlgebraicClosure k) c)

lemma linPoly_eval {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u : SkewPoly Fq k) (x : AlgebraicClosure k) :
    (linPoly u).eval x = evalLin u x := by
  unfold linPoly evalLin Finsupp.sum
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_monomial]

lemma linPoly_natDegree {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {u : SkewPoly Fq k} (hu : u ≠ 0) :
    (linPoly u).natDegree = Fintype.card Fq ^ skewDeg u := by
  set q := Fintype.card Fq
  have hq : 1 < q := Fintype.one_lt_card
  set d := skewDeg u
  have hd_mem : d ∈ u.toFinsupp.support :=
    Finsupp.mem_support_iff.mpr (toFinsupp_skewDeg_ne_zero hu)
  have hcoeff_eq : ∀ m : ℕ, (linPoly u).coeff m =
      ∑ i ∈ u.toFinsupp.support,
        if q ^ i = m then algebraMap k (AlgebraicClosure k) (u.toFinsupp i) else 0 := by
    intro m
    unfold linPoly Finsupp.sum
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_monomial]
  have hpow_inj : Function.Injective (fun i : ℕ => q ^ i) := Nat.pow_right_injective hq
  have hcoeff_top : (linPoly u).coeff (q ^ d) ≠ 0 := by
    rw [hcoeff_eq, Finset.sum_eq_single d]
    · rw [if_pos rfl]
      intro h0
      exact toFinsupp_skewDeg_ne_zero hu ((algebraMap k (AlgebraicClosure k)).injective (by
        rw [map_zero]; exact h0))
    · intro i _ hne
      rw [if_neg (fun eq => hne (hpow_inj eq))]
    · intro hnot; exact absurd hd_mem hnot
  have hle : (linPoly u).natDegree ≤ q ^ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff_eq]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ d := Finset.le_sup (f := id) hi
    have hpow_lt : q ^ i < m := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hi_le) hm
    rw [if_neg (ne_of_lt hpow_lt)]
  exact Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hcoeff_top

lemma linPoly_separable {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {u : SkewPoly Fq k} (h0 : u.toFinsupp 0 ≠ 0) :
    (linPoly u).Separable := by
  set q := Fintype.card Fq
  have hq0_Fq : (q : Fq) = 0 := FiniteField.cast_card_eq_zero Fq
  have hq0_L : (q : AlgebraicClosure k) = 0 := by
    have h1 : ((algebraMap k (AlgebraicClosure k)).comp (algebraMap Fq k)) (q : Fq) = 0 := by
      rw [hq0_Fq, map_zero]
    simpa [map_natCast] using h1
  have hderiv : Polynomial.derivative (linPoly u) =
      Polynomial.C (algebraMap k (AlgebraicClosure k) (u.toFinsupp 0)) := by
    unfold linPoly Finsupp.sum
    rw [map_sum]
    by_cases hmem0 : (0 : ℕ) ∈ u.toFinsupp.support
    · rw [Finset.sum_eq_single 0]
      · simp [Polynomial.derivative_monomial]
      · intro i _ hi0
        rw [Polynomial.derivative_monomial]
        have hcast0 : ((q ^ i : ℕ) : AlgebraicClosure k) = 0 := by
          rw [Nat.cast_pow, hq0_L, zero_pow hi0]
        rw [hcast0, mul_zero, Polynomial.monomial_zero_right]
      · intro hnot; exact absurd hmem0 hnot
    · exact absurd (Finsupp.notMem_support_iff.mp hmem0) h0
  rw [Polynomial.Separable, hderiv]
  have hc0 : algebraMap k (AlgebraicClosure k) (u.toFinsupp 0) ≠ 0 := fun h =>
    h0 ((algebraMap k (AlgebraicClosure k)).injective (by rw [RingHom.map_zero]; exact h))
  exact ⟨0, Polynomial.C (algebraMap k (AlgebraicClosure k) (u.toFinsupp 0))⁻¹, by
    rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc0, map_one]⟩

lemma evalLin_surjective {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {u : SkewPoly Fq k} (hu : u ≠ 0) (hdeg : 0 < skewDeg u) :
    Function.Surjective (evalLin u) := by
  intro y
  let f : Polynomial (AlgebraicClosure k) := linPoly u - Polynomial.C y
  have hf_deg : f.natDegree = Fintype.card Fq ^ skewDeg u := by
    have hlt : (Polynomial.C y).natDegree < (linPoly u).natDegree := by
      rw [Polynomial.natDegree_C, linPoly_natDegree hu]
      exact pow_pos Fintype.card_pos _
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans (linPoly_natDegree hu)
  have hf_ne_deg : f.degree ≠ 0 := by
    have hpos : 0 < f.natDegree := by
      rw [hf_deg]
      have hq : 1 < Fintype.card Fq := Fintype.one_lt_card
      exact lt_trans Nat.zero_lt_one (by
        calc 1 = Fintype.card Fq ^ 0 := (pow_zero _).symm
          _ < Fintype.card Fq ^ skewDeg u := Nat.pow_lt_pow_right hq hdeg)
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f hf_ne_deg
  refine ⟨x, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_sub, linPoly_eval, Polynomial.eval_C, sub_eq_zero] at hx
  exact hx

lemma evalLin_ker_card {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {u : SkewPoly Fq k} (hu : u ≠ 0) (h0 : u.toFinsupp 0 ≠ 0) :
    Nat.card {x : AlgebraicClosure k // evalLin u x = 0} = Fintype.card Fq ^ skewDeg u := by
  classical
  have hsep : (linPoly u).Separable := linPoly_separable h0
  have hne : linPoly u ≠ 0 := by
    intro hz
    rcases hsep with ⟨a, b, hab⟩
    rw [hz, map_zero, mul_zero, mul_zero, add_zero] at hab
    exact zero_ne_one hab
  have hnodup : (linPoly u).roots.Nodup := Polynomial.nodup_roots hsep
  have hcard_roots : (linPoly u).roots.card = Fintype.card Fq ^ skewDeg u := by
    rw [IsAlgClosed.card_roots_eq_natDegree, linPoly_natDegree hu]
  have hcard_finset : (linPoly u).roots.toFinset.card = Fintype.card Fq ^ skewDeg u := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  have hmem_iff : ∀ x : AlgebraicClosure k, evalLin u x = 0 ↔ x ∈ (linPoly u).roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, linPoly_eval]
  let e : {x : AlgebraicClosure k // evalLin u x = 0} ≃ (linPoly u).roots.toFinset :=
    { toFun := fun x => ⟨x.1, (hmem_iff x.1).mp x.2⟩
      invFun := fun y => ⟨y.1, (hmem_iff y.1).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hcard_finset]

lemma drinfeldPhi_coeff_zero_ne_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {α : k} {r : ℕ} (hr : 0 < r)
    {p : Polynomial Fq} (hp_monic : p.Monic) (hp_irred : Irreducible p) (hp_ne : p ≠ minpoly Fq α) :
    (drinfeldPhi (Fq := Fq) α r p).toFinsupp 0 ≠ 0 := by
  rw [drinfeldPhi_coeff_zero α hr]
  intro h0
  have hdvd : minpoly Fq α ∣ p := minpoly.dvd Fq α h0
  have hmin_monic : (minpoly Fq α).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral (R := Fq) α)
  have hmin_irred : Irreducible (minpoly Fq α) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := Fq) α)
  rcases hdvd with ⟨q, hq⟩
  rcases hp_irred.isUnit_or_isUnit hq with hu | hqu
  · exact hmin_irred.not_isUnit hu
  · have hassoc : Associated (minpoly Fq α) p := ⟨hqu.unit, by rw [hq, IsUnit.unit_spec]⟩
    exact hp_ne (Polynomial.eq_of_monic_of_associated hmin_monic hp_monic hassoc).symm

lemma evalLin_drinfeldPhi_val_pow {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq) (x : TateModule Fq k α r p) (m n : ℕ) :
    evalLin (drinfeldPhi (Fq := Fq) α r (p ^ m)) (x.val (n + m)) = x.val n := by
  induction m generalizing n with
  | zero => simp [evalLin_one]
  | succ m ih =>
    rw [pow_succ', map_mul, evalLin_mul, show n + (m + 1) = (n + 1) + m by omega, ih (n + 1),
      x.val_succ]

lemma evalLin_drinfeldPhi_val_pow_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq) (x : TateModule Fq k α r p) {m k_idx : ℕ}
    (hkm : k_idx ≤ m) :
    evalLin (drinfeldPhi (Fq := Fq) α r (p ^ m)) (x.val k_idx) = 0 := by
  have hpow : p ^ m = p ^ (m - k_idx) * p ^ k_idx := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  rw [hpow, map_mul, evalLin_mul]
  have h0 : evalLin (drinfeldPhi (Fq := Fq) α r (p ^ k_idx)) (x.val k_idx) = 0 := by
    have h := evalLin_drinfeldPhi_val_pow α r p x k_idx 0
    rw [zero_add, x.val_zero] at h
    exact h
  rw [h0, evalLin_zero_arg]

lemma tate_smul_val {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq)
    (c : AdicCompletion (Ideal.span {p}) (Polynomial Fq))
    (x : TateModule Fq k α r p) (n : ℕ) (f : Polynomial Fq)
    (hf : AdicCompletion.evalₐ (Ideal.span {p}) n c = Ideal.Quotient.mk ((Ideal.span {p}) ^ n) f) :
    (c • x).val n = evalLin (drinfeldPhi (Fq := Fq) α r f) (x.val n) := by
  let f0 : Polynomial Fq := Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c)
  have hmk : Ideal.Quotient.mk ((Ideal.span {p}) ^ n) f0 =
      Ideal.Quotient.mk ((Ideal.span {p}) ^ n) f := by
    dsimp only [f0]
    exact (Quotient.out_eq _).trans hf
  have hsub0 : Ideal.Quotient.mk ((Ideal.span {p}) ^ n) (f0 - f) = 0 := by
    rw [map_sub, hmk, sub_self]
  rcases (ideal_quotient_mk_pow_eq_zero_iff p n (f0 - f)).mp hsub0 with ⟨q, hq⟩
  change evalLin (drinfeldPhi (Fq := Fq) α r f0) (x.val n) =
    evalLin (drinfeldPhi (Fq := Fq) α r f) (x.val n)
  have hdiff : evalLin (drinfeldPhi (Fq := Fq) α r (f0 - f)) (x.val n) = 0 := by
    rw [hq, mul_comm, map_mul, evalLin_mul, evalLin_drinfeldPhi_val_pow_zero α r p x le_rfl,
      evalLin_zero_arg]
  rw [map_sub, evalLin_sub_op, sub_eq_zero] at hdiff
  exact hdiff

lemma tate_smul_val_one {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq)
    (c : AdicCompletion (Ideal.span {p}) (Polynomial Fq))
    (x : TateModule Fq k α r p) (f : Polynomial Fq)
    (hf : AdicCompletion.evalOneₐ (Ideal.span {p}) c = Ideal.Quotient.mk (Ideal.span {p}) f) :
    (c • x).val 1 = evalLin (drinfeldPhi (Fq := Fq) α r f) (x.val 1) := by
  have h1 : AdicCompletion.evalₐ (Ideal.span {p}) 1 c =
      Ideal.Quotient.mk ((Ideal.span {p}) ^ 1) f := by
    let f0 : Polynomial Fq := Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) 1 c)
    have hf0 : Ideal.Quotient.mk ((Ideal.span {p}) ^ 1) f0 =
        AdicCompletion.evalₐ (Ideal.span {p}) 1 c := Quotient.out_eq _
    have hfac : Ideal.Quotient.mk (Ideal.span {p}) f0 = Ideal.Quotient.mk (Ideal.span {p}) f := by
      have := congrArg (Ideal.Quotient.factor (show (Ideal.span {p}) ^ 1 ≤ Ideal.span {p} by simp)) hf0
      rw [Ideal.Quotient.factor_mk, AdicCompletion.factorₐ_evalₐ_one, hf] at this
      exact this
    have hmem : f0 - f ∈ Ideal.span {p} := Ideal.Quotient.eq.mp hfac
    have hmem1 : f0 - f ∈ (Ideal.span {p}) ^ 1 := by simpa using hmem
    rw [← hf0]
    exact Ideal.Quotient.eq.mpr hmem1
  exact tate_smul_val α r p c x 1 f h1

lemma tate_algebraMap_smul_val {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq) (f : Polynomial Fq)
    (x : TateModule Fq k α r p) (n : ℕ) :
    ((algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) f) • x).val n =
      evalLin (drinfeldPhi (Fq := Fq) α r f) (x.val n) :=
  tate_smul_val α r p _ x n f (adicCompletion_evalₐ_of_eq_mk p n f)

lemma tate_ext {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {α : k} {r : ℕ} {p : Polynomial Fq} {x y : TateModule Fq k α r p}
    (h : ∀ n : ℕ, x.val n = y.val n) : x = y := by
  cases x; cases y
  have hv : _ = _ := funext h
  cases hv; rfl

lemma tate_div_p {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq) (x : TateModule Fq k α r p) (hx1 : x.val 1 = 0) :
    ∃ y : TateModule Fq k α r p,
      x = (algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) p) • y := by
  let y : TateModule Fq k α r p :=
    { val := fun n => x.val (n + 1)
      val_zero := hx1
      val_succ := fun n => x.val_succ (n + 1) }
  refine ⟨y, tate_ext fun n => ?_⟩
  rw [tate_algebraMap_smul_val]
  cases n with
  | zero => rw [x.val_zero]; exact (evalLin_zero_arg _).symm.trans (by rw [y.val_zero])
  | succ m => exact (x.val_succ (m + 1)).symm

/-- Conjugation of `tateAction` by an `R_p`-linear equivalence `e : T_p(φ) ≃ₗ[R_p] R_p^r` yields an
`Fq[T]`-algebra homomorphism `End(φ) →ₐ[Fq[T]] M_r(R_p)` with the exact same determinant. -/
noncomputable def tateReprOfEquiv {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq)
    (e : TateModule Fq k α r p ≃ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
      (Fin r → AdicCompletion (Ideal.span {p}) (Polynomial Fq))) :
    EndPhi Fq k α r →ₐ[Polynomial Fq]
      Matrix (Fin r) (Fin r) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) :=
  let Rp := AdicCompletion (Ideal.span {p}) (Polynomial Fq)
  { toFun := fun u =>
      LinearMap.toMatrix' ((e.toLinearMap.comp (tateAction (Fq := Fq) α r p u)).comp e.symm.toLinearMap)
    map_one' := by
      have h1 : tateAction (Fq := Fq) α r p 1 = LinearMap.id := by
        apply LinearMap.ext; intro x; apply tate_ext; intro n
        change evalLin (1 : SkewPoly Fq k) (x.val n) = x.val n
        exact evalLin_one _
      rw [h1, LinearMap.comp_id, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    map_mul' := fun u v => by
      have hmul : tateAction (Fq := Fq) α r p (u * v) =
          (tateAction (Fq := Fq) α r p u).comp (tateAction (Fq := Fq) α r p v) := by
        apply LinearMap.ext; intro x; apply tate_ext; intro n
        change evalLin (u.1 * v.1) (x.val n) = evalLin u.1 (evalLin v.1 (x.val n))
        exact evalLin_mul u.1 v.1 (x.val n)
      rw [hmul, ← LinearMap.toMatrix'_comp]
      congr 1
      apply LinearMap.ext; intro v'
      simp
    map_zero' := by
      have h0 : tateAction (Fq := Fq) α r p 0 = 0 := by
        apply LinearMap.ext; intro x; apply tate_ext; intro n
        change evalLin (0 : SkewPoly Fq k) (x.val n) = 0
        exact evalLin_zero_op _
      rw [h0, LinearMap.comp_zero, LinearMap.zero_comp, map_zero]
    map_add' := fun u v => by
      have hadd : tateAction (Fq := Fq) α r p (u + v) =
          tateAction (Fq := Fq) α r p u + tateAction (Fq := Fq) α r p v := by
        apply LinearMap.ext; intro x; apply tate_ext; intro n
        change evalLin (u.1 + v.1) (x.val n) = evalLin u.1 (x.val n) + evalLin v.1 (x.val n)
        exact evalLin_add_op u.1 v.1 (x.val n)
      rw [hadd, LinearMap.comp_add, LinearMap.add_comp]
      exact map_add LinearMap.toMatrix' _ _
    commutes' := fun f => by
      have hf : tateAction (Fq := Fq) α r p (algebraMap (Polynomial Fq) (EndPhi Fq k α r) f) =
          (algebraMap (Polynomial Fq) Rp f) • LinearMap.id := by
        apply LinearMap.ext; intro x; apply tate_ext; intro n
        change evalLin (drinfeldPhi (Fq := Fq) α r f) (x.val n) =
          ((algebraMap (Polynomial Fq) Rp f) • x).val n
        exact (tate_algebraMap_smul_val α r p f x n).symm
      rw [hf]
      have hcomp : (e.toLinearMap.comp ((algebraMap (Polynomial Fq) Rp f) • LinearMap.id)).comp
            e.symm.toLinearMap = (algebraMap (Polynomial Fq) Rp f) • LinearMap.id := by
        apply LinearMap.ext; intro v
        simp
      rw [hcomp, map_smul, LinearMap.toMatrix'_id]
      change algebraMap (Polynomial Fq) Rp f • (1 : Matrix (Fin r) (Fin r) Rp) =
        (algebraMap Rp (Matrix (Fin r) (Fin r) Rp)) (algebraMap (Polynomial Fq) Rp f)
      exact (Algebra.algebraMap_eq_smul_one (algebraMap (Polynomial Fq) Rp f)).symm }

lemma tateReprOfEquiv_det {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq)
    (e : TateModule Fq k α r p ≃ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
      (Fin r → AdicCompletion (Ideal.span {p}) (Polynomial Fq)))
    (u : EndPhi Fq k α r) :
    (tateReprOfEquiv α r p e u).det = LinearMap.det (tateAction (Fq := Fq) α r p u) := by
  dsimp only [tateReprOfEquiv, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← LinearMap.det_toLin', Matrix.toLin'_toMatrix']
  exact LinearMap.det_conj (tateAction (Fq := Fq) α r p u) e

lemma finrank_quotient_span_monic {Fq : Type} [Field Fq]
    {p : Polynomial Fq} (hp_monic : p.Monic) (hp_irred : Irreducible p) :
    letI : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irred
    letI : Field (Polynomial Fq ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
    Nonempty ((Polynomial Fq ⧸ Ideal.span {p}) ≃ₗ[Fq] (Fin p.natDegree → Fq)) := by
  letI : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  letI : Field (Polynomial Fq ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
  let I := Ideal.span {p}
  let ψ : (Fin p.natDegree → Fq) →ₗ[Fq] (Polynomial Fq ⧸ I) :=
    { toFun := fun v => Ideal.Quotient.mk I (∑ i : Fin p.natDegree, Polynomial.monomial i.1 (v i))
      map_add' := fun v w => by
        rw [← map_add]
        apply congrArg (Ideal.Quotient.mk I)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact map_add (Polynomial.monomial i.1) (v i) (w i)
      map_smul' := fun c v => by
        dsimp only [RingHom.id_apply]
        have hsmul : c • Ideal.Quotient.mk I (∑ i : Fin p.natDegree, Polynomial.monomial i.1 (v i)) =
            Ideal.Quotient.mk I (Polynomial.C c * ∑ i : Fin p.natDegree, Polynomial.monomial i.1 (v i)) := by
          rw [Algebra.smul_def, map_mul]; rfl
        rw [hsmul]
        apply congrArg (Ideal.Quotient.mk I)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← mul_assoc, ← map_mul]
        rfl }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let g : Polynomial Fq := ∑ i : Fin p.natDegree, Polynomial.monomial i.1 (v i)
    have hdvd : p ∣ g := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hv)
    have hg0 : g = 0 := by
      by_contra hg_ne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hg_ne
      have hp_pos : 0 < p.natDegree := irred_natDegree_pos hp_irred
      have hlt : g.natDegree < p.natDegree := by
        have hle_pred : g.natDegree ≤ p.natDegree - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ =>
            Nat.le_pred_of_lt (lt_of_le_of_lt (Polynomial.natDegree_monomial_le (v i)) i.2)
        omega
      omega
    funext i
    have hi : g.coeff i.1 = 0 := by rw [hg0, Polynomial.coeff_zero]
    dsimp only [g] at hi
    rw [Polynomial.finsetSum_coeff] at hi
    simp_rw [Polynomial.coeff_monomial] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; rw [if_neg (fun eq => hji (Fin.ext eq))]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    let rem : Polynomial Fq := f %ₘ p
    have hmk_eq : Ideal.Quotient.mk I f = Ideal.Quotient.mk I rem := by
      rw [← Polynomial.modByMonic_add_div f p, map_add, map_mul]
      have hp0 : Ideal.Quotient.mk I p = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))
      rw [hp0, zero_mul, add_zero]
    refine ⟨fun i => rem.coeff i.1, ?_⟩
    rw [hmk_eq]
    apply congrArg (Ideal.Quotient.mk I)
    ext n
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    by_cases hn : n < p.natDegree
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro j _ hj; rw [if_neg (fun eq => hj (Fin.ext eq))]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [Finset.sum_eq_zero]
      · symm
        by_cases hrem0 : rem = 0
        · rw [hrem0, Polynomial.coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt f hp_monic
              (by intro h1; exact hp_irred.not_isUnit (h1 ▸ isUnit_one))) (not_lt.mp hn))
      · intro j _
        rw [if_neg (by have := j.2; omega)]
  exact ⟨(LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm⟩

/-- Main Tate module freeness theorem: for every monic irreducible `p ≠ minpoly Fq α`,
`T_p(φ) ≃ₗ[R_p] R_p^r`, together with the explicit lifted basis whose mod-`p` reduction is a
`K_p`-basis of the `p`-torsion `φ[p]`. -/
lemma tateModule_free_with_basis {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {r : ℕ} (hr : 0 < r) (α : k)
    {p : Polynomial Fq} (hp_monic : p.Monic) (hp_irred : Irreducible p) (hp_ne : p ≠ minpoly Fq α) :
    letI : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irred
    letI : Field (Polynomial Fq ⧸ Ideal.span {p}) := Ideal.Quotient.field (Ideal.span {p})
    ∃ (e : TateModule Fq k α r p ≃ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
        (Fin r → AdicCompletion (Ideal.span {p}) (Polynomial Fq))),
      (∀ (u : EndPhi Fq k α r) (j : Fin r),
        evalLin u.1 ((e.symm (Pi.single j 1)).val 1) =
          ∑ i : Fin r,
            evalLin (drinfeldPhi (Fq := Fq) α r
              (Quotient.out (AdicCompletion.evalOneₐ (Ideal.span {p})
                (tateReprOfEquiv α r p e u i j))))
              ((e.symm (Pi.single i 1)).val 1)) ∧
      (∀ c : Fin r → Polynomial Fq,
        (∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r (c i))
          ((e.symm (Pi.single i 1)).val 1)) = 0 →
        ∀ i : Fin r, Ideal.Quotient.mk (Ideal.span {p}) (c i) = 0) ∧
      (∀ x : AlgebraicClosure k, evalLin (drinfeldPhi (Fq := Fq) α r p) x = 0 →
        ∃ c : Fin r → Polynomial Fq,
          x = ∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r (c i))
            ((e.symm (Pi.single i 1)).val 1)) := by
  classical
  let I := Ideal.span {p}
  let Rp := AdicCompletion I (Polynomial Fq)
  letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  letI : Field (Polynomial Fq ⧸ I) := Ideal.Quotient.field I
  let Kp := Polynomial Fq ⧸ I
  -- `Fintype` and cardinality of `Kp`
  obtain ⟨eKp⟩ := finrank_quotient_span_monic hp_monic hp_irred
  haveI : Fintype Kp := Fintype.ofEquiv (Fin p.natDegree → Fq) eKp.symm.toEquiv
  have hcard_Kp : Fintype.card Kp = Fintype.card Fq ^ p.natDegree := by
    rw [Fintype.card_congr eKp.toEquiv, Fintype.card_fun, Fintype.card_fin]
  -- Properties of `u_p = drinfeldPhi α r p`
  let u_p : SkewPoly Fq k := drinfeldPhi (Fq := Fq) α r p
  have hp_pos : 0 < p.natDegree := irred_natDegree_pos hp_irred
  have hp_map_ne : p.map (algebraMap Fq (frobField Fq k r)) ≠ 0 := by
    intro h0
    exact hp_irred.ne_zero (Polynomial.map_injective _ (algebraMap Fq (frobField Fq k r)).injective
      (by rw [Polynomial.map_zero]; exact h0))
  have hup_deg : skewDeg u_p = p.natDegree * r := by
    dsimp only [u_p]
    rw [← evalPhiT_map_eq_drinfeldPhi, (evalPhiT_skewDeg_and_lead α hr hp_map_ne).1,
      Polynomial.natDegree_map_eq_of_injective (algebraMap Fq (frobField Fq k r)).injective]
  have hup_ne : u_p ≠ 0 := by
    dsimp only [u_p]
    rw [← evalPhiT_map_eq_drinfeldPhi]
    exact evalPhiT_ne_zero α hr hp_map_ne
  have hup_0 : u_p.toFinsupp 0 ≠ 0 := drinfeldPhi_coeff_zero_ne_zero hr hp_monic hp_irred hp_ne
  -- Build the `p`-torsion `Kp`-vector space `Torsion1`
  let Torsion1 : AddSubgroup (AlgebraicClosure k) :=
    { carrier := {x | evalLin u_p x = 0}
      zero_mem' := evalLin_zero_arg u_p
      add_mem' := fun {x y} hx hy => by
        show evalLin u_p (x + y) = 0
        rw [evalLin_add_arg, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by
        show evalLin u_p (-x) = 0
        rw [evalLin_neg_arg, hx, neg_zero] }
  have hT1_wd : ∀ (f g : Polynomial Fq),
      Ideal.Quotient.mk I f = Ideal.Quotient.mk I g →
      ∀ x : Torsion1, evalLin (drinfeldPhi (Fq := Fq) α r f) x.1 =
        evalLin (drinfeldPhi (Fq := Fq) α r g) x.1 := by
    intro f g hfg x
    have hdvd : p ∣ f - g := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hfg)
    rcases hdvd with ⟨q, hq⟩
    have h0 : evalLin (drinfeldPhi (Fq := Fq) α r (f - g)) x.1 = 0 := by
      rw [hq, mul_comm, map_mul, evalLin_mul]
      change evalLin (drinfeldPhi (Fq := Fq) α r q) (evalLin u_p x.1) = 0
      rw [x.2, evalLin_zero_arg]
    rw [map_sub, evalLin_sub_op, sub_eq_zero] at h0
    exact h0
  letI : Module Kp Torsion1 :=
    { smul := fun q x =>
        ⟨evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out q)) x.1, by
          show evalLin u_p (evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out q)) x.1) = 0
          rw [← evalLin_mul, ← map_mul, mul_comm, map_mul, evalLin_mul]
          change evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out q)) (evalLin u_p x.1) = 0
          rw [x.2, evalLin_zero_arg]⟩
      one_smul := fun x => Subtype.ext (by
        change evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out (1 : Kp))) x.1 = x.1
        rw [hT1_wd _ 1 (by rw [ideal_quotient_mk_out, map_one]) x, map_one, evalLin_one])
      mul_smul := fun c d x => Subtype.ext (by
        change evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out (c * d))) x.1 =
          evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out c))
            (evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out d)) x.1)
        rw [hT1_wd _ (Quotient.out c * Quotient.out d)
          (by rw [ideal_quotient_mk_out, map_mul, ideal_quotient_mk_out, ideal_quotient_mk_out]) x,
          map_mul, evalLin_mul])
      smul_zero := fun c => Subtype.ext (evalLin_zero_arg _)
      smul_add := fun c x y => Subtype.ext (evalLin_add_arg _ _ _)
      add_smul := fun c d x => Subtype.ext (by
        change evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out (c + d))) x.1 =
          evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out c)) x.1 +
          evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out d)) x.1
        rw [hT1_wd _ (Quotient.out c + Quotient.out d)
          (by rw [ideal_quotient_mk_out, map_add, ideal_quotient_mk_out, ideal_quotient_mk_out]) x,
          map_add, evalLin_add_op])
      zero_smul := fun x => Subtype.ext (by
        change evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out (0 : Kp))) x.1 = 0
        rw [hT1_wd _ 0 (by rw [ideal_quotient_mk_out, map_zero]) x, map_zero, evalLin_zero_op]) }
  have hT1_smul_mk : ∀ (f : Polynomial Fq) (x : Torsion1),
      ((Ideal.Quotient.mk I f : Kp) • x).1 = evalLin (drinfeldPhi (Fq := Fq) α r f) x.1 := by
    intro f x
    exact hT1_wd (Quotient.out (Ideal.Quotient.mk I f)) f (ideal_quotient_mk_out _) x
  -- Compute `finrank Kp Torsion1 = r`
  have hcard_T1 : Nat.card Torsion1 = Fintype.card Kp ^ r := by
    have h1 := evalLin_ker_card hup_ne hup_0
    rw [hup_deg, pow_mul, ← hcard_Kp] at h1
    exact h1
  haveI : Finite Torsion1 := Nat.finite_of_card_ne_zero (by
    rw [hcard_T1]; exact pow_ne_zero r Fintype.card_pos.ne')
  haveI : Fintype Torsion1 := Fintype.ofFinite Torsion1
  have hfin_T1 : Module.finrank Kp Torsion1 = r := by
    have h1 : Fintype.card Torsion1 = Fintype.card Kp ^ Module.finrank Kp Torsion1 :=
      Module.card_eq_pow_finrank (K := Kp) (V := Torsion1)
    rw [← Nat.card_eq_fintype_card, hcard_T1] at h1
    exact (Nat.pow_right_injective Fintype.one_lt_card h1).symm
  let b1 : Module.Basis (Fin r) Kp Torsion1 := Module.finBasisOfFinrankEq Kp Torsion1 hfin_T1
  -- Recursively lift `b1 j` to `b j : TateModule Fq k α r p` using surjectivity of `evalLin u_p`
  have hsurj_up : Function.Surjective (evalLin u_p) :=
    evalLin_surjective hup_ne (by rw [hup_deg]; exact Nat.mul_pos hp_pos hr)
  let preimg : AlgebraicClosure k → AlgebraicClosure k := fun y => Classical.choose (hsurj_up y)
  have hpreimg : ∀ y : AlgebraicClosure k, evalLin u_p (preimg y) = y := fun y =>
    Classical.choose_spec (hsurj_up y)
  let liftVal : Fin r → ℕ → AlgebraicClosure k := fun j =>
    Nat.rec 0 fun n prev => if n = 0 then (b1 j).1 else preimg prev
  let b : Fin r → TateModule Fq k α r p := fun j =>
    { val := liftVal j
      val_zero := rfl
      val_succ := fun n => by
        cases n with
        | zero => exact (b1 j).2
        | succ m => exact hpreimg (liftVal j (m + 1)) }
  have hb_val1 : ∀ j : Fin r, (b j).val 1 = (b1 j).1 := fun j => rfl
  -- Define the `Rp`-linear map `Φ : (Fin r → Rp) →ₗ[Rp] TateModule Fq k α r p`
  let Φ : (Fin r → Rp) →ₗ[Rp] TateModule Fq k α r p :=
    { toFun := fun v => ∑ j : Fin r, v j • b j
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.add_apply, add_smul]
      map_smul' := fun c v => by
        dsimp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hval_sum : ∀ (s : Finset (Fin r)) (g : Fin r → TateModule Fq k α r p) (n : ℕ),
      (∑ j ∈ s, g j).val n = ∑ j ∈ s, (g j).val n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      change (g a).val n + (∑ j ∈ s, g j).val n = _
      rw [ih]
  have hval_sub : ∀ (x y : TateModule Fq k α r p) (n : ℕ), (x - y).val n = x.val n - y.val n :=
    fun x y n => by rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
  have hΦ_val1 : ∀ v : Fin r → Rp,
      (Φ v).val 1 = (∑ j : Fin r, (AdicCompletion.evalOneₐ I (v j)) • b1 j).1 := by
    intro v
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hval_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let f : Polynomial Fq := Quotient.out (AdicCompletion.evalOneₐ I (v j))
    have hf : AdicCompletion.evalOneₐ I (v j) = Ideal.Quotient.mk I f := (ideal_quotient_mk_out _).symm
    rw [tate_smul_val_one α r p (v j) (b j) f hf, hb_val1, hf, hT1_smul_mk]
  -- Injectivity of `Φ`
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hex : ∃ n : ℕ, ∃ j : Fin r, AdicCompletion.evalₐ I n (v j) ≠ 0 := by
      have hj : ∃ j : Fin r, v j ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      rcases hj with ⟨j, hjne⟩
      by_contra hall; push Not at hall
      exact hjne (AdicCompletion.ext_evalₐ fun n => by rw [hall n j, map_zero])
    let a := Nat.find hex
    have ha_spec : ∃ j : Fin r, AdicCompletion.evalₐ I a (v j) ≠ 0 := Nat.find_spec hex
    have ha_pos : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0] at ha_spec
      rcases ha_spec with ⟨j, hj⟩
      exact hj (adicCompletion_evalₐ_zero p (v j))
    have ha_prev : ∀ j : Fin r, AdicCompletion.evalₐ I (a - 1) (v j) = 0 := by
      intro j
      by_contra hne
      exact Nat.find_min hex (by omega) ⟨j, hne⟩
    have hex_w : ∀ j : Fin r, ∃ w : Rp,
        v j = algebraMap (Polynomial Fq) Rp (p ^ (a - 1)) * w := fun j =>
      adicCompletion_exists_mul_pow_of_evalₐ_eq_zero hp_irred.ne_zero (a - 1) (v j) (ha_prev j)
    choose w hw using hex_w
    have hΦ_eq : Φ v = algebraMap (Polynomial Fq) Rp (p ^ (a - 1)) • Φ w := by
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw j, mul_smul]
    have hw_val1 : (Φ w).val 1 = 0 := by
      have h1 : (Φ v).val (1 + (a - 1)) = 0 := by
        rw [show 1 + (a - 1) = a by omega, hv]; rfl
      rw [hΦ_eq, tate_algebraMap_smul_val, evalLin_drinfeldPhi_val_pow] at h1
      exact h1
    rw [hΦ_val1] at hw_val1
    have hsum0 : (∑ j : Fin r, (AdicCompletion.evalOneₐ I (w j)) • b1 j) = 0 :=
      Subtype.ext hw_val1
    have hw_eval1_zero : ∀ j : Fin r, AdicCompletion.evalOneₐ I (w j) = 0 := by
      intro j
      have hrepr := congrArg b1.repr hsum0
      rw [map_zero, map_sum] at hrepr
      have hrepr_j := congrArg (fun f => f j) hrepr
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul] at hrepr_j
      rw [Finset.sum_eq_single j] at hrepr_j
      · simpa using hrepr_j
      · intro i _ hij; simp [Finsupp.single_apply, hij]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rcases ha_spec with ⟨j0, hj0⟩
    have h1 := hw_eval1_zero j0
    have hw_a1 : AdicCompletion.evalₐ I 1 (w j0) = 0 := by
      have hq := ideal_quotient_mk_out (AdicCompletion.evalₐ I 1 (w j0))
      have hfac := congrArg
        (Ideal.Quotient.factor (show I ^ 1 ≤ I by simp)) hq
      rw [Ideal.Quotient.factor_mk, AdicCompletion.factorₐ_evalₐ_one, h1] at hfac
      have hmem : Quotient.out (AdicCompletion.evalₐ I 1 (w j0)) ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp hfac
      rw [← hq, Ideal.Quotient.eq_zero_iff_mem]
      simpa using hmem
    obtain ⟨z, hz⟩ := adicCompletion_exists_mul_pow_of_evalₐ_eq_zero hp_irred.ne_zero 1 (w j0) hw_a1
    have hv_div : v j0 = algebraMap (Polynomial Fq) Rp (p ^ a) * z := by
      rw [hw j0, hz, ← mul_assoc, ← map_mul, ← pow_add, show a - 1 + 1 = a by omega]
    apply hj0
    rw [hv_div, map_mul, adicCompletion_evalₐ_of_eq_mk,
      (ideal_quotient_mk_pow_eq_zero_iff p a (p ^ a)).mpr dvd_rfl, zero_mul]
  -- Surjectivity of `Φ` via `p`-adic digit expansion
  have hΦ_surj : Function.Surjective Φ := by
    intro x
    let step : TateModule Fq k α r p → (Fin r → Polynomial Fq) × TateModule Fq k α r p := fun y =>
      let y1 : Torsion1 := ⟨y.val 1, y.val_succ 0 |>.trans y.val_zero⟩
      let g : Fin r → Polynomial Fq := fun j => Quotient.out (b1.repr y1 j)
      let rem : TateModule Fq k α r p :=
        y - ∑ j : Fin r, (algebraMap (Polynomial Fq) Rp (g j)) • b j
      have hrem1 : rem.val 1 = 0 := by
        dsimp only [rem]
        rw [hval_sub, sub_eq_zero, hval_sum]
        have hsum_y1 : ∑ j : Fin r, (b1.repr y1 j) • b1 j = y1 := b1.sum_repr y1
        have hval_y1 : (∑ j : Fin r, (b1.repr y1 j) • b1 j).1 = y.val 1 :=
          congrArg Subtype.val hsum_y1
        rw [← hval_y1, AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [tate_algebraMap_smul_val, hb_val1, ← hT1_smul_mk]
        dsimp only [g]
        rw [ideal_quotient_mk_out]
      (g, Classical.choose (tate_div_p α r p rem hrem1))
    let seq : ℕ → TateModule Fq k α r p := Nat.rec x fun _ y => (step y).2
    let digit : ℕ → Fin r → Polynomial Fq := fun n => (step (seq n)).1
    have hstep_eq : ∀ n : ℕ,
        seq n - ∑ j : Fin r, (algebraMap (Polynomial Fq) Rp (digit n j)) • b j =
          (algebraMap (Polynomial Fq) Rp p) • seq (n + 1) := by
      intro n
      have h := Classical.choose_spec (tate_div_p α r p
        (seq n - ∑ j : Fin r, (algebraMap (Polynomial Fq) Rp (digit n j)) • b j) (by
          rw [hval_sub, sub_eq_zero, hval_sum]
          let y1 : Torsion1 := ⟨(seq n).val 1, (seq n).val_succ 0 |>.trans (seq n).val_zero⟩
          have hval_y1 : (∑ j : Fin r, (b1.repr y1 j) • b1 j).1 = (seq n).val 1 :=
            congrArg Subtype.val (b1.sum_repr y1)
          rw [← hval_y1, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [tate_algebraMap_smul_val, hb_val1, ← hT1_smul_mk]
          dsimp only [digit, step]
          rw [ideal_quotient_mk_out]))
      exact h
    let partSum : Fin r → ℕ → Polynomial Fq := fun j N =>
      ∑ m ∈ Finset.range N, digit m j * p ^ m
    have hcauchy : ∀ (j : Fin r) (n : ℕ),
        partSum j n ≡ partSum j (n + 1) [SMOD (I ^ n • (⊤ : Submodule (Polynomial Fq) (Polynomial Fq)))] := by
      intro j n
      rw [SModEq.sub_mem]
      have htop : (I ^ n • (⊤ : Submodule (Polynomial Fq) (Polynomial Fq))) = I ^ n := by
        ext z; simp
      rw [htop, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      dsimp only [partSum]
      rw [Finset.sum_range_succ, sub_add_eq_sub_sub, sub_self, zero_sub]
      exact ⟨-(digit n j), by ring⟩
    let c : Fin r → Rp := fun j =>
      AdicCompletion.mkₐ I ⟨partSum j, (AdicCompletion.isAdicCauchy_iff I (Polynomial Fq) _).mpr (hcauchy j)⟩
    have hrem_N : ∀ N : ℕ,
        x - ∑ j : Fin r, (algebraMap (Polynomial Fq) Rp (partSum j N)) • b j =
          (algebraMap (Polynomial Fq) Rp (p ^ N)) • seq N := by
      intro N
      induction N with
      | zero =>
        simp only [partSum, Finset.range_zero, Finset.sum_empty, map_zero, zero_smul,
          Finset.sum_const_zero, sub_zero, pow_zero, map_one, one_smul]
        rfl
      | succ N ih =>
        have hsum_succ :
            (∑ j : Fin r, (algebraMap (Polynomial Fq) Rp (partSum j (N + 1))) • b j) =
            (∑ j : Fin r, (algebraMap (Polynomial Fq) Rp (partSum j N)) • b j) +
            (algebraMap (Polynomial Fq) Rp (p ^ N)) •
              (∑ j : Fin r, (algebraMap (Polynomial Fq) Rp (digit N j)) • b j) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [partSum]
          rw [Finset.sum_range_succ, map_add, add_smul, map_mul, mul_comm (algebraMap _ Rp (digit N j)),
            mul_smul]
        rw [hsum_succ, ← sub_sub, ih, ← smul_sub, hstep_eq N, ← mul_smul, ← map_mul, ← pow_succ]
    refine ⟨c, tate_ext fun N => ?_⟩
    have hc_N : (Φ c).val N =
        (∑ j : Fin r, (algebraMap (Polynomial Fq) Rp (partSum j N)) • b j).val N := by
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hval_sum, hval_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcj : AdicCompletion.evalₐ I N (c j) = Ideal.Quotient.mk (I ^ N) (partSum j N) :=
        AdicCompletion.evalₐ_mkₐ I N _
      rw [tate_smul_val α r p (c j) (b j) N (partSum j N) hcj, tate_algebraMap_smul_val]
    have hdiff_N : x.val N - (Φ c).val N = 0 := by
      rw [hc_N, ← hval_sub, hrem_N N, tate_algebraMap_smul_val]
      exact evalLin_drinfeldPhi_val_pow_zero α r p (seq N) le_rfl
    exact (sub_eq_zero.mp hdiff_N).symm
  -- Package `e = (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm`
  let e : TateModule Fq k α r p ≃ₗ[Rp] (Fin r → Rp) :=
    (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm
  have he_symm_single : ∀ j : Fin r, e.symm (Pi.single j 1) = b j := by
    intro j
    change ∑ i : Fin r, ((Pi.single j (1 : Rp) : Fin r → Rp) i) • b i = b j
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  refine ⟨e, ?_, ?_, ?_⟩
  · intro u j
    have hact : tateAction (Fq := Fq) α r p u (b j) =
        ∑ i : Fin r, (tateReprOfEquiv α r p e u i j) • b i := by
      have h1 := congrArg (fun f => e.symm (f (Pi.single j 1)))
        (Matrix.toLin'_toMatrix'
          ((e.toLinearMap.comp (tateAction (Fq := Fq) α r p u)).comp e.symm.toLinearMap))
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h1
      rw [he_symm_single j, e.symm_apply_apply] at h1
      rw [← h1]
      change e.symm (tateReprOfEquiv α r p e u *ᵥ Pi.single j 1) = _
      have hmv : tateReprOfEquiv α r p e u *ᵥ Pi.single j 1 =
          fun i => tateReprOfEquiv α r p e u i j := by
        ext i
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp
        · intro t _ htj; simp [Pi.single_eq_of_ne htj]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hmv]
      rfl
    rw [he_symm_single j]
    have hval1 := congrArg (fun z : TateModule Fq k α r p => z.val 1) hact
    change evalLin u.1 ((b j).val 1) = _ at hval1
    rw [hval1, hval_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he_symm_single i]
    exact tate_smul_val_one α r p _ (b i) _ (ideal_quotient_mk_out _).symm
  · intro c hc i
    have hsum0 : (∑ j : Fin r, (Ideal.Quotient.mk I (c j) : Kp) • b1 j) = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he_symm_single j, hb_val1, hT1_smul_mk]
    have hrepr := congrArg b1.repr hsum0
    rw [map_zero, map_sum] at hrepr
    have hrepr_i := congrArg (fun f => f i) hrepr
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply, map_smul,
      Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul] at hrepr_i
    rw [Finset.sum_eq_single i] at hrepr_i
    · simpa using hrepr_i
    · intro j _ hij; simp [Finsupp.single_apply, hij]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  · intro x hx
    let x1 : Torsion1 := ⟨x, hx⟩
    refine ⟨fun i => Quotient.out (b1.repr x1 i), ?_⟩
    have hval := congrArg Subtype.val (b1.sum_repr x1)
    change (∑ i : Fin r, (b1.repr x1 i) • b1 i).1 = x at hval
    rw [← hval, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he_symm_single i, hb_val1, ← hT1_smul_mk, ideal_quotient_mk_out]

/-! ### Section 8: Determinant on `T_p(φ)` in the commutative case (`ℓ = r`) and assembly -/

lemma norm_poly_descent_of_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {r : ℕ} (hr : Nat.Prime r) (a : Polynomial (frobField Fq k r)) :
    ∃ D : Polynomial Fq,
      (∏ i : Fin r, (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r i.1)) a) =
        D.map (algebraMap Fq (frobField Fq k r)) := by
  let Pa : Polynomial (frobField Fq k r) :=
    ∏ i : Fin r, (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r i.1)) a
  have hinv : Pa.map (frobPowHom (Fq := Fq) (k := k) r 1) = Pa := by
    dsimp only [Pa]
    rw [Polynomial.map_prod]
    let e := cyclicShiftPerm hr.pos
    conv_rhs => rw [← Equiv.prod_comp e]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_map]
    congr 1
    ext x
    change frobPow Fq k 1 (frobPow Fq k i.1 x.1) = frobPow Fq k ((i.1 + 1) % r) x.1
    rw [frobPow_comp, add_comm 1 i.1]
    exact congrArg Subtype.val (frobPowHom_mod r (i.1 + 1) x).symm
  obtain ⟨D, hD⟩ := exists_poly_map_eq_of_frobPowHom_eq hr (Nat.coprime_one_left r) Pa hinv
  exact ⟨D, hD.symm⟩

lemma matrix_aeval_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (u : Polynomial R) :
    Polynomial.aeval (M.map f) (u.map f) = (Polynomial.aeval M u).map f := by
  induction u using Polynomial.induction_on' with
  | add u1 u2 hu1 hu2 =>
    change _ = f.mapMatrix _
    rw [Polynomial.map_add, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hu1 hu2
  | monomial d c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X]
    change _ = f.mapMatrix _
    rw [map_mul, map_pow]
    congr 1
    rw [Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal]
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

lemma exists_eq_of_pow_card_eq {Fq F : Type*} [Field Fq] [Fintype Fq] [Field F]
    (j : Fq →+* F) {x : F} (hx : x ^ Fintype.card Fq = x) :
    ∃ c : Fq, j c = x := by
  classical
  set q := Fintype.card Fq
  have hq1 : 1 < q := Fintype.one_lt_card
  have hroots_Fq : ((Polynomial.X : Polynomial Fq) ^ q - Polynomial.X).roots = Finset.univ.val :=
    FiniteField.roots_X_pow_card_sub_X Fq
  have hsplits_Fq : ((Polynomial.X : Polynomial Fq) ^ q - Polynomial.X).Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots_Fq, Finset.card_val, Finset.card_univ,
      FiniteField.X_pow_card_sub_X_natDegree_eq Fq hq1]
  have hmon_Fq : ((Polynomial.X : Polynomial Fq) ^ q - Polynomial.X).Monic :=
    Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast hq1)
  have hprod_Fq : (Polynomial.X : Polynomial Fq) ^ q - Polynomial.X =
      ∏ c : Fq, (Polynomial.X - Polynomial.C c) := by
    have h1 := hsplits_Fq.eq_prod_roots_of_monic hmon_Fq
    rw [hroots_Fq] at h1
    rw [Finset.prod_eq_multiset_prod]
    exact h1
  have hprod_F := congrArg (Polynomial.map j) hprod_Fq
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_prod, Polynomial.map_C] at hprod_F
  have hev0 : ((Polynomial.X : Polynomial F) ^ q - Polynomial.X).eval x = 0 := by
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
  rw [hprod_F, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev0
  rcases hev0 with ⟨c, _, hc⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hc
  exact ⟨c, hc.symm⟩

lemma matrix_prod_sub_smul_mulVec {F : Type*} [Field F] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) F) (θ : Fin r → F) (s : Finset (Fin r))
    {v : Fin r → F} {μ : F} (hv : M *ᵥ v = μ • v) :
    Polynomial.aeval M (∏ k ∈ s, (Polynomial.X - Polynomial.C (θ k))) *ᵥ v =
      (∏ k ∈ s, (μ - θ k)) • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, map_mul, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul, Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← sub_smul, smul_smul, mul_comm]

lemma matrix_diagonalize_of_distinct_eigenvectors {F : Type*} [Field F] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) F) (θ : Fin r → F) (hθ : Function.Injective θ)
    (v : Fin r → (Fin r → F)) (hv_ne : ∀ i : Fin r, v i ≠ 0)
    (hv_eig : ∀ i : Fin r, M *ᵥ v i = θ i • v i) :
    ∃ (Q Qinv : Matrix (Fin r) (Fin r) F),
      Q * Qinv = 1 ∧ Qinv * Q = 1 ∧ M * Q = Q * Matrix.diagonal θ := by
  classical
  let Q : Matrix (Fin r) (Fin r) F := Matrix.of fun row col => v col row
  have hQ_mulVec : ∀ c : Fin r → F, Q *ᵥ c = ∑ j : Fin r, c j • v j := by
    intro c; ext row; simp [Matrix.mulVec, dotProduct, Q, mul_comm]
  have hQ_inj : Function.Injective (Matrix.toLin' Q) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [Matrix.toLin'_apply, hQ_mulVec] at hc
    funext i
    let P_i : Matrix (Fin r) (Fin r) F :=
      Polynomial.aeval M (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (θ k)))
    have hPi := congrArg (fun w => P_i *ᵥ w) hc
    rw [Matrix.mulVec_zero, Matrix.mulVec_sum] at hPi
    have hsum : ∑ j : Fin r, P_i *ᵥ (c j • v j) =
        ((∏ k ∈ Finset.univ.erase i, (θ i - θ k)) * c i) • v i := by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mulVec_smul, matrix_prod_sub_smul_mulVec M θ _ (hv_eig i), smul_smul,
          mul_comm]
      · intro j _ hne_ji
        rw [Matrix.mulVec_smul, matrix_prod_sub_smul_mulVec M θ _ (hv_eig j)]
        have h0 : ∏ k ∈ Finset.univ.erase i, (θ j - θ k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne_ji, Finset.mem_univ _⟩) (sub_self _)
        rw [h0, zero_smul, smul_zero]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    rw [hsum] at hPi
    have hprod_ne : ∏ k ∈ Finset.univ.erase i, (θ i - θ k) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hθ h).symm)
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hPi).resolve_right (hv_ne i))).resolve_left hprod_ne
  have hQ_bij : Function.Bijective (Matrix.toLin' Q) :=
    ⟨hQ_inj, LinearMap.injective_iff_surjective.mp hQ_inj⟩
  let eQ : (Fin r → F) ≃ₗ[F] (Fin r → F) := LinearEquiv.ofBijective (Matrix.toLin' Q) hQ_bij
  let Qinv : Matrix (Fin r) (Fin r) F := LinearMap.toMatrix' eQ.symm.toLinearMap
  have hQ_inv_mul : Qinv * Q = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro x; exact eQ.symm_apply_apply x
  have hQ_mul_inv : Q * Qinv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro x; exact eQ.apply_symm_apply x
  have hMQ : M * Q = Q * Matrix.diagonal θ := by
    apply Matrix.ext; intro row col
    have hL : (M * Q) row col = (M *ᵥ v col) row := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Q]
    have hR : (Q * Matrix.diagonal θ) row col = (θ col • v col) row := by
      rw [Matrix.mul_diagonal]; simp [Q, mul_comm]
    rw [hL, hR, hv_eig col]
  exact ⟨Q, Qinv, hQ_mul_inv, hQ_inv_mul, hMQ⟩

lemma exists_eigenvector_of_charpoly_root {F : Type*} [Field F] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) F) {μ : F} (hμ : M.charpoly.IsRoot μ) :
    ∃ v : Fin r → F, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  classical
  have hdet0 : (μ • (1 : Matrix (Fin r) (Fin r) F) - M).det = 0 := by
    have hev : (Polynomial.evalRingHom μ).mapMatrix (Matrix.charmatrix M) =
        μ • (1 : Matrix (Fin r) (Fin r) F) - M := by
      apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have h1 := RingHom.map_det (Polynomial.evalRingHom μ) (Matrix.charmatrix M)
    rw [hev] at h1
    rw [← h1]
    exact hμ
  have hnot_inj : ¬ Function.Injective (Matrix.toLin' (μ • (1 : Matrix (Fin r) (Fin r) F) - M)) := by
    intro hinj
    have hbij : Function.Bijective (Matrix.toLin' (μ • (1 : Matrix (Fin r) (Fin r) F) - M)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective _ hbij
    let N := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : (μ • (1 : Matrix (Fin r) (Fin r) F) - M) * N = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      apply LinearMap.ext; intro x; exact e.apply_symm_apply x
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hker_ne : LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix (Fin r) (Fin r) F) - M)) ≠ ⊥ := by
    intro hbot
    exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨v, hv_ne, ?_⟩
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hv_ker
  exact hv_ker.symm

lemma frobField_gen_by_prim {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {r N : ℕ} (hr : Nat.Prime r) (hrN : r ∣ N)
    (hk : Fintype.card k = Fintype.card Fq ^ N)
    {α : k} (hα_frob : frobPow Fq k r α = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    (c : frobField Fq k r) :
    ∃ g : Polynomial Fq, Polynomial.aeval (⟨α, hα_frob⟩ : frobField Fq k r) g = c := by
  classical
  let α' : frobField Fq k r := ⟨α, hα_frob⟩
  haveI : Fintype (frobField Fq k r) := Fintype.ofFinite _
  have hcard_kr : Fintype.card (frobField Fq k r) = Fintype.card Fq ^ r := by
    rw [← Nat.card_eq_fintype_card]
    exact card_frobField_eq hr.pos hrN hk
  have hm_deg : (minpoly Fq α).natDegree = r :=
    minpoly_natDegree_eq_prime hr hrN hk hα_frob hα_not
  let φ : (Fin r → Fq) → frobField Fq k r := fun u =>
    ∑ i : Fin r, algebraMap Fq (frobField Fq k r) (u i) * α' ^ i.1
  have hφ_inj : Function.Injective φ := by
    intro u1 u2 hu
    let g : Polynomial Fq := ∑ i : Fin r, Polynomial.monomial i.1 (u1 i - u2 i)
    have hg_eval : Polynomial.aeval α g = 0 := by
      have hval : (φ u1 - φ u2).1 = 0 := congrArg Subtype.val (sub_eq_zero.mpr hu)
      rw [← hval]
      dsimp only [g, φ]
      rw [map_sum]
      have hsum_sub :
          (∑ i : Fin r, algebraMap Fq (frobField Fq k r) (u1 i) * α' ^ i.1) -
          (∑ i : Fin r, algebraMap Fq (frobField Fq k r) (u2 i) * α' ^ i.1) =
          ∑ i : Fin r, algebraMap Fq (frobField Fq k r) (u1 i - u2 i) * α' ^ i.1 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by rw [map_sub, sub_mul]
      rw [hsum_sub, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Subalgebra.coe_mul, Subalgebra.coe_pow]
      rfl
    have hg0 : g = 0 := by
      by_contra hne_g
      have hdvd := minpoly.dvd Fq α hg_eval
      have hle := Polynomial.natDegree_le_of_dvd hdvd hne_g
      have hlt : g.natDegree < r := by
        have hle_pred : g.natDegree ≤ r - 1 :=
          Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ =>
            Nat.le_pred_of_lt (lt_of_le_of_lt (Polynomial.natDegree_monomial_le (u1 i - u2 i)) i.2)
        have := hr.pos; omega
      omega
    funext i
    have hi : g.coeff i.1 = 0 := by rw [hg0, Polynomial.coeff_zero]
    dsimp only [g] at hi
    rw [Polynomial.finsetSum_coeff] at hi
    simp_rw [Polynomial.coeff_monomial] at hi
    rw [Finset.sum_eq_single i] at hi
    · simp only [↓reduceIte] at hi; exact sub_eq_zero.mp hi
    · intro j _ hji; rw [if_neg (fun eq => hji (Fin.ext eq))]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hcard_eq : Fintype.card (Fin r → Fq) = Fintype.card (frobField Fq k r) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard_kr]
  have hφ_surj : Function.Surjective φ :=
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩).2
  obtain ⟨u, hu⟩ := hφ_surj c
  refine ⟨∑ i : Fin r, Polynomial.monomial i.1 (u i), ?_⟩
  rw [map_sum, ← hu]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X]

lemma tate_repr_C_aeval {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {r : ℕ} {α : k} (hα_frob : frobPow Fq k r α = α) (p : Polynomial Fq)
    (e : TateModule Fq k α r p ≃ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
      (Fin r → AdicCompletion (Ideal.span {p}) (Polynomial Fq)))
    (g : Polynomial Fq) :
    let Rp := AdicCompletion (Ideal.span {p}) (Polynomial Fq)
    let α' : frobField Fq k r := ⟨α, hα_frob⟩
    let jFqRp : Fq →+* Rp := (algebraMap (Polynomial Fq) Rp).comp Polynomial.C
    let A : Matrix (Fin r) (Fin r) Rp :=
      tateReprOfEquiv α r p e ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi α'⟩
    tateReprOfEquiv α r p e ⟨SkewPoly.C Fq (Polynomial.aeval α' g).1, skewPoly_C_mem_endPhi _⟩ =
      Polynomial.aeval A (g.map jFqRp) := by
  intro Rp α' jFqRp A
  induction g using Polynomial.induction_on' with
  | add g1 g2 hg1 hg2 =>
    rw [Polynomial.map_add, map_add (Polynomial.aeval A), ← hg1, ← hg2, ← map_add]
    congr 1; apply Subtype.ext
    change SkewPoly.C Fq ((Polynomial.aeval α' (g1 + g2)).1) = _
    rw [map_add]
    have hadd : (Polynomial.aeval α' g1 + Polynomial.aeval α' g2).1 =
        (Polynomial.aeval α' g1).1 + (Polynomial.aeval α' g2).1 := rfl
    rw [hadd, skewPoly_C_add]; rfl
  | monomial n c =>
    have heq : (⟨SkewPoly.C Fq (Polynomial.aeval α' (Polynomial.monomial n c)).1,
          skewPoly_C_mem_endPhi _⟩ : EndPhi Fq k α r) =
        drinfeldPhiEnd (Fq := Fq) α r (Polynomial.C c) *
          (⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi α'⟩ : EndPhi Fq k α r) ^ n := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
      have hpow : ∀ m : ℕ, (SkewPoly.C Fq α) ^ m = SkewPoly.C Fq (α ^ m) := by
        intro m
        induction m with
        | zero => simp [skewPoly_C_one]
        | succ m ih => rw [pow_succ, pow_succ, ih, ← skewPoly_C_mul]
      have haev : (Polynomial.aeval α' (Polynomial.monomial n c)).1 =
          algebraMap Fq k c * α ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, Subalgebra.coe_mul, Subalgebra.coe_pow]
        rfl
      change SkewPoly.C Fq (Polynomial.aeval α' (Polynomial.monomial n c)).1 = _
      rw [haev, hpow, skewPoly_C_mul]
      congr 1
      change SkewPoly.C Fq (algebraMap Fq k c) = drinfeldPhi (Fq := Fq) α r (Polynomial.C c)
      unfold drinfeldPhi
      rw [Polynomial.aeval_C]; rfl
    rw [heq, map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    congr 1
    change tateReprOfEquiv α r p e (algebraMap (Polynomial Fq) (EndPhi Fq k α r) (Polynomial.C c)) = _
    rw [AlgHom.commutes]
    rfl

lemma tate_A_minpoly_zero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {r : ℕ} {α : k} (hα_frob : frobPow Fq k r α = α) (p : Polynomial Fq)
    (e : TateModule Fq k α r p ≃ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
      (Fin r → AdicCompletion (Ideal.span {p}) (Polynomial Fq))) :
    let Rp := AdicCompletion (Ideal.span {p}) (Polynomial Fq)
    let α' : frobField Fq k r := ⟨α, hα_frob⟩
    let jFqRp : Fq →+* Rp := (algebraMap (Polynomial Fq) Rp).comp Polynomial.C
    let A : Matrix (Fin r) (Fin r) Rp :=
      tateReprOfEquiv α r p e ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi α'⟩
    Polynomial.aeval A ((minpoly Fq α).map jFqRp) = 0 := by
  intro Rp α' jFqRp A
  rw [← tate_repr_C_aeval hα_frob p e (minpoly Fq α)]
  have h0 : Polynomial.aeval α' (minpoly Fq α) = 0 := Subtype.ext (by
    have hval := Polynomial.aeval_algHom_apply (frobField Fq k r).val α' (minpoly Fq α)
    exact hval.symm.trans (minpoly.aeval Fq α))
  have hsub0 : (⟨SkewPoly.C Fq (Polynomial.aeval α' (minpoly Fq α)).1,
      skewPoly_C_mem_endPhi _⟩ : EndPhi Fq k α r) = 0 := by
    apply Subtype.ext
    rw [h0]
    change SkewPoly.C Fq (0 : k) = 0
    exact skewPoly_C_zero
  rw [hsub0, map_zero]

lemma tate_Abar_charpoly_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {r : ℕ} (hr : Nat.Prime r)
    (hk : Fintype.card k = Fintype.card Fq ^ (r * r))
    {α : k} (hα : α ^ (Fintype.card Fq ^ r) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    {p : Polynomial Fq} (hp_monic : p.Monic) (hp_irred : Irreducible p) (hp_ne : p ≠ minpoly Fq α)
    (e : TateModule Fq k α r p ≃ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
      (Fin r → AdicCompletion (Ideal.span {p}) (Polynomial Fq)))
    (hv_act : ∀ (u : EndPhi Fq k α r) (j : Fin r),
      evalLin u.1 ((e.symm (Pi.single j 1)).val 1) =
        ∑ i : Fin r,
          evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalOneₐ (Ideal.span {p})
              (tateReprOfEquiv α r p e u i j))))
            ((e.symm (Pi.single i 1)).val 1))
    (hv_indep : ∀ c : Fin r → Polynomial Fq,
      (∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r (c i))
        ((e.symm (Pi.single i 1)).val 1)) = 0 →
      ∀ i : Fin r, Ideal.Quotient.mk (Ideal.span {p}) (c i) = 0)
    (hv_span : ∀ x : AlgebraicClosure k, evalLin (drinfeldPhi (Fq := Fq) α r p) x = 0 →
      ∃ c : Fin r → Polynomial Fq,
        x = ∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r (c i))
          ((e.symm (Pi.single i 1)).val 1)) :
    let hα_frob : frobPow Fq k r α = α := by rw [frobPow_apply]; exact hα
    let I := Ideal.span {p}
    let A := tateReprOfEquiv α r p e ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi ⟨α, hα_frob⟩⟩
    (A.map (AdicCompletion.evalOneₐ I).toRingHom).charpoly =
      (minpoly Fq α).map ((Ideal.Quotient.mk I).comp Polynomial.C) := by
  classical
  have hα_frob : frobPow Fq k r α = α := by rw [frobPow_apply]; exact hα
  let α' : frobField Fq k r := ⟨α, hα_frob⟩
  set q := Fintype.card Fq
  let I := Ideal.span {p}
  let Rp := AdicCompletion I (Polynomial Fq)
  letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_irred
  letI : Field (Polynomial Fq ⧸ I) := Ideal.Quotient.field I
  let Kp := Polynomial Fq ⧸ I
  obtain ⟨eKp⟩ := finrank_quotient_span_monic hp_monic hp_irred
  haveI : Fintype Kp := Fintype.ofEquiv (Fin p.natDegree → Fq) eKp.symm.toEquiv
  have hcard_Kp : Fintype.card Kp = q ^ p.natDegree := by
    rw [Fintype.card_congr eKp.toEquiv, Fintype.card_fun, Fintype.card_fin]
  let v : Fin r → AlgebraicClosure k := fun j => (e.symm (Pi.single j 1)).val 1
  let A : Matrix (Fin r) (Fin r) Rp :=
    tateReprOfEquiv α r p e ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi α'⟩
  let Abar : Matrix (Fin r) (Fin r) Kp := A.map (AdicCompletion.evalOneₐ I).toRingHom
  let jFqKp : Fq →+* Kp := (Ideal.Quotient.mk I).comp Polynomial.C
  letI : Algebra Fq Kp := jFqKp.toAlgebra
  let mK : Polynomial Kp := (minpoly Fq α).map jFqKp
  have hm_deg : (minpoly Fq α).natDegree = r :=
    minpoly_natDegree_eq_prime hr (dvd_mul_right r r) hk hα_frob hα_not
  have hm_monic : (minpoly Fq α).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral (R := Fq) α)
  have hm_irred : Irreducible (minpoly Fq α) :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := Fq) α)
  have hmK_monic : mK.Monic := hm_monic.map _
  have hmK_deg : mK.natDegree = r := by
    dsimp only [mK]
    rw [Polynomial.natDegree_map_eq_of_injective jFqKp.injective, hm_deg]
  have hm_dvd_Xqr : minpoly Fq α ∣ (Polynomial.X : Polynomial Fq) ^ (q ^ r) - Polynomial.X := by
    refine minpoly.dvd Fq α ?_
    rw [map_sub, map_pow, Polynomial.aeval_X, hα, sub_self]
  let jFqRp : Fq →+* Rp := (algebraMap (Polynomial Fq) Rp).comp Polynomial.C
  have hA_minpoly : Polynomial.aeval A ((minpoly Fq α).map jFqRp) = 0 :=
    tate_A_minpoly_zero hα_frob p e
  have hAbar_minpoly : Polynomial.aeval Abar mK = 0 := by
    have hcomp : (AdicCompletion.evalOneₐ I).toRingHom.comp jFqRp = jFqKp := by
      ext c; exact adicCompletion_evalOneₐ_of_eq_mk p (Polynomial.C c)
    dsimp only [mK, Abar]
    rw [← hcomp, ← Polynomial.map_map, matrix_aeval_map]
    change (AdicCompletion.evalOneₐ I).toRingHom.mapMatrix _ = 0
    rw [hA_minpoly, map_zero]
  have hkr_gen : ∀ c : frobField Fq k r, ∃ g : Polynomial Fq, Polynomial.aeval α' g = c :=
    frobField_gen_by_prim hr (dvd_mul_right r r) hk hα_frob hα_not
  have hAbar_charpoly : Abar.charpoly = mK := by
    by_cases hrd : r ∣ p.natDegree
    · -- Subcase `r ∣ p.natDegree`: `mK` splits over `Kp`, construct eigenvector for each root!
      have hsub_dvd : q ^ r - 1 ∣ q ^ p.natDegree - 1 := by
        rcases hrd with ⟨t, ht⟩
        rw [ht, pow_mul]
        simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (q ^ r) 1 t
      have hpoly_dvd : ((Polynomial.X : Polynomial Fq) ^ (q ^ r) - Polynomial.X) ∣
          ((Polynomial.X : Polynomial Fq) ^ (q ^ p.natDegree) - Polynomial.X) := by
        rcases hsub_dvd with ⟨m, hm⟩
        have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow _ _ Fintype.card_pos
        have hqd_pos : 1 ≤ q ^ p.natDegree := Nat.one_le_pow _ _ Fintype.card_pos
        have hX1 : (Polynomial.X : Polynomial Fq) ^ (q ^ r - 1) - 1 ∣
            (Polynomial.X : Polynomial Fq) ^ (q ^ p.natDegree - 1) - 1 := by
          rw [hm, pow_mul]
          simpa [one_pow] using sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial Fq) ^ (q ^ r - 1)) 1 m
        rcases hX1 with ⟨g, hg⟩
        refine ⟨g, ?_⟩
        have hL : (Polynomial.X : Polynomial Fq) ^ (q ^ p.natDegree) - Polynomial.X =
            Polynomial.X * ((Polynomial.X : Polynomial Fq) ^ (q ^ p.natDegree - 1) - 1) := by
          rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqd_pos]
        have hR : (Polynomial.X : Polynomial Fq) ^ (q ^ r) - Polynomial.X =
            Polynomial.X * ((Polynomial.X : Polynomial Fq) ^ (q ^ r - 1) - 1) := by
          rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqr_pos]
        rw [hL, hR, hg, mul_assoc]
      have hmK_dvd_Xqd : mK ∣ (Polynomial.X : Polynomial Kp) ^ (q ^ p.natDegree) - Polynomial.X := by
        have hdvd := dvd_trans hm_dvd_Xqr hpoly_dvd
        rcases hdvd with ⟨g, hg⟩
        refine ⟨g.map jFqKp, ?_⟩
        have h := congrArg (Polynomial.map jFqKp) hg
        simpa [mK] using h
      have hqd1 : 1 < q ^ p.natDegree := by
        rw [← hcard_Kp]; exact Fintype.one_lt_card
      have hXqd_ne : ((Polynomial.X : Polynomial Kp) ^ (q ^ p.natDegree) - Polynomial.X) ≠ 0 :=
        FiniteField.X_pow_card_sub_X_ne_zero Kp hqd1
      have hXqd_splits : ((Polynomial.X : Polynomial Kp) ^ (q ^ p.natDegree) - Polynomial.X).Splits := by
        have hroots : ((Polynomial.X : Polynomial Kp) ^ (q ^ p.natDegree) - Polynomial.X).roots =
            Finset.univ.val := by
          rw [← hcard_Kp]; exact FiniteField.roots_X_pow_card_sub_X Kp
        rw [Polynomial.splits_iff_card_roots, hroots, Finset.card_val, Finset.card_univ, hcard_Kp,
          FiniteField.X_pow_card_sub_X_natDegree_eq Kp hqd1]
      have hmK_splits : mK.Splits := Polynomial.Splits.of_dvd hXqd_splits hXqd_ne hmK_dvd_Xqd
      have hmK_deg_ne : mK.degree ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        rw [hmK_deg] at this
        exact hr.ne_zero this
      obtain ⟨θ0, hθ0_root⟩ := hmK_splits.exists_eval_eq_zero hmK_deg_ne
      -- `θ j = θ0 ^ (q ^ j)` are `r` distinct roots of `mK` in `Kp`
      have hθ0_qr : θ0 ^ (q ^ r) = θ0 := by
        rcases hm_dvd_Xqr with ⟨g, hg⟩
        have hmap := congrArg (fun f => (f.map jFqKp).eval θ0) hg
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul] at hmap
        change θ0 ^ q ^ r - θ0 = mK.eval θ0 * _ at hmap
        rw [hθ0_root, zero_mul] at hmap
        exact sub_eq_zero.mp hmap
      have hθ0_not_Fq : ∀ c : Fq, jFqKp c ≠ θ0 := by
        intro c hc
        have h0 : (minpoly Fq α).eval c = 0 := by
          apply jFqKp.injective
          rw [map_zero, ← Polynomial.eval_map_apply, hc]
          exact hθ0_root
        have hdvd : (Polynomial.X - Polynomial.C c) ∣ minpoly Fq α :=
          Polynomial.dvd_iff_isRoot.mpr h0
        rcases hdvd with ⟨g, hg⟩
        rcases hm_irred.isUnit_or_isUnit hg with hu | hgu
        · exact (Polynomial.not_isUnit_X_sub_C c) hu
        · have hg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgu
          have hd := congrArg Polynomial.natDegree hg
          rw [hm_deg, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C c).ne_zero hgu.ne_zero,
            Polynomial.natDegree_X_sub_C, hg0] at hd
          have := hr.two_le; omega
      have hθ0_frob_iff : ∀ t : ℕ, frobPow Fq Kp t θ0 = θ0 ↔ r ∣ t := by
        intro t
        have hθ0_frob : frobPow Fq Kp r θ0 = θ0 := by rw [frobPow_apply]; exact hθ0_qr
        constructor
        · intro ht
          by_contra hnd
          have hcop : Nat.Coprime t r := (hr.coprime_iff_not_dvd.mpr hnd).symm
          obtain ⟨u, hu⟩ : ∃ u : ℕ, (u * t) % r = 1 := by
            let eM : Fin r ≃ Fin r := Equiv.ofBijective
              (fun i : Fin r => ⟨(i.1 * t) % r, Nat.mod_lt _ hr.pos⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
                have hmod : i.1 * t % r = j.1 * t % r := congrArg Fin.val hij
                wlog hle : j.1 ≤ i.1 generalizing i j
                · exact (this j i hij.symm hmod.symm (by omega)).symm
                have hd1 : r ∣ (i.1 - j.1) * t := by
                  have h1 : j.1 * t ≡ i.1 * t [MOD r] := hmod.symm
                  rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right t hle), ← Nat.sub_mul] at h1
                  exact h1
                have hd2 : r ∣ i.1 - j.1 := hcop.symm.dvd_of_dvd_mul_right hd1
                have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hd2 (by omega)
                exact Fin.ext (by omega), rfl⟩)
            exact ⟨(eM.symm ⟨1, hr.one_lt⟩).1, congrArg Fin.val (eM.apply_symm_apply ⟨1, hr.one_lt⟩)⟩
          have hfix_mul : ∀ m : ℕ, frobPow Fq Kp (m * t) θ0 = θ0 := by
            intro m
            induction m with
            | zero => simp [frobPow]
            | succ m ih => rw [Nat.succ_mul, add_comm, ← frobPow_comp, ih, ht]
          have hfix_mod : ∀ n : ℕ, frobPow Fq Kp n θ0 = frobPow Fq Kp (n % r) θ0 := by
            intro n
            have hdiv := (Nat.div_add_mod n r).symm
            conv_lhs => rw [hdiv, add_comm, ← frobPow_comp]
            have hr_mul : ∀ m : ℕ, frobPow Fq Kp (r * m) θ0 = θ0 := by
              intro m
              induction m with
              | zero => simp [frobPow]
              | succ m ih => rw [Nat.mul_succ, add_comm, ← frobPow_comp, ih, hθ0_frob]
            rw [hr_mul]
          have hfix1 : frobPow Fq Kp 1 θ0 = θ0 := by
            rw [← hu, ← hfix_mod (u * t), hfix_mul u]
          rw [frobPow_apply, pow_one] at hfix1
          obtain ⟨c, hc⟩ := exists_eq_of_pow_card_eq jFqKp hfix1
          exact hθ0_not_Fq c hc
        · rintro ⟨m, rfl⟩
          induction m with
          | zero => simp [frobPow]
          | succ m ih => rw [Nat.mul_succ, add_comm, ← frobPow_comp, ih, hθ0_frob]
      let θ : Fin r → Kp := fun j => frobPow Fq Kp j.1 θ0
      have hθ_inj : Function.Injective θ := by
        intro i j hij
        wlog hle : j.1 ≤ i.1 generalizing i j
        · exact (this hij.symm (by omega)).symm
        have hdiff : frobPow Fq Kp (i.1 - j.1) θ0 = θ0 := by
          have h1 : frobPow Fq Kp j.1 (frobPow Fq Kp (i.1 - j.1) θ0) = frobPow Fq Kp j.1 θ0 := by
            rw [frobPow_comp, Nat.add_sub_of_le hle]; exact hij
          exact (frobPow Fq Kp j.1).toRingHom.injective h1
        have hdvd := (hθ0_frob_iff _).mp hdiff
        have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        exact Fin.ext (by omega)
      have hθ_root : ∀ j : Fin r, mK.IsRoot (θ j) := by
        intro j
        rw [Polynomial.IsRoot, Polynomial.eval_map]
        change Polynomial.eval₂ (algebraMap Fq Kp) (θ j) (minpoly Fq α) = 0
        rw [← Polynomial.aeval_def]
        have hcomp := Polynomial.aeval_algHom_apply (frobPow Fq Kp j.1) θ0 (minpoly Fq α)
        rw [hcomp]
        have h0 : Polynomial.aeval θ0 (minpoly Fq α) = 0 := by
          rw [Polynomial.aeval_def]; change (minpoly Fq α).eval₂ jFqKp θ0 = 0
          rw [← Polynomial.eval_map]; exact hθ0_root
        rw [h0, map_zero]
      have hmK_prod : mK = ∏ j : Fin r, (Polynomial.X - Polynomial.C (θ j)) := by
        let Qp : Polynomial Kp := ∏ j : Fin r, (Polynomial.X - Polynomial.C (θ j))
        have hdvd : Qp ∣ mK := Finset.prod_dvd_of_coprime
          (fun i _ j _ hij => Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h => hij (hθ_inj h))))
          (fun i _ => Polynomial.dvd_iff_isRoot.mpr (hθ_root i))
        have hQp_monic : Qp.Monic :=
          Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
        have hQp_deg : Qp.natDegree = r := by
          rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
          simp
        rcases hdvd with ⟨g, hg⟩
        have hg_ne : g ≠ 0 := by intro h0; rw [h0, mul_zero] at hg; exact hmK_monic.ne_zero hg
        have hg_deg : g.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hg
          rw [hmK_deg, Polynomial.natDegree_mul hQp_monic.ne_zero hg_ne, hQp_deg] at this
          omega
        have hgC := Polynomial.eq_C_of_natDegree_eq_zero hg_deg
        have hgc : g.coeff 0 = 1 := by
          have := congrArg Polynomial.leadingCoeff hg
          rw [hmK_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQp_monic.leadingCoeff,
            one_mul, hgC, Polynomial.leadingCoeff_C] at this
          exact this.symm
        rw [hg, hgC, hgc, Polynomial.C_1, mul_one]
      -- For each `j : Fin r`, construct nonzero eigenvector `w j` of `Abar` with eigenvalue `θ j`!
      have hex_eig : ∀ j : Fin r, ∃ w : Fin r → Kp, w ≠ 0 ∧ Abar *ᵥ w = θ j • w := by
        intro j
        -- Build `Fq`-algebra hom `ι_j : frobField Fq k r →+* Kp` sending `α' ↦ θ j`
        have hι_wd : ∀ g1 g2 : Polynomial Fq,
            Polynomial.aeval α' g1 = Polynomial.aeval α' g2 →
            (g1.map jFqKp).eval (θ j) = (g2.map jFqKp).eval (θ j) := by
          intro g1 g2 hg
          have h0 : Polynomial.aeval α (g1 - g2) = 0 := by
            have h1 : (Polynomial.aeval α' (g1 - g2)).1 = 0 := by
              rw [map_sub, hg, sub_self]; rfl
            have hval := Polynomial.aeval_algHom_apply (frobField Fq k r).val α' (g1 - g2)
            exact hval.trans h1
          rcases minpoly.dvd Fq α h0 with ⟨s, hs⟩
          have hsub0 : ((g1 - g2).map jFqKp).eval (θ j) = 0 := by
            rw [hs, Polynomial.map_mul, Polynomial.eval_mul]
            change mK.eval (θ j) * _ = 0
            rw [hθ_root j, zero_mul]
          rw [Polynomial.map_sub, Polynomial.eval_sub, sub_eq_zero] at hsub0
          exact hsub0
        let ιj : frobField Fq k r →+* Kp :=
          { toFun := fun c => ((Classical.choose (hkr_gen c)).map jFqKp).eval (θ j)
            map_one' := by
              have h1 := hι_wd (Classical.choose (hkr_gen 1)) 1
                ((Classical.choose_spec (hkr_gen 1)).trans (map_one _).symm)
              simpa using h1
            map_mul' := fun x y => by
              let gx := Classical.choose (hkr_gen x)
              let gy := Classical.choose (hkr_gen y)
              have hxy := hι_wd (Classical.choose (hkr_gen (x * y))) (gx * gy)
                ((Classical.choose_spec (hkr_gen (x * y))).trans
                  (by rw [map_mul, Classical.choose_spec (hkr_gen x), Classical.choose_spec (hkr_gen y)]))
              simpa [gx, gy] using hxy
            map_zero' := by
              have h0 := hι_wd (Classical.choose (hkr_gen 0)) 0
                ((Classical.choose_spec (hkr_gen 0)).trans (map_zero _).symm)
              simpa using h0
            map_add' := fun x y => by
              let gx := Classical.choose (hkr_gen x)
              let gy := Classical.choose (hkr_gen y)
              have hxy := hι_wd (Classical.choose (hkr_gen (x + y))) (gx + gy)
                ((Classical.choose_spec (hkr_gen (x + y))).trans
                  (by rw [map_add, Classical.choose_spec (hkr_gen x), Classical.choose_spec (hkr_gen y)]))
              simpa [gx, gy] using hxy }
        have hιj_Fq : ∀ c : Fq, ιj (algebraMap Fq (frobField Fq k r) c) = jFqKp c := by
          intro c
          have h := hι_wd (Classical.choose (hkr_gen (algebraMap Fq (frobField Fq k r) c)))
            (Polynomial.C c)
            ((Classical.choose_spec (hkr_gen _)).trans (Polynomial.aeval_C _ _).symm)
          simpa [ιj] using h
        have hιj_α : ιj α' = θ j := by
          have h := hι_wd (Classical.choose (hkr_gen α')) Polynomial.X
            ((Classical.choose_spec (hkr_gen α')).trans (Polynomial.aeval_X _).symm)
          simpa [ιj] using h
        -- Principal generator `p_j` of `ker (eval₂ ιj (mk I X))` in `Polynomial (frobField Fq k r)`
        let evj : Polynomial (frobField Fq k r) →+* Kp :=
          Polynomial.eval₂RingHom ιj (Ideal.Quotient.mk I Polynomial.X)
        have hevj_map : ∀ f : Polynomial Fq,
            evj (f.map (algebraMap Fq (frobField Fq k r))) = Ideal.Quotient.mk I f := by
          intro f
          dsimp only [evj]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
          have hcomp : ιj.comp (algebraMap Fq (frobField Fq k r)) = (Ideal.Quotient.mk I).comp Polynomial.C := by
            ext c; exact hιj_Fq c
          rw [hcomp]
          induction f using Polynomial.induction_on' with
          | add f1 f2 hf1 hf2 => rw [Polynomial.eval₂_add, map_add, hf1, hf2]
          | monomial n c =>
            rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
            rfl
        let pj : Polynomial (frobField Fq k r) :=
          Submodule.IsPrincipal.generator (RingHom.ker evj)
        have hpj_mem : ∀ f : Polynomial (frobField Fq k r), evj f = 0 → pj ∣ f := by
          intro f hf
          have hmem : f ∈ Ideal.span {pj} := by
            rw [← Ideal.submodule_span_eq, Submodule.IsPrincipal.span_singleton_generator]
            exact hf
          exact Ideal.mem_span_singleton.mp hmem
        have hpj_dvd_p : pj ∣ p.map (algebraMap Fq (frobField Fq k r)) := by
          apply hpj_mem
          rw [hevj_map]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))
        have hpj_ne : pj ≠ 0 := by
          intro h0
          rw [h0, zero_dvd_iff] at hpj_dvd_p
          exact hp_irred.ne_zero (Polynomial.map_injective _
            (algebraMap Fq (frobField Fq k r)).injective (by rw [Polynomial.map_zero]; exact hpj_dvd_p))
        have hpj_deg_pos : 0 < pj.natDegree := by
          by_contra h0
          have hdeg0 : pj.natDegree = 0 := by omega
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
          have hc0 : pj.coeff 0 ≠ 0 := by
            intro hz; rw [hC, hz, Polynomial.C_0] at hpj_ne; exact hpj_ne rfl
          have hev0 : evj pj = 0 := Submodule.IsPrincipal.generator_mem (RingHom.ker evj)
          rw [hC] at hev0
          have hι0 : ιj (pj.coeff 0) = 0 := by simpa [evj] using hev0
          exact hc0 (ιj.injective (by rw [map_zero]; exact hι0))
        -- `ker (evalLin (evalPhiT α r pj))` is nontrivial and lies in the `θ j`-eigenspace!
        rcases hpj_dvd_p with ⟨qj, hqj⟩
        have hup_fac : drinfeldPhi (Fq := Fq) α r p =
            evalPhiT (Fq := Fq) α r qj * evalPhiT (Fq := Fq) α r pj := by
          rw [← evalPhiT_map_eq_drinfeldPhi, hqj, mul_comm, evalPhiT_mul]
        have hepj_ne : evalPhiT (Fq := Fq) α r pj ≠ 0 := evalPhiT_ne_zero α hr.pos hpj_ne
        have hepj_0 : (evalPhiT (Fq := Fq) α r pj).toFinsupp 0 ≠ 0 := by
          intro h0
          have hup0 := drinfeldPhi_coeff_zero_ne_zero hr.pos hp_monic hp_irred hp_ne
          rw [hup_fac, skewPoly_coeff_zero_mul, h0, mul_zero] at hup0
          exact hup0 rfl
        have hker_card : Nat.card {x : AlgebraicClosure k // evalLin (evalPhiT (Fq := Fq) α r pj) x = 0} =
            q ^ (pj.natDegree * r) := by
          rw [evalLin_ker_card hepj_ne hepj_0, (evalPhiT_skewDeg_and_lead α hr.pos hpj_ne).1]
        have hker_gt1 : 1 < Nat.card {x : AlgebraicClosure k // evalLin (evalPhiT (Fq := Fq) α r pj) x = 0} := by
          rw [hker_card]
          calc 1 = q ^ 0 := (pow_zero q).symm
            _ < q ^ (pj.natDegree * r) :=
              Nat.pow_lt_pow_right Fintype.one_lt_card (Nat.mul_pos hpj_deg_pos hr.pos)
        have hex_xj : ∃ x : AlgebraicClosure k, x ≠ 0 ∧ evalLin (evalPhiT (Fq := Fq) α r pj) x = 0 := by
          by_contra hall; push Not at hall
          let e1 : {x : AlgebraicClosure k // evalLin (evalPhiT (Fq := Fq) α r pj) x = 0} ≃ Unit :=
            { toFun := fun _ => ()
              invFun := fun _ => ⟨0, evalLin_zero_arg _⟩
              left_inv := fun x => Subtype.ext (by
                dsimp only; by_contra h; exact hall x.1 (Ne.symm h) x.2)
              right_inv := fun _ => rfl }
          have hcard1 : Nat.card {x : AlgebraicClosure k // evalLin (evalPhiT (Fq := Fq) α r pj) x = 0} = 1 :=
            (Nat.card_congr e1).trans Nat.card_unique
          omega
        obtain ⟨xj, hxj_ne, hxj_ker⟩ := hex_xj
        have hxj_T1 : evalLin (drinfeldPhi (Fq := Fq) α r p) xj = 0 := by
          rw [hup_fac, evalLin_mul, hxj_ker, evalLin_zero_arg]
        let gj : Polynomial Fq := Quotient.out (θ j)
        have hgj_mk : Ideal.Quotient.mk I gj = θ j := ideal_quotient_mk_out (θ j)
        have hpj_dvd_eig : pj ∣ gj.map (algebraMap Fq (frobField Fq k r)) - Polynomial.C α' := by
          apply hpj_mem
          rw [map_sub, hevj_map, hgj_mk]
          simpa [evj, hιj_α] using sub_self (θ j)
        rcases hpj_dvd_eig with ⟨sj, hsj⟩
        have hxj_eig : evalLin (SkewPoly.C Fq α) xj = evalLin (drinfeldPhi (Fq := Fq) α r gj) xj := by
          have hsub0 : evalLin (drinfeldPhi (Fq := Fq) α r gj - SkewPoly.C Fq α) xj = 0 := by
            have hev_eq : drinfeldPhi (Fq := Fq) α r gj - SkewPoly.C Fq α =
                evalPhiT (Fq := Fq) α r sj * evalPhiT (Fq := Fq) α r pj := by
              rw [← evalPhiT_map_eq_drinfeldPhi, ← evalPhiT_C α r α', ← evalPhiT_sub, hsj,
                mul_comm, evalPhiT_mul]
            rw [hev_eq, evalLin_mul, hxj_ker, evalLin_zero_arg]
          rw [evalLin_sub_op, sub_eq_zero] at hsub0
          exact hsub0.symm
        -- Expand `xj` in basis `v` to get `w : Fin r → Kp` with `w ≠ 0` and `Abar *ᵥ w = θ j • w`!
        obtain ⟨cj, hcj⟩ := hv_span xj hxj_T1
        let w : Fin r → Kp := fun i => Ideal.Quotient.mk I (cj i)
        have hw_ne : w ≠ 0 := by
          intro hw0
          apply hxj_ne
          rw [hcj]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hci0 : Ideal.Quotient.mk I (cj i) = 0 := congrFun hw0 i
          rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hci0) with ⟨q_i, hqi⟩
          have hvT1 : evalLin (drinfeldPhi (Fq := Fq) α r p) (v i) = 0 :=
            (e.symm (Pi.single i 1)).val_succ 0 |>.trans (e.symm (Pi.single i 1)).val_zero
          rw [hqi, mul_comm, map_mul, evalLin_mul, hvT1, evalLin_zero_arg]
        refine ⟨w, hw_ne, ?_⟩
        -- Check `Abar *ᵥ w = θ j • w` via `hv_indep`!
        have hdiff_sum : ∑ i : Fin r,
            evalLin (drinfeldPhi (Fq := Fq) α r
              (Quotient.out ((Abar *ᵥ w) i) - gj * cj i)) (v i) = 0 := by
          have hL : evalLin (SkewPoly.C Fq α) xj =
              ∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r
                (Quotient.out ((Abar *ᵥ w) i))) (v i) := by
            have hcomm : ∀ f : Polynomial Fq,
                SkewPoly.C Fq α * drinfeldPhi (Fq := Fq) α r f =
                  drinfeldPhi (Fq := Fq) α r f * SkewPoly.C Fq α := fun f =>
              (congrArg Subtype.val
                (instAlgebraPolyEndPhi.commutes' f ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi α'⟩)).symm
            have hsum_eval : ∀ (s : Finset (Fin r)) (u : SkewPoly Fq k) (f : Fin r → AlgebraicClosure k),
                evalLin u (∑ t ∈ s, f t) = ∑ t ∈ s, evalLin u (f t) := by
              intro s u f
              induction s using Finset.induction_on with
              | empty => rw [Finset.sum_empty, Finset.sum_empty, evalLin_zero_arg]
              | @insert b s hbs ih =>
                rw [Finset.sum_insert hbs, Finset.sum_insert hbs, evalLin_add_arg, ih]
            rw [hcj, hsum_eval]
            have hterm : ∀ t : Fin r,
                evalLin (SkewPoly.C Fq α) (evalLin (drinfeldPhi (Fq := Fq) α r (cj t)) (v t)) =
                ∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r
                  (Quotient.out (Abar i t) * cj t)) (v i) := by
              intro t
              rw [← evalLin_mul, hcomm, evalLin_mul]
              have hact_t := hv_act ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi α'⟩ t
              change evalLin (SkewPoly.C Fq α) (v t) =
                ∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out (Abar i t))) (v i) at hact_t
              rw [hact_t, hsum_eval]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← evalLin_mul, ← map_mul, mul_comm]
            refine (Finset.sum_congr rfl fun t _ => hterm t).trans ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hmk_eq : Ideal.Quotient.mk I (∑ t : Fin r, Quotient.out (Abar i t) * cj t) =
                Ideal.Quotient.mk I (Quotient.out ((Abar *ᵥ w) i)) := by
              rw [ideal_quotient_mk_out, map_sum, Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [map_mul, ideal_quotient_mk_out]
            have hsum_op : ∑ t : Fin r,
                evalLin (drinfeldPhi (Fq := Fq) α r (Quotient.out (Abar i t) * cj t)) (v i) =
                evalLin (drinfeldPhi (Fq := Fq) α r (∑ t : Fin r, Quotient.out (Abar i t) * cj t)) (v i) := by
              rw [map_sum]
              have hsum_u : ∀ (s : Finset (Fin r)) (g : Fin r → SkewPoly Fq k),
                  evalLin (∑ t ∈ s, g t) (v i) = ∑ t ∈ s, evalLin (g t) (v i) := by
                intro s g
                induction s using Finset.induction_on with
                | empty => rw [Finset.sum_empty, Finset.sum_empty, evalLin_zero_op]
                | @insert b s hbs ih =>
                  rw [Finset.sum_insert hbs, Finset.sum_insert hbs, evalLin_add_op, ih]
              exact (hsum_u _ _).symm
            rw [hsum_op]
            rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hmk_eq) with ⟨q_i, hqi⟩
            have hvT1 : evalLin (drinfeldPhi (Fq := Fq) α r p) (v i) = 0 :=
              (e.symm (Pi.single i 1)).val_succ 0 |>.trans (e.symm (Pi.single i 1)).val_zero
            have h0 : evalLin (drinfeldPhi (Fq := Fq) α r
                ((∑ t : Fin r, Quotient.out (Abar i t) * cj t) - Quotient.out ((Abar *ᵥ w) i))) (v i) = 0 := by
              rw [hqi, mul_comm, map_mul, evalLin_mul, hvT1, evalLin_zero_arg]
            rw [map_sub, evalLin_sub_op, sub_eq_zero] at h0
            exact h0
          have hR : evalLin (drinfeldPhi (Fq := Fq) α r gj) xj =
              ∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r (gj * cj i)) (v i) := by
            have hsum_eval : ∀ (s : Finset (Fin r)) (u : SkewPoly Fq k) (f : Fin r → AlgebraicClosure k),
                evalLin u (∑ t ∈ s, f t) = ∑ t ∈ s, evalLin u (f t) := by
              intro s u f
              induction s using Finset.induction_on with
              | empty => rw [Finset.sum_empty, Finset.sum_empty, evalLin_zero_arg]
              | @insert b s hbs ih =>
                rw [Finset.sum_insert hbs, Finset.sum_insert hbs, evalLin_add_arg, ih]
            rw [hcj, hsum_eval]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← evalLin_mul, ← map_mul]
          have hsub_sum :
              (∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r
                (Quotient.out ((Abar *ᵥ w) i) - gj * cj i)) (v i)) =
              (∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r
                (Quotient.out ((Abar *ᵥ w) i))) (v i)) -
              (∑ i : Fin r, evalLin (drinfeldPhi (Fq := Fq) α r (gj * cj i)) (v i)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sub, evalLin_sub_op]
          rw [hsub_sum, ← hL, ← hR, hxj_eig, sub_self]
        have hind := hv_indep _ hdiff_sum
        funext i
        have hi := hind i
        rw [map_sub, ideal_quotient_mk_out, map_mul, hgj_mk, sub_eq_zero] at hi
        exact hi
      choose w hw_ne hw_eig using hex_eig
      obtain ⟨Qbar, QbarInv, hQbar1, hQbar2, hAbarQ⟩ :=
        matrix_diagonalize_of_distinct_eigenvectors Abar θ hθ_inj w hw_ne hw_eig
      have hconj : Abar = Qbar * Matrix.diagonal θ * QbarInv := by
        rw [← hAbarQ, Matrix.mul_assoc, hQbar1, Matrix.mul_one]
      rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQbar2, Matrix.one_mul,
        Matrix.charpoly_diagonal, hmK_prod]
    · -- Subcase `¬ r ∣ p.natDegree`: `mK` is irreducible over `Kp`, so `Abar.charpoly = mK`!
      have hcop : Nat.Coprime p.natDegree r := (hr.coprime_iff_not_dvd.mpr hrd).symm
      have hmK_irred : Irreducible mK := by
        refine ⟨fun hu => ?_, fun f g hfg => ?_⟩
        · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          rw [hmK_deg] at h0; exact hr.ne_zero h0
        · by_contra hneither
          rw [not_or] at hneither
          rcases hneither with ⟨hf_nu, hg_nu⟩
          have hf_ne : f ≠ 0 := by intro h0; rw [h0, zero_mul] at hfg; exact hmK_monic.ne_zero hfg
          have hg_ne : g ≠ 0 := by intro h0; rw [h0, mul_zero] at hfg; exact hmK_monic.ne_zero hfg
          have hf_pos : 0 < f.natDegree := by
            by_contra h0
            have hd0 : f.natDegree = 0 := by omega
            have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
            have hc0 : f.coeff 0 ≠ 0 := by intro hz; rw [hC, hz, Polynomial.C_0] at hf_ne; exact hf_ne rfl
            exact hf_nu (by rw [hC]; exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (f.coeff 0)⁻¹,
              by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)
          have hg_pos : 0 < g.natDegree := by
            by_contra h0
            have hd0 : g.natDegree = 0 := by omega
            have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
            have hc0 : g.coeff 0 ≠ 0 := by intro hz; rw [hC, hz, Polynomial.C_0] at hg_ne; exact hg_ne rfl
            exact hg_nu (by rw [hC]; exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (g.coeff 0)⁻¹,
              by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)
          have hdeg_sum : f.natDegree + g.natDegree = r := by
            have := congrArg Polynomial.natDegree hfg
            rw [hmK_deg, Polynomial.natDegree_mul hf_ne hg_ne] at this
            exact this.symm
          -- Pick a root `y0` of `f` in `Ω = AlgebraicClosure Kp`
          let Ω := AlgebraicClosure Kp
          let jKpΩ : Kp →+* Ω := algebraMap Kp Ω
          let jFqΩ : Fq →+* Ω := jKpΩ.comp jFqKp
          letI : Algebra Fq Ω := jFqΩ.toAlgebra
          have hfΩ_deg : (f.map jKpΩ).degree ≠ 0 := by
            intro h0
            have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
            rw [Polynomial.natDegree_map_eq_of_injective jKpΩ.injective] at this
            omega
          obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_root (f.map jKpΩ) hfΩ_deg
          have hy0_m : ((minpoly Fq α).map jFqΩ).IsRoot y0 := by
            have h1 : (mK.map jKpΩ).eval y0 = 0 := by
              rw [hfg, Polynomial.map_mul, Polynomial.eval_mul, hy0, zero_mul]
            simpa [mK, jFqΩ, Polynomial.map_map] using h1
          have hy0_qr : y0 ^ (q ^ r) = y0 := by
            rcases hm_dvd_Xqr with ⟨s, hs⟩
            have h1 := congrArg (fun u => (u.map jFqΩ).eval y0) hs
            simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
              Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul] at h1
            rw [hy0_m, zero_mul] at h1
            exact sub_eq_zero.mp h1
          have hy0_not_Fq : ∀ c : Fq, jFqΩ c ≠ y0 := by
            intro c hc
            have h0 : (minpoly Fq α).eval c = 0 := by
              apply jFqΩ.injective
              rw [map_zero, ← Polynomial.eval_map_apply, hc]
              exact hy0_m
            rcases Polynomial.dvd_iff_isRoot.mpr h0 with ⟨s, hs⟩
            rcases hm_irred.isUnit_or_isUnit hs with hu | hsu
            · exact (Polynomial.not_isUnit_X_sub_C c) hu
            · have hs0 := Polynomial.natDegree_eq_zero_of_isUnit hsu
              have hd := congrArg Polynomial.natDegree hs
              rw [hm_deg, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C c).ne_zero hsu.ne_zero,
                Polynomial.natDegree_X_sub_C, hs0] at hd
              have := hr.two_le; omega
          have hy0_frob_iff : ∀ t : ℕ, frobPow Fq Ω t y0 = y0 ↔ r ∣ t := by
            intro t
            have hy0_frob : frobPow Fq Ω r y0 = y0 := by rw [frobPow_apply]; exact hy0_qr
            constructor
            · intro ht
              by_contra hnd
              have hcopt : Nat.Coprime t r := (hr.coprime_iff_not_dvd.mpr hnd).symm
              obtain ⟨u, hu⟩ : ∃ u : ℕ, (u * t) % r = 1 := by
                let eM : Fin r ≃ Fin r := Equiv.ofBijective
                  (fun i : Fin r => ⟨(i.1 * t) % r, Nat.mod_lt _ hr.pos⟩)
                  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
                    have hmod : i.1 * t % r = j.1 * t % r := congrArg Fin.val hij
                    wlog hle : j.1 ≤ i.1 generalizing i j
                    · exact (this j i hij.symm hmod.symm (by omega)).symm
                    have hd1 : r ∣ (i.1 - j.1) * t := by
                      have h1 : j.1 * t ≡ i.1 * t [MOD r] := hmod.symm
                      rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_right t hle), ← Nat.sub_mul] at h1
                      exact h1
                    have hd2 : r ∣ i.1 - j.1 := hcopt.symm.dvd_of_dvd_mul_right hd1
                    have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hd2 (by omega)
                    exact Fin.ext (by omega), rfl⟩)
                exact ⟨(eM.symm ⟨1, hr.one_lt⟩).1, congrArg Fin.val (eM.apply_symm_apply ⟨1, hr.one_lt⟩)⟩
              have hfix_mul : ∀ m : ℕ, frobPow Fq Ω (m * t) y0 = y0 := by
                intro m
                induction m with
                | zero => simp [frobPow]
                | succ m ih => rw [Nat.succ_mul, add_comm, ← frobPow_comp, ih, ht]
              have hfix_mod : ∀ n : ℕ, frobPow Fq Ω n y0 = frobPow Fq Ω (n % r) y0 := by
                intro n
                have hdiv := (Nat.div_add_mod n r).symm
                conv_lhs => rw [hdiv, add_comm, ← frobPow_comp]
                have hr_mul : ∀ m : ℕ, frobPow Fq Ω (r * m) y0 = y0 := by
                  intro m
                  induction m with
                  | zero => simp [frobPow]
                  | succ m ih => rw [Nat.mul_succ, add_comm, ← frobPow_comp, ih, hy0_frob]
                rw [hr_mul]
              have hfix1 : frobPow Fq Ω 1 y0 = y0 := by
                rw [← hu, ← hfix_mod (u * t), hfix_mul u]
              rw [frobPow_apply, pow_one] at hfix1
              obtain ⟨c, hc⟩ := exists_eq_of_pow_card_eq jFqΩ hfix1
              exact hy0_not_Fq c hc
            · rintro ⟨m, rfl⟩
              induction m with
              | zero => simp [frobPow]
              | succ m ih => rw [Nat.mul_succ, add_comm, ← frobPow_comp, ih, hy0_frob]
          -- `frobPow Fq Ω (m * p.natDegree) y0` are `r` distinct roots of `f.map jKpΩ`!
          have hf_frob_root : ∀ m : Fin r,
              (f.map jKpΩ).IsRoot (frobPow Fq Ω (m.1 * p.natDegree) y0) := by
            intro m
            have hfrob_Kp : ∀ c : Kp, frobPow Fq Ω (m.1 * p.natDegree) (jKpΩ c) = jKpΩ c := by
              intro c
              have hc_pow : c ^ (q ^ p.natDegree) = c := by
                rw [← hcard_Kp]; exact FiniteField.pow_card c
              rw [frobPow_apply, ← map_pow]
              congr 1
              induction m.1 with
              | zero => simp
              | succ n ih => rw [Nat.succ_mul, pow_add, pow_mul, ih, hc_pow]
            have hev_frob : ∀ (u : Polynomial Kp),
                (u.map jKpΩ).eval (frobPow Fq Ω (m.1 * p.natDegree) y0) =
                  frobPow Fq Ω (m.1 * p.natDegree) ((u.map jKpΩ).eval y0) := by
              intro u
              induction u using Polynomial.induction_on' with
              | add u1 u2 hu1 hu2 =>
                rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, map_add, hu1, hu2]
              | monomial n c =>
                rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
                  map_mul, map_pow, hfrob_Kp c]
            rw [Polynomial.IsRoot, hev_frob, hy0, map_zero]
          let ySeq : Fin r → Ω := fun m => frobPow Fq Ω (m.1 * p.natDegree) y0
          have hySeq_inj : Function.Injective ySeq := by
            intro i j hij
            wlog hle : j.1 ≤ i.1 generalizing i j
            · exact (this hij.symm (by omega)).symm
            have hdiff : frobPow Fq Ω ((i.1 - j.1) * p.natDegree) y0 = y0 := by
              have h1 : frobPow Fq Ω (j.1 * p.natDegree) (frobPow Fq Ω ((i.1 - j.1) * p.natDegree) y0) =
                  frobPow Fq Ω (j.1 * p.natDegree) y0 := by
                rw [frobPow_comp, ← Nat.add_mul, Nat.add_sub_of_le hle]; exact hij
              exact (frobPow Fq Ω (j.1 * p.natDegree)).toRingHom.injective h1
            have hdvd := (hy0_frob_iff _).mp hdiff
            have hdvd' : r ∣ i.1 - j.1 := hcop.symm.dvd_of_dvd_mul_right hdvd
            have h0 := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
            exact Fin.ext (by omega)
          have hfΩ_ne : f.map jKpΩ ≠ 0 := fun h0 =>
            hf_ne (Polynomial.map_injective jKpΩ jKpΩ.injective (by rw [Polynomial.map_zero]; exact h0))
          have hsub : (Finset.univ.image ySeq).val ⊆ (f.map jKpΩ).roots := by
            intro z hz
            rw [Finset.mem_val, Finset.mem_image] at hz
            rcases hz with ⟨m, _, rfl⟩
            rw [Polynomial.mem_roots hfΩ_ne]
            exact hf_frob_root m
          have hcard : r ≤ (f.map jKpΩ).roots.card := by
            have h1 : (Finset.univ.image ySeq).card = r := by
              rw [Finset.card_image_of_injective _ hySeq_inj, Finset.card_fin]
            rw [← h1]
            exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image ySeq).nodup).mpr hsub)
          have hle := Polynomial.card_roots' (f.map jKpΩ)
          rw [Polynomial.natDegree_map_eq_of_injective jKpΩ.injective] at hle
          omega
      -- Since `mK` is monic irreducible and kills `Abar`, `mK ∣ Abar.charpoly` → `Abar.charpoly = mK`!
      have hAbar_int : IsIntegral Kp Abar := Algebra.IsIntegral.isIntegral Abar
      have hμ_monic : (minpoly Kp Abar).Monic := minpoly.monic hAbar_int
      have hμ_dvd_mK : minpoly Kp Abar ∣ mK := minpoly.dvd Kp Abar hAbar_minpoly
      have hμ_dvd_cp : minpoly Kp Abar ∣ Abar.charpoly :=
        minpoly.dvd Kp Abar (Matrix.aeval_self_charpoly Abar)
      have hμ_not_unit : ¬ IsUnit (minpoly Kp Abar) := by
        intro hu
        have h1 : minpoly Kp Abar = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero hμ_monic (Polynomial.natDegree_eq_zero_of_isUnit hu)
        have h0 : (1 : Matrix (Fin r) (Fin r) Kp) = 0 := by
          have := minpoly.aeval Kp Abar
          rw [h1, map_one] at this; exact this
        have h00 := congrArg (fun M : Matrix (Fin r) (Fin r) Kp => M ⟨0, hr.pos⟩ ⟨0, hr.pos⟩) h0
        simp at h00
      rcases hμ_dvd_mK with ⟨s, hs⟩
      have hμ_eq_mK : minpoly Kp Abar = mK := by
        rcases hmK_irred.isUnit_or_isUnit hs with hμu | hsu
        · exact absurd hμu hμ_not_unit
        · exact Polynomial.eq_of_monic_of_associated hμ_monic hmK_monic ⟨hsu.unit, by rw [hs, IsUnit.unit_spec]⟩
      rw [hμ_eq_mK] at hμ_dvd_cp
      rcases hμ_dvd_cp with ⟨t, ht⟩
      have hcp_monic : Abar.charpoly.Monic := Matrix.charpoly_monic Abar
      have hcp_deg : Abar.charpoly.natDegree = r := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have ht_ne : t ≠ 0 := by intro h0; rw [h0, mul_zero] at ht; exact hcp_monic.ne_zero ht
      have ht_deg : t.natDegree = 0 := by
        have := congrArg Polynomial.natDegree ht
        rw [hcp_deg, Polynomial.natDegree_mul hmK_monic.ne_zero ht_ne, hmK_deg] at this
        omega
      have htC := Polynomial.eq_C_of_natDegree_eq_zero ht_deg
      have htc : t.coeff 0 = 1 := by
        have := congrArg Polynomial.leadingCoeff ht
        rw [hcp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hmK_monic.leadingCoeff, one_mul,
          htC, Polynomial.leadingCoeff_C] at this
        exact this.symm
      rw [ht, htC, htc, Polynomial.C_1, mul_one]
  exact hAbar_charpoly

lemma tate_A_charpoly_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {r : ℕ} (hr : Nat.Prime r)
    {α : k} (hα : α ^ (Fintype.card Fq ^ r) = α)
    {p : Polynomial Fq} (hp_irred : Irreducible p)
    (e : TateModule Fq k α r p ≃ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
      (Fin r → AdicCompletion (Ideal.span {p}) (Polynomial Fq)))
    (hAbar_charpoly :
      let hα_frob : frobPow Fq k r α = α := by rw [frobPow_apply]; exact hα
      let I := Ideal.span {p}
      let A := tateReprOfEquiv α r p e ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi ⟨α, hα_frob⟩⟩
      (A.map (AdicCompletion.evalOneₐ I).toRingHom).charpoly =
        (minpoly Fq α).map ((Ideal.Quotient.mk I).comp Polynomial.C)) :
    let hα_frob : frobPow Fq k r α = α := by rw [frobPow_apply]; exact hα
    let Rp := AdicCompletion (Ideal.span {p}) (Polynomial Fq)
    let A := tateReprOfEquiv α r p e ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi ⟨α, hα_frob⟩⟩
    A.charpoly = (minpoly Fq α).map ((algebraMap (Polynomial Fq) Rp).comp Polynomial.C) := by
  classical
  have hα_frob : frobPow Fq k r α = α := by rw [frobPow_apply]; exact hα
  let α' : frobField Fq k r := ⟨α, hα_frob⟩
  set q := Fintype.card Fq
  let I := Ideal.span {p}
  let Rp := AdicCompletion I (Polynomial Fq)
  let Kp := Polynomial Fq ⧸ I
  haveI : IsDomain Rp := adicCompletion_isDomain hp_irred
  let A : Matrix (Fin r) (Fin r) Rp :=
    tateReprOfEquiv α r p e ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi α'⟩
  let jFqRp : Fq →+* Rp := (algebraMap (Polynomial Fq) Rp).comp Polynomial.C
  let jFqKp : Fq →+* Kp := (Ideal.Quotient.mk I).comp Polynomial.C
  have hm_dvd_Xqr : minpoly Fq α ∣ (Polynomial.X : Polynomial Fq) ^ (q ^ r) - Polynomial.X := by
    refine minpoly.dvd Fq α ?_
    rw [map_sub, map_pow, Polynomial.aeval_X, hα, sub_self]
  have hA_minpoly : Polynomial.aeval A ((minpoly Fq α).map jFqRp) = 0 :=
    tate_A_minpoly_zero hα_frob p e
  -- Step B: Lift `Abar.charpoly = mK` to `A.charpoly = (minpoly Fq α).map jFqRp` via Teichmüller!
  let K := FractionRing Rp
  let L := AlgebraicClosure K
  let jRL : Rp →+* L := (algebraMap K L).comp (algebraMap Rp K)
  have hjRL : Function.Injective jRL :=
    (algebraMap K L).injective.comp (IsFractionRing.injective Rp K)
  let jPolyL : Polynomial Fq →+* L := jRL.comp (algebraMap (Polynomial Fq) Rp)
  let jFqL : Fq →+* L := jPolyL.comp Polynomial.C
  letI : Algebra Fq L := jFqL.toAlgebra
  letI : Algebra Fq Rp := jFqRp.toAlgebra
  have hA_L_minpoly : Polynomial.aeval (A.map jRL) ((minpoly Fq α).map jFqL) = 0 := by
    have hcomp : jRL.comp jFqRp = jFqL := rfl
    rw [← hcomp, ← Polynomial.map_map, matrix_aeval_map]
    change jRL.mapMatrix _ = 0
    rw [hA_minpoly, map_zero]
  have hAL_root_qr : ∀ μ : L, (A.map jRL).charpoly.IsRoot μ → frobPow Fq L r μ = μ := by
    intro μ hμ
    obtain ⟨w, hw_ne, hw_eig⟩ := exists_eigenvector_of_charpoly_root (A.map jRL) hμ
    have haev_w : ∀ f : Polynomial L,
        (Polynomial.aeval (A.map jRL) f) *ᵥ w = (f.eval μ) • w := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f1 f2 hf1 hf2 => rw [map_add, Matrix.add_mulVec, hf1, hf2, Polynomial.eval_add, add_smul]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, ← Matrix.mulVec_mulVec,
          Matrix.smul_mulVec, Matrix.one_mulVec, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, mul_smul]
        congr 1
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw_eig,
            smul_smul, mul_comm]
    have h0 : (((minpoly Fq α).map jFqL).eval μ) • w = 0 := by
      rw [← haev_w, hA_L_minpoly, Matrix.zero_mulVec]
    have hroot_m : ((minpoly Fq α).map jFqL).eval μ = 0 :=
      (smul_eq_zero.mp h0).resolve_right hw_ne
    rcases hm_dvd_Xqr with ⟨s, hs⟩
    have h1 := congrArg (fun u => (u.map jFqL).eval μ) hs
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul] at h1
    rw [hroot_m, zero_mul] at h1
    rw [frobPow_apply]
    exact sub_eq_zero.mp h1
  have hA_charpoly_frob : ∀ n : ℕ, frobPow Fq Rp r (A.charpoly.coeff n) = A.charpoly.coeff n := by
    have hcp_frob : (A.map jRL).charpoly.map (frobPow Fq L r).toRingHom = (A.map jRL).charpoly := by
      have hprod := (IsAlgClosed.splits (A.map jRL).charpoly).eq_prod_roots_of_monic
        (Matrix.charpoly_monic (A.map jRL))
      conv_lhs => rw [hprod]
      rw [Polynomial.map_multiset_prod, Multiset.map_map]
      have hmap_eq : Multiset.map (Polynomial.map (frobPow Fq L r).toRingHom ∘
          fun a => Polynomial.X - Polynomial.C a) (A.map jRL).charpoly.roots =
          Multiset.map (fun a => Polynomial.X - Polynomial.C a) (A.map jRL).charpoly.roots := by
        refine Multiset.map_congr rfl fun μ hμ => ?_
        have hroot : (A.map jRL).charpoly.IsRoot μ :=
          (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hμ
        simp [hAL_root_qr μ hroot]
      rw [hmap_eq, ← hprod]
    intro n
    apply hjRL
    have hn := congrArg (fun f => f.coeff n) hcp_frob
    rw [Polynomial.coeff_map, Matrix.charpoly_map, Polynomial.coeff_map] at hn
    change (frobPow Fq L r) (jRL (A.charpoly.coeff n)) = jRL (A.charpoly.coeff n) at hn
    rw [frobPow_apply] at hn ⊢
    rw [map_pow]
    exact hn
  show A.charpoly = (minpoly Fq α).map jFqRp
  apply Polynomial.ext; intro n
  set c : Rp := A.charpoly.coeff n
  set m : Rp := ((minpoly Fq α).map jFqRp).coeff n
  set d : Rp := c - m
  have hc_frob : frobPow Fq Rp r c = c := hA_charpoly_frob n
  have hm_frob : frobPow Fq Rp r m = m := by
    dsimp only [m]
    rw [Polynomial.coeff_map]
    exact (frobPow Fq Rp r).commutes _
  have hd_frob : d ^ (q ^ r) = d := by
    have h1 : frobPow Fq Rp r d = d := by
      dsimp only [d]; rw [map_sub, hc_frob, hm_frob]
    rwa [frobPow_apply] at h1
  have hd_eval1 : AdicCompletion.evalOneₐ I d = 0 := by
    have hbar := congrArg (fun f => f.coeff n) hAbar_charpoly
    change (A.map (AdicCompletion.evalOneₐ I).toRingHom).charpoly.coeff n =
      ((minpoly Fq α).map jFqKp).coeff n at hbar
    rw [Matrix.charpoly_map, Polynomial.coeff_map] at hbar
    dsimp only [d, c, m]
    rw [map_sub]
    change (AdicCompletion.evalOneₐ I).toRingHom (A.charpoly.coeff n) -
      (AdicCompletion.evalOneₐ I).toRingHom (((minpoly Fq α).map jFqRp).coeff n) = 0
    rw [hbar]
    have hcomp : (AdicCompletion.evalOneₐ I).toRingHom.comp jFqRp = jFqKp := by
      ext x; exact adicCompletion_evalOneₐ_of_eq_mk p (Polynomial.C x)
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    change jFqKp ((minpoly Fq α).coeff n) -
      ((AdicCompletion.evalOneₐ I).toRingHom.comp jFqRp) ((minpoly Fq α).coeff n) = 0
    rw [hcomp, sub_self]
  have hd_a1 : AdicCompletion.evalₐ I 1 d = 0 := by
    have hq := ideal_quotient_mk_out (AdicCompletion.evalₐ I 1 d)
    have hfac := congrArg (Ideal.Quotient.factor (show I ^ 1 ≤ I by simp)) hq
    rw [Ideal.Quotient.factor_mk, AdicCompletion.factorₐ_evalₐ_one, hd_eval1] at hfac
    have hmem : Quotient.out (AdicCompletion.evalₐ I 1 d) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp hfac
    rw [← hq, Ideal.Quotient.eq_zero_iff_mem]
    simpa using hmem
  have hd_div : ∀ t : ℕ, 1 ≤ t → ∃ y : Rp, d = algebraMap (Polynomial Fq) Rp (p ^ t) * y := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        exact adicCompletion_exists_mul_pow_of_evalₐ_eq_zero hp_irred.ne_zero 1 d hd_a1
      · obtain ⟨y, hy⟩ := ih (by omega)
        have hqr_ge : 2 ≤ q ^ r := by
          have hq2 : 2 ≤ q := Fintype.one_lt_card
          calc 2 ≤ q := hq2
            _ = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ r := Nat.pow_le_pow_right (by omega) hr.pos
        have ht1 : 1 ≤ t := by omega
        have hle : t + 1 ≤ t * q ^ r := by nlinarith
        refine ⟨algebraMap (Polynomial Fq) Rp (p ^ (t * q ^ r - (t + 1))) * y ^ (q ^ r), ?_⟩
        calc d = d ^ (q ^ r) := hd_frob.symm
          _ = (algebraMap (Polynomial Fq) Rp (p ^ t) * y) ^ (q ^ r) := by rw [hy]
          _ = algebraMap (Polynomial Fq) Rp (p ^ (t * q ^ r)) * y ^ (q ^ r) := by
            rw [mul_pow, ← map_pow, ← pow_mul]
          _ = algebraMap (Polynomial Fq) Rp (p ^ (t + 1)) *
                (algebraMap (Polynomial Fq) Rp (p ^ (t * q ^ r - (t + 1))) * y ^ (q ^ r)) := by
            rw [← mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_of_le hle]
  have hd0 : d = 0 := AdicCompletion.ext_evalₐ fun t => by
    rw [map_zero]
    cases t with
    | zero => exact adicCompletion_evalₐ_zero p d
    | succ t =>
      obtain ⟨y, hy⟩ := hd_div (t + 1) (by omega)
      rw [hy, map_mul, adicCompletion_evalₐ_of_eq_mk,
        (ideal_quotient_mk_pow_eq_zero_iff p (t + 1) (p ^ (t + 1))).mpr dvd_rfl, zero_mul]
  exact sub_eq_zero.mp hd0

lemma tate_det_of_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {r : ℕ} (hr : Nat.Prime r)
    (hk : Fintype.card k = Fintype.card Fq ^ (r * r))
    {α : k} (hα : α ^ (Fintype.card Fq ^ r) = α) (hα_not : ∀ c : Fq, algebraMap Fq k c ≠ α)
    (a : Polynomial (frobField Fq k r)) (D : Polynomial Fq)
    (hD : (∏ i : Fin r, (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r i.1)) a) =
      D.map (algebraMap Fq (frobField Fq k r)))
    {p : Polynomial Fq} (hp_monic : p.Monic) (hp_irred : Irreducible p) (hp_ne : p ≠ minpoly Fq α) :
    LinearMap.det (tateAction (Fq := Fq) α r p
      ⟨evalPhiT (Fq := Fq) α r a, evalPhiT_mem_endPhi α r a⟩) =
      algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) D := by
  classical
  have hα_frob : frobPow Fq k r α = α := by rw [frobPow_apply]; exact hα
  let α' : frobField Fq k r := ⟨α, hα_frob⟩
  let I := Ideal.span {p}
  let Rp := AdicCompletion I (Polynomial Fq)
  haveI : IsDomain Rp := adicCompletion_isDomain hp_irred
  obtain ⟨e, hv_act, hv_indep, hv_span⟩ := tateModule_free_with_basis hr.pos α hp_monic hp_irred hp_ne
  let πp : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) Rp :=
    tateReprOfEquiv α r p e
  rw [← tateReprOfEquiv_det α r p e]
  let A : Matrix (Fin r) (Fin r) Rp := πp ⟨SkewPoly.C Fq α, skewPoly_C_mem_endPhi α'⟩
  let jFqRp : Fq →+* Rp := (algebraMap (Polynomial Fq) Rp).comp Polynomial.C
  have hAbar_charpoly := tate_Abar_charpoly_eq hr hk hα hα_not hp_monic hp_irred hp_ne e
    hv_act hv_indep hv_span
  have hA_charpoly : A.charpoly = (minpoly Fq α).map jFqRp :=
    tate_A_charpoly_eq hr hα hp_irred e hAbar_charpoly
  have hkr_gen : ∀ c : frobField Fq k r, ∃ g : Polynomial Fq, Polynomial.aeval α' g = c :=
    frobField_gen_by_prim hr (dvd_mul_right r r) hk hα_frob hα_not
  -- Step C: Diagonalize `A.map jRL` over `L` and compute `(πp (evalPhiT α r a)).det`!
  let K := FractionRing Rp
  let L := AlgebraicClosure K
  let jRL : Rp →+* L := (algebraMap K L).comp (algebraMap Rp K)
  have hjRL : Function.Injective jRL :=
    (algebraMap K L).injective.comp (IsFractionRing.injective Rp K)
  let jPolyL : Polynomial Fq →+* L := jRL.comp (algebraMap (Polynomial Fq) Rp)
  let jFqL : Fq →+* L := jPolyL.comp Polynomial.C
  letI : Algebra Fq L := jFqL.toAlgebra
  haveI : Fintype (frobField Fq k r) := Fintype.ofFinite _
  haveI : Algebra.IsAlgebraic Fq (frobField Fq k r) := Algebra.IsAlgebraic.of_finite Fq _
  let ι : frobField Fq k r →ₐ[Fq] L := IsAlgClosed.lift
  have hι_Fq : ∀ c : Fq, ι (algebraMap Fq (frobField Fq k r) c) = jFqL c := fun c => ι.commutes c
  let ιPoly : Polynomial (frobField Fq k r) →+* L :=
    Polynomial.eval₂RingHom ι.toRingHom (jPolyL Polynomial.X)
  have hιPoly_map : ∀ f : Polynomial Fq,
      ιPoly (f.map (algebraMap Fq (frobField Fq k r))) = jPolyL f := by
    intro f
    dsimp only [ιPoly]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
    have hcomp : ι.toRingHom.comp (algebraMap Fq (frobField Fq k r)) = jPolyL.comp Polynomial.C := by
      ext c; exact hι_Fq c
    rw [hcomp]
    induction f using Polynomial.induction_on' with
    | add f1 f2 hf1 hf2 => rw [Polynomial.eval₂_add, map_add, hf1, hf2]
    | monomial n c =>
      rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rfl
  let αL : Fin r → L := fun i => ι (frobPowHom (Fq := Fq) (k := k) r i.1 α')
  have hαL_inj : Function.Injective αL := by
    intro i j hij
    have hk_eq : frobPow Fq k i.1 α = frobPow Fq k j.1 α :=
      congrArg Subtype.val (ι.toRingHom.injective hij)
    wlog hle : j.1 ≤ i.1 generalizing i j
    · exact (this hij.symm hk_eq.symm (by omega)).symm
    have hdiff : frobPow Fq k (i.1 - j.1) α = α := by
      have h1 : frobPow Fq k j.1 (frobPow Fq k (i.1 - j.1) α) = frobPow Fq k j.1 α := by
        rw [frobPow_comp, Nat.add_sub_of_le hle]; exact hk_eq
      exact (frobPow Fq k j.1).toRingHom.injective h1
    have hdvd := (frobPow_eq_self_iff_dvd hr hα_frob hα_not _).mp hdiff
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  have hαL_root : ∀ i : Fin r, (A.map jRL).charpoly.IsRoot (αL i) := by
    intro i
    rw [Matrix.charpoly_map, hA_charpoly, Polynomial.map_map]
    have hcomp : jRL.comp jFqRp = jFqL := rfl
    rw [hcomp, Polynomial.IsRoot]
    have hprod_k := minpoly_map_eq_prod_frob hr (dvd_mul_right r r) (Nat.coprime_one_left r) hk
      hα_frob hα_not
    have hprod_kr : (minpoly Fq α).map (algebraMap Fq (frobField Fq k r)) =
        ∏ j : Fin r, (Polynomial.X - Polynomial.C (frobPowHom (Fq := Fq) (k := k) r j.1 α')) := by
      refine Polynomial.map_injective (frobField Fq k r).val.toRingHom Subtype.val_injective ?_
      rw [Polynomial.map_map, Polynomial.map_prod]
      have hc : (frobField Fq k r).val.toRingHom.comp (algebraMap Fq (frobField Fq k r)) =
          algebraMap Fq k := by ext c; rfl
      rw [hc, hprod_k]
      refine Finset.prod_congr rfl fun j _ => by simp [frobPowHom_apply, α']
    have hcomp2 : ι.toRingHom.comp (algebraMap Fq (frobField Fq k r)) = jFqL := by
      ext c; exact hι_Fq c
    rw [← hcomp2, ← Polynomial.map_map, hprod_kr, Polynomial.map_prod, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [αL]
  have hex_vL : ∀ i : Fin r, ∃ w : Fin r → L, w ≠ 0 ∧ (A.map jRL) *ᵥ w = αL i • w := fun i =>
    exists_eigenvector_of_charpoly_root (A.map jRL) (hαL_root i)
  choose vL hvL_ne hvL_eig using hex_vL
  obtain ⟨Q, Qinv, hQ1, hQ2, hAQ⟩ :=
    matrix_diagonalize_of_distinct_eigenvectors (A.map jRL) αL hαL_inj vL hvL_ne hvL_eig
  let πL : EndPhi Fq k α r →+* Matrix (Fin r) (Fin r) L := jRL.mapMatrix.comp πp.toRingHom
  have hπL_drinfeld : ∀ f : Polynomial Fq,
      πL (drinfeldPhiEnd (Fq := Fq) α r f) = jPolyL f • (1 : Matrix (Fin r) (Fin r) L) := by
    intro f
    change (πp (algebraMap (Polynomial Fq) (EndPhi Fq k α r) f)).map jRL = _
    rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
    apply Matrix.ext; intro i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq, Pi.algebraMap_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, jPolyL, RingHom.coe_comp,
        Function.comp_apply]
    · simp only [Matrix.map_apply, Matrix.diagonal_apply_ne _ hij, map_zero, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
  have hC_Q : ∀ c : frobField Fq k r,
      πL ⟨SkewPoly.C Fq c.1, skewPoly_C_mem_endPhi c⟩ * Q =
        Q * Matrix.diagonal (fun i : Fin r => ι (frobPowHom (Fq := Fq) (k := k) r i.1 c)) := by
    intro c
    obtain ⟨g, rfl⟩ := hkr_gen c
    have hπL_g : πL ⟨SkewPoly.C Fq (Polynomial.aeval α' g).1, skewPoly_C_mem_endPhi _⟩ =
        Polynomial.aeval (A.map jRL) (g.map jFqL) := by
      change (πp ⟨SkewPoly.C Fq (Polynomial.aeval α' g).1, skewPoly_C_mem_endPhi _⟩).map jRL = _
      rw [tate_repr_C_aeval hα_frob p e g, ← matrix_aeval_map jRL A (g.map jFqRp),
        Polynomial.map_map]
      rfl
    rw [hπL_g]
    have hpow_Q : ∀ n : ℕ, (A.map jRL) ^ n * Q = Q * Matrix.diagonal (fun i => αL i ^ n) := by
      intro n
      induction n with
      | zero => simp [Matrix.diagonal_one]
      | succ n ih =>
        rw [pow_succ, Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
          Matrix.diagonal_mul_diagonal]
        congr 1; congr 1; funext i; rw [pow_succ]
    have haev_Q : ∀ u : Polynomial L,
        Polynomial.aeval (A.map jRL) u * Q = Q * Matrix.diagonal (fun i => u.eval (αL i)) := by
      intro u
      induction u using Polynomial.induction_on' with
      | add u1 u2 hu1 hu2 =>
        rw [map_add, add_mul, hu1, hu2, ← mul_add]
        congr 1; apply Matrix.ext; intro i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Polynomial.eval_add]
        · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, add_zero]
      | monomial n x =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_mul, hpow_Q n, ← Matrix.mul_smul]
        congr 1; apply Matrix.ext; intro i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, mul_zero]
    rw [haev_Q (g.map jFqL)]
    congr 1; congr 1; funext i
    have hev_g : ∀ u : Polynomial Fq,
        (u.map jFqL).eval (αL i) =
          ι (frobPowHom (Fq := Fq) (k := k) r i.1 (Polynomial.aeval α' u)) := by
      intro u
      induction u using Polynomial.induction_on' with
      | add g1 g2 hg1 hg2 =>
        rw [Polynomial.map_add, Polynomial.eval_add, map_add, map_add, map_add, hg1, hg2]
      | monomial n x =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, map_mul, map_pow, frobPowHom_algebraMap, map_mul, map_pow, hι_Fq]
    exact hev_g g
  have hevalPhiT_Q : ∀ f : Polynomial (frobField Fq k r),
      πL ⟨evalPhiT (Fq := Fq) α r f, evalPhiT_mem_endPhi α r f⟩ * Q =
        Q * Matrix.diagonal (fun i : Fin r =>
          ιPoly (f.map (frobPowHom (Fq := Fq) (k := k) r i.1))) := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f1 f2 hf1 hf2 =>
      have hadd_sub : (⟨evalPhiT (Fq := Fq) α r (f1 + f2), evalPhiT_mem_endPhi α r _⟩ :
            EndPhi Fq k α r) =
          ⟨evalPhiT (Fq := Fq) α r f1, evalPhiT_mem_endPhi α r f1⟩ +
          ⟨evalPhiT (Fq := Fq) α r f2, evalPhiT_mem_endPhi α r f2⟩ :=
        Subtype.ext (evalPhiT_add α r f1 f2)
      rw [hadd_sub, map_add, add_mul, hf1, hf2, ← mul_add]
      congr 1; apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij; simp [Polynomial.map_add, map_add]
      · simp [hij]
    | monomial n c =>
      have hmon_sub : (⟨evalPhiT (Fq := Fq) α r (Polynomial.monomial n c),
            evalPhiT_mem_endPhi α r _⟩ : EndPhi Fq k α r) =
          ⟨SkewPoly.C Fq c.1, skewPoly_C_mem_endPhi c⟩ *
            drinfeldPhiEnd (Fq := Fq) α r (Polynomial.X ^ n) := by
        apply Subtype.ext
        change evalPhiT (Fq := Fq) α r (Polynomial.monomial n c) = _
        rw [Subalgebra.coe_mul, evalPhiT_monomial]
        congr 1
        change (phiT (Fq := Fq) α r) ^ n = drinfeldPhi (Fq := Fq) α r (Polynomial.X ^ n)
        unfold drinfeldPhi
        rw [map_pow, Polynomial.aeval_X]
      rw [hmon_sub, map_mul, Matrix.mul_assoc, hπL_drinfeld (Polynomial.X ^ n),
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hC_Q c, ← Matrix.mul_smul]
      congr 1; apply Matrix.ext; intro i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
          Polynomial.map_monomial, ιPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
          map_pow, AlgHom.coe_toRingHom]
        exact mul_comm _ _
      · simp only [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij, smul_eq_mul, mul_zero]
  -- Extract determinant via `hjRL`!
  apply hjRL
  rw [RingHom.map_det]
  change (πL ⟨evalPhiT (Fq := Fq) α r a, evalPhiT_mem_endPhi α r a⟩).det = jPolyL D
  have hconj : πL ⟨evalPhiT (Fq := Fq) α r a, evalPhiT_mem_endPhi α r a⟩ =
      Q * Matrix.diagonal (fun i : Fin r =>
        ιPoly (a.map (frobPowHom (Fq := Fq) (k := k) r i.1))) * Qinv := by
    rw [← hevalPhiT_Q a, Matrix.mul_assoc, hQ1, Matrix.mul_one]
  rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_comm _ Qinv.det, ← mul_assoc,
    ← Matrix.det_mul, hQ2, Matrix.det_one, one_mul, Matrix.det_diagonal, ← map_prod]
  have hD' : (∏ i : Fin r, a.map (frobPowHom (Fq := Fq) (k := k) r i.1)) =
      D.map (algebraMap Fq (frobField Fq k r)) := hD
  rw [hD', hιPoly_map]

lemma uEx_eq_evalPhiT_of_eq {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    {r : ℕ} {α : k} (hα : α ^ (Fintype.card Fq ^ r) = α) (lam mu : frobField Fq k r) :
    ∃ hα_frob : frobPow Fq k r α = α,
      let α' : frobField Fq k r := ⟨α, hα_frob⟩
      SkewPoly.C Fq lam.1 +
        phiT (Fq := Fq) α r * SkewPoly.C Fq mu.1 * (SkewPoly.tau Fq k) ^ r +
        drinfeldPhi (Fq := Fq) α r (Polynomial.X ^ 2 + 1) * (SkewPoly.tau Fq k) ^ (2 * r) =
      evalPhiT (Fq := Fq) α r
        (Polynomial.C lam +
          (Polynomial.X : Polynomial (frobField Fq k r)) * Polynomial.C mu *
            ((Polynomial.X : Polynomial (frobField Fq k r)) - Polynomial.C α') +
          ((Polynomial.X : Polynomial (frobField Fq k r)) ^ 2 + 1) *
            ((Polynomial.X : Polynomial (frobField Fq k r)) - Polynomial.C α') ^ 2) := by
  have hα_frob : frobPow Fq k r α = α := by rw [frobPow_apply]; exact hα
  refine ⟨hα_frob, ?_⟩
  let α' : frobField Fq k r := ⟨α, hα_frob⟩
  have htau_r : (SkewPoly.tau Fq k) ^ r =
      evalPhiT (Fq := Fq) α r (Polynomial.X - Polynomial.C α') := by
    rw [evalPhiT_sub, evalPhiT_X, evalPhiT_C]
    unfold phiT
    simp [α']
  have htau_2r : (SkewPoly.tau Fq k) ^ (2 * r) =
      evalPhiT (Fq := Fq) α r ((Polynomial.X - Polynomial.C α') ^ 2) := by
    rw [evalPhiT_pow, ← htau_r, ← pow_mul, mul_comm r 2]
  have hphi_mu : phiT (Fq := Fq) α r * SkewPoly.C Fq mu.1 =
      evalPhiT (Fq := Fq) α r (Polynomial.X * Polynomial.C mu) := by
    rw [evalPhiT_mul, evalPhiT_X, evalPhiT_C]
  have hphi_X2 : drinfeldPhi (Fq := Fq) α r (Polynomial.X ^ 2 + 1) =
      evalPhiT (Fq := Fq) α r (Polynomial.X ^ 2 + 1) := by
    rw [← evalPhiT_map_eq_drinfeldPhi]
    simp
  dsimp only
  rw [evalPhiT_add, evalPhiT_add, evalPhiT_C, evalPhiT_mul, ← hphi_mu, ← htau_r, evalPhiT_mul,
    ← hphi_X2, ← htau_2r]

lemma tate_det_of_repr_det {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Fintype k]
    [Algebra Fq k] {r : ℕ} (hr : 0 < r) {α : k} (u : EndPhi Fq k α r) (D : Polynomial Fq)
    (hrep : ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
      algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
      ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
        (π u).det = algebraMap (Polynomial Fq) R D)
    {p : Polynomial Fq} (hp_monic : p.Monic) (hp_irred : Irreducible p) (hp_ne : p ≠ minpoly Fq α) :
    LinearMap.det (tateAction (Fq := Fq) α r p u) =
      algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) D := by
  haveI : IsDomain (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) :=
    adicCompletion_isDomain hp_irred
  have hM_Rp : algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq))
      (minpoly Fq α) ≠ 0 := by
    intro h0
    have hm0 := adicCompletion_algebraMap_injective hp_irred (h0.trans (map_zero _).symm)
    exact (minpoly.monic (Algebra.IsIntegral.isIntegral (R := Fq) α)).ne_zero hm0
  obtain ⟨e, _, _, _⟩ := tateModule_free_with_basis hr α hp_monic hp_irred hp_ne
  rw [← tateReprOfEquiv_det α r p e]
  exact hrep (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) hM_Rp (tateReprOfEquiv α r p e)

end Mo487672Proof

theorem OMA.solution : type_of% @OMA.S_mo_487672.main := by
  intro Fq k _ _ _ _ _ ℓ r hℓ hr hk α hα hα_not
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `T_p(φ) ≃ₗ[R_p] R_p^r` for every monic irreducible `p ≠ minpoly Fq α`
    intro p hp_monic hp_irred hp_ne
    obtain ⟨e, _, _, _⟩ :=
      Mo487672Proof.tateModule_free_with_basis hr.pos α hp_monic hp_irred hp_ne
    exact ⟨e⟩
  · -- Part 2: `ℓ ≠ r`
    intro hne
    refine ⟨Mo487672Proof.drinfeldPhi_minpoly_eq_tau_pow hℓ hr hne hk hα hα_not,
      fun u => Mo487672Proof.endPhi_eq_sum_of_ne hℓ hr hne hα hα_not u, ?_, ?_, ?_⟩
    · -- General `a : Fin r → k_r[T]`
      intro a
      have hmem := Mo487672Proof.sum_evalPhiT_tau_mem_endPhi hℓ hα hα_not a
      obtain ⟨P, D, hP, hD⟩ := Mo487672Proof.cyclicMatOfCoeffs_descent hℓ hr hne (α := α) a
      have hrep : ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
          algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
          ∀ π : OMA.S_mo_487672.EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
            (π ⟨_, hmem⟩).charpoly = P.map (algebraMap (Polynomial Fq) R) ∧
            (π ⟨_, hmem⟩).det = algebraMap (Polynomial Fq) R D :=
        fun R _ _ _ hM_R π =>
          Mo487672Proof.repr_charpoly_and_det_eq hℓ hr hne hk hα hα_not a hmem P D hP hD R hM_R π
      exact ⟨hmem, P, D, hP, hD, hrep, fun p hm hi hne_p =>
        Mo487672Proof.tate_det_of_repr_det hr.pos ⟨_, hmem⟩ D
          (fun R _ _ _ hM π => (hrep R hM π).2) hm hi hne_p⟩
    · -- Benchmark `u = λ + τ^ℓ`
      intro lam
      obtain ⟨hmem, hrep⟩ := Mo487672Proof.benchmark_lam_tau_det_charpoly hℓ hr hne hk hα hα_not lam
      exact ⟨hmem, hrep, fun p hm hi hne_p =>
        Mo487672Proof.tate_det_of_repr_det hr.pos ⟨_, hmem⟩ _
          (fun R _ _ _ hM π => (hrep R hM π).1) hm hi hne_p⟩
    · -- Target `uEx = λ + φ_T * μ * τ^ℓ + φ_{T^2+1} * τ^{2ℓ}`
      intro lam mu
      obtain ⟨hmem, hr2, hr3, hrge3⟩ :=
        Mo487672Proof.target_uEx_formulas hℓ hr hne hk hα hα_not lam mu
      refine ⟨hmem, ?_, ?_, ?_⟩
      · intro h2
        exact ⟨hr2 h2, fun p hm hi hne_p =>
          Mo487672Proof.tate_det_of_repr_det hr.pos ⟨_, hmem⟩ _ (hr2 h2) hm hi hne_p⟩
      · intro h3
        exact ⟨hr3 h3, fun p hm hi hne_p =>
          Mo487672Proof.tate_det_of_repr_det hr.pos ⟨_, hmem⟩ _ (hr3 h3) hm hi hne_p⟩
      · intro hge3
        obtain ⟨D, hD, hrepD⟩ := hrge3 hge3
        exact ⟨D, hD, hrepD, fun p hm hi hne_p =>
          Mo487672Proof.tate_det_of_repr_det hr.pos ⟨_, hmem⟩ D hrepD hm hi hne_p⟩
  · -- Part 3: `ℓ = r`
    intro heq
    cases heq
    refine ⟨fun u => Mo487672Proof.endPhi_eq_evalPhiT_of_eq hr hα hα_not u, ?_, ?_⟩
    · intro a
      obtain ⟨D, hD⟩ := Mo487672Proof.norm_poly_descent_of_eq hr a
      refine ⟨Mo487672Proof.evalPhiT_mem_endPhi α ℓ a, D, hD, ?_⟩
      intro p hp_monic hp_irred hp_ne
      exact Mo487672Proof.tate_det_of_eq hr hk hα hα_not a D hD hp_monic hp_irred hp_ne
    · intro lam mu
      exact Mo487672Proof.uEx_eq_evalPhiT_of_eq hα lam mu


