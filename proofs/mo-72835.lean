import OMAStatements.S_mo_72835

open OMA.S_mo_72835
open scoped PowerSeries Classical

namespace OMA.P_mo_72835

/-! ## Section 1: Norm, Ramification Index, and Normalized Valuation on Finite Extensions of Q_p -/

section LocalFieldNorm

variable {p : ℕ} [hp : Fact p.Prime]

private lemma prime_pos : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.pos

private lemma prime_one_lt : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast hp.out.one_lt

private lemma norm_K_eq {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (x : K) :
    ‖x‖ = ‖(x : PadicAlgCl p)‖ := rfl

private lemma norm_K_nonarch {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (x y : K) :
    ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p (x : PadicAlgCl p) (y : PadicAlgCl p)

private lemma norm_K_sub_le {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (x y : K) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_K_nonarch x (-y)

private lemma norm_K_add_eq_left {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {x y : K}
    (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (norm_K_nonarch x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push_neg at hlt
    have hx : x = (x + y) - y := by ring
    have h1 : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      conv_lhs => rw [hx]
      exact norm_K_sub_le (x + y) y
    exact not_lt.mpr h1 (max_lt hlt h)

private lemma norm_K_sub_eq_left {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {x y : K}
    (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg]
  exact norm_K_add_eq_left (by simpa [norm_neg] using h)

private lemma norm_K_sum_le {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {ι : Type*}
    (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖∑ i ∈ s, f i‖ ≤ M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (norm_K_nonarch _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_K_ratCast {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (q : ℚ) :
    ‖(q : K)‖ = (padicNorm p q : ℝ) := by
  have h1 : ((q : K) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (q : ℚ_[p]) := by
    simp
  rw [norm_K_eq, h1, PadicAlgCl.norm_extends, Padic.eq_padicNorm]

private lemma norm_K_algebraMap_rat {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (q : ℚ) :
    ‖algebraMap ℚ K q‖ = (padicNorm p q : ℝ) := by
  simpa using norm_K_ratCast (K := K) q

private lemma norm_K_ratCast_eq_zpow {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {q : ℚ}
    (hq : q ≠ 0) : ‖(q : K)‖ = (p : ℝ) ^ (-padicValRat p q) := by
  have h1 : ((q : K) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (q : ℚ_[p]) := by
    simp
  rw [norm_K_eq, h1, PadicAlgCl.norm_extends,
    Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hq), Padic.valuation_ratCast]

private lemma norm_K_p (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  have h1 : ((p : K) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by
    simp
  rw [norm_K_eq, h1, PadicAlgCl.norm_extends, Padic.norm_p]

private lemma norm_K_natCast_le_one {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (n : ℕ) :
    ‖(n : K)‖ ≤ 1 := by
  have h1 : ((n : K) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (n : ℚ_[p]) := by
    simp
  rw [norm_K_eq, h1, PadicAlgCl.norm_extends]
  simpa using Padic.norm_int_le_one (n : ℤ)

private lemma norm_K_intCast_le_one {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (n : ℤ) :
    ‖(n : K)‖ ≤ 1 := by
  have h1 : ((n : K) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (n : ℚ_[p]) := by
    simp
  rw [norm_K_eq, h1, PadicAlgCl.norm_extends]
  exact Padic.norm_int_le_one n

private lemma norm_K_natCast_eq_one {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {n : ℕ}
    (hn : ¬ p ∣ n) : ‖(n : K)‖ = 1 := by
  have h0 : (n : ℚ) ≠ 0 := by
    intro h
    have : n = 0 := by exact_mod_cast h
    exact hn (this ▸ dvd_zero p)
  have hv : padicValRat p (n : ℚ) = 0 := by
    rw [padicValRat.of_nat]
    exact_mod_cast padicValNat.eq_zero_of_not_dvd hn
  rw [show (n : K) = ((n : ℚ) : K) by simp, norm_K_ratCast_eq_zpow h0, hv, neg_zero, zpow_zero]

private lemma norm_K_intCast_eq_zpow {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {n : ℤ}
    (hn : n ≠ 0) : ‖(n : K)‖ = (p : ℝ) ^ (-(padicValInt p n : ℤ)) := by
  have hq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hv : padicValRat p (n : ℚ) = (padicValInt p n : ℤ) := by
    simpa using padicValRat.of_int n
  rw [show (n : K) = ((n : ℚ) : K) by simp, norm_K_ratCast_eq_zpow hq, hv]

private lemma zpow_prime_inj {a b : ℤ} (h : (p : ℝ) ^ a = (p : ℝ) ^ b) : a = b :=
  (zpow_right_strictMono₀ (prime_one_lt (p := p))).injective h

private lemma zpow_prime_le_iff {a b : ℤ} : (p : ℝ) ^ a ≤ (p : ℝ) ^ b ↔ a ≤ b :=
  (zpow_right_strictMono₀ (prime_one_lt (p := p))).le_iff_le

private lemma zpow_prime_lt_iff {a b : ℤ} : (p : ℝ) ^ a < (p : ℝ) ^ b ↔ a < b :=
  (zpow_right_strictMono₀ (prime_one_lt (p := p))).lt_iff_lt

private lemma pow_eq_pow_of_nonneg {a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 < n)
    (h : a ^ n = b ^ n) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_pow_left₀ hlt ha hn.ne').ne h
  · exact (pow_lt_pow_left₀ hgt hb hn.ne').ne' h

private lemma exists_pow_finrank_eq_zpow
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (x : K) (hx : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ (Module.finrank ℚ_[p] K) = (p : ℝ) ^ (-k) := by
  set d := Module.finrank ℚ_[p] K
  have hxi : IsIntegral ℚ_[p] (x : PadicAlgCl p) := (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have hmem : (x : PadicAlgCl p) ∈ K := x.2
  have hle : IntermediateField.adjoin ℚ_[p] {(x : PadicAlgCl p)} ≤ K :=
    IntermediateField.adjoin_simple_le_iff.mpr hmem
  let e_emb : IntermediateField.adjoin ℚ_[p] {(x : PadicAlgCl p)} →ₐ[ℚ_[p]] K :=
    IntermediateField.inclusion hle
  have hm_dvd : (minpoly ℚ_[p] (x : PadicAlgCl p)).natDegree ∣ d := by
    have hxiK : IsIntegral ℚ_[p] x := IsIntegral.of_finite ℚ_[p] x
    have hmp : minpoly ℚ_[p] x = minpoly ℚ_[p] (x : PadicAlgCl p) := by
      exact (minpoly.algebraMap_eq K.val.injective x).symm
    rw [← hmp]
    exact minpoly.degree_dvd hxiK
  obtain ⟨q, hq⟩ := hm_dvd
  set f := minpoly ℚ_[p] (x : PadicAlgCl p)
  have hm_pos : 0 < f.natDegree := minpoly.natDegree_pos hxi
  have hx_ne : (x : PadicAlgCl p) ≠ 0 := by exact_mod_cast hx
  have hc0_ne : f.coeff 0 ≠ 0 := by
    intro hc0
    have hX : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr hc0
    have hirr : Irreducible f := minpoly.irreducible hxi
    obtain ⟨q, hq⟩ := hX
    have hq_unit : IsUnit q :=
      (hirr.isUnit_or_isUnit hq).resolve_left Polynomial.not_isUnit_X
    obtain ⟨c, hc, hqc⟩ := Polynomial.isUnit_iff.mp hq_unit
    have h0 : Polynomial.aeval (x : PadicAlgCl p) f = 0 := minpoly.aeval ℚ_[p] _
    rw [hq, ← hqc, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact hx_ne h
    · exact ((map_ne_zero _).mpr hc.ne_zero) h
  have hspec : ‖(x : PadicAlgCl p)‖ = ‖f.coeff 0‖ ^ (1 / (f.natDegree : ℝ)) := by
    rw [← PadicAlgCl.spectralNorm_eq]
    exact spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := PadicAlgCl p) (x : PadicAlgCl p)
  have hc0_norm : ‖f.coeff 0‖ = (p : ℝ) ^ (-(f.coeff 0).valuation) :=
    Padic.norm_eq_zpow_neg_valuation hc0_ne
  refine ⟨(q : ℤ) * (f.coeff 0).valuation, ?_⟩
  rw [norm_K_eq, hspec, hq, pow_mul]
  have hm_ne : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hpowm : (‖f.coeff 0‖ ^ (1 / (f.natDegree : ℝ))) ^ f.natDegree = ‖f.coeff 0‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hm_ne,
      Real.rpow_one]
  rw [hpowm, hc0_norm, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

private lemma ramificationIndex_spec
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] :
    0 < ramificationIndex K ∧
    ramificationIndex K ∣ Module.finrank ℚ_[p] K ∧
    (∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ ^ ramificationIndex K = (p : ℝ) ^ (-n)) ∧
    (∃ π : K, π ≠ 0 ∧ ‖π‖ ^ ramificationIndex K = (p : ℝ)⁻¹) := by
  set d := Module.finrank ℚ_[p] K
  have hd_pos : 0 < d := Module.finrank_pos
  set H : Set ℤ := { k : ℤ | ∃ x : K, x ≠ 0 ∧ ‖x‖ ^ d = (p : ℝ) ^ (-k) }
  have hd_mem : (d : ℤ) ∈ H := by
    refine ⟨(p : K), ?_, ?_⟩
    · exact_mod_cast hp.out.ne_zero
    · rw [norm_K_p, inv_pow, ← zpow_natCast, zpow_neg]
  have hH_add : ∀ a b, a ∈ H → b ∈ H → a + b ∈ H := by
    rintro a b ⟨x, hx, hxn⟩ ⟨y, hy, hyn⟩
    refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
    rw [norm_mul, mul_pow, hxn, hyn, ← zpow_add₀ (prime_pos (p := p)).ne']
    congr 1; ring
  have hH_neg : ∀ a, a ∈ H → -a ∈ H := by
    rintro a ⟨x, hx, hxn⟩
    refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
    rw [norm_inv, inv_pow, hxn, ← zpow_neg, neg_neg]
  have hH_sub : ∀ a b, a ∈ H → b ∈ H → a - b ∈ H := fun a b ha hb => by
    rw [sub_eq_add_neg]; exact hH_add a (-b) ha (hH_neg b hb)
  have hex_pos : ∃ g : ℕ, 0 < g ∧ (g : ℤ) ∈ H := ⟨d, hd_pos, hd_mem⟩
  set g := Nat.find hex_pos
  have hg_spec : 0 < g ∧ (g : ℤ) ∈ H := Nat.find_spec hex_pos
  have hg_pos : 0 < g := hg_spec.1
  have hg_mem : (g : ℤ) ∈ H := hg_spec.2
  have hg_dvd : ∀ k ∈ H, (g : ℤ) ∣ k := by
    intro k hk
    have hmod_mem : k % (g : ℤ) ∈ H := by
      have hq_mem : (k / (g : ℤ)) * (g : ℤ) ∈ H := by
        have h_zsmul : ∀ m : ℤ, m * (g : ℤ) ∈ H := by
          intro m
          induction m using Int.induction_on with
          | zero =>
            refine ⟨1, one_ne_zero, by simp⟩
          | succ n ih =>
            rw [add_mul, one_mul]; exact hH_add _ _ ih hg_mem
          | pred n ih =>
            rw [sub_mul, one_mul]; exact hH_sub _ _ ih hg_mem
        exact h_zsmul (k / (g : ℤ))
      have heq : k % (g : ℤ) = k - (k / (g : ℤ)) * (g : ℤ) := by
        have := Int.emod_add_mul_ediv k (g : ℤ)
        linarith
      rw [heq]
      exact hH_sub k _ hk hq_mem
    have h0le : 0 ≤ k % (g : ℤ) := Int.emod_nonneg k (by exact_mod_cast hg_pos.ne')
    have hlt : k % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hg_pos)
    have hzero : k % (g : ℤ) = 0 := by
      by_contra hne
      have hpos : 0 < (k % (g : ℤ)).toNat := by omega
      have hlt' : (k % (g : ℤ)).toNat < g := by omega
      have hmem' : ((k % (g : ℤ)).toNat : ℤ) ∈ H := by
        rwa [Int.toNat_of_nonneg h0le]
      exact Nat.find_min hex_pos hlt' ⟨hpos, hmem'⟩
    exact Int.dvd_of_emod_eq_zero hzero
  have hg_dvd_d : g ∣ d := by exact_mod_cast hg_dvd (d : ℤ) hd_mem
  set e₀ := d / g
  have he₀_mul : e₀ * g = d := Nat.div_mul_cancel hg_dvd_d
  have he₀_pos : 0 < e₀ := Nat.div_pos (Nat.le_of_dvd hd_pos hg_dvd_d) hg_pos
  have he₀_forall : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ ^ e₀ = (p : ℝ) ^ (-n) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_pow_finrank_eq_zpow K x hx
    obtain ⟨n, hn⟩ := hg_dvd k ⟨x, hx, hk⟩
    refine ⟨n, ?_⟩
    apply pow_eq_pow_of_nonneg (pow_nonneg (norm_nonneg x) e₀)
      (zpow_nonneg (prime_pos (p := p)).le _) hg_pos
    rw [← pow_mul, he₀_mul, hk, hn, ← zpow_natCast, ← zpow_mul]
    congr 1; ring
  have hpi : ∃ π : K, π ≠ 0 ∧ ‖π‖ ^ e₀ = (p : ℝ)⁻¹ := by
    obtain ⟨π, hπ_ne, hπ_pow⟩ := hg_mem
    refine ⟨π, hπ_ne, ?_⟩
    apply pow_eq_pow_of_nonneg (pow_nonneg (norm_nonneg π) e₀)
      (inv_nonneg.mpr (prime_pos (p := p)).le) hg_pos
    rw [← pow_mul, he₀_mul, hπ_pow, inv_pow, ← zpow_natCast, zpow_neg]
  have he₀_eq : ramificationIndex K = e₀ := by
    unfold ramificationIndex
    apply le_antisymm
    · exact Nat.sInf_le ⟨he₀_pos, he₀_forall⟩
    · refine le_csInf ⟨e₀, he₀_pos, he₀_forall⟩ ?_
      rintro e ⟨he_pos, he_all⟩
      obtain ⟨π, hπ_ne, hπ_e₀⟩ := hpi
      obtain ⟨n, hn⟩ := he_all π hπ_ne
      have h1 : ((p : ℝ)⁻¹) ^ e = ((p : ℝ) ^ (-n)) ^ e₀ := by
        rw [← hπ_e₀, ← hn, ← pow_mul, ← pow_mul, mul_comm]
      have h2 : (p : ℝ) ^ (-(e : ℤ)) = (p : ℝ) ^ (-(n * (e₀ : ℤ))) := by
        rw [inv_pow, ← zpow_natCast, ← zpow_neg] at h1
        rw [← zpow_natCast, ← zpow_mul] at h1
        convert h1 using 2; ring
      have h3 : (e : ℤ) = n * (e₀ : ℤ) := by
        have := zpow_prime_inj (p := p) h2
        omega
      have hn_pos : 0 < n := by nlinarith
      have : e₀ ≤ e := by nlinarith
      exact this
  rw [he₀_eq]
  exact ⟨he₀_pos, ⟨g, he₀_mul.symm⟩, he₀_forall, hpi⟩

private lemma ramificationIndex_pos (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] : 0 < ramificationIndex K :=
  (ramificationIndex_spec K).1

private lemma ramificationIndex_dvd_finrank (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] : ramificationIndex K ∣ Module.finrank ℚ_[p] K :=
  (ramificationIndex_spec K).2.1

private lemma ramificationIndex_le_finrank (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] : ramificationIndex K ≤ Module.finrank ℚ_[p] K :=
  Nat.le_of_dvd Module.finrank_pos (ramificationIndex_dvd_finrank K)

private lemma normVal_eq_coe_iff {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) (n : ℤ) :
    normVal K x = (n : ℤ) ↔ ‖x‖ ^ ramificationIndex K = (p : ℝ) ^ (-n) := by
  unfold normVal
  rw [if_neg hx]
  have hex : ∃ m : ℤ, ‖x‖ ^ ramificationIndex K = (p : ℝ) ^ (-m) :=
    (ramificationIndex_spec K).2.2.1 x hx
  have hspec : ‖x‖ ^ ramificationIndex K =
      (p : ℝ) ^ (-(Classical.epsilon fun m : ℤ => ‖x‖ ^ ramificationIndex K = (p : ℝ) ^ (-m))) :=
    Classical.epsilon_spec hex
  constructor
  · intro h
    have h' : (Classical.epsilon fun m : ℤ => ‖x‖ ^ ramificationIndex K = (p : ℝ) ^ (-m)) = n := by
      exact WithTop.coe_injective h
    rwa [← h']
  · intro h
    have h' : (Classical.epsilon fun m : ℤ => ‖x‖ ^ ramificationIndex K = (p : ℝ) ^ (-m)) = n := by
      have := zpow_prime_inj (p := p) (hspec.symm.trans h)
      omega
    rw [h']

private lemma normVal_of_ne_zero {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) :
    ∃ n : ℤ, normVal K x = (n : ℤ) ∧ ‖x‖ ^ ramificationIndex K = (p : ℝ) ^ (-n) := by
  obtain ⟨n, hn⟩ := (ramificationIndex_spec K).2.2.1 x hx
  exact ⟨n, (normVal_eq_coe_iff hx n).mpr hn, hn⟩

private lemma normVal_ne_top_iff {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {x : K} :
    normVal K x ≠ ⊤ ↔ x ≠ 0 := by
  unfold normVal
  split_ifs with h <;> simp [h]

private lemma normVal_eq_coe_ne_zero {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {x : K} {n : ℤ}
    (h : normVal K x = (n : ℤ)) : x ≠ 0 := by
  intro hx
  unfold normVal at h
  simp [hx] at h

private lemma normVal_neg {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] (x : K) : normVal K (-x) = normVal K x := by
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨n, hn, hpow⟩ := normVal_of_ne_zero hx
    rw [hn]
    exact (normVal_eq_coe_iff (neg_ne_zero.mpr hx) n).mpr (by simpa [norm_neg] using hpow)

private lemma dvd_ramificationIndex_of_norm_pow {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) {m : ℕ} (hm : 0 < m) {a : ℤ}
    (hpow : ‖x‖ ^ m = (p : ℝ) ^ (-a)) :
    (m : ℤ) ∣ (ramificationIndex K : ℤ) * a := by
  obtain ⟨n, _, hn⟩ := normVal_of_ne_zero hx
  have h1 : (p : ℝ) ^ (-(n * (m : ℤ))) = (p : ℝ) ^ (-(a * (ramificationIndex K : ℤ))) := by
    have hL : (‖x‖ ^ ramificationIndex K) ^ m = (p : ℝ) ^ (-(n * (m : ℤ))) := by
      rw [hn, ← zpow_natCast, ← zpow_mul]; congr 1; ring
    have hR : (‖x‖ ^ m) ^ ramificationIndex K = (p : ℝ) ^ (-(a * (ramificationIndex K : ℤ))) := by
      rw [hpow, ← zpow_natCast, ← zpow_mul]; congr 1; ring
    rw [← hL, ← hR, ← pow_mul, ← pow_mul, mul_comm]
  have h2 : n * (m : ℤ) = a * (ramificationIndex K : ℤ) := by
    have := zpow_prime_inj (p := p) h1
    omega
  exact ⟨n, by linarith⟩

private lemma coprime_dvd_ramificationIndex_of_norm_pow {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) {m : ℕ} (hm : 0 < m) {a : ℤ}
    (hcop : Nat.Coprime m a.natAbs) (hpow : ‖x‖ ^ m = (p : ℝ) ^ (-a)) :
    m ∣ ramificationIndex K := by
  have hdvd := dvd_ramificationIndex_of_norm_pow hx hm hpow
  have hdvd_nat : m ∣ ramificationIndex K * a.natAbs := by
    have h1 : (m : ℤ) ∣ ((ramificationIndex K * a.natAbs : ℕ) : ℤ) := by
      rw [Int.natCast_mul]
      rcases Int.natAbs_eq a with ha | ha
      · rw [← ha]; exact hdvd
      · have h2 : (ramificationIndex K : ℤ) * (a.natAbs : ℤ) = -((ramificationIndex K : ℤ) * a) := by
          linear_combination (ramificationIndex K : ℤ) * ha
        rw [h2]
        exact dvd_neg.mpr hdvd
    exact Int.ofNat_dvd.mp h1
  exact hcop.dvd_of_dvd_mul_right hdvd_nat

private lemma norm_pow_lt_iff {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {x y : K} {n : ℕ} (hn : 0 < n) : ‖x‖ < ‖y‖ ↔ ‖x‖ ^ n < ‖y‖ ^ n :=
  ⟨fun h => pow_lt_pow_left₀ h (norm_nonneg x) hn.ne',
   fun h => by
     by_contra hge
     push_neg at hge
     exact not_le.mpr h (pow_le_pow_left₀ (norm_nonneg y) hge n)⟩

private lemma norm_pow_le_iff {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {x y : K} {n : ℕ} (hn : 0 < n) : ‖x‖ ≤ ‖y‖ ↔ ‖x‖ ^ n ≤ ‖y‖ ^ n :=
  ⟨fun h => pow_le_pow_left₀ (norm_nonneg x) h n,
   fun h => by
     by_contra hgt
     push_neg at hgt
     exact not_lt.mpr h (pow_lt_pow_left₀ hgt (norm_nonneg y) hn.ne')⟩

private lemma norm_lt_one_of_normVal_pos {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} {n : ℤ} (hx : normVal K x = (n : ℤ)) (hn : 0 < n) :
    ‖x‖ < 1 := by
  have hx0 := normVal_eq_coe_ne_zero hx
  have hpow := (normVal_eq_coe_iff hx0 n).mp hx
  have he := ramificationIndex_pos K
  have hlt : ‖x‖ ^ ramificationIndex K < (1 : ℝ) ^ ramificationIndex K := by
    rw [hpow, one_pow, ← zpow_zero (p : ℝ)]
    exact zpow_prime_lt_iff.mpr (by omega)
  by_contra hge
  push_neg at hge
  exact not_le.mpr hlt (pow_le_pow_left₀ zero_le_one hge _)

private lemma norm_le_one_of_normVal_nonneg {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} {n : ℤ} (hx : normVal K x = (n : ℤ)) (hn : 0 ≤ n) :
    ‖x‖ ≤ 1 := by
  have hx0 := normVal_eq_coe_ne_zero hx
  have hpow := (normVal_eq_coe_iff hx0 n).mp hx
  have hle : ‖x‖ ^ ramificationIndex K ≤ (1 : ℝ) ^ ramificationIndex K := by
    rw [hpow, one_pow, ← zpow_zero (p : ℝ)]
    exact zpow_prime_le_iff.mpr (by omega)
  by_contra hgt
  push_neg at hgt
  exact not_lt.mpr hle (pow_lt_pow_left₀ hgt zero_le_one (ramificationIndex_pos K).ne')

private lemma normVal_nonneg_of_norm_le_one {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} {n : ℤ} (hx : normVal K x = (n : ℤ)) (h1 : ‖x‖ ≤ 1) :
    0 ≤ n := by
  have hx0 := normVal_eq_coe_ne_zero hx
  have hpow := (normVal_eq_coe_iff hx0 n).mp hx
  have hle : (p : ℝ) ^ (-n) ≤ (p : ℝ) ^ (0 : ℤ) := by
    rw [← hpow, zpow_zero]
    exact pow_le_one₀ (norm_nonneg x) h1
  have := zpow_prime_le_iff.mp hle
  omega

private lemma normVal_pos_of_norm_lt_one {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} {n : ℤ} (hx : normVal K x = (n : ℤ)) (h1 : ‖x‖ < 1) :
    0 < n := by
  have hx0 := normVal_eq_coe_ne_zero hx
  have hpow := (normVal_eq_coe_iff hx0 n).mp hx
  have hlt : (p : ℝ) ^ (-n) < (p : ℝ) ^ (0 : ℤ) := by
    rw [← hpow, zpow_zero]
    exact pow_lt_one₀ (norm_nonneg x) h1 (ramificationIndex_pos K).ne'
  have := zpow_prime_lt_iff.mp hlt
  omega

private lemma norm_gt_p_of_normVal_lt_e {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x : K} {n : ℤ} (hx : normVal K x = (n : ℤ))
    (hn : n < (ramificationIndex K : ℤ)) : ‖(p : K)‖ < ‖x‖ := by
  have hx0 := normVal_eq_coe_ne_zero hx
  have hpow := (normVal_eq_coe_iff hx0 n).mp hx
  rw [norm_pow_lt_iff (x := (p : K)) (y := x) (ramificationIndex_pos K), norm_K_p, hpow,
    inv_pow, ← zpow_natCast, ← zpow_neg]
  exact zpow_prime_lt_iff.mpr (by omega)

private lemma normVal_eq_of_norm_sub_le_p {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x y : K} {n : ℤ}
    (hx : normVal K x = (n : ℤ)) (hn : n < (ramificationIndex K : ℤ))
    (hdiff : ‖y - x‖ ≤ ‖(p : K)‖) : normVal K y = (n : ℤ) := by
  have hx_gt : ‖(p : K)‖ < ‖x‖ := norm_gt_p_of_normVal_lt_e hx hn
  have hlt : ‖y - x‖ < ‖x‖ := hdiff.trans_lt hx_gt
  have hnorm : ‖y‖ = ‖x‖ := by
    have : y = x + (y - x) := by ring
    rw [this]
    exact norm_K_add_eq_left hlt
  have hx0 := normVal_eq_coe_ne_zero hx
  have hy0 : y ≠ 0 := by
    intro hy
    rw [hy, norm_zero] at hnorm
    exact (norm_pos_iff.mpr hx0).ne hnorm
  exact (normVal_eq_coe_iff hy0 n).mpr (by rw [hnorm]; exact (normVal_eq_coe_iff hx0 n).mp hx)

private lemma norm_eq_of_norm_sub_le_p_sq {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] {x y : K} {n : ℤ}
    (hx : normVal K x = (n : ℤ)) (hn : n < (ramificationIndex K : ℤ))
    (hdiff : ‖y - x‖ ≤ ‖(p : K)‖ ^ 2) : normVal K y = (n : ℤ) := by
  apply normVal_eq_of_norm_sub_le_p hx hn
  calc ‖y - x‖ ≤ ‖(p : K)‖ ^ 2 := hdiff
    _ = ‖(p : K)‖ * ‖(p : K)‖ := sq _
    _ ≤ ‖(p : K)‖ * 1 := mul_le_mul_of_nonneg_left (by rw [norm_K_p]; exact inv_le_one_of_one_le₀ (prime_one_lt (p := p)).le) (norm_nonneg _)
    _ = ‖(p : K)‖ := mul_one _

end LocalFieldNorm

/-! ## Section 2: Formal Group Power Series, Invariant Differential, Logarithm, and [p](X) -/

section FormalGroup

private lemma formalWCoeff_zero {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    formalWCoeff W 0 = 0 := by
  unfold formalWCoeff
  rw [Nat.strongRecOn_eq]

private lemma formalWCoeff_one {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    formalWCoeff W 1 = 0 := by
  unfold formalWCoeff
  rw [Nat.strongRecOn_eq]

private lemma formalWCoeff_two {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    formalWCoeff W 2 = 0 := by
  unfold formalWCoeff
  rw [Nat.strongRecOn_eq]

private lemma formalWCoeff_three {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    formalWCoeff W 3 = 1 := by
  unfold formalWCoeff
  rw [Nat.strongRecOn_eq]

private lemma formalWCoeff_add_four {R : Type*} [CommRing R] (W : WeierstrassCurve R) (m : ℕ) :
    formalWCoeff W (m + 4) =
      W.a₁ * formalWCoeff W (m + 3) + W.a₂ * formalWCoeff W (m + 2)
        + W.a₃ * ∑ i ∈ Finset.range (m + 5), formalWCoeff W i * formalWCoeff W (m + 4 - i)
        + W.a₄ * ∑ i ∈ Finset.range (m + 4), formalWCoeff W i * formalWCoeff W (m + 3 - i)
        + W.a₆ * ∑ i ∈ Finset.range (m + 5),
            ∑ j ∈ Finset.range (m + 5 - i),
              formalWCoeff W i * formalWCoeff W j * formalWCoeff W (m + 4 - i - j) := by
  conv_lhs => unfold formalWCoeff; rw [Nat.strongRecOn_eq]
  dsimp only
  have h1 : (if h : m + 3 < m + 4 then formalWCoeff W (m + 3) else 0) = formalWCoeff W (m + 3) :=
    dif_pos (by omega)
  have h2 : (if h : m + 2 < m + 4 then formalWCoeff W (m + 2) else 0) = formalWCoeff W (m + 2) :=
    dif_pos (by omega)
  have h3 : (∑ i ∈ Finset.range (m + 5),
      (if h : i < m + 4 then formalWCoeff W i else 0) *
      (if h : m + 4 - i < m + 4 then formalWCoeff W (m + 4 - i) else 0)) =
      ∑ i ∈ Finset.range (m + 5), formalWCoeff W i * formalWCoeff W (m + 4 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; simp [formalWCoeff_zero]
    · by_cases hi4 : i = m + 4
      · subst hi4; simp [formalWCoeff_zero]
      · rw [dif_pos (by omega), dif_pos (by omega)]
  have h4 : (∑ i ∈ Finset.range (m + 4),
      (if h : i < m + 4 then formalWCoeff W i else 0) *
      (if h : m + 3 - i < m + 4 then formalWCoeff W (m + 3 - i) else 0)) =
      ∑ i ∈ Finset.range (m + 4), formalWCoeff W i * formalWCoeff W (m + 3 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [dif_pos (by omega), dif_pos (by omega)]
  have h6 : (∑ i ∈ Finset.range (m + 5), ∑ j ∈ Finset.range (m + 5 - i),
      (if h : i < m + 4 then formalWCoeff W i else 0) *
      (if h : j < m + 4 then formalWCoeff W j else 0) *
      (if h : m + 4 - i - j < m + 4 then formalWCoeff W (m + 4 - i - j) else 0)) =
      ∑ i ∈ Finset.range (m + 5), ∑ j ∈ Finset.range (m + 5 - i),
        formalWCoeff W i * formalWCoeff W j * formalWCoeff W (m + 4 - i - j) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    by_cases hi4 : i = m + 4
    · subst hi4
      have hj0 : j = 0 := by omega
      subst hj0; simp [formalWCoeff_zero]
    · by_cases hj4 : j = m + 4
      · subst hj4
        have hi0 : i = 0 := by omega
        subst hi0; simp [formalWCoeff_zero]
      · by_cases hk4 : m + 4 - i - j = m + 4
        · have hi0 : i = 0 := by omega
          subst hi0; simp [formalWCoeff_zero]
        · rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
  change W.a₁ * (if h : m + 3 < m + 4 then formalWCoeff W (m + 3) else 0) +
      W.a₂ * (if h : m + 2 < m + 4 then formalWCoeff W (m + 2) else 0) +
      W.a₃ * (∑ i ∈ Finset.range (m + 5),
        (if h : i < m + 4 then formalWCoeff W i else 0) *
        (if h : m + 4 - i < m + 4 then formalWCoeff W (m + 4 - i) else 0)) +
      W.a₄ * (∑ i ∈ Finset.range (m + 4),
        (if h : i < m + 4 then formalWCoeff W i else 0) *
        (if h : m + 3 - i < m + 4 then formalWCoeff W (m + 3 - i) else 0)) +
      W.a₆ * (∑ i ∈ Finset.range (m + 5), ∑ j ∈ Finset.range (m + 5 - i),
        (if h : i < m + 4 then formalWCoeff W i else 0) *
        (if h : j < m + 4 then formalWCoeff W j else 0) *
        (if h : m + 4 - i - j < m + 4 then formalWCoeff W (m + 4 - i - j) else 0)) = _
  rw [h1, h2, h3, h4, h6]

private lemma coeff_mul_eq_sum_range {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)]

private lemma coeff_formalW {R : Type*} [CommRing R] (W : WeierstrassCurve R) (n : ℕ) :
    PowerSeries.coeff n (formalW W) = formalWCoeff W n := by
  simp [formalW]

private lemma coeff_formalW_sq {R : Type*} [CommRing R] (W : WeierstrassCurve R) (n : ℕ) :
    PowerSeries.coeff n (formalW W ^ 2) =
      ∑ i ∈ Finset.range (n + 1), formalWCoeff W i * formalWCoeff W (n - i) := by
  rw [sq, coeff_mul_eq_sum_range]
  simp only [coeff_formalW]

private lemma coeff_formalW_cube {R : Type*} [CommRing R] (W : WeierstrassCurve R) (n : ℕ) :
    PowerSeries.coeff n (formalW W ^ 3) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
        formalWCoeff W i * formalWCoeff W j * formalWCoeff W (n - i - j) := by
  rw [pow_succ, coeff_mul_eq_sum_range]
  have h1 : ∀ x ∈ Finset.range (n + 1),
      PowerSeries.coeff x (formalW W ^ 2) * PowerSeries.coeff (n - x) (formalW W) =
      ∑ i ∈ Finset.range (x + 1), formalWCoeff W i * formalWCoeff W (x - i) * formalWCoeff W (n - x) := by
    intro x _
    rw [coeff_formalW_sq, coeff_formalW, Finset.sum_mul]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => ⟨p.2, p.1 - p.2⟩)
    (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
    omega
  · rintro ⟨x, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · rintro ⟨i, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · rintro ⟨x, i⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    have : n - i - (x - i) = n - x := by omega
    rw [this]

private lemma formalW_eq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    formalW W = PowerSeries.X ^ 3
      + PowerSeries.C W.a₁ * PowerSeries.X * formalW W
      + PowerSeries.C W.a₂ * PowerSeries.X ^ 2 * formalW W
      + PowerSeries.C W.a₃ * (formalW W) ^ 2
      + PowerSeries.C W.a₄ * PowerSeries.X * (formalW W) ^ 2
      + PowerSeries.C W.a₆ * (formalW W) ^ 3 := by
  ext n
  have hX : ∀ (f : PowerSeries R) (k : ℕ),
      PowerSeries.coeff k (PowerSeries.X * f) = if k = 0 then 0 else PowerSeries.coeff (k - 1) f := by
    intro f k
    cases k with
    | zero => simp
    | succ k => simp [PowerSeries.coeff_succ_X_mul]
  have hX2 : ∀ (f : PowerSeries R) (k : ℕ),
      PowerSeries.coeff k (PowerSeries.X ^ 2 * f) =
        if k < 2 then 0 else PowerSeries.coeff (k - 2) f := by
    intro f k
    rw [sq, mul_assoc, hX]
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ k => simp [PowerSeries.coeff_succ_X_mul]
  match n with
  | 0 =>
    simp only [map_add, coeff_formalW, formalWCoeff_zero, PowerSeries.coeff_X_pow,
      mul_assoc, PowerSeries.coeff_C_mul, hX, hX2, coeff_formalW_sq, coeff_formalW_cube]
    simp [formalWCoeff_zero]
  | 1 =>
    simp only [map_add, coeff_formalW, formalWCoeff_one, PowerSeries.coeff_X_pow,
      mul_assoc, PowerSeries.coeff_C_mul, hX, hX2, coeff_formalW_sq, coeff_formalW_cube]
    simp [Finset.sum_range_succ, formalWCoeff_zero, formalWCoeff_one]
  | 2 =>
    simp only [map_add, coeff_formalW, formalWCoeff_two, PowerSeries.coeff_X_pow,
      mul_assoc, PowerSeries.coeff_C_mul, hX, hX2, coeff_formalW_sq, coeff_formalW_cube]
    simp [Finset.sum_range_succ, formalWCoeff_zero, formalWCoeff_one, formalWCoeff_two]
  | 3 =>
    simp only [map_add, coeff_formalW, formalWCoeff_three, PowerSeries.coeff_X_pow,
      mul_assoc, PowerSeries.coeff_C_mul, hX, hX2, coeff_formalW_sq, coeff_formalW_cube]
    simp [Finset.sum_range_succ, formalWCoeff_zero, formalWCoeff_one, formalWCoeff_two,
      formalWCoeff_three]
  | m + 4 =>
    simp only [map_add, coeff_formalW, PowerSeries.coeff_X_pow,
      mul_assoc, PowerSeries.coeff_C_mul, hX, hX2, coeff_formalW_sq, coeff_formalW_cube]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [zero_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 + 1 = m + 5 by omega, show m + 3 + 1 = m + 4 by omega,
      coeff_formalW, coeff_formalW_sq, formalWCoeff_add_four, mul_assoc]

private lemma formalW_constantCoeff {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    PowerSeries.constantCoeff (formalW W) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalW, formalWCoeff_zero]

private lemma formalW_subst_unique {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    {f g₁ g₂ : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0)
    (hg₁ : PowerSeries.constantCoeff g₁ = 0)
    (hg₂ : PowerSeries.constantCoeff g₂ = 0)
    (heq₁ : g₁ = f ^ 3 + PowerSeries.C W.a₁ * f * g₁ + PowerSeries.C W.a₂ * f ^ 2 * g₁
      + PowerSeries.C W.a₃ * g₁ ^ 2 + PowerSeries.C W.a₄ * f * g₁ ^ 2 + PowerSeries.C W.a₆ * g₁ ^ 3)
    (heq₂ : g₂ = f ^ 3 + PowerSeries.C W.a₁ * f * g₂ + PowerSeries.C W.a₂ * f ^ 2 * g₂
      + PowerSeries.C W.a₃ * g₂ ^ 2 + PowerSeries.C W.a₄ * f * g₂ ^ 2 + PowerSeries.C W.a₆ * g₂ ^ 3) :
    g₁ = g₂ := by
  have hf0 : PowerSeries.coeff 0 f = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h10 : PowerSeries.coeff 0 g₁ = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h20 : PowerSeries.coeff 0 g₂ = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hmul_zero_eq : ∀ {a b c : PowerSeries R}, PowerSeries.coeff 0 a = 0 →
        (∀ k < n, PowerSeries.coeff k b = PowerSeries.coeff k c) →
        PowerSeries.coeff n (a * b) = PowerSeries.coeff n (a * c) := by
      intro a b c ha hbc
      rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0; simp [ha]
      · rw [hbc (n - i) (by omega)]
    have hsq_eq : ∀ m ≤ n, PowerSeries.coeff m (g₁ ^ 2) = PowerSeries.coeff m (g₂ ^ 2) := by
      intro m hm
      rw [sq, sq, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0; simp [h10, h20]
      · by_cases him : i = m
        · subst him; simp [h10, h20]
        · rw [ih i (by omega), ih (m - i) (by omega)]
    have hcb_eq : PowerSeries.coeff n (g₁ ^ 3) = PowerSeries.coeff n (g₂ ^ 3) := by
      rw [show g₁ ^ 3 = g₁ ^ 2 * g₁ from pow_succ g₁ 2,
        show g₂ ^ 3 = g₂ ^ 2 * g₂ from pow_succ g₂ 2,
        coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0
        have h1sq0 : PowerSeries.coeff 0 (g₁ ^ 2) = 0 := by
          rw [sq, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hg₁, mul_zero]
        have h2sq0 : PowerSeries.coeff 0 (g₂ ^ 2) = 0 := by
          rw [sq, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hg₂, mul_zero]
        simp [h1sq0, h2sq0]
      · by_cases hin : i = n
        · subst hin; simp [h10, h20]
        · rw [hsq_eq i (by omega), ih (n - i) (by omega)]
    have hf20 : PowerSeries.coeff 0 (f ^ 2) = 0 := by
      rw [sq, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hf, mul_zero]
    rw [heq₁, heq₂]
    simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul]
    rw [hmul_zero_eq hf0 ih, hmul_zero_eq hf20 ih, hsq_eq n le_rfl,
      hmul_zero_eq hf0 (fun k hk => hsq_eq k hk.le), hcb_eq]

private lemma invariantDiffDenom_constantCoeff {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    PowerSeries.constantCoeff (invariantDiffDenom W) = 1 := by
  simp [invariantDiffDenom, formalW_constantCoeff]

private lemma invariantDiffDenom_mul_series {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    invariantDiffDenom W * invariantDiffSeries W = 1 := by
  exact PowerSeries.mul_invOfUnit (invariantDiffDenom W) 1 (by simp [invariantDiffDenom_constantCoeff])

private lemma invariantDiffSeries_mul_denom {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    invariantDiffSeries W * invariantDiffDenom W = 1 := by
  rw [mul_comm]; exact invariantDiffDenom_mul_series W

private lemma invariantDiffSeries_coeff_zero {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    PowerSeries.coeff 0 (invariantDiffSeries W) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, invariantDiffSeries,
    PowerSeries.constantCoeff_invOfUnit]
  simp

private lemma formalLog_coeff_zero {K : Type*} [Field K] (W : WeierstrassCurve K) :
    PowerSeries.coeff 0 (formalLog W) = 0 := by
  simp [formalLog]

private lemma formalLog_constantCoeff {K : Type*} [Field K] (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (formalLog W) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, formalLog_coeff_zero]

private lemma formalLog_coeff_succ {K : Type*} [Field K] (W : WeierstrassCurve K) (k : ℕ) :
    PowerSeries.coeff (k + 1) (formalLog W) =
      PowerSeries.coeff k (invariantDiffSeries W) / ((k + 1 : ℕ) : K) := by
  simp [formalLog]

private lemma formalLog_coeff_one {K : Type*} [Field K] (W : WeierstrassCurve K) :
    PowerSeries.coeff 1 (formalLog W) = 1 := by
  rw [formalLog_coeff_succ, invariantDiffSeries_coeff_zero]
  simp

private lemma derivative_formalLog {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K) :
    PowerSeries.derivative K (formalLog W) = invariantDiffSeries W := by
  ext n
  rw [PowerSeries.coeff_derivative, formalLog_coeff_succ]
  push_cast
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) {d n : ℕ} (hd : n < d) :
    PowerSeries.coeff n (g ^ d) = 0 := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    rw [pow_succ, coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases hin : i = n
    · subst hin
      have : PowerSeries.coeff 0 g = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [this]
    · rw [ih (by omega), zero_mul]

private lemma coeff_pow_self_of_constantCoeff_zero {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) (d : ℕ) :
    PowerSeries.coeff d (g ^ d) = (PowerSeries.coeff 1 g) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, pow_succ, coeff_mul_eq_sum_range, Finset.sum_eq_single d]
    · rw [ih, Nat.add_sub_cancel_left]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      by_cases hid : i < d
      · rw [coeff_pow_eq_zero_of_lt hg hid, zero_mul]
      · have : i = d + 1 := by omega
        subst this
        have h0 : PowerSeries.coeff 0 g = 0 := by
          rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [h0]
    · intro h; simp at h

private lemma coeff_subst_eq_sum {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    PowerSeries.coeff n (f.subst g) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d f * PowerSeries.coeff n (g ^ d) := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun d _ => by simp [smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    push_neg at hge
    apply hd
    rw [coeff_pow_eq_zero_of_lt hg (by omega), smul_zero]

private lemma coeff_pow_trunc_eq {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) {k n : ℕ} (hk : 2 ≤ k) :
    PowerSeries.coeff n (g ^ k) =
      Polynomial.coeff ((∑ i ∈ Finset.range n, Polynomial.monomial i (PowerSeries.coeff i g)) ^ k) n := by
  set P : Polynomial R := ∑ i ∈ Finset.range n, Polynomial.monomial i (PowerSeries.coeff i g)
  have hP0 : Polynomial.coeff P 0 = 0 := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    · subst hi; rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · rfl
  have hPi : ∀ i < n, Polynomial.coeff P i = PowerSeries.coeff i g := by
    intro i hi
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_range.mpr hi) h
  have hP_pow_zero : ∀ {d m : ℕ}, m < d → Polynomial.coeff (P ^ d) m = 0 := by
    intro d
    induction d with
    | zero => intro m hm; omega
    | succ d ih =>
      intro m hm
      rw [pow_succ, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Polynomial.coeff (P ^ d) i * Polynomial.coeff P j)]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases him : i = m
      · subst him; simp [hP0]
      · rw [ih (by omega), zero_mul]
  have hpow_lt : ∀ d, ∀ m < n, PowerSeries.coeff m (g ^ d) = Polynomial.coeff (P ^ d) m := by
    intro d
    induction d with
    | zero => intro m _; simp [Polynomial.coeff_one, PowerSeries.coeff_one]
    | succ d ih =>
      intro m hm
      rw [pow_succ, pow_succ, coeff_mul_eq_sum_range, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Polynomial.coeff (P ^ d) i * Polynomial.coeff P j)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ih i (by omega), hPi (m - i) (by omega)]
  have hstep : k = (k - 1) + 1 := by omega
  rw [hstep, pow_succ, pow_succ, coeff_mul_eq_sum_range, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Polynomial.coeff (P ^ (k - 1)) i * Polynomial.coeff P j)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0
    rw [coeff_pow_eq_zero_of_lt hg (by omega), hP_pow_zero (by omega), zero_mul, zero_mul]
  · by_cases hin : i = n
    · subst hin
      have hg0 : PowerSeries.coeff 0 g = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [hg0, hP0]
    · rw [hpow_lt (k - 1) i (by omega), hPi (n - i) (by omega)]

private lemma formalExpCoeff_zero {K : Type*} [Field K] (W : WeierstrassCurve K) :
    formalExpCoeff W 0 = 0 := by
  unfold formalExpCoeff; rw [Nat.strongRecOn_eq]

private lemma formalExpCoeff_one {K : Type*} [Field K] (W : WeierstrassCurve K) :
    formalExpCoeff W 1 = 1 := by
  unfold formalExpCoeff; rw [Nat.strongRecOn_eq]

private lemma formalExp_coeff_zero {K : Type*} [Field K] (W : WeierstrassCurve K) :
    PowerSeries.coeff 0 (formalExp W) = 0 := by
  simp [formalExp, formalExpCoeff_zero]

private lemma formalExp_constantCoeff {K : Type*} [Field K] (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (formalExp W) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, formalExp_coeff_zero]

private lemma formalExp_coeff_one {K : Type*} [Field K] (W : WeierstrassCurve K) :
    PowerSeries.coeff 1 (formalExp W) = 1 := by
  simp [formalExp, formalExpCoeff_one]

private lemma formalExpCoeff_add_two {K : Type*} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    formalExpCoeff W (m + 2) =
      -(∑ j ∈ Finset.Icc 2 (m + 2),
        PowerSeries.coeff j (formalLog W) *
          Polynomial.coeff
            ((∑ i ∈ Finset.range (m + 2), Polynomial.monomial i (formalExpCoeff W i)) ^ j) (m + 2)) := by
  conv_lhs => unfold formalExpCoeff; rw [Nat.strongRecOn_eq]
  dsimp only
  refine congr_arg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  refine congr_arg (fun t => PowerSeries.coeff j (formalLog W) * Polynomial.coeff (t ^ j) (m + 2)) ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [dif_pos hi]
  rfl

private lemma formalLog_subst_formalExp {K : Type*} [Field K] (W : WeierstrassCurve K) :
    (formalLog W).subst (formalExp W) = PowerSeries.X := by
  ext n
  rw [coeff_subst_eq_sum (formalExp_constantCoeff W)]
  match n with
  | 0 =>
    simp [formalLog_coeff_zero]
  | 1 =>
    simp [Finset.sum_range_succ, formalLog_coeff_zero, formalLog_coeff_one, formalExp_coeff_one]
  | m + 2 =>
    rw [PowerSeries.coeff_X, if_neg (by omega)]
    have hsplit : Finset.range (m + 3) =
        insert 0 (insert 1 (Finset.Icc 2 (m + 2))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [formalLog_coeff_zero, zero_mul, zero_add, formalLog_coeff_one, one_mul, pow_one]
    have hsum : ∑ d ∈ Finset.Icc 2 (m + 2),
        PowerSeries.coeff d (formalLog W) * PowerSeries.coeff (m + 2) (formalExp W ^ d) =
        ∑ d ∈ Finset.Icc 2 (m + 2),
          PowerSeries.coeff d (formalLog W) *
            Polynomial.coeff
              ((∑ i ∈ Finset.range (m + 2), Polynomial.monomial i (formalExpCoeff W i)) ^ d) (m + 2) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      rw [coeff_pow_trunc_eq (formalExp_constantCoeff W) hd.1]
      simp [formalExp]
    rw [hsum]
    simp only [formalExp, PowerSeries.coeff_mk]
    rw [formalExpCoeff_add_two]
    ring

private lemma subst_left_cancel_of_coeff_one_ne_zero {K : Type*} [Field K]
    {f g₁ g₂ : PowerSeries K}
    (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f ≠ 0)
    (hg₁ : PowerSeries.constantCoeff g₁ = 0) (hg₂ : PowerSeries.constantCoeff g₂ = 0)
    (heq : f.subst g₁ = f.subst g₂) : g₁ = g₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hg₁, hg₂]
    | succ m =>
      have h := congr_arg (PowerSeries.coeff (m + 1)) heq
      rw [coeff_subst_eq_sum hg₁, coeff_subst_eq_sum hg₂] at h
      have hsplit : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Icc 2 (m + 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h
      have hf0' : PowerSeries.coeff 0 f = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [hf0', zero_mul, zero_add, pow_one] at h
      have htail : ∑ d ∈ Finset.Icc 2 (m + 1),
          PowerSeries.coeff d f * PowerSeries.coeff (m + 1) (g₁ ^ d) =
          ∑ d ∈ Finset.Icc 2 (m + 1),
          PowerSeries.coeff d f * PowerSeries.coeff (m + 1) (g₂ ^ d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        rw [coeff_pow_trunc_eq hg₁ hd.1, coeff_pow_trunc_eq hg₂ hd.1]
        congr 3
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [ih i hi]
      rw [htail] at h
      exact mul_left_cancel₀ hf1 (add_right_cancel h)

private lemma formalExp_subst_formalLog {K : Type*} [Field K] (W : WeierstrassCurve K) :
    (formalExp W).subst (formalLog W) = PowerSeries.X := by
  apply subst_left_cancel_of_coeff_one_ne_zero (formalLog_constantCoeff W)
    (by rw [formalLog_coeff_one]; exact one_ne_zero)
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum (formalLog_constantCoeff W)]
    simp [formalExp_coeff_zero]
  · simp
  · rw [← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' (formalExp_constantCoeff W))
      (PowerSeries.HasSubst.of_constantCoeff_zero' (formalLog_constantCoeff W)),
      formalLog_subst_formalExp, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' (formalLog_constantCoeff W))]
    ext n
    rw [coeff_subst_eq_sum (by simp), Finset.sum_eq_single n]
    · simp
    · intro d _ hne; rw [PowerSeries.coeff_X_pow, if_neg hne.symm, mul_zero]
    · intro h; simp at h

private lemma mulSeries_constantCoeff {K : Type*} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    PowerSeries.constantCoeff (mulSeries W m) = 0 := by
  rw [mulSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_subst_eq_sum (by simp [formalLog_constantCoeff])]
  simp [formalExp_coeff_zero]

private lemma formalLog_subst_mulSeries {K : Type*} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    (formalLog W).subst (mulSeries W m) = PowerSeries.C (m : K) * formalLog W := by
  unfold mulSeries
  have h1 : PowerSeries.HasSubst (PowerSeries.C (m : K) * formalLog W) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [formalLog_constantCoeff])
  have h2 : PowerSeries.HasSubst (formalExp W) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (formalExp_constantCoeff W)
  rw [← PowerSeries.subst_comp_subst_apply h2 h1, formalLog_subst_formalExp,
    PowerSeries.subst_X h1]

private lemma mulSeries_coeff_one {K : Type*} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    PowerSeries.coeff 1 (mulSeries W m) = (m : K) := by
  have h := congr_arg (PowerSeries.coeff 1) (formalLog_subst_mulSeries W m)
  rw [coeff_subst_eq_sum (mulSeries_constantCoeff W m), PowerSeries.coeff_C_mul,
    formalLog_coeff_one, mul_one] at h
  simpa [Finset.sum_range_succ, formalLog_coeff_zero, formalLog_coeff_one] using h

private lemma invariantDiffSeries_coeff_one {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    PowerSeries.coeff 1 (invariantDiffSeries W) = W.a₁ := by
  have h := congr_arg (PowerSeries.coeff 1) (invariantDiffDenom_mul_series W)
  rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at h
  have hd0 : PowerSeries.coeff 0 (invariantDiffDenom W) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, invariantDiffDenom_constantCoeff]
  have hd1 : PowerSeries.coeff 1 (invariantDiffDenom W) = -W.a₁ := by
    simp [invariantDiffDenom, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, coeff_formalW,
      formalWCoeff_zero, formalWCoeff_one, coeff_formalW_sq, Finset.sum_range_succ,
      mul_assoc, PowerSeries.coeff_succ_X_mul]
  rw [hd0, hd1, invariantDiffSeries_coeff_zero, PowerSeries.coeff_one] at h
  simp only [Nat.one_ne_zero, ↓reduceIte, one_mul, mul_one] at h
  linear_combination h

private lemma invariantDiffSeries_coeff_two {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    PowerSeries.coeff 2 (invariantDiffSeries W) = W.a₂ + W.a₁ ^ 2 := by
  have h := congr_arg (PowerSeries.coeff 2) (invariantDiffDenom_mul_series W)
  rw [coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at h
  have hd0 : PowerSeries.coeff 0 (invariantDiffDenom W) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, invariantDiffDenom_constantCoeff]
  have hd1 : PowerSeries.coeff 1 (invariantDiffDenom W) = -W.a₁ := by
    simp [invariantDiffDenom, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, coeff_formalW,
      formalWCoeff_zero, formalWCoeff_one, coeff_formalW_sq, Finset.sum_range_succ,
      mul_assoc, PowerSeries.coeff_succ_X_mul]
  have hd2 : PowerSeries.coeff 2 (invariantDiffDenom W) = -W.a₂ := by
    simp [invariantDiffDenom, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, coeff_formalW,
      formalWCoeff_zero, formalWCoeff_one, formalWCoeff_two, coeff_formalW_sq,
      Finset.sum_range_succ, mul_assoc, PowerSeries.coeff_succ_X_mul]
  rw [hd0, hd1, hd2, invariantDiffSeries_coeff_zero, invariantDiffSeries_coeff_one,
    PowerSeries.coeff_one] at h
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, one_mul, mul_one] at h
  linear_combination h

private lemma mulSeries_coeff_two_general {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (m : ℕ) :
    PowerSeries.coeff 2 (mulSeries W m) = ((m : K) - (m : K) ^ 2) / 2 * W.a₁ := by
  have h := congr_arg (PowerSeries.coeff 2) (formalLog_subst_mulSeries W m)
  rw [coeff_subst_eq_sum (mulSeries_constantCoeff W m)] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    formalLog_coeff_zero, zero_mul, formalLog_coeff_one, one_mul, pow_one,
    coeff_pow_self_of_constantCoeff_zero (mulSeries_constantCoeff W m) 2,
    mulSeries_coeff_one, PowerSeries.coeff_C_mul] at h
  rw [formalLog_coeff_succ, invariantDiffSeries_coeff_one] at h
  have h2 : (2 : K) ≠ 0 := by norm_num
  field_simp at h ⊢
  linear_combination h

private lemma mulSeries_coeff_two {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K) :
    PowerSeries.coeff 2 (mulSeries W 2) = -W.a₁ := by
  rw [mulSeries_coeff_two_general]
  norm_num

private lemma mulSeries_coeff_three {K : Type*} [Field K] [CharZero K] (W : WeierstrassCurve K) :
    PowerSeries.coeff 3 (mulSeries W 3) = W.b₂ - 12 * W.a₂ := by
  have h := congr_arg (PowerSeries.coeff 3) (formalLog_subst_mulSeries W 3)
  rw [coeff_subst_eq_sum (mulSeries_constantCoeff W 3)] at h
  have h2 : PowerSeries.coeff 2 (mulSeries W 3) = -3 * W.a₁ := by
    rw [mulSeries_coeff_two_general]; norm_num
  have hsq3 : PowerSeries.coeff 3 (mulSeries W 3 ^ 2) =
      2 * PowerSeries.coeff 1 (mulSeries W 3) * PowerSeries.coeff 2 (mulSeries W 3) := by
    rw [sq, coeff_mul_eq_sum_range]
    have h0 : PowerSeries.coeff 0 (mulSeries W 3) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, mulSeries_constantCoeff]
    simp [Finset.sum_range_succ, h0]; ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    formalLog_coeff_zero, zero_mul, formalLog_coeff_one, one_mul, pow_one,
    coeff_pow_self_of_constantCoeff_zero (mulSeries_constantCoeff W 3) 3,
    hsq3, mulSeries_coeff_one, h2, PowerSeries.coeff_C_mul] at h
  rw [formalLog_coeff_succ, formalLog_coeff_succ, invariantDiffSeries_coeff_one,
    invariantDiffSeries_coeff_two] at h
  rw [WeierstrassCurve.b₂]
  have hne2 : (2 : K) ≠ 0 := by norm_num
  have hne3 : (3 : K) ≠ 0 := by norm_num
  push_cast at h
  field_simp at h
  linear_combination h

private lemma formalW_coeff_norm_le_one {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {W : WeierstrassCurve K}
    (hW : IsIntegralModel W) (n : ℕ) : ‖formalWCoeff W n‖ ≤ 1 := by
  rcases hW with ⟨ha1, ha2, ha3, ha4, ha6⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [formalWCoeff_zero]
    | 1 => simp [formalWCoeff_one]
    | 2 => simp [formalWCoeff_two]
    | 3 => simp [formalWCoeff_three]
    | m + 4 =>
      rw [formalWCoeff_add_four]
      have hterm1 : ‖W.a₁ * formalWCoeff W (m + 3)‖ ≤ 1 := by
        rw [norm_mul]; exact mul_le_one₀ ha1 (norm_nonneg _) (ih _ (by omega))
      have hterm2 : ‖W.a₂ * formalWCoeff W (m + 2)‖ ≤ 1 := by
        rw [norm_mul]; exact mul_le_one₀ ha2 (norm_nonneg _) (ih _ (by omega))
      have hterm3 : ‖W.a₃ * ∑ i ∈ Finset.range (m + 5),
          formalWCoeff W i * formalWCoeff W (m + 4 - i)‖ ≤ 1 := by
        rw [norm_mul]
        refine mul_le_one₀ ha3 (norm_nonneg _) (norm_K_sum_le _ _ zero_le_one fun i hi => ?_)
        rw [Finset.mem_range] at hi
        by_cases hi0 : i = 0
        · subst hi0; simp [formalWCoeff_zero]
        · by_cases hi4 : i = m + 4
          · subst hi4; simp [formalWCoeff_zero]
          · rw [norm_mul]
            exact mul_le_one₀ (ih i (by omega)) (norm_nonneg _) (ih (m + 4 - i) (by omega))
      have hterm4 : ‖W.a₄ * ∑ i ∈ Finset.range (m + 4),
          formalWCoeff W i * formalWCoeff W (m + 3 - i)‖ ≤ 1 := by
        rw [norm_mul]
        refine mul_le_one₀ ha4 (norm_nonneg _) (norm_K_sum_le _ _ zero_le_one fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [norm_mul]
        exact mul_le_one₀ (ih i (by omega)) (norm_nonneg _) (ih (m + 3 - i) (by omega))
      have hterm6 : ‖W.a₆ * ∑ i ∈ Finset.range (m + 5), ∑ j ∈ Finset.range (m + 5 - i),
          formalWCoeff W i * formalWCoeff W j * formalWCoeff W (m + 4 - i - j)‖ ≤ 1 := by
        rw [norm_mul]
        refine mul_le_one₀ ha6 (norm_nonneg _) (norm_K_sum_le _ _ zero_le_one fun i hi =>
          norm_K_sum_le _ _ zero_le_one fun j hj => ?_)
        rw [Finset.mem_range] at hi hj
        by_cases hi4 : i = m + 4
        · subst hi4
          have hj0 : j = 0 := by omega
          subst hj0; simp [formalWCoeff_zero]
        · by_cases hj4 : j = m + 4
          · subst hj4
            have hi0 : i = 0 := by omega
            subst hi0; simp [formalWCoeff_zero]
          · by_cases hk4 : m + 4 - i - j = m + 4
            · have hi0 : i = 0 := by omega
              subst hi0; simp [formalWCoeff_zero]
            · rw [norm_mul, norm_mul]
              exact mul_le_one₀ (mul_le_one₀ (ih i (by omega)) (norm_nonneg _) (ih j (by omega)))
                (norm_nonneg _) (ih (m + 4 - i - j) (by omega))
      exact (norm_K_nonarch _ _).trans (max_le
        ((norm_K_nonarch _ _).trans (max_le
          ((norm_K_nonarch _ _).trans (max_le
            ((norm_K_nonarch _ _).trans (max_le hterm1 hterm2)) hterm3)) hterm4)) hterm6)

private lemma powerSeries_mul_norm_le_one {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {f g : PowerSeries K}
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (f * g)‖ ≤ 1 := by
  rw [coeff_mul_eq_sum_range]
  refine norm_K_sum_le _ _ zero_le_one fun i _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf i) (norm_nonneg _) (hg (n - i))

private lemma powerSeries_pow_norm_le_one {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {f : PowerSeries K}
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) (k n : ℕ) :
    ‖PowerSeries.coeff n (f ^ k)‖ ≤ 1 := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ]
    exact powerSeries_mul_norm_le_one ih hf n

private lemma powerSeries_invOfUnit_one_norm_le_one {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {f : PowerSeries K}
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.invOfUnit f 1)‖ ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs with h0
    · simp
    · simp only [inv_one, Units.val_one, neg_mul, one_mul, norm_neg]
      refine norm_K_sum_le _ _ zero_le_one fun x hx => ?_
      split_ifs with hlt
      · rw [norm_mul]
        exact mul_le_one₀ (hf x.1) (norm_nonneg _) (ih x.2 hlt)
      · simp

private lemma invariantDiffSeries_coeff_norm_le_one {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {W : WeierstrassCurve K}
    (hW : IsIntegralModel W) (n : ℕ) :
    ‖PowerSeries.coeff n (invariantDiffSeries W)‖ ≤ 1 := by
  apply powerSeries_invOfUnit_one_norm_le_one
  intro k
  have hfw : ∀ m, ‖PowerSeries.coeff m (formalW W)‖ ≤ 1 := fun m => by
    rw [coeff_formalW]; exact formalW_coeff_norm_le_one hW m
  have hX : ∀ m, ‖PowerSeries.coeff m (PowerSeries.X : PowerSeries K)‖ ≤ 1 := fun m => by
    rw [PowerSeries.coeff_X]; split_ifs <;> simp
  have h1 : ∀ m, ‖PowerSeries.coeff m (1 : PowerSeries K)‖ ≤ 1 := fun m => by
    rw [PowerSeries.coeff_one]; split_ifs <;> simp
  have hC : ∀ {c : K}, ‖c‖ ≤ 1 → ∀ m, ‖PowerSeries.coeff m (PowerSeries.C c)‖ ≤ 1 := fun hc m => by
    rw [PowerSeries.coeff_C]; split_ifs; exact hc; simp
  rcases hW with ⟨ha1, ha2, ha3, ha4, ha6⟩
  have h2a3 : ‖(2 : K) * W.a₃‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ (norm_K_natCast_le_one 2) (norm_nonneg _) ha3
  have h2a4 : ‖(2 : K) * W.a₄‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ (norm_K_natCast_le_one 2) (norm_nonneg _) ha4
  have h3a6 : ‖(3 : K) * W.a₆‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ (norm_K_natCast_le_one 3) (norm_nonneg _) ha6
  have ht1 := powerSeries_mul_norm_le_one (hC ha1) hX k
  have ht2 := powerSeries_mul_norm_le_one (hC ha2) (powerSeries_pow_norm_le_one hX 2) k
  have ht3 := powerSeries_mul_norm_le_one (hC h2a3) hfw k
  have ht4 := powerSeries_mul_norm_le_one (powerSeries_mul_norm_le_one (hC h2a4) hX) hfw k
  have ht6 := powerSeries_mul_norm_le_one (hC h3a6) (powerSeries_pow_norm_le_one hfw 2) k
  unfold invariantDiffDenom
  simp only [map_sub]
  exact (norm_K_sub_le _ _).trans (max_le
    ((norm_K_sub_le _ _).trans (max_le
      ((norm_K_sub_le _ _).trans (max_le
        ((norm_K_sub_le _ _).trans (max_le
          ((norm_K_sub_le _ _).trans (max_le (h1 k) ht1)) ht2)) ht3)) ht4)) ht6)

private lemma coeff_pow_norm_le_pow {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {g : PowerSeries K}
    (hg0 : PowerSeries.constantCoeff g = 0) {M : ℝ} (hM : 0 ≤ M)
    {N : ℕ} (hg : ∀ j, 1 ≤ j → j < N → ‖PowerSeries.coeff j g‖ ≤ M) :
    ∀ d k, 1 ≤ d → k ≤ N → (k = N → 2 ≤ d) →
      ‖PowerSeries.coeff k (g ^ d)‖ ≤ M ^ d := by
  intro d
  induction d with
  | zero => intro k hd; omega
  | succ d ih =>
    intro k _ hk hkn
    cases d with
    | zero =>
      rw [pow_one, pow_one]
      have hkne : k ≠ N := fun h => by have := hkn h; omega
      by_cases hk0 : k = 0
      · subst hk0
        have : PowerSeries.coeff 0 g = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [this, hM]
      · exact hg k (by omega) (by omega)
    | succ d =>
      rw [pow_succ g (d + 1), pow_succ M (d + 1), coeff_mul_eq_sum_range]
      refine norm_K_sum_le _ _ (mul_nonneg (pow_nonneg hM _) hM) fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [coeff_pow_eq_zero_of_lt hg0 (d := d + 1) (n := 0) (Nat.zero_lt_succ d), zero_mul, norm_zero]
        exact mul_nonneg (pow_nonneg hM _) hM
      · by_cases hik : i = k
        · subst hik
          have : PowerSeries.coeff 0 g = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
          simp [this, mul_nonneg (pow_nonneg hM _) hM]
        · rw [norm_mul]
          have h1 : ‖PowerSeries.coeff i (g ^ (d + 1))‖ ≤ M ^ (d + 1) :=
            ih i (by omega) (by omega) (fun h => by omega)
          have h2 : ‖PowerSeries.coeff (k - i) g‖ ≤ M := hg (k - i) (by omega) (by omega)
          exact mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hM _)

private lemma mulSeries_coeff_norm_le_p {p : ℕ} [hp : Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {W : WeierstrassCurve K}
    (hW : IsIntegralModel W) :
    ∀ k, 1 ≤ k → k < p → ‖PowerSeries.coeff k (mulSeries W p)‖ ≤ ‖(p : K)‖ := by
  intro k hk1 hkp
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hlog := congr_arg (PowerSeries.coeff k) (formalLog_subst_mulSeries W p)
    rw [coeff_subst_eq_sum (mulSeries_constantCoeff W p), PowerSeries.coeff_C_mul] at hlog
    have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      formalLog_coeff_zero, zero_mul, zero_add, formalLog_coeff_one, one_mul, pow_one] at hlog
    have ha : PowerSeries.coeff k (mulSeries W p) =
        (p : K) * PowerSeries.coeff k (formalLog W) -
        ∑ d ∈ Finset.Icc 2 k,
          PowerSeries.coeff d (formalLog W) * PowerSeries.coeff k (mulSeries W p ^ d) := by
      linear_combination hlog
    rw [ha]
    have hlog_norm : ∀ d, 1 ≤ d → d < p → ‖PowerSeries.coeff d (formalLog W)‖ ≤ 1 := by
      intro d hd1 hdp
      cases d with
      | zero => omega
      | succ m =>
        rw [formalLog_coeff_succ, norm_div]
        have hndvd : ¬ p ∣ (m + 1) := Nat.not_dvd_of_pos_of_lt (by omega) hdp
        rw [norm_K_natCast_eq_one hndvd, div_one]
        exact invariantDiffSeries_coeff_norm_le_one hW m
    have h1 : ‖(p : K) * PowerSeries.coeff k (formalLog W)‖ ≤ ‖(p : K)‖ := by
      rw [norm_mul]
      calc ‖(p : K)‖ * ‖PowerSeries.coeff k (formalLog W)‖
          ≤ ‖(p : K)‖ * 1 := mul_le_mul_of_nonneg_left (hlog_norm k hk1 hkp) (norm_nonneg _)
        _ = ‖(p : K)‖ := mul_one _
    have hp1 : ‖(p : K)‖ ≤ 1 := norm_K_natCast_le_one p
    have h2 : ‖∑ d ∈ Finset.Icc 2 k,
        PowerSeries.coeff d (formalLog W) * PowerSeries.coeff k (mulSeries W p ^ d)‖ ≤ ‖(p : K)‖ := by
      refine norm_K_sum_le _ _ (norm_nonneg _) fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      rw [norm_mul]
      have hc : ‖PowerSeries.coeff d (formalLog W)‖ ≤ 1 := hlog_norm d (by omega) (by omega)
      have hpow : ‖PowerSeries.coeff k (mulSeries W p ^ d)‖ ≤ ‖(p : K)‖ ^ d :=
        coeff_pow_norm_le_pow (mulSeries_constantCoeff W p) (norm_nonneg _)
          (fun j hj1 hjk => ih j hjk hj1 (by omega)) d k (by omega) le_rfl (fun _ => hd.1)
      have hpd : ‖(p : K)‖ ^ d ≤ ‖(p : K)‖ := by
        calc ‖(p : K)‖ ^ d ≤ ‖(p : K)‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hp1 (by omega)
          _ = ‖(p : K)‖ := pow_one _
      exact (mul_le_mul hc hpow (norm_nonneg _) zero_le_one).trans (by simpa using hpd)
    exact (norm_K_sub_le _ _).trans (max_le h1 h2)

private lemma mulSeries_coeff_p_sub_invariantDiff {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {W : WeierstrassCurve K}
    (hW : IsIntegralModel W) :
    ‖PowerSeries.coeff p (mulSeries W p) - PowerSeries.coeff (p - 1) (invariantDiffSeries W)‖ ≤
      ‖(p : K)‖ ^ 2 := by
  have hlog := congr_arg (PowerSeries.coeff p) (formalLog_subst_mulSeries W p)
  rw [coeff_subst_eq_sum (mulSeries_constantCoeff W p), PowerSeries.coeff_C_mul] at hlog
  have hsplit : Finset.range (p + 1) =
      insert 0 (insert 1 (insert p (Finset.Icc 2 (p - 1)))) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega)] at hlog
  rw [formalLog_coeff_zero, zero_mul, zero_add, formalLog_coeff_one, one_mul, pow_one,
    coeff_pow_self_of_constantCoeff_zero (mulSeries_constantCoeff W p) p,
    mulSeries_coeff_one] at hlog
  have hp_succ : p = (p - 1) + 1 := by omega
  have hlog_p : PowerSeries.coeff p (formalLog W) =
      PowerSeries.coeff (p - 1) (invariantDiffSeries W) / (p : K) := by
    rw [show PowerSeries.coeff p (formalLog W) = PowerSeries.coeff ((p - 1) + 1) (formalLog W) by
      rw [← hp_succ], formalLog_coeff_succ]
    congr 1; exact_mod_cast hp_succ.symm
  have hp_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hrhs : (p : K) * PowerSeries.coeff p (formalLog W) =
      PowerSeries.coeff (p - 1) (invariantDiffSeries W) := by
    rw [hlog_p, mul_div_cancel₀ _ hp_ne]
  have hpterm : PowerSeries.coeff p (formalLog W) * (p : K) ^ p =
      PowerSeries.coeff (p - 1) (invariantDiffSeries W) * (p : K) ^ (p - 1) := by
    rw [hlog_p, show (p : K) ^ p = (p : K) * (p : K) ^ (p - 1) by
      rw [← pow_succ', show (p - 1) + 1 = p by have := hp.out.one_le; omega]]
    field_simp
  have hdiff : PowerSeries.coeff p (mulSeries W p) -
      PowerSeries.coeff (p - 1) (invariantDiffSeries W) =
      -(PowerSeries.coeff (p - 1) (invariantDiffSeries W) * (p : K) ^ (p - 1)) -
      ∑ d ∈ Finset.Icc 2 (p - 1),
        PowerSeries.coeff d (formalLog W) * PowerSeries.coeff p (mulSeries W p ^ d) := by
    rw [hrhs, hpterm] at hlog
    linear_combination hlog
  rw [hdiff]
  have hp1 : ‖(p : K)‖ ≤ 1 := norm_K_natCast_le_one p
  have hterm_p : ‖-(PowerSeries.coeff (p - 1) (invariantDiffSeries W) * (p : K) ^ (p - 1))‖ ≤
      ‖(p : K)‖ ^ 2 := by
    rw [norm_neg, norm_mul, norm_pow]
    have h1 : ‖PowerSeries.coeff (p - 1) (invariantDiffSeries W)‖ ≤ 1 :=
      invariantDiffSeries_coeff_norm_le_one hW (p - 1)
    have h2 : ‖(p : K)‖ ^ (p - 1) ≤ ‖(p : K)‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) hp1 (by omega)
    exact (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) zero_le_one).trans (by simp)
  have hterm_mid : ‖∑ d ∈ Finset.Icc 2 (p - 1),
      PowerSeries.coeff d (formalLog W) * PowerSeries.coeff p (mulSeries W p ^ d)‖ ≤
      ‖(p : K)‖ ^ 2 := by
    refine norm_K_sum_le _ _ (pow_nonneg (norm_nonneg _) 2) fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [norm_mul]
    have hlog_d : ‖PowerSeries.coeff d (formalLog W)‖ ≤ 1 := by
      cases d with
      | zero => omega
      | succ m =>
        rw [formalLog_coeff_succ, norm_div,
          norm_K_natCast_eq_one (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), div_one]
        exact invariantDiffSeries_coeff_norm_le_one hW m
    have hpow_d : ‖PowerSeries.coeff p (mulSeries W p ^ d)‖ ≤ ‖(p : K)‖ ^ d :=
      coeff_pow_norm_le_pow (mulSeries_constantCoeff W p) (norm_nonneg _)
        (mulSeries_coeff_norm_le_p hW) d p (by omega) le_rfl (fun _ => hd.1)
    have hle2 : ‖(p : K)‖ ^ d ≤ ‖(p : K)‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) hp1 hd.1
    exact (mul_le_mul hlog_d hpow_d (norm_nonneg _) zero_le_one).trans (by simpa using hle2)
  exact (norm_K_sub_le _ _).trans (max_le hterm_p hterm_mid)

/-! ### Pullback of formalW, invariantDiffSeries, formalLog, and mulSeries under VariableChange -/

private noncomputable def changeDen {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) : PowerSeries K :=
  1 + PowerSeries.C C.s * PowerSeries.X + PowerSeries.C (C.t - C.s * C.r) * formalW W

private noncomputable def changeSeries {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) : PowerSeries K :=
  PowerSeries.C (C.u : K) * (PowerSeries.X - PowerSeries.C C.r * formalW W) *
    PowerSeries.invOfUnit (changeDen W C) 1

private lemma changeDen_constantCoeff {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) :
    PowerSeries.constantCoeff (changeDen W C) = 1 := by
  simp [changeDen, formalW_constantCoeff]

private lemma changeDen_mul_inv {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) :
    changeDen W C * PowerSeries.invOfUnit (changeDen W C) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ 1 (by simp [changeDen_constantCoeff])

private lemma changeSeries_constantCoeff {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) :
    PowerSeries.constantCoeff (changeSeries W C) = 0 := by
  simp [changeSeries, formalW_constantCoeff]

private lemma changeSeries_coeff_one {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) :
    PowerSeries.coeff 1 (changeSeries W C) = (C.u : K) := by
  rw [changeSeries, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have h0 : PowerSeries.coeff 0
      (PowerSeries.C (C.u : K) * (PowerSeries.X - PowerSeries.C C.r * formalW W)) = 0 := by
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, formalW_constantCoeff]
  have h1 : PowerSeries.coeff 1
      (PowerSeries.C (C.u : K) * (PowerSeries.X - PowerSeries.C C.r * formalW W)) = (C.u : K) := by
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, coeff_formalW, formalWCoeff_one]
  have hinv0 : PowerSeries.coeff 0 (PowerSeries.invOfUnit (changeDen W C) 1) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
    simp
  rw [h0, h1, hinv0]; ring

private lemma changeSeries_mul_den {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) :
    changeSeries W C * changeDen W C =
      PowerSeries.C (C.u : K) * (PowerSeries.X - PowerSeries.C C.r * formalW W) := by
  rw [changeSeries, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _), changeDen_mul_inv, mul_one]

private lemma formalW_subst_changeSeries {K : Type*} [Field K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) :
    (formalW (C • W)).subst (changeSeries W C) =
      PowerSeries.C ((C.u : K) ^ 3) * formalW W * PowerSeries.invOfUnit (changeDen W C) 1 := by
  set f := changeSeries W C
  set den := changeDen W C
  set denInv := PowerSeries.invOfUnit den 1
  set wtr := PowerSeries.C ((C.u : K) ^ 3) * formalW W * denInv
  have hf0 : PowerSeries.constantCoeff f = 0 := changeSeries_constantCoeff W C
  have hsub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hden : den * denInv = 1 := changeDen_mul_inv W C
  have hf_den : f * den = PowerSeries.C (C.u : K) * (PowerSeries.X - PowerSeries.C C.r * formalW W) :=
    changeSeries_mul_den W C
  have hwtr_den : wtr * den = PowerSeries.C ((C.u : K) ^ 3) * formalW W := by
    rw [show wtr * den = PowerSeries.C ((C.u : K) ^ 3) * formalW W * (den * denInv) by ring,
      hden, mul_one]
  apply formalW_subst_unique (C • W) hf0
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum hf0]
    simp [coeff_formalW, formalWCoeff_zero]
  · simp [wtr, formalW_constantCoeff]
  · have h := congr_arg (PowerSeries.subst f) (formalW_eq (C • W))
    simp only [PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub,
      PowerSeries.subst_C, PowerSeries.subst_X hsub] at h
    exact h
  · have hmul3 : wtr * den ^ 3 =
        (f ^ 3 + PowerSeries.C (C • W).a₁ * f * wtr + PowerSeries.C (C • W).a₂ * f ^ 2 * wtr
          + PowerSeries.C (C • W).a₃ * wtr ^ 2 + PowerSeries.C (C • W).a₄ * f * wtr ^ 2
          + PowerSeries.C (C • W).a₆ * wtr ^ 3) * den ^ 3 := by
      have hp1 : PowerSeries.C (↑C.u⁻¹ : K) * PowerSeries.C (C.u : K) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      have hp2 : PowerSeries.C (↑C.u⁻¹ : K) ^ 2 * PowerSeries.C (C.u : K) ^ 2 = 1 := by
        rw [← mul_pow, hp1, one_pow]
      have hp3 : PowerSeries.C (↑C.u⁻¹ : K) ^ 3 * PowerSeries.C (C.u : K) ^ 3 = 1 := by
        rw [← mul_pow, hp1, one_pow]
      have hp4 : PowerSeries.C (↑C.u⁻¹ : K) ^ 4 * PowerSeries.C (C.u : K) ^ 4 = 1 := by
        rw [← mul_pow, hp1, one_pow]
      have hp6 : PowerSeries.C (↑C.u⁻¹ : K) ^ 6 * PowerSeries.C (C.u : K) ^ 6 = 1 := by
        rw [← mul_pow, hp1, one_pow]
      have hfd : f * den = PowerSeries.C (C.u : K) * (PowerSeries.X - PowerSeries.C C.r * formalW W) :=
        hf_den
      have hwd : wtr * den = PowerSeries.C ((C.u : K) ^ 3) * formalW W := hwtr_den
      have hW := formalW_eq W
      simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.variableChange_a₆, map_mul, map_add, map_sub, map_pow, map_ofNat]
      have hL : wtr * den ^ 3 = (wtr * den) * den ^ 2 := by ring
      have hR : (f ^ 3 + PowerSeries.C (↑C.u⁻¹ : K) * (PowerSeries.C W.a₁ + 2 * PowerSeries.C C.s) * f * wtr +
          PowerSeries.C (↑C.u⁻¹ : K) ^ 2 * (PowerSeries.C W.a₂ - PowerSeries.C C.s * PowerSeries.C W.a₁ +
            3 * PowerSeries.C C.r - PowerSeries.C C.s ^ 2) * f ^ 2 * wtr +
          PowerSeries.C (↑C.u⁻¹ : K) ^ 3 * (PowerSeries.C W.a₃ + PowerSeries.C C.r * PowerSeries.C W.a₁ +
            2 * PowerSeries.C C.t) * wtr ^ 2 +
          PowerSeries.C (↑C.u⁻¹ : K) ^ 4 * (PowerSeries.C W.a₄ - PowerSeries.C C.s * PowerSeries.C W.a₃ +
            2 * PowerSeries.C C.r * PowerSeries.C W.a₂ - (PowerSeries.C C.t + PowerSeries.C C.r * PowerSeries.C C.s) *
            PowerSeries.C W.a₁ + 3 * PowerSeries.C C.r ^ 2 - 2 * PowerSeries.C C.s * PowerSeries.C C.t) * f * wtr ^ 2 +
          PowerSeries.C (↑C.u⁻¹ : K) ^ 6 * (PowerSeries.C W.a₆ + PowerSeries.C C.r * PowerSeries.C W.a₄ +
            PowerSeries.C C.r ^ 2 * PowerSeries.C W.a₂ + PowerSeries.C C.r ^ 3 - PowerSeries.C C.t * PowerSeries.C W.a₃ -
            PowerSeries.C C.t ^ 2 - PowerSeries.C C.r * PowerSeries.C C.t * PowerSeries.C W.a₁) * wtr ^ 3) * den ^ 3 =
          (f * den) ^ 3 + PowerSeries.C (↑C.u⁻¹ : K) * (PowerSeries.C W.a₁ + 2 * PowerSeries.C C.s) * (f * den) * (wtr * den) * den +
          PowerSeries.C (↑C.u⁻¹ : K) ^ 2 * (PowerSeries.C W.a₂ - PowerSeries.C C.s * PowerSeries.C W.a₁ +
            3 * PowerSeries.C C.r - PowerSeries.C C.s ^ 2) * (f * den) ^ 2 * (wtr * den) +
          PowerSeries.C (↑C.u⁻¹ : K) ^ 3 * (PowerSeries.C W.a₃ + PowerSeries.C C.r * PowerSeries.C W.a₁ +
            2 * PowerSeries.C C.t) * (wtr * den) ^ 2 * den +
          PowerSeries.C (↑C.u⁻¹ : K) ^ 4 * (PowerSeries.C W.a₄ - PowerSeries.C C.s * PowerSeries.C W.a₃ +
            2 * PowerSeries.C C.r * PowerSeries.C W.a₂ - (PowerSeries.C C.t + PowerSeries.C C.r * PowerSeries.C C.s) *
            PowerSeries.C W.a₁ + 3 * PowerSeries.C C.r ^ 2 - 2 * PowerSeries.C C.s * PowerSeries.C C.t) * (f * den) * (wtr * den) ^ 2 +
          PowerSeries.C (↑C.u⁻¹ : K) ^ 6 * (PowerSeries.C W.a₆ + PowerSeries.C C.r * PowerSeries.C W.a₄ +
            PowerSeries.C C.r ^ 2 * PowerSeries.C W.a₂ + PowerSeries.C C.r ^ 3 - PowerSeries.C C.t * PowerSeries.C W.a₃ -
            PowerSeries.C C.t ^ 2 - PowerSeries.C C.r * PowerSeries.C C.t * PowerSeries.C W.a₁) * (wtr * den) ^ 3 := by ring
      rw [hL, hR, hfd, hwd, map_pow]
      simp only [den, changeDen, map_sub, map_mul]
      linear_combination
        PowerSeries.C (C.u : K) ^ 3 * hW
        - (PowerSeries.C W.a₁ + 2 * PowerSeries.C C.s) * (PowerSeries.X - PowerSeries.C C.r * formalW W) * formalW W *
          (1 + PowerSeries.C C.s * PowerSeries.X + (PowerSeries.C C.t - PowerSeries.C C.s * PowerSeries.C C.r) * formalW W) *
          PowerSeries.C (C.u : K) ^ 3 * hp1
        - (PowerSeries.C W.a₂ - PowerSeries.C C.s * PowerSeries.C W.a₁ + 3 * PowerSeries.C C.r - PowerSeries.C C.s ^ 2) *
          (PowerSeries.X - PowerSeries.C C.r * formalW W) ^ 2 * formalW W * PowerSeries.C (C.u : K) ^ 3 * hp2
        - (PowerSeries.C W.a₃ + PowerSeries.C C.r * PowerSeries.C W.a₁ + 2 * PowerSeries.C C.t) *
          formalW W ^ 2 * (1 + PowerSeries.C C.s * PowerSeries.X + (PowerSeries.C C.t - PowerSeries.C C.s * PowerSeries.C C.r) * formalW W) *
          PowerSeries.C (C.u : K) ^ 3 * hp3
        - (PowerSeries.C W.a₄ - PowerSeries.C C.s * PowerSeries.C W.a₃ + 2 * PowerSeries.C C.r * PowerSeries.C W.a₂ -
            (PowerSeries.C C.t + PowerSeries.C C.r * PowerSeries.C C.s) * PowerSeries.C W.a₁ +
            3 * PowerSeries.C C.r ^ 2 - 2 * PowerSeries.C C.s * PowerSeries.C C.t) *
          (PowerSeries.X - PowerSeries.C C.r * formalW W) * formalW W ^ 2 * PowerSeries.C (C.u : K) ^ 3 * hp4
        - (PowerSeries.C W.a₆ + PowerSeries.C C.r * PowerSeries.C W.a₄ + PowerSeries.C C.r ^ 2 * PowerSeries.C W.a₂ +
            PowerSeries.C C.r ^ 3 - PowerSeries.C C.t * PowerSeries.C W.a₃ - PowerSeries.C C.t ^ 2 -
            PowerSeries.C C.r * PowerSeries.C C.t * PowerSeries.C W.a₁) *
          formalW W ^ 3 * PowerSeries.C (C.u : K) ^ 3 * hp6
    have hinv3 : den ^ 3 * denInv ^ 3 = 1 := by rw [← mul_pow, hden, one_pow]
    calc wtr = (wtr * den ^ 3) * denInv ^ 3 := by rw [mul_assoc, hinv3, mul_one]
      _ = (f ^ 3 + PowerSeries.C (C • W).a₁ * f * wtr + PowerSeries.C (C • W).a₂ * f ^ 2 * wtr
          + PowerSeries.C (C • W).a₃ * wtr ^ 2 + PowerSeries.C (C • W).a₄ * f * wtr ^ 2
          + PowerSeries.C (C • W).a₆ * wtr ^ 3) * den ^ 3 * denInv ^ 3 := by rw [hmul3]
      _ = f ^ 3 + PowerSeries.C (C • W).a₁ * f * wtr + PowerSeries.C (C • W).a₂ * f ^ 2 * wtr
          + PowerSeries.C (C • W).a₃ * wtr ^ 2 + PowerSeries.C (C • W).a₄ * f * wtr ^ 2
          + PowerSeries.C (C • W).a₆ * wtr ^ 3 := by rw [mul_assoc, hinv3, mul_one]

private lemma derivative_formalW_mul_denom {K : Type*} [Field K] (W : WeierstrassCurve K) :
    PowerSeries.derivative K (formalW W) * invariantDiffDenom W =
      3 * PowerSeries.X ^ 2 + PowerSeries.C W.a₁ * formalW W
        + 2 * PowerSeries.C W.a₂ * PowerSeries.X * formalW W
        + PowerSeries.C W.a₄ * formalW W ^ 2 := by
  have h := congr_arg (PowerSeries.derivative K) (formalW_eq W)
  simp only [map_add, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_pow,
    PowerSeries.derivative_C, PowerSeries.derivative_X, zero_mul, mul_zero, zero_add, add_zero,
    mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
  unfold invariantDiffDenom
  simp only [map_mul, map_ofNat]
  linear_combination h

private lemma formalLog_subst_changeSeries {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) :
    (formalLog (C • W)).subst (changeSeries W C) = PowerSeries.C (C.u : K) * formalLog W := by
  set f := changeSeries W C
  set den := changeDen W C
  set denInv := PowerSeries.invOfUnit den 1
  have hf0 : PowerSeries.constantCoeff f = 0 := changeSeries_constantCoeff W C
  have hsub : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hden : den * denInv = 1 := changeDen_mul_inv W C
  apply PowerSeries.derivative.ext
  · rw [PowerSeries.derivative_subst hsub, derivative_formalLog, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero, derivative_formalLog]
    -- Show invariantDiffSeries (C • W) (f) * f' = C u * invariantDiffSeries W
    -- Equivalently f' * invariantDiffDenom W = C u * (invariantDiffDenom (C • W)).subst f
    have hkey : PowerSeries.derivative K f * invariantDiffDenom W =
        PowerSeries.C (C.u : K) * (invariantDiffDenom (C • W)).subst f := by
      have hfd : f * den = PowerSeries.C (C.u : K) * (PowerSeries.X - PowerSeries.C C.r * formalW W) :=
        changeSeries_mul_den W C
      have hdf : PowerSeries.derivative K f * den + f * PowerSeries.derivative K den =
          PowerSeries.C (C.u : K) * (1 - PowerSeries.C C.r * PowerSeries.derivative K (formalW W)) := by
        have h := congr_arg (PowerSeries.derivative K) hfd
        simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_C, zero_mul, mul_zero,
          zero_add, add_zero, map_sub, PowerSeries.derivative_X, mul_one] at h
        linear_combination h
      have hdden : PowerSeries.derivative K den =
          PowerSeries.C C.s + PowerSeries.C (C.t - C.s * C.r) * PowerSeries.derivative K (formalW W) := by
        simp [den, changeDen, Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
      have hmul2 : PowerSeries.derivative K f * invariantDiffDenom W * den ^ 2 =
          PowerSeries.C (C.u : K) * (invariantDiffDenom (C • W)).subst f * den ^ 2 := by
        have hLHS : PowerSeries.derivative K f * invariantDiffDenom W * den ^ 2 =
            ((PowerSeries.derivative K f * den) * den) * invariantDiffDenom W := by ring
        have hdf' : PowerSeries.derivative K f * den =
            PowerSeries.C (C.u : K) * (1 - PowerSeries.C C.r * PowerSeries.derivative K (formalW W)) -
            f * PowerSeries.derivative K den := by linear_combination hdf
        have hLHS2 : PowerSeries.derivative K f * invariantDiffDenom W * den ^ 2 =
            PowerSeries.C (C.u : K) *
              ((invariantDiffDenom W - PowerSeries.C C.r * (PowerSeries.derivative K (formalW W) * invariantDiffDenom W)) * den -
               (PowerSeries.X - PowerSeries.C C.r * formalW W) *
                (PowerSeries.C C.s * invariantDiffDenom W +
                 PowerSeries.C (C.t - C.s * C.r) * (PowerSeries.derivative K (formalW W) * invariantDiffDenom W))) := by
          rw [hLHS, hdf', hdden]
          linear_combination -PowerSeries.C C.s * invariantDiffDenom W * hfd
            - PowerSeries.C (C.t - C.s * C.r) * PowerSeries.derivative K (formalW W) * invariantDiffDenom W * hfd
        have hDsub : (invariantDiffDenom (C • W)).subst f * den ^ 2 =
            den ^ 2 - PowerSeries.C (C • W).a₁ * (f * den) * den
              - PowerSeries.C (C • W).a₂ * (f * den) ^ 2
              - PowerSeries.C (2 * (C • W).a₃) * (PowerSeries.C ((C.u : K) ^ 3) * formalW W) * den
              - PowerSeries.C (2 * (C • W).a₄) * (f * den) * (PowerSeries.C ((C.u : K) ^ 3) * formalW W)
              - PowerSeries.C (3 * (C • W).a₆) * (PowerSeries.C ((C.u : K) ^ 3) * formalW W) ^ 2 := by
          unfold invariantDiffDenom
          have hsub1 : PowerSeries.subst f (1 : PowerSeries K) = 1 := by
            change PowerSeries.subst f (PowerSeries.C 1) = 1
            rw [PowerSeries.subst_C, map_one]
          have hsubW : PowerSeries.subst f (formalW (C • W)) =
              PowerSeries.C ((C.u : K) ^ 3) * formalW W * denInv := formalW_subst_changeSeries W C
          simp only [PowerSeries.subst_sub hsub, PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub,
            PowerSeries.subst_C, PowerSeries.subst_X hsub, hsub1, hsubW]
          have hwd : PowerSeries.C ((C.u : K) ^ 3) * formalW W * denInv * den =
              PowerSeries.C ((C.u : K) ^ 3) * formalW W := by
            rw [mul_assoc, mul_comm denInv den, hden, mul_one]
          change (1 - PowerSeries.C (C • W).a₁ * f - PowerSeries.C (C • W).a₂ * f ^ 2
            - PowerSeries.C (2 * (C • W).a₃) * (PowerSeries.C ((C.u : K) ^ 3) * formalW W * denInv)
            - PowerSeries.C (2 * (C • W).a₄) * f * (PowerSeries.C ((C.u : K) ^ 3) * formalW W * denInv)
            - PowerSeries.C (3 * (C • W).a₆) * (PowerSeries.C ((C.u : K) ^ 3) * formalW W * denInv) ^ 2) * den ^ 2 = _
          linear_combination
            -PowerSeries.C (2 * (C • W).a₃) * den * hwd
            - PowerSeries.C (2 * (C • W).a₄) * (f * den) * hwd
            - PowerSeries.C (3 * (C • W).a₆) * (PowerSeries.C ((C.u : K) ^ 3) * formalW W * denInv * den +
                PowerSeries.C ((C.u : K) ^ 3) * formalW W) * hwd
        rw [hLHS2, mul_assoc, hDsub, hfd, derivative_formalW_mul_denom W]
        have hp1 : PowerSeries.C (↑C.u⁻¹ : K) * PowerSeries.C (C.u : K) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have hp2 : PowerSeries.C (↑C.u⁻¹ : K) ^ 2 * PowerSeries.C (C.u : K) ^ 2 = 1 := by
          rw [← mul_pow, hp1, one_pow]
        have hp3 : PowerSeries.C (↑C.u⁻¹ : K) ^ 3 * PowerSeries.C (C.u : K) ^ 3 = 1 := by
          rw [← mul_pow, hp1, one_pow]
        have hp4 : PowerSeries.C (↑C.u⁻¹ : K) ^ 4 * PowerSeries.C (C.u : K) ^ 4 = 1 := by
          rw [← mul_pow, hp1, one_pow]
        have hp6 : PowerSeries.C (↑C.u⁻¹ : K) ^ 6 * PowerSeries.C (C.u : K) ^ 6 = 1 := by
          rw [← mul_pow, hp1, one_pow]
        have hW := formalW_eq W
        simp only [invariantDiffDenom, den, changeDen,
          WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
          WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
          WeierstrassCurve.variableChange_a₆, map_mul, map_add, map_sub, map_pow, map_ofNat]
        linear_combination
          3 * PowerSeries.C (C.u : K) * PowerSeries.C C.t * hW
          + PowerSeries.C (C.u : K) * (PowerSeries.C W.a₁ + 2 * PowerSeries.C C.s) *
            (PowerSeries.X - PowerSeries.C C.r * formalW W) *
            (1 + PowerSeries.C C.s * PowerSeries.X + (PowerSeries.C C.t - PowerSeries.C C.s * PowerSeries.C C.r) * formalW W) *
            hp1
          + PowerSeries.C (C.u : K) * (PowerSeries.C W.a₂ - PowerSeries.C C.s * PowerSeries.C W.a₁ +
              3 * PowerSeries.C C.r - PowerSeries.C C.s ^ 2) *
            (PowerSeries.X - PowerSeries.C C.r * formalW W) ^ 2 * hp2
          + 2 * PowerSeries.C (C.u : K) * (PowerSeries.C W.a₃ + PowerSeries.C C.r * PowerSeries.C W.a₁ +
              2 * PowerSeries.C C.t) * formalW W *
            (1 + PowerSeries.C C.s * PowerSeries.X + (PowerSeries.C C.t - PowerSeries.C C.s * PowerSeries.C C.r) * formalW W) *
            hp3
          + 2 * PowerSeries.C (C.u : K) * (PowerSeries.C W.a₄ - PowerSeries.C C.s * PowerSeries.C W.a₃ +
              2 * PowerSeries.C C.r * PowerSeries.C W.a₂ - (PowerSeries.C C.t + PowerSeries.C C.r * PowerSeries.C C.s) *
              PowerSeries.C W.a₁ + 3 * PowerSeries.C C.r ^ 2 - 2 * PowerSeries.C C.s * PowerSeries.C C.t) *
            (PowerSeries.X - PowerSeries.C C.r * formalW W) * formalW W * hp4
          + 3 * PowerSeries.C (C.u : K) * (PowerSeries.C W.a₆ + PowerSeries.C C.r * PowerSeries.C W.a₄ +
              PowerSeries.C C.r ^ 2 * PowerSeries.C W.a₂ + PowerSeries.C C.r ^ 3 -
              PowerSeries.C C.t * PowerSeries.C W.a₃ - PowerSeries.C C.t ^ 2 -
              PowerSeries.C C.r * PowerSeries.C C.t * PowerSeries.C W.a₁) * formalW W ^ 2 * hp6
      have hinv2 : den ^ 2 * denInv ^ 2 = 1 := by rw [← mul_pow, hden, one_pow]
      calc PowerSeries.derivative K f * invariantDiffDenom W
          = PowerSeries.derivative K f * invariantDiffDenom W * den ^ 2 * denInv ^ 2 := by
              rw [mul_assoc, hinv2, mul_one]
        _ = PowerSeries.C (C.u : K) * (invariantDiffDenom (C • W)).subst f * den ^ 2 * denInv ^ 2 := by
              rw [hmul2]
        _ = PowerSeries.C (C.u : K) * (invariantDiffDenom (C • W)).subst f := by
              rw [mul_assoc, hinv2, mul_one]
    have hmul_id : (invariantDiffDenom (C • W)).subst f * (invariantDiffSeries (C • W)).subst f = 1 := by
      rw [← PowerSeries.subst_mul hsub, invariantDiffDenom_mul_series]
      change PowerSeries.subst f (PowerSeries.C 1) = 1
      rw [PowerSeries.subst_C, map_one]
    calc (invariantDiffSeries (C • W)).subst f * PowerSeries.derivative K f
        = (invariantDiffSeries (C • W)).subst f *
            (PowerSeries.derivative K f * invariantDiffDenom W) * invariantDiffSeries W := by
            have := invariantDiffDenom_mul_series W
            linear_combination -(invariantDiffSeries (C • W)).subst f * PowerSeries.derivative K f * this
      _ = (invariantDiffSeries (C • W)).subst f *
            (PowerSeries.C (C.u : K) * (invariantDiffDenom (C • W)).subst f) * invariantDiffSeries W := by
            rw [hkey]
      _ = PowerSeries.C (C.u : K) *
            ((invariantDiffDenom (C • W)).subst f * (invariantDiffSeries (C • W)).subst f) *
            invariantDiffSeries W := by ring
      _ = PowerSeries.C (C.u : K) * invariantDiffSeries W := by rw [hmul_id, mul_one]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum hf0]
    simp [formalLog_coeff_zero, formalLog_constantCoeff]

private lemma mulSeries_subst_changeSeries {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) (m : ℕ) :
    (mulSeries (C • W) m).subst (changeSeries W C) =
      (changeSeries W C).subst (mulSeries W m) := by
  set f := changeSeries W C
  have hf0 : PowerSeries.constantCoeff f = 0 := changeSeries_constantCoeff W C
  have hsf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  have hsm : PowerSeries.HasSubst (mulSeries W m) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (mulSeries_constantCoeff W m)
  have hsm' : PowerSeries.HasSubst (mulSeries (C • W) m) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (mulSeries_constantCoeff (C • W) m)
  apply subst_left_cancel_of_coeff_one_ne_zero (formalLog_constantCoeff (C • W))
    (by rw [formalLog_coeff_one]; exact one_ne_zero)
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum hf0]
    simp [show PowerSeries.coeff 0 (mulSeries (C • W) m) = 0 by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, mulSeries_constantCoeff]]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum (mulSeries_constantCoeff W m)]
    simp [show PowerSeries.coeff 0 f = 0 by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0]]
  · rw [← PowerSeries.subst_comp_subst_apply hsm' hsf, formalLog_subst_mulSeries,
      PowerSeries.subst_mul hsf, PowerSeries.subst_C, formalLog_subst_changeSeries]
    rw [← PowerSeries.subst_comp_subst_apply hsf hsm, formalLog_subst_changeSeries,
      PowerSeries.subst_mul hsm, PowerSeries.subst_C, formalLog_subst_mulSeries]
    change PowerSeries.C (m : K) * (PowerSeries.C (C.u : K) * formalLog W) =
      PowerSeries.C (C.u : K) * (PowerSeries.C (m : K) * formalLog W)
    ring

private lemma variableChange_isIntegral {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {W : WeierstrassCurve K}
    (hW : IsIntegralModel W) {C : WeierstrassCurve.VariableChange K}
    (hu : ‖(C.u : K)‖ = 1) (hr : ‖C.r‖ ≤ 1) (hs : ‖C.s‖ ≤ 1) (ht : ‖C.t‖ ≤ 1) :
    IsIntegralModel (C • W) := by
  rcases hW with ⟨ha1, ha2, ha3, ha4, ha6⟩
  have hui : ‖(↑C.u⁻¹ : K)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  have hn2 : ‖(2 : K)‖ ≤ 1 := norm_K_natCast_le_one 2
  have hn3 : ‖(3 : K)‖ ≤ 1 := norm_K_natCast_le_one 3
  have mul1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy => by
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  have add1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx hy =>
    (norm_K_nonarch _ _).trans (max_le hx hy)
  have sub1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy =>
    (norm_K_sub_le _ _).trans (max_le hx hy)
  have pow1 : ∀ {x : K} (k : ℕ), ‖x‖ ≤ 1 → ‖x ^ k‖ ≤ 1 := fun k hx => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.variableChange_a₁]
    exact mul1 hui.le (add1 ha1 (mul1 hn2 hs))
  · rw [WeierstrassCurve.variableChange_a₂]
    exact mul1 (pow1 2 hui.le) (sub1 (add1 (sub1 ha2 (mul1 hs ha1)) (mul1 hn3 hr)) (pow1 2 hs))
  · rw [WeierstrassCurve.variableChange_a₃]
    exact mul1 (pow1 3 hui.le) (add1 (add1 ha3 (mul1 hr ha1)) (mul1 hn2 ht))
  · rw [WeierstrassCurve.variableChange_a₄]
    exact mul1 (pow1 4 hui.le)
      (sub1 (add1 (sub1 (add1 (sub1 ha4 (mul1 hs ha3)) (mul1 (mul1 hn2 hr) ha2))
        (mul1 (add1 ht (mul1 hr hs)) ha1)) (mul1 hn3 (pow1 2 hr))) (mul1 (mul1 hn2 hs) ht))
  · rw [WeierstrassCurve.variableChange_a₆]
    exact mul1 (pow1 6 hui.le)
      (sub1 (sub1 (sub1 (add1 (add1 (add1 ha6 (mul1 hr ha4)) (mul1 (pow1 2 hr) ha2)) (pow1 3 hr))
        (mul1 ht ha3)) (pow1 2 ht)) (mul1 (mul1 hr ht) ha1))

private lemma mulSeries_coeff_p_variableChange {p : ℕ} [hp : Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {W : WeierstrassCurve K}
    (hW : IsIntegralModel W) {C : WeierstrassCurve.VariableChange K}
    (hu : ‖(C.u : K)‖ = 1) (hr : ‖C.r‖ ≤ 1) (hs : ‖C.s‖ ≤ 1) (ht : ‖C.t‖ ≤ 1) :
    ‖PowerSeries.coeff p (mulSeries (C • W) p) -
      ((C.u⁻¹ : K) ^ (p - 1)) * PowerSeries.coeff p (mulSeries W p)‖ ≤ ‖(p : K)‖ := by
  have hCW : IsIntegralModel (C • W) := variableChange_isIntegral hW hu hr hs ht
  set f := changeSeries W C
  have hf_norm : ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1 := by
    have hfw : ∀ m, ‖PowerSeries.coeff m (formalW W)‖ ≤ 1 := fun m => by
      rw [coeff_formalW]; exact formalW_coeff_norm_le_one hW m
    have hX : ∀ m, ‖PowerSeries.coeff m (PowerSeries.X : PowerSeries K)‖ ≤ 1 := fun m => by
      rw [PowerSeries.coeff_X]; split_ifs <;> simp
    have h1 : ∀ m, ‖PowerSeries.coeff m (1 : PowerSeries K)‖ ≤ 1 := fun m => by
      rw [PowerSeries.coeff_one]; split_ifs <;> simp
    have hC : ∀ {c : K}, ‖c‖ ≤ 1 → ∀ m, ‖PowerSeries.coeff m (PowerSeries.C c)‖ ≤ 1 := fun hc m => by
      rw [PowerSeries.coeff_C]; split_ifs; exact hc; simp
    have htsr : ‖C.t - C.s * C.r‖ ≤ 1 :=
      (norm_K_sub_le _ _).trans (max_le ht (by rw [norm_mul]; exact mul_le_one₀ hs (norm_nonneg _) hr))
    have hden : ∀ m, ‖PowerSeries.coeff m (changeDen W C)‖ ≤ 1 := fun m => by
      unfold changeDen
      simp only [map_add]
      exact (norm_K_nonarch _ _).trans (max_le
        ((norm_K_nonarch _ _).trans (max_le (h1 m) (powerSeries_mul_norm_le_one (hC hs) hX m)))
        (powerSeries_mul_norm_le_one (hC htsr) hfw m))
    have hnum : ∀ m, ‖PowerSeries.coeff m (PowerSeries.C (C.u : K) * (PowerSeries.X - PowerSeries.C C.r * formalW W))‖ ≤ 1 :=
      fun m => powerSeries_mul_norm_le_one (hC hu.le) (fun k => by
        simp only [map_sub]
        exact (norm_K_sub_le _ _).trans (max_le (hX k) (powerSeries_mul_norm_le_one (hC hr) hfw k))) m
    exact powerSeries_mul_norm_le_one hnum (powerSeries_invOfUnit_one_norm_le_one hden)
  have heq := congr_arg (PowerSeries.coeff p) (mulSeries_subst_changeSeries W C p)
  rw [coeff_subst_eq_sum (changeSeries_constantCoeff W C),
    coeff_subst_eq_sum (mulSeries_constantCoeff W p)] at heq
  have hp2 : 2 ≤ p := hp.out.two_le
  have hsplitL : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsplitR : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  conv_lhs at heq => rw [hsplitL]
  conv_rhs at heq => rw [hsplitR]
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega)] at heq
  have hm0 : PowerSeries.coeff 0 (mulSeries (C • W) p) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, mulSeries_constantCoeff]
  have hf0 : PowerSeries.coeff 0 f = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, changeSeries_constantCoeff]
  rw [hm0, zero_mul, zero_add, hf0, zero_mul, zero_add,
    coeff_pow_self_of_constantCoeff_zero (changeSeries_constantCoeff W C) p,
    changeSeries_coeff_one, pow_one] at heq
  have hdiff : PowerSeries.coeff p (mulSeries (C • W) p) * (C.u : K) ^ p -
      (C.u : K) * PowerSeries.coeff p (mulSeries W p) =
      (∑ d ∈ Finset.Icc 2 p, PowerSeries.coeff d f * PowerSeries.coeff p (mulSeries W p ^ d)) -
      (∑ d ∈ Finset.Icc 1 (p - 1), PowerSeries.coeff d (mulSeries (C • W) p) * PowerSeries.coeff p (f ^ d)) := by
    linear_combination heq
  have hp1 : ‖(p : K)‖ ≤ 1 := norm_K_natCast_le_one p
  have hS1 : ‖∑ d ∈ Finset.Icc 2 p, PowerSeries.coeff d f * PowerSeries.coeff p (mulSeries W p ^ d)‖ ≤
      ‖(p : K)‖ := by
    refine norm_K_sum_le _ _ (norm_nonneg _) fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [norm_mul]
    have hpow := coeff_pow_norm_le_pow (mulSeries_constantCoeff W p) (norm_nonneg _)
      (mulSeries_coeff_norm_le_p hW) d p (by omega) le_rfl (fun _ => hd.1)
    have hpd : ‖(p : K)‖ ^ d ≤ ‖(p : K)‖ := by
      calc ‖(p : K)‖ ^ d ≤ ‖(p : K)‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hp1 (by omega)
        _ = ‖(p : K)‖ := pow_one _
    exact (mul_le_mul (hf_norm d) hpow (norm_nonneg _) zero_le_one).trans (by simpa using hpd)
  have hS2 : ‖∑ d ∈ Finset.Icc 1 (p - 1),
      PowerSeries.coeff d (mulSeries (C • W) p) * PowerSeries.coeff p (f ^ d)‖ ≤ ‖(p : K)‖ := by
    refine norm_K_sum_le _ _ (norm_nonneg _) fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [norm_mul]
    have ha := mulSeries_coeff_norm_le_p hCW d hd.1 (by omega)
    have hfp := powerSeries_pow_norm_le_one hf_norm d p
    exact (mul_le_mul ha hfp (norm_nonneg _) (norm_nonneg _)).trans (by simp)
  have hbound : ‖PowerSeries.coeff p (mulSeries (C • W) p) * (C.u : K) ^ p -
      (C.u : K) * PowerSeries.coeff p (mulSeries W p)‖ ≤ ‖(p : K)‖ := by
    rw [hdiff]; exact (norm_K_sub_le _ _).trans (max_le hS1 hS2)
  have hfac : PowerSeries.coeff p (mulSeries (C • W) p) -
      ((C.u : K)⁻¹ ^ (p - 1)) * PowerSeries.coeff p (mulSeries W p) =
      ((C.u : K)⁻¹ ^ p) *
        (PowerSeries.coeff p (mulSeries (C • W) p) * (C.u : K) ^ p -
          (C.u : K) * PowerSeries.coeff p (mulSeries W p)) := by
    have hp_eq : p = (p - 1) + 1 := by omega
    have hu_mul : (C.u : K)⁻¹ * (C.u : K) = 1 := inv_mul_cancel₀ C.u.ne_zero
    have hup : (C.u : K)⁻¹ ^ p * (C.u : K) ^ p = 1 := by rw [← mul_pow, hu_mul, one_pow]
    have hup1 : (C.u : K)⁻¹ ^ p * (C.u : K) = (C.u : K)⁻¹ ^ (p - 1) := by
      rw [show (C.u : K)⁻¹ ^ p = (C.u : K)⁻¹ ^ (p - 1) * (C.u : K)⁻¹ by
        rw [← pow_succ, show (p - 1) + 1 = p by omega], mul_assoc, hu_mul, mul_one]
    linear_combination -PowerSeries.coeff p (mulSeries (C • W) p) * hup
      + PowerSeries.coeff p (mulSeries W p) * hup1
  rw [hfac, norm_mul, norm_pow, norm_inv, hu, inv_one, one_pow, one_mul]
  exact hbound

private lemma invariantDiffSeries_scale {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) (u : Kˣ) (n : ℕ) :
    PowerSeries.coeff n (invariantDiffSeries ((⟨u, 0, 0, 0⟩ : WeierstrassCurve.VariableChange K) • W)) =
      (u⁻¹ : K) ^ n * PowerSeries.coeff n (invariantDiffSeries W) := by
  set C : WeierstrassCurve.VariableChange K := ⟨u, 0, 0, 0⟩
  have hch : changeSeries W C = PowerSeries.C (u : K) * PowerSeries.X := by
    have hden : changeDen W C = 1 := by simp [changeDen, C]
    have hinv : PowerSeries.invOfUnit (changeDen W C) 1 = 1 := by
      have := changeDen_mul_inv W C
      conv at this => lhs; lhs; rw [hden]
      rw [one_mul] at this
      exact this
    simp [changeSeries, C, hinv]
  have hlog := formalLog_subst_changeSeries W C
  rw [hch] at hlog
  have hderiv := congr_arg (PowerSeries.derivative K) hlog
  have hsub : PowerSeries.HasSubst (PowerSeries.C (u : K) * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [PowerSeries.derivative_subst hsub, derivative_formalLog, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    PowerSeries.derivative_X, mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    PowerSeries.derivative_C, mul_zero, add_zero, derivative_formalLog] at hderiv
  have hcn := congr_arg (PowerSeries.coeff n) hderiv
  rw [mul_comm _ (PowerSeries.C (u : K)), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hcn
  have hsubn : PowerSeries.coeff n ((invariantDiffSeries (C • W)).subst (PowerSeries.C (u : K) * PowerSeries.X)) =
      PowerSeries.coeff n (invariantDiffSeries (C • W)) * (u : K) ^ n := by
    rw [coeff_subst_eq_sum (by simp), Finset.sum_eq_single n]
    · rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self, mul_one]
    · intro d _ hne
      rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg hne.symm,
        mul_zero, mul_zero]
    · intro h; simp at h
  rw [hsubn] at hcn
  have hu_ne : (u : K) ≠ 0 := u.ne_zero
  have hmul : PowerSeries.coeff n (invariantDiffSeries (C • W)) * (u : K) ^ n =
      PowerSeries.coeff n (invariantDiffSeries W) := by
    apply mul_left_cancel₀ hu_ne
    linear_combination hcn
  have hu_inv : (u : K)⁻¹ ^ n * (u : K) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hu_ne, one_pow]
  rw [show (u⁻¹ : K) = (u : K)⁻¹ from rfl]
  calc PowerSeries.coeff n (invariantDiffSeries (C • W))
      = PowerSeries.coeff n (invariantDiffSeries (C • W)) * ((u : K) ^ n * (u : K)⁻¹ ^ n) := by
          rw [mul_comm ((u : K) ^ n), hu_inv, mul_one]
    _ = (PowerSeries.coeff n (invariantDiffSeries (C • W)) * (u : K) ^ n) * (u : K)⁻¹ ^ n := by ring
    _ = (u : K)⁻¹ ^ n * PowerSeries.coeff n (invariantDiffSeries W) := by rw [hmul]; ring

private lemma coeff_succ_invariantDiffDenom {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (k : ℕ) :
    PowerSeries.coeff (k + 1) (invariantDiffDenom W) =
      -(W.a₁ * (if k + 1 = 1 then 1 else 0))
      - W.a₂ * (if k + 1 = 2 then 1 else 0)
      - (2 * W.a₃) * formalWCoeff W (k + 1)
      - (2 * W.a₄) * formalWCoeff W k
      - (3 * W.a₆) * ∑ i ∈ Finset.range (k + 2), formalWCoeff W i * formalWCoeff W (k + 1 - i) := by
  unfold invariantDiffDenom
  simp only [map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_sub,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_succ_X_mul, coeff_formalW, coeff_formalW_sq]

private lemma invariantDiffSeries_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (W : WeierstrassCurve R) (n : ℕ) :
    PowerSeries.coeff n (invariantDiffSeries (W.map f)) =
      f (PowerSeries.coeff n (invariantDiffSeries W)) := by
  have hfw : ∀ k, formalWCoeff (W.map f) k = f (formalWCoeff W k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [formalWCoeff_zero]
      | 1 => simp [formalWCoeff_one]
      | 2 => simp [formalWCoeff_two]
      | 3 => simp [formalWCoeff_three]
      | m + 4 =>
        rw [formalWCoeff_add_four, formalWCoeff_add_four]
        simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
          WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_add, map_mul, map_sum]
        rw [ih (m + 3) (by omega), ih (m + 2) (by omega)]
        congr 1; congr 1; congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          by_cases hi0 : i = 0
          · subst hi0; simp [formalWCoeff_zero]
          · by_cases hi4 : i = m + 4
            · subst hi4; simp [formalWCoeff_zero]
            · rw [ih i (by omega), ih (m + 4 - i) (by omega)]
        · congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [ih i (by omega), ih (m + 3 - i) (by omega)]
        · congr 1
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hi hj
          by_cases hi4 : i = m + 4
          · subst hi4; have : j = 0 := by omega
            subst this; simp [formalWCoeff_zero]
          · by_cases hj4 : j = m + 4
            · subst hj4; have : i = 0 := by omega
              subst this; simp [formalWCoeff_zero]
            · by_cases hk4 : m + 4 - i - j = m + 4
              · have : i = 0 := by omega
                subst this; simp [formalWCoeff_zero]
              · rw [ih i (by omega), ih j (by omega), ih (m + 4 - i - j) (by omega)]
  have hden : ∀ k, PowerSeries.coeff k (invariantDiffDenom (W.map f)) =
      f (PowerSeries.coeff k (invariantDiffDenom W)) := by
    intro k
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        invariantDiffDenom_constantCoeff, invariantDiffDenom_constantCoeff, map_one]
    | succ k =>
      rw [coeff_succ_invariantDiffDenom, coeff_succ_invariantDiffDenom]
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, hfw, map_sub, map_neg, map_mul,
        map_ofNat, map_sum, apply_ite f, map_one, map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    change PowerSeries.coeff n (PowerSeries.invOfUnit (invariantDiffDenom (W.map f)) 1) =
      f (PowerSeries.coeff n (PowerSeries.invOfUnit (invariantDiffDenom W) 1))
    rw [PowerSeries.coeff_invOfUnit, PowerSeries.coeff_invOfUnit]
    split_ifs with h0
    · simp
    · simp only [inv_one, Units.val_one, neg_mul, one_mul, map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hlt
      · rw [map_mul, hden x.1]
        congr 1
        exact ih x.2 hlt
      · simp

private lemma shortWeierstrass_invariantDiff_coeff_four {R : Type*} [CommRing R] (A B : R) :
    PowerSeries.coeff 4 (invariantDiffSeries (⟨0, 0, 0, A, B⟩ : WeierstrassCurve R)) = 2 * A := by
  set W : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩
  have hW0 : formalWCoeff W 0 = 0 := formalWCoeff_zero W
  have hW1 : formalWCoeff W 1 = 0 := formalWCoeff_one W
  have hW2 : formalWCoeff W 2 = 0 := formalWCoeff_two W
  have hW3 : formalWCoeff W 3 = 1 := formalWCoeff_three W
  have hW4 : formalWCoeff W 4 = 0 := by
    rw [formalWCoeff_add_four W 0]
    simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3]
  have hd : ∀ k ≤ 4, PowerSeries.coeff k (invariantDiffDenom W) =
      if k = 0 then 1 else if k = 4 then -(2 * A) else 0 := by
    intro k hk
    interval_cases k
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, invariantDiffDenom_constantCoeff]; rfl
    · rw [coeff_succ_invariantDiffDenom W 0]; simp [W, Finset.sum_range_succ, hW0, hW1]
    · rw [coeff_succ_invariantDiffDenom W 1]; simp [W, Finset.sum_range_succ, hW0, hW1, hW2]
    · rw [coeff_succ_invariantDiffDenom W 2]; simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3]
    · rw [coeff_succ_invariantDiffDenom W 3]
      simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3, hW4]
  have hc0 : PowerSeries.coeff 0 (invariantDiffSeries W) = 1 := invariantDiffSeries_coeff_zero W
  have hstep : ∀ k, 1 ≤ k → k ≤ 4 →
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff i (invariantDiffDenom W) *
        PowerSeries.coeff (k - i) (invariantDiffSeries W) = 0 := by
    intro k hk1 _
    have h := congr_arg (PowerSeries.coeff k) (invariantDiffDenom_mul_series W)
    rw [coeff_mul_eq_sum_range, PowerSeries.coeff_one, if_neg (by omega)] at h
    exact h
  have hc1 : PowerSeries.coeff 1 (invariantDiffSeries W) = 0 := by
    have h := hstep 1 (by omega) (by omega)
    simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hc0] at h; exact h
  have hc2 : PowerSeries.coeff 2 (invariantDiffSeries W) = 0 := by
    have h := hstep 2 (by omega) (by omega)
    simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hc0, hc1] at h
    exact h
  have hc3 : PowerSeries.coeff 3 (invariantDiffSeries W) = 0 := by
    have h := hstep 3 (by omega) (by omega)
    simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hd 2 (by omega),
      hd 3 (by omega), hc0, hc1, hc2] at h
    exact h
  have h4 := hstep 4 (by omega) (by omega)
  simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hd 2 (by omega),
    hd 3 (by omega), hd 4 (by omega), hc0, hc1, hc2, hc3] at h4
  linear_combination h4

private lemma shortWeierstrass_invariantDiff_coeff_six {R : Type*} [CommRing R] (A B : R) :
    PowerSeries.coeff 6 (invariantDiffSeries (⟨0, 0, 0, A, B⟩ : WeierstrassCurve R)) = 3 * B := by
  set W : WeierstrassCurve R := ⟨0, 0, 0, A, B⟩
  have hW0 : formalWCoeff W 0 = 0 := formalWCoeff_zero W
  have hW1 : formalWCoeff W 1 = 0 := formalWCoeff_one W
  have hW2 : formalWCoeff W 2 = 0 := formalWCoeff_two W
  have hW3 : formalWCoeff W 3 = 1 := formalWCoeff_three W
  have hW4 : formalWCoeff W 4 = 0 := by
    rw [formalWCoeff_add_four W 0]; simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3]
  have hW5 : formalWCoeff W 5 = 0 := by
    rw [formalWCoeff_add_four W 1]; simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3, hW4]
  have hd : ∀ k ≤ 6, PowerSeries.coeff k (invariantDiffDenom W) =
      if k = 0 then 1 else if k = 4 then -(2 * A) else if k = 6 then -(3 * B) else 0 := by
    intro k hk
    interval_cases k
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, invariantDiffDenom_constantCoeff]; rfl
    · rw [coeff_succ_invariantDiffDenom W 0]; simp [W, Finset.sum_range_succ, hW0, hW1]
    · rw [coeff_succ_invariantDiffDenom W 1]; simp [W, Finset.sum_range_succ, hW0, hW1, hW2]
    · rw [coeff_succ_invariantDiffDenom W 2]; simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3]
    · rw [coeff_succ_invariantDiffDenom W 3]
      simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3, hW4]
    · rw [coeff_succ_invariantDiffDenom W 4]
      simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3, hW4, hW5]
    · rw [coeff_succ_invariantDiffDenom W 5]
      simp [W, Finset.sum_range_succ, hW0, hW1, hW2, hW3, hW4, hW5]
  have hc0 : PowerSeries.coeff 0 (invariantDiffSeries W) = 1 := invariantDiffSeries_coeff_zero W
  have hstep : ∀ k, 1 ≤ k →
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff i (invariantDiffDenom W) *
        PowerSeries.coeff (k - i) (invariantDiffSeries W) = 0 := by
    intro k hk1
    have h := congr_arg (PowerSeries.coeff k) (invariantDiffDenom_mul_series W)
    rw [coeff_mul_eq_sum_range, PowerSeries.coeff_one, if_neg (by omega)] at h
    exact h
  have hc1 : PowerSeries.coeff 1 (invariantDiffSeries W) = 0 := by
    have h := hstep 1 (by omega)
    simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hc0] at h; exact h
  have hc2 : PowerSeries.coeff 2 (invariantDiffSeries W) = 0 := by
    have h := hstep 2 (by omega)
    simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hd 2 (by omega), hc0, hc1] at h
    exact h
  have hc3 : PowerSeries.coeff 3 (invariantDiffSeries W) = 0 := by
    have h := hstep 3 (by omega)
    simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hd 2 (by omega),
      hd 3 (by omega), hc0, hc1, hc2] at h; exact h
  have hc4 : PowerSeries.coeff 4 (invariantDiffSeries W) = 2 * A :=
    shortWeierstrass_invariantDiff_coeff_four A B
  have hc5 : PowerSeries.coeff 5 (invariantDiffSeries W) = 0 := by
    have h := hstep 5 (by omega)
    simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hd 2 (by omega),
      hd 3 (by omega), hd 4 (by omega), hd 5 (by omega), hc0, hc1, hc2, hc3, hc4] at h
    exact h
  have h6 := hstep 6 (by omega)
  simp [Finset.sum_range_succ, hd 0 (by omega), hd 1 (by omega), hd 2 (by omega),
    hd 3 (by omega), hd 4 (by omega), hd 5 (by omega), hd 6 (by omega),
    hc0, hc1, hc2, hc3, hc4, hc5] at h6
  linear_combination h6

end FormalGroup

/-! ## Section 3: Newton Polygon Two-Segment Criterion -/

private lemma newton_polygon_two_segment_criterion (p e e₁ : ℕ) (hp : Nat.Prime p)
    (he : 0 < e) (he₁ : 0 < e₁) :
    ((((e₁ : ℚ) - (e : ℚ)) / ((p : ℚ) - 1) < (0 - (e₁ : ℚ)) / (((p : ℚ) ^ 2) - (p : ℚ))) ↔
      e₁ * (p + 1) < e * p) ∧
    (e₁ * (p + 1) < e * p → 1 ≤ e₁ ∧ e₁ < e ∧ 2 ≤ e) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp2_pos : (0 : ℚ) < (p : ℚ) ^ 2 - (p : ℚ) := by
    have : (p : ℚ) ^ 2 - (p : ℚ) = (p : ℚ) * ((p : ℚ) - 1) := by ring
    rw [this]; exact mul_pos hp_pos hp1_pos
  constructor
  · rw [div_lt_div_iff₀ hp1_pos hp2_pos]
    constructor
    · intro h
      have h' : ((e₁ * (p + 1) : ℕ) : ℚ) < ((e * p : ℕ) : ℚ) := by
        push_cast
        have hfac : ((e₁ : ℚ) * ((p : ℚ) + 1) - (e : ℚ) * (p : ℚ)) * ((p : ℚ) - 1) < 0 := by
          nlinarith
        nlinarith
      exact_mod_cast h'
    · intro h
      have hq : (e₁ : ℚ) * ((p : ℚ) + 1) < (e : ℚ) * (p : ℚ) := by exact_mod_cast h
      have hfac : ((e₁ : ℚ) * ((p : ℚ) + 1) - (e : ℚ) * (p : ℚ)) * ((p : ℚ) - 1) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) hp1_pos
      nlinarith
  · intro h
    have hlt : e₁ < e := by nlinarith
    exact ⟨he₁, hlt, by omega⟩

/-! ## Section 4: Complete Classification and Realizability for Primes p >= 5 -/

section PrimeGeFive

private lemma shortWeierstrass_of_char_ne_2_3 {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve K) :
    ∃ (C : WeierstrassCurve.VariableChange K) (A B : K),
      C.u = 1 ∧
      C • W = ⟨0, 0, 0, A, B⟩ ∧
      C.s = -W.a₁ / 2 ∧
      C.r = -(W.a₂ + W.a₁ ^ 2 / 4) / 3 ∧
      C.t = -(W.a₃ + C.r * W.a₁) / 2 := by
  let s : K := -W.a₁ / 2
  let r : K := -(W.a₂ + W.a₁ ^ 2 / 4) / 3
  let t : K := -(W.a₃ + r * W.a₁) / 2
  let C : WeierstrassCurve.VariableChange K := ⟨1, r, s, t⟩
  refine ⟨C, (C • W).a₄, (C • W).a₆, rfl, ?_, rfl, rfl, rfl⟩
  ext
  · simp [C, s, WeierstrassCurve.variableChange_a₁]; ring
  · simp [C, r, s, WeierstrassCurve.variableChange_a₂]; ring
  · simp [C, t, WeierstrassCurve.variableChange_a₃]; ring
  · rfl
  · rfl

private lemma shortWeierstrass_isom_scaling {K : Type*} [Field K] [CharZero K]
    {A₁ B₁ A₂ B₂ : K} {C : WeierstrassCurve.VariableChange K}
    (h : (⟨0, 0, 0, A₂, B₂⟩ : WeierstrassCurve K) = C • ⟨0, 0, 0, A₁, B₁⟩) :
    C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧
      A₂ = (C.u⁻¹ : K) ^ 4 * A₁ ∧ B₂ = (C.u⁻¹ : K) ^ 6 * B₁ := by
  have ha1 := congr_arg WeierstrassCurve.a₁ h
  have ha2 := congr_arg WeierstrassCurve.a₂ h
  have ha3 := congr_arg WeierstrassCurve.a₃ h
  have ha4 := congr_arg WeierstrassCurve.a₄ h
  have ha6 := congr_arg WeierstrassCurve.a₆ h
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆] at ha1 ha2 ha3 ha4 ha6
  have hu : (↑C.u⁻¹ : K) ≠ 0 := C.u⁻¹.ne_zero
  have hs : C.s = 0 := by
    have : 2 * C.s = 0 := by
      have := mul_eq_zero.mp ha1.symm
      rcases this with h0 | h0
      · exact absurd h0 hu
      · linear_combination h0
    linear_combination this / 2
  have hr : C.r = 0 := by
    rw [hs] at ha2
    have : 3 * C.r = 0 := by
      have := mul_eq_zero.mp ha2.symm
      rcases this with h0 | h0
      · exact absurd (eq_zero_of_pow_eq_zero h0) hu
      · linear_combination h0
    linear_combination this / 3
  have ht : C.t = 0 := by
    have : 2 * C.t = 0 := by
      have := mul_eq_zero.mp ha3.symm
      rcases this with h0 | h0
      · exact absurd (eq_zero_of_pow_eq_zero h0) hu
      · linear_combination h0
    linear_combination this / 2
  rw [hr, hs, ht] at ha4
  rw [hr, ht] at ha6
  rw [Units.val_inv_eq_inv_val] at ha4 ha6
  refine ⟨hr, hs, ht, ?_, ?_⟩
  · linear_combination ha4
  · linear_combination ha6

private lemma baseChange_isElliptic {R S : Type*} [Field R] [Field S] [Algebra R S]
    (W₀ : WeierstrassCurve R) [W₀.IsElliptic] : (W₀.baseChange S).IsElliptic := by
  refine (WeierstrassCurve.isElliptic_iff _).mpr ?_
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  exact ((map_ne_zero (algebraMap R S)).mpr ((WeierstrassCurve.isElliptic_iff _).mp inferInstance).ne_zero).isUnit

private lemma baseChange_j {R S : Type*} [Field R] [Field S] [Algebra R S]
    (W₀ : WeierstrassCurve R) [W₀.IsElliptic] [(W₀.baseChange S).IsElliptic] :
    (W₀.baseChange S).j = algebraMap R S W₀.j :=
  WeierstrassCurve.map_j W₀ (algebraMap R S)

private lemma real_le_one_of_pow_le_one {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 0 < n)
    (h : x ^ n ≤ 1) : x ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  have : (1 : ℝ) < x ^ n := one_lt_pow₀ hgt hn.ne'
  linarith

private lemma goodModel_j_norm_le_one {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {W₀ : WeierstrassCurve ℚ} [W₀.IsElliptic] {W : WeierstrassCurve K}
    (hgood : IsGoodModel W₀ W) :
    ‖(W₀.j : K)‖ ≤ 1 ∧ ‖((W₀.j - 1728 : ℚ) : K)‖ ≤ 1 := by
  rcases hgood with ⟨⟨C, hCW⟩, hInt, hΔ⟩
  haveI : (W₀.baseChange K).IsElliptic := baseChange_isElliptic W₀
  haveI : W.IsElliptic := by subst hCW; infer_instance
  have hj_eq : W.j = (W₀.j : K) := by
    subst hCW
    rw [WeierstrassCurve.variableChange_j, baseChange_j]
    simp
  have hΔ_ne : W.Δ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hΔ; norm_num at hΔ
  have hc4_le : ‖W.c₄‖ ≤ 1 := by
    rcases hInt with ⟨ha1, ha2, ha3, ha4, ha6⟩
    have mul1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy => by
      rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
    have add1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx hy =>
      (norm_K_nonarch _ _).trans (max_le hx hy)
    have sub1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy =>
      (norm_K_sub_le _ _).trans (max_le hx hy)
    have hb2 : ‖W.b₂‖ ≤ 1 := by
      rw [WeierstrassCurve.b₂]
      exact add1 (by rw [sq]; exact mul1 ha1 ha1) (mul1 (norm_K_natCast_le_one 4) ha2)
    have hb4 : ‖W.b₄‖ ≤ 1 := by
      rw [WeierstrassCurve.b₄]
      exact add1 (mul1 (norm_K_natCast_le_one 2) ha4) (mul1 ha1 ha3)
    rw [WeierstrassCurve.c₄]
    exact sub1 (by rw [sq]; exact mul1 hb2 hb2) (mul1 (norm_K_natCast_le_one 24) hb4)
  have hj_formula : W.j * W.Δ = W.c₄ ^ 3 := by
    rw [WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ']
    have : ((W.Δ'⁻¹ : Kˣ) : K) * (W.Δ' : K) = 1 := Units.inv_mul W.Δ'
    linear_combination W.c₄ ^ 3 * this
  have hj1728_formula : (W.j - 1728) * W.Δ = W.c₆ ^ 2 := by
    have hrel := W.c_relation
    linear_combination hj_formula - hrel
  have hc6_le : ‖W.c₆‖ ≤ 1 := by
    rcases hInt with ⟨ha1, ha2, ha3, ha4, ha6⟩
    have mul1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy => by
      rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
    have add1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx hy =>
      (norm_K_nonarch _ _).trans (max_le hx hy)
    have sub1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy =>
      (norm_K_sub_le _ _).trans (max_le hx hy)
    have hb2 : ‖W.b₂‖ ≤ 1 := by
      rw [WeierstrassCurve.b₂]
      exact add1 (by rw [sq]; exact mul1 ha1 ha1) (mul1 (norm_K_natCast_le_one 4) ha2)
    have hb4 : ‖W.b₄‖ ≤ 1 := by
      rw [WeierstrassCurve.b₄]
      exact add1 (mul1 (norm_K_natCast_le_one 2) ha4) (mul1 ha1 ha3)
    have hb6 : ‖W.b₆‖ ≤ 1 := by
      rw [WeierstrassCurve.b₆]
      exact add1 (by rw [sq]; exact mul1 ha3 ha3) (mul1 (norm_K_natCast_le_one 4) ha6)
    rw [WeierstrassCurve.c₆]
    exact sub1 (add1 (by rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb2)
      (mul1 (mul1 (norm_K_natCast_le_one 36) hb2) hb4))
      (mul1 (norm_K_natCast_le_one 216) hb6)
  constructor
  · rw [← hj_eq, show ‖W.j‖ = ‖W.j * W.Δ‖ by rw [norm_mul, hΔ, mul_one], hj_formula, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hc4_le
  · have hcast : ((W₀.j - 1728 : ℚ) : K) = W.j - 1728 := by rw [hj_eq]; push_cast; rfl
    rw [hcast, show ‖W.j - 1728‖ = ‖(W.j - 1728) * W.Δ‖ by rw [norm_mul, hΔ, mul_one],
      hj1728_formula, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hc6_le

private lemma exists_p_minimal_short_model {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
    (hj : padicNorm p W₀.j ≤ 1) (hj1728 : padicNorm p (W₀.j - 1728) ≤ 1) :
    ∃ (C₀ : WeierstrassCurve.VariableChange ℚ) (A B : ℚ) (d : ℕ),
      C₀ • W₀ = ⟨0, 0, 0, A, B⟩ ∧
      padicNorm p A ≤ 1 ∧ padicNorm p B ≤ 1 ∧
      padicValRat p (C₀ • W₀).Δ = (d : ℤ) ∧
      (d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 10) ∧
      (A ≠ 0 → (d : ℤ) ≤ 3 * padicValRat p A) ∧
      (B ≠ 0 → (d : ℤ) ≤ 2 * padicValRat p B) := by
  obtain ⟨C₁, A₁, B₁, _, hC₁, _, _, _⟩ := shortWeierstrass_of_char_ne_2_3 W₀
  have hΔ₁_ne : (C₁ • W₀).Δ ≠ 0 := by
    haveI : (C₁ • W₀).IsElliptic := inferInstance
    exact (WeierstrassCurve.isElliptic_iff _).mp inferInstance |>.ne_zero
  have hΔ₁_eq : (C₁ • W₀).Δ = -16 * (4 * A₁ ^ 3 + 27 * B₁ ^ 2) := by
    rw [hC₁]; simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hAB_ne : A₁ ≠ 0 ∨ B₁ ≠ 0 := by
    by_contra h; push_neg at h
    rw [h.1, h.2] at hΔ₁_eq
    exact hΔ₁_ne (by simpa using hΔ₁_eq)
  let k : ℤ :=
    if hA : A₁ = 0 then -(padicValRat p B₁ / 6)
    else if hB : B₁ = 0 then -(padicValRat p A₁ / 4)
    else -min (padicValRat p A₁ / 4) (padicValRat p B₁ / 6)
  have hp_qne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let u : ℚˣ := Units.mk0 ((p : ℚ) ^ (-k)) (zpow_ne_zero _ hp_qne)
  let C₀ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩ * C₁
  let A : ℚ := (p : ℚ) ^ (4 * k) * A₁
  let B : ℚ := (p : ℚ) ^ (6 * k) * B₁
  have hu_inv : (u⁻¹ : ℚ) = (p : ℚ) ^ k := by
    have : (u⁻¹ : ℚ) = ((p : ℚ) ^ (-k))⁻¹ := rfl
    rw [this, zpow_neg, inv_inv]
  have hC₀ : C₀ • W₀ = ⟨0, 0, 0, A, B⟩ := by
    rw [mul_smul, hC₁]
    have h4 : (u⁻¹ : ℚ) ^ 4 = (p : ℚ) ^ (4 * k) := by
      rw [hu_inv, ← zpow_natCast, ← zpow_mul]; congr 1; ring
    have h6 : (u⁻¹ : ℚ) ^ 6 = (p : ℚ) ^ (6 * k) := by
      rw [hu_inv, ← zpow_natCast, ← zpow_mul]; congr 1; ring
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, h4, h6, A, B]
  have hval_p : padicValRat p (p : ℚ) = 1 := by
    rw [padicValRat.of_nat, padicValNat.self hp.out.one_lt]; norm_num
  have hval_zpow : ∀ m : ℤ, padicValRat p ((p : ℚ) ^ m) = m := fun m => by
    rw [padicValRat.zpow, hval_p, mul_one]
  have hvA : A ≠ 0 → padicValRat p A = 4 * k + padicValRat p A₁ := by
    intro hA
    have hA1 : A₁ ≠ 0 := fun h => hA (by simp [A, h])
    rw [show A = (p : ℚ) ^ (4 * k) * A₁ from rfl,
      padicValRat.mul (zpow_ne_zero _ hp_qne) hA1, hval_zpow]
  have hvB : B ≠ 0 → padicValRat p B = 6 * k + padicValRat p B₁ := by
    intro hB
    have hB1 : B₁ ≠ 0 := fun h => hB (by simp [B, h])
    rw [show B = (p : ℚ) ^ (6 * k) * B₁ from rfl,
      padicValRat.mul (zpow_ne_zero _ hp_qne) hB1, hval_zpow]
  have hA_bounds : A ≠ 0 → 0 ≤ padicValRat p A := by
    intro hA
    have hA1 : A₁ ≠ 0 := fun h => hA (by simp [A, h])
    rw [hvA hA]
    simp only [k, dif_neg hA1]
    split_ifs with hB1 <;> omega
  have hB_bounds : B ≠ 0 → 0 ≤ padicValRat p B := by
    intro hB
    have hB1 : B₁ ≠ 0 := fun h => hB (by simp [B, h])
    rw [hvB hB]
    simp only [k]
    split_ifs with hA1 hB1 <;> omega
  have hmin : (A ≠ 0 ∧ padicValRat p A < 4) ∨ (B ≠ 0 ∧ padicValRat p B < 6) := by
    by_cases hA1 : A₁ = 0
    · right
      have hB1 : B₁ ≠ 0 := hAB_ne.resolve_left (not_not.mpr hA1)
      have hBne : B ≠ 0 := mul_ne_zero (zpow_ne_zero _ hp_qne) hB1
      refine ⟨hBne, ?_⟩
      rw [hvB hBne]
      simp only [k, dif_pos hA1]
      omega
    · have hAne : A ≠ 0 := mul_ne_zero (zpow_ne_zero _ hp_qne) hA1
      by_cases hB1 : B₁ = 0
      · left; refine ⟨hAne, ?_⟩
        rw [hvA hAne]; simp only [k, dif_neg hA1, dif_pos hB1]; omega
      · have hBne : B ≠ 0 := mul_ne_zero (zpow_ne_zero _ hp_qne) hB1
        by_cases hle : padicValRat p A₁ / 4 ≤ padicValRat p B₁ / 6
        · left; refine ⟨hAne, ?_⟩
          rw [hvA hAne]; simp only [k, dif_neg hA1, dif_neg hB1, min_eq_left hle]; omega
        · right; refine ⟨hBne, ?_⟩
          rw [hvB hBne]; simp only [k, dif_neg hA1, dif_neg hB1, min_eq_right (le_of_not_ge hle)]; omega
  have hnorm_le_one_of_val : ∀ q : ℚ, (q ≠ 0 → 0 ≤ padicValRat p q) → padicNorm p q ≤ 1 := by
    intro q hq
    by_cases h0 : q = 0
    · simp [h0]
    · rw [padicNorm.eq_zpow_of_nonzero h0]
      have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_le
      have hle : (p : ℚ) ^ (-padicValRat p q) ≤ (p : ℚ) ^ (0 : ℤ) :=
        zpow_le_zpow_right₀ hp1 (by linarith [hq h0])
      simpa using hle
  have hnormA : padicNorm p A ≤ 1 := hnorm_le_one_of_val A hA_bounds
  have hnormB : padicNorm p B ≤ 1 := hnorm_le_one_of_val B hB_bounds
  haveI : (C₀ • W₀).IsElliptic := inferInstance
  have hΔ_ne : (C₀ • W₀).Δ ≠ 0 :=
    (WeierstrassCurve.isElliptic_iff _).mp inferInstance |>.ne_zero
  have hΔ_eq : (C₀ • W₀).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    rw [hC₀]; simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hc4_eq : (C₀ • W₀).c₄ = -48 * A := by
    rw [hC₀]; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  have hc6_eq : (C₀ • W₀).c₆ = -864 * B := by
    rw [hC₀]; simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆]; ring
  have hnotdvd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hnotdvd3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hv_unit : ∀ (z : ℤ), ¬ (p : ℤ) ∣ z → padicValRat p (z : ℚ) = 0 := by
    intro z hz
    rw [padicValRat.of_int]
    have : ¬ p ∣ z.natAbs := fun h => hz (Int.natCast_dvd.mpr h)
    exact_mod_cast padicValNat.eq_zero_of_not_dvd this
  have hv48 : padicValRat p (-48 : ℚ) = 0 := by
    have : ¬ (p : ℤ) ∣ (-48 : ℤ) := by
      intro h
      have h1 : p ∣ 48 := by exact_mod_cast dvd_neg.mp h
      have h2 : p ∣ 2 ^ 4 * 3 := by simpa using h1
      rcases hp.out.dvd_mul.mp h2 with h3 | h3
      · exact hnotdvd2 (hp.out.dvd_of_dvd_pow h3)
      · exact hnotdvd3 h3
    exact_mod_cast hv_unit (-48) this
  have hv864 : padicValRat p (-864 : ℚ) = 0 := by
    have : ¬ (p : ℤ) ∣ (-864 : ℤ) := by
      intro h
      have h1 : p ∣ 864 := by exact_mod_cast dvd_neg.mp h
      have h2 : p ∣ 2 ^ 5 * 3 ^ 3 := by simpa using h1
      rcases hp.out.dvd_mul.mp h2 with h3 | h3
      · exact hnotdvd2 (hp.out.dvd_of_dvd_pow h3)
      · exact hnotdvd3 (hp.out.dvd_of_dvd_pow h3)
    exact_mod_cast hv_unit (-864) this
  have hv16 : padicValRat p (-16 : ℚ) = 0 := by
    have : ¬ (p : ℤ) ∣ (-16 : ℤ) := by
      intro h
      have h1 : p ∣ 2 ^ 4 := by exact_mod_cast dvd_neg.mp h
      exact hnotdvd2 (hp.out.dvd_of_dvd_pow h1)
    exact_mod_cast hv_unit (-16) this
  have hv4 : padicValRat p (4 : ℚ) = 0 := by
    have : ¬ (p : ℤ) ∣ (4 : ℤ) := by
      intro h
      have h1 : p ∣ 2 ^ 2 := by exact_mod_cast h
      exact hnotdvd2 (hp.out.dvd_of_dvd_pow h1)
    exact hv_unit 4 this
  have hv27 : padicValRat p (27 : ℚ) = 0 := by
    have : ¬ (p : ℤ) ∣ (27 : ℤ) := by
      intro h
      have h1 : p ∣ 3 ^ 3 := by exact_mod_cast h
      exact hnotdvd3 (hp.out.dvd_of_dvd_pow h1)
    exact hv_unit 27 this
  have hj_eq : (C₀ • W₀).j = W₀.j := WeierstrassCurve.variableChange_j W₀ C₀
  have hval_nonneg_of_norm : ∀ {q : ℚ}, q ≠ 0 → padicNorm p q ≤ 1 → 0 ≤ padicValRat p q := by
    intro q hq hnorm
    rw [padicNorm.eq_zpow_of_nonzero hq] at hnorm
    have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.out.one_lt
    have : -padicValRat p q ≤ 0 := by
      have h1 : (p : ℚ) ^ (-padicValRat p q) ≤ (p : ℚ) ^ (0 : ℤ) := by simpa using hnorm
      exact (zpow_right_strictMono₀ hp1).le_iff_le.mp h1
    omega
  have hd_le_A : A ≠ 0 → padicValRat p (C₀ • W₀).Δ ≤ 3 * padicValRat p A := by
    intro hA
    have hj_ne : W₀.j ≠ 0 := by
      rw [← hj_eq, WeierstrassCurve.j, hc4_eq]
      exact mul_ne_zero (C₀ • W₀).Δ'⁻¹.ne_zero (pow_ne_zero 3 (mul_ne_zero (by norm_num) hA))
    have hvj : 0 ≤ padicValRat p W₀.j := hval_nonneg_of_norm hj_ne hj
    have hj_mul : W₀.j * (C₀ • W₀).Δ = (-48 * A) ^ 3 := by
      rw [← hj_eq, ← hc4_eq, WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ']
      have : (((C₀ • W₀).Δ'⁻¹ : ℚˣ) : ℚ) * ((C₀ • W₀).Δ' : ℚ) = 1 := Units.inv_mul _
      linear_combination (C₀ • W₀).c₄ ^ 3 * this
    have hv := congr_arg (padicValRat p) hj_mul
    rw [padicValRat.mul hj_ne hΔ_ne, padicValRat.pow,
      padicValRat.mul (by norm_num) hA, hv48, zero_add] at hv
    omega
  have hd_le_B : B ≠ 0 → padicValRat p (C₀ • W₀).Δ ≤ 2 * padicValRat p B := by
    intro hB
    have hj1_ne : W₀.j - 1728 ≠ 0 := by
      intro h0
      have hrel := (C₀ • W₀).c_relation
      have hj_mul : W₀.j * (C₀ • W₀).Δ = (C₀ • W₀).c₄ ^ 3 := by
        rw [← hj_eq, WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ']
        have : (((C₀ • W₀).Δ'⁻¹ : ℚˣ) : ℚ) * ((C₀ • W₀).Δ' : ℚ) = 1 := Units.inv_mul _
        linear_combination (C₀ • W₀).c₄ ^ 3 * this
      have hc6_sq : (C₀ • W₀).c₆ ^ 2 = (W₀.j - 1728) * (C₀ • W₀).Δ := by linear_combination hrel - hj_mul
      rw [h0, zero_mul, hc6_eq] at hc6_sq
      have : -864 * B = 0 := eq_zero_of_pow_eq_zero hc6_sq
      exact hB (by linarith)
    have hvj1 : 0 ≤ padicValRat p (W₀.j - 1728) := hval_nonneg_of_norm hj1_ne hj1728
    have hj1_mul : (W₀.j - 1728) * (C₀ • W₀).Δ = (-864 * B) ^ 2 := by
      have hrel := (C₀ • W₀).c_relation
      have hj_mul : W₀.j * (C₀ • W₀).Δ = (C₀ • W₀).c₄ ^ 3 := by
        rw [← hj_eq, WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ']
        have : (((C₀ • W₀).Δ'⁻¹ : ℚˣ) : ℚ) * ((C₀ • W₀).Δ' : ℚ) = 1 := Units.inv_mul _
        linear_combination (C₀ • W₀).c₄ ^ 3 * this
      rw [← hc6_eq]; linear_combination hj_mul - hrel
    have hv := congr_arg (padicValRat p) hj1_mul
    rw [padicValRat.mul hj1_ne hΔ_ne, padicValRat.pow,
      padicValRat.mul (by norm_num) hB, hv864, zero_add] at hv
    omega
  have hd_ge : (A ≠ 0 ∧ padicValRat p (C₀ • W₀).Δ = 3 * padicValRat p A) ∨
      (B ≠ 0 ∧ padicValRat p (C₀ • W₀).Δ = 2 * padicValRat p B) := by
    have hsum_ne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := fun h => hΔ_ne (by rw [hΔ_eq, h, mul_zero])
    have hd_val : padicValRat p (C₀ • W₀).Δ = padicValRat p (4 * A ^ 3 + 27 * B ^ 2) := by
      rw [hΔ_eq, padicValRat.mul (by norm_num) hsum_ne, hv16, zero_add]
    by_cases hA : A = 0
    · right
      have hB : B ≠ 0 := by intro h; exact hsum_ne (by simp [hA, h])
      refine ⟨hB, ?_⟩
      rw [hd_val, hA]; simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_add]
      rw [padicValRat.mul (by norm_num) (pow_ne_zero 2 hB), hv27, zero_add, padicValRat.pow]
      norm_num
    · by_cases hB : B = 0
      · left; refine ⟨hA, ?_⟩
        rw [hd_val, hB]; simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
        rw [padicValRat.mul (by norm_num) (pow_ne_zero 3 hA), hv4, zero_add, padicValRat.pow]
        norm_num
      · have hmin_le : min (padicValRat p (4 * A ^ 3)) (padicValRat p (27 * B ^ 2)) ≤
            padicValRat p (4 * A ^ 3 + 27 * B ^ 2) := padicValRat.min_le_padicValRat_add hsum_ne
        rw [padicValRat.mul (by norm_num) (pow_ne_zero 3 hA), hv4, zero_add, padicValRat.pow,
          padicValRat.mul (by norm_num) (pow_ne_zero 2 hB), hv27, zero_add, padicValRat.pow] at hmin_le
        rw [← hd_val] at hmin_le
        push_cast at hmin_le
        have h1 := hd_le_A hA
        have h2 := hd_le_B hB
        rcases le_total (3 * padicValRat p A) (2 * padicValRat p B) with hle | hle
        · left; rw [min_eq_left hle] at hmin_le; exact ⟨hA, le_antisymm h1 hmin_le⟩
        · right; rw [min_eq_right hle] at hmin_le; exact ⟨hB, le_antisymm h2 hmin_le⟩
  have hd_nonneg : 0 ≤ padicValRat p (C₀ • W₀).Δ := by
    rcases hd_ge with ⟨hA, heq⟩ | ⟨hB, heq⟩
    · rw [heq]; linarith [hA_bounds hA]
    · rw [heq]; linarith [hB_bounds hB]
  have hd_lt : padicValRat p (C₀ • W₀).Δ < 12 := by
    rcases hmin with ⟨hA, hlt⟩ | ⟨hB, hlt⟩
    · linarith [hd_le_A hA]
    · linarith [hd_le_B hB]
  set d : ℕ := (padicValRat p (C₀ • W₀).Δ).toNat
  have hd_eq : padicValRat p (C₀ • W₀).Δ = (d : ℤ) := (Int.toNat_of_nonneg hd_nonneg).symm
  have hd_cases : d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by
    rcases hd_ge with ⟨hA, heq⟩ | ⟨hB, heq⟩
    · omega
    · omega
  exact ⟨C₀, A, B, d, hC₀, hnormA, hnormB, hd_eq, hd_cases,
    fun hA => hd_eq ▸ hd_le_A hA, fun hB => hd_eq ▸ hd_le_B hB⟩

private lemma exists_root_X_pow_sub_p (p : ℕ) [hp : Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    ∃ π : PadicAlgCl p, π ^ m = (p : PadicAlgCl p) ∧
      ‖π‖ ^ m = (p : ℝ)⁻¹ ∧
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({π} : Set (PadicAlgCl p))) ≤ m ∧
      FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({π} : Set (PadicAlgCl p))) := by
  let f : Polynomial (PadicAlgCl p) := Polynomial.X ^ m - Polynomial.C (p : PadicAlgCl p)
  have hdeg : f.degree ≠ 0 := by
    have : f.natDegree = m := by
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_root f hdeg
  have hπ_pow : π ^ m = (p : PadicAlgCl p) := by
    simp only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hπ
    exact hπ
  have hπ_norm : ‖π‖ ^ m = (p : ℝ)⁻¹ := by
    rw [← norm_pow, hπ_pow]
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends, Padic.norm_p]
  let g : Polynomial ℚ_[p] := Polynomial.X ^ m - Polynomial.C (p : ℚ_[p])
  have hg_ne : g ≠ 0 := by
    intro h0
    have := congr_arg (fun q => Polynomial.coeff q m) h0
    simp [g, hm.ne'] at this
  have hroot : Polynomial.aeval π g = 0 := by
    simp [g, hπ_pow]
  have hint : IsIntegral ℚ_[p] π := (Algebra.IsAlgebraic.isAlgebraic π).isIntegral
  haveI : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({π} : Set (PadicAlgCl p))) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hfin : Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({π} : Set (PadicAlgCl p))) ≤ m := by
    rw [IntermediateField.adjoin.finrank hint]
    have hdvd : minpoly ℚ_[p] π ∣ g := minpoly.dvd ℚ_[p] π hroot
    have hle := Polynomial.natDegree_le_of_dvd hdvd hg_ne
    have hdeg_g : g.natDegree = m := by
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    omega
  exact ⟨π, hπ_pow, hπ_norm, hfin, inferInstance⟩

private lemma classification_p_ge_5_ramification (p : ℕ) [hp : Fact p.Prime]
    (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (hmin : IsMinimalGoodExtension p K W₀)
    (C₀ : WeierstrassCurve.VariableChange ℚ) (A B : ℚ) (d : ℕ)
    (hC₀ : C₀ • W₀ = ⟨0, 0, 0, A, B⟩)
    (hd_val : padicValRat p (C₀ • W₀).Δ = (d : ℤ))
    (hd_le_A : A ≠ 0 → (d : ℤ) ≤ 3 * padicValRat p A)
    (hd_le_B : B ≠ 0 → (d : ℤ) ≤ 2 * padicValRat p B) :
    ramificationIndex K = 12 / Nat.gcd 12 d := by
  obtain ⟨W_ex, hW_ex⟩ := hmin.1
  set g := Nat.gcd 12 d
  set m := 12 / g
  set k := d / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d (by norm_num)
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 12 d)) hg_pos
  have hmg : m * g = 12 := Nat.div_mul_cancel (Nat.gcd_dvd_left 12 d)
  have hkg : k * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right 12 d)
  have hcop : Nat.Coprime m k := Nat.coprime_div_gcd_div_gcd hg_pos
  haveI : (C₀ • W₀).IsElliptic := inferInstance
  have hΔ₀_ne : (C₀ • W₀).Δ ≠ 0 :=
    (WeierstrassCurve.isElliptic_iff _).mp inferInstance |>.ne_zero
  have hm_dvd_e : m ∣ ramificationIndex K := by
    rcases hW_ex with ⟨⟨CK, hCK⟩, _, hΔK⟩
    let C0K : WeierstrassCurve.VariableChange K :=
      ⟨Units.map (algebraMap ℚ K).toMonoidHom C₀.u,
        algebraMap ℚ K C₀.r, algebraMap ℚ K C₀.s, algebraMap ℚ K C₀.t⟩
    have hmap_smul : (C₀ • W₀).baseChange K = C0K • (W₀.baseChange K) := by
      ext <;> simp [C0K, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
    let Ctot := CK * C0K⁻¹
    have hW_eq : W_ex = Ctot • ((C₀ • W₀).baseChange K) := by
      rw [hCK, hmap_smul, mul_smul, inv_smul_smul]
    have hΔ_rel : W_ex.Δ = (Ctot.u⁻¹ : K) ^ 12 * ((C₀ • W₀).Δ : K) := by
      rw [hW_eq, WeierstrassCurve.variableChange_Δ]
      simp [WeierstrassCurve.baseChange]
    have hu_pow : ‖(Ctot.u : K)‖ ^ 12 = (p : ℝ) ^ (-(d : ℤ)) := by
      have h1 : ‖W_ex.Δ‖ = ‖(Ctot.u⁻¹ : K)‖ ^ 12 * ‖((C₀ • W₀).Δ : K)‖ := by
        rw [hΔ_rel, norm_mul, norm_pow]
      rw [hΔK, norm_K_ratCast_eq_zpow hΔ₀_ne, hd_val] at h1
      have hinv : ‖(Ctot.u⁻¹ : K)‖ = ‖(Ctot.u : K)‖⁻¹ := norm_inv _
      rw [hinv, inv_pow] at h1
      have hpos : ‖(Ctot.u : K)‖ ^ 12 ≠ 0 := pow_ne_zero 12 (norm_ne_zero_iff.mpr Ctot.u.ne_zero)
      field_simp at h1
      linarith
    have hu_pow_m : ‖(Ctot.u : K)‖ ^ m = (p : ℝ) ^ (-(k : ℤ)) := by
      apply pow_eq_pow_of_nonneg (pow_nonneg (norm_nonneg _) m)
        (zpow_nonneg (prime_pos (p := p)).le _) hg_pos
      rw [← pow_mul, hmg, hu_pow, ← zpow_natCast, ← zpow_mul]
      congr 1; push_cast [← hkg]; ring
    exact coprime_dvd_ramificationIndex_of_norm_pow Ctot.u.ne_zero hm_pos
      (by simpa using hcop) hu_pow_m
  have he_le_m : ramificationIndex K ≤ m := by
    obtain ⟨π, hπ_pow, hπ_norm, hL_fin, hL_fd⟩ := exists_root_X_pow_sub_p p hm_pos
    let L : IntermediateField ℚ_[p] (PadicAlgCl p) :=
      IntermediateField.adjoin ℚ_[p] ({π} : Set (PadicAlgCl p))
    haveI : FiniteDimensional ℚ_[p] L := hL_fd
    let πL : L := ⟨π, IntermediateField.mem_adjoin_simple_self ℚ_[p] π⟩
    have hπL_ne : πL ≠ 0 := by
      intro h0
      have : π = 0 := congr_arg Subtype.val h0
      rw [this, norm_zero, zero_pow hm_pos.ne'] at hπ_norm
      exact (inv_pos.mpr (prime_pos (p := p))).ne hπ_norm
    have hπL_norm : ‖πL‖ ^ m = (p : ℝ)⁻¹ := hπ_norm
    let uL : Lˣ := Units.mk0 (πL ^ k) (pow_ne_zero k hπL_ne)
    let C0L : WeierstrassCurve.VariableChange L :=
      ⟨Units.map (algebraMap ℚ L).toMonoidHom C₀.u,
        algebraMap ℚ L C₀.r, algebraMap ℚ L C₀.s, algebraMap ℚ L C₀.t⟩
    let CL : WeierstrassCurve.VariableChange L := ⟨uL, 0, 0, 0⟩ * C0L
    let WL : WeierstrassCurve L := CL • (W₀.baseChange L)
    have hWL_eq : WL = ⟨0, 0, 0, (uL⁻¹ : L) ^ 4 * (A : L), (uL⁻¹ : L) ^ 6 * (B : L)⟩ := by
      have hmap : (C₀ • W₀).baseChange L = C0L • (W₀.baseChange L) := by
        ext <;> simp [C0L, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
      change (⟨uL, 0, 0, 0⟩ * C0L) • (W₀.baseChange L) = _
      rw [mul_smul, ← hmap, hC₀]
      ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
    have huL_pow12 : ‖(uL : L)‖ ^ 12 = (p : ℝ) ^ (-(d : ℤ)) := by
      change ‖πL ^ k‖ ^ 12 = _
      rw [norm_pow, ← pow_mul, show k * 12 = m * d by
        have : k * (m * g) = m * (k * g) := by ring
        rw [hmg, hkg] at this; exact this, pow_mul, hπL_norm, inv_pow, ← zpow_natCast, zpow_neg]
    have hWL_good : IsGoodModel W₀ WL := by
      refine ⟨⟨CL, rfl⟩, ?_, ?_⟩
      · rw [hWL_eq]
        refine ⟨by simp, by simp, by simp, ?_, ?_⟩
        · by_cases hA : A = 0
          · simp [hA]
          · rw [norm_mul, norm_pow, norm_inv]
            apply real_le_one_of_pow_le_one (by positivity) (by norm_num : 0 < 3)
            rw [mul_pow, ← pow_mul, inv_pow,
              show 4 * 3 = 12 by norm_num, huL_pow12, norm_K_ratCast_eq_zpow hA,
              ← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_neg,
              ← zpow_add₀ (prime_pos (p := p)).ne', ← zpow_zero (p : ℝ), zpow_prime_le_iff]
            have := hd_le_A hA
            push_cast; linarith
        · by_cases hB : B = 0
          · simp [hB]
          · rw [norm_mul, norm_pow, norm_inv]
            apply real_le_one_of_pow_le_one (by positivity) (by norm_num : 0 < 2)
            rw [mul_pow, ← pow_mul, inv_pow,
              show 6 * 2 = 12 by norm_num, huL_pow12, norm_K_ratCast_eq_zpow hB,
              ← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_neg,
              ← zpow_add₀ (prime_pos (p := p)).ne', ← zpow_zero (p : ℝ), zpow_prime_le_iff]
            have := hd_le_B hB
            push_cast; linarith
      · have hmap : (C₀ • W₀).baseChange L = C0L • (W₀.baseChange L) := by
          ext <;> simp [C0L, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
        have hWL' : WL = (⟨uL, 0, 0, 0⟩ : WeierstrassCurve.VariableChange L) • ((C₀ • W₀).baseChange L) := by
          change (⟨uL, 0, 0, 0⟩ * C0L) • (W₀.baseChange L) = _
          rw [mul_smul, hmap]
        rw [hWL', WeierstrassCurve.variableChange_Δ, WeierstrassCurve.baseChange,
          WeierstrassCurve.map_Δ, norm_mul, norm_pow, Units.val_inv_eq_inv_val,
          norm_inv, inv_pow]
        dsimp only
        rw [huL_pow12, norm_K_algebraMap_rat]
        rw [show (padicNorm p (C₀ • W₀).Δ : ℝ) = (p : ℝ) ^ (-(d : ℤ)) by
          rw [← norm_K_ratCast (K := L), norm_K_ratCast_eq_zpow hΔ₀_ne, hd_val]]
        rw [inv_mul_cancel₀ (zpow_ne_zero _ (prime_pos (p := p)).ne')]
    have hK_le_L : Module.finrank ℚ_[p] K ≤ Module.finrank ℚ_[p] L :=
      hmin.2 L ⟨WL, hWL_good⟩
    exact (ramificationIndex_le_finrank K).trans (hK_le_L.trans hL_fin)
  exact le_antisymm he_le_m (Nat.le_of_dvd (ramificationIndex_pos K) hm_dvd_e)

private lemma classification_p_ge_5_arith {p d e e₁ : ℕ} {v : ℤ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hd_cases : d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 9 ∨ d = 10)
    (he_eq : e = 12 / Nat.gcd 12 d)
    (he1_pos : 0 < e₁) (he1_lt : e₁ < e)
    (hrel : 12 * (e₁ : ℤ) = 12 * (e : ℤ) * v - ((p - 1 : ℕ) : ℤ) * (e : ℤ) * (d : ℤ)) :
    ((e = 3 ∧ e₁ = 1 ∧ p % 3 = 2) ∨
     (e = 3 ∧ e₁ = 2 ∧ p % 3 = 2) ∨
     (e = 4 ∧ e₁ = 2 ∧ p % 4 = 3) ∨
     (e = 6 ∧ e₁ = 2 ∧ p % 3 = 2) ∨
     (e = 6 ∧ e₁ = 4 ∧ p % 3 = 2)) ∧
    (e₁ = 1 ∨ e₁ = 2 ∨ e₁ = 4) ∧
    (2 ∣ e → 2 ∣ e₁) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.odd_of_ne_two (by omega) with ⟨q, hq⟩; omega
  have hp_not3 : p % 3 ≠ 0 := by
    intro h0
    have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd3 with h | h <;> omega
  have hfive : (e = 3 ∧ e₁ = 1 ∧ p % 3 = 2) ∨
      (e = 3 ∧ e₁ = 2 ∧ p % 3 = 2) ∨
      (e = 4 ∧ e₁ = 2 ∧ p % 4 = 3) ∨
      (e = 6 ∧ e₁ = 2 ∧ p % 3 = 2) ∨
      (e = 6 ∧ e₁ = 4 ∧ p % 3 = 2) := by
    rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he1 : e = 1 := by norm_num at he_eq; exact he_eq
      omega
    · have he6 : e = 6 := by norm_num at he_eq; exact he_eq
      rw [he6] at hrel he1_lt
      have : e₁ = 2 ∧ p % 3 = 2 := by omega
      right; right; right; left; exact ⟨he6, this.1, this.2⟩
    · have he4 : e = 4 := by norm_num at he_eq; exact he_eq
      rw [he4] at hrel he1_lt
      have : e₁ = 2 ∧ p % 4 = 3 := by omega
      right; right; left; exact ⟨he4, this.1, this.2⟩
    · have he3 : e = 3 := by norm_num at he_eq; exact he_eq
      rw [he3] at hrel he1_lt
      have : e₁ = 2 ∧ p % 3 = 2 := by omega
      right; left; exact ⟨he3, this.1, this.2⟩
    · have he2 : e = 2 := by norm_num at he_eq; exact he_eq
      rw [he2] at hrel he1_lt
      omega
    · have he3 : e = 3 := by norm_num at he_eq; exact he_eq
      rw [he3] at hrel he1_lt
      have : e₁ = 1 ∧ p % 3 = 2 := by omega
      left; exact ⟨he3, this.1, this.2⟩
    · have he4 : e = 4 := by norm_num at he_eq; exact he_eq
      rw [he4] at hrel he1_lt
      have : e₁ = 2 ∧ p % 4 = 3 := by omega
      right; right; left; exact ⟨he4, this.1, this.2⟩
    · have he6 : e = 6 := by norm_num at he_eq; exact he_eq
      rw [he6] at hrel he1_lt
      have : e₁ = 4 ∧ p % 3 = 2 := by omega
      right; right; right; right; exact ⟨he6, this.1, this.2⟩
  refine ⟨hfive, ?_, ?_⟩
  · rcases hfive with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> tauto
  · intro h2e
    rcases hfive with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
    · rw [h] at h2e; omega
    · rw [h] at h2e; omega
    · exact dvd_refl 2
    · exact dvd_refl 2
    · exact ⟨2, by norm_num⟩

private lemma classification_p_ge_5 (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (hmin : IsMinimalGoodExtension p K W₀) :
    let e := ramificationIndex K
    (e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 6) ∧
    (∀ (W : WeierstrassCurve K) (e₁ : ℕ),
      IsGoodModel W₀ W → IsTwoSegmentModel K W e₁ →
      ((e = 3 ∧ e₁ = 1 ∧ p % 3 = 2) ∨
       (e = 3 ∧ e₁ = 2 ∧ p % 3 = 2) ∨
       (e = 4 ∧ e₁ = 2 ∧ p % 4 = 3) ∨
       (e = 6 ∧ e₁ = 2 ∧ p % 3 = 2) ∨
       (e = 6 ∧ e₁ = 4 ∧ p % 3 = 2)) ∧
      (e₁ = 1 ∨ e₁ = 2 ∨ e₁ = 4) ∧
      (2 ∣ e → 2 ∣ e₁)) := by
  obtain ⟨W_ex, hW_ex⟩ := hmin.1
  have ⟨hj_K, hj1728_K⟩ := goodModel_j_norm_le_one hW_ex
  rw [norm_K_ratCast] at hj_K hj1728_K
  have hj_rat : padicNorm p W₀.j ≤ 1 := by exact_mod_cast hj_K
  have hj1728_rat : padicNorm p (W₀.j - 1728) ≤ 1 := by exact_mod_cast hj1728_K
  obtain ⟨C₀, A, B, d, hC₀, _, _, hd_val, hd_cases, hd_le_A, hd_le_B⟩ :=
    exists_p_minimal_short_model hp5 W₀ hj_rat hj1728_rat
  set g := Nat.gcd 12 d
  set m := 12 / g
  haveI : (C₀ • W₀).IsElliptic := inferInstance
  have hΔ₀_ne : (C₀ • W₀).Δ ≠ 0 :=
    (WeierstrassCurve.isElliptic_iff _).mp inferInstance |>.ne_zero
  have he_eq_m : ramificationIndex K = m :=
    classification_p_ge_5_ramification p W₀ K hmin C₀ A B d hC₀ hd_val hd_le_A hd_le_B
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6 := by
    rcases hd_cases with hd | hd | hd | hd | hd | hd | hd | hd <;> simp [m, g, hd]
  refine ⟨he_eq_m ▸ hm_cases, ?_⟩
  -- Step 3: Two-segment classification
  intro W e₁ hW_good h2seg
  rcases h2seg with ⟨hval_e1, he1_pos, h2seg_lt⟩
  have he1_lt_e : e₁ < ramificationIndex K := by
    have : 2 ≤ p := hp.out.two_le
    nlinarith
  -- Transform W to short Weierstrass form over A
  obtain ⟨Cs, As, Bs, hCs_u, hWs_eq, hCs_s, hCs_r, hCs_t⟩ := shortWeierstrass_of_char_ne_2_3 W
  have hnotdvd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hnotdvd3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hnorm2 : ‖(2 : K)‖ = 1 := by simpa using norm_K_natCast_eq_one (K := K) hnotdvd2
  have hnorm3 : ‖(3 : K)‖ = 1 := by simpa using norm_K_natCast_eq_one (K := K) hnotdvd3
  have hnorm4 : ‖(4 : K)‖ = 1 := by
    rw [show (4 : K) = 2 * 2 by ring, norm_mul, hnorm2, mul_one]
  have hCs_norms : ‖(Cs.u : K)‖ = 1 ∧ ‖Cs.r‖ ≤ 1 ∧ ‖Cs.s‖ ≤ 1 ∧ ‖Cs.t‖ ≤ 1 := by
    rcases hW_good.2.1 with ⟨ha1, ha2, ha3, _, _⟩
    have hsu : ‖(Cs.u : K)‖ = 1 := by rw [hCs_u]; simp
    have hss : ‖Cs.s‖ ≤ 1 := by rw [hCs_s, norm_div, norm_neg, hnorm2, div_one]; exact ha1
    have hsr : ‖Cs.r‖ ≤ 1 := by
      rw [hCs_r, norm_div, norm_neg, hnorm3, div_one]
      exact (norm_K_nonarch _ _).trans (max_le ha2 (by
        rw [norm_div, norm_pow, hnorm4, div_one]; exact pow_le_one₀ (norm_nonneg _) ha1))
    have hst : ‖Cs.t‖ ≤ 1 := by
      rw [hCs_t, norm_div, norm_neg, hnorm2, div_one]
      exact (norm_K_nonarch _ _).trans (max_le ha3 (by
        rw [norm_mul]; exact mul_le_one₀ hsr (norm_nonneg _) ha1))
    exact ⟨hsu, hsr, hss, hst⟩
  set Ws := Cs • W
  have hWs_int : IsIntegralModel Ws :=
    variableChange_isIntegral hW_good.2.1 hCs_norms.1 hCs_norms.2.1 hCs_norms.2.2.1 hCs_norms.2.2.2
  -- Val of coeff p (mulSeries Ws p) equals e₁
  have hval_Ws : normVal K (PowerSeries.coeff p (mulSeries Ws p)) = (e₁ : ℤ) := by
    have hdiff := mulSeries_coeff_p_variableChange hW_good.2.1
      hCs_norms.1 hCs_norms.2.1 hCs_norms.2.2.1 hCs_norms.2.2.2
    rw [hCs_u, Units.val_one, inv_one, one_pow, one_mul] at hdiff
    exact normVal_eq_of_norm_sub_le_p hval_e1 (by exact_mod_cast he1_lt_e) hdiff
  -- Val of coeff (p - 1) (invariantDiffSeries Ws) equals e₁
  have hval_c : normVal K (PowerSeries.coeff (p - 1) (invariantDiffSeries Ws)) = (e₁ : ℤ) := by
    have hdiff := mulSeries_coeff_p_sub_invariantDiff (by omega : 3 ≤ p) hWs_int
    have hdiff' : ‖PowerSeries.coeff (p - 1) (invariantDiffSeries Ws) -
        PowerSeries.coeff p (mulSeries Ws p)‖ ≤ ‖(p : K)‖ ^ 2 := by
      rwa [norm_sub_rev]
    exact norm_eq_of_norm_sub_le_p_sq hval_Ws (by exact_mod_cast he1_lt_e) hdiff'
  -- Express Ws as pure scaling of (C₀ • W₀).baseChange K
  rcases hW_good with ⟨⟨CK, hCK⟩, _, hΔW⟩
  let C0K : WeierstrassCurve.VariableChange K :=
    ⟨Units.map (algebraMap ℚ K).toMonoidHom C₀.u,
      algebraMap ℚ K C₀.r, algebraMap ℚ K C₀.s, algebraMap ℚ K C₀.t⟩
  have hmap_smul : (C₀ • W₀).baseChange K = C0K • (W₀.baseChange K) := by
    ext <;> simp [C0K, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
  let Ctot := Cs * CK * C0K⁻¹
  have hWs_tot : Ws = Ctot • ((C₀ • W₀).baseChange K) := by
    change Cs • W = _
    rw [hCK, hmap_smul, mul_smul, mul_smul, inv_smul_smul]
  have hbase_short : (C₀ • W₀).baseChange K = ⟨0, 0, 0, (A : K), (B : K)⟩ := by
    rw [hC₀]; ext <;> simp [WeierstrassCurve.baseChange]
  have htot_eq : (⟨0, 0, 0, As, Bs⟩ : WeierstrassCurve K) = Ctot • ⟨0, 0, 0, (A : K), (B : K)⟩ := by
    rw [← hWs_eq, hWs_tot, hbase_short]
  obtain ⟨hr0, hs0, ht0, _, _⟩ := shortWeierstrass_isom_scaling htot_eq
  have hCtot_eq : Ctot = ⟨Ctot.u, 0, 0, 0⟩ := by
    ext <;> simp [hr0, hs0, ht0]
  have hcp_scale : PowerSeries.coeff (p - 1) (invariantDiffSeries Ws) =
      (Ctot.u⁻¹ : K) ^ (p - 1) *
        ((PowerSeries.coeff (p - 1) (invariantDiffSeries (C₀ • W₀)) : ℚ) : K) := by
    rw [hWs_tot, hCtot_eq, invariantDiffSeries_scale]
    congr 1
    rw [WeierstrassCurve.baseChange, invariantDiffSeries_map]
    simp
  -- Compute norm of u and c_{p-1}(C₀ • W₀)
  set cQ : ℚ := PowerSeries.coeff (p - 1) (invariantDiffSeries (C₀ • W₀))
  have hcQ_ne : cQ ≠ 0 := by
    intro h0
    have hzero : PowerSeries.coeff (p - 1) (invariantDiffSeries Ws) = 0 := by
      rw [hcp_scale, h0, Rat.cast_zero, mul_zero]
    exact normVal_eq_coe_ne_zero hval_c hzero
  have hu_pow12 : ‖(Ctot.u : K)‖ ^ 12 = (p : ℝ) ^ (-(d : ℤ)) := by
    have hΔs : ‖Ws.Δ‖ = 1 := by
      change ‖(Cs • W).Δ‖ = 1
      rw [WeierstrassCurve.variableChange_Δ, hCs_u, inv_one, Units.val_one, one_pow, one_mul, hΔW]
    have hΔ_rel : Ws.Δ = (Ctot.u⁻¹ : K) ^ 12 * ((C₀ • W₀).Δ : K) := by
      rw [hWs_tot, WeierstrassCurve.variableChange_Δ]
      simp [WeierstrassCurve.baseChange]
    have h1 : ‖Ws.Δ‖ = ‖(Ctot.u⁻¹ : K)‖ ^ 12 * ‖((C₀ • W₀).Δ : K)‖ := by
      rw [hΔ_rel, norm_mul, norm_pow]
    rw [hΔs, norm_K_ratCast_eq_zpow hΔ₀_ne, hd_val, show (Ctot.u⁻¹ : K) = (Ctot.u : K)⁻¹ from rfl,
      norm_inv, inv_pow] at h1
    have hpos : ‖(Ctot.u : K)‖ ^ 12 ≠ 0 := pow_ne_zero 12 (norm_ne_zero_iff.mpr Ctot.u.ne_zero)
    field_simp at h1
    linarith
  -- Key integer relation: 12 * e₁ = 12 * e * padicValRat p cQ - (p - 1) * e * d
  set e := ramificationIndex K
  have hrel_int : 12 * (e₁ : ℤ) = 12 * (e : ℤ) * padicValRat p cQ - ((p - 1 : ℕ) : ℤ) * (e : ℤ) * (d : ℤ) := by
    have hpow_e := (normVal_eq_coe_iff (normVal_eq_coe_ne_zero hval_c) (e₁ : ℤ)).mp hval_c
    have hpow12e : ‖PowerSeries.coeff (p - 1) (invariantDiffSeries Ws)‖ ^ (12 * e) =
        (p : ℝ) ^ (-(12 * (e₁ : ℤ))) := by
      rw [mul_comm, pow_mul, hpow_e, ← zpow_natCast, ← zpow_mul]
      congr 1; ring
    have hpow12e' : ‖PowerSeries.coeff (p - 1) (invariantDiffSeries Ws)‖ ^ (12 * e) =
        (p : ℝ) ^ (-(12 * (e : ℤ) * padicValRat p cQ - ((p - 1 : ℕ) : ℤ) * (e : ℤ) * (d : ℤ))) := by
      rw [hcp_scale, norm_mul, norm_pow, mul_pow, ← pow_mul,
        show (Ctot.u⁻¹ : K) = (Ctot.u : K)⁻¹ from rfl, norm_inv, inv_pow,
        show (p - 1) * (12 * e) = 12 * ((p - 1) * e) by ring, pow_mul, hu_pow12,
        norm_K_ratCast_eq_zpow hcQ_ne, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        ← zpow_neg, ← zpow_add₀ (prime_pos (p := p)).ne']
      congr 1; push_cast; ring
    have := zpow_prime_inj (p := p) (hpow12e.symm.trans hpow12e')
    omega
  exact classification_p_ge_5_arith hp.out hp5 hd_cases he_eq_m he1_pos he1_lt_e hrel_int

private lemma witness_short_p_ge_5 (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (A B : ℚ) (d m k e₁ : ℕ)
    (hm_pos : 0 < m) (hmg : m * (12 / m) = 12) (hmk : k * (12 / m) = d)
    (hcop : Nat.Coprime m k)
    (hΔ_ne : (-16 * (4 * A ^ 3 + 27 * B ^ 2) : ℚ) ≠ 0)
    (hd_val : padicValRat p (-16 * (4 * A ^ 3 + 27 * B ^ 2)) = (d : ℤ))
    (hA_le : A ≠ 0 → (d : ℤ) ≤ 3 * padicValRat p A)
    (hB_le : B ≠ 0 → (d : ℤ) ≤ 2 * padicValRat p B)
    (hc_val : ∃ cQ : ℚ, cQ = PowerSeries.coeff (p - 1) (invariantDiffSeries (⟨0, 0, 0, A, B⟩ : WeierstrassCurve ℚ)) ∧
      cQ ≠ 0 ∧ 12 * (e₁ : ℤ) = 12 * (m : ℤ) * padicValRat p cQ - ((p - 1 : ℕ) : ℤ) * (m : ℤ) * (d : ℤ))
    (he1_pos : 0 < e₁) (h2seg : e₁ * (p + 1) < m * p) :
    let W₀ : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩
    ∃ (_ : W₀.IsElliptic)
      (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] K)
      (W : WeierstrassCurve K),
      IsMinimalGoodExtension p K W₀ ∧ IsGoodModel W₀ W ∧
      ramificationIndex K = m ∧ IsTwoSegmentModel K W e₁ := by
  let W₀ : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩
  have hΔ_eq : W₀.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [W₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
  have hEll : W₀.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, hΔ_eq]; exact hΔ_ne.isUnit
  haveI : W₀.IsElliptic := hEll
  obtain ⟨π, _, hπ_norm, hK_fin, hK_fd⟩ := exists_root_X_pow_sub_p p hm_pos
  let K : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    IntermediateField.adjoin ℚ_[p] ({π} : Set (PadicAlgCl p))
  haveI : FiniteDimensional ℚ_[p] K := hK_fd
  let πK : K := ⟨π, IntermediateField.mem_adjoin_simple_self ℚ_[p] π⟩
  have hπK_ne : πK ≠ 0 := by
    intro h0
    have : π = 0 := congr_arg Subtype.val h0
    rw [this, norm_zero, zero_pow hm_pos.ne'] at hπ_norm
    exact (inv_pos.mpr (prime_pos (p := p))).ne hπ_norm
  have hπK_norm : ‖πK‖ ^ m = (p : ℝ)⁻¹ := hπ_norm
  let u : Kˣ := Units.mk0 (πK ^ k) (pow_ne_zero k hπK_ne)
  let C : WeierstrassCurve.VariableChange K := ⟨u, 0, 0, 0⟩
  let W : WeierstrassCurve K := C • (W₀.baseChange K)
  have hu_pow12 : ‖(u : K)‖ ^ 12 = (p : ℝ) ^ (-(d : ℤ)) := by
    change ‖πK ^ k‖ ^ 12 = _
    rw [norm_pow, ← pow_mul, show k * 12 = m * d by
      have : k * (m * (12 / m)) = m * (k * (12 / m)) := by ring
      rw [hmg, hmk] at this; exact this, pow_mul, hπK_norm, inv_pow, ← zpow_natCast, zpow_neg]
  have hW_eq : W = ⟨0, 0, 0, (u⁻¹ : K) ^ 4 * (A : K), (u⁻¹ : K) ^ 6 * (B : K)⟩ := by
    ext <;> simp [W, C, W₀, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_def]
  have hW_good : IsGoodModel W₀ W := by
    refine ⟨⟨C, rfl⟩, ?_, ?_⟩
    · rw [hW_eq]
      refine ⟨by simp, by simp, by simp, ?_, ?_⟩
      · by_cases hA : A = 0
        · simp [hA]
        · rw [norm_mul, norm_pow, norm_inv]
          apply real_le_one_of_pow_le_one (by positivity) (by norm_num : 0 < 3)
          rw [mul_pow, ← pow_mul, inv_pow,
            show 4 * 3 = 12 by norm_num, hu_pow12, norm_K_ratCast_eq_zpow hA,
            ← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_neg,
            ← zpow_add₀ (prime_pos (p := p)).ne', ← zpow_zero (p : ℝ),
            zpow_prime_le_iff]
          have := hA_le hA
          push_cast; linarith
      · by_cases hB : B = 0
        · simp [hB]
        · rw [norm_mul, norm_pow, norm_inv]
          apply real_le_one_of_pow_le_one (by positivity) (by norm_num : 0 < 2)
          rw [mul_pow, ← pow_mul, inv_pow,
            show 6 * 2 = 12 by norm_num, hu_pow12, norm_K_ratCast_eq_zpow hB,
            ← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_neg,
            ← zpow_add₀ (prime_pos (p := p)).ne', ← zpow_zero (p : ℝ),
            zpow_prime_le_iff]
          have := hB_le hB
          push_cast; linarith
    · rw [show W = C • (W₀.baseChange K) from rfl, WeierstrassCurve.variableChange_Δ,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, norm_mul, norm_pow,
        Units.val_inv_eq_inv_val, norm_inv, inv_pow]
      dsimp only [C]
      rw [hu_pow12, norm_K_algebraMap_rat]
      rw [show (padicNorm p W₀.Δ : ℝ) = (p : ℝ) ^ (-(d : ℤ)) by
        rw [← norm_K_ratCast (K := K), norm_K_ratCast_eq_zpow (hΔ_eq ▸ hΔ_ne), hΔ_eq, hd_val]]
      rw [inv_mul_cancel₀ (zpow_ne_zero _ (prime_pos (p := p)).ne')]
  have hm_dvd_any : ∀ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L],
      HasGoodReductionOver p L W₀ → m ∣ ramificationIndex L := by
    intro L _ ⟨WL, ⟨CL, hCL⟩, _, hΔL⟩
    have hΔ_rel : WL.Δ = (CL.u⁻¹ : L) ^ 12 * (W₀.Δ : L) := by
      rw [hCL, WeierstrassCurve.variableChange_Δ]
      simp [WeierstrassCurve.baseChange]
    have huL_pow12 : ‖(CL.u : L)‖ ^ 12 = (p : ℝ) ^ (-(d : ℤ)) := by
      have h1 : ‖WL.Δ‖ = ‖(CL.u⁻¹ : L)‖ ^ 12 * ‖(W₀.Δ : L)‖ := by
        rw [hΔ_rel, norm_mul, norm_pow]
      rw [hΔL, norm_K_ratCast_eq_zpow (hΔ_eq ▸ hΔ_ne), hΔ_eq, hd_val,
        show (CL.u⁻¹ : L) = (CL.u : L)⁻¹ from rfl, norm_inv, inv_pow] at h1
      have hpos : ‖(CL.u : L)‖ ^ 12 ≠ 0 := pow_ne_zero 12 (norm_ne_zero_iff.mpr CL.u.ne_zero)
      field_simp at h1; linarith
    have hg_pos : 0 < 12 / m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmg; norm_num at hmg
    have huL_powm : ‖(CL.u : L)‖ ^ m = (p : ℝ) ^ (-(k : ℤ)) := by
      apply pow_eq_pow_of_nonneg (pow_nonneg (norm_nonneg _) m)
        (zpow_nonneg (prime_pos (p := p)).le _) hg_pos
      rw [← pow_mul, hmg, huL_pow12, ← zpow_natCast, ← zpow_mul]
      congr 1; push_cast [← hmk]; ring
    exact coprime_dvd_ramificationIndex_of_norm_pow CL.u.ne_zero hm_pos
      (by simpa using hcop) huL_powm
  have he_eq : ramificationIndex K = m :=
    le_antisymm ((ramificationIndex_le_finrank K).trans hK_fin)
      (Nat.le_of_dvd (ramificationIndex_pos K) (hm_dvd_any K ⟨W, hW_good⟩))
  have hK_min : IsMinimalGoodExtension p K W₀ := by
    refine ⟨⟨W, hW_good⟩, fun L _ hL => ?_⟩
    have hm_le : m ≤ ramificationIndex L :=
      Nat.le_of_dvd (ramificationIndex_pos L) (hm_dvd_any L hL)
    exact hK_fin.trans (hm_le.trans (ramificationIndex_le_finrank L))
  obtain ⟨cQ, hcQ_def, hcQ_ne, hc_rel⟩ := hc_val
  have hcp_scale : PowerSeries.coeff (p - 1) (invariantDiffSeries W) =
      (u⁻¹ : K) ^ (p - 1) * (cQ : K) := by
    rw [show W = C • (W₀.baseChange K) from rfl, invariantDiffSeries_scale,
      WeierstrassCurve.baseChange, invariantDiffSeries_map, ← hcQ_def]
    simp
  have hval_c : normVal K (PowerSeries.coeff (p - 1) (invariantDiffSeries W)) = (e₁ : ℤ) := by
    have hc_ne : PowerSeries.coeff (p - 1) (invariantDiffSeries W) ≠ 0 := by
      rw [hcp_scale]
      exact mul_ne_zero (pow_ne_zero _ u⁻¹.ne_zero) (by exact_mod_cast hcQ_ne)
    rw [normVal_eq_coe_iff hc_ne, he_eq]
    apply pow_eq_pow_of_nonneg (pow_nonneg (norm_nonneg _) m)
      (zpow_nonneg (prime_pos (p := p)).le _) (by norm_num : 0 < 12)
    rw [← pow_mul, mul_comm m 12, hcp_scale, norm_mul, norm_pow, mul_pow, ← pow_mul,
      show (u⁻¹ : K) = (u : K)⁻¹ from rfl, norm_inv, inv_pow,
      show (p - 1) * (12 * m) = 12 * ((p - 1) * m) by ring, pow_mul, hu_pow12,
      norm_K_ratCast_eq_zpow hcQ_ne, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_add₀ (prime_pos (p := p)).ne']
    congr 1; push_cast; linarith
  have he1_lt : (e₁ : ℤ) < (ramificationIndex K : ℤ) := by
    rw [he_eq]
    have : 2 ≤ p := hp.out.two_le
    have : e₁ < m := by nlinarith
    exact_mod_cast this
  have hval_ap : normVal K (PowerSeries.coeff p (mulSeries W p)) = (e₁ : ℤ) :=
    norm_eq_of_norm_sub_le_p_sq hval_c he1_lt
      (mulSeries_coeff_p_sub_invariantDiff (by omega : 3 ≤ p) hW_good.2.1)
  exact ⟨hEll, K, inferInstance, W, hK_min, hW_good, he_eq, ⟨hval_ap, he1_pos, he_eq ▸ h2seg⟩⟩

private lemma padicValRat_nat_pow_mul (p : ℕ) [hp : Fact p.Prime] {a : ℕ} {k : ℕ}
    (ha : ¬ p ∣ a) : padicValRat p ((p ^ k * a : ℕ) : ℚ) = (k : ℤ) := by
  have ha0 : a ≠ 0 := fun h => ha (h ▸ dvd_zero p)
  rw [padicValRat.of_nat, padicValNat.mul (pow_ne_zero k hp.out.ne_zero) ha0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ha, add_zero]

private lemma padicValRat_int_neg_nat_pow_mul (p : ℕ) [hp : Fact p.Prime] {a : ℕ} {k : ℕ}
    (ha : ¬ p ∣ a) : padicValRat p (-((p ^ k * a : ℕ) : ℚ)) = (k : ℤ) := by
  rw [padicValRat.neg, padicValRat_nat_pow_mul p ha]

private lemma all_five_pairs_realizable :
    ∀ pair ∈ ({(3, 1), (3, 2), (4, 2), (6, 2), (6, 4)} : Finset (ℕ × ℕ)),
      ∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
        ∃ (W₀ : WeierstrassCurve ℚ) (_ : W₀.IsElliptic)
          (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] K)
          (W : WeierstrassCurve K),
          IsMinimalGoodExtension p K W₀ ∧ IsGoodModel W₀ W ∧
          ramificationIndex K = pair.1 ∧ IsTwoSegmentModel K W pair.2 := by
  intro pair hpair
  haveI h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl
  · -- (3, 1) at p = 5: y^2 = x^3 + 5^3 x + 5^4 (d = 8, e = 3, e_1 = 1)
    refine ⟨5, h5, by norm_num, ⟨0, 0, 0, 125, 625⟩, ?_⟩
    exact witness_short_p_ge_5 5 (by norm_num) 125 625 8 3 2 1 (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
      (by
        have h : (-16 * (4 * (125 : ℚ) ^ 3 + 27 * (625 : ℚ) ^ 2)) = -((5 ^ 8 * 752 : ℕ) : ℚ) := by
          norm_num
        rw [h]; exact padicValRat_int_neg_nat_pow_mul 5 (by norm_num))
      (fun _ => by
        have h : (125 : ℚ) = ((5 ^ 3 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num)
      (fun _ => by
        have h : (625 : ℚ) = ((5 ^ 4 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num)
      ⟨250, by
        rw [shortWeierstrass_invariantDiff_coeff_four]; norm_num, by norm_num, by
        have h : (250 : ℚ) = ((5 ^ 3 * 2 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num⟩
      (by norm_num) (by norm_num)
  · -- (3, 2) at p = 5: y^2 = x^3 + 5^2 x + 5^2 (d = 4, e = 3, e_1 = 2)
    refine ⟨5, h5, by norm_num, ⟨0, 0, 0, 25, 25⟩, ?_⟩
    exact witness_short_p_ge_5 5 (by norm_num) 25 25 4 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
      (by
        have h : (-16 * (4 * (25 : ℚ) ^ 3 + 27 * (25 : ℚ) ^ 2)) = -((5 ^ 4 * 2032 : ℕ) : ℚ) := by
          norm_num
        rw [h]; exact padicValRat_int_neg_nat_pow_mul 5 (by norm_num))
      (fun _ => by
        have h : (25 : ℚ) = ((5 ^ 2 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num)
      (fun _ => by
        have h : (25 : ℚ) = ((5 ^ 2 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num)
      ⟨50, by
        rw [shortWeierstrass_invariantDiff_coeff_four]; norm_num, by norm_num, by
        have h : (50 : ℚ) = ((5 ^ 2 * 2 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num⟩
      (by norm_num) (by norm_num)
  · -- (4, 2) at p = 7: y^2 = x^3 + 7 x + 7^2 (d = 3, e = 4, e_1 = 2)
    refine ⟨7, h7, by norm_num, ⟨0, 0, 0, 7, 49⟩, ?_⟩
    exact witness_short_p_ge_5 7 (by norm_num) 7 49 3 4 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
      (by
        have h : (-16 * (4 * (7 : ℚ) ^ 3 + 27 * (49 : ℚ) ^ 2)) = -((7 ^ 3 * 3088 : ℕ) : ℚ) := by
          norm_num
        rw [h]; exact padicValRat_int_neg_nat_pow_mul 7 (by norm_num))
      (fun _ => by
        have h : (7 : ℚ) = ((7 ^ 1 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 7 (by norm_num)]; norm_num)
      (fun _ => by
        have h : (49 : ℚ) = ((7 ^ 2 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 7 (by norm_num)]; norm_num)
      ⟨147, by
        rw [shortWeierstrass_invariantDiff_coeff_six]; norm_num, by norm_num, by
        have h : (147 : ℚ) = ((7 ^ 2 * 3 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 7 (by norm_num)]; norm_num⟩
      (by norm_num) (by norm_num)
  · -- (6, 2) at p = 5: y^2 = x^3 + 5 x + 5 (d = 2, e = 6, e_1 = 2)
    refine ⟨5, h5, by norm_num, ⟨0, 0, 0, 5, 5⟩, ?_⟩
    exact witness_short_p_ge_5 5 (by norm_num) 5 5 2 6 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
      (by
        have h : (-16 * (4 * (5 : ℚ) ^ 3 + 27 * (5 : ℚ) ^ 2)) = -((5 ^ 2 * 752 : ℕ) : ℚ) := by
          norm_num
        rw [h]; exact padicValRat_int_neg_nat_pow_mul 5 (by norm_num))
      (fun _ => by
        have h : (5 : ℚ) = ((5 ^ 1 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num)
      (fun _ => by
        have h : (5 : ℚ) = ((5 ^ 1 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num)
      ⟨10, by
        rw [shortWeierstrass_invariantDiff_coeff_four]; norm_num, by norm_num, by
        have h : (10 : ℚ) = ((5 ^ 1 * 2 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num⟩
      (by norm_num) (by norm_num)
  · -- (6, 4) at p = 5: y^2 = x^3 + 5^4 x + 5^5 (d = 10, e = 6, e_1 = 4)
    refine ⟨5, h5, by norm_num, ⟨0, 0, 0, 625, 3125⟩, ?_⟩
    exact witness_short_p_ge_5 5 (by norm_num) 625 3125 10 6 5 4 (by norm_num) (by norm_num)
      (by norm_num) (by decide) (by norm_num)
      (by
        have h : (-16 * (4 * (625 : ℚ) ^ 3 + 27 * (3125 : ℚ) ^ 2)) = -((5 ^ 10 * 2032 : ℕ) : ℚ) := by
          norm_num
        rw [h]; exact padicValRat_int_neg_nat_pow_mul 5 (by norm_num))
      (fun _ => by
        have h : (625 : ℚ) = ((5 ^ 4 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num)
      (fun _ => by
        have h : (3125 : ℚ) = ((5 ^ 5 * 1 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num)
      ⟨1250, by
        rw [shortWeierstrass_invariantDiff_coeff_four]; norm_num, by norm_num, by
        have h : (1250 : ℚ) = ((5 ^ 4 * 2 : ℕ) : ℚ) := by norm_num
        rw [h, padicValRat_nat_pow_mul 5 (by norm_num)]; norm_num⟩
      (by norm_num) (by norm_num)

end PrimeGeFive

/-! ## Section 5: Exact j-Invariant Valuation Identities at p = 2 and p = 3 -/

section SmallPrimes

private lemma goodModel_j_norm_eq_c4_cube {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {W₀ : WeierstrassCurve ℚ} [W₀.IsElliptic] {W : WeierstrassCurve K}
    (hgood : IsGoodModel W₀ W) :
    ‖(W₀.j : K)‖ = ‖W.c₄‖ ^ 3 ∧ ‖((W₀.j - 1728 : ℚ) : K)‖ = ‖W.c₆‖ ^ 2 := by
  rcases hgood with ⟨⟨C, hCW⟩, _, hΔ⟩
  haveI : (W₀.baseChange K).IsElliptic := baseChange_isElliptic W₀
  haveI : W.IsElliptic := by subst hCW; infer_instance
  have hj_eq : W.j = (W₀.j : K) := by
    subst hCW
    rw [WeierstrassCurve.variableChange_j, baseChange_j]; simp
  have hj_formula : W.j * W.Δ = W.c₄ ^ 3 := by
    rw [WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ']
    have : ((W.Δ'⁻¹ : Kˣ) : K) * (W.Δ' : K) = 1 := Units.inv_mul W.Δ'
    linear_combination W.c₄ ^ 3 * this
  have hj1728_formula : (W.j - 1728) * W.Δ = W.c₆ ^ 2 := by
    linear_combination hj_formula - W.c_relation
  constructor
  · rw [← hj_eq, show ‖W.j‖ = ‖W.j * W.Δ‖ by rw [norm_mul, hΔ, mul_one], hj_formula, norm_pow]
  · have hcast : ((W₀.j - 1728 : ℚ) : K) = W.j - 1728 := by rw [hj_eq]; push_cast; rfl
    rw [hcast, show ‖W.j - 1728‖ = ‖(W.j - 1728) * W.Δ‖ by rw [norm_mul, hΔ, mul_one],
      hj1728_formula, norm_pow]

private lemma p2_j_formula (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
    (K : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] K]
    (W : WeierstrassCurve K) (hgood : IsGoodModel W₀ W) :
    ((∃ e₁ : ℕ, IsTwoSegmentModel K W e₁) ↔
      (W₀.j ≠ 0 ∧ 0 < padicValRat 2 W₀.j ∧ padicValRat 2 W₀.j < 8)) ∧
    (∀ e₁ : ℕ, IsTwoSegmentModel K W e₁ →
      12 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * padicValRat 2 W₀.j) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h2norm : ‖(2 : K)‖ = (2 : ℝ)⁻¹ := norm_K_p K
  have hc4_expand : W.c₄ = W.a₁ ^ 4 + (8 * W.a₁ ^ 2 * W.a₂ + 16 * W.a₂ ^ 2 - 48 * W.a₄ - 24 * W.a₁ * W.a₃) := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
  set rem := 8 * W.a₁ ^ 2 * W.a₂ + 16 * W.a₂ ^ 2 - 48 * W.a₄ - 24 * W.a₁ * W.a₃
  rcases hgood.2.1 with ⟨ha1, ha2, ha3, ha4, _⟩
  have hn8 : ‖(8 : K)‖ = (2 : ℝ) ^ (-3 : ℤ) := by
    have := norm_K_intCast_eq_zpow (p := 2) (K := K) (n := 8) (by norm_num)
    have hv : padicValInt 2 8 = 3 := by
      change padicValNat 2 8 = 3
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, padicValNat.prime_pow]
    simpa [hv] using this
  have hn16 : ‖(16 : K)‖ = (2 : ℝ) ^ (-4 : ℤ) := by
    have := norm_K_intCast_eq_zpow (p := 2) (K := K) (n := 16) (by norm_num)
    have hv : padicValInt 2 16 = 4 := by
      change padicValNat 2 16 = 4
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, padicValNat.prime_pow]
    simpa [hv] using this
  have hn48 : ‖(48 : K)‖ = (2 : ℝ) ^ (-4 : ℤ) := by
    have := norm_K_intCast_eq_zpow (p := 2) (K := K) (n := 48) (by norm_num)
    have hv : padicValInt 2 48 = 4 := by
      change padicValNat 2 48 = 4
      rw [show (48 : ℕ) = 2 ^ 4 * 3 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    simpa [hv] using this
  have hn24 : ‖(24 : K)‖ = (2 : ℝ) ^ (-3 : ℤ) := by
    have := norm_K_intCast_eq_zpow (p := 2) (K := K) (n := 24) (by norm_num)
    have hv : padicValInt 2 24 = 3 := by
      change padicValNat 2 24 = 3
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    simpa [hv] using this
  have hrem_bound : ∀ {M : ℝ}, ‖(2 : K)‖ < M → M ≤ 1 → ‖W.a₁‖ = M → ‖rem‖ < M ^ 4 := by
    intro M h2lt hM1 hMa1
    have hMpos : 0 < M := lt_trans (by rw [h2norm]; positivity) h2lt
    have h1 : ‖8 * W.a₁ ^ 2 * W.a₂‖ < M ^ 4 := by
      rw [norm_mul, norm_mul, norm_pow, hn8, hMa1]
      have hle : (2 : ℝ) ^ (-3 : ℤ) * M ^ 2 * ‖W.a₂‖ ≤ (2 : ℝ) ^ (-3 : ℤ) * M ^ 2 :=
        mul_le_of_le_one_right (by positivity) ha2
      have hlt : (2 : ℝ) ^ (-3 : ℤ) * M ^ 2 < M ^ 4 := by
        have hM2 : (2 : ℝ) ^ (-2 : ℤ) < M ^ 2 := by
          rw [show (2 : ℝ) ^ (-2 : ℤ) = ((2 : ℝ)⁻¹) ^ 2 by norm_num]
          exact pow_lt_pow_left₀ (h2norm ▸ h2lt) (by positivity) (by norm_num)
        have h32 : (2 : ℝ) ^ (-3 : ℤ) < (2 : ℝ) ^ (-2 : ℤ) := by norm_num
        have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
        nlinarith
      exact hle.trans_lt hlt
    have h2 : ‖16 * W.a₂ ^ 2‖ < M ^ 4 := by
      rw [norm_mul, norm_pow, hn16]
      have hle : (2 : ℝ) ^ (-4 : ℤ) * ‖W.a₂‖ ^ 2 ≤ (2 : ℝ) ^ (-4 : ℤ) := by
        have : ‖W.a₂‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha2
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-4 : ℤ) by positivity]
      have hlt : (2 : ℝ) ^ (-4 : ℤ) < M ^ 4 := by
        rw [show (2 : ℝ) ^ (-4 : ℤ) = ((2 : ℝ)⁻¹) ^ 4 by norm_num]
        exact pow_lt_pow_left₀ (h2norm ▸ h2lt) (by positivity) (by norm_num)
      exact hle.trans_lt hlt
    have h3 : ‖48 * W.a₄‖ < M ^ 4 := by
      rw [norm_mul, hn48]
      have hle : (2 : ℝ) ^ (-4 : ℤ) * ‖W.a₄‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
        nlinarith [ha4, show (0 : ℝ) < (2 : ℝ) ^ (-4 : ℤ) by positivity]
      have hlt : (2 : ℝ) ^ (-4 : ℤ) < M ^ 4 := by
        rw [show (2 : ℝ) ^ (-4 : ℤ) = ((2 : ℝ)⁻¹) ^ 4 by norm_num]
        exact pow_lt_pow_left₀ (h2norm ▸ h2lt) (by positivity) (by norm_num)
      exact hle.trans_lt hlt
    have h4 : ‖24 * W.a₁ * W.a₃‖ < M ^ 4 := by
      rw [norm_mul, norm_mul, hn24, hMa1]
      have hle : (2 : ℝ) ^ (-3 : ℤ) * M * ‖W.a₃‖ ≤ (2 : ℝ) ^ (-3 : ℤ) * M :=
        mul_le_of_le_one_right (by positivity) ha3
      have hlt : (2 : ℝ) ^ (-3 : ℤ) * M < M ^ 4 := by
        have hM3 : (2 : ℝ) ^ (-3 : ℤ) < M ^ 3 := by
          rw [show (2 : ℝ) ^ (-3 : ℤ) = ((2 : ℝ)⁻¹) ^ 3 by norm_num]
          exact pow_lt_pow_left₀ (h2norm ▸ h2lt) (by positivity) (by norm_num)
        nlinarith [hMpos]
      exact hle.trans_lt hlt
    exact (norm_K_sub_le _ _).trans_lt (max_lt
      ((norm_K_sub_le _ _).trans_lt (max_lt
        ((norm_K_nonarch _ _).trans_lt (max_lt h1 h2)) h3)) h4)
  have hj_c4 := (goodModel_j_norm_eq_c4_cube hgood).1
  have hmain_eq : ∀ e₁ : ℕ, IsTwoSegmentModel K W e₁ →
      W₀.j ≠ 0 ∧ 0 < padicValRat 2 W₀.j ∧ padicValRat 2 W₀.j < 8 ∧
      12 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * padicValRat 2 W₀.j := by
    intro e₁ ⟨hval, he1_pos, h2seg⟩
    rw [mulSeries_coeff_two, normVal_neg] at hval
    have he1_lt : (e₁ : ℤ) < (ramificationIndex K : ℤ) := by omega
    have ha1_gt : ‖(2 : K)‖ < ‖W.a₁‖ := norm_gt_p_of_normVal_lt_e hval he1_lt
    have hc4_norm : ‖W.c₄‖ = ‖W.a₁‖ ^ 4 := by
      rw [hc4_expand]
      have hlt : ‖rem‖ < ‖W.a₁ ^ 4‖ := by
        rw [norm_pow]; exact hrem_bound ha1_gt ha1 rfl
      rw [norm_K_add_eq_left hlt, norm_pow]
    have ha1_ne : W.a₁ ≠ 0 := normVal_eq_coe_ne_zero hval
    have hj_norm : ‖(W₀.j : K)‖ = ‖W.a₁‖ ^ 12 := by
      rw [hj_c4, hc4_norm, ← pow_mul]
    have hj_ne : W₀.j ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at hj_norm
      exact (pow_pos (norm_pos_iff.mpr ha1_ne) 12).ne hj_norm
    have hpow_a1 := (normVal_eq_coe_iff ha1_ne (e₁ : ℤ)).mp hval
    have hrel : 12 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * padicValRat 2 W₀.j := by
      have h1 : (2 : ℝ) ^ (-(12 * (e₁ : ℤ))) = (2 : ℝ) ^ (-((ramificationIndex K : ℤ) * padicValRat 2 W₀.j)) := by
        have hL : ‖(W₀.j : K)‖ ^ ramificationIndex K = (2 : ℝ) ^ (-(12 * (e₁ : ℤ))) := by
          rw [hj_norm, ← pow_mul, mul_comm 12, pow_mul, hpow_a1, ← zpow_natCast, ← zpow_mul]
          congr 1; ring
        have hR : ‖(W₀.j : K)‖ ^ ramificationIndex K =
            (2 : ℝ) ^ (-((ramificationIndex K : ℤ) * padicValRat 2 W₀.j)) := by
          rw [norm_K_ratCast_eq_zpow hj_ne, ← zpow_natCast, ← zpow_mul]
          congr 1; ring
        exact hL.symm.trans hR
      have := zpow_prime_inj (p := 2) h1
      omega
    have he_pos := ramificationIndex_pos K
    refine ⟨hj_ne, ?_, ?_, hrel⟩
    · nlinarith
    · nlinarith
  refine ⟨⟨fun ⟨e₁, h⟩ => (hmain_eq e₁ h).1 |> fun h1 => ⟨h1, (hmain_eq e₁ h).2.1, (hmain_eq e₁ h).2.2.1⟩, ?_⟩,
    fun e₁ h => (hmain_eq e₁ h).2.2.2⟩
  rintro ⟨hj_ne, hv_pos, hv_lt⟩
  -- Show ‖W.a₁‖ > ‖2‖
  have ha1_gt : ‖(2 : K)‖ < ‖W.a₁‖ := by
    by_contra hle
    push_neg at hle
    have hle' : ‖W.a₁‖ ≤ (2 : ℝ)⁻¹ := h2norm ▸ hle
    have hc4_le : ‖W.c₄‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
      rw [hc4_expand]
      have h0 : ‖W.a₁ ^ 4‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
        rw [norm_pow, show (2 : ℝ) ^ (-4 : ℤ) = ((2 : ℝ)⁻¹) ^ 4 by norm_num]
        exact pow_le_pow_left₀ (norm_nonneg _) hle' 4
      have h1 : ‖8 * W.a₁ ^ 2 * W.a₂‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
        rw [norm_mul, norm_mul, norm_pow, hn8]
        have : ‖W.a₁‖ ^ 2 ≤ ((2 : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle' 2
        have h1' : (2 : ℝ) ^ (-3 : ℤ) * ‖W.a₁‖ ^ 2 * ‖W.a₂‖ ≤ (2 : ℝ) ^ (-3 : ℤ) * ((2 : ℝ)⁻¹) ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left this (by positivity)) ha2 (norm_nonneg _) (by positivity)
        exact h1'.trans (by norm_num)
      have h2 : ‖16 * W.a₂ ^ 2‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
        rw [norm_mul, norm_pow, hn16]
        have : ‖W.a₂‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha2
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-4 : ℤ) by positivity]
      have h3 : ‖48 * W.a₄‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
        rw [norm_mul, hn48]
        nlinarith [ha4, show (0 : ℝ) < (2 : ℝ) ^ (-4 : ℤ) by positivity]
      have h4 : ‖24 * W.a₁ * W.a₃‖ ≤ (2 : ℝ) ^ (-4 : ℤ) := by
        rw [norm_mul, norm_mul, hn24]
        have h1' : (2 : ℝ) ^ (-3 : ℤ) * ‖W.a₁‖ * ‖W.a₃‖ ≤ (2 : ℝ) ^ (-3 : ℤ) * (2 : ℝ)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hle' (by positivity)) ha3 (norm_nonneg _) (by positivity)
        exact h1'.trans (by norm_num)
      exact (norm_K_nonarch _ _).trans (max_le h0
        ((norm_K_sub_le _ _).trans (max_le
          ((norm_K_sub_le _ _).trans (max_le
            ((norm_K_nonarch _ _).trans (max_le h1 h2)) h3)) h4)))
    have hj_le : ‖(W₀.j : K)‖ ≤ ((2 : ℕ) : ℝ) ^ (-12 : ℤ) := by
      rw [hj_c4]
      calc ‖W.c₄‖ ^ 3 ≤ ((2 : ℝ) ^ (-4 : ℤ)) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hc4_le 3
        _ = ((2 : ℕ) : ℝ) ^ (-12 : ℤ) := by norm_num
    rw [norm_K_ratCast_eq_zpow hj_ne, zpow_prime_le_iff] at hj_le
    omega
  have ha1_ne : W.a₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha1_gt
    exact not_lt.mpr (norm_nonneg _) ha1_gt
  obtain ⟨n, hn, hpow_a1⟩ := normVal_of_ne_zero ha1_ne
  have hn_nonneg : 0 ≤ n := normVal_nonneg_of_norm_le_one hn ha1
  have hc4_norm : ‖W.c₄‖ = ‖W.a₁‖ ^ 4 := by
    rw [hc4_expand]
    have hlt : ‖rem‖ < ‖W.a₁ ^ 4‖ := by rw [norm_pow]; exact hrem_bound ha1_gt ha1 rfl
    rw [norm_K_add_eq_left hlt, norm_pow]
  have hj_norm : ‖(W₀.j : K)‖ = ‖W.a₁‖ ^ 12 := by rw [hj_c4, hc4_norm, ← pow_mul]
  have hrel : 12 * n = (ramificationIndex K : ℤ) * padicValRat 2 W₀.j := by
    have h1 : (2 : ℝ) ^ (-(12 * n)) = (2 : ℝ) ^ (-((ramificationIndex K : ℤ) * padicValRat 2 W₀.j)) := by
      have hL : ‖(W₀.j : K)‖ ^ ramificationIndex K = (2 : ℝ) ^ (-(12 * n)) := by
        rw [hj_norm, ← pow_mul, mul_comm 12, pow_mul, hpow_a1, ← zpow_natCast, ← zpow_mul]
        congr 1; ring
      have hR : ‖(W₀.j : K)‖ ^ ramificationIndex K =
          (2 : ℝ) ^ (-((ramificationIndex K : ℤ) * padicValRat 2 W₀.j)) := by
        rw [norm_K_ratCast_eq_zpow hj_ne, ← zpow_natCast, ← zpow_mul]
        congr 1; ring
      exact hL.symm.trans hR
    have := zpow_prime_inj (p := 2) h1
    omega
  set e₁ := n.toNat
  have he1_coe : (e₁ : ℤ) = n := Int.toNat_of_nonneg hn_nonneg
  have he_pos := ramificationIndex_pos K
  refine ⟨e₁, ?_, by nlinarith, by nlinarith⟩
  rw [mulSeries_coeff_two, normVal_neg, hn, he1_coe]

private lemma p3_j_formula (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
    (K : IntermediateField ℚ_[3] (PadicAlgCl 3)) [FiniteDimensional ℚ_[3] K]
    (W : WeierstrassCurve K) (hgood : IsGoodModel W₀ W) :
    ((∃ e₁ : ℕ, IsTwoSegmentModel K W e₁) ↔
      (W₀.j ≠ 1728 ∧ 0 < padicValRat 3 (W₀.j - 1728) ∧ padicValRat 3 (W₀.j - 1728) ≤ 4)) ∧
    (∀ e₁ : ℕ, IsTwoSegmentModel K W e₁ →
      6 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3norm : ‖(3 : K)‖ = (3 : ℝ)⁻¹ := norm_K_p K
  rcases hgood.2.1 with ⟨ha1, ha2, ha3, ha4, ha6⟩
  have mul1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy => by
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  have add1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx hy =>
    (norm_K_nonarch _ _).trans (max_le hx hy)
  have hb2_le : ‖W.b₂‖ ≤ 1 := by
    rw [WeierstrassCurve.b₂]
    exact add1 (by rw [sq]; exact mul1 ha1 ha1) (mul1 (norm_K_natCast_le_one 4) ha2)
  have hb4_le : ‖W.b₄‖ ≤ 1 := by
    rw [WeierstrassCurve.b₄]
    exact add1 (mul1 (norm_K_natCast_le_one 2) ha4) (mul1 ha1 ha3)
  have hb6_le : ‖W.b₆‖ ≤ 1 := by
    rw [WeierstrassCurve.b₆]
    exact add1 (by rw [sq]; exact mul1 ha3 ha3) (mul1 (norm_K_natCast_le_one 4) ha6)
  have hn12 : ‖(12 : K)‖ = (3 : ℝ)⁻¹ := by
    have := norm_K_intCast_eq_zpow (p := 3) (K := K) (n := 12) (by norm_num)
    have hv : padicValInt 3 12 = 1 := by
      change padicValNat 3 12 = 1
      rw [show (12 : ℕ) = 3 ^ 1 * 4 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    simpa [hv] using this
  have hn36 : ‖(36 : K)‖ = (3 : ℝ) ^ (-2 : ℤ) := by
    have := norm_K_intCast_eq_zpow (p := 3) (K := K) (n := 36) (by norm_num)
    have hv : padicValInt 3 36 = 2 := by
      change padicValNat 3 36 = 2
      rw [show (36 : ℕ) = 3 ^ 2 * 4 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    simpa [hv] using this
  have hn216 : ‖(216 : K)‖ = (3 : ℝ) ^ (-3 : ℤ) := by
    have := norm_K_intCast_eq_zpow (p := 3) (K := K) (n := 216) (by norm_num)
    have hv : padicValInt 3 216 = 3 := by
      change padicValNat 3 216 = 3
      rw [show (216 : ℕ) = 3 ^ 3 * 8 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    simpa [hv] using this
  have hc6_expand : W.c₆ = (-W.b₂ ^ 3) + (36 * W.b₂ * W.b₄ - 216 * W.b₆) := by
    simp [WeierstrassCurve.c₆]; ring
  set rem := 36 * W.b₂ * W.b₄ - 216 * W.b₆
  have hrem_bound : ∀ {M : ℝ}, ‖(3 : K)‖ < M → ‖W.b₂‖ = M → ‖rem‖ < M ^ 3 := by
    intro M h3lt hMb2
    have hMpos : 0 < M := lt_trans (by rw [h3norm]; positivity) h3lt
    have h1 : ‖36 * W.b₂ * W.b₄‖ < M ^ 3 := by
      rw [norm_mul, norm_mul, hn36, hMb2]
      have hle : (3 : ℝ) ^ (-2 : ℤ) * M * ‖W.b₄‖ ≤ (3 : ℝ) ^ (-2 : ℤ) * M :=
        mul_le_of_le_one_right (by positivity) hb4_le
      have hlt : (3 : ℝ) ^ (-2 : ℤ) * M < M ^ 3 := by
        have hM2 : (3 : ℝ) ^ (-2 : ℤ) < M ^ 2 := by
          rw [show (3 : ℝ) ^ (-2 : ℤ) = ((3 : ℝ)⁻¹) ^ 2 by norm_num]
          exact pow_lt_pow_left₀ (h3norm ▸ h3lt) (by positivity) (by norm_num)
        nlinarith [hMpos]
      exact hle.trans_lt hlt
    have h2 : ‖216 * W.b₆‖ < M ^ 3 := by
      rw [norm_mul, hn216]
      have hle : (3 : ℝ) ^ (-3 : ℤ) * ‖W.b₆‖ ≤ (3 : ℝ) ^ (-3 : ℤ) := by
        nlinarith [hb6_le, show (0 : ℝ) < (3 : ℝ) ^ (-3 : ℤ) by positivity]
      have hlt : (3 : ℝ) ^ (-3 : ℤ) < M ^ 3 := by
        rw [show (3 : ℝ) ^ (-3 : ℤ) = ((3 : ℝ)⁻¹) ^ 3 by norm_num]
        exact pow_lt_pow_left₀ (h3norm ▸ h3lt) (by positivity) (by norm_num)
      exact hle.trans_lt hlt
    exact (norm_K_sub_le _ _).trans_lt (max_lt h1 h2)
  have h12a2_le : ‖12 * W.a₂‖ ≤ ‖(3 : K)‖ := by
    rw [norm_mul, hn12, h3norm]
    nlinarith [ha2, show (0 : ℝ) < (3 : ℝ)⁻¹ by positivity]
  have hj_c6 := (goodModel_j_norm_eq_c4_cube hgood).2
  have hmain_eq : ∀ e₁ : ℕ, IsTwoSegmentModel K W e₁ →
      W₀.j ≠ 1728 ∧ 0 < padicValRat 3 (W₀.j - 1728) ∧ padicValRat 3 (W₀.j - 1728) ≤ 4 ∧
      6 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728) := by
    intro e₁ ⟨hval, he1_pos, h2seg⟩
    rw [mulSeries_coeff_three] at hval
    have he1_lt : (e₁ : ℤ) < (ramificationIndex K : ℤ) := by omega
    have hval_b2 : normVal K W.b₂ = (e₁ : ℤ) := by
      apply normVal_eq_of_norm_sub_le_p hval he1_lt
      simpa [sub_sub_cancel] using h12a2_le
    have hb2_gt : ‖(3 : K)‖ < ‖W.b₂‖ := norm_gt_p_of_normVal_lt_e hval_b2 he1_lt
    have hc6_norm : ‖W.c₆‖ = ‖W.b₂‖ ^ 3 := by
      rw [hc6_expand]
      have hlt : ‖rem‖ < ‖-W.b₂ ^ 3‖ := by
        rw [norm_neg, norm_pow]; exact hrem_bound hb2_gt rfl
      rw [norm_K_add_eq_left hlt, norm_neg, norm_pow]
    have hb2_ne : W.b₂ ≠ 0 := normVal_eq_coe_ne_zero hval_b2
    have hj_norm : ‖((W₀.j - 1728 : ℚ) : K)‖ = ‖W.b₂‖ ^ 6 := by
      rw [hj_c6, hc6_norm, ← pow_mul]
    have hj_ne : W₀.j - 1728 ≠ 0 := by
      intro h0
      rw [h0, Rat.cast_zero, norm_zero] at hj_norm
      exact (pow_pos (norm_pos_iff.mpr hb2_ne) 6).ne hj_norm
    have hpow_b2 := (normVal_eq_coe_iff hb2_ne (e₁ : ℤ)).mp hval_b2
    have hrel : 6 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728) := by
      have h1 : (3 : ℝ) ^ (-(6 * (e₁ : ℤ))) =
          (3 : ℝ) ^ (-((ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728))) := by
        have hL : ‖((W₀.j - 1728 : ℚ) : K)‖ ^ ramificationIndex K = (3 : ℝ) ^ (-(6 * (e₁ : ℤ))) := by
          rw [hj_norm, ← pow_mul, mul_comm 6, pow_mul, hpow_b2, ← zpow_natCast, ← zpow_mul]
          congr 1; ring
        have hR : ‖((W₀.j - 1728 : ℚ) : K)‖ ^ ramificationIndex K =
            (3 : ℝ) ^ (-((ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728))) := by
          rw [norm_K_ratCast_eq_zpow hj_ne, ← zpow_natCast, ← zpow_mul]
          congr 1; ring
        exact hL.symm.trans hR
      have := zpow_prime_inj (p := 3) h1
      omega
    have he_pos := ramificationIndex_pos K
    refine ⟨sub_ne_zero.mp hj_ne, ?_, ?_, hrel⟩
    · nlinarith
    · have : 2 * ((ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728)) < 9 * (ramificationIndex K : ℤ) := by
        nlinarith
      have : 2 * padicValRat 3 (W₀.j - 1728) < 9 := by nlinarith
      omega
  refine ⟨⟨fun ⟨e₁, h⟩ => ⟨(hmain_eq e₁ h).1, (hmain_eq e₁ h).2.1, (hmain_eq e₁ h).2.2.1⟩, ?_⟩,
    fun e₁ h => (hmain_eq e₁ h).2.2.2⟩
  rintro ⟨hj_ne, hv_pos, hv_le⟩
  have hj_sub_ne : W₀.j - 1728 ≠ 0 := sub_ne_zero.mpr hj_ne
  have hb2_gt : ‖(3 : K)‖ < ‖W.b₂‖ := by
    by_contra hle
    push_neg at hle
    have hle' : ‖W.b₂‖ ≤ (3 : ℝ)⁻¹ := h3norm ▸ hle
    have hc6_le : ‖W.c₆‖ ≤ (3 : ℝ) ^ (-3 : ℤ) := by
      rw [hc6_expand]
      have h0 : ‖-W.b₂ ^ 3‖ ≤ (3 : ℝ) ^ (-3 : ℤ) := by
        rw [norm_neg, norm_pow, show (3 : ℝ) ^ (-3 : ℤ) = ((3 : ℝ)⁻¹) ^ 3 by norm_num]
        exact pow_le_pow_left₀ (norm_nonneg _) hle' 3
      have h1 : ‖36 * W.b₂ * W.b₄‖ ≤ (3 : ℝ) ^ (-3 : ℤ) := by
        rw [norm_mul, norm_mul, hn36]
        have h1' : (3 : ℝ) ^ (-2 : ℤ) * ‖W.b₂‖ * ‖W.b₄‖ ≤ (3 : ℝ) ^ (-2 : ℤ) * (3 : ℝ)⁻¹ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hle' (by positivity)) hb4_le (norm_nonneg _) (by positivity)
        exact h1'.trans (by norm_num)
      have h2 : ‖216 * W.b₆‖ ≤ (3 : ℝ) ^ (-3 : ℤ) := by
        rw [norm_mul, hn216]
        nlinarith [hb6_le, show (0 : ℝ) < (3 : ℝ) ^ (-3 : ℤ) by positivity]
      exact (norm_K_nonarch _ _).trans (max_le h0 ((norm_K_sub_le _ _).trans (max_le h1 h2)))
    have hj_le : ‖((W₀.j - 1728 : ℚ) : K)‖ ≤ ((3 : ℕ) : ℝ) ^ (-6 : ℤ) := by
      rw [hj_c6]
      calc ‖W.c₆‖ ^ 2 ≤ ((3 : ℝ) ^ (-3 : ℤ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc6_le 2
        _ = ((3 : ℕ) : ℝ) ^ (-6 : ℤ) := by norm_num
    rw [norm_K_ratCast_eq_zpow hj_sub_ne, zpow_prime_le_iff] at hj_le
    omega
  have hb2_ne : W.b₂ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hb2_gt
    exact not_lt.mpr (norm_nonneg _) hb2_gt
  obtain ⟨n, hn, hpow_b2⟩ := normVal_of_ne_zero hb2_ne
  have hn_nonneg : 0 ≤ n := normVal_nonneg_of_norm_le_one hn hb2_le
  have hc6_norm : ‖W.c₆‖ = ‖W.b₂‖ ^ 3 := by
    rw [hc6_expand]
    have hlt : ‖rem‖ < ‖-W.b₂ ^ 3‖ := by rw [norm_neg, norm_pow]; exact hrem_bound hb2_gt rfl
    rw [norm_K_add_eq_left hlt, norm_neg, norm_pow]
  have hj_norm : ‖((W₀.j - 1728 : ℚ) : K)‖ = ‖W.b₂‖ ^ 6 := by rw [hj_c6, hc6_norm, ← pow_mul]
  have hrel : 6 * n = (ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728) := by
    have h1 : (3 : ℝ) ^ (-(6 * n)) =
        (3 : ℝ) ^ (-((ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728))) := by
      have hL : ‖((W₀.j - 1728 : ℚ) : K)‖ ^ ramificationIndex K = (3 : ℝ) ^ (-(6 * n)) := by
        rw [hj_norm, ← pow_mul, mul_comm 6, pow_mul, hpow_b2, ← zpow_natCast, ← zpow_mul]
        congr 1; ring
      have hR : ‖((W₀.j - 1728 : ℚ) : K)‖ ^ ramificationIndex K =
          (3 : ℝ) ^ (-((ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728))) := by
        rw [norm_K_ratCast_eq_zpow hj_sub_ne, ← zpow_natCast, ← zpow_mul]
        congr 1; ring
      exact hL.symm.trans hR
    have := zpow_prime_inj (p := 3) h1
    omega
  set e₁ := n.toNat
  have he1_coe : (e₁ : ℤ) = n := Int.toNat_of_nonneg hn_nonneg
  have he_pos := ramificationIndex_pos K
  have he1_lt : (e₁ : ℤ) < (ramificationIndex K : ℤ) := by nlinarith
  have hval_a3 : normVal K (PowerSeries.coeff 3 (mulSeries W 3)) = (e₁ : ℤ) := by
    rw [mulSeries_coeff_three]
    apply normVal_eq_of_norm_sub_le_p (he1_coe.symm ▸ hn) he1_lt
    simpa [sub_sub_cancel_left, norm_neg] using h12a2_le
  exact ⟨e₁, hval_a3, by nlinarith, by nlinarith⟩

end SmallPrimes

/-! ## Section 6: Explicit Rational Witnesses at p = 2 and p = 3 -/

section ConcreteWitnesses

/-! ### Helper: norm arithmetic in terms of powers of 2 and 3 -/

private lemma real_lt_one_of_pow_lt_one {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : 0 < n)
    (h : x ^ n < 1) : x < 1 := by
  by_contra hge
  push_neg at hge
  have : (1 : ℝ) ≤ x ^ n := one_le_pow₀ hge
  linarith

private lemma real_le_of_pow_le {x y : ℝ} {n : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < n)
    (h : x ^ n ≤ y ^ n) : x ≤ y := by
  by_contra hgt
  push_neg at hgt
  have : y ^ n < x ^ n := pow_lt_pow_left₀ hgt hy hn.ne'
  linarith

private lemma padicAlgCl_adjoin_le_finrank {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (x : PadicAlgCl p) (f : Polynomial K) (hf_ne : f ≠ 0)
    (hroot : (f.map (algebraMap K (PadicAlgCl p))).IsRoot x) :
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)),
      K ≤ L ∧ x ∈ L ∧ FiniteDimensional ℚ_[p] L ∧
      Module.finrank ℚ_[p] L ≤ Module.finrank ℚ_[p] K * f.natDegree := by
  let L : IntermediateField ℚ_[p] (PadicAlgCl p) := K ⊔ IntermediateField.adjoin ℚ_[p] {x}
  have hx_int : IsIntegral ℚ_[p] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  haveI : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({x} : Set (PadicAlgCl p))) :=
    IntermediateField.adjoin.finiteDimensional hx_int
  have hK_le : K ≤ L := le_sup_left
  have hx_mem : x ∈ L :=
    (le_sup_right : IntermediateField.adjoin ℚ_[p] ({x} : Set (PadicAlgCl p)) ≤ L)
      (IntermediateField.mem_adjoin_simple_self ℚ_[p] x)
  haveI : FiniteDimensional ℚ_[p] L :=
    IntermediateField.finiteDimensional_sup K (IntermediateField.adjoin ℚ_[p] {x})
  let L_over_K : IntermediateField K (PadicAlgCl p) := IntermediateField.adjoin K {x}
  have hx_int_K : IsIntegral K x := IsIntegral.tower_top hx_int
  haveI : FiniteDimensional K L_over_K := IntermediateField.adjoin.finiteDimensional hx_int_K
  have hfin_K : Module.finrank K L_over_K ≤ f.natDegree := by
    rw [IntermediateField.adjoin.finrank hx_int_K]
    have hrootK : Polynomial.aeval x f = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact hroot
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hrootK) hf_ne
  have hL_eq : ∀ y : PadicAlgCl p, y ∈ L ↔ y ∈ L_over_K := by
    intro y
    change y ∈ K ⊔ IntermediateField.adjoin ℚ_[p] {x} ↔ y ∈ IntermediateField.adjoin K {x}
    rw [← IntermediateField.restrictScalars_adjoin_eq_sup ℚ_[p] K {x}]
    rfl
  let e_lin : L ≃ₗ[ℚ_[p]] L_over_K :=
    { toFun := fun ⟨y, hy⟩ => ⟨y, (hL_eq y).mp hy⟩
      invFun := fun ⟨y, hy⟩ => ⟨y, (hL_eq y).mpr hy⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin_L : Module.finrank ℚ_[p] L ≤ Module.finrank ℚ_[p] K * f.natDegree := by
    rw [LinearEquiv.finrank_eq e_lin, ← Module.finrank_mul_finrank ℚ_[p] K L_over_K]
    exact Nat.mul_le_mul_left _ hfin_K
  exact ⟨L, hK_le, hx_mem, inferInstance, hfin_L⟩

/-! ### Part 6a: curveP2 (y^2 = x^3 + 159 x + 5618) at p = 2 -/

private lemma curveP2_invariants :
    curveP2.Δ = -13892010624 ∧ curveP2.c₄ = -7632 ∧ curveP2.IsElliptic ∧
    (∀ [curveP2.IsElliptic], curveP2.j = 32) := by
  have hΔ : curveP2.Δ = -13892010624 := by
    simp [curveP2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  have hc4 : curveP2.c₄ = -7632 := by
    simp [curveP2, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num
  have hEll : curveP2.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, hΔ]; norm_num
  refine ⟨hΔ, hc4, hEll, ?_⟩
  intro _
  rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, hc4, WeierstrassCurve.coe_Δ', hΔ]
  norm_num

private lemma norm_K2_nat {K : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    (n k m : ℕ) (hnm : n = 2 ^ k * m) (hm : ¬ 2 ∣ m) :
    ‖(n : K)‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero 2)
  have hn_pos : 0 < n := hnm ▸ Nat.mul_pos (pow_pos (by norm_num) k) (Nat.pos_of_ne_zero hm0)
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [show (n : K) = ((n : ℚ) : K) by simp, norm_K_ratCast_eq_zpow hq]
  have hv : padicValRat 2 (n : ℚ) = (k : ℤ) := by
    rw [hnm]; exact padicValRat_nat_pow_mul 2 hm
  rw [hv]; norm_num

private lemma weierstrass_Δ_expand {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.Δ = (-27 * W.a₃ ^ 4) +
      (-W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 + 9 * W.b₂ * W.b₄ * W.b₆
        - 27 * (8 * W.a₃ ^ 2 * W.a₆ + 16 * W.a₆ ^ 2)) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₆]; ring

private lemma curveP2_good_a3_norm {K : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    {W : WeierstrassCurve K} (hInt : IsIntegralModel W) (hΔW : ‖W.Δ‖ = 1)
    (ha1_lt : ‖W.a₁‖ < 1) : ‖W.a₃‖ = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  rcases hInt with ⟨ha1, ha2, ha3, ha4, ha6⟩
  have mul1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy => by
    rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  have add1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ ≤ 1 := fun hx hy =>
    (norm_K_nonarch _ _).trans (max_le hx hy)
  have sub1 : ∀ {x y : K}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun hx hy =>
    (norm_K_sub_le _ _).trans (max_le hx hy)
  have h2lt : ‖(2 : K)‖ < 1 := by
    rw [show ‖(2 : K)‖ = (2 : ℝ)⁻¹ by simpa using norm_K_p K]; norm_num
  have h4lt : ‖(4 : K)‖ < 1 := by
    rw [show ‖(4 : K)‖ = (2 : ℝ) ^ (-2 : ℤ) by simpa using norm_K2_nat (K := K) 4 2 1 rfl (by norm_num)]
    norm_num
  have h8lt : ‖(8 : K)‖ < 1 := by
    rw [show ‖(8 : K)‖ = (2 : ℝ) ^ (-3 : ℤ) by simpa using norm_K2_nat (K := K) 8 3 1 rfl (by norm_num)]
    norm_num
  have h16lt : ‖(16 : K)‖ < 1 := by
    rw [show ‖(16 : K)‖ = (2 : ℝ) ^ (-4 : ℤ) by simpa using norm_K2_nat (K := K) 16 4 1 rfl (by norm_num)]
    norm_num
  have hn9 : ‖(9 : K)‖ ≤ 1 := by simpa using norm_K_natCast_le_one (K := K) 9
  have hn27 : ‖(27 : K)‖ = 1 := by
    simpa using norm_K_natCast_eq_one (p := 2) (K := K) (by norm_num : ¬ 2 ∣ 27)
  have hb2_lt : ‖W.b₂‖ < 1 := by
    rw [WeierstrassCurve.b₂]
    exact (norm_K_nonarch _ _).trans_lt (max_lt
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha1_lt (by norm_num))
      (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ha2).trans_lt h4lt))
  have hb4_lt : ‖W.b₄‖ < 1 := by
    rw [WeierstrassCurve.b₄]
    exact (norm_K_nonarch _ _).trans_lt (max_lt
      (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ha4).trans_lt h2lt)
      (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) ha3).trans_lt ha1_lt))
  have hb6_le : ‖W.b₆‖ ≤ 1 := by
    rw [WeierstrassCurve.b₆]
    exact add1 (by rw [sq]; exact mul1 ha3 ha3) (mul1 h4lt.le ha6)
  have hb8_le : ‖W.b₈‖ ≤ 1 := by
    rw [WeierstrassCurve.b₈]
    have t1 : ‖W.a₁ ^ 2 * W.a₆‖ ≤ 1 := mul1 (by rw [sq]; exact mul1 ha1 ha1) ha6
    have t2 : ‖4 * W.a₂ * W.a₆‖ ≤ 1 := mul1 (mul1 h4lt.le ha2) ha6
    have t3 : ‖W.a₁ * W.a₃ * W.a₄‖ ≤ 1 := mul1 (mul1 ha1 ha3) ha4
    have t4 : ‖W.a₂ * W.a₃ ^ 2‖ ≤ 1 := mul1 ha2 (by rw [sq]; exact mul1 ha3 ha3)
    have t5 : ‖W.a₄ ^ 2‖ ≤ 1 := by rw [sq]; exact mul1 ha4 ha4
    exact sub1 (add1 (sub1 (add1 t1 t2) t3) t4) t5
  have htail_lt : ‖-W.b₂ ^ 2 * W.b₈ - 8 * W.b₄ ^ 3 + 9 * W.b₂ * W.b₄ * W.b₆
      - 27 * (8 * W.a₃ ^ 2 * W.a₆ + 16 * W.a₆ ^ 2)‖ < 1 := by
    have ht1 : ‖-W.b₂ ^ 2 * W.b₈‖ < 1 := by
      rw [norm_mul, norm_neg, norm_pow]
      exact (mul_le_of_le_one_right (sq_nonneg _) hb8_le).trans_lt
        (pow_lt_one₀ (norm_nonneg _) hb2_lt (by norm_num))
    have ht2 : ‖8 * W.b₄ ^ 3‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hb4_lt.le)).trans_lt h8lt
    have ht3 : ‖9 * W.b₂ * W.b₄ * W.b₆‖ < 1 := by
      rw [norm_mul, norm_mul, norm_mul]
      have h9b2 : ‖(9 : K)‖ * ‖W.b₂‖ < 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) hn9).trans_lt hb2_lt
      have h9b24 : ‖(9 : K)‖ * ‖W.b₂‖ * ‖W.b₄‖ < 1 :=
        (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb4_lt.le).trans_lt h9b2
      exact (mul_le_of_le_one_right (by positivity) hb6_le).trans_lt h9b24
    have ht4 : ‖27 * (8 * W.a₃ ^ 2 * W.a₆ + 16 * W.a₆ ^ 2)‖ < 1 := by
      rw [norm_mul, hn27, one_mul]
      exact (norm_K_nonarch _ _).trans_lt (max_lt
        (by rw [norm_mul, norm_mul, norm_pow]
            exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (sq_nonneg _)) ha6).trans_lt
              ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha3)).trans_lt h8lt))
        (by rw [norm_mul, norm_pow]
            exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha6)).trans_lt h16lt))
    exact (norm_K_sub_le _ _).trans_lt (max_lt
      ((norm_K_nonarch _ _).trans_lt (max_lt
        ((norm_K_sub_le _ _).trans_lt (max_lt ht1 ht2)) ht3)) ht4)
  have h27a3 : ‖-27 * W.a₃ ^ 4‖ = 1 := by
    by_contra hne
    have hlt : ‖-27 * W.a₃ ^ 4‖ < 1 := lt_of_le_of_ne
      (by rw [norm_mul, norm_neg, hn27, one_mul, norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha3) hne
    have : ‖W.Δ‖ < 1 := by
      rw [weierstrass_Δ_expand W]; exact (norm_K_nonarch _ _).trans_lt (max_lt hlt htail_lt)
    linarith
  rw [norm_mul, norm_neg, norm_pow, hn27, one_mul] at h27a3
  exact pow_eq_pow_of_nonneg (norm_nonneg _) zero_le_one (by norm_num : 0 < 4) (by simpa using h27a3)

private lemma curveP2_good_fX_bound {K : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    {u r s t wa2 wa4 wa6 : K}
    (ha2 : ‖wa2‖ ≤ 1) (ha4 : ‖wa4‖ ≤ 1) (ha6 : ‖wa6‖ ≤ 1)
    (hu_pow12 : ‖u‖ ^ 12 = (2 : ℝ) ^ (-7 : ℤ))
    (hr_norm : ‖r‖ = 1) (ht_pow4 : ‖t‖ ^ 4 = (2 : ℝ) ^ (-3 : ℤ))
    (hr2_53 : ‖r ^ 2 + 53‖ ^ 4 = (2 : ℝ) ^ (-7 : ℤ))
    (eq_a2 : u ^ 2 * wa2 = 3 * r - s ^ 2)
    (eq_a4 : u ^ 4 * wa4 = 3 * r ^ 2 + 159 - 2 * s * t)
    (eq_a6 : u ^ 6 * wa6 = r ^ 3 + 159 * r + 5618 - t ^ 2) :
    ‖(r + 53) ^ 4 - 212 * (r + 53) ^ 3 + 17172 * (r + 53) ^ 2 -
      606744 * (r + 53) + 7584300‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  set X : K := r + 53
  set fX : K := X ^ 4 - 212 * X ^ 3 + 17172 * X ^ 2 - 606744 * X + 7584300
  have hn2 : ‖(2 : K)‖ = (2 : ℝ)⁻¹ := by simpa using norm_K_p K
  have hn3 : ‖(3 : K)‖ = 1 := by simpa using norm_K_natCast_eq_one (p := 2) (K := K) (by norm_num : ¬ 2 ∣ 3)
  have hn4 : ‖(4 : K)‖ = (2 : ℝ) ^ (-2 : ℤ) := by simpa using norm_K2_nat (K := K) 4 2 1 rfl (by norm_num)
  have hn12 : ‖(12 : K)‖ = (2 : ℝ) ^ (-2 : ℤ) := by simpa using norm_K2_nat (K := K) 12 2 3 rfl (by norm_num)
  have hpsi : 3 * fX = -2 * (3 * r ^ 2 + 159) * (u ^ 4 * wa4) + (u ^ 4 * wa4) ^ 2
      + 4 * (u ^ 2 * wa2) * (r ^ 3 + 159 * r + 5618) + 12 * r * (u ^ 6 * wa6)
      - 4 * (u ^ 2 * wa2) * (u ^ 6 * wa6) := by
    have hid : (2 * s * t) ^ 2 - 4 * s ^ 2 * t ^ 2 = 0 := by ring
    have h1 : 2 * s * t = 3 * r ^ 2 + 159 - u ^ 4 * wa4 := by linear_combination eq_a4
    have h2 : s ^ 2 = 3 * r - u ^ 2 * wa2 := by linear_combination eq_a2
    have h3 : t ^ 2 = r ^ 3 + 159 * r + 5618 - u ^ 6 * wa6 := by linear_combination eq_a6
    rw [h1, h2, h3] at hid
    simp only [fX, X]
    linear_combination -hid
  have h_3r2 : ‖3 * r ^ 2 + 159‖ ^ 4 = (2 : ℝ) ^ (-7 : ℤ) := by
    have : 3 * r ^ 2 + 159 = 3 * (r ^ 2 + 53) := by ring
    rw [this, norm_mul, hn3, one_mul, hr2_53]
  have h_r3 : ‖r ^ 3 + 159 * r + 5618‖ ^ 2 = (2 : ℝ) ^ (-3 : ℤ) := by
    have : r ^ 3 + 159 * r + 5618 = t ^ 2 + u ^ 6 * wa6 := by linear_combination -eq_a6
    have ht2 : ‖t ^ 2‖ ^ 2 = (2 : ℝ) ^ (-3 : ℤ) := by rw [norm_pow, ← pow_mul, ht_pow4]
    have hu6 : ‖u ^ 6 * wa6‖ ^ 2 < (2 : ℝ) ^ (-3 : ℤ) := by
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, hu_pow12]
      have h1 : ‖wa6‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha6
      exact (mul_le_of_le_one_right (by positivity) h1).trans_lt (by norm_num)
    have hlt : ‖u ^ 6 * wa6‖ < ‖t ^ 2‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 2), ht2]; exact hu6
    rw [this, norm_K_add_eq_left hlt, ht2]
  have hle14 : ∀ z : K, ‖z‖ ^ 12 ≤ (2 : ℝ) ^ (-56 : ℤ) → ‖z‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ) := by
    intro z hz
    apply real_le_of_pow_le (pow_nonneg (norm_nonneg _) _) (by positivity) (by norm_num : 0 < 4)
    rw [← pow_mul]
    exact hz.trans (by norm_num)
  have hb1 : ‖-2 * (3 * r ^ 2 + 159) * (u ^ 4 * wa4)‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ) := by
    apply hle14
    rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_pow, mul_pow, mul_pow, mul_pow,
      hn2, ← pow_mul, show (‖3 * r ^ 2 + 159‖) ^ 12 = (‖3 * r ^ 2 + 159‖ ^ 4) ^ 3 by ring,
      h_3r2, show 4 * 12 = 12 * 4 by norm_num, pow_mul, hu_pow12]
    have h1 : ‖wa4‖ ^ 12 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha4
    have h2 : ((2 : ℝ)⁻¹) ^ 12 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 3 * (((2 : ℝ) ^ (-7 : ℤ)) ^ 4 * ‖wa4‖ ^ 12) ≤
        ((2 : ℝ)⁻¹) ^ 12 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 3 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 4 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h1) (by positivity)
    exact h2.trans (by norm_num)
  have hb2 : ‖(u ^ 4 * wa4) ^ 2‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ) := by
    apply hle14
    rw [norm_pow, norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show 4 * 2 * 12 = 12 * 8 by norm_num, show 2 * 12 = 24 by norm_num, pow_mul, hu_pow12]
    have h1 : ‖wa4‖ ^ 24 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha4
    exact (mul_le_of_le_one_right (by positivity) h1).trans (by norm_num)
  have hb3 : ‖4 * (u ^ 2 * wa2) * (r ^ 3 + 159 * r + 5618)‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ) := by
    apply hle14
    rw [norm_mul, norm_mul, norm_mul, norm_pow, mul_pow, mul_pow, mul_pow,
      hn4, ← pow_mul, show 2 * 12 = 12 * 2 by norm_num, pow_mul, hu_pow12,
      show ‖r ^ 3 + 159 * r + 5618‖ ^ 12 = (‖r ^ 3 + 159 * r + 5618‖ ^ 2) ^ 6 by ring, h_r3]
    have h1 : ‖wa2‖ ^ 12 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha2
    have h2 : ((2 : ℝ) ^ (-2 : ℤ)) ^ 12 * (((2 : ℝ) ^ (-7 : ℤ)) ^ 2 * ‖wa2‖ ^ 12) *
        ((2 : ℝ) ^ (-3 : ℤ)) ^ 6 ≤
        ((2 : ℝ) ^ (-2 : ℤ)) ^ 12 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 2 * ((2 : ℝ) ^ (-3 : ℤ)) ^ 6 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h1) (by positivity))
        (by positivity)
    exact h2.trans (by norm_num)
  have hb4 : ‖12 * r * (u ^ 6 * wa6)‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ) := by
    apply hle14
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hr_norm, mul_one, mul_pow, mul_pow,
      hn12, ← pow_mul, show 6 * 12 = 12 * 6 by norm_num, pow_mul, hu_pow12]
    have h1 : ‖wa6‖ ^ 12 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha6
    have h2 : ((2 : ℝ) ^ (-2 : ℤ)) ^ 12 * (((2 : ℝ) ^ (-7 : ℤ)) ^ 6 * ‖wa6‖ ^ 12) ≤
        ((2 : ℝ) ^ (-2 : ℤ)) ^ 12 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 6 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h1) (by positivity)
    exact h2.trans (by norm_num)
  have hb5 : ‖4 * (u ^ 2 * wa2) * (u ^ 6 * wa6)‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ) := by
    apply hle14
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      hn4, mul_pow, mul_pow, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, show 2 * 12 = 12 * 2 by norm_num, show 6 * 12 = 12 * 6 by norm_num,
      pow_mul, pow_mul, hu_pow12]
    have h1 : ‖wa2‖ ^ 12 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha2
    have h2 : ‖wa6‖ ^ 12 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha6
    have hA : ((2 : ℝ) ^ (-7 : ℤ)) ^ 2 * ‖wa2‖ ^ 12 ≤ ((2 : ℝ) ^ (-7 : ℤ)) ^ 2 :=
      mul_le_of_le_one_right (by positivity) h1
    have hB : ((2 : ℝ) ^ (-7 : ℤ)) ^ 6 * ‖wa6‖ ^ 12 ≤ ((2 : ℝ) ^ (-7 : ℤ)) ^ 6 :=
      mul_le_of_le_one_right (by positivity) h2
    have hAB : (((2 : ℝ) ^ (-2 : ℤ)) ^ 12 * (((2 : ℝ) ^ (-7 : ℤ)) ^ 2 * ‖wa2‖ ^ 12)) *
        (((2 : ℝ) ^ (-7 : ℤ)) ^ 6 * ‖wa6‖ ^ 12) ≤
        (((2 : ℝ) ^ (-2 : ℤ)) ^ 12 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 2) * ((2 : ℝ) ^ (-7 : ℤ)) ^ 6 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hB (by positivity) (by positivity)
    exact hAB.trans (by norm_num)
  have hmax : ∀ {a b : K} {M : ℝ}, ‖a‖ ^ 3 ≤ M → ‖b‖ ^ 3 ≤ M → ‖a + b‖ ^ 3 ≤ M := fun {a b M} ha hb => by
    calc ‖a + b‖ ^ 3 ≤ (max ‖a‖ ‖b‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (norm_K_nonarch a b) 3
      _ = max (‖a‖ ^ 3) (‖b‖ ^ 3) := by
        rcases le_total ‖a‖ ‖b‖ with h | h
        · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 3)]
        · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 3)]
      _ ≤ M := max_le ha hb
  have hmax_sub : ∀ {a b : K} {M : ℝ}, ‖a‖ ^ 3 ≤ M → ‖b‖ ^ 3 ≤ M → ‖a - b‖ ^ 3 ≤ M :=
    fun {a b M} ha hb => by rw [sub_eq_add_neg]; exact hmax ha (by simpa [norm_neg] using hb)
  have h3f : ‖3 * fX‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ) := by
    rw [hpsi]
    exact hmax_sub (hmax (hmax (hmax hb1 hb2) hb3) hb4) hb5
  rwa [norm_mul, hn3, one_mul] at h3f

private lemma curveP2_good_Z_pow4 {K : IntermediateField ℚ_[2] (PadicAlgCl 2)} {X : K}
    (hX_pow2 : ‖X‖ ^ 2 = (2 : ℝ) ^ (-1 : ℤ))
    (hfX_bound : ‖X ^ 4 - 212 * X ^ 3 + 17172 * X ^ 2 - 606744 * X + 7584300‖ ^ 3 ≤
      (2 : ℝ) ^ (-14 : ℤ)) :
    ‖X ^ 2 + 2 * X + 2‖ ^ 4 = (2 : ℝ) ^ (-7 : ℤ) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  set fX : K := X ^ 4 - 212 * X ^ 3 + 17172 * X ^ 2 - 606744 * X + 7584300
  set Z : K := X ^ 2 + 2 * X + 2
  have hfid : fX = Z ^ 2 - 216 * X * Z + 17596 * Z - 641512 * X + 7549104 := by
    simp only [fX, Z]; ring
  have hn216 : ‖(216 : K)‖ = (2 : ℝ) ^ (-3 : ℤ) := by
    simpa using norm_K2_nat (K := K) 216 3 27 rfl (by norm_num)
  have hn17596 : ‖(17596 : K)‖ = (2 : ℝ) ^ (-2 : ℤ) := by
    simpa using norm_K2_nat (K := K) 17596 2 4399 rfl (by norm_num)
  have hn641512 : ‖(641512 : K)‖ = (2 : ℝ) ^ (-3 : ℤ) := by
    simpa using norm_K2_nat (K := K) 641512 3 80189 rfl (by norm_num)
  have hn7549104 : ‖(7549104 : K)‖ = (2 : ℝ) ^ (-4 : ℤ) := by
    simpa using norm_K2_nat (K := K) 7549104 4 471819 rfl (by norm_num)
  have h641X : ‖641512 * X‖ ^ 2 = (2 : ℝ) ^ (-7 : ℤ) := by
    rw [norm_mul, mul_pow, hn641512, hX_pow2]; norm_num
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hZ2_lt : ‖Z ^ 2‖ < ‖641512 * X‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 2), norm_pow, ← pow_mul, h641X]; exact hlt
    have hZ_lt_1 : ‖Z‖ < 1 :=
      real_lt_one_of_pow_lt_one (norm_nonneg _) (by norm_num : 0 < 4) (hlt.trans (by norm_num))
    have h17596_lt : ‖17596 * Z‖ < ‖641512 * X‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 4), norm_mul, mul_pow, hn17596,
        show ‖641512 * X‖ ^ 4 = (‖641512 * X‖ ^ 2) ^ 2 by ring, h641X]
      exact (mul_lt_mul_of_pos_left hlt (by positivity)).trans (by norm_num)
    have h216_lt : ‖216 * X * Z‖ < ‖641512 * X‖ := by
      rw [norm_mul, norm_mul, norm_mul, hn216, hn641512]
      have hXpos : 0 < ‖X‖ := by
        by_contra h0; push_neg at h0
        have : ‖X‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [this] at hX_pow2; norm_num at hX_pow2
      exact mul_lt_of_lt_one_right (by positivity) hZ_lt_1
    have h7549_lt : ‖(7549104 : K)‖ < ‖641512 * X‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 2), hn7549104, h641X]; norm_num
    have hrest : ‖Z ^ 2 - 216 * X * Z + 17596 * Z + 7549104‖ < ‖641512 * X‖ :=
      (norm_K_nonarch _ _).trans_lt (max_lt
        ((norm_K_nonarch _ _).trans_lt (max_lt
          ((norm_K_sub_le _ _).trans_lt (max_lt hZ2_lt h216_lt)) h17596_lt)) h7549_lt)
    have hfX_eq : ‖fX‖ = ‖641512 * X‖ := by
      have hrew : fX = -(641512 * X) + (Z ^ 2 - 216 * X * Z + 17596 * Z + 7549104) := by
        rw [hfid]; ring
      rw [hrew, norm_K_add_eq_left (by simpa [norm_neg] using hrest), norm_neg]
    have h6 : (‖fX‖ ^ 3) ^ 2 = (‖fX‖ ^ 2) ^ 3 := by ring
    rw [hfX_eq, h641X] at h6
    have h6le : (‖fX‖ ^ 3) ^ 2 ≤ ((2 : ℝ) ^ (-14 : ℤ)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hfX_bound 2
    rw [hfX_eq] at h6le
    have : ((2 : ℝ) ^ (-7 : ℤ)) ^ 3 ≤ ((2 : ℝ) ^ (-14 : ℤ)) ^ 2 := by linarith
    norm_num at this
  · have hZ_pos : 0 < ‖Z‖ := by
      by_contra h0; push_neg at h0
      have : ‖Z‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [this] at hgt; norm_num at hgt
    have hZ_gt_2m2 : (2 : ℝ) ^ (-2 : ℤ) < ‖Z‖ := by
      by_contra hle; push_neg at hle
      have h4 : ‖Z‖ ^ 4 ≤ ((2 : ℝ) ^ (-2 : ℤ)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hle 4
      have : (2 : ℝ) ^ (-7 : ℤ) < ((2 : ℝ) ^ (-2 : ℤ)) ^ 4 := lt_of_lt_of_le hgt h4
      norm_num at this
    have h641_lt : ‖641512 * X‖ < ‖Z ^ 2‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 2), norm_pow, ← pow_mul, h641X]; exact hgt
    have h7549_lt : ‖(7549104 : K)‖ < ‖Z ^ 2‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 2), hn7549104, norm_pow, ← pow_mul]
      exact lt_trans (by norm_num) hgt
    have h17596_lt : ‖17596 * Z‖ < ‖Z ^ 2‖ := by
      rw [norm_mul, hn17596, norm_pow, sq]
      exact mul_lt_mul_of_pos_right hZ_gt_2m2 hZ_pos
    have h216_lt : ‖216 * X * Z‖ < ‖Z ^ 2‖ := by
      rw [norm_mul, norm_mul, hn216, norm_pow, sq]
      have hXlt : ‖X‖ < 1 :=
        real_lt_one_of_pow_lt_one (norm_nonneg _) (by norm_num : 0 < 2) (by rw [hX_pow2]; norm_num)
      have h1 : (2 : ℝ) ^ (-3 : ℤ) * ‖X‖ < (2 : ℝ) ^ (-2 : ℤ) :=
        (mul_lt_of_lt_one_right (by positivity) hXlt).trans (by norm_num)
      exact mul_lt_mul_of_pos_right (h1.trans hZ_gt_2m2) hZ_pos
    have hrest : ‖-216 * X * Z + 17596 * Z - 641512 * X + 7549104‖ < ‖Z ^ 2‖ :=
      (norm_K_nonarch _ _).trans_lt (max_lt
        ((norm_K_sub_le _ _).trans_lt (max_lt
          ((norm_K_nonarch _ _).trans_lt (max_lt (by simpa [neg_mul, norm_neg] using h216_lt) h17596_lt))
          h641_lt)) h7549_lt)
    have hfX_eq : ‖fX‖ = ‖Z ^ 2‖ := by
      have hrew : fX = Z ^ 2 + (-216 * X * Z + 17596 * Z - 641512 * X + 7549104) := by
        rw [hfid]; ring
      rw [hrew, norm_K_add_eq_left hrest]
    have h6 : (‖fX‖ ^ 3) ^ 2 = (‖Z‖ ^ 4) ^ 3 := by rw [hfX_eq, norm_pow]; ring
    have h6le : (‖fX‖ ^ 3) ^ 2 ≤ ((2 : ℝ) ^ (-14 : ℤ)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hfX_bound 2
    have h6gt : ((2 : ℝ) ^ (-7 : ℤ)) ^ 3 < (‖Z‖ ^ 4) ^ 3 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have : ((2 : ℝ) ^ (-7 : ℤ)) ^ 3 < ((2 : ℝ) ^ (-14 : ℤ)) ^ 2 := by linarith
    norm_num at this

private lemma curveP2_good_eight_dvd {K : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] K] {u r t wa6 : K} (ha6 : ‖wa6‖ ≤ 1)
    (hu_pow12 : ‖u‖ ^ 12 = (2 : ℝ) ^ (-7 : ℤ))
    (ht_pow4 : ‖t‖ ^ 4 = (2 : ℝ) ^ (-3 : ℤ))
    (eq_a6 : u ^ 6 * wa6 = r ^ 3 + 159 * r + 5618 - t ^ 2)
    (hX_pow2 : ‖r + 53‖ ^ 2 = (2 : ℝ) ^ (-1 : ℤ))
    (hfX_bound : ‖(r + 53) ^ 4 - 212 * (r + 53) ^ 3 + 17172 * (r + 53) ^ 2 -
      606744 * (r + 53) + 7584300‖ ^ 3 ≤ (2 : ℝ) ^ (-14 : ℤ))
    (hZ_pow4 : ‖(r + 53) ^ 2 + 2 * (r + 53) + 2‖ ^ 4 = (2 : ℝ) ^ (-7 : ℤ)) :
    8 ∣ ramificationIndex K := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  set X : K := r + 53
  set fX : K := X ^ 4 - 212 * X ^ 3 + 17172 * X ^ 2 - 606744 * X + 7584300
  set Z : K := X ^ 2 + 2 * X + 2
  have hn4 : ‖(4 : K)‖ = (2 : ℝ) ^ (-2 : ℤ) := by
    simpa using norm_K2_nat (K := K) 4 2 1 rfl (by norm_num)
  have hn212 : ‖(212 : K)‖ = (2 : ℝ) ^ (-2 : ℤ) := by
    simpa using norm_K2_nat (K := K) 212 2 53 rfl (by norm_num)
  have hn16952 : ‖(16952 : K)‖ = (2 : ℝ) ^ (-3 : ℤ) := by
    simpa using norm_K2_nat (K := K) 16952 3 2119 rfl (by norm_num)
  have hn605888 : ‖(605888 : K)‖ = (2 : ℝ) ^ (-6 : ℤ) := by
    simpa using norm_K2_nat (K := K) 605888 6 9467 rfl (by norm_num)
  have hn6943648 : ‖(6943648 : K)‖ = (2 : ℝ) ^ (-5 : ℤ) := by
    simpa using norm_K2_nat (K := K) 6943648 5 216989 rfl (by norm_num)
  have hZ2_4t2 : ‖Z ^ 2 - 4 * t ^ 2‖ ^ 4 = (2 : ℝ) ^ (-17 : ℤ) := by
    have hid : Z ^ 2 - 4 * t ^ 2 = 212 * X * Z +
        (-16952 * Z + 605888 * X - 6943648 + fX + 4 * (u ^ 6 * wa6)) := by
      have ht2 : t ^ 2 = r ^ 3 + 159 * r + 5618 - u ^ 6 * wa6 := by linear_combination eq_a6
      rw [ht2]
      have hrX : r = X - 53 := by simp [X]
      rw [hrX]
      simp only [fX, Z]; ring
    have h212XZ : ‖212 * X * Z‖ ^ 4 = (2 : ℝ) ^ (-17 : ℤ) := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, hn212,
        show ‖X‖ ^ 4 = (‖X‖ ^ 2) ^ 2 by ring, hX_pow2, hZ_pow4]
      norm_num
    have hlt1 : ‖-16952 * Z‖ < ‖212 * X * Z‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 4), h212XZ, norm_mul, norm_neg, mul_pow, hn16952, hZ_pow4]
      norm_num
    have hlt2 : ‖605888 * X‖ < ‖212 * X * Z‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 4), h212XZ, norm_mul, mul_pow, hn605888,
        show ‖X‖ ^ 4 = (‖X‖ ^ 2) ^ 2 by ring, hX_pow2]
      norm_num
    have hlt3 : ‖(6943648 : K)‖ < ‖212 * X * Z‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 4), h212XZ, hn6943648]
      norm_num
    have hlt4 : ‖fX‖ < ‖212 * X * Z‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 12),
        show ‖fX‖ ^ 12 = (‖fX‖ ^ 3) ^ 4 by ring,
        show ‖212 * X * Z‖ ^ 12 = (‖212 * X * Z‖ ^ 4) ^ 3 by ring, h212XZ]
      calc (‖fX‖ ^ 3) ^ 4 ≤ ((2 : ℝ) ^ (-14 : ℤ)) ^ 4 :=
            pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hfX_bound 4
        _ < ((2 : ℝ) ^ (-17 : ℤ)) ^ 3 := by norm_num
    have hlt5 : ‖4 * (u ^ 6 * wa6)‖ < ‖212 * X * Z‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 4), h212XZ, norm_mul, norm_mul, norm_pow,
        hn4, mul_pow, mul_pow, ← pow_mul, show 6 * 4 = 12 * 2 by norm_num, pow_mul, hu_pow12]
      have h1 : ‖wa6‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha6
      have h2 : ((2 : ℝ) ^ (-2 : ℤ)) ^ 4 * (((2 : ℝ) ^ (-7 : ℤ)) ^ 2 * ‖wa6‖ ^ 4) ≤
          ((2 : ℝ) ^ (-2 : ℤ)) ^ 4 * ((2 : ℝ) ^ (-7 : ℤ)) ^ 2 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h1) (by positivity)
      exact h2.trans_lt (by norm_num)
    have hrest : ‖-16952 * Z + 605888 * X - 6943648 + fX + 4 * (u ^ 6 * wa6)‖ < ‖212 * X * Z‖ :=
      (norm_K_nonarch _ _).trans_lt (max_lt
        ((norm_K_nonarch _ _).trans_lt (max_lt
          ((norm_K_sub_le _ _).trans_lt (max_lt
            ((norm_K_nonarch _ _).trans_lt (max_lt hlt1 hlt2)) hlt3)) hlt4)) hlt5)
    rw [hid, norm_K_add_eq_left hrest, h212XZ]
  set δ : K := Z - 2 * t
  have hδ_pow8 : ‖δ‖ ^ 8 = (2 : ℝ) ^ (-17 : ℤ) := by
    have hfac : Z ^ 2 - 4 * t ^ 2 = δ ^ 2 + 4 * t * δ := by simp only [δ]; ring
    have h4t : ‖4 * t‖ ^ 4 = (2 : ℝ) ^ (-11 : ℤ) := by
      rw [norm_mul, mul_pow, hn4, ht_pow4]; norm_num
    have hδ_gt : ‖4 * t‖ < ‖δ‖ := by
      by_contra hle; push_neg at hle
      have h1 : ‖δ ^ 2‖ ^ 4 ≤ (2 : ℝ) ^ (-22 : ℤ) := by
        rw [norm_pow, ← pow_mul, show 2 * 4 = 4 * 2 by norm_num, pow_mul]
        have : ‖δ‖ ^ 4 ≤ ‖4 * t‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hle 4
        rw [h4t] at this
        calc (‖δ‖ ^ 4) ^ 2 ≤ ((2 : ℝ) ^ (-11 : ℤ)) ^ 2 := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) this 2
          _ = (2 : ℝ) ^ (-22 : ℤ) := by norm_num
      have h2 : ‖4 * t * δ‖ ^ 4 ≤ (2 : ℝ) ^ (-22 : ℤ) := by
        rw [norm_mul, mul_pow, h4t]
        have hδ4 : ‖δ‖ ^ 4 ≤ (2 : ℝ) ^ (-11 : ℤ) := h4t ▸ pow_le_pow_left₀ (norm_nonneg _) hle 4
        exact (mul_le_mul_of_nonneg_left hδ4 (by positivity)).trans (by norm_num)
      have h3 : ‖Z ^ 2 - 4 * t ^ 2‖ ^ 4 ≤ (2 : ℝ) ^ (-22 : ℤ) := by
        rw [hfac]
        calc ‖δ ^ 2 + 4 * t * δ‖ ^ 4 ≤ (max ‖δ ^ 2‖ ‖4 * t * δ‖) ^ 4 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_K_nonarch _ _) 4
          _ = max (‖δ ^ 2‖ ^ 4) (‖4 * t * δ‖ ^ 4) := by
              rcases le_total ‖δ ^ 2‖ ‖4 * t * δ‖ with h | h
              · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 4)]
              · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 4)]
          _ ≤ (2 : ℝ) ^ (-22 : ℤ) := max_le h1 h2
      rw [hZ2_4t2] at h3; norm_num at h3
    have hδ_pos : 0 < ‖δ‖ := lt_of_le_of_lt (norm_nonneg _) hδ_gt
    have hlt : ‖4 * t * δ‖ < ‖δ ^ 2‖ := by
      rw [norm_mul, norm_pow, sq]; exact mul_lt_mul_of_pos_right hδ_gt hδ_pos
    have hnorm : ‖Z ^ 2 - 4 * t ^ 2‖ = ‖δ ^ 2‖ := by rw [hfac, norm_K_add_eq_left hlt]
    rw [hnorm, norm_pow, ← pow_mul] at hZ2_4t2
    exact hZ2_4t2
  have hδ_ne : δ ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hδ_pow8; norm_num at hδ_pow8
  exact coprime_dvd_ramificationIndex_of_norm_pow hδ_ne (by norm_num) (by decide) hδ_pow8

private lemma curveP2_dvd_24
    (K : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] K]
    (W : WeierstrassCurve K) (hgood : IsGoodModel curveP2 W) :
    24 ∣ ramificationIndex K := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : curveP2.IsElliptic := curveP2_invariants.2.2.1
  have hj32 : curveP2.j = 32 := curveP2_invariants.2.2.2
  have hΔ_val : curveP2.Δ = -13892010624 := curveP2_invariants.1
  have hv2_j : padicValRat 2 curveP2.j = 5 := by
    rw [hj32, show (32 : ℚ) = ((2 ^ 5 * 1 : ℕ) : ℚ) by norm_num]
    exact padicValRat_nat_pow_mul 2 (by norm_num)
  have hv2_Δ : padicValRat 2 curveP2.Δ = 7 := by
    rw [hΔ_val, show (-13892010624 : ℚ) = -((2 ^ 7 * 108531333 : ℕ) : ℚ) by norm_num]
    exact padicValRat_int_neg_nat_pow_mul 2 (by norm_num)
  have hn2 : ‖(2 : K)‖ = (2 : ℝ)⁻¹ := by simpa using norm_K_p K
  have hn3 : ‖(3 : K)‖ = 1 := by
    simpa using norm_K_natCast_eq_one (p := 2) (K := K) (by norm_num : ¬ 2 ∣ 3)
  have hn106 : ‖(106 : K)‖ = (2 : ℝ) ^ (-1 : ℤ) := by
    simpa using norm_K2_nat (K := K) 106 1 53 rfl (by norm_num)
  rcases hgood with ⟨⟨C, hCW⟩, hInt, hΔW⟩
  rcases hInt with ⟨ha1, ha2, ha3, ha4, ha6⟩
  set u : K := (C.u : K)
  set r : K := C.r
  set s : K := C.s
  set t : K := C.t
  have hu_ne : u ≠ 0 := C.u.ne_zero
  -- Step 1: ‖u‖^12 = 2^{-7}, hence 12 | e
  have hu_pow12 : ‖u‖ ^ 12 = (2 : ℝ) ^ (-7 : ℤ) := by
    have hΔ_rel : W.Δ = (C.u⁻¹ : K) ^ 12 * (curveP2.Δ : K) := by
      rw [hCW, WeierstrassCurve.variableChange_Δ]; simp [WeierstrassCurve.baseChange]
    have h1 : ‖W.Δ‖ = ‖(C.u⁻¹ : K)‖ ^ 12 * ‖(curveP2.Δ : K)‖ := by rw [hΔ_rel, norm_mul, norm_pow]
    rw [hΔW, norm_K_ratCast_eq_zpow (by rw [hΔ_val]; norm_num), hv2_Δ,
      show (C.u⁻¹ : K) = u⁻¹ from rfl, norm_inv, inv_pow] at h1
    have hpos : ‖u‖ ^ 12 ≠ 0 := pow_ne_zero 12 (norm_ne_zero_iff.mpr hu_ne)
    field_simp at h1
    norm_num at h1 ⊢
    linarith
  have h12_dvd : 12 ∣ ramificationIndex K :=
    coprime_dvd_ramificationIndex_of_norm_pow hu_ne (by norm_num) (by decide) hu_pow12
  -- Step 2: ‖W.a₁‖^12 = 2^{-5}, from p2_j_formula
  have h2seg_ex : ∃ e₁ : ℕ, IsTwoSegmentModel K W e₁ := by
    rw [(p2_j_formula curveP2 K W ⟨⟨C, hCW⟩, ⟨ha1, ha2, ha3, ha4, ha6⟩, hΔW⟩).1]
    exact ⟨by rw [hj32]; norm_num, by omega, by omega⟩
  obtain ⟨e₁, he1_mod⟩ := h2seg_ex
  have hrel12 : 12 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * 5 := by
    have := (p2_j_formula curveP2 K W ⟨⟨C, hCW⟩, ⟨ha1, ha2, ha3, ha4, ha6⟩, hΔW⟩).2 e₁ he1_mod
    rwa [hv2_j] at this
  have ha1_val : normVal K W.a₁ = (e₁ : ℤ) := by
    have := he1_mod.1; rwa [mulSeries_coeff_two, normVal_neg] at this
  have ha1_pow12 : ‖W.a₁‖ ^ 12 = (2 : ℝ) ^ (-5 : ℤ) := by
    have ha1_ne := normVal_eq_coe_ne_zero ha1_val
    have hpow := (normVal_eq_coe_iff ha1_ne (e₁ : ℤ)).mp ha1_val
    apply pow_eq_pow_of_nonneg (pow_nonneg (norm_nonneg _) 12) (by positivity) (ramificationIndex_pos K)
    rw [← pow_mul, mul_comm 12, pow_mul, hpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1; push_cast; linarith
  -- Step 3: Coordinate-change equations
  have hu_inv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu_ne
  have eq_a1 : u * W.a₁ = 2 * s := by
    have h := congr_arg WeierstrassCurve.a₁ hCW
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, curveP2, map_zero, zero_add, Units.val_inv_eq_inv_val] at h
    change W.a₁ = u⁻¹ * (2 * s) at h
    linear_combination u * h + 2 * s * hu_inv
  have eq_a2 : u ^ 2 * W.a₂ = 3 * r - s ^ 2 := by
    have h := congr_arg WeierstrassCurve.a₂ hCW
    simp only [WeierstrassCurve.variableChange_a₂, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, curveP2, map_zero, mul_zero, sub_zero,
      zero_add, Units.val_inv_eq_inv_val] at h
    change W.a₂ = (u⁻¹) ^ 2 * (3 * r - s ^ 2) at h
    have hu2 : u ^ 2 * (u⁻¹) ^ 2 = 1 := by rw [← mul_pow, hu_inv, one_pow]
    linear_combination u ^ 2 * h + (3 * r - s ^ 2) * hu2
  have eq_a3 : u ^ 3 * W.a₃ = 2 * t := by
    have h := congr_arg WeierstrassCurve.a₃ hCW
    simp only [WeierstrassCurve.variableChange_a₃, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₁, curveP2, map_zero, mul_zero, zero_add,
      Units.val_inv_eq_inv_val] at h
    change W.a₃ = (u⁻¹) ^ 3 * (2 * t) at h
    have hu3 : u ^ 3 * (u⁻¹) ^ 3 = 1 := by rw [← mul_pow, hu_inv, one_pow]
    linear_combination u ^ 3 * h + 2 * t * hu3
  have eq_a4 : u ^ 4 * W.a₄ = 3 * r ^ 2 + 159 - 2 * s * t := by
    have h := congr_arg WeierstrassCurve.a₄ hCW
    simp only [WeierstrassCurve.variableChange_a₄, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₁, curveP2, map_zero, mul_zero, sub_zero, add_zero, map_ofNat,
      Units.val_inv_eq_inv_val] at h
    change W.a₄ = (u⁻¹) ^ 4 * (159 + 3 * r ^ 2 - 2 * s * t) at h
    have hu4 : u ^ 4 * (u⁻¹) ^ 4 = 1 := by rw [← mul_pow, hu_inv, one_pow]
    linear_combination u ^ 4 * h + (3 * r ^ 2 + 159 - 2 * s * t) * hu4
  have eq_a6 : u ^ 6 * W.a₆ = r ^ 3 + 159 * r + 5618 - t ^ 2 := by
    have h := congr_arg WeierstrassCurve.a₆ hCW
    simp only [WeierstrassCurve.variableChange_a₆, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₆, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, curveP2, map_zero, mul_zero, sub_zero,
      add_zero, map_ofNat, Units.val_inv_eq_inv_val] at h
    change W.a₆ = (u⁻¹) ^ 6 * (5618 + r * 159 + r ^ 3 - t ^ 2) at h
    have hu6 : u ^ 6 * (u⁻¹) ^ 6 = 1 := by rw [← mul_pow, hu_inv, one_pow]
    linear_combination u ^ 6 * h + (r ^ 3 + 159 * r + 5618 - t ^ 2) * hu6
  -- Step 4: ‖s‖ = 1, ‖r‖ = 1, ‖W.a₃‖ = 1, ‖t‖^4 = 2^{-3}
  have hs_norm : ‖s‖ = 1 := by
    apply pow_eq_pow_of_nonneg (norm_nonneg s) zero_le_one (by norm_num : 0 < 12)
    have h1 : ‖(2 : K)‖ ^ 12 * ‖s‖ ^ 12 = ‖u‖ ^ 12 * ‖W.a₁‖ ^ 12 := by
      rw [← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul, eq_a1]
    rw [hn2, hu_pow12, ha1_pow12] at h1
    norm_num at h1 ⊢; linarith
  have hr_norm : ‖r‖ = 1 := by
    have h3r : 3 * r = s ^ 2 + u ^ 2 * W.a₂ := by linear_combination -eq_a2
    have hu2_lt : ‖u ^ 2 * W.a₂‖ < 1 := by
      rw [norm_mul, norm_pow]
      have hu2 : ‖u‖ ^ 2 < 1 :=
        real_lt_one_of_pow_lt_one (sq_nonneg _) (by norm_num : 0 < 6)
          (by rw [show (‖u‖ ^ 2) ^ 6 = ‖u‖ ^ 12 by ring, hu_pow12]; norm_num)
      exact (mul_le_of_le_one_right (sq_nonneg _) ha2).trans_lt hu2
    have hs2 : ‖s ^ 2‖ = 1 := by rw [norm_pow, hs_norm, one_pow]
    have h3r_norm : ‖3 * r‖ = 1 := by
      rw [h3r, norm_K_add_eq_left (hs2.symm ▸ hu2_lt), hs2]
    rwa [norm_mul, hn3, one_mul] at h3r_norm
  have ha1_lt : ‖W.a₁‖ < 1 :=
    real_lt_one_of_pow_lt_one (norm_nonneg _) (by norm_num : 0 < 12) (by rw [ha1_pow12]; norm_num)
  have ha3_norm : ‖W.a₃‖ = 1 := curveP2_good_a3_norm ⟨ha1, ha2, ha3, ha4, ha6⟩ hΔW ha1_lt
  have ht_pow4 : ‖t‖ ^ 4 = (2 : ℝ) ^ (-3 : ℤ) := by
    have h1 : (‖(2 : K)‖ * ‖t‖) ^ 4 = (‖u‖ ^ 3 * ‖W.a₃‖) ^ 4 := by
      rw [← norm_mul, ← eq_a3, norm_mul, norm_pow]
    rw [mul_pow, mul_pow, ← pow_mul, hn2, ha3_norm, one_pow, mul_one,
      show 3 * 4 = 12 by norm_num, hu_pow12] at h1
    norm_num at h1 ⊢; linarith
  -- Step 5: ‖r^2 + 53‖^4 = 2^{-7}, ‖X‖^2 = 2^{-1} where X = r + 53
  have hr2_53 : ‖r ^ 2 + 53‖ ^ 4 = (2 : ℝ) ^ (-7 : ℤ) := by
    have heq : 3 * (r ^ 2 + 53) = 2 * s * t + u ^ 4 * W.a₄ := by linear_combination -eq_a4
    have h2st : ‖2 * s * t‖ ^ 4 = (2 : ℝ) ^ (-7 : ℤ) := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, hn2, hs_norm, one_pow, mul_one, ht_pow4]
      norm_num
    have hu4a4 : ‖u ^ 4 * W.a₄‖ ^ 4 < (2 : ℝ) ^ (-7 : ℤ) := by
      have h3 : (‖u ^ 4 * W.a₄‖ ^ 4) ^ 3 ≤ (2 : ℝ) ^ (-28 : ℤ) := by
        rw [norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          show 4 * 4 * 3 = 12 * 4 by norm_num, show 4 * 3 = 12 by norm_num, pow_mul, hu_pow12]
        have h1 : ‖W.a₄‖ ^ 12 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha4
        exact (mul_le_of_le_one_right (by positivity) h1).trans (by norm_num)
      by_contra hge; push_neg at hge
      have h3' : ((2 : ℝ) ^ (-7 : ℤ)) ^ 3 ≤ (‖u ^ 4 * W.a₄‖ ^ 4) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hge 3
      have : ((2 : ℝ) ^ (-7 : ℤ)) ^ 3 ≤ (2 : ℝ) ^ (-28 : ℤ) := h3'.trans h3
      norm_num at this
    have hlt : ‖u ^ 4 * W.a₄‖ < ‖2 * s * t‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 4), h2st]; exact hu4a4
    have h3norm : ‖3 * (r ^ 2 + 53)‖ = ‖2 * s * t‖ := by
      rw [heq, norm_K_add_eq_left hlt]
    rw [norm_mul, hn3, one_mul] at h3norm
    rw [h3norm, h2st]
  have hX_pow2 : ‖r + 53‖ ^ 2 = (2 : ℝ) ^ (-1 : ℤ) := by
    have heq : 106 * (r + 53) = t ^ 2 + (u ^ 6 * W.a₆ - r * (r ^ 2 + 53)) := by
      have : r ^ 3 + 159 * r + 5618 = r * (r ^ 2 + 53) + 106 * (r + 53) := by ring
      linear_combination this.symm - eq_a6
    have ht2 : ‖t ^ 2‖ ^ 2 = (2 : ℝ) ^ (-3 : ℤ) := by rw [norm_pow, ← pow_mul, ht_pow4]
    have hu6 : ‖u ^ 6 * W.a₆‖ ^ 2 < (2 : ℝ) ^ (-3 : ℤ) := by
      rw [norm_mul, norm_pow, mul_pow, ← pow_mul, hu_pow12]
      have h1 : ‖W.a₆‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ha6
      exact (mul_le_of_le_one_right (by positivity) h1).trans_lt (by norm_num)
    have hrr : ‖r * (r ^ 2 + 53)‖ ^ 2 < (2 : ℝ) ^ (-3 : ℤ) := by
      rw [norm_mul, hr_norm, one_mul]
      have hsq : (‖r ^ 2 + 53‖ ^ 2) ^ 2 < ((2 : ℝ) ^ (-3 : ℤ)) ^ 2 := by
        rw [← pow_mul, hr2_53]; norm_num
      by_contra hge; push_neg at hge
      exact not_le.mpr hsq (pow_le_pow_left₀ (by positivity) hge 2)
    have hlt1 : ‖u ^ 6 * W.a₆‖ < ‖t ^ 2‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 2), ht2]; exact hu6
    have hlt2 : ‖r * (r ^ 2 + 53)‖ < ‖t ^ 2‖ := by
      rw [norm_pow_lt_iff (by norm_num : 0 < 2), ht2]; exact hrr
    have hsub_lt : ‖u ^ 6 * W.a₆ - r * (r ^ 2 + 53)‖ < ‖t ^ 2‖ :=
      (norm_K_sub_le _ _).trans_lt (max_lt hlt1 hlt2)
    have h106X : ‖106 * (r + 53)‖ = ‖t ^ 2‖ := by rw [heq, norm_K_add_eq_left hsub_lt]
    have hsq : (‖(106 : K)‖ * ‖r + 53‖) ^ 2 = ‖t ^ 2‖ ^ 2 := by rw [← norm_mul, h106X]
    rw [mul_pow, hn106, ht2] at hsq
    norm_num at hsq ⊢; linarith
  have hfX_bound := curveP2_good_fX_bound ha2 ha4 ha6 hu_pow12 hr_norm ht_pow4 hr2_53 eq_a2 eq_a4 eq_a6
  have hZ_pow4 := curveP2_good_Z_pow4 hX_pow2 hfX_bound
  have h8_dvd := curveP2_good_eight_dvd ha6 hu_pow12 ht_pow4 eq_a6 hX_pow2 hfX_bound hZ_pow4
  have hlcm : Nat.lcm 12 8 ∣ ramificationIndex K := Nat.lcm_dvd h12_dvd h8_dvd
  simpa [show Nat.lcm 12 8 = 24 by decide] using hlcm

private lemma norm_lt_one_of_curveP2_poly {K : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    {w : K} (hpoly : w ^ 4 - 72 * w ^ 3 + 1728 * w ^ 2 - 13856 * w + 864 = 0) :
    ‖w‖ < 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  by_contra hge; push_neg at hge
  have h72 : ‖(72 : K)‖ < 1 := by
    have := norm_K_intCast_eq_zpow (p := 2) (K := K) (n := 72) (by norm_num)
    have hv : padicValInt 2 72 = 3 := by
      change padicValNat 2 72 = 3
      rw [show (72 : ℕ) = 2 ^ 3 * 9 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    rw [show (72 : K) = ((72 : ℤ) : K) by norm_num, this, hv]; norm_num
  have h1728 : ‖(1728 : K)‖ < 1 := by
    have := norm_K_intCast_eq_zpow (p := 2) (K := K) (n := 1728) (by norm_num)
    have hv : padicValInt 2 1728 = 6 := by
      change padicValNat 2 1728 = 6
      rw [show (1728 : ℕ) = 2 ^ 6 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    rw [show (1728 : K) = ((1728 : ℤ) : K) by norm_num, this, hv]; norm_num
  have h13856 : ‖(13856 : K)‖ < 1 := by
    have := norm_K_intCast_eq_zpow (p := 2) (K := K) (n := 13856) (by norm_num)
    have hv : padicValInt 2 13856 = 5 := by
      change padicValNat 2 13856 = 5
      rw [show (13856 : ℕ) = 2 ^ 5 * 433 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    rw [show (13856 : K) = ((13856 : ℤ) : K) by norm_num, this, hv]; norm_num
  have h864 : ‖(864 : K)‖ < 1 := by
    have := norm_K_intCast_eq_zpow (p := 2) (K := K) (n := 864) (by norm_num)
    have hv : padicValInt 2 864 = 5 := by
      change padicValNat 2 864 = 5
      rw [show (864 : ℕ) = 2 ^ 5 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero]
    rw [show (864 : K) = ((864 : ℤ) : K) by norm_num, this, hv]; norm_num
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le zero_lt_one hge
  have hw1 : ‖w‖ ≤ ‖w‖ ^ 4 := by
    simpa [pow_one] using pow_le_pow_right₀ hge (by norm_num : 1 ≤ 4)
  have hw2 : ‖w‖ ^ 2 ≤ ‖w‖ ^ 4 := pow_le_pow_right₀ hge (by norm_num : 2 ≤ 4)
  have hw3 : ‖w‖ ^ 3 ≤ ‖w‖ ^ 4 := pow_le_pow_right₀ hge (by norm_num : 3 ≤ 4)
  have hw4 : 1 ≤ ‖w‖ ^ 4 := one_le_pow₀ hge
  have ht1 : ‖-72 * w ^ 3‖ < ‖w ^ 4‖ := by
    rw [norm_mul, norm_neg, norm_pow, norm_pow]
    calc ‖(72 : K)‖ * ‖w‖ ^ 3 < 1 * ‖w‖ ^ 3 :=
          mul_lt_mul_of_pos_right h72 (pow_pos hw_pos 3)
      _ = ‖w‖ ^ 3 := one_mul _
      _ ≤ ‖w‖ ^ 4 := hw3
  have ht2 : ‖1728 * w ^ 2‖ < ‖w ^ 4‖ := by
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖(1728 : K)‖ * ‖w‖ ^ 2 < 1 * ‖w‖ ^ 2 :=
          mul_lt_mul_of_pos_right h1728 (pow_pos hw_pos 2)
      _ = ‖w‖ ^ 2 := one_mul _
      _ ≤ ‖w‖ ^ 4 := hw2
  have ht3 : ‖13856 * w‖ < ‖w ^ 4‖ := by
    rw [norm_mul, norm_pow]
    calc ‖(13856 : K)‖ * ‖w‖ < 1 * ‖w‖ := mul_lt_mul_of_pos_right h13856 hw_pos
      _ = ‖w‖ := one_mul _
      _ ≤ ‖w‖ ^ 4 := hw1
  have ht4 : ‖(864 : K)‖ < ‖w ^ 4‖ := by
    rw [norm_pow]; exact lt_of_lt_of_le h864 hw4
  have htail : ‖-72 * w ^ 3 + 1728 * w ^ 2 - 13856 * w + 864‖ < ‖w ^ 4‖ :=
    (norm_K_nonarch _ _).trans_lt (max_lt
      ((norm_K_sub_le _ _).trans_lt (max_lt
        ((norm_K_nonarch _ _).trans_lt (max_lt ht1 ht2)) ht3)) ht4)
  have h0 : ‖w ^ 4‖ = 0 := by
    have hrew : w ^ 4 + (-72 * w ^ 3 + 1728 * w ^ 2 - 13856 * w + 864) = 0 := by
      linear_combination hpoly
    rw [← norm_K_add_eq_left htail, hrew, norm_zero]
  rw [norm_pow] at h0; linarith

private lemma curveP2_exists_minimal :
    ∃ (K : IntermediateField ℚ_[2] (PadicAlgCl 2)) (_ : FiniteDimensional ℚ_[2] K)
      (W : WeierstrassCurve K),
      IsMinimalGoodExtension 2 K curveP2 ∧ IsGoodModel curveP2 W ∧
      Module.finrank ℚ_[2] K = 24 ∧
      ramificationIndex K = 24 ∧ ¬ (ramificationIndex K ∣ 12) ∧
      IsTwoSegmentModel K W 10 ∧ (10 ∉ ({1, 2, 4} : Finset ℕ)) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : curveP2.IsElliptic := curveP2_invariants.2.2.1
  have hj32 : curveP2.j = 32 := curveP2_invariants.2.2.2
  -- Build K = Q_2(r, t, u) of degree <= 24 inside PadicAlgCl 2
  -- 1. r is a root of psi_3(x) = 3 x^4 + 954 x^2 + 67416 x - 25281
  let psi3 : Polynomial ℚ_[2] :=
    Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C 954 * Polynomial.X ^ 2 +
    Polynomial.C 67416 * Polynomial.X - Polynomial.C 25281
  have hpsi3_natDeg : psi3.natDegree = 4 := by
    have hle : psi3.natDegree ≤ 4 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      simp only [psi3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      have h1 : n ≠ 4 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : 1 ≠ n := by omega
      have h4 : n ≠ 0 := by omega
      simp [h1, h2, h3, h4]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by simp [psi3, Polynomial.coeff_X_pow]))
  have hpsi3_ne : psi3 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hpsi3_natDeg; norm_num at hpsi3_natDeg
  have hpsi3_deg : (psi3.map (algebraMap ℚ_[2] (PadicAlgCl 2))).natDegree = 4 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[2] _).injective, hpsi3_natDeg]
  obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root (psi3.map (algebraMap ℚ_[2] (PadicAlgCl 2)))
    (by intro h0; have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega)
  have hr_eq : 3 * r ^ 4 + 954 * r ^ 2 + 67416 * r - 25281 = 0 := by
    have h := hr_root
    simp only [psi3, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_sub,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Polynomial.eval₂_X] at h
    simpa only [map_ofNat] using h
  obtain ⟨K1, _, hr_mem1, hK1_fd, hK1_fin⟩ := padicAlgCl_adjoin_le_finrank
    (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2)) r
    (psi3.map (algebraMap ℚ_[2] (⊥ : IntermediateField ℚ_[2] (PadicAlgCl 2))))
    (Polynomial.map_ne_zero hpsi3_ne)
    (by
      rw [Polynomial.map_map]
      exact hr_root)
  haveI : FiniteDimensional ℚ_[2] K1 := hK1_fd
  have hK1_fin4 : Module.finrank ℚ_[2] K1 ≤ 4 := by
    rw [IntermediateField.finrank_bot, one_mul,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[2] _).injective, hpsi3_natDeg] at hK1_fin
    exact hK1_fin
  -- 2. t^2 = r^3 + 159 r + 5618
  let r1 : K1 := ⟨r, hr_mem1⟩
  let D1 : K1 := r1 ^ 3 + 159 * r1 + 5618
  let polyT : Polynomial K1 := Polynomial.X ^ 2 - Polynomial.C D1
  have hpolyT_deg : polyT.natDegree = 2 := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hpolyT_ne : polyT ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hpolyT_deg; norm_num at hpolyT_deg
  obtain ⟨t, ht_root⟩ := IsAlgClosed.exists_root (polyT.map (algebraMap K1 (PadicAlgCl 2)))
    (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hpolyT_ne),
        Polynomial.natDegree_map_eq_of_injective (algebraMap K1 _).injective, hpolyT_deg]
      norm_num)
  have ht_eq : t ^ 2 = r ^ 3 + 159 * r + 5618 := by
    have h := ht_root
    simp only [polyT, D1, r1, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h
    push_cast at h
    exact h
  obtain ⟨K2, hK12, ht_mem2, hK2_fd, hK2_fin⟩ := padicAlgCl_adjoin_le_finrank K1 t polyT hpolyT_ne ht_root
  haveI : FiniteDimensional ℚ_[2] K2 := hK2_fd
  have hK2_fin8 : Module.finrank ℚ_[2] K2 ≤ 8 := by
    rw [hpolyT_deg] at hK2_fin; omega
  -- 3. u^3 = 2 t
  let t2 : K2 := ⟨t, ht_mem2⟩
  let polyU : Polynomial K2 := Polynomial.X ^ 3 - Polynomial.C (2 * t2)
  have hpolyU_deg : polyU.natDegree = 3 := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hpolyU_ne : polyU ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hpolyU_deg; norm_num at hpolyU_deg
  obtain ⟨u, hu_root⟩ := IsAlgClosed.exists_root (polyU.map (algebraMap K2 (PadicAlgCl 2)))
    (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hpolyU_ne),
        Polynomial.natDegree_map_eq_of_injective (algebraMap K2 _).injective, hpolyU_deg]
      norm_num)
  have hu_eq : u ^ 3 = 2 * t := by
    have h := hu_root
    simp only [polyU, t2, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_sub,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at h
    push_cast at h
    exact h
  obtain ⟨K, hK23, hu_mem, hK_fd, hK_fin⟩ := padicAlgCl_adjoin_le_finrank K2 u polyU hpolyU_ne hu_root
  haveI : FiniteDimensional ℚ_[2] K := hK_fd
  have hK_fin24 : Module.finrank ℚ_[2] K ≤ 24 := by
    rw [hpolyU_deg] at hK_fin; omega
  -- Elements in K
  let rK : K := ⟨r, hK23 (hK12 hr_mem1)⟩
  let tK : K := ⟨t, hK23 ht_mem2⟩
  let uK : K := ⟨u, hu_mem⟩
  have hrK_eq : 3 * rK ^ 4 + 954 * rK ^ 2 + 67416 * rK - 25281 = 0 :=
    Subtype.ext (by push_cast [rK]; exact hr_eq)
  have htK_eq : tK ^ 2 = rK ^ 3 + 159 * rK + 5618 :=
    Subtype.ext (by push_cast [rK, tK]; exact ht_eq)
  have huK_eq : uK ^ 3 = 2 * tK :=
    Subtype.ext (by push_cast [tK, uK]; exact hu_eq)
  -- Show tK ≠ 0 and uK ≠ 0!
  have hD_prod : 16 * (rK ^ 3 + 159 * rK + 5618) *
      (6 * rK * (3 * rK ^ 2 + 159) - 27 * (rK ^ 3 + 159 * rK + 5618)) = -13892010624 := by
    linear_combination (-48 * rK ^ 2 - 10176) * hrK_eq
  have htK_ne : tK ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at htK_eq
    rw [← htK_eq, mul_zero, zero_mul] at hD_prod
    norm_num at hD_prod
  have huK_ne : uK ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at huK_eq
    exact htK_ne (by linear_combination -huK_eq / 2)
  let sK : K := (3 * rK ^ 2 + 159) / (2 * tK)
  have hsK_sq : sK ^ 2 = 3 * rK := by
    have h2t : (2 * tK) ≠ 0 := mul_ne_zero (by norm_num) htK_ne
    have hnum : (3 * rK ^ 2 + 159) ^ 2 = 12 * rK * (rK ^ 3 + 159 * rK + 5618) := by
      linear_combination -hrK_eq
    dsimp only [sK]
    rw [div_pow, ← htK_eq] at *
    field_simp
    linear_combination hnum - 12 * rK * htK_eq
  have h2st : 2 * sK * tK = 3 * rK ^ 2 + 159 := by
    have h2t : (2 * tK) ≠ 0 := mul_ne_zero (by norm_num) htK_ne
    dsimp only [sK]; field_simp
  let uUnit : Kˣ := Units.mk0 uK huK_ne
  let C : WeierstrassCurve.VariableChange K := ⟨uUnit, rK, sK, tK⟩
  let W : WeierstrassCurve K := C • (curveP2.baseChange K)
  let a1K : K := 2 * sK / uK
  have hW_eq : W = ⟨a1K, 0, 1, 0, 0⟩ := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp only [W, C, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, curveP2, map_zero, zero_add, Units.val_inv_eq_inv_val, a1K]
      change uK⁻¹ * (2 * sK) = 2 * sK / uK; ring
    · simp only [W, C, WeierstrassCurve.variableChange_a₂, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, curveP2, map_zero, mul_zero, sub_zero,
        zero_add, hsK_sq, sub_self, mul_zero]
    · simp only [W, C, WeierstrassCurve.variableChange_a₃, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₁, curveP2, map_zero, mul_zero, zero_add,
        Units.val_inv_eq_inv_val]
      change (uK⁻¹) ^ 3 * (2 * tK) = 1
      rw [← huK_eq]; field_simp
    · simp only [W, C, WeierstrassCurve.variableChange_a₄, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₁, curveP2, map_zero, mul_zero, sub_zero, add_zero, map_ofNat]
      rw [h2st]; ring
    · simp only [W, C, WeierstrassCurve.variableChange_a₆, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₆, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, curveP2, map_zero, mul_zero, sub_zero,
        add_zero, map_ofNat]
      rw [htK_eq]; ring
  -- Check W has norm(a1K) < 1 and norm(W.Δ) = 1!
  have ha1_cube_eq : a1K ^ 3 * (a1K ^ 3 - 24) ^ 3 = 32 * (a1K ^ 3 - 27) := by
    have h1 : W.c₄ = a1K ^ 4 - 24 * a1K := by
      rw [hW_eq]; simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have h2 : W.Δ = a1K ^ 3 - 27 := by
      rw [hW_eq]; simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    haveI : (curveP2.baseChange K).IsElliptic := baseChange_isElliptic curveP2
    haveI : W.IsElliptic := by change (C • (curveP2.baseChange K)).IsElliptic; infer_instance
    have hjW : W.j = 32 := by
      change (C • (curveP2.baseChange K)).j = 32
      rw [WeierstrassCurve.variableChange_j, baseChange_j, hj32]; norm_num
    have hj_mul : W.j * W.Δ = W.c₄ ^ 3 := by
      rw [WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ']
      have : ((W.Δ'⁻¹ : Kˣ) : K) * (W.Δ' : K) = 1 := Units.inv_mul W.Δ'
      linear_combination W.c₄ ^ 3 * this
    rw [hjW, h1, h2] at hj_mul
    linear_combination -hj_mul
  have ha1_lt1 : ‖a1K‖ < 1 := by
    have hpoly : (a1K ^ 3) ^ 4 - 72 * (a1K ^ 3) ^ 3 + 1728 * (a1K ^ 3) ^ 2 -
        13856 * (a1K ^ 3) + 864 = 0 := by linear_combination ha1_cube_eq
    have hw_lt : ‖a1K ^ 3‖ < 1 := norm_lt_one_of_curveP2_poly hpoly
    rw [norm_pow] at hw_lt
    exact real_lt_one_of_pow_lt_one (norm_nonneg _) (by norm_num) hw_lt
  have hW_Δ : ‖W.Δ‖ = 1 := by
    have h2 : W.Δ = (-27 : K) + a1K ^ 3 := by
      rw [hW_eq]; simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    have hn27 : ‖(-27 : K)‖ = 1 := by
      rw [norm_neg]; exact norm_K_natCast_eq_one (by norm_num : ¬ 2 ∣ 27)
    have ha1_3 : ‖a1K ^ 3‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ha1_lt1 (by norm_num)
    rw [h2, norm_K_add_eq_left (hn27.symm ▸ ha1_3), hn27]
  have hW_good : IsGoodModel curveP2 W := by
    refine ⟨⟨C, rfl⟩, ?_, hW_Δ⟩
    rw [hW_eq]; exact ⟨ha1_lt1.le, by simp, by simp, by simp, by simp⟩
  have h24_dvd : 24 ∣ ramificationIndex K := curveP2_dvd_24 K W hW_good
  have he_eq : ramificationIndex K = 24 :=
    le_antisymm ((ramificationIndex_le_finrank K).trans hK_fin24)
      (Nat.le_of_dvd (ramificationIndex_pos K) h24_dvd)
  have hK_min : IsMinimalGoodExtension 2 K curveP2 := by
    refine ⟨⟨W, hW_good⟩, fun L _ ⟨WL, hWL⟩ => ?_⟩
    have h24L : 24 ≤ ramificationIndex L :=
      Nat.le_of_dvd (ramificationIndex_pos L) (curveP2_dvd_24 L WL hWL)
    exact hK_fin24.trans (h24L.trans (ramificationIndex_le_finrank L))
  have hv2_j : padicValRat 2 curveP2.j = 5 := by
    rw [hj32, show (32 : ℚ) = ((2 ^ 5 * 1 : ℕ) : ℚ) by norm_num]
    exact padicValRat_nat_pow_mul 2 (by norm_num)
  have h2seg : IsTwoSegmentModel K W 10 := by
    obtain ⟨e₁, he1⟩ := (p2_j_formula curveP2 K W hW_good).1.mpr
      ⟨by rw [hj32]; norm_num, by omega, by omega⟩
    have hrel := (p2_j_formula curveP2 K W hW_good).2 e₁ he1
    rw [he_eq, hv2_j] at hrel
    have : e₁ = 10 := by omega
    rwa [← this]
  have hfin_eq : Module.finrank ℚ_[2] K = 24 :=
    le_antisymm hK_fin24 (he_eq ▸ ramificationIndex_le_finrank K)
  exact ⟨K, inferInstance, W, hK_min, hW_good, hfin_eq, he_eq, by rw [he_eq]; decide, h2seg, by decide⟩

/-! ### Part 6b: curveP3a (y^2 = x^3 - 67 x - 134/3) at p = 3 -/

private lemma curveP3a_invariants :
    curveP3a.Δ = 18386944 ∧ curveP3a.IsElliptic ∧
    (∀ [curveP3a.IsElliptic], curveP3a.j = 1809) := by
  have hΔ : curveP3a.Δ = 18386944 := by
    simp [curveP3a, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  have hc4 : curveP3a.c₄ = 3216 := by
    simp [curveP3a, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num
  have hEll : curveP3a.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, hΔ]; norm_num
  refine ⟨hΔ, hEll, ?_⟩
  intro _
  rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, hc4, WeierstrassCurve.coe_Δ', hΔ]
  norm_num

private lemma curveP3a_exists_minimal :
    ∃ (K : IntermediateField ℚ_[3] (PadicAlgCl 3)) (_ : FiniteDimensional ℚ_[3] K)
      (W : WeierstrassCurve K),
      IsMinimalGoodExtension 3 K curveP3a ∧ IsGoodModel curveP3a W ∧
      ramificationIndex K = 3 ∧ IsTwoSegmentModel K W 2 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : curveP3a.IsElliptic := curveP3a_invariants.2.1
  have hj : curveP3a.j = 1809 := curveP3a_invariants.2.2
  have hv3_j : padicValRat 3 (curveP3a.j - 1728) = 4 := by
    rw [hj, show (1809 - 1728 : ℚ) = ((3 ^ 4 * 1 : ℕ) : ℚ) by norm_num]
    exact padicValRat_nat_pow_mul 3 (by norm_num)
  -- Lower bound: for ANY good-reduction extension L of curveP3a, 3 | ramificationIndex L!
  have h3_dvd_any : ∀ (L : IntermediateField ℚ_[3] (PadicAlgCl 3)) [FiniteDimensional ℚ_[3] L],
      HasGoodReductionOver 3 L curveP3a → 3 ∣ ramificationIndex L := by
    intro L _ ⟨WL, hWL⟩
    obtain ⟨e₁, he1⟩ := (p3_j_formula curveP3a L WL hWL).1.mpr
      ⟨by rw [hj]; norm_num, by omega, by omega⟩
    have hrel := (p3_j_formula curveP3a L WL hWL).2 e₁ he1
    rw [hv3_j] at hrel
    have : 3 * e₁ = 2 * ramificationIndex L := by omega
    exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 2) ⟨e₁, by linarith⟩
  -- Upper bound: K = Q_3(α) where α^3 - 67 α - 134/3 = 0
  let polyA : Polynomial ℚ_[3] :=
    Polynomial.X ^ 3 - Polynomial.C 67 * Polynomial.X - Polynomial.C ((134 : ℚ_[3]) / 3)
  have hpolyA_deg : polyA.natDegree = 3 := by
    have hle : polyA.natDegree ≤ 3 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      simp only [polyA, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      have h1 : n ≠ 3 := by omega
      have h2 : 1 ≠ n := by omega
      have h3 : n ≠ 0 := by omega
      simp [h1, h2, h3]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by simp [polyA, Polynomial.coeff_X_pow]))
  have hpolyA_ne : polyA ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hpolyA_deg; norm_num at hpolyA_deg
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (polyA.map (algebraMap ℚ_[3] (PadicAlgCl 3)))
    (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hpolyA_ne),
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[3] _).injective, hpolyA_deg]
      norm_num)
  have hα_eq : α ^ 3 - 67 * α - (134 : PadicAlgCl 3) / 3 = 0 := by
    have h := hα_root
    simp only [polyA, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X] at h
    simpa only [map_div₀, map_ofNat] using h
  obtain ⟨K, _, hα_mem, hK_fd, hK_fin⟩ := padicAlgCl_adjoin_le_finrank
    (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) α
    (polyA.map (algebraMap ℚ_[3] (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3))))
    (Polynomial.map_ne_zero hpolyA_ne)
    (by rw [Polynomial.map_map]; exact hα_root)
  haveI : FiniteDimensional ℚ_[3] K := hK_fd
  have hK_fin3 : Module.finrank ℚ_[3] K ≤ 3 := by
    rw [IntermediateField.finrank_bot, one_mul,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[3] _).injective, hpolyA_deg] at hK_fin
    exact hK_fin
  let αK : K := ⟨α, hα_mem⟩
  have hαK_eq : αK ^ 3 - 67 * αK - 134 / 3 = 0 := Subtype.ext (by push_cast [αK]; exact hα_eq)
  have h3norm : ‖(3 : K)‖ = (3 : ℝ)⁻¹ := by simpa using norm_K_p K
  -- Show ‖αK‖^3 = 3 (since ‖134/3‖ = 3 and ‖67‖ = 1)
  have hαK_norm3 : ‖αK‖ ^ 3 = 3 := by
    have hn134_3 : ‖(134 / 3 : K)‖ = 3 := by
      rw [show (134 / 3 : K) = ((134 / 3 : ℚ) : K) by norm_num,
        norm_K_ratCast_eq_zpow (by norm_num : (134 / 3 : ℚ) ≠ 0)]
      have hv : padicValRat 3 (134 / 3 : ℚ) = -1 := by
        rw [padicValRat.div (by norm_num) (by norm_num),
          show (134 : ℚ) = ((3 ^ 0 * 134 : ℕ) : ℚ) by norm_num,
          padicValRat_nat_pow_mul 3 (by norm_num),
          show (3 : ℚ) = ((3 ^ 1 * 1 : ℕ) : ℚ) by norm_num,
          padicValRat_nat_pow_mul 3 (by norm_num)]
        norm_num
      rw [hv]; norm_num
    have hn67 : ‖(67 : K)‖ = 1 := norm_K_natCast_eq_one (by norm_num : ¬ 3 ∣ 67)
    have hgt1 : 1 < ‖αK‖ := by
      by_contra hle; push_neg at hle
      have h1 : ‖αK ^ 3 - 67 * αK‖ ≤ 1 :=
        (norm_K_sub_le _ _).trans (max_le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hle)
          (by rw [norm_mul, hn67, one_mul]; exact hle))
      have heq : αK ^ 3 - 67 * αK = 134 / 3 := by linear_combination hαK_eq
      rw [heq, hn134_3] at h1; norm_num at h1
    have hlt : ‖67 * αK‖ < ‖αK ^ 3‖ := by
      rw [norm_mul, hn67, one_mul, norm_pow]; nlinarith [sq_nonneg ‖αK‖]
    have h3eq : ‖αK ^ 3‖ = ‖(134 / 3 : K)‖ := by
      rw [← norm_K_sub_eq_left hlt, show αK ^ 3 - 67 * αK = 134 / 3 by linear_combination hαK_eq]
    rw [norm_pow, hn134_3] at h3eq; exact h3eq
  let C : WeierstrassCurve.VariableChange K := ⟨1, αK, 0, 0⟩
  let W : WeierstrassCurve K := C • (curveP3a.baseChange K)
  have hW_eq : W = ⟨0, 3 * αK, 0, 3 * αK ^ 2 - 67, 0⟩ := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [W, C, curveP3a, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
    · simp [W, C, curveP3a, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂]
    · simp [W, C, curveP3a, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃]
    · simp [W, C, curveP3a, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄]; ring
    · simp only [W, C, curveP3a, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆,
        WeierstrassCurve.map_a₆, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, map_zero, map_neg, map_div₀, map_ofNat,
        inv_one, Units.val_one, one_pow, one_mul, mul_zero, zero_mul, add_zero, sub_zero]
      linear_combination hαK_eq
  have hW_good : IsGoodModel curveP3a W := by
    refine ⟨⟨C, rfl⟩, ?_, ?_⟩
    · rw [hW_eq]
      refine ⟨by simp, ?_, by simp, ?_, by simp⟩
      · rw [norm_mul, h3norm]
        apply real_le_one_of_pow_le_one (by positivity) (by norm_num : 0 < 3)
        rw [mul_pow, hαK_norm3]; norm_num
      · have h3a2 : ‖3 * αK ^ 2‖ < 1 := by
          rw [norm_mul, h3norm, norm_pow]
          apply real_lt_one_of_pow_lt_one (by positivity) (by norm_num : 0 < 3)
          rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hαK_norm3]
          norm_num
        have hn67 : ‖(67 : K)‖ = 1 := norm_K_natCast_eq_one (by norm_num : ¬ 3 ∣ 67)
        exact (norm_K_sub_le _ _).trans (max_le h3a2.le hn67.le)
    · rw [show W = C • (curveP3a.baseChange K) from rfl, WeierstrassCurve.variableChange_Δ,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, curveP3a_invariants.1]
      simp only [C, inv_one, Units.val_one, one_pow, one_mul, map_ofNat]
      exact norm_K_natCast_eq_one (by norm_num : ¬ 3 ∣ 18386944)
  have he_eq : ramificationIndex K = 3 :=
    le_antisymm ((ramificationIndex_le_finrank K).trans hK_fin3)
      (Nat.le_of_dvd (ramificationIndex_pos K) (h3_dvd_any K ⟨W, hW_good⟩))
  have hK_min : IsMinimalGoodExtension 3 K curveP3a := by
    refine ⟨⟨W, hW_good⟩, fun L _ hL => ?_⟩
    have h3L : 3 ≤ ramificationIndex L :=
      Nat.le_of_dvd (ramificationIndex_pos L) (h3_dvd_any L hL)
    exact hK_fin3.trans (h3L.trans (ramificationIndex_le_finrank L))
  have h2seg : IsTwoSegmentModel K W 2 := by
    obtain ⟨e₁, he1⟩ := (p3_j_formula curveP3a K W hW_good).1.mpr
      ⟨by rw [hj]; norm_num, by omega, by omega⟩
    have hrel := (p3_j_formula curveP3a K W hW_good).2 e₁ he1
    rw [he_eq, hv3_j] at hrel
    have : e₁ = 2 := by omega
    rwa [← this]
  exact ⟨K, inferInstance, W, hK_min, hW_good, he_eq, h2seg⟩

/-! ### Part 6c: curveP3b (y^2 = x^3 + 9 x + 3) at p = 3 (e = 12, e_1 = 6) -/

private lemma curveP3b_invariants :
    curveP3b.Δ = -50544 ∧ curveP3b.IsElliptic ∧
    (∀ [curveP3b.IsElliptic], curveP3b.j - 1728 = -1728 / 13) := by
  have hΔ : curveP3b.Δ = -50544 := by
    simp [curveP3b, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
  have hc4 : curveP3b.c₄ = -432 := by
    simp [curveP3b, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; norm_num
  have hEll : curveP3b.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, hΔ]; norm_num
  refine ⟨hΔ, hEll, ?_⟩
  intro _
  have hj : curveP3b.j = (-432) ^ 3 / (-50544) := by
    rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, hc4, WeierstrassCurve.coe_Δ', hΔ]
    norm_num
  rw [hj]; norm_num

private lemma curveP3b_exists_minimal :
    ∃ (K : IntermediateField ℚ_[3] (PadicAlgCl 3)) (_ : FiniteDimensional ℚ_[3] K)
      (W : WeierstrassCurve K),
      IsMinimalGoodExtension 3 K curveP3b ∧ IsGoodModel curveP3b W ∧
      ramificationIndex K = 12 ∧ IsTwoSegmentModel K W 6 ∧ (6 ∉ ({1, 2, 4} : Finset ℕ)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : curveP3b.IsElliptic := curveP3b_invariants.2.1
  have hΔ_val : curveP3b.Δ = -50544 := curveP3b_invariants.1
  have hv3_Δ : padicValRat 3 curveP3b.Δ = 5 := by
    rw [hΔ_val, show (-50544 : ℚ) = -((3 ^ 5 * 208 : ℕ) : ℚ) by norm_num]
    exact padicValRat_int_neg_nat_pow_mul 3 (by norm_num)
  have hj1728 : curveP3b.j - 1728 = -1728 / 13 := curveP3b_invariants.2.2
  have hv3_j1728 : padicValRat 3 (curveP3b.j - 1728) = 3 := by
    rw [hj1728, show (-1728 / 13 : ℚ) = -(1728 / 13 : ℚ) by norm_num, padicValRat.neg,
      padicValRat.div (by norm_num) (by norm_num),
      show (1728 : ℚ) = ((3 ^ 3 * 64 : ℕ) : ℚ) by norm_num,
      padicValRat_nat_pow_mul 3 (by norm_num),
      show (13 : ℚ) = ((3 ^ 0 * 13 : ℕ) : ℚ) by norm_num,
      padicValRat_nat_pow_mul 3 (by norm_num)]
    norm_num
  -- Lower bound: v_3(Δ) = 5, coprime to 12 => 12 | ramificationIndex L for ANY good-reduction L
  have h12_dvd_any : ∀ (L : IntermediateField ℚ_[3] (PadicAlgCl 3)) [FiniteDimensional ℚ_[3] L],
      HasGoodReductionOver 3 L curveP3b → 12 ∣ ramificationIndex L := by
    intro L _ ⟨WL, ⟨CL, hCL⟩, _, hΔL⟩
    have hΔ_rel : WL.Δ = (CL.u⁻¹ : L) ^ 12 * (curveP3b.Δ : L) := by
      rw [hCL, WeierstrassCurve.variableChange_Δ]; simp [WeierstrassCurve.baseChange]
    have hu_pow12 : ‖(CL.u : L)‖ ^ 12 = (3 : ℝ) ^ (-5 : ℤ) := by
      have h1 : ‖WL.Δ‖ = ‖(CL.u⁻¹ : L)‖ ^ 12 * ‖(curveP3b.Δ : L)‖ := by rw [hΔ_rel, norm_mul, norm_pow]
      rw [hΔL, norm_K_ratCast_eq_zpow (by rw [hΔ_val]; norm_num), hv3_Δ,
        show (CL.u⁻¹ : L) = (CL.u : L)⁻¹ from rfl, norm_inv, inv_pow] at h1
      have hpos : ‖(CL.u : L)‖ ^ 12 ≠ 0 := pow_ne_zero 12 (norm_ne_zero_iff.mpr CL.u.ne_zero)
      field_simp at h1
      norm_num at h1 ⊢
      linarith
    exact coprime_dvd_ramificationIndex_of_norm_pow CL.u.ne_zero (by norm_num) (by decide) hu_pow12
  -- Upper bound: K = Q_3(β) where β^12 + 9 β^4 + 3 = 0 (Eisenstein degree 12!)
  let polyB : Polynomial ℚ_[3] :=
    Polynomial.X ^ 12 + Polynomial.C 9 * Polynomial.X ^ 4 + Polynomial.C 3
  have hpolyB_deg : polyB.natDegree = 12 := by
    have hle : polyB.natDegree ≤ 12 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      simp only [polyB, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C]
      have h1 : n ≠ 12 := by omega
      have h2 : n ≠ 4 := by omega
      have h3 : n ≠ 0 := by omega
      simp [h1, h2, h3]
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by simp [polyB, Polynomial.coeff_X_pow]))
  have hpolyB_ne : polyB ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hpolyB_deg; norm_num at hpolyB_deg
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root (polyB.map (algebraMap ℚ_[3] (PadicAlgCl 3)))
    (by
      rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hpolyB_ne),
        Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[3] _).injective, hpolyB_deg]
      norm_num)
  have hβ_eq : β ^ 12 + 9 * β ^ 4 + 3 = 0 := by
    have h := hβ_root
    simp only [polyB, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X] at h
    simpa only [map_ofNat] using h
  obtain ⟨K, _, hβ_mem, hK_fd, hK_fin⟩ := padicAlgCl_adjoin_le_finrank
    (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3)) β
    (polyB.map (algebraMap ℚ_[3] (⊥ : IntermediateField ℚ_[3] (PadicAlgCl 3))))
    (Polynomial.map_ne_zero hpolyB_ne)
    (by rw [Polynomial.map_map]; exact hβ_root)
  haveI : FiniteDimensional ℚ_[3] K := hK_fd
  have hK_fin12 : Module.finrank ℚ_[3] K ≤ 12 := by
    rw [IntermediateField.finrank_bot, one_mul,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ_[3] _).injective, hpolyB_deg] at hK_fin
    exact hK_fin
  let βK : K := ⟨β, hβ_mem⟩
  have hβK_eq : βK ^ 12 + 9 * βK ^ 4 + 3 = 0 := Subtype.ext (by push_cast [βK]; exact hβ_eq)
  have h3norm : ‖(3 : K)‖ = (3 : ℝ)⁻¹ := by simpa using norm_K_p K
  have hn9 : ‖(9 : K)‖ = (3 : ℝ) ^ (-2 : ℤ) := by
    have := norm_K_intCast_eq_zpow (p := 3) (K := K) (n := 9) (by norm_num)
    have hv : padicValInt 3 9 = 2 := by
      change padicValNat 3 9 = 2
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, padicValNat.prime_pow]
    simpa [hv] using this
  have hβK_norm12 : ‖βK‖ ^ 12 = (3 : ℝ)⁻¹ := by
    have hlt1 : ‖βK‖ < 1 := by
      by_contra hge; push_neg at hge
      have h9lt : ‖9 * βK ^ 4‖ < ‖βK ^ 12‖ := by
        rw [norm_mul, hn9, norm_pow, norm_pow]
        have hpow : ‖βK‖ ^ 4 ≤ ‖βK‖ ^ 12 := pow_le_pow_right₀ hge (by norm_num)
        have h9lt1 : (3 : ℝ) ^ (-2 : ℤ) < 1 := by norm_num
        have hβpos : 0 < ‖βK‖ ^ 4 := pow_pos (lt_of_lt_of_le zero_lt_one hge) 4
        calc (3 : ℝ) ^ (-2 : ℤ) * ‖βK‖ ^ 4 < 1 * ‖βK‖ ^ 4 := mul_lt_mul_of_pos_right h9lt1 hβpos
          _ = ‖βK‖ ^ 4 := one_mul _
          _ ≤ ‖βK‖ ^ 12 := hpow
      have h3lt : ‖(3 : K)‖ < ‖βK ^ 12‖ := by
        rw [h3norm, norm_pow]
        have : (1 : ℝ) ≤ ‖βK‖ ^ 12 := one_le_pow₀ hge
        linarith
      have htail : ‖9 * βK ^ 4 + 3‖ < ‖βK ^ 12‖ := (norm_K_nonarch _ _).trans_lt (max_lt h9lt h3lt)
      have h0 : ‖βK ^ 12‖ = 0 := by
        rw [← norm_K_add_eq_left htail, show βK ^ 12 + (9 * βK ^ 4 + 3) = 0 by linear_combination hβK_eq,
          norm_zero]
      rw [norm_pow] at h0
      have : (1 : ℝ) ≤ ‖βK‖ ^ 12 := one_le_pow₀ hge
      linarith
    have h9lt3 : ‖9 * βK ^ 4‖ < ‖(3 : K)‖ := by
      rw [norm_mul, hn9, norm_pow, h3norm]
      have : ‖βK‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg _) hlt1 (by norm_num)
      nlinarith [show (0 : ℝ) < (3 : ℝ) ^ (-2 : ℤ) by positivity,
        show (3 : ℝ) ^ (-2 : ℤ) < (3 : ℝ)⁻¹ by norm_num]
    have heq : βK ^ 12 = -(3 + 9 * βK ^ 4) := by linear_combination hβK_eq
    have hnorm : ‖βK ^ 12‖ = ‖(3 : K)‖ := by
      rw [heq, norm_neg, norm_K_add_eq_left h9lt3]
    rwa [norm_pow, h3norm] at hnorm
  have hβK_ne : βK ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hβK_norm12; norm_num at hβK_norm12
  let uUnit : Kˣ := Units.mk0 (βK ^ 5) (pow_ne_zero 5 hβK_ne)
  let C : WeierstrassCurve.VariableChange K := ⟨uUnit, βK ^ 4, 0, 0⟩
  let W : WeierstrassCurve K := C • (curveP3b.baseChange K)
  have hW_eq : W = ⟨0, 3 / βK ^ 6, 0, (3 * βK ^ 8 + 9) / βK ^ 20, 0⟩ := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · simp [W, C, curveP3b, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₁]
    · simp only [W, C, curveP3b, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₂,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, map_zero, Units.val_inv_eq_inv_val]
      change ((βK ^ 5)⁻¹) ^ 2 * (0 - 0 * 0 + 3 * βK ^ 4 - 0 ^ 2) = 3 / βK ^ 6
      field_simp; ring
    · simp [W, C, curveP3b, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₃]
    · simp only [W, C, curveP3b, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₄,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₁, map_zero, map_ofNat, Units.val_inv_eq_inv_val]
      change ((βK ^ 5)⁻¹) ^ 4 * (9 - 0 * 0 + 2 * βK ^ 4 * 0 - (0 + βK ^ 4 * 0) * 0 + 3 * (βK ^ 4) ^ 2 - 2 * 0 * 0) =
        (3 * βK ^ 8 + 9) / βK ^ 20
      field_simp; ring
    · simp only [W, C, curveP3b, WeierstrassCurve.baseChange, WeierstrassCurve.variableChange_a₆,
        WeierstrassCurve.map_a₆, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, map_zero, map_ofNat]
      have hzero : 3 + βK ^ 4 * 9 + (βK ^ 4) ^ 3 = 0 := by linear_combination hβK_eq
      rw [show (3 : K) + βK ^ 4 * 9 + (βK ^ 4) ^ 2 * 0 + (βK ^ 4) ^ 3 - 0 * 0 - 0 ^ 2 - βK ^ 4 * 0 * 0 =
        3 + βK ^ 4 * 9 + (βK ^ 4) ^ 3 by ring, hzero, mul_zero]
  have hW_good : IsGoodModel curveP3b W := by
    refine ⟨⟨C, rfl⟩, ?_, ?_⟩
    · rw [hW_eq]
      refine ⟨by simp, ?_, by simp, ?_, by simp⟩
      · rw [norm_div, h3norm, norm_pow]
        apply real_le_one_of_pow_le_one (by positivity) (by norm_num : 0 < 2)
        rw [div_pow, ← pow_mul, hβK_norm12]; norm_num
      · rw [norm_div, norm_pow]
        have hnum : ‖3 * βK ^ 8 + 9‖ ≤ ‖βK‖ ^ 20 := by
          have h1 : ‖3 * βK ^ 8‖ ^ 3 = (‖βK‖ ^ 20) ^ 3 := by
            rw [norm_mul, h3norm, norm_pow, mul_pow, ← pow_mul, ← pow_mul,
              show 8 * 3 = 12 * 2 by norm_num, show 20 * 3 = 12 * 5 by norm_num,
              pow_mul, pow_mul, hβK_norm12]
            norm_num
          have h1' : ‖3 * βK ^ 8‖ = ‖βK‖ ^ 20 :=
            pow_eq_pow_of_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) (by norm_num : 0 < 3) h1
          have h2 : ‖(9 : K)‖ ≤ ‖βK‖ ^ 20 := by
            apply real_le_of_pow_le (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) (by norm_num : 0 < 3)
            rw [hn9, ← pow_mul, show 20 * 3 = 12 * 5 by norm_num, pow_mul, hβK_norm12]
            norm_num
          exact (norm_K_nonarch _ _).trans (max_le h1'.le h2)
        exact div_le_one_of_le₀ hnum (pow_nonneg (norm_nonneg _) _)
    · rw [show W = C • (curveP3b.baseChange K) from rfl, WeierstrassCurve.variableChange_Δ,
        WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, norm_mul, norm_pow,
        Units.val_inv_eq_inv_val, norm_inv, inv_pow]
      dsimp only [C]
      change (‖βK ^ 5‖ ^ 12)⁻¹ * ‖(algebraMap ℚ K) curveP3b.Δ‖ = 1
      rw [norm_pow, ← pow_mul, show 5 * 12 = 12 * 5 by norm_num, pow_mul, hβK_norm12,
        norm_K_algebraMap_rat, show (padicNorm 3 curveP3b.Δ : ℝ) = (3 : ℝ) ^ (-5 : ℤ) by
          rw [← norm_K_ratCast (K := K), norm_K_ratCast_eq_zpow (by rw [hΔ_val]; norm_num), hv3_Δ]
          norm_num]
      norm_num
  have he_eq : ramificationIndex K = 12 :=
    le_antisymm ((ramificationIndex_le_finrank K).trans hK_fin12)
      (Nat.le_of_dvd (ramificationIndex_pos K) (h12_dvd_any K ⟨W, hW_good⟩))
  have hK_min : IsMinimalGoodExtension 3 K curveP3b := by
    refine ⟨⟨W, hW_good⟩, fun L _ hL => ?_⟩
    have h12L : 12 ≤ ramificationIndex L :=
      Nat.le_of_dvd (ramificationIndex_pos L) (h12_dvd_any L hL)
    exact hK_fin12.trans (h12L.trans (ramificationIndex_le_finrank L))
  have h2seg : IsTwoSegmentModel K W 6 := by
    obtain ⟨e₁, he1⟩ := (p3_j_formula curveP3b K W hW_good).1.mpr
      ⟨by intro h; rw [h, sub_self] at hj1728; norm_num at hj1728, by omega, by omega⟩
    have hrel := (p3_j_formula curveP3b K W hW_good).2 e₁ he1
    rw [he_eq, hv3_j1728] at hrel
    have : e₁ = 6 := by omega
    rwa [← this]
  exact ⟨K, inferInstance, W, hK_min, hW_good, he_eq, h2seg, by decide⟩

end ConcreteWitnesses

end OMA.P_mo_72835

theorem OMA.solution : type_of% @OMA.S_mo_72835.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Formal group [p](X) coefficients and A-isomorphism invariance
    intro p _ K _ W hW
    exact ⟨OMA.P_mo_72835.mulSeries_coeff_one W p,
      OMA.P_mo_72835.mulSeries_coeff_norm_le_p hW,
      OMA.P_mo_72835.mulSeries_coeff_two W,
      OMA.P_mo_72835.mulSeries_coeff_three W,
      fun hp3 => OMA.P_mo_72835.mulSeries_coeff_p_sub_invariantDiff hp3 hW,
      fun C hu hr hs ht => OMA.P_mo_72835.mulSeries_coeff_p_variableChange hW hu hr hs ht⟩
  · -- (2) Newton polygon two-segment slope criterion
    exact OMA.P_mo_72835.newton_polygon_two_segment_criterion
  · -- (3) Complete classification for all primes p >= 5
    intro p _ hp5 W₀ _ K _ hmin
    exact OMA.P_mo_72835.classification_p_ge_5 p hp5 W₀ K hmin
  · -- (4) All five pairs {(3, 1), (3, 2), (4, 2), (6, 2), (6, 4)} occur for p >= 5
    exact OMA.P_mo_72835.all_five_pairs_realizable
  · -- (5a) Exact j-invariant valuation formula at p = 2
    exact OMA.P_mo_72835.p2_j_formula
  · -- (5b) Exact j-invariant valuation formula at p = 3
    exact OMA.P_mo_72835.p3_j_formula
  · -- (6a) curveP2 at p = 2
    obtain ⟨K₀, _, W₀, hmin₀, hgood₀, hfin₀, he₀, hndvd₀, h2seg₀, hnot₀⟩ :=
      OMA.P_mo_72835.curveP2_exists_minimal
    refine ⟨OMA.P_mo_72835.curveP2_invariants.2.2.1,
      OMA.P_mo_72835.curveP2_invariants.2.2.2,
      ⟨K₀, inferInstance, W₀, hmin₀, hgood₀, he₀, hndvd₀, h2seg₀, hnot₀⟩, ?_⟩
    intro K _ W hmin hgood
    have hK_le : Module.finrank ℚ_[2] K ≤ 24 := hfin₀ ▸ hmin.2 K₀ ⟨W₀, hgood₀⟩
    have h24 : 24 ∣ ramificationIndex K := OMA.P_mo_72835.curveP2_dvd_24 K W hgood
    have he : ramificationIndex K = 24 :=
      le_antisymm ((OMA.P_mo_72835.ramificationIndex_le_finrank K).trans hK_le)
        (Nat.le_of_dvd (OMA.P_mo_72835.ramificationIndex_pos K) h24)
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    haveI : curveP2.IsElliptic := OMA.P_mo_72835.curveP2_invariants.2.2.1
    have hj32 : curveP2.j = 32 := OMA.P_mo_72835.curveP2_invariants.2.2.2
    have hv2_j : padicValRat 2 curveP2.j = 5 := by
      rw [hj32, show (32 : ℚ) = ((2 ^ 5 * 1 : ℕ) : ℚ) by norm_num]
      exact OMA.P_mo_72835.padicValRat_nat_pow_mul 2 (by norm_num)
    obtain ⟨e₁, he1⟩ := (OMA.P_mo_72835.p2_j_formula curveP2 K W hgood).1.mpr
      ⟨by rw [hj32]; norm_num, by omega, by omega⟩
    have hrel := (OMA.P_mo_72835.p2_j_formula curveP2 K W hgood).2 e₁ he1
    rw [he, hv2_j] at hrel
    have : e₁ = 10 := by omega
    exact ⟨he, this ▸ he1⟩
  · -- (6b) curveP3a at p = 3
    exact ⟨OMA.P_mo_72835.curveP3a_invariants.2.1,
      OMA.P_mo_72835.curveP3a_invariants.2.2,
      OMA.P_mo_72835.curveP3a_exists_minimal⟩
  · -- (6c) curveP3b at p = 3
    exact ⟨OMA.P_mo_72835.curveP3b_invariants.2.1,
      OMA.P_mo_72835.curveP3b_exists_minimal⟩
