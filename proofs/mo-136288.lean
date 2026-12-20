import OMAStatements.S_mo_136288

namespace OMA.P_mo_136288

open OMA.S_mo_136288 Filter Topology

private lemma δ_pos (Γ : PrincipalGraph) : 0 < Γ.δ := by
  linarith [Γ.one_le_δ]

private lemma δ_sq_pos (Γ : PrincipalGraph) : 0 < Γ.δ ^ 2 := by
  have := δ_pos Γ
  positivity

private lemma dim_pos (Γ : PrincipalGraph) (v : Γ.V) : 0 < Γ.dim v := by
  linarith [Γ.one_le_dim v]

private lemma walkCount_zero_self (Γ : PrincipalGraph) (u : Γ.V) :
    walkCount Γ 0 u u = 1 := by
  simp [walkCount]

private lemma walkCount_zero_ne (Γ : PrincipalGraph) {u v : Γ.V} (h : u ≠ v) :
    walkCount Γ 0 u v = 0 := by
  simp [walkCount, h]

private lemma walkCount_succ_eq_sum (Γ : PrincipalGraph) (n : ℕ) (u v : Γ.V) :
    walkCount Γ (n + 1) u v =
      ∑ w ∈ (Γ.locally_finite u).toFinset, Γ.mult u w * walkCount Γ n w v := by
  rw [walkCount]
  apply tsum_eq_sum
  intro w hw
  have h0 : Γ.mult u w = 0 := by
    by_contra hne
    exact hw ((Γ.locally_finite u).mem_toFinset.mpr hne)
  simp [h0]

private lemma walkCount_one (Γ : PrincipalGraph) (u v : Γ.V) :
    walkCount Γ 1 u v = Γ.mult u v := by
  rw [walkCount]
  rw [tsum_eq_single v]
  · simp [walkCount]
  · intro w hw
    simp [walkCount, hw]

private lemma pf_eq_sum (Γ : PrincipalGraph) (u : Γ.V) :
    ∑ v ∈ (Γ.locally_finite u).toFinset, (Γ.mult u v : ℝ) * Γ.dim v = Γ.δ * Γ.dim u := by
  rw [← Γ.pf_eq u]
  symm
  apply tsum_eq_sum
  intro v hv
  have h0 : Γ.mult u v = 0 := by
    by_contra hne
    exact hv ((Γ.locally_finite u).mem_toFinset.mpr hne)
  simp [h0]

private lemma pf_summable (Γ : PrincipalGraph) (u : Γ.V) :
    Summable (fun v => (Γ.mult u v : ℝ) * Γ.dim v) := by
  apply summable_of_ne_finset_zero (s := (Γ.locally_finite u).toFinset)
  intro v hv
  have h0 : Γ.mult u v = 0 := by
    by_contra hne
    exact hv ((Γ.locally_finite u).mem_toFinset.mpr hne)
  simp [h0]

private lemma exists_neighbor (Γ : PrincipalGraph) (u : Γ.V) :
    ∃ v : Γ.V, 0 < Γ.mult u v := by
  by_contra h
  push Not at h
  have hsum : ∑ v ∈ (Γ.locally_finite u).toFinset, (Γ.mult u v : ℝ) * Γ.dim v = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have h0 : Γ.mult u v = 0 := Nat.eq_zero_of_le_zero (h v)
    simp [h0]
  rw [pf_eq_sum] at hsum
  have hpos : 0 < Γ.δ * Γ.dim u := mul_pos (δ_pos Γ) (dim_pos Γ u)
  linarith

private lemma walkCount_support_finite (Γ : PrincipalGraph) (n : ℕ) (u : Γ.V) :
    {v : Γ.V | walkCount Γ n u v ≠ 0}.Finite := by
  induction n generalizing u with
  | zero =>
    refine (Set.finite_singleton u).subset ?_
    intro v hv
    by_contra hne
    exact hv (walkCount_zero_ne Γ (Ne.symm hne))
  | succ n ih =>
    have hsub : {v : Γ.V | walkCount Γ (n + 1) u v ≠ 0} ⊆
        ⋃ w ∈ (Γ.locally_finite u).toFinset, {v : Γ.V | walkCount Γ n w v ≠ 0} := by
      intro v hv
      change walkCount Γ (n + 1) u v ≠ 0 at hv
      rw [walkCount_succ_eq_sum] at hv
      obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
      refine Set.mem_biUnion hw ?_
      exact right_ne_zero_of_mul hne
    exact ((Γ.locally_finite u).toFinset.finite_toSet.biUnion fun w _ => ih w).subset hsub

private lemma walkCount_add (Γ : PrincipalGraph) (m n : ℕ) (u v : Γ.V) :
    walkCount Γ (m + n) u v = ∑' w, walkCount Γ m u w * walkCount Γ n w v := by
  induction m generalizing u v with
  | zero =>
    simp only [Nat.zero_add]
    symm
    rw [tsum_eq_single u]
    · simp [walkCount_zero_self]
    · intro w hw
      simp [walkCount_zero_ne Γ (Ne.symm hw)]
  | succ m ih =>
    rw [Nat.succ_add, walkCount_succ_eq_sum]
    have hS : ∀ z ∈ (Γ.locally_finite u).toFinset,
        walkCount Γ (m + n) z v =
          ∑ w ∈ (walkCount_support_finite Γ (m + 1) u).toFinset,
            walkCount Γ m z w * walkCount Γ n w v := by
      intro z hz
      rw [ih z v]
      apply tsum_eq_sum
      intro w hw
      have h0 : walkCount Γ m z w = 0 := by
        by_contra hne
        have hmz : Γ.mult u z ≠ 0 := (Γ.locally_finite u).mem_toFinset.mp hz
        have hpos : 0 < walkCount Γ (m + 1) u w := by
          rw [walkCount_succ_eq_sum]
          exact Finset.single_le_sum (f := fun x => Γ.mult u x * walkCount Γ m x w)
            (fun _ _ => Nat.zero_le _) hz |>.trans_lt'
            (Nat.mul_pos (Nat.pos_of_ne_zero hmz) (Nat.pos_of_ne_zero hne))
        exact hw ((walkCount_support_finite Γ (m + 1) u).mem_toFinset.mpr (Nat.ne_of_gt hpos))
      simp [h0]
    calc
      ∑ z ∈ (Γ.locally_finite u).toFinset, Γ.mult u z * walkCount Γ (m + n) z v
          = ∑ z ∈ (Γ.locally_finite u).toFinset,
              Γ.mult u z * ∑ w ∈ (walkCount_support_finite Γ (m + 1) u).toFinset,
                walkCount Γ m z w * walkCount Γ n w v := by
            refine Finset.sum_congr rfl fun z hz => ?_
            rw [hS z hz]
      _ = ∑ z ∈ (Γ.locally_finite u).toFinset,
            ∑ w ∈ (walkCount_support_finite Γ (m + 1) u).toFinset,
              (Γ.mult u z * walkCount Γ m z w) * walkCount Γ n w v := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w ∈ (walkCount_support_finite Γ (m + 1) u).toFinset,
            (∑ z ∈ (Γ.locally_finite u).toFinset, Γ.mult u z * walkCount Γ m z w) *
              walkCount Γ n w v := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]
      _ = ∑ w ∈ (walkCount_support_finite Γ (m + 1) u).toFinset,
            walkCount Γ (m + 1) u w * walkCount Γ n w v := by
            refine Finset.sum_congr rfl fun w _ => by rw [walkCount_succ_eq_sum]
      _ = ∑' w, walkCount Γ (m + 1) u w * walkCount Γ n w v := by
            symm
            apply tsum_eq_sum
            intro w hw
            have h0 : walkCount Γ (m + 1) u w = 0 := by
              by_contra hne
              exact hw ((walkCount_support_finite Γ (m + 1) u).mem_toFinset.mpr hne)
            simp [h0]

private lemma walkCount_add_eq_sum (Γ : PrincipalGraph) (m n : ℕ) (u v : Γ.V) :
    walkCount Γ (m + n) u v =
      ∑ w ∈ (walkCount_support_finite Γ m u).toFinset,
        walkCount Γ m u w * walkCount Γ n w v := by
  rw [walkCount_add]
  apply tsum_eq_sum
  intro w hw
  have h0 : walkCount Γ m u w = 0 := by
    by_contra hne
    exact hw ((walkCount_support_finite Γ m u).mem_toFinset.mpr hne)
  simp [h0]

private lemma walkCount_symm (Γ : PrincipalGraph) (n : ℕ) (u v : Γ.V) :
    walkCount Γ n u v = walkCount Γ n v u := by
  induction n generalizing u v with
  | zero =>
    by_cases h : u = v
    · subst h; rfl
    · rw [walkCount_zero_ne Γ h, walkCount_zero_ne Γ (Ne.symm h)]
  | succ n ih =>
    rw [walkCount, walkCount_add Γ n 1 v u]
    refine tsum_congr fun w => ?_
    rw [ih w v, walkCount_one, Γ.mult_symm u w, mul_comm]

private lemma commutantDim_eq_walkCount (Γ : PrincipalGraph) (k : ℕ) :
    commutantDim Γ k = walkCount Γ (2 * k) Γ.star Γ.star := by
  rw [commutantDim, two_mul, walkCount_add]
  refine tsum_congr fun v => ?_
  rw [sq, walkCount_symm Γ k v Γ.star]

private lemma commutantDim_eq_sum (Γ : PrincipalGraph) (k : ℕ) :
    commutantDim Γ k =
      ∑ v ∈ (walkCount_support_finite Γ k Γ.star).toFinset, (walkCount Γ k Γ.star v) ^ 2 := by
  rw [commutantDim]
  apply tsum_eq_sum
  intro v hv
  have h0 : walkCount Γ k Γ.star v = 0 := by
    by_contra hne
    exact hv ((walkCount_support_finite Γ k Γ.star).mem_toFinset.mpr hne)
  simp [h0]

private lemma commutantDim_zero (Γ : PrincipalGraph) : commutantDim Γ 0 = 1 := by
  rw [commutantDim_eq_walkCount]
  simp [walkCount_zero_self]

private lemma walkCount_parity (Γ : PrincipalGraph) (n : ℕ) (u v : Γ.V)
    (h : 0 < walkCount Γ n u v) :
    Γ.parity v = if Even n then Γ.parity u else !Γ.parity u := by
  induction n generalizing u v with
  | zero =>
    have huv : u = v := by
      by_contra hne
      rw [walkCount_zero_ne Γ hne] at h
      exact lt_irrefl 0 h
    subst huv
    simp
  | succ n ih =>
    rw [walkCount_succ_eq_sum] at h
    obtain ⟨w, hw, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
    have hmw : Γ.mult u w ≠ 0 := left_ne_zero_of_mul hpos
    have hwn : 0 < walkCount Γ n w v := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos)
    have hpw : Γ.parity w = !Γ.parity u := by
      have hne := Γ.mult_bipartite u w hmw
      cases hu : Γ.parity u <;> cases hw' : Γ.parity w <;> simp_all
    rw [ih w v hwn, hpw]
    by_cases he : Even n
    · have ho : ¬ Even (n + 1) := by
        obtain ⟨k, rfl⟩ := he
        intro ⟨m, hm⟩
        omega
      simp [he, ho]
    · have he' : Even (n + 1) := by
        rw [Nat.not_even_iff_odd] at he
        obtain ⟨k, rfl⟩ := he
        exact ⟨k + 1, by omega⟩
      simp [he, he']

private lemma walkCount_dim_sum (Γ : PrincipalGraph) (n : ℕ) (u : Γ.V) :
    ∑ v ∈ (walkCount_support_finite Γ n u).toFinset, (walkCount Γ n u v : ℝ) * Γ.dim v =
      Γ.δ ^ n * Γ.dim u := by
  induction n generalizing u with
  | zero =>
    have hmem : u ∈ (walkCount_support_finite Γ 0 u).toFinset := by
      rw [(walkCount_support_finite Γ 0 u).mem_toFinset]
      change walkCount Γ 0 u u ≠ 0
      rw [walkCount_zero_self]
      omega
    rw [Finset.sum_eq_single u]
    · simp [walkCount_zero_self]
    · intro v _ hv
      simp [walkCount_zero_ne Γ (Ne.symm hv)]
    · intro hnu; exact absurd hmem hnu
  | succ n ih =>
    have hsub : ∀ z ∈ (Γ.locally_finite u).toFinset,
        ∑ v ∈ (walkCount_support_finite Γ (n + 1) u).toFinset,
          (walkCount Γ n z v : ℝ) * Γ.dim v =
        ∑ v ∈ (walkCount_support_finite Γ n z).toFinset,
          (walkCount Γ n z v : ℝ) * Γ.dim v := by
      intro z hz
      symm
      apply Finset.sum_subset
      · intro v hv
        rw [(walkCount_support_finite Γ n z).mem_toFinset] at hv
        rw [(walkCount_support_finite Γ (n + 1) u).mem_toFinset]
        have hmz : Γ.mult u z ≠ 0 := (Γ.locally_finite u).mem_toFinset.mp hz
        have hpos : 0 < walkCount Γ (n + 1) u v := by
          rw [walkCount_succ_eq_sum]
          exact Finset.single_le_sum (f := fun x => Γ.mult u x * walkCount Γ n x v)
            (fun _ _ => Nat.zero_le _) hz |>.trans_lt'
            (Nat.mul_pos (Nat.pos_of_ne_zero hmz) (Nat.pos_of_ne_zero hv))
        exact Nat.ne_of_gt hpos
      · intro v _ hv
        have h0 : walkCount Γ n z v = 0 := by
          by_contra hne
          exact hv ((walkCount_support_finite Γ n z).mem_toFinset.mpr hne)
        simp [h0]
    calc
      ∑ v ∈ (walkCount_support_finite Γ (n + 1) u).toFinset,
          (walkCount Γ (n + 1) u v : ℝ) * Γ.dim v
          = ∑ v ∈ (walkCount_support_finite Γ (n + 1) u).toFinset,
              (∑ z ∈ (Γ.locally_finite u).toFinset,
                ((Γ.mult u z : ℝ) * (walkCount Γ n z v : ℝ)) * Γ.dim v) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [walkCount_succ_eq_sum]
            push_cast
            rw [Finset.sum_mul]
      _ = ∑ z ∈ (Γ.locally_finite u).toFinset,
            (Γ.mult u z : ℝ) *
              ∑ v ∈ (walkCount_support_finite Γ (n + 1) u).toFinset,
                (walkCount Γ n z v : ℝ) * Γ.dim v := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ z ∈ (Γ.locally_finite u).toFinset,
            (Γ.mult u z : ℝ) * (Γ.δ ^ n * Γ.dim z) := by
            refine Finset.sum_congr rfl fun z hz => ?_
            rw [hsub z hz, ih z]
      _ = Γ.δ ^ n * ∑ z ∈ (Γ.locally_finite u).toFinset, (Γ.mult u z : ℝ) * Γ.dim z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
      _ = Γ.δ ^ (n + 1) * Γ.dim u := by
            rw [pf_eq_sum, pow_succ]
            ring

private lemma walkCount_support_nonempty (Γ : PrincipalGraph) (n : ℕ) (u : Γ.V) :
    ((walkCount_support_finite Γ n u).toFinset).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum := walkCount_dim_sum Γ n u
  rw [h, Finset.sum_empty] at hsum
  have hpos : 0 < Γ.δ ^ n * Γ.dim u := mul_pos (pow_pos (δ_pos Γ) n) (dim_pos Γ u)
  linarith

private lemma commutantDim_pos (Γ : PrincipalGraph) (k : ℕ) : 0 < commutantDim Γ k := by
  rw [commutantDim_eq_sum]
  obtain ⟨v, hv⟩ := walkCount_support_nonempty Γ k Γ.star
  have hne : walkCount Γ k Γ.star v ≠ 0 := (walkCount_support_finite Γ k Γ.star).mem_toFinset.mp hv
  exact Finset.single_le_sum (f := fun x => (walkCount Γ k Γ.star x) ^ 2)
    (fun _ _ => Nat.zero_le _) hv |>.trans_lt' (by positivity)

/-! ### Section 2: Weighted Cauchy-Schwarz, Schur test, and finite-step attainment -/

private lemma weighted_cauchy_schwarz {ι : Type*} (s : Finset ι) (a x : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * x i) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, a i * x i ^ 2) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * a j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (ha i hi) (ha j hj)) (sq_nonneg _)
  have hexp : ∑ i ∈ s, ∑ j ∈ s, a i * a j * (x i - x j) ^ 2 =
      2 * ((∑ i ∈ s, a i) * (∑ i ∈ s, a i * x i ^ 2) - (∑ i ∈ s, a i * x i) ^ 2) := by
    have hterm : ∀ i j, a i * a j * (x i - x j) ^ 2 =
        (a i * x i ^ 2) * a j + a i * (a j * x j ^ 2) - 2 * ((a i * x i) * (a j * x j)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private lemma mult_dim_finset_le (Γ : PrincipalGraph) (s : Finset Γ.V) (u : Γ.V) :
    ∑ v ∈ s, (Γ.mult u v : ℝ) * Γ.dim v ≤ Γ.δ * Γ.dim u := by
  rw [← Γ.pf_eq u]
  exact (pf_summable Γ u).sum_le_tsum s (fun v _ =>
    mul_nonneg (Nat.cast_nonneg _) (le_of_lt (dim_pos Γ v)))

private lemma walkCount_star_succ_eq_sum (Γ : PrincipalGraph) (k : ℕ) (u : Γ.V) :
    (walkCount Γ (k + 1) Γ.star u : ℝ) =
      ∑ v ∈ (walkCount_support_finite Γ k Γ.star).toFinset,
        (Γ.mult u v : ℝ) * (walkCount Γ k Γ.star v : ℝ) := by
  rw [walkCount_symm Γ (k + 1) Γ.star u, walkCount]
  have hts : ∑' v, Γ.mult u v * walkCount Γ k v Γ.star =
      ∑ v ∈ (walkCount_support_finite Γ k Γ.star).toFinset,
        Γ.mult u v * walkCount Γ k Γ.star v := by
    trans (∑' v, Γ.mult u v * walkCount Γ k Γ.star v)
    · refine tsum_congr fun v => by rw [walkCount_symm Γ k v Γ.star]
    · apply tsum_eq_sum
      intro v hv
      have h0 : walkCount Γ k Γ.star v = 0 := by
        by_contra hne
        exact hv ((walkCount_support_finite Γ k Γ.star).mem_toFinset.mpr hne)
      simp [h0]
  rw [hts]
  push_cast
  rfl

private lemma schur_chain (Γ : PrincipalGraph) (k : ℕ) :
    let Vk := (walkCount_support_finite Γ k Γ.star).toFinset
    let Vk1 := (walkCount_support_finite Γ (k + 1) Γ.star).toFinset
    let A : Γ.V → ℝ := fun u => ∑ v ∈ Vk, (Γ.mult u v : ℝ) * Γ.dim v
    let B : Γ.V → ℝ := fun u =>
      ∑ v ∈ Vk, (Γ.mult u v : ℝ) * ((walkCount Γ k Γ.star v : ℝ) ^ 2 / Γ.dim v)
    (∀ u : Γ.V, (walkCount Γ (k + 1) Γ.star u : ℝ) ^ 2 ≤ A u * B u) ∧
    (∀ u : Γ.V, A u * B u ≤ (Γ.δ * Γ.dim u) * B u) ∧
    ∑ u ∈ Vk1, (Γ.δ * Γ.dim u) * B u ≤ Γ.δ ^ 2 * (commutantDim Γ k : ℝ) := by
  intro Vk Vk1 A B
  have hB_nonneg : ∀ u, 0 ≤ B u := fun u =>
    Finset.sum_nonneg fun v _ =>
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (le_of_lt (dim_pos Γ v)))
  have h1 : ∀ u : Γ.V, (walkCount Γ (k + 1) Γ.star u : ℝ) ^ 2 ≤ A u * B u := by
    intro u
    have hwc := weighted_cauchy_schwarz Vk
      (fun v => (Γ.mult u v : ℝ) * Γ.dim v)
      (fun v => (walkCount Γ k Γ.star v : ℝ) / Γ.dim v)
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (dim_pos Γ v)))
    have hL : ∑ v ∈ Vk, ((Γ.mult u v : ℝ) * Γ.dim v) *
        ((walkCount Γ k Γ.star v : ℝ) / Γ.dim v) = (walkCount Γ (k + 1) Γ.star u : ℝ) := by
      rw [walkCount_star_succ_eq_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hd : Γ.dim v ≠ 0 := ne_of_gt (dim_pos Γ v)
      field_simp
    have hR : ∑ v ∈ Vk, ((Γ.mult u v : ℝ) * Γ.dim v) *
        ((walkCount Γ k Γ.star v : ℝ) / Γ.dim v) ^ 2 = B u := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hd : Γ.dim v ≠ 0 := ne_of_gt (dim_pos Γ v)
      field_simp
    rw [hL, hR] at hwc
    exact hwc
  have h2 : ∀ u : Γ.V, A u * B u ≤ (Γ.δ * Γ.dim u) * B u := fun u =>
    mul_le_mul_of_nonneg_right (mult_dim_finset_le Γ Vk u) (hB_nonneg u)
  have h3 : ∑ u ∈ Vk1, (Γ.δ * Γ.dim u) * B u ≤ Γ.δ ^ 2 * (commutantDim Γ k : ℝ) := by
    calc
      ∑ u ∈ Vk1, (Γ.δ * Γ.dim u) * B u
          = ∑ u ∈ Vk1, ∑ v ∈ Vk,
              Γ.δ * ((walkCount Γ k Γ.star v : ℝ) ^ 2 / Γ.dim v) *
                ((Γ.mult v u : ℝ) * Γ.dim u) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [B, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Γ.mult_symm u v]
            ring
      _ = ∑ v ∈ Vk,
            Γ.δ * ((walkCount Γ k Γ.star v : ℝ) ^ 2 / Γ.dim v) *
              (∑ u ∈ Vk1, (Γ.mult v u : ℝ) * Γ.dim u) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      _ ≤ ∑ v ∈ Vk,
            Γ.δ * ((walkCount Γ k Γ.star v : ℝ) ^ 2 / Γ.dim v) * (Γ.δ * Γ.dim v) := by
            refine Finset.sum_le_sum fun v _ => ?_
            refine mul_le_mul_of_nonneg_left (mult_dim_finset_le Γ Vk1 v) ?_
            exact mul_nonneg (le_of_lt (δ_pos Γ))
              (div_nonneg (sq_nonneg _) (le_of_lt (dim_pos Γ v)))
      _ = Γ.δ ^ 2 * ∑ v ∈ Vk, (walkCount Γ k Γ.star v : ℝ) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hd : Γ.dim v ≠ 0 := ne_of_gt (dim_pos Γ v)
            field_simp
      _ = Γ.δ ^ 2 * (commutantDim Γ k : ℝ) := by
            rw [commutantDim_eq_sum]
            push_cast
            rfl
  exact ⟨h1, h2, h3⟩

private lemma commutantDim_succ_le (Γ : PrincipalGraph) (k : ℕ) :
    (commutantDim Γ (k + 1) : ℝ) ≤ Γ.δ ^ 2 * (commutantDim Γ k : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := schur_chain Γ k
  rw [commutantDim_eq_sum Γ (k + 1)]
  push_cast
  calc
    ∑ u ∈ (walkCount_support_finite Γ (k + 1) Γ.star).toFinset,
        (walkCount Γ (k + 1) Γ.star u : ℝ) ^ 2
        ≤ ∑ u ∈ (walkCount_support_finite Γ (k + 1) Γ.star).toFinset,
            (Γ.δ * Γ.dim u) *
              ∑ v ∈ (walkCount_support_finite Γ k Γ.star).toFinset,
                (Γ.mult u v : ℝ) * ((walkCount Γ k Γ.star v : ℝ) ^ 2 / Γ.dim v) := by
          refine Finset.sum_le_sum fun u _ => (h1 u).trans (h2 u)
    _ ≤ Γ.δ ^ 2 * (commutantDim Γ k : ℝ) := h3

private lemma commutantDim_le_pow (Γ : PrincipalGraph) (k : ℕ) :
    (commutantDim Γ k : ℝ) ≤ (Γ.δ ^ 2) ^ k := by
  induction k with
  | zero => simp [commutantDim_zero]
  | succ k ih =>
    calc
      (commutantDim Γ (k + 1) : ℝ) ≤ Γ.δ ^ 2 * (commutantDim Γ k : ℝ) :=
        commutantDim_succ_le Γ k
      _ ≤ Γ.δ ^ 2 * (Γ.δ ^ 2) ^ k :=
        mul_le_mul_of_nonneg_left ih (le_of_lt (δ_sq_pos Γ))
      _ = (Γ.δ ^ 2) ^ (k + 1) := by rw [pow_succ' (Γ.δ ^ 2) k]

private lemma ratio_antitone (Γ : PrincipalGraph) :
    Antitone (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hpos : 0 < (Γ.δ ^ 2) ^ k := pow_pos (δ_sq_pos Γ) k
  have hpos1 : 0 < (Γ.δ ^ 2) ^ (k + 1) := pow_pos (δ_sq_pos Γ) (k + 1)
  rw [div_le_div_iff₀ hpos1 hpos]
  calc
    (commutantDim Γ (k + 1) : ℝ) * (Γ.δ ^ 2) ^ k
        ≤ (Γ.δ ^ 2 * (commutantDim Γ k : ℝ)) * (Γ.δ ^ 2) ^ k :=
      mul_le_mul_of_nonneg_right (commutantDim_succ_le Γ k) (le_of_lt hpos)
    _ = (commutantDim Γ k : ℝ) * (Γ.δ ^ 2) ^ (k + 1) := by rw [pow_succ' (Γ.δ ^ 2) k]; ring

private lemma ratio_tendsto (Γ : PrincipalGraph) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧
      Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k) atTop (nhds L) := by
  let r : ℕ → ℝ := fun k => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k
  have h0 : ∀ k, 0 ≤ r k := fun k =>
    div_nonneg (Nat.cast_nonneg _) (le_of_lt (pow_pos (δ_sq_pos Γ) k))
  have hbdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨k, rfl⟩; exact h0 k⟩
  have ht : Tendsto r atTop (nhds (⨅ k, r k)) :=
    tendsto_atTop_ciInf (ratio_antitone Γ) hbdd
  refine ⟨⨅ k, r k, ?_, ?_, ht⟩
  · exact le_ciInf h0
  · calc
      ⨅ k, r k ≤ r 0 := ciInf_le hbdd 0
      _ = 1 := by simp [r, commutantDim_zero]

private lemma reflTransGen_symm (Γ : PrincipalGraph) {u v : Γ.V}
    (h : Relation.ReflTransGen (fun x y => 0 < Γ.mult x y) u v) :
    Relation.ReflTransGen (fun x y => 0 < Γ.mult x y) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hxy ih =>
    exact Relation.ReflTransGen.head (by rw [Γ.mult_symm]; exact hxy) ih

private lemma connected_between (Γ : PrincipalGraph) (u v : Γ.V) :
    Relation.ReflTransGen (fun x y => 0 < Γ.mult x y) u v :=
  (reflTransGen_symm Γ (Γ.connected u)).trans (Γ.connected v)

private lemma finite_of_commutantDim_succ_eq (Γ : PrincipalGraph) (k : ℕ)
    (heq : (commutantDim Γ (k + 1) : ℝ) = Γ.δ ^ 2 * (commutantDim Γ k : ℝ)) :
    Finite Γ.V := by
  classical
  let Vk := (walkCount_support_finite Γ k Γ.star).toFinset
  let Vk1 := (walkCount_support_finite Γ (k + 1) Γ.star).toFinset
  let A : Γ.V → ℝ := fun u => ∑ v ∈ Vk, (Γ.mult u v : ℝ) * Γ.dim v
  let B : Γ.V → ℝ := fun u =>
    ∑ v ∈ Vk, (Γ.mult u v : ℝ) * ((walkCount Γ k Γ.star v : ℝ) ^ 2 / Γ.dim v)
  obtain ⟨h1, h2, h3⟩ := schur_chain Γ k
  have hdim1 : (commutantDim Γ (k + 1) : ℝ) =
      ∑ u ∈ Vk1, (walkCount Γ (k + 1) Γ.star u : ℝ) ^ 2 := by
    rw [commutantDim_eq_sum]
    push_cast
    rfl
  have hle1 : ∑ u ∈ Vk1, (walkCount Γ (k + 1) Γ.star u : ℝ) ^ 2 ≤ ∑ u ∈ Vk1, A u * B u :=
    Finset.sum_le_sum fun u _ => h1 u
  have hle2 : ∑ u ∈ Vk1, A u * B u ≤ ∑ u ∈ Vk1, (Γ.δ * Γ.dim u) * B u :=
    Finset.sum_le_sum fun u _ => h2 u
  have hsum_eq : ∑ u ∈ Vk1, A u * B u = ∑ u ∈ Vk1, (Γ.δ * Γ.dim u) * B u := by
    linarith
  have hpt : ∀ u ∈ Vk1, A u * B u = (Γ.δ * Γ.dim u) * B u :=
    (Finset.sum_eq_sum_iff_of_le (fun u _ => h2 u)).mp hsum_eq
  have hclosed_Vk1 : ∀ u ∈ Vk1, ∀ v : Γ.V, 0 < Γ.mult u v → v ∈ Vk := by
    intro u hu v huv
    have hgu_pos : 0 < (walkCount Γ (k + 1) Γ.star u : ℝ) := by
      have hne : walkCount Γ (k + 1) Γ.star u ≠ 0 :=
        (walkCount_support_finite Γ (k + 1) Γ.star).mem_toFinset.mp hu
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hAB_pos : 0 < A u * B u := lt_of_lt_of_le (sq_pos_of_pos hgu_pos) (h1 u)
    have hB_ne : B u ≠ 0 := by
      intro hB0
      rw [hB0, mul_zero] at hAB_pos
      exact lt_irrefl 0 hAB_pos
    have hAu : A u = Γ.δ * Γ.dim u := mul_right_cancel₀ hB_ne (hpt u hu)
    by_contra hv_not
    have hle_ins : ∑ w ∈ insert v Vk, (Γ.mult u w : ℝ) * Γ.dim w ≤ Γ.δ * Γ.dim u :=
      mult_dim_finset_le Γ (insert v Vk) u
    rw [Finset.sum_insert hv_not] at hle_ins
    have hterm_pos : 0 < (Γ.mult u v : ℝ) * Γ.dim v :=
      mul_pos (Nat.cast_pos.mpr huv) (dim_pos Γ v)
    change (Γ.mult u v : ℝ) * Γ.dim v + A u ≤ Γ.δ * Γ.dim u at hle_ins
    linarith
  have hclosed_Vk : ∀ v ∈ Vk, ∀ u : Γ.V, 0 < Γ.mult v u → u ∈ Vk1 := by
    intro v hv u hvu
    rw [(walkCount_support_finite Γ (k + 1) Γ.star).mem_toFinset]
    have hfv : walkCount Γ k Γ.star v ≠ 0 :=
      (walkCount_support_finite Γ k Γ.star).mem_toFinset.mp hv
    have hpos : 0 < walkCount Γ (k + 1) Γ.star u := by
      have hreal : 0 < (walkCount Γ (k + 1) Γ.star u : ℝ) := by
        rw [walkCount_star_succ_eq_sum]
        refine Finset.single_le_sum (f := fun w => (Γ.mult u w : ℝ) * (walkCount Γ k Γ.star w : ℝ))
          (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hv |>.trans_lt' ?_
        rw [Γ.mult_symm u v]
        exact mul_pos (Nat.cast_pos.mpr hvu) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfv))
      exact Nat.cast_pos.mp hreal
    exact Nat.ne_of_gt hpos
  let S : Finset Γ.V := Vk ∪ Vk1
  have hS_closed : ∀ x ∈ S, ∀ y : Γ.V, 0 < Γ.mult x y → y ∈ S := by
    intro x hx y hxy
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_right _ (hclosed_Vk x hx y hxy)
    · exact Finset.mem_union_left _ (hclosed_Vk1 x hx y hxy)
  obtain ⟨x₀, hx₀⟩ := walkCount_support_nonempty Γ k Γ.star
  have hmem_all : ∀ z : Γ.V, z ∈ S := by
    intro z
    have hconn := connected_between Γ x₀ z
    induction hconn with
    | refl => exact Finset.mem_union_left _ hx₀
    | tail _ hxy ih => exact hS_closed _ ih _ hxy
  have huniv : (Set.univ : Set Γ.V) ⊆ (S : Set Γ.V) := fun z _ => hmem_all z
  exact Set.finite_univ_iff.mp (S.finite_toSet.subset huniv)

/-! ### Section 3: Equivalence `IsFiniteDepth Γ ↔ Finite Γ.V` -/

private lemma isFiniteDepth_of_finite (Γ : PrincipalGraph) (hfin : Finite Γ.V) :
    IsFiniteDepth Γ := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  refine ⟨Fintype.card Γ.V, fun k => ?_⟩
  refine ⟨Set.toFinite _, ?_⟩
  rw [Set.ncard_eq_toFinset_card']
  exact Finset.card_le_univ _

private lemma walkCount_add_two_pos (Γ : PrincipalGraph) (k : ℕ) (v : Γ.V)
    (h : 0 < walkCount Γ k Γ.star v) :
    0 < walkCount Γ (k + 2) Γ.star v := by
  have h2 : 0 < walkCount Γ 2 Γ.star Γ.star := by
    rw [← commutantDim_eq_walkCount Γ 1]
    exact commutantDim_pos Γ 1
  have hmem : Γ.star ∈ (walkCount_support_finite Γ 2 Γ.star).toFinset :=
    (walkCount_support_finite Γ 2 Γ.star).mem_toFinset.mpr (Nat.ne_of_gt h2)
  rw [Nat.add_comm k 2, walkCount_add_eq_sum]
  exact Finset.single_le_sum (f := fun w => walkCount Γ 2 Γ.star w * walkCount Γ k w v)
    (fun _ _ => Nat.zero_le _) hmem |>.trans_lt' (Nat.mul_pos h2 h)

private lemma walkCount_add_two_mul_pos (Γ : PrincipalGraph) (k m : ℕ) (v : Γ.V)
    (h : 0 < walkCount Γ k Γ.star v) :
    0 < walkCount Γ (k + 2 * m) Γ.star v := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have heq : k + 2 * (m + 1) = (k + 2 * m) + 2 := by omega
    rw [heq]
    exact walkCount_add_two_pos Γ (k + 2 * m) v ih

private lemma exists_walkCount_pos_of_reflTransGen (Γ : PrincipalGraph) {u v : Γ.V}
    (h : Relation.ReflTransGen (fun x y => 0 < Γ.mult x y) u v) :
    ∃ n : ℕ, 0 < walkCount Γ n u v := by
  induction h with
  | refl => exact ⟨0, by rw [walkCount_zero_self]; omega⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    have hmem : b ∈ (walkCount_support_finite Γ n u).toFinset :=
      (walkCount_support_finite Γ n u).mem_toFinset.mpr (Nat.ne_of_gt hn)
    rw [walkCount_add_eq_sum]
    refine Finset.single_le_sum (f := fun w => walkCount Γ n u w * walkCount Γ 1 w c)
      (fun _ _ => Nat.zero_le _) hmem |>.trans_lt' ?_
    rw [walkCount_one]
    exact Nat.mul_pos hn hbc

private lemma finite_of_isFiniteDepth (Γ : PrincipalGraph) (hfd : IsFiniteDepth Γ) :
    Finite Γ.V := by
  obtain ⟨W, hW⟩ := hfd
  have hchain : ∀ p : ℕ, (⋃ m : ℕ, {v : Γ.V | 0 < walkCount Γ (2 * m + p) Γ.star v}).Finite := by
    intro p
    by_contra hinf
    have hInf : (⋃ m : ℕ, {v : Γ.V | 0 < walkCount Γ (2 * m + p) Γ.star v}).Infinite := hinf
    obtain ⟨F, hFsub, hFcard⟩ := hInf.exists_subset_card_eq (W + 1)
    have hidx : ∀ v : Γ.V, ∃ m : ℕ, v ∈ F → 0 < walkCount Γ (2 * m + p) Γ.star v := by
      intro v
      by_cases hv : v ∈ F
      · have hvU := hFsub hv
        rw [Set.mem_iUnion] at hvU
        obtain ⟨m, hm⟩ := hvU
        exact ⟨m, fun _ => hm⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose f hf using hidx
    let M : ℕ := F.sup f
    have hFsubM : (F : Set Γ.V) ⊆ {v : Γ.V | 0 < walkCount Γ (2 * M + p) Γ.star v} := by
      intro v hv
      have hfm : f v ≤ M := Finset.le_sup hv
      have hpos := hf v hv
      have hstep := walkCount_add_two_mul_pos Γ (2 * f v + p) (M - f v) v hpos
      have heq : 2 * f v + p + 2 * (M - f v) = 2 * M + p := by omega
      rwa [heq] at hstep
    have hcard_le : (F : Set Γ.V).ncard ≤
        {v : Γ.V | 0 < walkCount Γ (2 * M + p) Γ.star v}.ncard :=
      Set.ncard_le_ncard hFsubM (hW (2 * M + p)).1
    rw [Set.ncard_coe_finset, hFcard] at hcard_le
    have hleW := (hW (2 * M + p)).2
    omega
  have hE := hchain 0
  have hO := hchain 1
  have huniv : (Set.univ : Set Γ.V) ⊆
      (⋃ m : ℕ, {v : Γ.V | 0 < walkCount Γ (2 * m + 0) Γ.star v}) ∪
      (⋃ m : ℕ, {v : Γ.V | 0 < walkCount Γ (2 * m + 1) Γ.star v}) := by
    intro v _
    obtain ⟨n, hn⟩ := exists_walkCount_pos_of_reflTransGen Γ (Γ.connected v)
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      simpa [two_mul] using hn
    · right
      exact Set.mem_iUnion.mpr ⟨m, hn⟩
  exact Set.finite_univ_iff.mp ((hE.union hO).subset huniv)

/-! ### Section 4: `Finite Γ.V → L > 0` -/

private lemma sum_even_eq_sum_all {V : Type} [Fintype V] (p : V → Bool) (f : V → ℝ)
    (hodd : ∀ v, p v ≠ false → f v = 0) :
    ∑ v : {v : V // p v = false}, f v.1 = ∑ v : V, f v := by
  classical
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun v => p v = false) f
  have h0 : ∑ v : {v : V // ¬ p v = false}, f v.1 = 0 :=
    Finset.sum_eq_zero fun v _ => hodd v.1 v.2
  linarith

private lemma sum_even_le_sum_all {V : Type} [Fintype V] (p : V → Bool) (f : V → ℝ)
    (hnn : ∀ v, 0 ≤ f v) :
    ∑ v : {v : V // p v = false}, f v.1 ≤ ∑ v : V, f v := by
  classical
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun v => p v = false) f
  have hge : 0 ≤ ∑ v : {v : V // ¬ p v = false}, f v.1 :=
    Finset.sum_nonneg fun v _ => hnn v.1
  linarith

private lemma limit_pos_of_finite (Γ : PrincipalGraph) (hfin : Finite Γ.V)
    {L : ℝ} (hL : Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k) atTop (nhds L)) :
    0 < L := by
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let E := {v : Γ.V // Γ.parity v = false}
  let S : ℝ := ∑ v : E, Γ.dim v.1 ^ 2
  have hS_pos : 0 < S := by
    have hmem : (⟨Γ.star, Γ.parity_star⟩ : E) ∈ (Finset.univ : Finset E) := Finset.mem_univ _
    exact Finset.single_le_sum (f := fun v : E => Γ.dim v.1 ^ 2)
      (fun _ _ => sq_nonneg _) hmem |>.trans_lt' (by simp [Γ.dim_star])
  have hlb : ∀ k : ℕ, S⁻¹ ≤ (commutantDim Γ (2 * k) : ℝ) / (Γ.δ ^ 2) ^ (2 * k) := by
    intro k
    have hsum_all : ∑ v : Γ.V, (walkCount Γ (2 * k) Γ.star v : ℝ) * Γ.dim v = Γ.δ ^ (2 * k) := by
      have h1 := walkCount_dim_sum Γ (2 * k) Γ.star
      rw [Γ.dim_star, mul_one] at h1
      rw [← h1]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      have h0 : walkCount Γ (2 * k) Γ.star v = 0 := by
        by_contra hne
        exact hv ((walkCount_support_finite Γ (2 * k) Γ.star).mem_toFinset.mpr hne)
      simp [h0]
    have hsum_even : ∑ v : E, (walkCount Γ (2 * k) Γ.star v.1 : ℝ) * Γ.dim v.1 =
        Γ.δ ^ (2 * k) := by
      rw [← hsum_all]
      refine sum_even_eq_sum_all Γ.parity (fun v => (walkCount Γ (2 * k) Γ.star v : ℝ) * Γ.dim v) ?_
      intro v hodd
      have h0 : walkCount Γ (2 * k) Γ.star v = 0 := by
        by_contra hne
        have hp := walkCount_parity Γ (2 * k) Γ.star v (Nat.pos_of_ne_zero hne)
        simp [Γ.parity_star] at hp
        exact hodd hp
      simp [h0]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
      (fun v => (walkCount Γ (2 * k) Γ.star v.1 : ℝ)) (fun v => Γ.dim v.1)
    rw [hsum_even] at hcs
    have hsq_le : ∑ v : E, (walkCount Γ (2 * k) Γ.star v.1 : ℝ) ^ 2 ≤
        (commutantDim Γ (2 * k) : ℝ) := by
      rw [commutantDim_eq_sum]
      push_cast
      have hle_univ : ∑ v : E, (walkCount Γ (2 * k) Γ.star v.1 : ℝ) ^ 2 ≤
          ∑ v : Γ.V, (walkCount Γ (2 * k) Γ.star v : ℝ) ^ 2 :=
        sum_even_le_sum_all Γ.parity (fun v => (walkCount Γ (2 * k) Γ.star v : ℝ) ^ 2)
          (fun _ => sq_nonneg _)
      have heq_univ : ∑ v ∈ (walkCount_support_finite Γ (2 * k) Γ.star).toFinset,
          (walkCount Γ (2 * k) Γ.star v : ℝ) ^ 2 =
          ∑ v : Γ.V, (walkCount Γ (2 * k) Γ.star v : ℝ) ^ 2 := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv
        have h0 : walkCount Γ (2 * k) Γ.star v = 0 := by
          by_contra hne
          exact hv ((walkCount_support_finite Γ (2 * k) Γ.star).mem_toFinset.mpr hne)
        simp [h0]
      linarith
    have hpow : (Γ.δ ^ (2 * k)) ^ 2 = (Γ.δ ^ 2) ^ (2 * k) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hcomb : (Γ.δ ^ 2) ^ (2 * k) ≤ (commutantDim Γ (2 * k) : ℝ) * S := by
      rw [← hpow]
      exact hcs.trans (mul_le_mul_of_nonneg_right hsq_le (le_of_lt hS_pos))
    have hdp : 0 < (Γ.δ ^ 2) ^ (2 * k) := pow_pos (δ_sq_pos Γ) (2 * k)
    rw [le_div_iff₀ hdp]
    calc
      S⁻¹ * (Γ.δ ^ 2) ^ (2 * k) ≤ S⁻¹ * ((commutantDim Γ (2 * k) : ℝ) * S) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (le_of_lt hS_pos))
      _ = (commutantDim Γ (2 * k) : ℝ) := by field_simp [ne_of_gt hS_pos]
  have ht2 : Tendsto (fun k : ℕ => (commutantDim Γ (2 * k) : ℝ) / (Γ.δ ^ 2) ^ (2 * k))
      atTop (nhds L) :=
    hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have hS_inv_le : S⁻¹ ≤ L := ge_of_tendsto ht2 (Eventually.of_forall hlb)
  exact lt_of_lt_of_le (inv_pos.mpr hS_pos) hS_inv_le

/-! ### Section 5: `L > 0 → Finite Γ.V` and exact limit formula via `ℓ²(V)` Cauchy limit -/

private noncomputable def sFun (Γ : PrincipalGraph) (k : ℕ) (v : Γ.V) : ℝ :=
  (walkCount Γ (2 * k) Γ.star v : ℝ) / (Γ.δ ^ 2) ^ k

private lemma sFun_memℓp (Γ : PrincipalGraph) (k : ℕ) :
    Memℓp (sFun Γ k) 2 := by
  apply memℓp_gen
  apply summable_of_ne_finset_zero (s := (walkCount_support_finite Γ (2 * k) Γ.star).toFinset)
  intro v hv
  have h0 : walkCount Γ (2 * k) Γ.star v = 0 := by
    by_contra hne
    exact hv ((walkCount_support_finite Γ (2 * k) Γ.star).mem_toFinset.mpr hne)
  simp [sFun, h0]

private noncomputable def sVec (Γ : PrincipalGraph) (k : ℕ) :
    lp (fun _ : Γ.V => ℝ) 2 :=
  ⟨sFun Γ k, sFun_memℓp Γ k⟩

private lemma lp_norm_sq_eq_tsum {α : Type*} (f : lp (fun _ : α => ℝ) 2) :
    ‖f‖ ^ 2 = ∑' v, (f v) ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma lp_summable_sq {α : Type*} (f : lp (fun _ : α => ℝ) 2) :
    Summable (fun v => (f v) ^ 2) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := (memℓp_gen_iff hp).mp f.property
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h
  exact h

private lemma sFun_inner_tsum (Γ : PrincipalGraph) (k m : ℕ) :
    ∑' v : Γ.V, sFun Γ k v * sFun Γ m v =
      (commutantDim Γ (k + m) : ℝ) / (Γ.δ ^ 2) ^ (k + m) := by
  let S := (walkCount_support_finite Γ (2 * k) Γ.star).toFinset
  have hts : ∑' v : Γ.V, sFun Γ k v * sFun Γ m v = ∑ v ∈ S, sFun Γ k v * sFun Γ m v := by
    apply tsum_eq_sum
    intro v hv
    have h0 : walkCount Γ (2 * k) Γ.star v = 0 := by
      by_contra hne
      exact hv ((walkCount_support_finite Γ (2 * k) Γ.star).mem_toFinset.mpr hne)
    simp [sFun, h0]
  rw [hts]
  have h1 : ∑ v ∈ S, (walkCount Γ (2 * k) Γ.star v : ℝ) * (walkCount Γ (2 * m) Γ.star v : ℝ) =
      (commutantDim Γ (k + m) : ℝ) := by
    rw [commutantDim_eq_walkCount, show 2 * (k + m) = 2 * k + 2 * m by omega,
      walkCount_add_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [walkCount_symm Γ (2 * m) v Γ.star]
  calc
    ∑ v ∈ S, sFun Γ k v * sFun Γ m v
        = (∑ v ∈ S, (walkCount Γ (2 * k) Γ.star v : ℝ) * (walkCount Γ (2 * m) Γ.star v : ℝ)) /
            ((Γ.δ ^ 2) ^ k * (Γ.δ ^ 2) ^ m) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => by simp only [sFun]; ring
    _ = (commutantDim Γ (k + m) : ℝ) / (Γ.δ ^ 2) ^ (k + m) := by
          rw [h1, pow_add]

private lemma sVec_sub_norm_sq (Γ : PrincipalGraph) (k m : ℕ) :
    ‖sVec Γ k - sVec Γ m‖ ^ 2 =
      (commutantDim Γ (2 * k) : ℝ) / (Γ.δ ^ 2) ^ (2 * k) +
      (commutantDim Γ (2 * m) : ℝ) / (Γ.δ ^ 2) ^ (2 * m) -
      2 * ((commutantDim Γ (k + m) : ℝ) / (Γ.δ ^ 2) ^ (k + m)) := by
  classical
  rw [lp_norm_sq_eq_tsum]
  let S := (walkCount_support_finite Γ (2 * k) Γ.star).toFinset ∪
    (walkCount_support_finite Γ (2 * m) Γ.star).toFinset
  have hts : ∑' v, ((sVec Γ k - sVec Γ m) v) ^ 2 =
      ∑ v ∈ S, (sFun Γ k v - sFun Γ m v) ^ 2 := by
    apply tsum_eq_sum
    intro v hv
    have hk : walkCount Γ (2 * k) Γ.star v = 0 := by
      by_contra hne
      exact hv (Finset.mem_union_left _
        ((walkCount_support_finite Γ (2 * k) Γ.star).mem_toFinset.mpr hne))
    have hm : walkCount Γ (2 * m) Γ.star v = 0 := by
      by_contra hne
      exact hv (Finset.mem_union_right _
        ((walkCount_support_finite Γ (2 * m) Γ.star).mem_toFinset.mpr hne))
    change (sFun Γ k v - sFun Γ m v) ^ 2 = 0
    simp [sFun, hk, hm]
  rw [hts]
  have hexp : ∑ v ∈ S, (sFun Γ k v - sFun Γ m v) ^ 2 =
      (∑ v ∈ S, sFun Γ k v * sFun Γ k v) + (∑ v ∈ S, sFun Γ m v * sFun Γ m v) -
      2 * (∑ v ∈ S, sFun Γ k v * sFun Γ m v) := by
    have hpt : ∀ v, (sFun Γ k v - sFun Γ m v) ^ 2 =
        sFun Γ k v * sFun Γ k v + sFun Γ m v * sFun Γ m v - 2 * (sFun Γ k v * sFun Γ m v) := by
      intro v; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hkm : ∑ v ∈ S, sFun Γ k v * sFun Γ m v =
      (commutantDim Γ (k + m) : ℝ) / (Γ.δ ^ 2) ^ (k + m) := by
    rw [← sFun_inner_tsum Γ k m]
    symm
    apply tsum_eq_sum
    intro v hv
    have hk : walkCount Γ (2 * k) Γ.star v = 0 := by
      by_contra hne
      exact hv (Finset.mem_union_left _
        ((walkCount_support_finite Γ (2 * k) Γ.star).mem_toFinset.mpr hne))
    simp [sFun, hk]
  have hkk : ∑ v ∈ S, sFun Γ k v * sFun Γ k v =
      (commutantDim Γ (2 * k) : ℝ) / (Γ.δ ^ 2) ^ (2 * k) := by
    rw [show 2 * k = k + k by omega, ← sFun_inner_tsum Γ k k]
    symm
    apply tsum_eq_sum
    intro v hv
    have hk : walkCount Γ (2 * k) Γ.star v = 0 := by
      by_contra hne
      exact hv (Finset.mem_union_left _
        ((walkCount_support_finite Γ (2 * k) Γ.star).mem_toFinset.mpr hne))
    simp [sFun, hk]
  have hmm : ∑ v ∈ S, sFun Γ m v * sFun Γ m v =
      (commutantDim Γ (2 * m) : ℝ) / (Γ.δ ^ 2) ^ (2 * m) := by
    rw [show 2 * m = m + m by omega, ← sFun_inner_tsum Γ m m]
    symm
    apply tsum_eq_sum
    intro v hv
    have hm : walkCount Γ (2 * m) Γ.star v = 0 := by
      by_contra hne
      exact hv (Finset.mem_union_right _
        ((walkCount_support_finite Γ (2 * m) Γ.star).mem_toFinset.mpr hne))
    simp [sFun, hm]
  rw [hkk, hmm, hkm]

private lemma sVec_norm_sq (Γ : PrincipalGraph) (k : ℕ) :
    ‖sVec Γ k‖ ^ 2 = (commutantDim Γ (2 * k) : ℝ) / (Γ.δ ^ 2) ^ (2 * k) := by
  rw [lp_norm_sq_eq_tsum, show 2 * k = k + k by omega, ← sFun_inner_tsum Γ k k]
  refine tsum_congr fun v => ?_
  change (sFun Γ k v) ^ 2 = sFun Γ k v * sFun Γ k v
  rw [sq]

private lemma exists_harmonic_lp_limit (Γ : PrincipalGraph) {L : ℝ}
    (hL : Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k) atTop (nhds L)) :
    ∃ u : lp (fun _ : Γ.V => ℝ) 2,
      (∀ v : Γ.V, 0 ≤ u v) ∧
      (∀ v : Γ.V, Γ.parity v = true → u v = 0) ∧
      u Γ.star = L ∧
      (∑' v, (u v) ^ 2 = L) ∧
      (∀ v : Γ.V,
        ∑ w ∈ (walkCount_support_finite Γ 2 v).toFinset, (walkCount Γ 2 v w : ℝ) * u w =
          Γ.δ ^ 2 * u v) := by
  let r : ℕ → ℝ := fun k => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k
  have hcauchy : CauchySeq (sVec Γ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL (ε ^ 2 / 4) hε'
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq_norm]
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hN (2 * k) (by omega))
    have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hN (2 * m) (by omega))
    have h3 := abs_lt.mp (by simpa [Real.dist_eq] using hN (k + m) (by omega))
    have hsq : ‖sVec Γ k - sVec Γ m‖ ^ 2 < ε ^ 2 := by
      rw [sVec_sub_norm_sq Γ k m]
      linarith
    have hnn : 0 ≤ ‖sVec Γ k - sVec Γ m‖ := norm_nonneg _
    nlinarith
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_pt : ∀ v : Γ.V, Tendsto (fun k => sFun Γ k v) atTop (nhds (u v)) := by
    intro v
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hle : ‖(sVec Γ k - u) v‖ ≤ ‖sVec Γ k - u‖ :=
      lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (sVec Γ k - u) v
    have hd : dist (sFun Γ k v) (u v) = ‖(sVec Γ k - u) v‖ := by
      rw [Real.dist_eq]; rfl
    rw [hd]
    exact lt_of_le_of_lt hle (by simpa [dist_eq_norm] using hN k hk)
  have hu_nonneg : ∀ v : Γ.V, 0 ≤ u v := fun v =>
    ge_of_tendsto (hu_pt v) (Eventually.of_forall fun k =>
      div_nonneg (Nat.cast_nonneg _) (le_of_lt (pow_pos (δ_sq_pos Γ) k)))
  have hu_odd : ∀ v : Γ.V, Γ.parity v = true → u v = 0 := by
    intro v hv
    have hzero : ∀ k : ℕ, sFun Γ k v = 0 := by
      intro k
      have h0 : walkCount Γ (2 * k) Γ.star v = 0 := by
        by_contra hne
        have hp := walkCount_parity Γ (2 * k) Γ.star v (Nat.pos_of_ne_zero hne)
        simp [Γ.parity_star, hv] at hp
      simp [sFun, h0]
    have ht0 : Tendsto (fun k => sFun Γ k v) atTop (nhds 0) := by
      simp_rw [hzero]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hu_pt v) ht0
  have hu_star : u Γ.star = L := by
    have hreq : ∀ k : ℕ, sFun Γ k Γ.star = r k := fun k => by
      simp [sFun, r, commutantDim_eq_walkCount]
    have hts : Tendsto (fun k => sFun Γ k Γ.star) atTop (nhds L) := by
      simp_rw [hreq]; exact hL
    exact tendsto_nhds_unique (hu_pt Γ.star) hts
  have hu_norm_sq : ∑' v, (u v) ^ 2 = L := by
    rw [← lp_norm_sq_eq_tsum u]
    have h1 : Tendsto (fun k => ‖sVec Γ k‖ ^ 2) atTop (nhds (‖u‖ ^ 2)) :=
      (hu.norm).pow 2
    have h2 : Tendsto (fun k => ‖sVec Γ k‖ ^ 2) atTop (nhds L) := by
      simp_rw [sVec_norm_sq]
      exact hL.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    exact tendsto_nhds_unique h1 h2
  have hu_harm : ∀ v : Γ.V,
      ∑ w ∈ (walkCount_support_finite Γ 2 v).toFinset, (walkCount Γ 2 v w : ℝ) * u w =
        Γ.δ ^ 2 * u v := by
    intro v
    have hstep : ∀ k : ℕ,
        ∑ w ∈ (walkCount_support_finite Γ 2 v).toFinset, (walkCount Γ 2 v w : ℝ) * sFun Γ k w =
          Γ.δ ^ 2 * sFun Γ (k + 1) v := by
      intro k
      have hwc : (walkCount Γ (2 + 2 * k) v Γ.star : ℝ) =
          ∑ w ∈ (walkCount_support_finite Γ 2 v).toFinset,
            (walkCount Γ 2 v w : ℝ) * (walkCount Γ (2 * k) Γ.star w : ℝ) := by
        rw [walkCount_add_eq_sum]
        push_cast
        refine Finset.sum_congr rfl fun w _ => by rw [walkCount_symm Γ (2 * k) w Γ.star]
      have hnum : walkCount Γ (2 + 2 * k) v Γ.star = walkCount Γ (2 * (k + 1)) Γ.star v := by
        rw [walkCount_symm, show 2 + 2 * k = 2 * (k + 1) by omega]
      calc
        ∑ w ∈ (walkCount_support_finite Γ 2 v).toFinset, (walkCount Γ 2 v w : ℝ) * sFun Γ k w
            = (∑ w ∈ (walkCount_support_finite Γ 2 v).toFinset,
                (walkCount Γ 2 v w : ℝ) * (walkCount Γ (2 * k) Γ.star w : ℝ)) / (Γ.δ ^ 2) ^ k := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun w _ => by simp only [sFun]; ring
        _ = (walkCount Γ (2 * (k + 1)) Γ.star v : ℝ) / (Γ.δ ^ 2) ^ k := by rw [← hwc, hnum]
        _ = Γ.δ ^ 2 * sFun Γ (k + 1) v := by
              simp only [sFun]
              rw [pow_succ' (Γ.δ ^ 2) k]
              have hne : Γ.δ ≠ 0 := ne_of_gt (δ_pos Γ)
              field_simp [hne]
    have htL : Tendsto
        (fun k => ∑ w ∈ (walkCount_support_finite Γ 2 v).toFinset,
          (walkCount Γ 2 v w : ℝ) * sFun Γ k w)
        atTop
        (nhds (∑ w ∈ (walkCount_support_finite Γ 2 v).toFinset,
          (walkCount Γ 2 v w : ℝ) * u w)) :=
      tendsto_finsetSum _ fun w _ => (hu_pt w).const_mul _
    have htR : Tendsto (fun k => Γ.δ ^ 2 * sFun Γ (k + 1) v) atTop (nhds (Γ.δ ^ 2 * u v)) :=
      ((hu_pt v).comp (tendsto_add_atTop_nat 1)).const_mul _
    simp_rw [hstep] at htL
    exact tendsto_nhds_unique htL htR
  exact ⟨u, hu_nonneg, hu_odd, hu_star, hu_norm_sq, hu_harm⟩

private lemma finite_and_formula_of_limit_pos (Γ : PrincipalGraph) {L : ℝ}
    (hLpos : 0 < L)
    (hL : Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k) atTop (nhds L)) :
    Finite Γ.V ∧ L = (∑' v : {v : Γ.V // Γ.parity v = false}, Γ.dim v.1 ^ 2)⁻¹ := by
  obtain ⟨u, _, hu_odd, hu_star, hu_norm_sq, hu_harm⟩ := exists_harmonic_lp_limit Γ hL
  -- Maximum principle on the finite set `{v | L ≤ u v / dim v}`
  have hsum_sq : Summable (fun v => (u v) ^ 2) := lp_summable_sq u
  have hbig_fin : {v : Γ.V | L ^ 2 ≤ (u v) ^ 2}.Finite := by
    by_contra hinf
    have hInf : {v : Γ.V | L ^ 2 ≤ (u v) ^ 2}.Infinite := hinf
    obtain ⟨N, hN⟩ := exists_nat_gt (L / L ^ 2)
    obtain ⟨F, hFsub, hFcard⟩ := hInf.exists_subset_card_eq N
    have hle1 : (N : ℝ) * L ^ 2 ≤ ∑ v ∈ F, (u v) ^ 2 := by
      calc
        (N : ℝ) * L ^ 2 = ∑ _v ∈ F, L ^ 2 := by simp [hFcard]
        _ ≤ ∑ v ∈ F, (u v) ^ 2 := Finset.sum_le_sum fun v hv => hFsub hv
    have hle2 : ∑ v ∈ F, (u v) ^ 2 ≤ ∑' v, (u v) ^ 2 :=
      hsum_sq.sum_le_tsum F (fun _ _ => sq_nonneg _)
    rw [hu_norm_sq] at hle2
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hLpos
    have hN' : L < (N : ℝ) * L ^ 2 := (div_lt_iff₀ hL2).mp hN
    linarith
  have hT_sub : {v : Γ.V | L ≤ u v / Γ.dim v} ⊆ {v : Γ.V | L ^ 2 ≤ (u v) ^ 2} := by
    intro v hv
    change L ≤ u v / Γ.dim v at hv
    change L ^ 2 ≤ (u v) ^ 2
    have hd1 : 1 ≤ Γ.dim v := Γ.one_le_dim v
    have hLu : L ≤ u v := by
      have := (le_div_iff₀ (dim_pos Γ v)).mp hv
      nlinarith
    nlinarith
  have hT_fin : {v : Γ.V | L ≤ u v / Γ.dim v}.Finite := hbig_fin.subset hT_sub
  have hstar_mem : Γ.star ∈ hT_fin.toFinset := by
    rw [hT_fin.mem_toFinset]
    change L ≤ u Γ.star / Γ.dim Γ.star
    rw [hu_star, Γ.dim_star, div_one]
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
    Finset.exists_max_image hT_fin.toFinset (fun v => u v / Γ.dim v) ⟨Γ.star, hstar_mem⟩
  let M : ℝ := u v₀ / Γ.dim v₀
  have hLM : L ≤ M := (hT_fin.mem_toFinset.mp hv₀_mem)
  have hM_pos : 0 < M := lt_of_lt_of_le hLpos hLM
  have hu_le : ∀ v : Γ.V, u v ≤ M * Γ.dim v := by
    intro v
    by_cases hv : L ≤ u v / Γ.dim v
    · have hq : u v / Γ.dim v ≤ M := hv₀_max v (hT_fin.mem_toFinset.mpr hv)
      exact (div_le_iff₀ (dim_pos Γ v)).mp hq
    · push Not at hv
      have hq : u v / Γ.dim v ≤ M := le_trans (le_of_lt hv) hLM
      exact (div_le_iff₀ (dim_pos Γ v)).mp hq
  have hv₀_eq : u v₀ = M * Γ.dim v₀ := by
    have hd : Γ.dim v₀ ≠ 0 := ne_of_gt (dim_pos Γ v₀)
    simp only [M]; field_simp
  have hv₀_even : Γ.parity v₀ = false := by
    by_contra hne
    have ht : Γ.parity v₀ = true := by cases h : Γ.parity v₀ <;> simp_all
    have h0 := hu_odd v₀ ht
    have hpos : 0 < M * Γ.dim v₀ := mul_pos hM_pos (dim_pos Γ v₀)
    linarith
  have hprop_step : ∀ v w : Γ.V, u v = M * Γ.dim v → 0 < walkCount Γ 2 v w →
      u w = M * Γ.dim w := by
    intro v w hv hw
    let S2 := (walkCount_support_finite Γ 2 v).toFinset
    have hsum0 : ∑ z ∈ S2, (walkCount Γ 2 v z : ℝ) * (M * Γ.dim z - u z) = 0 := by
      have hsplit : ∑ z ∈ S2, (walkCount Γ 2 v z : ℝ) * (M * Γ.dim z - u z) =
          M * (∑ z ∈ S2, (walkCount Γ 2 v z : ℝ) * Γ.dim z) -
          (∑ z ∈ S2, (walkCount Γ 2 v z : ℝ) * u z) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => by ring
      rw [hsplit, walkCount_dim_sum Γ 2 v, hu_harm v, hv]
      ring
    have hnn : ∀ z ∈ S2, 0 ≤ (walkCount Γ 2 v z : ℝ) * (M * Γ.dim z - u z) := fun z _ =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hu_le z))
    have hw_mem : w ∈ S2 := (walkCount_support_finite Γ 2 v).mem_toFinset.mpr (Nat.ne_of_gt hw)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 w hw_mem
    have hwc_ne : (walkCount Γ 2 v w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw)
    have hsub0 : M * Γ.dim w - u w = 0 := (mul_eq_zero.mp hzero).resolve_left hwc_ne
    linarith
  have hprop_even : ∀ n : ℕ, ∀ w : Γ.V, 0 < walkCount Γ (2 * n) v₀ w → u w = M * Γ.dim w := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hvw : v₀ = w := by
        by_contra hne
        rw [walkCount_zero_ne Γ hne] at hw
        exact lt_irrefl 0 hw
      subst hvw
      exact hv₀_eq
    | succ n ih =>
      intro w hw
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, walkCount_add_eq_sum] at hw
      obtain ⟨z, hz, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hw)
      have h1 : 0 < walkCount Γ (2 * n) v₀ z := Nat.pos_of_ne_zero (left_ne_zero_of_mul hpos)
      have h2 : 0 < walkCount Γ 2 z w := Nat.pos_of_ne_zero (right_ne_zero_of_mul hpos)
      exact hprop_step z w (ih z h1) h2
  have hu_even_all : ∀ v : Γ.V, Γ.parity v = false → u v = M * Γ.dim v := by
    intro v hv
    obtain ⟨m, hm⟩ := exists_walkCount_pos_of_reflTransGen Γ (connected_between Γ v₀ v)
    have hpar := walkCount_parity Γ m v₀ v hm
    have heven : Even m := by
      by_contra hodd
      simp [hv₀_even, hv, hodd] at hpar
    obtain ⟨n, rfl⟩ := heven
    rw [← two_mul] at hm
    exact hprop_even n v hm
  have hML : M = L := by
    have hs := hu_even_all Γ.star Γ.parity_star
    rw [hu_star, Γ.dim_star, mul_one] at hs
    exact hs.symm
  have heven_fin : {v : Γ.V | Γ.parity v = false}.Finite := by
    refine hbig_fin.subset ?_
    intro v hv
    change Γ.parity v = false at hv
    change L ^ 2 ≤ (u v) ^ 2
    have huv := hu_even_all v hv
    rw [hML] at huv
    have hd1 : 1 ≤ Γ.dim v := Γ.one_le_dim v
    have hLu : L ≤ u v := by nlinarith
    nlinarith
  have hodd_fin : {v : Γ.V | Γ.parity v = true}.Finite := by
    have hsub : {v : Γ.V | Γ.parity v = true} ⊆
        ⋃ e ∈ heven_fin.toFinset, {v : Γ.V | Γ.mult e v ≠ 0} := by
      intro w hw
      change Γ.parity w = true at hw
      obtain ⟨e, hew⟩ := exists_neighbor Γ w
      have he_even : Γ.parity e = false := by
        have hne := Γ.mult_bipartite w e (Nat.ne_of_gt hew)
        cases he' : Γ.parity e <;> simp_all
      refine Set.mem_biUnion (heven_fin.mem_toFinset.mpr he_even) ?_
      change Γ.mult e w ≠ 0
      rw [Γ.mult_symm e w]
      exact Nat.ne_of_gt hew
    exact (heven_fin.toFinset.finite_toSet.biUnion fun e _ => Γ.locally_finite e).subset hsub
  have hV_fin : Finite Γ.V := by
    have huniv : (Set.univ : Set Γ.V) ⊆
        {v : Γ.V | Γ.parity v = false} ∪ {v : Γ.V | Γ.parity v = true} := by
      intro v _
      cases h : Γ.parity v
      · left; exact h
      · right; exact h
    exact Set.finite_univ_iff.mp ((heven_fin.union hodd_fin).subset huniv)
  refine ⟨hV_fin, ?_⟩
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let E := {v : Γ.V // Γ.parity v = false}
  have hsum_u : ∑' v : Γ.V, (u v) ^ 2 = L ^ 2 * ∑' v : E, Γ.dim v.1 ^ 2 := by
    rw [tsum_fintype, tsum_fintype]
    have h1 : ∑ v : Γ.V, (u v) ^ 2 = ∑ v : E, (u v.1) ^ 2 := by
      symm
      refine sum_even_eq_sum_all Γ.parity (fun v => (u v) ^ 2) ?_
      intro v hodd
      have ht : Γ.parity v = true := by
        cases h : Γ.parity v with
        | false => exact absurd h hodd
        | true => rfl
      rw [hu_odd v ht]
      ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hu_even_all v.1 v.2, hML]
    ring
  rw [hu_norm_sq] at hsum_u
  have h1 : L * (L * ∑' v : E, Γ.dim v.1 ^ 2 - 1) = 0 := by linarith
  have h2 : L * ∑' v : E, Γ.dim v.1 ^ 2 = 1 := by
    have := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hLpos)
    linarith
  exact eq_inv_of_mul_eq_one_left h2

/-! ### Section 6: The `A_∞` / Temperley-Lieb counterexample at index `4` -/

private noncomputable def aInfty : PrincipalGraph where
  V := ℕ
  star := 0
  parity := fun n => decide (Odd n)
  parity_star := by decide
  mult := fun n m => if n + 1 = m ∨ m + 1 = n then 1 else 0
  mult_symm := by
    intro u v
    by_cases h : u + 1 = v ∨ v + 1 = u
    · have h' : v + 1 = u ∨ u + 1 = v := h.symm
      simp [h, h']
    · have h' : ¬ (v + 1 = u ∨ u + 1 = v) := fun h1 => h h1.symm
      simp [h, h']
  mult_bipartite := by
    intro u v h
    have hne : u + 1 = v ∨ v + 1 = u := by
      by_contra h1
      simp [h1] at h
    rcases hne with rfl | rfl
    · simp only [ne_eq, decide_eq_decide]
      intro hiff
      rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : Odd (k + k + 1) := ⟨k, by omega⟩
        have h2 : Odd (k + k) := hiff.mpr h1
        obtain ⟨m, hm⟩ := h2
        omega
      · have h1 : Odd (2 * k + 1) := ⟨k, rfl⟩
        have h2 : Odd (2 * k + 1 + 1) := hiff.mp h1
        obtain ⟨m, hm⟩ := h2
        omega
    · simp only [ne_eq, decide_eq_decide]
      intro hiff
      rcases Nat.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have h1 : Odd (k + k + 1) := ⟨k, by omega⟩
        have h2 : Odd (k + k) := hiff.mp h1
        obtain ⟨m, hm⟩ := h2
        omega
      · have h1 : Odd (2 * k + 1) := ⟨k, rfl⟩
        have h2 : Odd (2 * k + 1 + 1) := hiff.mpr h1
        obtain ⟨m, hm⟩ := h2
        omega
  locally_finite := by
    intro u
    refine (({u - 1, u + 1} : Finset ℕ).finite_toSet).subset ?_
    intro v hv
    change (if u + 1 = v ∨ v + 1 = u then 1 else 0) ≠ 0 at hv
    have h1 : u + 1 = v ∨ v + 1 = u := by
      by_contra hne
      rw [if_neg hne] at hv
      exact hv rfl
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  connected := by
    intro v
    induction v with
    | zero => exact Relation.ReflTransGen.refl
    | succ v ih =>
      refine Relation.ReflTransGen.tail ih ?_
      simp
  δ := 2
  one_le_δ := by norm_num
  dim := fun n => (n : ℝ) + 1
  dim_star := by norm_num
  one_le_dim := by
    intro n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  pf_eq := by
    intro u
    cases u with
    | zero =>
      rw [tsum_eq_single 1]
      · norm_num
      · intro v hv
        have hne : ¬ (0 + 1 = v ∨ v + 1 = 0) := by omega
        rw [if_neg hne]
        simp
    | succ k =>
      have hts : ∑' v : ℕ, ((if k + 1 + 1 = v ∨ v + 1 = k + 1 then 1 else 0 : ℕ) : ℝ) *
          ((v : ℝ) + 1) =
          ∑ v ∈ ({k, k + 2} : Finset ℕ),
            ((if k + 1 + 1 = v ∨ v + 1 = k + 1 then 1 else 0 : ℕ) : ℝ) * ((v : ℝ) + 1) := by
        apply tsum_eq_sum
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        have hne : ¬ (k + 1 + 1 = v ∨ v + 1 = k + 1) := by omega
        rw [if_neg hne]
        simp
      rw [hts]
      have hne : k ≠ k + 2 := by omega
      rw [Finset.sum_pair hne]
      have hc1 : k + 1 + 1 = k ∨ k + 1 = k + 1 := Or.inr rfl
      have hc2 : k + 1 + 1 = k + 2 ∨ k + 2 + 1 = k + 1 := Or.inl rfl
      rw [if_pos hc1, if_pos hc2]
      push_cast
      ring

private def ballot (n m : ℕ) : ℕ :=
  if m ≤ n ∧ Even (n - m) then
    let r := (n - m) / 2
    if r = 0 then 1 else Nat.choose n r - Nat.choose n (r - 1)
  else 0

private lemma ballot_of_even {n m r : ℕ} (h : n = m + 2 * r) :
    ballot n m = if r = 0 then 1 else Nat.choose n r - Nat.choose n (r - 1) := by
  have h1 : m ≤ n ∧ Even (n - m) := ⟨by omega, ⟨r, by omega⟩⟩
  have hd : (n - m) / 2 = r := by omega
  simp only [ballot, if_pos h1, hd]

private lemma ballot_eq_zero {n m : ℕ} (h : ¬ (m ≤ n ∧ Even (n - m))) :
    ballot n m = 0 := by
  simp only [ballot, if_neg h]

private lemma choose_le_succ_choose {n r : ℕ} (h2r : 2 * (r + 1) ≤ n) :
    Nat.choose n r ≤ Nat.choose n (r + 1) := by
  have h1 := Nat.choose_succ_right_eq n r
  have hle : r + 1 ≤ n - r := by omega
  have hmul : Nat.choose n r * (r + 1) ≤ Nat.choose n (r + 1) * (r + 1) := by
    calc
      Nat.choose n r * (r + 1) ≤ Nat.choose n r * (n - r) :=
        Nat.mul_le_mul_left _ hle
      _ = Nat.choose n (r + 1) * (r + 1) := h1.symm
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma ballot_succ_zero (n : ℕ) : ballot (n + 1) 0 = ballot n 1 := by
  by_cases he : Even (n + 1)
  · obtain ⟨r, hr⟩ := he
    rcases r with _ | r
    · omega
    · rw [ballot_of_even (show n + 1 = 0 + 2 * (r + 1) by omega),
        ballot_of_even (show n = 1 + 2 * r by omega)]
      rcases r with _ | r
      · have hn : n = 1 := by omega
        subst hn; decide
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        change Nat.choose (n + 1) (r + 2) - Nat.choose (n + 1) (r + 1) =
          Nat.choose n (r + 1) - Nat.choose n r
        have hch1 : Nat.choose (n + 1) (r + 2) =
            Nat.choose n (r + 1) + Nat.choose n (r + 2) := Nat.choose_succ_succ n (r + 1)
        have hch2 : Nat.choose (n + 1) (r + 1) =
            Nat.choose n r + Nat.choose n (r + 1) := Nat.choose_succ_succ n r
        have hsym : Nat.choose n (r + 2) = Nat.choose n (r + 1) := by
          have hs := Nat.choose_symm (show r + 1 ≤ n by omega)
          have hsub : n - (r + 1) = r + 2 := by omega
          rw [hsub] at hs
          exact hs
        have hle : Nat.choose n r ≤ Nat.choose n (r + 1) :=
          choose_le_succ_choose (n := n) (r := r) (by omega)
        omega
  · have h1 : ¬ (0 ≤ n + 1 ∧ Even (n + 1 - 0)) := by
      intro ⟨_, he'⟩; exact he (by simpa using he')
    have h2 : ¬ (1 ≤ n ∧ Even (n - 1)) := by
      rintro ⟨hge, ⟨k, hk⟩⟩
      exact he ⟨k + 1, by omega⟩
    rw [ballot_eq_zero h1, ballot_eq_zero h2]

private lemma ballot_succ_succ (n m : ℕ) :
    ballot (n + 1) (m + 1) = ballot n m + ballot n (m + 2) := by
  by_cases h : m ≤ n ∧ Even (n - m)
  · rcases h with ⟨hmn, ⟨r, hr⟩⟩
    rw [ballot_of_even (show n + 1 = (m + 1) + 2 * r by omega),
      ballot_of_even (show n = m + 2 * r by omega)]
    rcases r with _ | r
    · have h2 : ¬ (m + 2 ≤ n ∧ Even (n - (m + 2))) := by omega
      rw [ballot_eq_zero h2]
      simp
    · rw [ballot_of_even (show n = (m + 2) + 2 * r by omega)]
      rcases r with _ | r
      · simp [Nat.choose_one_right]
        omega
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        change Nat.choose (n + 1) (r + 2) - Nat.choose (n + 1) (r + 1) =
          (Nat.choose n (r + 2) - Nat.choose n (r + 1)) +
          (Nat.choose n (r + 1) - Nat.choose n r)
        have hch1 : Nat.choose (n + 1) (r + 2) =
            Nat.choose n (r + 1) + Nat.choose n (r + 2) := Nat.choose_succ_succ n (r + 1)
        have hch2 : Nat.choose (n + 1) (r + 1) =
            Nat.choose n r + Nat.choose n (r + 1) := Nat.choose_succ_succ n r
        have hle1 : Nat.choose n (r + 1) ≤ Nat.choose n (r + 2) :=
          choose_le_succ_choose (n := n) (r := r + 1) (by omega)
        have hle2 : Nat.choose n r ≤ Nat.choose n (r + 1) :=
          choose_le_succ_choose (n := n) (r := r) (by omega)
        omega
  · have h1 : ¬ (m + 1 ≤ n + 1 ∧ Even (n + 1 - (m + 1))) := by
      intro ⟨hge, he⟩
      exact h ⟨by omega, by simpa [Nat.succ_sub_succ] using he⟩
    have h2 : ¬ (m + 2 ≤ n ∧ Even (n - (m + 2))) := by
      intro ⟨hge, ⟨k, hk⟩⟩
      exact h ⟨by omega, ⟨k + 1, by omega⟩⟩
    rw [ballot_eq_zero h1, ballot_eq_zero h, ballot_eq_zero h2]

private lemma walkCount_aInfty_eq_ballot (n m : ℕ) :
    walkCount aInfty n m (0 : ℕ) = ballot n m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      change walkCount aInfty 0 aInfty.star aInfty.star = ballot 0 0
      rw [walkCount_zero_self]
      simp [ballot]
    | succ m =>
      have hne : ((m + 1 : ℕ) : aInfty.V) ≠ (0 : ℕ) := Nat.succ_ne_zero m
      rw [walkCount_zero_ne aInfty hne]
      simp [ballot]
  | succ n ih =>
    cases m with
    | zero =>
      change ∑' w : ℕ, aInfty.mult (0 : ℕ) w * walkCount aInfty n w (0 : ℕ) = ballot (n + 1) 0
      rw [tsum_eq_single 1]
      · have hm1 : aInfty.mult (0 : ℕ) (1 : ℕ) = 1 := by simp [aInfty]
        rw [hm1, one_mul, ih 1, ballot_succ_zero]
      · intro w hw
        have hne : ¬ (0 + 1 = w ∨ w + 1 = 0) := by omega
        have hm0 : aInfty.mult (0 : ℕ) w = 0 := by
          change (if 0 + 1 = w ∨ w + 1 = 0 then 1 else 0) = 0
          rw [if_neg hne]
        rw [hm0, zero_mul]
    | succ u =>
      change ∑' w : ℕ, aInfty.mult (u + 1 : ℕ) w * walkCount aInfty n w (0 : ℕ) =
        ballot (n + 1) (u + 1)
      have hts : ∑' w : ℕ, aInfty.mult (u + 1 : ℕ) w * walkCount aInfty n w (0 : ℕ) =
          ∑ w ∈ ({u, u + 2} : Finset ℕ),
            aInfty.mult (u + 1 : ℕ) w * walkCount aInfty n w (0 : ℕ) := by
        apply tsum_eq_sum
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        have hne : ¬ (u + 1 + 1 = w ∨ w + 1 = u + 1) := by omega
        have hm0 : aInfty.mult (u + 1 : ℕ) w = 0 := by
          change (if u + 1 + 1 = w ∨ w + 1 = u + 1 then 1 else 0) = 0
          rw [if_neg hne]
        rw [hm0, zero_mul]
      rw [hts, Finset.sum_pair (by omega : u ≠ u + 2)]
      have hc1 : aInfty.mult (u + 1 : ℕ) u = 1 := by simp [aInfty]
      have hc2 : aInfty.mult (u + 1 : ℕ) (u + 2 : ℕ) = 1 := by simp [aInfty]
      rw [hc1, hc2, one_mul, one_mul, ih u, ih (u + 2), ballot_succ_succ]

private lemma ballot_two_mul_zero (k : ℕ) : ballot (2 * k) 0 = catalan k := by
  cases k with
  | zero => simp [ballot]
  | succ j =>
    rw [ballot_of_even (show 2 * (j + 1) = 0 + 2 * (j + 1) by omega)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hch := Nat.choose_succ_right_eq (2 * (j + 1)) j
    have hsub : 2 * (j + 1) - j = j + 2 := by omega
    rw [hsub] at hch
    have h1 : (j + 2) * Nat.choose (2 * (j + 1)) j =
        (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) := by
      calc
        (j + 2) * Nat.choose (2 * (j + 1)) j = Nat.choose (2 * (j + 1)) j * (j + 2) := mul_comm _ _
        _ = Nat.choose (2 * (j + 1)) (j + 1) * (j + 1) := hch.symm
        _ = (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) := mul_comm _ _
    have hcat : (j + 2) * catalan (j + 1) = Nat.choose (2 * (j + 1)) (j + 1) := by
      simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom (j + 1)
    have hsplit : (j + 2) * Nat.choose (2 * (j + 1)) (j + 1) =
        Nat.choose (2 * (j + 1)) (j + 1) + (j + 1) * Nat.choose (2 * (j + 1)) (j + 1) := by
      ring
    have hmul : (j + 2) * (Nat.choose (2 * (j + 1)) (j + 1) - Nat.choose (2 * (j + 1)) j) =
        (j + 2) * catalan (j + 1) := by
      rw [Nat.mul_sub_left_distrib, h1, hcat, hsplit]
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 2) hmul

private lemma commutantDim_aInfty (k : ℕ) : commutantDim aInfty k = catalan k := by
  rw [commutantDim_eq_walkCount]
  exact (walkCount_aInfty_eq_ballot (2 * k) 0).trans (ballot_two_mul_zero k)

private lemma catalan_pos (k : ℕ) : 0 < catalan k := by
  rw [← commutantDim_aInfty]
  exact commutantDim_pos aInfty k

private lemma catalan_le_four_pow (k : ℕ) : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := by
  have hnat : catalan k ≤ 4 ^ k := by
    calc
      catalan k ≤ (k + 1) * catalan k := Nat.le_mul_of_pos_left _ (by omega)
      _ = Nat.choose (2 * k) k := by
        simpa [Nat.centralBinom] using succ_mul_catalan_eq_centralBinom k
      _ ≤ ∑ j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * k) := Nat.sum_range_choose (2 * k)
      _ = 4 ^ k := by rw [pow_mul]; norm_num
  exact_mod_cast hnat

private lemma four_pow_le_poly_mul_catalan (k : ℕ) :
    (4 : ℝ) ^ k ≤ ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) * (catalan k : ℝ) := by
  have hnat : 4 ^ k ≤ (2 * k + 1) * (k + 1) * catalan k := by
    calc
      4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      _ = ∑ j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) j := (Nat.sum_range_choose (2 * k)).symm
      _ ≤ ∑ _j ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) k := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hm := Nat.choose_le_middle j (2 * k)
        simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using hm
      _ = (2 * k + 1) * Nat.choose (2 * k) k := by simp
      _ = (2 * k + 1) * ((k + 1) * catalan k) := by
        rw [← Nat.centralBinom, succ_mul_catalan_eq_centralBinom k]
      _ = (2 * k + 1) * (k + 1) * catalan k := by ring
  exact_mod_cast hnat

private lemma catalan_root_tendsto :
    Tendsto (fun k : ℕ => ((catalan k : ℝ)) ^ ((k : ℝ)⁻¹)) atTop (nhds 4) := by
  have hpoly_tendsto :
      Tendsto (fun k : ℕ => ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) ^ ((k : ℝ)⁻¹))
        atTop (nhds 1) := by
    have hk_root : Tendsto (fun k : ℕ => ((k : ℝ)) ^ ((k : ℝ)⁻¹)) atTop (nhds 1) := by
      have h := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, one_div] using h
    have h9_root : Tendsto (fun k : ℕ => (9 : ℝ) ^ ((k : ℝ)⁻¹)) atTop (nhds 1) := by
      have hinv : Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hc := (Real.continuousAt_const_rpow (by norm_num : (9 : ℝ) ≠ 0)).tendsto.comp hinv
      simpa [Function.comp_def] using hc
    have htop : Tendsto (fun k : ℕ => (9 : ℝ) ^ ((k : ℝ)⁻¹) * (((k : ℝ)) ^ ((k : ℝ)⁻¹)) ^ 2)
        atTop (nhds 1) := by
      simpa using h9_root.mul (hk_root.pow 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hge1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) := by nlinarith
      exact Real.one_le_rpow hge1 (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hle : (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
      calc
        ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) ^ ((k : ℝ)⁻¹)
            ≤ (9 * (k : ℝ) ^ 2) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
        _ = (9 : ℝ) ^ ((k : ℝ)⁻¹) * ((k : ℝ) ^ 2) ^ ((k : ℝ)⁻¹) :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ = (9 : ℝ) ^ ((k : ℝ)⁻¹) * (((k : ℝ)) ^ ((k : ℝ)⁻¹)) ^ 2 := by
          congr 1
          rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((k : ℝ) ^ ((k : ℝ)⁻¹)) 2,
            ← Real.rpow_mul (by positivity), mul_comm]
  have hlow : Tendsto
      (fun k : ℕ => (4 : ℝ) / (((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) ^ ((k : ℝ)⁻¹)))
      atTop (nhds 4) := by
    have hdiv := (tendsto_const_nhds (x := (4 : ℝ))).div hpoly_tendsto one_ne_zero
    simpa [Pi.div_def] using hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hinv_pos : 0 ≤ (k : ℝ)⁻¹ := by positivity
    have hpoly_pos : 0 < (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
    have hdiv : (4 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) ≤ (catalan k : ℝ) :=
      (div_le_iff₀ hpoly_pos).mpr (by linarith [four_pow_le_poly_mul_catalan k])
    have hrp := Real.rpow_le_rpow (by positivity) hdiv hinv_pos
    rw [Real.div_rpow (by positivity) (le_of_lt hpoly_pos),
      ← Real.rpow_natCast (4 : ℝ) k, ← Real.rpow_mul (by norm_num),
      mul_inv_cancel₀ (ne_of_gt hk_pos), Real.rpow_one] at hrp
    exact hrp
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hinv_pos : 0 ≤ (k : ℝ)⁻¹ := by positivity
    have hrp := Real.rpow_le_rpow (Nat.cast_nonneg _) (catalan_le_four_pow k) hinv_pos
    rw [← Real.rpow_natCast (4 : ℝ) k, ← Real.rpow_mul (by norm_num),
      mul_inv_cancel₀ (ne_of_gt hk_pos), Real.rpow_one] at hrp
    exact hrp

private lemma catalan_ratio_tendsto :
    Tendsto (fun k : ℕ => (catalan (k + 1) : ℝ) / (catalan k : ℝ)) atTop (nhds 4) := by
  have hrec : ∀ k : ℕ, (k + 2) * catalan (k + 1) = (4 * k + 2) * catalan k := by
    intro k
    have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
    have h2 := succ_mul_catalan_eq_centralBinom k
    have h3 := Nat.succ_mul_centralBinom_succ k
    have hmul : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * ((4 * k + 2) * catalan k) := by
      calc
        (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (k + 1).centralBinom := by rw [h1]
        _ = 2 * (2 * k + 1) * k.centralBinom := h3
        _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [h2]
        _ = (k + 1) * ((4 * k + 2) * catalan k) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) hmul
  have heq : ∀ k : ℕ, k ≥ 1 →
      (catalan (k + 1) : ℝ) / (catalan k : ℝ) =
        (4 + 2 * ((k : ℝ)⁻¹)) / (1 + 2 * ((k : ℝ)⁻¹)) := by
    intro k hk
    have hck : (catalan k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (catalan_pos k))
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    have h12 : (1 : ℝ) + 2 * (k : ℝ)⁻¹ ≠ 0 := by positivity
    have hrecR : ((k : ℝ) + 2) * (catalan (k + 1) : ℝ) =
        (4 * (k : ℝ) + 2) * (catalan k : ℝ) := by
      exact_mod_cast hrec k
    have hdiv : (catalan (k + 1) : ℝ) / (catalan k : ℝ) =
        (4 * (k : ℝ) + 2) / ((k : ℝ) + 2) := by
      rw [div_eq_div_iff hck hk2_ne]
      linarith
    rw [hdiv]
    field_simp [hk_ne, hk2_ne, h12]
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => (4 + 2 * ((k : ℝ)⁻¹)) / (1 + 2 * ((k : ℝ)⁻¹)))
      atTop (nhds 4) := by
    have hnum : Tendsto (fun k : ℕ => (4 : ℝ) + 2 * ((k : ℝ)⁻¹)) atTop (nhds (4 + 2 * 0)) :=
      tendsto_const_nhds.add (hinv.const_mul 2)
    have hden : Tendsto (fun k : ℕ => (1 : ℝ) + 2 * ((k : ℝ)⁻¹)) atTop (nhds (1 + 2 * 0)) :=
      tendsto_const_nhds.add (hinv.const_mul 2)
    have hdiv := hnum.div hden (by norm_num)
    simpa [Pi.div_def] using hdiv
  exact hlim.congr' (by filter_upwards [eventually_ge_atTop 1] with k hk using (heq k hk).symm)

end OMA.P_mo_136288

theorem OMA.solution : type_of% @OMA.S_mo_136288.main := by
  open OMA.S_mo_136288 OMA.P_mo_136288 Filter Topology in
  refine ⟨?_, ?_, ?_⟩
  · intro Γ
    exact ⟨commutantDim_succ_le Γ, commutantDim_le_pow Γ, ratio_antitone Γ, ratio_tendsto Γ⟩
  · intro Γ
    obtain ⟨L, hL0, _, hLt⟩ := ratio_tendsto Γ
    have hiff : IsFiniteDepth Γ ↔
        ∃ L' : ℝ, 0 < L' ∧
          Tendsto (fun k : ℕ => (commutantDim Γ k : ℝ) / (Γ.δ ^ 2) ^ k) atTop (nhds L') := by
      constructor
      · intro hfd
        have hfin := finite_of_isFiniteDepth Γ hfd
        exact ⟨L, limit_pos_of_finite Γ hfin hLt, hLt⟩
      · rintro ⟨L', hL'pos, hL't⟩
        exact isFiniteDepth_of_finite Γ (finite_and_formula_of_limit_pos Γ hL'pos hL't).1
    refine ⟨hiff, ?_, ?_, ?_⟩
    · intro hfd
      have hfin := finite_of_isFiniteDepth Γ hfd
      have hLpos := limit_pos_of_finite Γ hfin hLt
      have hform := (finite_and_formula_of_limit_pos Γ hLpos hLt).2
      rw [← hform]
      exact ⟨hLpos, hLt⟩
    · intro hinf
      have hLzero : L = 0 := by
        by_contra hne
        have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
        exact hinf (hiff.mpr ⟨L, hLpos, hLt⟩)
      rwa [← hLzero]
    · rintro ⟨k, hk⟩
      exact isFiniteDepth_of_finite Γ (finite_of_commutantDim_succ_eq Γ k hk)
  · refine ⟨aInfty, ?_, ?_, commutantDim_aInfty, ?_, ?_⟩
    · norm_num [aInfty]
    · intro hfd
      have hfin : Finite ℕ := finite_of_isFiniteDepth aInfty hfd
      exact not_finite ℕ
    · have hδ : aInfty.δ ^ 2 = 4 := by norm_num [aInfty]
      rw [hδ]
      simp_rw [commutantDim_aInfty]
      exact catalan_root_tendsto
    · have hδ : aInfty.δ ^ 2 = 4 := by norm_num [aInfty]
      rw [hδ]
      simp_rw [commutantDim_aInfty]
      exact catalan_ratio_tendsto
