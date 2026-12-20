import OMAStatements.S_mo_330759

/-!
# Proof of MathOverflow 330759

Complete, sorry-free Lean 4 proof of `OMA.S_mo_330759.main`:
1. Kunneth trace formula, projection formula, and diagonal Euler characteristic.
2. Positive-degree multisection fiber lifts via closed points and Zariski's lemma.
3. Image-only nefness criterion for every proper pushforward law and invariance under
   morphisms with the same image.
4. Concrete nefness and curve/constant/point test cases.
5. Linear Rado's theorem by deletion.
6. Local transverse vertical-jet Nakayama test, primary ideal globalization, and smooth
   polynomial graph transversality.
7. Positive cycle degree along successive Cartier cuts (handling excess intersections).
8. Scheme-theoretic complete-intersection-of-ample-divisors equivalence and concrete test cases.
-/

namespace Proof_mo_330759

open OMA.S_mo_330759
open scoped TensorProduct Classical

/-! ## Section 1: Kunneth Trace Formula, Projection Formula, and Euler Characteristic -/

lemma neg_one_pow_two_mul (k : ℕ) : ((-1 : ℚ) ^ (2 * k)) = 1 := by
  rw [pow_mul]
  norm_num

lemma pairRightEquiv_symm_dualBasis {m : ℕ} (Y : PoincareSpace m) (q : Fin (2 * m + 1))
    (i j : Fin (Module.finrank ℚ (Y.H q.1))) :
    let b := Module.finBasis ℚ (Y.H q.1)
    Y.pair q.1 (2 * m - q.1) (b j) ((pairRightEquiv Y q).symm (b.dualBasis i)) =
      if i = j then 1 else 0 := by
  intro b
  have h := LinearMap.congr_fun
    ((pairRightEquiv Y q).apply_symm_apply (b.dualBasis i)) (b j)
  change Y.pair q.1 (2 * m - q.1) (b j) ((pairRightEquiv Y q).symm (b.dualBasis i)) =
    b.dualBasis i (b j) at h
  rw [h, Module.Basis.dualBasis_apply_self]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

lemma pair_dualBasis_repr {m : ℕ} (Y : PoincareSpace m) (q : Fin (2 * m + 1))
    (u : Y.H q.1) (i : Fin (Module.finrank ℚ (Y.H q.1))) :
    let b := Module.finBasis ℚ (Y.H q.1)
    Y.pair q.1 (2 * m - q.1) u ((pairRightEquiv Y q).symm (b.dualBasis i)) = b.repr u i := by
  intro b
  have h := LinearMap.congr_fun
    ((pairRightEquiv Y q).apply_symm_apply (b.dualBasis i)) u
  change Y.pair q.1 (2 * m - q.1) u ((pairRightEquiv Y q).symm (b.dualBasis i)) =
    b.dualBasis i u at h
  rw [h, Module.Basis.dualBasis_apply]

lemma tensorPair_tmul {U₁ V₁ U₂ V₂ : Type}
    [AddCommGroup U₁] [Module ℚ U₁] [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup U₂] [Module ℚ U₂] [AddCommGroup V₂] [Module ℚ V₂]
    (B₁ : U₁ →ₗ[ℚ] U₂ →ₗ[ℚ] ℚ) (B₂ : V₁ →ₗ[ℚ] V₂ →ₗ[ℚ] ℚ)
    (u₁ : U₁) (v₁ : V₁) (u₂ : U₂) (v₂ : V₂) :
    tensorPair B₁ B₂ (u₁ ⊗ₜ[ℚ] v₁) (u₂ ⊗ₜ[ℚ] v₂) = B₁ u₁ u₂ * B₂ v₁ v₂ := by
  simp [tensorPair]

lemma corrOp_tmul {m : ℕ} (Y : PoincareSpace m) (q : Fin (2 * m + 1))
    (u : Y.H (2 * m - q.1)) (v : Y.H q.1) :
    corrOp Y q (u ⊗ₜ[ℚ] v) =
      ((-1 : ℚ) ^ q.1) • ((Y.pair (2 * m - q.1) q.1 u).smulRight v) := by
  simp [corrOp]

lemma trace_corrOp_tmul {m : ℕ} (Y : PoincareSpace m) (q : Fin (2 * m + 1))
    (u : Y.H (2 * m - q.1)) (v : Y.H q.1) :
    ((-1 : ℚ) ^ q.1) * LinearMap.trace ℚ (Y.H q.1) (corrOp Y q (u ⊗ₜ[ℚ] v)) =
      Y.pair (2 * m - q.1) q.1 u v := by
  rw [corrOp_tmul, map_smul, LinearMap.trace_smulRight, smul_eq_mul, ← mul_assoc, ← pow_add,
    ← two_mul, neg_one_pow_two_mul, one_mul]

/-- The pairing of `diagClass Y` with a single degree-`t` tensor in `Y x Y`. -/
lemma kunnethPair_diag_term {m : ℕ} (Y : PoincareSpace m) (t : Fin (2 * m + 1))
    (z : Y.H (2 * m - t.1) ⊗[ℚ] Y.H t.1) :
    (∑ s : Fin (2 * m + 1),
      ((-1 : ℚ) ^ (s.1 * (2 * m - t.1))) *
        tensorPair (Y.pair (2 * m - s.1) (2 * m - t.1)) (Y.pair s.1 t.1) (diagClass Y s) z) =
    ((-1 : ℚ) ^ t.1) * LinearMap.trace ℚ (Y.H t.1) (corrOp Y t z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, ih₁, ih₂]
  | tmul u v =>
    rw [trace_corrOp_tmul]
    let s₀ : Fin (2 * m + 1) := ⟨2 * m - t.1, by omega⟩
    rw [Finset.sum_eq_single s₀]
    · have hs₀_sub : 2 * m - s₀.1 = t.1 := by simp only [s₀]; omega
      have hs₀_val : s₀.1 = 2 * m - t.1 := rfl
      change ((-1 : ℚ) ^ (s₀.1 * (2 * m - t.1))) *
        tensorPair (Y.pair (2 * m - s₀.1) (2 * m - t.1)) (Y.pair s₀.1 t.1)
          (∑ i, ((pairRightEquiv Y s₀).symm ((Module.finBasis ℚ (Y.H s₀.1)).dualBasis i)) ⊗ₜ[ℚ]
            (Module.finBasis ℚ (Y.H s₀.1) i)) (u ⊗ₜ[ℚ] v) = Y.pair (2 * m - t.1) t.1 u v
      simp only [map_sum, LinearMap.sum_apply, tensorPair_tmul, Finset.mul_sum]
      let b := Module.finBasis ℚ (Y.H s₀.1)
      have hterm : ∀ i : Fin (Module.finrank ℚ (Y.H s₀.1)),
          ((-1 : ℚ) ^ (s₀.1 * (2 * m - t.1))) *
            (Y.pair (2 * m - s₀.1) (2 * m - t.1)
              ((pairRightEquiv Y s₀).symm (b.dualBasis i)) u *
              Y.pair s₀.1 t.1 (b i) v) =
          Y.pair s₀.1 t.1 ((b.repr u i) • b i) v := by
        intro i
        rw [Y.pair_comm (2 * m - t.1) (2 * m - s₀.1) u
          ((pairRightEquiv Y s₀).symm (b.dualBasis i))]
        have hrepr : Y.pair (2 * m - t.1) (2 * m - s₀.1) u
            ((pairRightEquiv Y s₀).symm (b.dualBasis i)) = b.repr u i :=
          pair_dualBasis_repr Y s₀ u i
        rw [hrepr, map_smul, LinearMap.smul_apply, smul_eq_mul]
        have hsign : ((-1 : ℚ) ^ (s₀.1 * (2 * m - t.1))) *
            ((-1 : ℚ) ^ ((2 * m - t.1) * (2 * m - s₀.1))) = 1 := by
          rw [← pow_add]
          have heven : s₀.1 * (2 * m - t.1) + (2 * m - t.1) * (2 * m - s₀.1) =
              2 * (m * (2 * m - t.1)) := by
            rw [hs₀_val, hs₀_sub]
            have hle : t.1 ≤ 2 * m := Nat.lt_succ_iff.mp t.2
            have : (2 * m - t.1) * (2 * m - t.1) + (2 * m - t.1) * t.1 =
                (2 * m - t.1) * ((2 * m - t.1) + t.1) := by ring
            rw [this, Nat.sub_add_cancel hle]
            ring
          rw [heven, neg_one_pow_two_mul]
        calc ((-1 : ℚ) ^ (s₀.1 * (2 * m - t.1))) *
              (((-1 : ℚ) ^ ((2 * m - t.1) * (2 * m - s₀.1))) * b.repr u i *
                Y.pair s₀.1 t.1 (b i) v)
            = (((-1 : ℚ) ^ (s₀.1 * (2 * m - t.1))) *
                ((-1 : ℚ) ^ ((2 * m - t.1) * (2 * m - s₀.1)))) *
                (b.repr u i * Y.pair s₀.1 t.1 (b i) v) := by ring
          _ = b.repr u i * Y.pair s₀.1 t.1 (b i) v := by rw [hsign, one_mul]
      refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
      rw [← LinearMap.sum_apply, ← map_sum, b.sum_repr u]
    · intro s _ hsne
      have hne : s.1 + t.1 ≠ 2 * m := by
        intro heq
        apply hsne
        ext
        simp only [s₀]
        omega
      have h0 : Y.pair s.1 t.1 = 0 := Y.pair_eq_zero s.1 t.1 hne
      have htp : tensorPair (Y.pair (2 * m - s.1) (2 * m - t.1)) (Y.pair s.1 t.1) = 0 := by
        apply TensorProduct.ext'
        intro a b
        apply TensorProduct.ext'
        intro c d
        simp [tensorPair_tmul, h0]
      simp [htp]
    · intro h; exact absurd (Finset.mem_univ s₀) h

lemma kunnethPair_diag_eq_supertrace {m : ℕ} (Y : PoincareSpace m)
    (W : KunnethCycle Y Y (2 * m)) :
    kunnethPair Y Y (diagClass Y) W = supertrace Y W := by
  unfold kunnethPair supertrace
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact kunnethPair_diag_term Y t (W t)

/-- Single-term pairing of `graphClass f` with a Kunneth tensor `z` of degree `t` on `X x Y`. -/
lemma kunnethPair_graph_term {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m)
    (f : PoincareMorphism X Y) (t : Fin (2 * n + 1))
    (z : X.H (2 * n - t.1) ⊗[ℚ] Y.H t.1) :
    (∑ s : Fin (2 * m + 1),
      ((-1 : ℚ) ^ (s.1 * (2 * n - t.1))) *
        tensorPair (X.pair (2 * m - s.1) (2 * n - t.1)) (Y.pair s.1 t.1) (graphClass f s) z) =
    if ht : t.1 ≤ 2 * m then
      ((-1 : ℚ) ^ t.1) * LinearMap.trace ℚ (Y.H t.1)
        (corrOp Y ⟨t.1, by omega⟩
          (TensorProduct.map (f.push (2 * n - t.1) (2 * m - t.1)) LinearMap.id z))
    else 0 := by
  split_ifs with ht
  · induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add, mul_add, Finset.sum_add_distrib, ih₁, ih₂]
    | tmul α β =>
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq]
      rw [trace_corrOp_tmul Y ⟨t.1, by omega⟩]
      let s₀ : Fin (2 * m + 1) := ⟨2 * m - t.1, by omega⟩
      rw [Finset.sum_eq_single s₀]
      · have hs₀_sub : 2 * m - s₀.1 = t.1 := by simp only [s₀]; omega
        have hs₀_val : s₀.1 = 2 * m - t.1 := rfl
        let b := Module.finBasis ℚ (Y.H s₀.1)
        have hgraph : graphClass f s₀ =
            ∑ i, (f.pull (2 * m - s₀.1) ((pairRightEquiv Y s₀).symm (b.dualBasis i))) ⊗ₜ[ℚ]
              (b i) := by
          simp only [graphClass, diagClass, map_sum, TensorProduct.map_tmul, LinearMap.id_coe,
            id_eq, b]
        rw [hgraph]
        simp only [map_sum, LinearMap.sum_apply, tensorPair_tmul, Finset.mul_sum]
        have hterm : ∀ i : Fin (Module.finrank ℚ (Y.H s₀.1)),
            ((-1 : ℚ) ^ (s₀.1 * (2 * n - t.1))) *
              (X.pair (2 * m - s₀.1) (2 * n - t.1)
                (f.pull (2 * m - s₀.1) ((pairRightEquiv Y s₀).symm (b.dualBasis i))) α *
                Y.pair s₀.1 t.1 (b i) β) =
            Y.pair s₀.1 t.1 ((b.repr (f.push (2 * n - t.1) s₀.1 α) i) • b i) β := by
          intro i
          have hadj : X.pair (2 * m - s₀.1) (2 * n - t.1)
              (f.pull (2 * m - s₀.1) ((pairRightEquiv Y s₀).symm (b.dualBasis i))) α =
              Y.pair (2 * m - s₀.1) s₀.1
                ((pairRightEquiv Y s₀).symm (b.dualBasis i)) (f.push (2 * n - t.1) s₀.1 α) :=
            f.adj (2 * n - t.1) (2 * m - s₀.1) s₀.1 (by omega) (by omega) _ α
          rw [hadj, Y.pair_comm s₀.1 (2 * m - s₀.1) (f.push (2 * n - t.1) s₀.1 α)
            ((pairRightEquiv Y s₀).symm (b.dualBasis i))]
          rw [pair_dualBasis_repr Y s₀ (f.push (2 * n - t.1) s₀.1 α) i,
            map_smul, LinearMap.smul_apply, smul_eq_mul]
          have hsign : ((-1 : ℚ) ^ (s₀.1 * (2 * n - t.1))) *
              ((-1 : ℚ) ^ (s₀.1 * (2 * m - s₀.1))) = 1 := by
            rw [← pow_add]
            have heven : s₀.1 * (2 * n - t.1) + s₀.1 * (2 * m - s₀.1) = 2 * (s₀.1 * n) := by
              rw [hs₀_sub]
              have hle : t.1 ≤ 2 * n := Nat.lt_succ_iff.mp t.2
              have : s₀.1 * (2 * n - t.1) + s₀.1 * t.1 = s₀.1 * ((2 * n - t.1) + t.1) := by ring
              rw [this, Nat.sub_add_cancel hle]
              ring
            rw [heven, neg_one_pow_two_mul]
          calc ((-1 : ℚ) ^ (s₀.1 * (2 * n - t.1))) *
                (((-1 : ℚ) ^ (s₀.1 * (2 * m - s₀.1))) *
                  b.repr (f.push (2 * n - t.1) s₀.1 α) i * Y.pair s₀.1 t.1 (b i) β)
              = (((-1 : ℚ) ^ (s₀.1 * (2 * n - t.1))) *
                  ((-1 : ℚ) ^ (s₀.1 * (2 * m - s₀.1)))) *
                  (b.repr (f.push (2 * n - t.1) s₀.1 α) i * Y.pair s₀.1 t.1 (b i) β) := by ring
            _ = b.repr (f.push (2 * n - t.1) s₀.1 α) i * Y.pair s₀.1 t.1 (b i) β := by
                rw [hsign, one_mul]
        simp_rw [hterm]
        rw [← LinearMap.sum_apply, ← map_sum, b.sum_repr (f.push (2 * n - t.1) s₀.1 α)]
      · intro s _ hsne
        have hne : s.1 + t.1 ≠ 2 * m := by
          intro heq
          apply hsne
          ext
          simp only [s₀]
          omega
        have h0 : Y.pair s.1 t.1 = 0 := Y.pair_eq_zero s.1 t.1 hne
        have htp : tensorPair (X.pair (2 * m - s.1) (2 * n - t.1)) (Y.pair s.1 t.1) = 0 := by
          apply TensorProduct.ext'
          intro a b
          apply TensorProduct.ext'
          intro c d
          simp [tensorPair_tmul, h0]
        simp [htp]
      · intro h; exact absurd (Finset.mem_univ s₀) h
  · refine Finset.sum_eq_zero fun s _ => ?_
    have hne : s.1 + t.1 ≠ 2 * m := by omega
    have h0 : Y.pair s.1 t.1 = 0 := Y.pair_eq_zero s.1 t.1 hne
    have htp : tensorPair (X.pair (2 * m - s.1) (2 * n - t.1)) (Y.pair s.1 t.1) = 0 := by
      apply TensorProduct.ext'
      intro a b
      apply TensorProduct.ext'
      intro c d
      simp [tensorPair_tmul, h0]
    simp [htp]

lemma kunnethPair_graph_eq_diag_pushforward {n m : ℕ}
    (X : PoincareSpace n) (Y : PoincareSpace m) (f : PoincareMorphism X Y)
    (Z : KunnethCycle X Y (2 * n)) :
    kunnethPair X Y (graphClass f) Z =
      kunnethPair Y Y (diagClass Y) (pushforwardCycle f Z) := by
  rw [kunnethPair_diag_eq_supertrace]
  unfold kunnethPair supertrace
  rw [Finset.sum_comm]
  simp_rw [kunnethPair_graph_term X Y f]
  let F : ℕ → ℚ := fun k =>
    if hk : k ≤ 2 * n ∧ k ≤ 2 * m then
      ((-1 : ℚ) ^ k) * LinearMap.trace ℚ (Y.H k)
        (corrOp Y ⟨k, by omega⟩
          (TensorProduct.map (f.push (2 * n - k) (2 * m - k)) LinearMap.id
            (Z ⟨k, by omega⟩)))
    else 0
  have hL :
      (∑ t : Fin (2 * n + 1),
        if ht : t.1 ≤ 2 * m then
          ((-1 : ℚ) ^ t.1) * LinearMap.trace ℚ (Y.H t.1)
            (corrOp Y ⟨t.1, by omega⟩
              (TensorProduct.map (f.push (2 * n - t.1) (2 * m - t.1)) LinearMap.id (Z t)))
        else 0) =
      ∑ k ∈ Finset.range (min (2 * n) (2 * m) + 1), F k := by
    have h1 : (∑ t : Fin (2 * n + 1),
        if ht : t.1 ≤ 2 * m then
          ((-1 : ℚ) ^ t.1) * LinearMap.trace ℚ (Y.H t.1)
            (corrOp Y ⟨t.1, by omega⟩
              (TensorProduct.map (f.push (2 * n - t.1) (2 * m - t.1)) LinearMap.id (Z t)))
        else 0) = ∑ t : Fin (2 * n + 1), F t.1 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have htn : t.1 ≤ 2 * n := Nat.lt_succ_iff.mp t.2
      by_cases htm : t.1 ≤ 2 * m
      · simp [F, htn, htm]
      · simp [F, htm]
    rw [h1, Fin.sum_univ_eq_sum_range F]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
    have hk2 : ¬ k ≤ 2 * m := by
      rw [Finset.mem_range] at hk hnot; omega
    simp [F, hk2]
  have hR :
      (∑ t : Fin (2 * m + 1),
        ((-1 : ℚ) ^ t.1) * LinearMap.trace ℚ (Y.H t.1)
          (corrOp Y t (pushforwardCycle f Z t))) =
      ∑ k ∈ Finset.range (min (2 * n) (2 * m) + 1), F k := by
    have h1 : (∑ t : Fin (2 * m + 1),
        ((-1 : ℚ) ^ t.1) * LinearMap.trace ℚ (Y.H t.1)
          (corrOp Y t (pushforwardCycle f Z t))) = ∑ t : Fin (2 * m + 1), F t.1 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have htm : t.1 ≤ 2 * m := Nat.lt_succ_iff.mp t.2
      by_cases htn : t.1 ≤ 2 * n
      · simp [F, htn, htm, pushforwardCycle]
      · simp [F, htn, pushforwardCycle]
    rw [h1, Fin.sum_univ_eq_sum_range F]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
    have hk1 : ¬ k ≤ 2 * n := by
      rw [Finset.mem_range] at hk hnot; omega
    simp [F, hk1]
  rw [hL, hR]

lemma corrOp_diag_eq_id {m : ℕ} (Y : PoincareSpace m) (q : Fin (2 * m + 1)) :
    corrOp Y q (diagClass Y q) = LinearMap.id := by
  let b := Module.finBasis ℚ (Y.H q.1)
  apply b.ext
  intro j
  simp only [diagClass, map_sum, LinearMap.sum_apply, corrOp_tmul, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.id_coe, id_eq, b]
  have hterm : ∀ i : Fin (Module.finrank ℚ (Y.H q.1)),
      ((-1 : ℚ) ^ q.1) •
        (Y.pair (2 * m - q.1) q.1 ((pairRightEquiv Y q).symm (b.dualBasis i)) (b j) • b i) =
      (if i = j then (1 : ℚ) else 0) • b i := by
    intro i
    rw [Y.pair_comm q.1 (2 * m - q.1) (b j) ((pairRightEquiv Y q).symm (b.dualBasis i)),
      pairRightEquiv_symm_dualBasis Y q i j, smul_smul, ← mul_assoc, ← pow_add]
    have heven : Even (q.1 + q.1 * (2 * m - q.1)) := by
      have hq : q.1 ≤ 2 * m := Nat.lt_succ_iff.mp q.2
      rcases Nat.even_or_odd q.1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨k + k * (2 * m - q.1), ?_⟩
        rw [hk]; ring
      · have hodd : Odd (2 * m - q.1) := by
          refine ⟨m - k - 1, ?_⟩
          omega
        rcases hodd with ⟨r, hr⟩
        refine ⟨(k + 1) + k * (2 * r + 1) + r, ?_⟩
        rw [hr, hk]; ring
    have hpow : ((-1 : ℚ) ^ (q.1 + q.1 * (2 * m - q.1))) = 1 := by
      rcases heven with ⟨r, hr⟩
      rw [hr, ← two_mul, neg_one_pow_two_mul]
    rw [hpow, one_mul]
  refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
  rw [Finset.sum_eq_single j]
  · simp [b]
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma kunnethPair_diag_self_eq_euler {m : ℕ} (Y : PoincareSpace m) :
    kunnethPair Y Y (diagClass Y) (diagClass Y) =
      ∑ q : Fin (2 * m + 1), ((-1 : ℚ) ^ q.1) * (Module.finrank ℚ (Y.H q.1) : ℚ) := by
  rw [kunnethPair_diag_eq_supertrace]
  unfold supertrace
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [corrOp_diag_eq_id Y q, LinearMap.trace_id]

/-! ## Section 2: Positive-Degree Fiber Multisection Lifts via Zariski's Lemma -/

lemma exists_closed_point_finite_residue
    (K A : Type) [Field K] [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ 𝔪 : Ideal A, 𝔪.IsMaximal ∧
      Module.Finite K (A ⧸ 𝔪) ∧ 0 < Module.finrank K (A ⧸ 𝔪) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A
  have : 𝔪.IsMaximal := h𝔪
  let : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have hfin : Module.Finite K (A ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ 𝔪)
  have hpos : 0 < Module.finrank K (A ⧸ 𝔪) := Module.finrank_pos
  exact ⟨𝔪, h𝔪, hfin, hpos⟩

/-! ## Section 3: Image-Only Nefness Criterion -/

lemma supertrace_smul {m : ℕ} (Y : PoincareSpace m) (c : ℚ) (W : KunnethCycle Y Y (2 * m)) :
    supertrace Y (c • W) = c * supertrace Y W := by
  unfold supertrace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, map_smul, smul_eq_mul]
  ring

lemma graph_nef_iff_image_trace {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m)
    (f : PoincareMorphism X Y)
    (EffX : Set (KunnethCycle X Y (2 * n))) (EffImg : Set (KunnethCycle Y Y (2 * m)))
    (hpush : ∀ Z ∈ EffX, pushforwardCycle f Z ∈ EffImg)
    (hlift : ∀ W ∈ EffImg, ∃ d : ℕ, 0 < d ∧ ∃ Z ∈ EffX, pushforwardCycle f Z = (d : ℚ) • W) :
    ((∀ Z ∈ EffX, 0 ≤ kunnethPair X Y (graphClass f) Z) ↔
      (∀ W ∈ EffImg, 0 ≤ supertrace Y W)) ∧
    ((∀ Z ∈ EffX, 0 ≤ kunnethPair X Y (graphClass f) Z) ↔
      (∀ W ∈ EffImg, 0 ≤ kunnethPair Y Y (diagClass Y) W)) := by
  have h1 : (∀ Z ∈ EffX, 0 ≤ kunnethPair X Y (graphClass f) Z) ↔
      (∀ W ∈ EffImg, 0 ≤ supertrace Y W) := by
    constructor
    · intro hnef W hW
      obtain ⟨d, hd, Z, hZ, hZW⟩ := hlift W hW
      have hge := hnef Z hZ
      rw [kunnethPair_graph_eq_diag_pushforward, kunnethPair_diag_eq_supertrace, hZW,
        supertrace_smul] at hge
      have hdpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
      exact nonneg_of_mul_nonneg_right hge hdpos
    · intro himg Z hZ
      rw [kunnethPair_graph_eq_diag_pushforward, kunnethPair_diag_eq_supertrace]
      exact himg _ (hpush Z hZ)
  refine ⟨h1, ?_⟩
  simp_rw [kunnethPair_diag_eq_supertrace]
  exact h1

/-! ## Section 4: Concrete Nefness Test Cases (Point, Constant Map, Curves of Genus g) -/

lemma pointSpace_diag_self :
    kunnethPair pointSpace pointSpace (diagClass pointSpace) (diagClass pointSpace) = 1 := by
  rw [kunnethPair_diag_self_eq_euler]
  rw [Fin.sum_univ_one]
  change ((-1 : ℚ) ^ 0) * (Module.finrank ℚ ℚ : ℚ) = 1
  simp

lemma constantMorphism_fiber_properties {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m)
    (fundX : X.H 0) (fundY : Y.H 0) (ptY : Y.H (2 * m))
    (hpair : Y.pair 0 (2 * m) fundY ptY = 1)
    (hconn : ∀ v : Y.H 0, v = (Y.pair 0 (2 * m) v ptY) • fundY) :
    supertrace Y (fiberClass Y fundY ptY) = 1 ∧
    (∀ c : ℚ, 0 ≤ c → 0 ≤ supertrace Y (c • fiberClass Y fundY ptY)) ∧
    (∀ Z : KunnethCycle X Y (2 * n),
      ∃ c : ℚ, pushforwardCycle (constantMorphism X Y fundX ptY) Z =
        c • fiberClass Y fundY ptY) := by
  have hfib : supertrace Y (fiberClass Y fundY ptY) = 1 := by
    unfold supertrace
    rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
    · have ht := trace_corrOp_tmul Y (0 : Fin (2 * m + 1)) ptY fundY
      change ((-1 : ℚ) ^ (0 : Fin (2 * m + 1)).1) *
        LinearMap.trace ℚ (Y.H (0 : Fin (2 * m + 1)).1)
          (corrOp Y (0 : Fin (2 * m + 1)) (ptY ⊗ₜ[ℚ] fundY)) = 1
      rw [ht]
      change Y.pair (2 * m) 0 ptY fundY = 1
      rw [Y.pair_comm 0 (2 * m) fundY ptY, hpair]
      simp
    · intro q _ hq
      have hqpos : q.1 ≠ 0 := fun h0 => hq (Fin.ext h0)
      rcases q with ⟨val, hval⟩
      cases val with
      | zero => exact absurd rfl hqpos
      | succ k => simp [fiberClass]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  refine ⟨hfib, fun c hc => by rw [supertrace_smul, hfib, mul_one]; exact hc, fun Z => ?_⟩
  have hzero : ∃ c : ℚ,
      pushforwardCycle (constantMorphism X Y fundX ptY) Z 0 = c • (ptY ⊗ₜ[ℚ] fundY) := by
    have h0le : (0 : Fin (2 * m + 1)).1 ≤ 2 * n := Nat.zero_le _
    have hsub : ∀ z0 : X.H (2 * n) ⊗[ℚ] Y.H 0, ∃ c : ℚ,
        TensorProduct.map
          ((constantMorphism X Y fundX ptY).push (2 * n) (2 * m)) LinearMap.id
          z0 = c • (ptY ⊗ₜ[ℚ] fundY) := by
      intro z0
      induction z0 using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add z₁ z₂ ih₁ ih₂ =>
        rcases ih₁ with ⟨c₁, hc₁⟩
        rcases ih₂ with ⟨c₂, hc₂⟩
        exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂, add_smul]⟩
      | tmul α v =>
        refine ⟨X.pair 0 (2 * n) fundX α * Y.pair 0 (2 * m) v ptY, ?_⟩
        rw [TensorProduct.map_tmul]
        have hpush : (constantMorphism X Y fundX ptY).push (2 * n) (2 * m) α =
            (X.pair 0 (2 * n) fundX α) • ptY := by
          change (if h : 2 * n = 2 * n ∧ 2 * m = 2 * m then
            ((X.pair 0 (2 * n) fundX).smulRight ptY) else 0) α = _
          rw [dif_pos ⟨rfl, rfl⟩]
          rfl
        rw [hpush, LinearMap.id_apply]
        conv_lhs => rw [hconn v]
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
        congr 1
        ring
    obtain ⟨c, hc⟩ := hsub (Z 0)
    refine ⟨c, ?_⟩
    change (if ht : (0 : Fin (2 * m + 1)).1 ≤ 2 * n then
      TensorProduct.map ((constantMorphism X Y fundX ptY).push (2 * n) (2 * m)) LinearMap.id (Z 0)
      else 0) = c • (ptY ⊗ₜ[ℚ] fundY)
    rw [dif_pos h0le]
    exact hc
  rcases hzero with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  funext q
  rcases q with ⟨val, hval⟩
  cases val with
  | zero => exact hc
  | succ k =>
    simp only [Pi.smul_apply, fiberClass, smul_zero]
    unfold pushforwardCycle
    split_ifs with hk
    · have hneq : ¬ (2 * n - (k + 1) = 2 * n ∧ 2 * m - (k + 1) = 2 * m) := by omega
      have hpush0 : (constantMorphism X Y fundX ptY).push (2 * n - (k + 1)) (2 * m - (k + 1)) = 0 := by
        simp [constantMorphism, hneq]
      rw [hpush0, TensorProduct.map_zero_left, LinearMap.zero_apply]
    · rfl

lemma curveSpace_diag_self (g : ℕ) :
    kunnethPair (curveSpace g) (curveSpace g)
      (diagClass (curveSpace g)) (diagClass (curveSpace g)) = 2 - 2 * (g : ℚ) := by
  rw [kunnethPair_diag_self_eq_euler]
  rw [Fin.sum_univ_three]
  have h0 : Module.finrank ℚ ((curveSpace g).H 0) = 1 := by
    change Module.finrank ℚ ℚ = 1
    exact Module.finrank_self ℚ
  have h1 : Module.finrank ℚ ((curveSpace g).H 1) = 2 * g := by
    change Module.finrank ℚ (Fin g → ℚ × ℚ) = 2 * g
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod, Module.finrank_self, mul_comm]
  have h2 : Module.finrank ℚ ((curveSpace g).H 2) = 1 := by
    change Module.finrank ℚ ℚ = 1
    exact Module.finrank_self ℚ
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]
  push_cast
  ring

lemma p1CurveClass_supertrace (a b : ℚ) :
    supertrace (curveSpace 0) (p1CurveClass a b) = a + b := by
  unfold supertrace
  rw [Fin.sum_univ_three]
  have h0 : ((-1 : ℚ) ^ (0 : Fin 3).1) * LinearMap.trace ℚ ((curveSpace 0).H (0 : Fin 3).1)
      (corrOp (curveSpace 0) 0 (p1CurveClass a b 0)) = a := by
    have ht := trace_corrOp_tmul (curveSpace 0) (0 : Fin 3) a (1 : ℚ)
    change ((-1 : ℚ) ^ (0 : Fin 3).1) * LinearMap.trace ℚ ((curveSpace 0).H (0 : Fin 3).1)
      (corrOp (curveSpace 0) (0 : Fin 3) (a ⊗ₜ[ℚ] (1 : ℚ))) = a
    rw [ht]
    change a * 1 = a
    ring
  have h1 : ((-1 : ℚ) ^ (1 : Fin 3).1) * LinearMap.trace ℚ ((curveSpace 0).H (1 : Fin 3).1)
      (corrOp (curveSpace 0) 1 (p1CurveClass a b 1)) = 0 := by
    simp [p1CurveClass]
  have h2 : ((-1 : ℚ) ^ (2 : Fin 3).1) * LinearMap.trace ℚ ((curveSpace 0).H (2 : Fin 3).1)
      (corrOp (curveSpace 0) 2 (p1CurveClass a b 2)) = b := by
    have ht := trace_corrOp_tmul (curveSpace 0) (2 : Fin 3) (1 : ℚ) b
    change ((-1 : ℚ) ^ (2 : Fin 3).1) * LinearMap.trace ℚ ((curveSpace 0).H (2 : Fin 3).1)
      (corrOp (curveSpace 0) (2 : Fin 3) ((1 : ℚ) ⊗ₜ[ℚ] b)) = b
    rw [ht]
    change 1 * b = b
    ring
  rw [h0, h1, h2, add_zero]

/-! ## Section 5: Linear Rado's Theorem by Deletion -/

lemma linear_rado_forward {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {m : ℕ} (W : Fin m → Submodule k V)
    (hv : ∃ v : Fin m → V, (∀ i : Fin m, v i ∈ W i) ∧ LinearIndependent k v) :
    ∀ S : Finset (Fin m), S.card ≤ Module.finrank k ↥(S.sup W) := by
  rcases hv with ⟨v, hmem, hind⟩
  intro S
  have hsub : Submodule.span k (Set.range (fun i : S => v i.1)) ≤ S.sup W := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact Finset.le_sup (f := W) hi (hmem i)
  have hindS : LinearIndependent k (fun i : S => v i.1) :=
    hind.comp Subtype.val Subtype.val_injective
  have hcard : Module.finrank k ↥(Submodule.span k (Set.range (fun i : S => v i.1))) = S.card := by
    rw [finrank_span_eq_card hindS, Fintype.card_coe]
  rw [← hcard]
  exact Submodule.finrank_mono hsub

/-- Deletion step for Linear Rado: if `finrank (W i₀) >= 2`, write `W i₀ = U₁ ⊔ U₂` with
strictly smaller subspaces `U₁, U₂`, and show by submodularity of `finrank` that at least one
deletion preserves the Rado subset-rank condition. -/
lemma linear_rado_deletion_step {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {m : ℕ} (W : Fin m → Submodule k V)
    (hRado : ∀ S : Finset (Fin m), S.card ≤ Module.finrank k ↥(S.sup W))
    (i₀ : Fin m) (hdim : 2 ≤ Module.finrank k ↥(W i₀)) :
    ∃ U : Submodule k V, U ≤ W i₀ ∧ Module.finrank k ↥U < Module.finrank k ↥(W i₀) ∧
      ∀ S : Finset (Fin m), S.card ≤ Module.finrank k ↥(S.sup (Function.update W i₀ U)) := by
  let r := Module.finrank k ↥(W i₀)
  let b := Module.finBasis k ↥(W i₀)
  let e0 : Fin r := ⟨0, by omega⟩
  let e1 : Fin r := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by
    intro h
    have hval : e0.1 = e1.1 := congrArg Fin.val h
    simp only [e0, e1] at hval
    omega
  let U₁ : Submodule k V :=
    Submodule.span k ((fun j : Fin r => (b j : V)) '' (Finset.univ.erase e0 : Set (Fin r)))
  let U₂ : Submodule k V :=
    Submodule.span k ((fun j : Fin r => (b j : V)) '' (Finset.univ.erase e1 : Set (Fin r)))
  have hU₁_le : U₁ ≤ W i₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, _, rfl⟩
    exact (b j).2
  have hU₂_le : U₂ ≤ W i₀ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, _, rfl⟩
    exact (b j).2
  have hU₁_lt : Module.finrank k ↥U₁ < r := by
    have hle : Module.finrank k ↥U₁ ≤ (Finset.univ.erase e0).card := by
      have h1 := finrank_span_le_card (R := k)
        ((fun j : Fin r => (b j : V)) '' (Finset.univ.erase e0 : Set (Fin r)))
      refine h1.trans ?_
      rw [Set.toFinset_image]
      refine Finset.card_image_le.trans ?_
      rw [Finset.toFinset_coe]
    rw [Finset.card_erase_of_mem (Finset.mem_univ e0), Finset.card_fin] at hle
    omega
  have hU₂_lt : Module.finrank k ↥U₂ < r := by
    have hle : Module.finrank k ↥U₂ ≤ (Finset.univ.erase e1).card := by
      have h1 := finrank_span_le_card (R := k)
        ((fun j : Fin r => (b j : V)) '' (Finset.univ.erase e1 : Set (Fin r)))
      refine h1.trans ?_
      rw [Set.toFinset_image]
      refine Finset.card_image_le.trans ?_
      rw [Finset.toFinset_coe]
    rw [Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_fin] at hle
    omega
  have hsup : U₁ ⊔ U₂ = W i₀ := by
    apply le_antisymm (sup_le hU₁_le hU₂_le)
    intro x hx
    have hrep : (⟨x, hx⟩ : W i₀) = ∑ j : Fin r, b.repr ⟨x, hx⟩ j • b j := (b.sum_repr ⟨x, hx⟩).symm
    have hx_eq : x = ∑ j : Fin r, b.repr ⟨x, hx⟩ j • (b j : V) := by
      have := congrArg Subtype.val hrep
      simpa only [Submodule.coe_sum, SetLike.val_smul] using this
    rw [hx_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    by_cases hj : j = e0
    · subst hj
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨e0, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨he01, Finset.mem_univ e0⟩), rfl⟩)
    · exact Submodule.mem_sup_left (Submodule.subset_span
        ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩), rfl⟩)
  by_contra hnone
  push Not at hnone
  obtain ⟨T₁, hT₁⟩ := hnone U₁ hU₁_le hU₁_lt
  obtain ⟨T₂, hT₂⟩ := hnone U₂ hU₂_le hU₂_lt
  have hi₁ : i₀ ∈ T₁ := by
    by_contra hnot
    have heq : T₁.sup (Function.update W i₀ U₁) = T₁.sup W := by
      refine Finset.sup_congr rfl fun j hj => ?_
      have hjne : j ≠ i₀ := fun h => hnot (h ▸ hj)
      exact Function.update_of_ne hjne U₁ W
    rw [heq] at hT₁
    exact not_lt.mpr (hRado T₁) hT₁
  have hi₂ : i₀ ∈ T₂ := by
    by_contra hnot
    have heq : T₂.sup (Function.update W i₀ U₂) = T₂.sup W := by
      refine Finset.sup_congr rfl fun j hj => ?_
      have hjne : j ≠ i₀ := fun h => hnot (h ▸ hj)
      exact Function.update_of_ne hjne U₂ W
    rw [heq] at hT₂
    exact not_lt.mpr (hRado T₂) hT₂
  let S₁ := T₁.erase i₀
  let S₂ := T₂.erase i₀
  have hS₁_card : S₁.card + 1 = T₁.card := Finset.card_erase_add_one hi₁
  have hS₂_card : S₂.card + 1 = T₂.card := Finset.card_erase_add_one hi₂
  have hA_eq : T₁.sup (Function.update W i₀ U₁) = U₁ ⊔ S₁.sup W := by
    rw [← Finset.insert_erase hi₁, Finset.sup_insert, Function.update_self]
    congr 1
    refine Finset.sup_congr rfl fun j hj => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) U₁ W
  have hB_eq : T₂.sup (Function.update W i₀ U₂) = U₂ ⊔ S₂.sup W := by
    rw [← Finset.insert_erase hi₂, Finset.sup_insert, Function.update_self]
    congr 1
    refine Finset.sup_congr rfl fun j hj => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) U₂ W
  let A := T₁.sup (Function.update W i₀ U₁)
  let B := T₂.sup (Function.update W i₀ U₂)
  have hAB_sup : A ⊔ B = (insert i₀ (S₁ ∪ S₂)).sup W := by
    show T₁.sup (Function.update W i₀ U₁) ⊔ T₂.sup (Function.update W i₀ U₂) = _
    rw [hA_eq, hB_eq, Finset.sup_insert, Finset.sup_union, ← hsup]
    ac_rfl
  have hAB_inf : (S₁ ∩ S₂).sup W ≤ A ⊓ B := by
    refine le_inf ?_ ?_
    · show (S₁ ∩ S₂).sup W ≤ T₁.sup (Function.update W i₀ U₁)
      rw [hA_eq]
      exact (Finset.sup_mono Finset.inter_subset_left).trans le_sup_right
    · show (S₁ ∩ S₂).sup W ≤ T₂.sup (Function.update W i₀ U₂)
      rw [hB_eq]
      exact (Finset.sup_mono Finset.inter_subset_right).trans le_sup_right
  have hi₀_not_union : i₀ ∉ S₁ ∪ S₂ := by
    simp [S₁, S₂]
  have hsup_ge : (S₁ ∪ S₂).card + 1 ≤ Module.finrank k ↥(A ⊔ B) := by
    rw [hAB_sup, ← Finset.card_insert_of_notMem hi₀_not_union]
    exact hRado (insert i₀ (S₁ ∪ S₂))
  have hinf_ge : (S₁ ∩ S₂).card ≤ Module.finrank k ↥(A ⊓ B) :=
    (hRado (S₁ ∩ S₂)).trans (Submodule.finrank_mono hAB_inf)
  have hA_lt : Module.finrank k ↥A < T₁.card := hT₁
  have hB_lt : Module.finrank k ↥B < T₂.card := hT₂
  have hgrass : Module.finrank k ↥(A ⊔ B) + Module.finrank k ↥(A ⊓ B) =
      Module.finrank k ↥A + Module.finrank k ↥B :=
    Submodule.finrank_sup_add_finrank_inf_eq A B
  have hcard_ui : (S₁ ∪ S₂).card + (S₁ ∩ S₂).card = S₁.card + S₂.card :=
    Finset.card_union_add_card_inter S₁ S₂
  omega

lemma linear_rado_backward {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {m : ℕ} :
    ∀ (N : ℕ) (W : Fin m → Submodule k V),
      (∑ i : Fin m, Module.finrank k ↥(W i)) = N →
      (∀ S : Finset (Fin m), S.card ≤ Module.finrank k ↥(S.sup W)) →
      ∃ v : Fin m → V, (∀ i : Fin m, v i ∈ W i) ∧ LinearIndependent k v := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro W hN hRado
    by_cases hall : ∀ i : Fin m, Module.finrank k ↥(W i) ≤ 1
    · have heq1 : ∀ i : Fin m, Module.finrank k ↥(W i) = 1 := by
        intro i
        have hge : 1 ≤ Module.finrank k ↥(W i) := by
          simpa using hRado {i}
        exact le_antisymm (hall i) hge
      have hne : ∀ i : Fin m, ∃ x : V, x ∈ W i ∧ x ≠ 0 := by
        intro i
        have hbot : W i ≠ ⊥ := by
          intro hb
          have := heq1 i
          rw [hb, finrank_bot] at this
          omega
        exact Submodule.exists_mem_ne_zero_of_ne_bot hbot
      choose v hvmem hvne using hne
      have hspan_eq : ∀ i : Fin m, Submodule.span k {v i} = W i := by
        intro i
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_singleton_le_iff_mem]; exact hvmem i
        · rw [finrank_span_singleton (hvne i), heq1 i]
      have hspan_range : Submodule.span k (Set.range v) = Finset.univ.sup W := by
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact Finset.le_sup (f := W) (Finset.mem_univ i) (hvmem i)
        · refine Finset.sup_le fun i _ => ?_
          rw [← hspan_eq i, Submodule.span_singleton_le_iff_mem]
          exact Submodule.subset_span ⟨i, rfl⟩
      have hfin_ge : m ≤ Module.finrank k ↥(Submodule.span k (Set.range v)) := by
        rw [hspan_range]
        simpa using hRado Finset.univ
      have hfin_le : Module.finrank k ↥(Submodule.span k (Set.range v)) ≤ m := by
        calc Module.finrank k ↥(Submodule.span k (Set.range v))
            ≤ (Set.range v).toFinset.card := finrank_span_le_card _
          _ ≤ Fintype.card (Fin m) := by
              rw [Set.toFinset_range]
              exact Finset.card_image_le.trans (by simp)
          _ = m := Fintype.card_fin m
      have hfin_eq : Fintype.card (Fin m) = Module.finrank k ↥(Submodule.span k (Set.range v)) := by
        rw [Fintype.card_fin]
        omega
      exact ⟨v, hvmem, linearIndependent_iff_card_eq_finrank_span.mpr (by simpa [Set.finrank] using hfin_eq)⟩
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      obtain ⟨U, hUle, hUlt, hURado⟩ := linear_rado_deletion_step W hRado i₀ (by omega)
      let W' := Function.update W i₀ U
      have hsum_lt : (∑ i : Fin m, Module.finrank k ↥(W' i)) < N := by
        rw [← hN]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · by_cases hi : i = i₀
          · subst hi
            rw [show W' i = U from Function.update_self i U W]
            exact le_of_lt hUlt
          · rw [show W' i = W i from Function.update_of_ne hi U W]
        · rw [show W' i₀ = U from Function.update_self i₀ U W]
          exact hUlt
      obtain ⟨v, hvmem, hvind⟩ := ih _ hsum_lt W' rfl hURado
      refine ⟨v, fun i => ?_, hvind⟩
      by_cases hi : i = i₀
      · subst hi
        have hv' := hvmem i
        rw [show W' i = U from Function.update_self i U W] at hv'
        exact hUle hv'
      · have hv' := hvmem i
        rwa [show W' i = W i from Function.update_of_ne hi U W] at hv'

lemma linear_rado_iff {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (m : ℕ) (W : Fin m → Submodule k V) :
    (∃ v : Fin m → V, (∀ i : Fin m, v i ∈ W i) ∧ LinearIndependent k v) ↔
      (∀ S : Finset (Fin m), S.card ≤ Module.finrank k ↥(S.sup W)) :=
  ⟨linear_rado_forward W, linear_rado_backward _ W rfl⟩

/-! ## Section 6: Local Nakayama Test, Primary Ideal Globalization, and Polynomial Transversality -/

lemma local_transverse_jet_nakayama {B : Type} [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (I K J : Ideal B)
    (hI : I ≤ IsLocalRing.maximalIdeal B)
    (hK : K ≤ IsLocalRing.maximalIdeal B)
    (hsum : I ⊔ K = IsLocalRing.maximalIdeal B)
    (hinf : I ⊓ K = I * K)
    (hJI : J ≤ I) :
    J = I ↔ J ⊔ K ⊔ IsLocalRing.maximalIdeal B ^ 2 = IsLocalRing.maximalIdeal B := by
  set 𝔪 := IsLocalRing.maximalIdeal B
  constructor
  · rintro rfl
    rw [hsum]
    apply le_antisymm
    · exact sup_le le_rfl (by rw [sq]; exact Ideal.mul_le_left)
    · exact le_sup_left
  · intro hjet
    apply le_antisymm hJI
    have hle : I ≤ J ⊔ 𝔪 • I := by
      intro a ha
      have ha_m : a ∈ 𝔪 := hI ha
      rw [← hjet] at ha_m
      rcases Submodule.mem_sup.mp ha_m with ⟨jk, hjk, m2, hm2, hadd⟩
      rcases Submodule.mem_sup.mp hjk with ⟨j, hj, k, hk, rfl⟩
      have hm2' : m2 ∈ I * 𝔪 ⊔ K := by
        have hsq : 𝔪 ^ 2 ≤ I * 𝔪 ⊔ K := by
          rw [sq, ← hsum, Ideal.sup_mul]
          refine sup_le ?_ ?_
          · exact le_sup_of_le_left (Ideal.mul_mono le_rfl (by rw [hsum]))
          · exact le_sup_of_le_right Ideal.mul_le_left
        exact hsq hm2
      rcases Submodule.mem_sup.mp hm2' with ⟨r, hr, k', hk', rfl⟩
      have hdiff_I : a - j - r ∈ I :=
        sub_mem (sub_mem ha (hJI hj)) (Ideal.mul_le_left hr)
      have hdiff_eq : a - j - r = k + k' := by
        rw [← hadd]
        ring
      have hdiff_K : a - j - r ∈ K := by
        rw [hdiff_eq]
        exact K.add_mem hk hk'
      have hdiff_IK : a - j - r ∈ I * K := by
        rw [← hinf]
        exact ⟨hdiff_I, hdiff_K⟩
      have hdiff_mI : a - j - r ∈ 𝔪 • I := by
        rw [smul_eq_mul, mul_comm]
        exact Ideal.mul_mono le_rfl hK hdiff_IK
      have hr_mI : r ∈ 𝔪 • I := by
        rw [smul_eq_mul, mul_comm]
        exact hr
      have ha_eq : a = j + (r + (a - j - r)) := by ring
      rw [ha_eq]
      exact Submodule.add_mem_sup hj (Submodule.add_mem _ hr_mI hdiff_mI)
    exact Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian I) (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle

lemma primary_eq_prime_of_loc_eq {R : Type} [CommRing R] (P M J : Ideal R)
    [P.IsPrime] [M.IsPrime]
    (hPM : P ≤ M) (hJP : J ≤ P) (hprim : J.IsPrimary) (hrad : J.radical = P) :
    J = P ↔ J.map (algebraMap R (Localization.AtPrime M)) =
      P.map (algebraMap R (Localization.AtPrime M)) := by
  constructor
  · rintro rfl; rfl
  · intro hloc
    apply le_antisymm hJP
    intro a ha
    have hmem : algebraMap R (Localization.AtPrime M) a ∈
        J.map (algebraMap R (Localization.AtPrime M)) := by
      rw [hloc]
      exact Ideal.mem_map_of_mem _ ha
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl] at hmem
    obtain ⟨s, hs, hsa⟩ := hmem
    have hs_not_rad : s ∉ J.radical := by
      rw [hrad]
      exact fun hsP => hs (hPM hsP)
    rw [mul_comm] at hsa
    rcases (Ideal.isPrimary_iff.mp hprim).2 hsa with haJ | hsrad
    · exact haJ
    · exact absurd hsrad hs_not_rad

/-- Coordinate right ideal `(y_0, ..., y_{m-1})` in `k[u, y]`. -/
noncomputable def coordRightIdeal (k : Type) [CommRing k] (n m : ℕ) :
    Ideal (MvPolynomial (Fin n ⊕ Fin m) k) :=
  Ideal.span (Set.range fun j : Fin m => MvPolynomial.X (Sum.inr j))

/-- Automorphism of `k[u, y]` sending `u_i |-> u_i` and `y_j |-> y_j - f_j(u)`. -/
noncomputable def polyGraphEquiv {k : Type} [CommRing k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) :
    MvPolynomial (Fin n ⊕ Fin m) k ≃ₐ[k] MvPolynomial (Fin n ⊕ Fin m) k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
      (fun j => MvPolynomial.X (Sum.inr j) - MvPolynomial.rename Sum.inl (f j))))
    (MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
      (fun j => MvPolynomial.X (Sum.inr j) + MvPolynomial.rename Sum.inl (f j))))
    (by
      apply MvPolynomial.algHom_ext
      intro a
      rcases a with i | j
      · simp
      · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          MvPolynomial.aeval_X, Sum.elim_inr, map_add]
        have hfix : (MvPolynomial.aeval
            (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
              (fun j => MvPolynomial.X (Sum.inr j) - MvPolynomial.rename Sum.inl (f j))))
            (MvPolynomial.rename Sum.inl (f j)) = MvPolynomial.rename Sum.inl (f j) := by
          rw [MvPolynomial.aeval_rename]
          change MvPolynomial.aeval (fun i => MvPolynomial.X (Sum.inl i)) (f j) = _
          rw [MvPolynomial.rename_eq_aeval]
          rfl
        rw [hfix]
        ring)
    (by
      apply MvPolynomial.algHom_ext
      intro a
      rcases a with i | j
      · simp
      · simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
          MvPolynomial.aeval_X, Sum.elim_inr, map_sub]
        have hfix : (MvPolynomial.aeval
            (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
              (fun j => MvPolynomial.X (Sum.inr j) + MvPolynomial.rename Sum.inl (f j))))
            (MvPolynomial.rename Sum.inl (f j)) = MvPolynomial.rename Sum.inl (f j) := by
          rw [MvPolynomial.aeval_rename]
          change MvPolynomial.aeval (fun i => MvPolynomial.X (Sum.inl i)) (f j) = _
          rw [MvPolynomial.rename_eq_aeval]
          rfl
        rw [hfix]
        ring)

lemma coordRightIdeal_isPrime (k : Type) [Field k] (n m : ℕ) :
    (coordRightIdeal k n m).IsPrime := by
  let evalLeft : MvPolynomial (Fin n ⊕ Fin m) k →+* MvPolynomial (Fin n) k :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X 0)
  have hker : coordRightIdeal k n m = RingHom.ker evalLeft := by
    apply le_antisymm
    · rw [coordRightIdeal, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp [RingHom.mem_ker, evalLeft]
    · intro p hp
      rw [RingHom.mem_ker] at hp
      rw [MvPolynomial.as_sum p]
      refine Ideal.sum_mem _ fun d hd => ?_
      by_cases hex : ∃ j : Fin m, d (Sum.inr j) ≠ 0
      · obtain ⟨j, hj⟩ := hex
        have hj1 : 1 ≤ d (Sum.inr j) := Nat.pos_of_ne_zero hj
        have hdecomp : Finsupp.single (Sum.inr j) 1 + (d - Finsupp.single (Sum.inr j) 1) = d := by
          ext b
          by_cases hbj : b = Sum.inr j
          · subst hbj; simp [Nat.add_sub_of_le hj1]
          · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hbj,
              zero_add, Nat.sub_zero]
        have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
            MvPolynomial.X (Sum.inr j) *
              MvPolynomial.monomial (d - Finsupp.single (Sum.inr j) 1) (MvPolynomial.coeff d p) := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hdecomp]
        rw [hmon]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
      · push Not at hex
        let dL : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d (Sum.inl i))
        have hcoeff_zero : MvPolynomial.coeff dL (evalLeft p) = 0 := by
          rw [hp, MvPolynomial.coeff_zero]
        have heval_sum : evalLeft p =
            ∑ e ∈ p.support, evalLeft (MvPolynomial.monomial e (MvPolynomial.coeff e p)) := by
          conv_lhs => rw [MvPolynomial.as_sum p]
          rw [map_sum]
        have hterm : ∀ e : Fin n ⊕ Fin m →₀ ℕ,
            evalLeft (MvPolynomial.monomial e (MvPolynomial.coeff e p)) =
              if ∀ j : Fin m, e (Sum.inr j) = 0 then
                MvPolynomial.monomial
                  (Finsupp.equivFunOnFinite.symm (fun i => e (Sum.inl i)))
                  (MvPolynomial.coeff e p)
              else 0 := by
          intro e
          simp only [evalLeft, MvPolynomial.eval₂Hom_monomial]
          by_cases he : ∀ j : Fin m, e (Sum.inr j) = 0
          · rw [if_pos he]
            have hprod : (e.prod fun a r =>
                (Sum.elim MvPolynomial.X (0 : Fin m → MvPolynomial (Fin n) k) a) ^ r) =
                MvPolynomial.monomial
                  (Finsupp.equivFunOnFinite.symm (fun i => e (Sum.inl i))) 1 := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype,
                Finsupp.prod_fintype]
              · rw [Fintype.prod_sum_type]
                have hr : (∏ j : Fin m,
                    (Sum.elim MvPolynomial.X (0 : Fin m → MvPolynomial (Fin n) k) (Sum.inr j)) ^
                      e (Sum.inr j)) = 1 := by
                  refine Finset.prod_eq_one fun j _ => ?_
                  simp [he j]
                rw [hr, mul_one]
                refine Finset.prod_congr rfl fun i _ => ?_
                simp
              · intro i; simp
              · intro a; simp
            rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
          · rw [if_neg he]
            push Not at he
            obtain ⟨j, hj⟩ := he
            have hprod0 : (e.prod fun a r =>
                (Sum.elim MvPolynomial.X (0 : Fin m → MvPolynomial (Fin n) k) a) ^ r) = 0 := by
              rw [Finsupp.prod]
              refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj) ?_
              simp [zero_pow hj]
            rw [hprod0, mul_zero]
        rw [heval_sum] at hcoeff_zero
        have hsingle : MvPolynomial.coeff dL
            (∑ e ∈ p.support, evalLeft (MvPolynomial.monomial e (MvPolynomial.coeff e p))) =
            MvPolynomial.coeff d p := by
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d]
          · rw [hterm d, if_pos hex, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro e _ hed
            rw [hterm e]
            split_ifs with he
            · rw [MvPolynomial.coeff_monomial, if_neg]
              intro heq
              apply hed
              ext a
              rcases a with i | j
              · have := DFunLike.congr_fun heq i
                simpa [dL] using this
              · rw [he j, hex j]
            · simp
          · intro hd'; exact absurd hd hd'
        rw [hsingle] at hcoeff_zero
        exact absurd hcoeff_zero (MvPolynomial.mem_support_iff.mp hd)
  rw [hker]
  exact RingHom.ker_isPrime evalLeft

lemma coordRight_sup_fiber (k : Type) [CommRing k] (n m : ℕ) :
    coordRightIdeal k n m ⊔ polyFiberIdeal k n m = polyOriginIdeal k n m := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [coordRightIdeal, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨Sum.inr j, rfl⟩
    · rw [polyFiberIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨Sum.inl i, rfl⟩
  · rw [polyOriginIdeal, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    rcases a with i | j
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)

lemma mem_coordRightIdeal_iff (k : Type) [CommRing k] (n m : ℕ)
    (p : MvPolynomial (Fin n ⊕ Fin m) k) :
    p ∈ coordRightIdeal k n m ↔ ∀ d ∈ p.support, ∃ j : Fin m, d (Sum.inr j) ≠ 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩ d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
      split_ifs at hd with h
      · subst h; exact ⟨j, by simp⟩
      · exact absurd rfl hd
    · intro d hd; simp at hd
    · intro x y _ _ hx hy d hd
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
      · exact hx d h
      · exact hy d h
    · intro a x _ hx d hd
      obtain ⟨e₁, _, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a x hd)
      obtain ⟨j, hj⟩ := hx e₂ he₂
      exact ⟨j, by simp [hj]⟩
  · intro h
    rw [MvPolynomial.as_sum p]
    refine Ideal.sum_mem _ fun d hd => ?_
    obtain ⟨j, hj⟩ := h d hd
    have hj1 : 1 ≤ d (Sum.inr j) := Nat.pos_of_ne_zero hj
    have hdecomp : Finsupp.single (Sum.inr j) 1 + (d - Finsupp.single (Sum.inr j) 1) = d := by
      ext b
      by_cases hbj : b = Sum.inr j
      · subst hbj; simp [Nat.add_sub_of_le hj1]
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hbj,
          zero_add, Nat.sub_zero]
    have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
        MvPolynomial.X (Sum.inr j) *
          MvPolynomial.monomial (d - Finsupp.single (Sum.inr j) 1) (MvPolynomial.coeff d p) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hdecomp]
    rw [hmon]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

lemma mem_polyFiberIdeal_iff (k : Type) [CommRing k] (n m : ℕ)
    (p : MvPolynomial (Fin n ⊕ Fin m) k) :
    p ∈ polyFiberIdeal k n m ↔ ∀ d ∈ p.support, ∃ i : Fin n, d (Sum.inl i) ≠ 0 := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩ d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hd
      split_ifs at hd with h
      · subst h; exact ⟨i, by simp⟩
      · exact absurd rfl hd
    · intro d hd; simp at hd
    · intro x y _ _ hx hy d hd
      rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h | h
      · exact hx d h
      · exact hy d h
    · intro a x _ hx d hd
      obtain ⟨e₁, _, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a x hd)
      obtain ⟨i, hi⟩ := hx e₂ he₂
      exact ⟨i, by simp [hi]⟩
  · intro h
    rw [MvPolynomial.as_sum p]
    refine Ideal.sum_mem _ fun d hd => ?_
    obtain ⟨i, hi⟩ := h d hd
    have hi1 : 1 ≤ d (Sum.inl i) := Nat.pos_of_ne_zero hi
    have hdecomp : Finsupp.single (Sum.inl i) 1 + (d - Finsupp.single (Sum.inl i) 1) = d := by
      ext b
      by_cases hbi : b = Sum.inl i
      · subst hbi; simp [Nat.add_sub_of_le hi1]
      · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hbi,
          zero_add, Nat.sub_zero]
    have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
        MvPolynomial.X (Sum.inl i) *
          MvPolynomial.monomial (d - Finsupp.single (Sum.inl i) 1) (MvPolynomial.coeff d p) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hdecomp]
    rw [hmon]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

lemma coordRight_inf_fiber (k : Type) [CommRing k] (n m : ℕ) :
    coordRightIdeal k n m ⊓ polyFiberIdeal k n m =
      coordRightIdeal k n m * polyFiberIdeal k n m := by
  apply le_antisymm _ Ideal.mul_le_inf
  intro p ⟨hpR, hpF⟩
  have hR := (mem_coordRightIdeal_iff k n m p).mp hpR
  have hF := (mem_polyFiberIdeal_iff k n m p).mp hpF
  rw [MvPolynomial.as_sum p]
  refine Ideal.sum_mem _ fun d hd => ?_
  obtain ⟨j, hj⟩ := hR d hd
  obtain ⟨i, hi⟩ := hF d hd
  have hj1 : 1 ≤ d (Sum.inr j) := Nat.pos_of_ne_zero hj
  have hi1 : 1 ≤ d (Sum.inl i) := Nat.pos_of_ne_zero hi
  let e := d - Finsupp.single (Sum.inr j) 1 - Finsupp.single (Sum.inl i) 1
  have hdecomp : Finsupp.single (Sum.inr j) 1 + (Finsupp.single (Sum.inl i) 1 + e) = d := by
    ext b
    rcases b with i' | j'
    · by_cases hii : i' = i
      · subst hii
        simp only [e, Finsupp.add_apply, Finsupp.tsub_apply]
        rw [Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_same]
        omega
      · simp only [e, Finsupp.add_apply, Finsupp.tsub_apply]
        rw [Finsupp.single_eq_of_ne (by simp), Finsupp.single_eq_of_ne (by simp [hii])]
        omega
    · by_cases hjj : j' = j
      · subst hjj
        simp only [e, Finsupp.add_apply, Finsupp.tsub_apply]
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by simp)]
        omega
      · simp only [e, Finsupp.add_apply, Finsupp.tsub_apply]
        rw [Finsupp.single_eq_of_ne (by simp [hjj]), Finsupp.single_eq_of_ne (by simp)]
        omega
  have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
      MvPolynomial.X (Sum.inr j) *
        (MvPolynomial.X (Sum.inl i) * MvPolynomial.monomial e (MvPolynomial.coeff d p)) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
      one_mul, one_mul, hdecomp]
  rw [hmon]
  exact Ideal.mul_mem_mul (Ideal.subset_span ⟨j, rfl⟩)
    (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩))

lemma polyGraphEquiv_map_ideals {k : Type} [CommRing k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k)
    (hf0 : ∀ j : Fin m, MvPolynomial.constantCoeff (f j) = 0) :
    (coordRightIdeal k n m).map (polyGraphEquiv f).toRingHom = polyGraphIdeal f ∧
    (polyFiberIdeal k n m).map (polyGraphEquiv f).toRingHom = polyFiberIdeal k n m ∧
    (polyOriginIdeal k n m).map (polyGraphEquiv f).toRingHom = polyOriginIdeal k n m := by
  have h1 : (coordRightIdeal k n m).map (polyGraphEquiv f).toRingHom = polyGraphIdeal f := by
    rw [coordRightIdeal, Ideal.map_span, polyGraphIdeal]
    congr 1
    ext x
    simp [polyGraphEquiv]
  have h2 : (polyFiberIdeal k n m).map (polyGraphEquiv f).toRingHom = polyFiberIdeal k n m := by
    rw [polyFiberIdeal, Ideal.map_span]
    congr 1
    ext x
    simp [polyGraphEquiv]
  have hmem_fib : ∀ j : Fin m, MvPolynomial.rename Sum.inl (f j) ∈ polyFiberIdeal k n m := by
    intro j
    rw [mem_polyFiberIdeal_iff]
    intro d hd
    rw [MvPolynomial.support_rename_of_injective Sum.inl_injective] at hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    have he0 : e ≠ 0 := by
      intro h0; subst h0
      exact MvPolynomial.mem_support_iff.mp he (by simpa [MvPolynomial.constantCoeff_eq] using hf0 j)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp he0
    refine ⟨i, ?_⟩
    simpa [Finsupp.mapDomain_apply Sum.inl_injective] using hi
  have h3 : (polyOriginIdeal k n m).map (polyGraphEquiv f).toRingHom = polyOriginIdeal k n m := by
    rw [← coordRight_sup_fiber, Ideal.map_sup, h1, h2]
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rw [polyGraphIdeal, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hXr : MvPolynomial.X (Sum.inr j) ∈ coordRightIdeal k n m ⊔ polyFiberIdeal k n m :=
        Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩)
      have hfj : MvPolynomial.rename Sum.inl (f j) ∈ coordRightIdeal k n m ⊔ polyFiberIdeal k n m :=
        Ideal.mem_sup_right (hmem_fib j)
      exact sub_mem hXr hfj
    · refine sup_le ?_ le_sup_right
      rw [coordRightIdeal, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hsum_eq : MvPolynomial.X (Sum.inr j) =
          (MvPolynomial.X (Sum.inr j) - MvPolynomial.rename Sum.inl (f j)) +
            MvPolynomial.rename Sum.inl (f j) := by ring
      dsimp only
      rw [hsum_eq]
      exact Submodule.add_mem_sup (Ideal.subset_span ⟨j, rfl⟩) (hmem_fib j)
  exact ⟨h1, h2, h3⟩

lemma polyGraph_transverse (k : Type) [Field k] (n m : ℕ)
    (f : Fin m → MvPolynomial (Fin n) k)
    (hf0 : ∀ j : Fin m, MvPolynomial.constantCoeff (f j) = 0) :
    (polyGraphIdeal f).IsPrime ∧
    (polyOriginIdeal k n m).IsMaximal ∧
    polyGraphIdeal f ≤ polyOriginIdeal k n m ∧
    polyFiberIdeal k n m ≤ polyOriginIdeal k n m ∧
    polyGraphIdeal f ⊔ polyFiberIdeal k n m = polyOriginIdeal k n m ∧
    polyGraphIdeal f ⊓ polyFiberIdeal k n m = polyGraphIdeal f * polyFiberIdeal k n m ∧
    (let B := Localization.AtPrime (polyOriginIdeal k n m)
     let φ := algebraMap (MvPolynomial (Fin n ⊕ Fin m) k) B
     (polyGraphIdeal f).map φ ⊔ (polyFiberIdeal k n m).map φ = IsLocalRing.maximalIdeal B ∧
     (polyGraphIdeal f).map φ ⊓ (polyFiberIdeal k n m).map φ =
       (polyGraphIdeal f).map φ * (polyFiberIdeal k n m).map φ) := by
  obtain ⟨h1, h2, h3⟩ := polyGraphEquiv_map_ideals f hf0
  let e := polyGraphEquiv f
  have : (coordRightIdeal k n m).IsPrime := coordRightIdeal_isPrime k n m
  have hprime : (polyGraphIdeal f).IsPrime := by
    rw [← h1]
    have hcomap : (coordRightIdeal k n m).map e.toRingHom =
        (coordRightIdeal k n m).comap e.symm.toRingHom := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [e] using hy
      · intro hx
        exact ⟨e.symm x, hx, by simp [e]⟩
    rw [hcomap]
    exact Ideal.IsPrime.comap e.symm.toRingHom
  have hmax : (polyOriginIdeal k n m).IsMaximal := instIsMaximalPolyOriginIdeal k n m
  have hsup : polyGraphIdeal f ⊔ polyFiberIdeal k n m = polyOriginIdeal k n m := by
    rw [← h1, ← h2, ← h3, ← Ideal.map_sup, coordRight_sup_fiber]
  have hinf : polyGraphIdeal f ⊓ polyFiberIdeal k n m = polyGraphIdeal f * polyFiberIdeal k n m := by
    rw [← h1, ← h2, ← Ideal.map_mul]
    have hmap_inf : (coordRightIdeal k n m).map e.toRingHom ⊓
        (polyFiberIdeal k n m).map e.toRingHom =
        (coordRightIdeal k n m ⊓ polyFiberIdeal k n m).map e.toRingHom := by
      ext x
      simp only [Ideal.mem_inf, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      constructor
      · rintro ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩
        have hy : y₁ = y₂ := e.injective (h₁.trans h₂.symm)
        subst hy
        exact ⟨y₁, ⟨hy₁, hy₂⟩, h₁⟩
      · rintro ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
        exact ⟨⟨y, hy₁, rfl⟩, ⟨y, hy₂, rfl⟩⟩
    rw [hmap_inf, coordRight_inf_fiber]
  have hP_le : polyGraphIdeal f ≤ polyOriginIdeal k n m := hsup ▸ le_sup_left
  have hK_le : polyFiberIdeal k n m ≤ polyOriginIdeal k n m := hsup ▸ le_sup_right
  refine ⟨hprime, hmax, hP_le, hK_le, hsup, hinf, ?_⟩
  dsimp only
  constructor
  · rw [← Ideal.map_sup, hsup, IsLocalization.AtPrime.map_eq_maximalIdeal]
  · rw [← IsLocalization.map_inf (polyOriginIdeal k n m).primeCompl, hinf, Ideal.map_mul]

/-! ## Section 7: Positive Cycle Degree Along Successive Cartier Cuts -/

lemma cartier_cut_step {m : ℕ} (C : AmpleCutData m) (k : Fin m) :
    C.ampleDeg k.succ (C.distComp k.succ) ≤ C.ampleDeg k.castSucc (C.distComp k.castSucc) ∧
    (C.ampleDeg k.castSucc (C.distComp k.castSucc) = C.ampleDeg k.succ (C.distComp k.succ) ↔
      C.cutCycle k = Finsupp.single (C.distComp k.succ) 1) := by
  let w := C.distComp k.succ
  have hw_pos : 1 ≤ C.cutCycle k w := C.distComp_mem k
  have hw_supp : w ∈ (C.cutCycle k).support :=
    Finsupp.mem_support_iff.mpr (by omega)
  have hsum : C.ampleDeg k.castSucc (C.distComp k.castSucc) =
      C.cutCycle k w * C.ampleDeg k.succ w +
        ∑ U ∈ (C.cutCycle k).support.erase w, C.cutCycle k U * C.ampleDeg k.succ U := by
    rw [C.cut_deg_eq k, Finsupp.sum]
    exact (Finset.add_sum_erase _ _ hw_supp).symm
  have hdeg_pos : 0 < C.ampleDeg k.succ w := C.ampleDeg_pos k.succ w
  have hmul_ge : C.ampleDeg k.succ w ≤ C.cutCycle k w * C.ampleDeg k.succ w :=
    Nat.le_mul_of_pos_left _ hw_pos
  have hle : C.ampleDeg k.succ w ≤ C.ampleDeg k.castSucc (C.distComp k.castSucc) := by
    rw [hsum]
    omega
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    have heq' : C.cutCycle k w * C.ampleDeg k.succ w +
        ∑ U ∈ (C.cutCycle k).support.erase w, C.cutCycle k U * C.ampleDeg k.succ U =
        C.ampleDeg k.succ w := hsum.symm.trans heq
    have hrest0 : ∑ U ∈ (C.cutCycle k).support.erase w, C.cutCycle k U * C.ampleDeg k.succ U = 0 := by
      omega
    have hmul_eq : C.cutCycle k w * C.ampleDeg k.succ w = C.ampleDeg k.succ w := by
      omega
    have hcw1 : C.cutCycle k w = 1 := by
      have : C.cutCycle k w * C.ampleDeg k.succ w = 1 * C.ampleDeg k.succ w := by
        simpa using hmul_eq
      exact Nat.eq_of_mul_eq_mul_right hdeg_pos this
    ext U
    by_cases hUw : U = w
    · subst hUw
      simp [w, hcw1]
    · rw [Finsupp.single_eq_of_ne hUw]
      by_contra hne
      have hU_supp : U ∈ (C.cutCycle k).support.erase w :=
        Finset.mem_erase.mpr ⟨hUw, Finsupp.mem_support_iff.mpr hne⟩
      have hterm0 : C.cutCycle k U * C.ampleDeg k.succ U = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest0) U hU_supp
      have hU_deg : 0 < C.ampleDeg k.succ U := C.ampleDeg_pos k.succ U
      rcases Nat.mul_eq_zero.mp hterm0 with h0 | h0
      · exact hne h0
      · omega
  · intro hsingle
    rw [C.cut_deg_eq k, hsingle, Finsupp.sum_single_index (by simp), one_mul]

lemma successive_cartier_cut_degree_iff (m : ℕ) (C : AmpleCutData m) :
    C.ampleDeg (Fin.last m) (C.distComp (Fin.last m)) ≤ C.ampleDeg 0 (C.distComp 0) ∧
    (C.ampleDeg 0 (C.distComp 0) = C.ampleDeg (Fin.last m) (C.distComp (Fin.last m)) ↔
      ∀ k : Fin m, C.cutCycle k = Finsupp.single (C.distComp k.succ) 1) := by
  have hprefix : ∀ (r : ℕ) (hr : r ≤ m),
      C.ampleDeg ⟨r, by omega⟩ (C.distComp ⟨r, by omega⟩) ≤ C.ampleDeg 0 (C.distComp 0) ∧
      (C.ampleDeg 0 (C.distComp 0) = C.ampleDeg ⟨r, by omega⟩ (C.distComp ⟨r, by omega⟩) ↔
        ∀ (k : Fin m), k.1 < r → C.cutCycle k = Finsupp.single (C.distComp k.succ) 1) := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨le_rfl, ?_⟩
      constructor
      · intro _ k hk; omega
      · intro _; rfl
    | succ r ih =>
      intro hr
      obtain ⟨hle_prev, hiff_prev⟩ := ih (by omega)
      let k₀ : Fin m := ⟨r, by omega⟩
      obtain ⟨hle_step, hiff_step⟩ := cartier_cut_step C k₀
      have hle : C.ampleDeg ⟨r + 1, by omega⟩ (C.distComp ⟨r + 1, by omega⟩) ≤
          C.ampleDeg 0 (C.distComp 0) :=
        hle_step.trans hle_prev
      refine ⟨hle, ?_⟩
      constructor
      · intro heq k hk
        have hstep_le : C.ampleDeg k₀.succ (C.distComp k₀.succ) ≤
            C.ampleDeg k₀.castSucc (C.distComp k₀.castSucc) := hle_step
        have hprev_le : C.ampleDeg k₀.castSucc (C.distComp k₀.castSucc) ≤
            C.ampleDeg 0 (C.distComp 0) := hle_prev
        have heq0 : C.ampleDeg 0 (C.distComp 0) =
            C.ampleDeg k₀.succ (C.distComp k₀.succ) := heq
        have hstep_eq : C.ampleDeg k₀.castSucc (C.distComp k₀.castSucc) =
            C.ampleDeg k₀.succ (C.distComp k₀.succ) := by omega
        have hprev_eq : C.ampleDeg 0 (C.distComp 0) =
            C.ampleDeg ⟨r, by omega⟩ (C.distComp ⟨r, by omega⟩) := by
          exact (show C.ampleDeg 0 (C.distComp 0) =
            C.ampleDeg k₀.castSucc (C.distComp k₀.castSucc) by omega)
        by_cases hkr : k.1 < r
        · exact hiff_prev.mp hprev_eq k hkr
        · have hkeq : k = k₀ := Fin.ext (by simp only [k₀]; omega)
          subst hkeq
          exact hiff_step.mp hstep_eq
      · intro hall
        have hprev_eq : C.ampleDeg 0 (C.distComp 0) =
            C.ampleDeg ⟨r, by omega⟩ (C.distComp ⟨r, by omega⟩) :=
          hiff_prev.mpr fun k hk => hall k (by omega)
        have hstep_eq : C.ampleDeg k₀.castSucc (C.distComp k₀.castSucc) =
            C.ampleDeg k₀.succ (C.distComp k₀.succ) :=
          hiff_step.mpr (hall k₀ (by simp [k₀]))
        exact hprev_eq.trans hstep_eq
  obtain ⟨hle, hiff⟩ := hprefix m le_rfl
  refine ⟨hle, ?_⟩
  constructor
  · intro heq k
    exact hiff.mp heq k k.2
  · intro hall
    exact hiff.mpr fun k _ => hall k

/-! ## Section 8: Scheme-Theoretic Complete-Intersection Criterion and Test Cases -/

lemma smul_verticalCotangent_mk {B : Type*} [CommRing B] [IsLocalRing B] (K : Ideal B)
    (r : B) (x : VerticalCotangent B K) :
    (IsLocalRing.residue B r • x).1 = Ideal.Quotient.mk (verticalQuotIdeal B K) r * x.1 := by
  rfl

lemma span_verticalJet_eq_top_iff {B : Type} [CommRing B] [IsLocalRing B]
    (K : Ideal B) (hK : K ≤ IsLocalRing.maximalIdeal B)
    {m : ℕ} (g : Fin m → B) (hg : ∀ i : Fin m, g i ∈ IsLocalRing.maximalIdeal B) :
    Submodule.span (IsLocalRing.ResidueField B)
        (Set.range fun i : Fin m => verticalJet B K (g i) (hg i)) = ⊤ ↔
      Ideal.span (Set.range g) ⊔ K ⊔ IsLocalRing.maximalIdeal B ^ 2 =
        IsLocalRing.maximalIdeal B := by
  set 𝔪 := IsLocalRing.maximalIdeal B
  set Q := verticalQuotIdeal B K
  have hmem_span : ∀ (x : VerticalCotangent B K),
      x ∈ Submodule.span (IsLocalRing.ResidueField B)
        (Set.range fun i : Fin m => verticalJet B K (g i) (hg i)) ↔
      ∃ j ∈ Ideal.span (Set.range g), Ideal.Quotient.mk Q j = x.1 := by
    intro x
    constructor
    · intro hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        exact ⟨g i, Ideal.subset_span ⟨i, rfl⟩, rfl⟩
      · exact ⟨0, Ideal.zero_mem _, map_zero _⟩
      · rintro y₁ y₂ _ _ ⟨j₁, hj₁, h1⟩ ⟨j₂, hj₂, h2⟩
        exact ⟨j₁ + j₂, Ideal.add_mem _ hj₁ hj₂, by rw [map_add, h1, h2]; rfl⟩
      · rintro c y _ ⟨j, hj, hy⟩
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        refine ⟨r * j, Ideal.mul_mem_left _ r hj, ?_⟩
        change Ideal.Quotient.mk Q (r * j) = (IsLocalRing.residue B r • y).1
        rw [smul_verticalCotangent_mk, map_mul, hy]
    · rintro ⟨j, hj, hjx⟩
      have hgen : ∀ a ∈ Ideal.span (Set.range g), ∀ (ha : a ∈ 𝔪),
          verticalJet B K a ha ∈ Submodule.span (IsLocalRing.ResidueField B)
            (Set.range fun i : Fin m => verticalJet B K (g i) (hg i)) := by
        intro a ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · rintro _ ⟨i, rfl⟩ _
          exact Submodule.subset_span ⟨i, rfl⟩
        · intro _
          have : verticalJet B K 0 (Ideal.zero_mem 𝔪) = 0 := Subtype.ext (map_zero _)
          rw [this]
          exact Submodule.zero_mem _
        · intro a₁ a₂ ha₁ ha₂ ih₁ ih₂ hadd
          have h1 : a₁ ∈ 𝔪 := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg i) ha₁
          have h2 : a₂ ∈ 𝔪 := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg i) ha₂
          have heq : verticalJet B K (a₁ + a₂) hadd =
              verticalJet B K a₁ h1 + verticalJet B K a₂ h2 :=
            Subtype.ext (map_add _ a₁ a₂)
          rw [heq]
          exact Submodule.add_mem _ (ih₁ h1) (ih₂ h2)
        · intro r a₁ ha₁ ih₁ hmul
          have h1 : a₁ ∈ 𝔪 := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg i) ha₁
          have heq : verticalJet B K (r • a₁) hmul =
              IsLocalRing.residue B r • verticalJet B K a₁ h1 := by
            apply Subtype.ext
            rw [smul_verticalCotangent_mk]
            change Ideal.Quotient.mk Q (r * a₁) = Ideal.Quotient.mk Q r * Ideal.Quotient.mk Q a₁
            exact map_mul _ r a₁
          rw [heq]
          exact Submodule.smul_mem _ _ (ih₁ h1)
      have hj_m : j ∈ 𝔪 := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hg i) hj
      have hx_eq : x = verticalJet B K j hj_m := Subtype.ext hjx.symm
      rw [hx_eq]
      exact hgen j hj hj_m
  constructor
  · intro htop
    apply le_antisymm
    · refine sup_le (sup_le ?_ hK) (by rw [sq]; exact Ideal.mul_le_left)
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hg i
    · intro a ha
      have hx : verticalJet B K a ha ∈ Submodule.span (IsLocalRing.ResidueField B)
          (Set.range fun i : Fin m => verticalJet B K (g i) (hg i)) := by
        rw [htop]; trivial
      obtain ⟨j, hj, hja⟩ := (hmem_span _).mp hx
      have hdiff : a - j ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
        exact hja.symm
      have ha_eq : a = j + (a - j) := by ring
      rw [ha_eq, sup_assoc]
      exact Submodule.add_mem_sup hj hdiff
  · intro hsup
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha, hax⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp x.2
    rw [← hsup, sup_assoc] at ha
    rcases Submodule.mem_sup.mp ha with ⟨j, hj, q, hq, rfl⟩
    rw [hmem_span]
    refine ⟨j, hj, ?_⟩
    rw [← hax, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (show q ∈ Q from hq), add_zero]

lemma scheme_complete_intersection_iff
    (R : Type) [CommRing R] [IsNoetherianRing R]
    (P M K : Ideal R) [P.IsPrime] [M.IsMaximal] (m : ℕ)
    (hPM : P ≤ M) (hKM : K ≤ M)
    (hsup : P.map (algebraMap R (Localization.AtPrime M)) ⊔
        K.map (algebraMap R (Localization.AtPrime M)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime M))
    (hinf : P.map (algebraMap R (Localization.AtPrime M)) ⊓
        K.map (algebraMap R (Localization.AtPrime M)) =
      P.map (algebraMap R (Localization.AtPrime M)) *
        K.map (algebraMap R (Localization.AtPrime M)))
    (hfd : FiniteDimensional (IsLocalRing.ResidueField (Localization.AtPrime M))
      (VerticalCotangent (Localization.AtPrime M)
        (K.map (algebraMap R (Localization.AtPrime M)))))
    (hdim : Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime M))
      (VerticalCotangent (Localization.AtPrime M)
        (K.map (algebraMap R (Localization.AtPrime M)))) = m)
    (g : Fin m → R) (hg : ∀ i : Fin m, g i ∈ P) (C : AmpleCutData m)
    (hunmix : (∀ k : Fin m, C.cutCycle k = Finsupp.single (C.distComp k.succ) 1) →
      (Ideal.span (Set.range g)).IsPrimary ∧ (Ideal.span (Set.range g)).radical = P) :
    let B := Localization.AtPrime M
    let φ := algebraMap R B
    (Ideal.span (Set.range g) = P ∧
        ∀ k : Fin m, C.cutCycle k = Finsupp.single (C.distComp k.succ) 1) ↔
      ((∀ S : Finset (Fin m),
          S.card ≤ Module.finrank (IsLocalRing.ResidueField B)
            (Submodule.span (IsLocalRing.ResidueField B)
              ((fun i : Fin m => verticalJet B (K.map φ) (φ (g i))
                (IsLocalization.AtPrime.map_eq_maximalIdeal M B ▸
                  Ideal.mem_map_of_mem φ (hPM (hg i)))) '' (S : Set (Fin m))))) ∧
        C.ampleDeg 0 (C.distComp 0) = C.ampleDeg (Fin.last m) (C.distComp (Fin.last m))) := by
  have : FiniteDimensional (IsLocalRing.ResidueField (Localization.AtPrime M))
    (VerticalCotangent (Localization.AtPrime M)
      (K.map (algebraMap R (Localization.AtPrime M)))) := hfd
  set B := Localization.AtPrime M
  set φ := algebraMap R B
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing M.primeCompl B inferInstance
  set κ := IsLocalRing.ResidueField B
  let hgB : ∀ i : Fin m, φ (g i) ∈ IsLocalRing.maximalIdeal B := fun i =>
    IsLocalization.AtPrime.map_eq_maximalIdeal M B ▸ Ideal.mem_map_of_mem φ (hPM (hg i))
  let jet : Fin m → VerticalCotangent B (K.map φ) := fun i =>
    verticalJet B (K.map φ) (φ (g i)) (hgB i)
  have hP_loc : P.map φ ≤ IsLocalRing.maximalIdeal B := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M B]
    exact Ideal.map_mono hPM
  have hK_loc : K.map φ ≤ IsLocalRing.maximalIdeal B := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M B]
    exact Ideal.map_mono hKM
  have hJ_le_P : Ideal.span (Set.range g) ≤ P := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hg i
  have hJ_map : (Ideal.span (Set.range g)).map φ = Ideal.span (Set.range (fun i => φ (g i))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  constructor
  · rintro ⟨hJP, hcuts⟩
    refine ⟨?_, (successive_cartier_cut_degree_iff m C).2.mpr hcuts⟩
    have hjet_eq : Ideal.span (Set.range (fun i => φ (g i))) ⊔ K.map φ ⊔
        IsLocalRing.maximalIdeal B ^ 2 = IsLocalRing.maximalIdeal B := by
      rw [← hJ_map, hJP]
      exact (local_transverse_jet_nakayama (P.map φ) (K.map φ) (P.map φ)
        hP_loc hK_loc hsup hinf le_rfl).mp rfl
    have htop : Submodule.span κ (Set.range jet) = ⊤ :=
      (span_verticalJet_eq_top_iff (K.map φ) hK_loc (fun i => φ (g i)) hgB).mpr hjet_eq
    have hind : LinearIndependent κ jet := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      rw [Set.finrank, htop, finrank_top, Fintype.card_fin, hdim]
    intro S
    have hS_ind : LinearIndependent κ (fun i : S => jet i.1) :=
      hind.comp Subtype.val Subtype.val_injective
    have hS_range : Set.range (fun i : S => jet i.1) = jet '' (S : Set (Fin m)) := by
      ext x; simp
    have hcard : S.card = Module.finrank κ ↥(Submodule.span κ (jet '' (S : Set (Fin m)))) := by
      rw [← hS_range, finrank_span_eq_card hS_ind, Fintype.card_coe]
    exact le_of_eq hcard
  · rintro ⟨hrank, hdeg⟩
    have hcuts : ∀ k : Fin m, C.cutCycle k = Finsupp.single (C.distComp k.succ) 1 :=
      (successive_cartier_cut_degree_iff m C).2.mp hdeg
    obtain ⟨hprim, hrad⟩ := hunmix hcuts
    have hdimB : Module.finrank κ (VerticalCotangent B (K.map φ)) = m := hdim
    have hspan_ge : m ≤ Module.finrank κ ↥(Submodule.span κ (Set.range jet)) := by
      have h := hrank Finset.univ
      rw [Finset.coe_univ, Set.image_univ, Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hspan_le : Module.finrank κ ↥(Submodule.span κ (Set.range jet)) ≤
        Module.finrank κ (VerticalCotangent B (K.map φ)) :=
      Submodule.finrank_le _
    have htop : Submodule.span κ (Set.range jet) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega)
    have hjet_eq : Ideal.span (Set.range (fun i => φ (g i))) ⊔ K.map φ ⊔
        IsLocalRing.maximalIdeal B ^ 2 = IsLocalRing.maximalIdeal B :=
      (span_verticalJet_eq_top_iff (K.map φ) hK_loc (fun i => φ (g i)) hgB).mp htop
    have hloc_eq : (Ideal.span (Set.range g)).map φ = P.map φ := by
      rw [hJ_map]
      exact (local_transverse_jet_nakayama (P.map φ) (K.map φ)
        (Ideal.span (Set.range (fun i => φ (g i))))
        hP_loc hK_loc hsup hinf (hJ_map ▸ Ideal.map_mono hJ_le_P)).mpr hjet_eq
    have hJP : Ideal.span (Set.range g) = P :=
      (primary_eq_prime_of_loc_eq P M (Ideal.span (Set.range g)) hPM hJ_le_P hprim hrad).mpr hloc_eq
    exact ⟨hJP, hcuts⟩

lemma concrete_part2_examples (k : Type) [Field k] :
    let R := MvPolynomial (Fin 1 ⊕ Fin 1) k
    let P := polyGraphIdeal (fun _ : Fin 1 => MvPolynomial.X (0 : Fin 1) : Fin 1 → MvPolynomial (Fin 1) k)
    let K := polyFiberIdeal k 1 1
    let M := polyOriginIdeal k 1 1
    let B := Localization.AtPrime M
    let φ := algebraMap R B
    let gDiag : R := MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0)
    let gFat : R := gDiag ^ 2
    let gExtra : R := gDiag * (MvPolynomial.X (Sum.inl 0) - 1)
    Ideal.span ({gDiag} : Set R) = P ∧
    gFat ∈ P ∧ Ideal.span ({gFat} : Set R) ≠ P ∧
    verticalJet B (K.map φ) (φ gFat)
      (by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M B]
        exact Ideal.mem_map_of_mem φ
          (Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨Sum.inr 0, rfl⟩)
            (Ideal.subset_span ⟨Sum.inl 0, rfl⟩)))) = 0 ∧
    gExtra ∈ P ∧ Ideal.span ({gExtra} : Set R) ≠ P ∧
    (Ideal.span ({gExtra} : Set R)).map φ = P.map φ := by
  intro R P K M B φ gDiag gFat gExtra
  have hP_eq : Ideal.span ({gDiag} : Set R) = P := by
    simp only [P, polyGraphIdeal, gDiag]
    congr 1
    ext x
    simp [Fin.exists_fin_one, eq_comm]
  have hgDiag_ne : gDiag ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (Sum.elim (fun _ => (0 : k)) (fun _ => (1 : k)))) h0
    simp [gDiag] at h1
  have hgDiag_mem : gDiag ∈ P := by
    rw [← hP_eq]
    exact Ideal.subset_span rfl
  have hgFat_mem : gFat ∈ P := by
    rw [show gFat = gDiag * gDiag by ring]
    exact Ideal.mul_mem_left P gDiag hgDiag_mem
  have hgFat_ne : Ideal.span ({gFat} : Set R) ≠ P := by
    intro heq
    have hmem : gDiag ∈ Ideal.span ({gFat} : Set R) := heq ▸ hgDiag_mem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have h1 : gDiag * (1 - gDiag * q) = 0 := by
      have : gDiag = gDiag * (gDiag * q) := by simpa [gFat, sq, mul_assoc] using hq
      linear_combination this
    have h2 : 1 - gDiag * q = 0 := (mul_eq_zero.mp h1).resolve_left hgDiag_ne
    have h3 := congrArg (MvPolynomial.eval (fun _ => (0 : k))) h2
    simp [gDiag] at h3
  have hjet_fat : verticalJet B (K.map φ) (φ gFat)
      (by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M B]
        exact Ideal.mem_map_of_mem φ
          (Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨Sum.inr 0, rfl⟩)
            (Ideal.subset_span ⟨Sum.inl 0, rfl⟩)))) = 0 := by
    apply Subtype.ext
    change Ideal.Quotient.mk (verticalQuotIdeal B (K.map φ)) (φ gFat) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    refine Ideal.mem_sup_right ?_
    have hdgM : φ gDiag ∈ IsLocalRing.maximalIdeal B := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M B]
      exact Ideal.mem_map_of_mem φ
        (sub_mem (Ideal.subset_span ⟨Sum.inr 0, rfl⟩) (Ideal.subset_span ⟨Sum.inl 0, rfl⟩))
    rw [sq, show φ gFat = φ gDiag * φ gDiag by simp [gFat, sq]]
    exact Ideal.mul_mem_mul hdgM hdgM
  have hgExtra_mem : gExtra ∈ P := Ideal.mul_mem_right _ P hgDiag_mem
  have hgExtra_ne : Ideal.span ({gExtra} : Set R) ≠ P := by
    intro heq
    have hmem : gDiag ∈ Ideal.span ({gExtra} : Set R) := heq ▸ hgDiag_mem
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    have h1 : gDiag * (1 - (MvPolynomial.X (Sum.inl 0) - 1) * q) = 0 := by
      have : gDiag = gDiag * ((MvPolynomial.X (Sum.inl 0) - 1) * q) := by
        simpa [gExtra, mul_assoc] using hq
      linear_combination this
    have h2 : 1 - (MvPolynomial.X (Sum.inl 0) - 1) * q = 0 :=
      (mul_eq_zero.mp h1).resolve_left hgDiag_ne
    have h3 := congrArg (MvPolynomial.eval (fun _ => (1 : k))) h2
    simp at h3
  have hgExtra_loc : (Ideal.span ({gExtra} : Set R)).map φ = P.map φ := by
    rw [← hP_eq, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    have hu_not_M : (MvPolynomial.X (Sum.inl 0) - 1 : R) ∉ M := by
      intro hmem
      have h0 : MvPolynomial.constantCoeff (MvPolynomial.X (Sum.inl 0) - 1 : R) = 0 := by
        have hle : M ≤ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin 1 ⊕ Fin 1)) := by
          rw [show M = polyOriginIdeal k 1 1 from rfl, polyOriginIdeal, Ideal.span_le]
          rintro _ ⟨a, rfl⟩
          simp [RingHom.mem_ker]
        exact hle hmem
      simp at h0
    have hunit : IsUnit (φ (MvPolynomial.X (Sum.inl 0) - 1)) :=
      IsLocalization.map_units B (⟨MvPolynomial.X (Sum.inl 0) - 1, hu_not_M⟩ : M.primeCompl)
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      change φ (gDiag * (MvPolynomial.X (Sum.inl 0) - 1)) ∈ Ideal.span {φ gDiag}
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_singleton_le_iff_mem]
      rcases hunit with ⟨u, hu⟩
      have hmul : φ gDiag = (u⁻¹ : Bˣ) * φ gExtra := by
        change φ gDiag = (u⁻¹ : Bˣ) * φ (gDiag * (MvPolynomial.X (Sum.inl 0) - 1))
        rw [map_mul, ← hu]
        calc φ gDiag = ((u⁻¹ : Bˣ) * (u : Bˣ)) * φ gDiag := by simp
          _ = (u⁻¹ : Bˣ) * (φ gDiag * (u : Bˣ)) := by ring
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact ⟨hP_eq, hgFat_mem, hgFat_ne, hjet_fat, hgExtra_mem, hgExtra_ne, hgExtra_loc⟩

end Proof_mo_330759

theorem OMA.solution : type_of% @OMA.S_mo_330759.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Kunneth trace formula, projection formula, and diagonal Euler characteristic
    intro n m X Y f Z W
    exact ⟨Proof_mo_330759.kunnethPair_graph_eq_diag_pushforward X Y f Z,
      Proof_mo_330759.kunnethPair_diag_eq_supertrace Y W,
      Proof_mo_330759.kunnethPair_diag_self_eq_euler Y⟩
  · -- (2) Positive-degree fiber multisection lift via closed points and Zariski's lemma
    intro K A _ _ _ _ _
    exact Proof_mo_330759.exists_closed_point_finite_residue K A
  · -- (3) Image-only nefness criterion for every proper pushforward and positive-degree lift law
    intro n m X Y f EffX EffImg hpush hlift
    exact Proof_mo_330759.graph_nef_iff_image_trace X Y f EffX EffImg hpush hlift
  · -- (3b) Image-only invariance between any two morphisms with the same image cone
    intro n₁ n₂ m X₁ X₂ Y f₁ f₂ Eff₁ Eff₂ EffImg hp₁ hl₁ hp₂ hl₂
    exact (Proof_mo_330759.graph_nef_iff_image_trace X₁ Y f₁ Eff₁ EffImg hp₁ hl₁).1.trans
      (Proof_mo_330759.graph_nef_iff_image_trace X₂ Y f₂ Eff₂ EffImg hp₂ hl₂).1.symm
  · -- (4) Concrete nefness test cases: point target, constant maps, and curves of genus g
    refine ⟨Proof_mo_330759.pointSpace_diag_self, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [Proof_mo_330759.supertrace_smul,
        ← Proof_mo_330759.kunnethPair_diag_eq_supertrace,
        Proof_mo_330759.pointSpace_diag_self, mul_one]
      exact hc
    · intro n m X Y fundX fundY ptY hpair hconn
      exact Proof_mo_330759.constantMorphism_fiber_properties X Y fundX fundY ptY hpair hconn
    · intro g
      have hself := Proof_mo_330759.curveSpace_diag_self g
      refine ⟨hself, ?_, ?_⟩
      · rw [hself]
        constructor
        · intro h
          have : (g : ℚ) ≤ 1 := by linarith
          exact Nat.cast_le.mp this
        · intro h
          have : (g : ℚ) ≤ 1 := by exact_mod_cast h
          linarith
      · rw [hself]
        constructor
        · intro h
          have hlt : (g : ℚ) < 1 := by linarith
          have hnat : g < 1 := by exact_mod_cast hlt
          omega
        · intro h
          subst h
          norm_num
    · intro a b
      have hst := Proof_mo_330759.p1CurveClass_supertrace a b
      refine ⟨hst, fun ha hb => by linarith, fun _ _ hpos => by linarith⟩
  · -- (5) Linear Rado's theorem by deletion
    intro k V _ _ _ _ m W
    exact Proof_mo_330759.linear_rado_iff m W
  · -- (6) Local transverse vertical-jet Nakayama test, primary ideal globalization, and
    --     smooth polynomial graph transversality
    refine ⟨?_, ?_, ?_⟩
    · intro B _ _ _ I K J hI hK hsum hinf hJI
      exact Proof_mo_330759.local_transverse_jet_nakayama I K J hI hK hsum hinf hJI
    · intro R _ P M J _ _ hPM hJP hprim hrad
      exact Proof_mo_330759.primary_eq_prime_of_loc_eq P M J hPM hJP hprim hrad
    · intro k _ n m f hf0
      exact Proof_mo_330759.polyGraph_transverse k n m f hf0
  · -- (7) Positive cycle degree along successive Cartier cuts
    intro m C
    exact Proof_mo_330759.successive_cartier_cut_degree_iff m C
  · -- (8) Scheme-theoretic complete-intersection-of-ample-divisors criterion and test cases
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro R _ _ P M K _ _ m hPM hKM B φ hsup hinf hfd hdim g hg C hunmix
      exact Proof_mo_330759.scheme_complete_intersection_iff R P M K m hPM hKM hsup hinf
        hfd hdim g hg C hunmix
    · intro k _ n
      have hbot : OMA.S_mo_330759.polyGraphIdeal
          (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) k) = ⊥ := by
        simp [OMA.S_mo_330759.polyGraphIdeal]
      refine ⟨hbot, ?_⟩
      rw [hbot]
      simp
    · intro k _
      exact Proof_mo_330759.concrete_part2_examples k
    · intro a b ha hb
      have ha' : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
      have hb' : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
      linarith
    · intro g hg D_sq hD_pos
      rw [Proof_mo_330759.curveSpace_diag_self g]
      have hg' : (1 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
      linarith
