import OMAStatements.S_mo_2100

/-!
# Proof of MathOverflow 2100: Coalgebraic characterisation of the hyperfinite II_1 factor

We establish all components of `OMA.S_mo_2100.main`:
1. Operator-space axioms for `hyperfiniteOpSpace`, `compatibleOpSpace`, and the doubling
   functor `double`, together with functoriality `doubleMap` and Smith's lemma for states.
2. Construction of the bounded left-multiplication operators `L_A` on `TracialHilbert`
   in the orthonormal tensor basis `basisMat`, proving `‖L_A‖ = ‖A‖`, `‖blockOp (M.map L)‖ = ‖amp M‖`,
   and `(hyperfiniteFactor : Set _) = closure finiteLeftMultipliers`.
3. Complete isometric isomorphism `Φ : hyperfiniteOpSpace ≃ compatibleOpSpace` with inverse `Ψ`
   constructed via strong-operator convergence of finite left multipliers, yielding the exact
   identification of the closed unit ball of `hyperfiniteFactor` with `closure unitBallFiniteLeftMultipliers`.
4. Verification that `hyperfiniteFactor` is a hyperfinite II_1 factor: faithful tracial state,
   trivial centre, and projections attaining every trace value `t ∈ [0, 1]`.
5. Finality of `(compatibleOpSpace, shiftCompat)` and transport across `(Φ, Ψ)` to obtain
   an invertible coalgebra map `δ : hyperfiniteOpSpace ≃ double hyperfiniteOpSpace` extending
   `firstQubitBlock` on finite left multipliers and making `(hyperfiniteOpSpace, δ)` final.
-/

namespace OMA.P_mo_2100

open OMA.S_mo_2100
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace NNReal ENNReal ComplexConjugate

noncomputable section

/-! ### Section 1: L^2-operator norm helpers on finite matrices -/

private lemma sum_sq_mulVec_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : n → ℂ) :
    ∑ i : m, ‖(A *ᵥ x) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ j : n, ‖x j‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x)
  have hsq : ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ x)‖ ^ 2 ≤
      (‖A‖ * ‖WithLp.toLp 2 x‖) ^ 2 := by
    gcongr
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  simpa using hsq

private lemma l2_opNorm_le_of_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → ℂ, ∑ i : m, ‖(A *ᵥ x) i‖ ^ 2 ≤ C ^ 2 * ∑ j : n, ‖x j‖ ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [Matrix.toLpLin_apply] using h x.ofLp
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

private lemma l2_opNorm_reindex_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (A : Matrix m₁ n₁ ℂ) :
    ‖Matrix.reindex e₁ e₂ A‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_sq _ (norm_nonneg A) fun x => ?_
  have hmv : ∀ i : m₂, (Matrix.reindex e₁ e₂ A *ᵥ x) i = (A *ᵥ (x ∘ e₂)) (e₁.symm i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    rw [← Equiv.sum_comp e₂]
    simp
  calc
    ∑ i : m₂, ‖(Matrix.reindex e₁ e₂ A *ᵥ x) i‖ ^ 2
        = ∑ i : m₂, ‖(A *ᵥ (x ∘ e₂)) (e₁.symm i)‖ ^ 2 := by simp_rw [hmv]
    _ = ∑ i : m₁, ‖(A *ᵥ (x ∘ e₂)) i‖ ^ 2 := Equiv.sum_comp e₁.symm (fun i => ‖(A *ᵥ (x ∘ e₂)) i‖ ^ 2)
    _ ≤ ‖A‖ ^ 2 * ∑ j : n₁, ‖(x ∘ e₂) j‖ ^ 2 := sum_sq_mulVec_le A (x ∘ e₂)
    _ = ‖A‖ ^ 2 * ∑ j : n₂, ‖x j‖ ^ 2 := by
          congr 1
          exact Equiv.sum_comp e₂ (fun j => ‖x j‖ ^ 2)

private lemma l2_opNorm_reindex {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (A : Matrix m₁ n₁ ℂ) :
    ‖Matrix.reindex e₁ e₂ A‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e₁ e₂ A) ?_
  have h := l2_opNorm_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A)
  simpa using h

private def kronId {m n ι : Type*} [DecidableEq ι] (A : Matrix m n ℂ) :
    Matrix (m × ι) (n × ι) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then A p.1 q.1 else 0

private lemma l2_opNorm_kronId_le {m n ι : Type*} [Fintype m] [Fintype n] [Fintype ι]
    [DecidableEq n] [DecidableEq ι] (A : Matrix m n ℂ) :
    ‖kronId (ι := ι) A‖ ≤ ‖A‖ := by
  refine l2_opNorm_le_of_sq _ (norm_nonneg A) fun x => ?_
  have hmv : ∀ (i : m) (a : ι),
      (kronId (ι := ι) A *ᵥ x) (i, a) = (A *ᵥ (fun j => x (j, a))) i := by
    intro i a
    simp only [Matrix.mulVec, dotProduct, kronId, Matrix.of_apply, Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  calc
    ∑ p : m × ι, ‖(kronId (ι := ι) A *ᵥ x) p‖ ^ 2
        = ∑ a : ι, ∑ i : m, ‖(A *ᵥ (fun j => x (j, a))) i‖ ^ 2 := by
            rw [Fintype.sum_prod_type_right]
            simp_rw [hmv]
    _ ≤ ∑ a : ι, (‖A‖ ^ 2 * ∑ j : n, ‖x (j, a)‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => sum_sq_mulVec_le A (fun j => x (j, a))
    _ = ‖A‖ ^ 2 * ∑ q : n × ι, ‖x q‖ ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type_right]

private lemma l2_opNorm_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (M : Matrix m m ℂ) (N : Matrix n n ℂ) :
    ‖Matrix.fromBlocks M (0 : Matrix m n ℂ) (0 : Matrix n m ℂ) N‖ = max ‖M‖ ‖N‖ := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine l2_opNorm_le_of_sq _ (le_max_of_le_left (norm_nonneg M)) fun x => ?_
    have hL : ∀ i : m,
        (Matrix.fromBlocks M 0 0 N *ᵥ x) (Sum.inl i) = (M *ᵥ (x ∘ Sum.inl)) i := by
      intro i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : ∀ j : n,
        (Matrix.fromBlocks M 0 0 N *ᵥ x) (Sum.inr j) = (N *ᵥ (x ∘ Sum.inr)) j := by
      intro j
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hMsq : ‖M‖ ^ 2 ≤ (max ‖M‖ ‖N‖) ^ 2 := by
      gcongr
      exact le_max_left _ _
    have hNsq : ‖N‖ ^ 2 ≤ (max ‖M‖ ‖N‖) ^ 2 := by
      gcongr
      exact le_max_right _ _
    calc
      ∑ p : m ⊕ n, ‖(Matrix.fromBlocks M 0 0 N *ᵥ x) p‖ ^ 2
          = (∑ i : m, ‖(M *ᵥ (x ∘ Sum.inl)) i‖ ^ 2) +
              (∑ j : n, ‖(N *ᵥ (x ∘ Sum.inr)) j‖ ^ 2) := by
            rw [Fintype.sum_sum_type]
            simp_rw [hL, hR]
      _ ≤ ‖M‖ ^ 2 * (∑ i : m, ‖x (Sum.inl i)‖ ^ 2) +
            ‖N‖ ^ 2 * (∑ j : n, ‖x (Sum.inr j)‖ ^ 2) :=
            add_le_add (sum_sq_mulVec_le M _) (sum_sq_mulVec_le N _)
      _ ≤ (max ‖M‖ ‖N‖) ^ 2 * (∑ i : m, ‖x (Sum.inl i)‖ ^ 2) +
            (max ‖M‖ ‖N‖) ^ 2 * (∑ j : n, ‖x (Sum.inr j)‖ ^ 2) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right hMsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            · exact mul_le_mul_of_nonneg_right hNsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (max ‖M‖ ‖N‖) ^ 2 * ∑ p : m ⊕ n, ‖x p‖ ^ 2 := by
            rw [← mul_add, Fintype.sum_sum_type]
  · refine l2_opNorm_le_of_sq M (norm_nonneg _) fun x => ?_
    let y : m ⊕ n → ℂ := Sum.elim x 0
    have hy := sum_sq_mulVec_le (Matrix.fromBlocks M (0 : Matrix m n ℂ) 0 N) y
    have hL : ∀ i : m, (Matrix.fromBlocks M 0 0 N *ᵥ y) (Sum.inl i) = (M *ᵥ x) i := by
      intro i
      simp [y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : ∀ j : n, (Matrix.fromBlocks M 0 0 N *ᵥ y) (Sum.inr j) = 0 := by
      intro j
      simp [y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hy
    simpa [y, hL, hR] using hy
  · refine l2_opNorm_le_of_sq N (norm_nonneg _) fun x => ?_
    let y : m ⊕ n → ℂ := Sum.elim 0 x
    have hy := sum_sq_mulVec_le (Matrix.fromBlocks M (0 : Matrix m n ℂ) 0 N) y
    have hL : ∀ i : m, (Matrix.fromBlocks M 0 0 N *ᵥ y) (Sum.inl i) = 0 := by
      intro i
      simp [y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : ∀ j : n, (Matrix.fromBlocks M 0 0 N *ᵥ y) (Sum.inr j) = (N *ᵥ x) j := by
      intro j
      simp [y, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hy
    simpa [y, hL, hR] using hy

private lemma l2_opNorm_entry_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := sum_sq_mulVec_le A (Pi.single j (1 : ℂ))
  have h1 : ‖A i j‖ ^ 2 ≤ ∑ i' : m, ‖(A *ᵥ Pi.single j (1 : ℂ)) i'‖ ^ 2 := by
    have hsingle : (A *ᵥ Pi.single j (1 : ℂ)) i = A i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hsingle]
    exact Finset.single_le_sum (f := fun i' => ‖(A *ᵥ Pi.single j (1 : ℂ)) i'‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ∑ k : n, ‖(Pi.single j (1 : ℂ) : n → ℂ) k‖ ^ 2 = 1 := by
    simp [Pi.single_apply, apply_ite norm]
  rw [h2, mul_one] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h)

private lemma l2_opNorm_singleBlock_le {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ j₀ : Fin k) (B : Matrix ι ι ℂ) :
    ‖(Matrix.of fun (p q : Fin k × ι) =>
      if p.1 = i₀ ∧ q.1 = j₀ then B p.2 q.2 else 0)‖ ≤ ‖B‖ := by
  refine l2_opNorm_le_of_sq _ (norm_nonneg B) fun x => ?_
  have hmv : ∀ (i : Fin k) (u : ι),
      ((Matrix.of fun (p q : Fin k × ι) =>
          if p.1 = i₀ ∧ q.1 = j₀ then B p.2 q.2 else 0) *ᵥ x) (i, u) =
        if i = i₀ then (B *ᵥ (fun v => x (j₀, v))) u else 0 := by
    intro i u
    by_cases hi : i = i₀
    · subst hi
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    · simp [Matrix.mulVec, dotProduct, hi]
  calc
    ∑ p : Fin k × ι, ‖((Matrix.of fun (p q : Fin k × ι) =>
        if p.1 = i₀ ∧ q.1 = j₀ then B p.2 q.2 else 0) *ᵥ x) p‖ ^ 2
        = ∑ i : Fin k, ∑ u : ι, ‖if i = i₀ then (B *ᵥ (fun v => x (j₀, v))) u else 0‖ ^ 2 := by
            rw [Fintype.sum_prod_type]
            simp_rw [hmv]
    _ = ∑ u : ι, ‖(B *ᵥ (fun v => x (j₀, v))) u‖ ^ 2 := by
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro i _ hi
            simp [hi]
          · intro h; exact (h (Finset.mem_univ _)).elim
    _ ≤ ‖B‖ ^ 2 * ∑ v : ι, ‖x (j₀, v)‖ ^ 2 := sum_sq_mulVec_le B _
    _ ≤ ‖B‖ ^ 2 * ∑ q : Fin k × ι, ‖x q‖ ^ 2 := by
          gcongr
          rw [Fintype.sum_prod_type]
          exact Finset.single_le_sum (f := fun j => ∑ v : ι, ‖x (j, v)‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)

private lemma l2_opNorm_rowVec_le {k : ℕ} (w : Fin k → ℂ) :
    ‖(Matrix.of fun (_ : Fin 1) (j : Fin k) => star (w j))‖ ≤ Real.sqrt (∑ j : Fin k, ‖w j‖ ^ 2) := by
  refine l2_opNorm_le_of_sq _ (Real.sqrt_nonneg _) fun x => ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  calc
    ‖∑ j : Fin k, star (w j) * x j‖ ^ 2
        ≤ (∑ j : Fin k, ‖w j‖ * ‖x j‖) ^ 2 := by
          have h1 : ‖∑ j : Fin k, star (w j) * x j‖ ≤ ∑ j : Fin k, ‖w j‖ * ‖x j‖ := by
            calc
              ‖∑ j : Fin k, star (w j) * x j‖ ≤ ∑ j : Fin k, ‖star (w j) * x j‖ :=
                norm_sum_le _ _
              _ = ∑ j : Fin k, ‖w j‖ * ‖x j‖ := by simp
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ j : Fin k, ‖w j‖ ^ 2) * (∑ j : Fin k, ‖x j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖w j‖) (fun j => ‖x j‖)

private lemma l2_opNorm_colVec_le {k : ℕ} (v : Fin k → ℂ) :
    ‖(Matrix.of fun (i : Fin k) (_ : Fin 1) => v i)‖ ≤ Real.sqrt (∑ i : Fin k, ‖v i‖ ^ 2) := by
  refine l2_opNorm_le_of_sq _ (Real.sqrt_nonneg _) fun x => ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
    dotProduct, Matrix.of_apply, norm_mul, mul_pow, ← Finset.sum_mul]
  exact le_rfl

private lemma l2_opNorm_perm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    ‖(Matrix.of fun (i : m) (j : n) => if e i = j then (1 : ℂ) else 0)‖ ≤ 1 := by
  refine l2_opNorm_le_of_sq _ zero_le_one fun x => ?_
  have hmv : ∀ i : m,
      ((Matrix.of fun (i : m) (j : n) => if e i = j then (1 : ℂ) else 0) *ᵥ x) i = x (e i) := by
    intro i
    simp [Matrix.mulVec, dotProduct]
  simp_rw [hmv, one_pow, one_mul]
  exact le_of_eq (Equiv.sum_comp e (fun j => ‖x j‖ ^ 2))

private lemma l2_opNorm_perm_symm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) :
    ‖(Matrix.of fun (i : n) (j : m) => if i = e j then (1 : ℂ) else 0)‖ ≤ 1 := by
  have h : (Matrix.of fun (i : n) (j : m) => if i = e j then (1 : ℂ) else 0) =
      (Matrix.of fun (i : n) (j : m) => if e.symm i = j then (1 : ℂ) else 0) := by
    ext i j
    simp [Equiv.symm_apply_eq]
  rw [h]
  exact l2_opNorm_perm_le e.symm

private lemma l2_opNorm_firstQubitBlock_le {n : ℕ} (B : Mat2 (n + 1)) (a b : Fin 2) :
    ‖firstQubitBlock B a b‖ ≤ ‖B‖ := by
  refine l2_opNorm_le_of_sq _ (norm_nonneg B) fun x => ?_
  let y : Word (n + 1) → ℂ := fun w => if w 0 = b then x (Fin.tail w) else 0
  have hy := sum_sq_mulVec_le B y
  have hmv : ∀ u : Word n,
      (B *ᵥ y) (Fin.cons a u) = (firstQubitBlock B a b *ᵥ x) u := by
    intro u
    simp only [Matrix.mulVec, dotProduct, y, firstQubitBlock, Matrix.of_apply]
    let e : Fin 2 × Word n ≃ Word (n + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, Fin.tail w)
        left_inv := fun ⟨c, v⟩ => by simp
        right_inv := fun w => Fin.cons_self_tail w }
    rw [← Equiv.sum_comp e]
    simp [e, Fintype.sum_prod_type]
  have hleft : ∑ u : Word n, ‖(firstQubitBlock B a b *ᵥ x) u‖ ^ 2 ≤
      ∑ w : Word (n + 1), ‖(B *ᵥ y) w‖ ^ 2 := by
    let e : Fin 2 × Word n ≃ Word (n + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, Fin.tail w)
        left_inv := fun ⟨c, v⟩ => by simp
        right_inv := fun w => Fin.cons_self_tail w }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have h0 : ∑ u : Word n, ‖(firstQubitBlock B a b *ᵥ x) u‖ ^ 2 =
        ∑ u : Word n, ‖(B *ᵥ y) (e (a, u))‖ ^ 2 := by
      simp_rw [e, Equiv.coe_fn_mk, hmv]
    rw [h0]
    exact Finset.single_le_sum (f := fun c => ∑ u : Word n, ‖(B *ᵥ y) (e (c, u))‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  have hright : ∑ w : Word (n + 1), ‖y w‖ ^ 2 = ∑ v : Word n, ‖x v‖ ^ 2 := by
    let e : Fin 2 × Word n ≃ Word (n + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, Fin.tail w)
        left_inv := fun ⟨c, v⟩ => by simp
        right_inv := fun w => Fin.cons_self_tail w }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, y, Fin.cons_zero, Fin.tail_cons, Fin.sum_univ_two]
    fin_cases b <;> simp
  rw [hright] at hy
  exact hleft.trans hy

/-- Raw amplification of a k x k matrix of 2^n x 2^n matrices. -/
private def ampMatRaw {k n : ℕ} (M : Matrix (Fin k) (Fin k) (Mat2 n)) :
    Matrix (Fin k × Word n) (Fin k × Word n) ℂ :=
  Matrix.of fun p q => M p.1 q.1 p.2 q.2

/-- Kraus isometry V_c : C^{k x Word n} -> C^{k x Word (n+1)} appending bit c. -/
private def krausSnoc (k n : ℕ) (c : Fin 2) :
    Matrix (Fin k × Word (n + 1)) (Fin k × Word n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = Fin.snoc q.2 c then 1 else 0

private lemma l2_opNorm_krausSnoc_le (k n : ℕ) (c : Fin 2) :
    ‖krausSnoc k n c‖ ≤ 1 := by
  refine l2_opNorm_le_of_sq _ zero_le_one fun x => ?_
  have hmv : ∀ (i : Fin k) (w : Word (n + 1)),
      (krausSnoc k n c *ᵥ x) (i, w) =
        if w (Fin.last n) = c then x (i, Fin.init w) else 0 := by
    intro i w
    simp only [Matrix.mulVec, dotProduct, krausSnoc, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hc : w (Fin.last n) = c
    · simp only [hc, ↓reduceIte]
      have hiff : ∀ (j : Fin k) (u : Word n),
          (i = j ∧ w = Fin.snoc u c) ↔ (j = i ∧ u = Fin.init w) := by
        intro j u
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, by simp⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          rw [← hc]
          exact (Fin.snoc_init_self w).symm
      calc
        ∑ j : Fin k, ∑ u : Word n, (if i = j ∧ w = Fin.snoc u c then (1 : ℂ) else 0) * x (j, u)
            = ∑ j : Fin k, ∑ u : Word n,
                (if j = i ∧ u = Fin.init w then (1 : ℂ) else 0) * x (j, u) := by
              congr 1 with j
              congr 1 with u
              simp [hiff j u]
        _ = x (i, Fin.init w) := by
              simp [ite_and]
    · simp only [hc, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u _ => ?_
      have hne : w ≠ Fin.snoc u c := by
        intro h
        exact hc (by simp [h])
      simp [hne]
  let e : Word n × Fin 2 ≃ Word (n + 1) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last n))
      left_inv := fun ⟨u, b⟩ => by simp
      right_inv := fun w => Fin.snoc_init_self w }
  rw [one_pow, one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine le_of_eq ?_
  congr 1 with i
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  simp only [e, Equiv.coe_fn_mk, hmv, Fin.snoc_last, Fin.init_snoc, Fin.sum_univ_two]
  fin_cases c <;> simp

private lemma ampMatRaw_partialTrace_eq {k n : ℕ}
    (M : Matrix (Fin k) (Fin k) (Mat2 (n + 1))) :
    ampMatRaw (M.map partialTrace) =
      ((2 : ℂ)⁻¹) • ((krausSnoc k n 0)ᴴ * ampMatRaw M * krausSnoc k n 0 +
        (krausSnoc k n 1)ᴴ * ampMatRaw M * krausSnoc k n 1) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  have hterm : ∀ c : Fin 2,
      ((krausSnoc k n c)ᴴ * ampMatRaw M * krausSnoc k n c) (i, u) (j, v) =
        M i j (Fin.snoc u c) (Fin.snoc v c) := by
    intro c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krausSnoc, ampMatRaw,
      Matrix.of_apply, Fintype.sum_prod_type]
    have hinner : ∀ (a : Fin k) (b : Word (n + 1)),
        (∑ x : Fin k, ∑ y : Word (n + 1),
            star (if x = i ∧ y = Fin.snoc u c then (1 : ℂ) else 0) * M x a y b) =
          M i a (Fin.snoc u c) b := by
      intro a b
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (Fin.snoc u c)]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single (Fin.snoc v c)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha; simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hterm]
  simp only [ampMatRaw, Matrix.of_apply, Matrix.map_apply, partialTrace, Fin.sum_univ_two]

private lemma l2_opNorm_partialTrace_amp_le {k n : ℕ}
    (M : Matrix (Fin k) (Fin k) (Mat2 (n + 1))) :
    ‖ampMatRaw (M.map partialTrace)‖ ≤ ‖ampMatRaw M‖ := by
  rw [ampMatRaw_partialTrace_eq, norm_smul]
  have hhalf : ‖((2 : ℂ)⁻¹)‖ = (2 : ℝ)⁻¹ := by norm_num
  rw [hhalf]
  have hterm : ∀ c : Fin 2, ‖(krausSnoc k n c)ᴴ * ampMatRaw M * krausSnoc k n c‖ ≤ ‖ampMatRaw M‖ := by
    intro c
    have hV : ‖krausSnoc k n c‖ ≤ 1 := l2_opNorm_krausSnoc_le k n c
    have hVh : ‖(krausSnoc k n c)ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact hV
    calc
      ‖(krausSnoc k n c)ᴴ * ampMatRaw M * krausSnoc k n c‖
          ≤ ‖(krausSnoc k n c)ᴴ * ampMatRaw M‖ * ‖krausSnoc k n c‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(krausSnoc k n c)ᴴ‖ * ‖ampMatRaw M‖) * ‖krausSnoc k n c‖ := by
            gcongr
            exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖ampMatRaw M‖) * 1 := by gcongr
      _ = ‖ampMatRaw M‖ := by ring
  calc
    (2 : ℝ)⁻¹ * ‖(krausSnoc k n 0)ᴴ * ampMatRaw M * krausSnoc k n 0 +
        (krausSnoc k n 1)ᴴ * ampMatRaw M * krausSnoc k n 1‖
        ≤ (2 : ℝ)⁻¹ * (‖(krausSnoc k n 0)ᴴ * ampMatRaw M * krausSnoc k n 0‖ +
            ‖(krausSnoc k n 1)ᴴ * ampMatRaw M * krausSnoc k n 1‖) := by
          gcongr
          exact norm_add_le _ _
    _ ≤ (2 : ℝ)⁻¹ * (‖ampMatRaw M‖ + ‖ampMatRaw M‖) := by
          gcongr
          · exact hterm 0
          · exact hterm 1
    _ = ‖ampMatRaw M‖ := by ring

private lemma ampMat_mono {k : ℕ} (M : Matrix (Fin k) (Fin k) compatibleSubmodule) :
    Monotone (fun n : ℕ => ‖ampMat M n‖) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have hEq : ampMat M n = ampMatRaw ((M.map fun x => x.val (n + 1)).map partialTrace) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    have hcompat := (M i j).property.1 n
    simp only [ampMat, ampMatRaw, Matrix.of_apply, Matrix.map_apply]
    exact (congrFun (congrFun hcompat u) v).symm
  have hEq' : ampMat M (n + 1) = ampMatRaw (M.map fun x => x.val (n + 1)) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    rfl
  rw [hEq, hEq']
  exact l2_opNorm_partialTrace_amp_le _

/-! ### Section 2: Unital operator space axioms for `double`, `compatibleOpSpace`, and Smith's lemma -/

private lemma opSpace_matNorm_zero {X : MatrixNormedWithState} (hX : IsUnitalOpSpace X) (k : ℕ) :
    X.matNorm k 0 = 0 := by
  have h := hX.2.2.1 k 0 0
  simpa using h

private lemma mul3_le {a b c a' b' c' : ℝ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c')
    (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c) (ha'0 : 0 ≤ a') (hb'0 : 0 ≤ b') :
    a * b * c ≤ a' * b' * c' := by
  have h1 : a * b ≤ a' * b' := mul_le_mul ha hb hb0 ha'0
  exact mul_le_mul h1 hc hc0 (mul_nonneg ha'0 hb'0)

private lemma opSpace_matNorm_reindex {X : MatrixNormedWithState} (hX : IsUnitalOpSpace X)
    {m n : ℕ} (e : Fin n ≃ Fin m) (M : Matrix (Fin m) (Fin m) X.Carrier) :
    X.matNorm n (Matrix.reindex e.symm e.symm M) = X.matNorm m M := by
  have hle : ∀ {a b : ℕ} (f : Fin a ≃ Fin b) (N : Matrix (Fin b) (Fin b) X.Carrier),
      X.matNorm a (Matrix.reindex f.symm f.symm N) ≤ X.matNorm b N := by
    intro a b f N
    let P : Matrix (Fin a) (Fin b) ℂ := Matrix.of fun i j => if f i = j then 1 else 0
    let Q : Matrix (Fin b) (Fin a) ℂ := Matrix.of fun i j => if i = f j then 1 else 0
    have hEQ : matLR P N Q = Matrix.reindex f.symm f.symm N := by
      ext i j
      simp only [matLR, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply, P, Q,
        Equiv.symm_symm]
      calc
        ∑ p : Fin b, ∑ q : Fin b, ((if f i = p then (1 : ℂ) else 0) *
            (if q = f j then 1 else 0)) • N p q
            = ∑ p : Fin b, (if f i = p then ∑ q : Fin b, (if q = f j then (1 : ℂ) else 0) • N p q else 0) := by
              congr 1 with p
              by_cases hp : f i = p
              · simp [hp]
              · simp [hp]
        _ = ∑ q : Fin b, (if q = f j then (1 : ℂ) else 0) • N (f i) q := by simp
        _ = N (f i) (f j) := by simp
    rw [← hEQ]
    calc
      X.matNorm a (matLR P N Q) ≤ ‖P‖ * X.matNorm b N * ‖Q‖ := hX.2.2.2.2.2.1 b a P N Q
      _ ≤ 1 * X.matNorm b N * 1 :=
            mul3_le (l2_opNorm_perm_le f) le_rfl (l2_opNorm_perm_symm_le f)
              (norm_nonneg P) (hX.1 b N) (norm_nonneg Q) zero_le_one (hX.1 b N)
      _ = X.matNorm b N := by ring
  refine le_antisymm (hle e M) ?_
  have h := hle e.symm (Matrix.reindex e.symm e.symm M)
  simpa using h

private lemma isUnitalOpSpace_double (X : MatrixNormedWithState) (hX : IsUnitalOpSpace X) :
    IsUnitalOpSpace (double X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k M
    exact hX.1 (k * 2) (flatten2 M)
  · intro k M hM
    have hf : flatten2 M = 0 := hX.2.1 (k * 2) (flatten2 M) hM
    refine Matrix.ext fun i j => Matrix.ext fun a b => ?_
    have h1 := congrFun (congrFun hf (finProdFinEquiv (i, a))) (finProdFinEquiv (j, b))
    simp only [flatten2, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.zero_apply] at h1
    exact h1
  · intro k c M
    have hf : flatten2 (c • M) = c • flatten2 M := by
      ext i j; rfl
    change X.matNorm (k * 2) (flatten2 (c • M)) = ‖c‖ * X.matNorm (k * 2) (flatten2 M)
    rw [hf]
    exact hX.2.2.1 (k * 2) c (flatten2 M)
  · intro k M N
    have hf : flatten2 (M + N) = flatten2 M + flatten2 N := by
      ext i j; rfl
    change X.matNorm (k * 2) (flatten2 (M + N)) ≤ _
    rw [hf]
    exact hX.2.2.2.1 (k * 2) (flatten2 M) (flatten2 N)
  · intro m n M N
    let M' : Matrix (Fin m) (Fin m) (Matrix (Fin 2) (Fin 2) X.Carrier) := M
    let N' : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) X.Carrier) := N
    let e : Fin ((m + n) * 2) ≃ Fin (m * 2 + n * 2) :=
      finProdFinEquiv.symm.trans
        ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl (Fin 2))).trans
          ((Equiv.sumProdDistrib (Fin m) (Fin n) (Fin 2)).trans
            ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)))
    have hf : flatten2 (blockDiag M' N') =
        Matrix.reindex e.symm e.symm (blockDiag (flatten2 M') (flatten2 N')) := by
      ext i j
      simp only [flatten2, blockDiag, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      rcases hi_pair : finProdFinEquiv.symm i with ⟨i₀, a⟩
      rcases hj_pair : finProdFinEquiv.symm j with ⟨j₀, b⟩
      cases hi : finSumFinEquiv.symm i₀ with
      | inl i₁ =>
        cases hj : finSumFinEquiv.symm j₀ with
        | inl j₁ =>
          dsimp only [e, Equiv.trans_apply]
          rw [hi_pair, hj_pair]
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hi, hj,
            Equiv.sumProdDistrib_apply_left, Equiv.sumCongr_apply, Sum.map_inl,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
        | inr j₂ =>
          dsimp only [e, Equiv.trans_apply]
          rw [hi_pair, hj_pair]
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hi, hj,
            Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
            Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₁₂]
          rfl
      | inr i₂ =>
        cases hj : finSumFinEquiv.symm j₀ with
        | inl j₁ =>
          dsimp only [e, Equiv.trans_apply]
          rw [hi_pair, hj_pair]
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hi, hj,
            Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
            Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply,
            Matrix.fromBlocks_apply₂₁]
          rfl
        | inr j₂ =>
          dsimp only [e, Equiv.trans_apply]
          rw [hi_pair, hj_pair]
          simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hi, hj,
            Equiv.sumProdDistrib_apply_right, Equiv.sumCongr_apply, Sum.map_inr,
            Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
    change X.matNorm ((m + n) * 2) (flatten2 (blockDiag M' N')) = _
    rw [hf, opSpace_matNorm_reindex hX e]
    exact hX.2.2.2.2.1 (m * 2) (n * 2) (flatten2 M') (flatten2 N')
  · intro m n A M B
    let A2 : Matrix (Fin (n * 2)) (Fin (m * 2)) ℂ :=
      Matrix.reindex finProdFinEquiv finProdFinEquiv (kronId (ι := Fin 2) A)
    let B2 : Matrix (Fin (m * 2)) (Fin (n * 2)) ℂ :=
      Matrix.reindex finProdFinEquiv finProdFinEquiv (kronId (ι := Fin 2) B)
    have hf : flatten2 (matLR A M B) = matLR A2 (flatten2 M) B2 := by
      ext i j
      simp only [flatten2, matLR, Matrix.of_apply, A2, B2, Matrix.reindex_apply,
        Matrix.submatrix_apply, kronId]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      have hinner : ∀ (p : Fin m) (a : Fin 2),
          (∑ q : Fin (m * 2),
              ((if (finProdFinEquiv.symm i).2 = a then A (finProdFinEquiv.symm i).1 p else 0) *
                (if (finProdFinEquiv.symm q).2 = (finProdFinEquiv.symm j).2 then
                  B (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm j).1 else 0)) •
                M p (finProdFinEquiv.symm q).1 a (finProdFinEquiv.symm q).2) =
            if (finProdFinEquiv.symm i).2 = a then
              ∑ q : Fin m, (A (finProdFinEquiv.symm i).1 p * B q (finProdFinEquiv.symm j).1) •
                M p q a (finProdFinEquiv.symm j).2
            else 0 := by
        intro p a
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        by_cases ha : (finProdFinEquiv.symm i).2 = a
        · simp [Finset.sum_ite_eq']
        · simp
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hmat_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → (double X).Carrier)
          (a b : Fin 2), (∑ x ∈ s, g x) a b = ∑ x ∈ s, g x a b := by
        intro ι s g a b
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          exact congrArg (fun z => g x a b + z) ih
      exact (hmat_sum Finset.univ
        (fun p : Fin m => ∑ q : Fin m,
          (A (finProdFinEquiv.symm i).1 p * B q (finProdFinEquiv.symm j).1) • M p q)
        (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2).trans
        (Finset.sum_congr rfl fun p _ =>
          (hmat_sum Finset.univ
            (fun q : Fin m =>
              (A (finProdFinEquiv.symm i).1 p * B q (finProdFinEquiv.symm j).1) • M p q)
            (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2).trans
            (Finset.sum_congr rfl fun q _ => rfl))
    have hA2 : ‖A2‖ ≤ ‖A‖ := by
      rw [l2_opNorm_reindex]
      exact l2_opNorm_kronId_le A
    have hB2 : ‖B2‖ ≤ ‖B‖ := by
      rw [l2_opNorm_reindex]
      exact l2_opNorm_kronId_le B
    change X.matNorm (n * 2) (flatten2 (matLR A M B)) ≤ _
    rw [hf]
    calc
      X.matNorm (n * 2) (matLR A2 (flatten2 M) B2)
          ≤ ‖A2‖ * X.matNorm (m * 2) (flatten2 M) * ‖B2‖ :=
            hX.2.2.2.2.2.1 (m * 2) (n * 2) A2 (flatten2 M) B2
      _ ≤ ‖A‖ * X.matNorm (m * 2) (flatten2 M) * ‖B‖ :=
            mul3_le hA2 le_rfl hB2 (norm_nonneg A2) (hX.1 (m * 2) (flatten2 M))
              (norm_nonneg B2) (norm_nonneg A) (hX.1 (m * 2) (flatten2 M))
  · change X.matNorm (1 * 2) (flatten2 (of1 (Matrix.diagonal fun _ : Fin 2 => X.one))) = 1
    let e : Fin (1 * 2) ≃ Fin (1 + 1) := finCongr rfl
    have hf : flatten2 (of1 (Matrix.diagonal fun _ : Fin 2 => X.one)) =
        Matrix.reindex e.symm e.symm (blockDiag (of1 X.one) (of1 X.one)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hf, opSpace_matNorm_reindex hX e, hX.2.2.2.2.1 1 1 (of1 X.one) (of1 X.one),
      hX.2.2.2.2.2.2.1, max_self]
  · intro x y
    change ((2 : ℂ)⁻¹) * (X.state (x 0 0 + y 0 0) + X.state (x 1 1 + y 1 1)) =
      ((2 : ℂ)⁻¹) * (X.state (x 0 0) + X.state (x 1 1)) +
      ((2 : ℂ)⁻¹) * (X.state (y 0 0) + X.state (y 1 1))
    rw [hX.2.2.2.2.2.2.2.1, hX.2.2.2.2.2.2.2.1]
    ring
  · intro c x
    change ((2 : ℂ)⁻¹) * (X.state (c • x 0 0) + X.state (c • x 1 1)) =
      c * (((2 : ℂ)⁻¹) * (X.state (x 0 0) + X.state (x 1 1)))
    rw [hX.2.2.2.2.2.2.2.2.1, hX.2.2.2.2.2.2.2.2.1]
    ring
  · change ((2 : ℂ)⁻¹) * (X.state ((Matrix.diagonal fun _ : Fin 2 => X.one) 0 0) +
        X.state ((Matrix.diagonal fun _ : Fin 2 => X.one) 1 1)) = 1
    simp only [Matrix.diagonal_apply_eq, hX.2.2.2.2.2.2.2.2.2.1]
    ring
  · intro M
    change ‖((2 : ℂ)⁻¹) * (X.state (M 0 0) + X.state (M 1 1))‖ ≤
        X.matNorm (1 * 2) (flatten2 (of1 M))
    have hdiag : ∀ a : Fin 2, X.matNorm 1 (of1 (M a a)) ≤ X.matNorm (1 * 2) (flatten2 (of1 M)) := by
      intro a
      let R : Matrix (Fin 1) (Fin (1 * 2)) ℂ :=
        Matrix.of fun _ j => if j = finProdFinEquiv (0, a) then 1 else 0
      let C : Matrix (Fin (1 * 2)) (Fin 1) ℂ :=
        Matrix.of fun i _ => if i = finProdFinEquiv (0, a) then 1 else 0
      have hEQ : matLR R (flatten2 (of1 M)) C = of1 (M a a) := by
        ext i j
        fin_cases i
        fin_cases j
        simp [matLR, R, C, flatten2, of1]
        rfl
      have hR : ‖R‖ ≤ 1 := by
        refine l2_opNorm_le_of_sq R zero_le_one fun x => ?_
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
          dotProduct, R, Matrix.of_apply, ite_mul, one_mul, zero_mul, one_pow, one_mul]
        rw [Finset.sum_ite_eq' Finset.univ (finProdFinEquiv (0, a)) x]
        simp only [Finset.mem_univ, ↓reduceIte]
        exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
      have hC : ‖C‖ ≤ 1 := by
        refine l2_opNorm_le_of_sq C zero_le_one fun x => ?_
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
          dotProduct, C, Matrix.of_apply, ite_mul, one_mul, zero_mul, one_pow, one_mul]
        rw [Finset.sum_eq_single (finProdFinEquiv (0, a))]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← hEQ]
      calc
        X.matNorm 1 (matLR R (flatten2 (of1 M)) C)
            ≤ ‖R‖ * X.matNorm (1 * 2) (flatten2 (of1 M)) * ‖C‖ :=
              hX.2.2.2.2.2.1 (1 * 2) 1 R (flatten2 (of1 M)) C
        _ ≤ 1 * X.matNorm (1 * 2) (flatten2 (of1 M)) * 1 :=
              mul3_le hR le_rfl hC (norm_nonneg R) (hX.1 (1 * 2) (flatten2 (of1 M)))
                (norm_nonneg C) zero_le_one (hX.1 (1 * 2) (flatten2 (of1 M)))
        _ = X.matNorm (1 * 2) (flatten2 (of1 M)) := by ring
    rw [norm_mul]
    have hhalf : ‖((2 : ℂ)⁻¹)‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf]
    have h0 := (hX.2.2.2.2.2.2.2.2.2.2 (M 0 0)).trans (hdiag 0)
    have h1 := (hX.2.2.2.2.2.2.2.2.2.2 (M 1 1)).trans (hdiag 1)
    calc
      (2 : ℝ)⁻¹ * ‖X.state (M 0 0) + X.state (M 1 1)‖
          ≤ (2 : ℝ)⁻¹ * (‖X.state (M 0 0)‖ + ‖X.state (M 1 1)‖) := by
            gcongr
            exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (X.matNorm (1 * 2) (flatten2 (of1 M)) +
            X.matNorm (1 * 2) (flatten2 (of1 M))) := by gcongr
      _ = X.matNorm (1 * 2) (flatten2 (of1 M)) := by ring

private lemma isUCCS_doubleMap (X Y : MatrixNormedWithState) (f : X.Carrier → Y.Carrier)
    (hf : IsUCCS X Y f) : IsUCCS (double X) (double Y) (doubleMap f) := by
  have hf0 : f 0 = 0 := by
    have h := hf.2.1 0 0
    simpa using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M N
    exact Matrix.ext fun a b => hf.1 (M a b) (N a b)
  · intro c M
    exact Matrix.ext fun a b => hf.2.1 c (M a b)
  · refine Matrix.ext fun a b => ?_
    by_cases h : a = b
    · subst h
      simp [doubleMap, double, hf.2.2.1]
    · simp [doubleMap, double, h, hf0]
  · intro M
    change ((2 : ℂ)⁻¹) * (Y.state (f (M 0 0)) + Y.state (f (M 1 1))) =
      ((2 : ℂ)⁻¹) * (X.state (M 0 0) + X.state (M 1 1))
    rw [hf.2.2.2.1, hf.2.2.2.1]
  · intro k M
    have hflat : flatten2 (M.map (doubleMap f)) = (flatten2 M).map f := by
      ext i j
      rfl
    change Y.matNorm (k * 2) (flatten2 (M.map (doubleMap f))) ≤ X.matNorm (k * 2) (flatten2 M)
    rw [hflat]
    exact hf.2.2.2.2 (k * 2) (flatten2 M)

/-- Smith's lemma: every contractive linear functional on a unital operator space is
completely contractive. -/
private lemma smith_lemma {X : MatrixNormedWithState} (hX : IsUnitalOpSpace X)
    {k : ℕ} (M : Matrix (Fin k) (Fin k) X.Carrier) :
    ‖M.map X.state‖ ≤ X.matNorm k M := by
  refine l2_opNorm_le_of_sq (M.map X.state) (hX.1 k M) fun x => ?_
  set y : Fin k → ℂ := (M.map X.state) *ᵥ x
  have hstate_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → X.Carrier),
      X.state (∑ i ∈ s, g i) = ∑ i ∈ s, X.state (g i) := by
    intro ι s g
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 := hX.2.2.2.2.2.2.2.2.1 0 0
      simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hX.2.2.2.2.2.2.2.1, ih]
  let W : Matrix (Fin 1) (Fin k) ℂ := Matrix.of fun _ i => star (y i)
  let V : Matrix (Fin k) (Fin 1) ℂ := Matrix.of fun j _ => x j
  let elem : X.Carrier := ∑ i : Fin k, ∑ j : Fin k, (star (y i) * x j) • M i j
  have hlr : matLR W M V = of1 elem := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  have hval : X.state elem = ∑ i : Fin k, ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
    calc
      X.state elem
          = ∑ i : Fin k, ∑ j : Fin k, (star (y i) * x j) * X.state (M i j) := by
            dsimp only [elem]
            rw [hstate_sum]
            congr 1 with i
            rw [hstate_sum]
            congr 1 with j
            exact hX.2.2.2.2.2.2.2.2.1 _ _
      _ = ∑ i : Fin k, star (y i) * ((M.map X.state) *ᵥ x) i := by
            congr 1 with i
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
            congr 1 with j
            ring
      _ = ∑ i : Fin k, ((‖y i‖ ^ 2 : ℝ) : ℂ) := by
            congr 1 with i
            change star (y i) * y i = _
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm_sum : ∑ i : Fin k, ‖y i‖ ^ 2 = ‖X.state elem‖ := by
    rw [hval, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hbound : ∑ i : Fin k, ‖y i‖ ^ 2 ≤
      Real.sqrt (∑ i : Fin k, ‖y i‖ ^ 2) * X.matNorm k M * Real.sqrt (∑ j : Fin k, ‖x j‖ ^ 2) := by
    calc
      ∑ i : Fin k, ‖y i‖ ^ 2 = ‖X.state elem‖ := hnorm_sum
      _ ≤ X.matNorm 1 (of1 elem) := hX.2.2.2.2.2.2.2.2.2.2 elem
      _ = X.matNorm 1 (matLR W M V) := by rw [hlr]
      _ ≤ ‖W‖ * X.matNorm k M * ‖V‖ := hX.2.2.2.2.2.1 k 1 W M V
      _ ≤ Real.sqrt (∑ i : Fin k, ‖y i‖ ^ 2) * X.matNorm k M *
            Real.sqrt (∑ j : Fin k, ‖x j‖ ^ 2) := by
          have hW := l2_opNorm_rowVec_le y
          have hV := l2_opNorm_colVec_le x
          have hM := hX.1 k M
          have h1 : ‖W‖ * X.matNorm k M ≤ Real.sqrt (∑ i : Fin k, ‖y i‖ ^ 2) * X.matNorm k M :=
            mul_le_mul_of_nonneg_right hW hM
          exact mul_le_mul h1 hV (norm_nonneg V) (mul_nonneg (Real.sqrt_nonneg _) hM)
  set Sy := ∑ i : Fin k, ‖y i‖ ^ 2
  set Sx := ∑ j : Fin k, ‖x j‖ ^ 2
  have hSy : 0 ≤ Sy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSx : 0 ≤ Sx := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases h0 : Sy = 0
  · rw [h0]
    exact mul_nonneg (sq_nonneg _) hSx
  · have hpos : 0 < Real.sqrt Sy := Real.sqrt_pos.mpr (lt_of_le_of_ne hSy (Ne.symm h0))
    have hle : Real.sqrt Sy ≤ X.matNorm k M * Real.sqrt Sx := by
      have hsq' : Real.sqrt Sy * Real.sqrt Sy ≤ Real.sqrt Sy * (X.matNorm k M * Real.sqrt Sx) := by
        rw [Real.mul_self_sqrt hSy, ← mul_assoc]
        exact hbound
      exact le_of_mul_le_mul_left hsq' hpos
    have hsq2 := pow_le_pow_left₀ (Real.sqrt_nonneg Sy) hle 2
    rw [Real.sq_sqrt hSy, mul_pow, Real.sq_sqrt hSx] at hsq2
    exact hsq2

private lemma compatible_ampMat_bddAbove {k : ℕ}
    (M : Matrix (Fin k) (Fin k) compatibleSubmodule) :
    BddAbove (Set.range (fun n : ℕ => ‖ampMat M n‖)) := by
  choose C hC using fun i j => (M i j).property.2
  refine ⟨∑ i : Fin k, ∑ j : Fin k, max 0 (C i j), ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  have hdecomp : ampMat M n =
      ∑ i : Fin k, ∑ j : Fin k,
        Matrix.of fun (p q : Fin k × Word n) =>
          if p.1 = i ∧ q.1 = j then (M i j).val n p.2 q.2 else 0 := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp [ampMat, Matrix.sum_apply, ite_and]
  rw [hdecomp]
  calc
    ‖∑ i : Fin k, ∑ j : Fin k,
        Matrix.of fun (p q : Fin k × Word n) =>
          if p.1 = i ∧ q.1 = j then (M i j).val n p.2 q.2 else 0‖
        ≤ ∑ i : Fin k, ‖∑ j : Fin k,
            Matrix.of fun (p q : Fin k × Word n) =>
              if p.1 = i ∧ q.1 = j then (M i j).val n p.2 q.2 else 0‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k,
          ‖Matrix.of fun (p q : Fin k × Word n) =>
            if p.1 = i ∧ q.1 = j then (M i j).val n p.2 q.2 else 0‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖(M i j).val n‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            l2_opNorm_singleBlock_le i j ((M i j).val n)
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, max 0 (C i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (hC i j n).trans (le_max_right _ _)

private lemma ampMat_le_compatibleNorm {k : ℕ}
    (M : Matrix (Fin k) (Fin k) compatibleSubmodule) (n : ℕ) :
    ‖ampMat M n‖ ≤ compatibleOpSpace.matNorm k M :=
  le_csSup (compatible_ampMat_bddAbove M) ⟨n, rfl⟩

private lemma compatibleNorm_le_of_forall {k : ℕ}
    (M : Matrix (Fin k) (Fin k) compatibleSubmodule) {B : ℝ}
    (hB : ∀ n : ℕ, ‖ampMat M n‖ ≤ B) :
    compatibleOpSpace.matNorm k M ≤ B :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hB n)

private lemma l2_opNorm_ampMat_of1 (x : compatibleSubmodule) (n : ℕ) :
    ‖ampMat (of1 x) n‖ = ‖x.val n‖ := by
  let e : Word n ≃ Fin 1 × Word n :=
    { toFun := fun u => (0, u)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, u⟩ => by fin_cases i; rfl }
  have h : ampMat (of1 x) n = Matrix.reindex e e (x.val n) := by
    ext ⟨i, u⟩ ⟨j, v⟩
    fin_cases i
    fin_cases j
    rfl
  rw [h, l2_opNorm_reindex]

private lemma isUnitalOpSpace_compatible : IsUnitalOpSpace compatibleOpSpace := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k M
    exact (norm_nonneg (ampMat M 0)).trans (ampMat_le_compatibleNorm M 0)
  · intro k M hM
    refine Matrix.ext fun i j => Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    have hn : ‖ampMat M n‖ = 0 :=
      le_antisymm ((ampMat_le_compatibleNorm M n).trans (le_of_eq hM)) (norm_nonneg _)
    have hent : ‖ampMat M n (i, u) (j, v)‖ ≤ 0 := by
      rw [← hn]
      exact l2_opNorm_entry_le (ampMat M n) (i, u) (j, v)
    exact norm_le_zero_iff.mp hent
  · intro k c M
    have hamp : ∀ n, ampMat (c • M) n = c • ampMat M n := by
      intro n; ext p q; rfl
    refine le_antisymm ?_ ?_
    · refine compatibleNorm_le_of_forall (c • M) fun n => ?_
      rw [hamp n, norm_smul]
      exact mul_le_mul_of_nonneg_left (ampMat_le_compatibleNorm M n) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, norm_zero, zero_mul]
        exact (norm_nonneg (ampMat (0 : Matrix (Fin k) (Fin k) compatibleSubmodule) 0)).trans
          (ampMat_le_compatibleNorm _ 0)
      · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hpos]
        refine compatibleNorm_le_of_forall M fun n => ?_
        rw [le_div_iff₀' hpos, ← norm_smul, ← hamp n]
        exact ampMat_le_compatibleNorm (c • M) n
  · intro k M N
    refine compatibleNorm_le_of_forall (M + N) fun n => ?_
    have hadd : ampMat (M + N) n = ampMat M n + ampMat N n := by
      ext p q; rfl
    rw [hadd]
    exact (norm_add_le _ _).trans
      (add_le_add (ampMat_le_compatibleNorm M n) (ampMat_le_compatibleNorm N n))
  · intro m n M N
    have hlevel : ∀ d : ℕ, ‖ampMat (blockDiag M N) d‖ = max ‖ampMat M d‖ ‖ampMat N d‖ := by
      intro d
      let e : (Fin m × Word d) ⊕ (Fin n × Word d) ≃ Fin (m + n) × Word d :=
        (Equiv.sumProdDistrib (Fin m) (Fin n) (Word d)).symm.trans
          (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Word d)))
      have hEQ : ampMat (blockDiag M N) d =
          Matrix.reindex e e (Matrix.fromBlocks (ampMat M d) 0 0 (ampMat N d)) := by
        ext ⟨i, u⟩ ⟨j, v⟩
        simp only [ampMat, blockDiag, Matrix.of_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply]
        cases hi : finSumFinEquiv.symm i with
        | inl i₁ =>
          cases hj : finSumFinEquiv.symm j with
          | inl j₁ => simp [e, hi, hj]; rfl
          | inr j₂ => simp [e, hi, hj]; rfl
        | inr i₂ =>
          cases hj : finSumFinEquiv.symm j with
          | inl j₁ => simp [e, hi, hj]; rfl
          | inr j₂ => simp [e, hi, hj]; rfl
      rw [hEQ, l2_opNorm_reindex, l2_opNorm_fromBlocks_diag]
    refine le_antisymm ?_ (max_le ?_ ?_)
    · refine compatibleNorm_le_of_forall (blockDiag M N) fun d => ?_
      rw [hlevel d]
      exact max_le_max (ampMat_le_compatibleNorm M d) (ampMat_le_compatibleNorm N d)
    · refine compatibleNorm_le_of_forall M fun d => ?_
      calc
        ‖ampMat M d‖ ≤ max ‖ampMat M d‖ ‖ampMat N d‖ := le_max_left _ _
        _ = ‖ampMat (blockDiag M N) d‖ := (hlevel d).symm
        _ ≤ compatibleOpSpace.matNorm (m + n) (blockDiag M N) :=
              ampMat_le_compatibleNorm (blockDiag M N) d
    · refine compatibleNorm_le_of_forall N fun d => ?_
      calc
        ‖ampMat N d‖ ≤ max ‖ampMat M d‖ ‖ampMat N d‖ := le_max_right _ _
        _ = ‖ampMat (blockDiag M N) d‖ := (hlevel d).symm
        _ ≤ compatibleOpSpace.matNorm (m + n) (blockDiag M N) :=
              ampMat_le_compatibleNorm (blockDiag M N) d
  · intro m n A M B
    refine compatibleNorm_le_of_forall (matLR A M B) fun d => ?_
    have hEQ : ampMat (matLR A M B) d =
        kronId (ι := Word d) A * ampMat M d * kronId (ι := Word d) B := by
      ext ⟨i, u⟩ ⟨j, v⟩
      simp only [ampMat, matLR, Matrix.of_apply, Matrix.mul_apply, kronId, Fintype.sum_prod_type]
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Matrix.sum_apply]
      have h1 : ∀ (q : Fin m) (w : Word d),
          (∑ p : Fin m, ∑ z : Word d,
              (if u = z then A i p else 0) * (M p q).val d z w) *
            (if w = v then B q j else 0) =
          if w = v then ∑ p : Fin m, (A i p * B q j) * (M p q).val d u v else 0 := by
        intro q w
        by_cases hw : w = v
        · subst hw
          simp [Finset.sum_mul]
          congr 1 with p
          ring
        · simp [hw]
      simp_rw [h1]
      rw [Finset.sum_comm]
      congr 1 with q
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun p _ => rfl
    rw [hEQ]
    calc
      ‖kronId (ι := Word d) A * ampMat M d * kronId (ι := Word d) B‖
          ≤ ‖kronId (ι := Word d) A * ampMat M d‖ * ‖kronId (ι := Word d) B‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ (‖kronId (ι := Word d) A‖ * ‖ampMat M d‖) * ‖kronId (ι := Word d) B‖ := by
            gcongr
            exact Matrix.l2_opNorm_mul _ _
      _ ≤ ‖A‖ * compatibleOpSpace.matNorm m M * ‖B‖ :=
            mul3_le (l2_opNorm_kronId_le (ι := Word d) A) (ampMat_le_compatibleNorm M d)
              (l2_opNorm_kronId_le (ι := Word d) B)
              (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg A)
              ((norm_nonneg (ampMat M d)).trans (ampMat_le_compatibleNorm M d))
  · let oneC : compatibleSubmodule := compatibleOpSpace.one
    refine le_antisymm ?_ ?_
    · refine compatibleNorm_le_of_forall (of1 oneC) fun n => ?_
      rw [l2_opNorm_ampMat_of1 oneC n]
      exact le_of_eq (norm_one (α := Mat2 n))
    · calc
        (1 : ℝ) = ‖oneC.val 0‖ := (norm_one (α := Mat2 0)).symm
        _ = ‖ampMat (of1 oneC) 0‖ := (l2_opNorm_ampMat_of1 oneC 0).symm
        _ ≤ compatibleOpSpace.matNorm 1 (of1 oneC) := ampMat_le_compatibleNorm (of1 oneC) 0
  · intro x y; rfl
  · intro c x; rfl
  · simp [compatibleOpSpace]
  · intro x
    calc
      ‖compatibleOpSpace.state x‖ = ‖x.val 0 Fin.elim0 Fin.elim0‖ := rfl
      _ ≤ ‖x.val 0‖ := l2_opNorm_entry_le (x.val 0) Fin.elim0 Fin.elim0
      _ = ‖ampMat (of1 x) 0‖ := (l2_opNorm_ampMat_of1 x 0).symm
      _ ≤ compatibleOpSpace.matNorm 1 (of1 x) := ampMat_le_compatibleNorm (of1 x) 0

/-! ### Section 3: Final coalgebra structure on `compatibleOpSpace` -/

private def shiftCompat (x : compatibleSubmodule) :
    Matrix (Fin 2) (Fin 2) compatibleSubmodule :=
  Matrix.of fun a b =>
    ⟨fun n => firstQubitBlock (x.val (n + 1)) a b, by
      refine ⟨fun n => ?_, ?_⟩
      · ext u v
        have hcompat := congrFun (congrFun (x.property.1 (n + 1)) (Fin.cons a u)) (Fin.cons b v)
        simp only [partialTrace, firstQubitBlock, Matrix.of_apply] at hcompat ⊢
        rw [← hcompat]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_snoc_eq_snoc_cons]
      · rcases x.property.2 with ⟨C, hC⟩
        exact ⟨C, fun n => (l2_opNorm_firstQubitBlock_le (x.val (n + 1)) a b).trans (hC (n + 1))⟩⟩

private def unshiftCompat (Y : Matrix (Fin 2) (Fin 2) compatibleSubmodule) :
    compatibleSubmodule :=
  ⟨fun n =>
    match n with
    | 0 => Matrix.of fun _ _ =>
        ((2 : ℂ)⁻¹) * ((Y 0 0).val 0 Fin.elim0 Fin.elim0 + (Y 1 1).val 0 Fin.elim0 Fin.elim0)
    | n + 1 => Matrix.of fun u v => (Y (u 0) (v 0)).val n (Fin.tail u) (Fin.tail v), by
    refine ⟨fun n => ?_, ?_⟩
    · cases n with
      | zero =>
        ext u v
        simp only [partialTrace, Matrix.of_apply, Fin.sum_univ_two]
        have h0 : ∀ c : Fin 2, (Fin.snoc u c : Word 1) (0 : Fin 1) = c := fun _ => rfl
        have h1 : ∀ c : Fin 2, Fin.tail (Fin.snoc u c : Word 1) = Fin.elim0 :=
          fun _ => Subsingleton.elim _ _
        have h2 : ∀ c : Fin 2, (Fin.snoc v c : Word 1) (0 : Fin 1) = c := fun _ => rfl
        have h3 : ∀ c : Fin 2, Fin.tail (Fin.snoc v c : Word 1) = Fin.elim0 :=
          fun _ => Subsingleton.elim _ _
        simp [h0, h1, h2, h3]
      | succ n =>
        ext u v
        have hcompat := congrFun (congrFun ((Y (u 0) (v 0)).property.1 n) (Fin.tail u)) (Fin.tail v)
        simp only [partialTrace, Matrix.of_apply] at hcompat ⊢
        rw [← hcompat]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        have hu : (Fin.snoc u c : Word (n + 2)) =
            Fin.cons (u 0) (Fin.snoc (Fin.tail u) c : Word (n + 1)) := by
          rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
        have hv : (Fin.snoc v c : Word (n + 2)) =
            Fin.cons (v 0) (Fin.snoc (Fin.tail v) c : Word (n + 1)) := by
          rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
        rw [hu, hv]
        simp
    · choose C hC using fun a b => (Y a b).property.2
      let B : ℝ := ∑ a : Fin 2, ∑ b : Fin 2, max 0 (C a b)
      refine ⟨B, fun n => ?_⟩
      cases n with
      | zero =>
        have h0 : ‖(Matrix.of fun (_ _ : Word 0) =>
            ((2 : ℂ)⁻¹) * ((Y 0 0).val 0 Fin.elim0 Fin.elim0 +
              (Y 1 1).val 0 Fin.elim0 Fin.elim0))‖ ≤
            (2 : ℝ)⁻¹ * (‖(Y 0 0).val 0‖ + ‖(Y 1 1).val 0‖) := by
          refine l2_opNorm_le_of_sq _ (by positivity) fun x => ?_
          have hnorm : ‖((2 : ℂ)⁻¹) * ((Y 0 0).val 0 Fin.elim0 Fin.elim0 +
              (Y 1 1).val 0 Fin.elim0 Fin.elim0)‖ ≤
              (2 : ℝ)⁻¹ * (‖(Y 0 0).val 0‖ + ‖(Y 1 1).val 0‖) := by
            rw [norm_mul]
            have hh : ‖((2 : ℂ)⁻¹)‖ = (2 : ℝ)⁻¹ := by norm_num
            rw [hh]
            have h00 := l2_opNorm_entry_le ((Y 0 0).val 0) Fin.elim0 Fin.elim0
            have h11 := l2_opNorm_entry_le ((Y 1 1).val 0) Fin.elim0 Fin.elim0
            exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h00 h11))
              (by positivity)
          simp only [Finset.univ_unique, Matrix.mulVec, dotProduct, Matrix.of_apply,
            Finset.sum_singleton]
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _)
        refine h0.trans ?_
        have h00 : ‖(Y 0 0).val 0‖ ≤ max 0 (C 0 0) := (hC 0 0 0).trans (le_max_right _ _)
        have h11 : ‖(Y 1 1).val 0‖ ≤ max 0 (C 1 1) := (hC 1 1 0).trans (le_max_right _ _)
        have hB0 : max 0 (C 0 0) + max 0 (C 1 1) ≤ B := by
          simp only [B, Fin.sum_univ_two]
          linarith [le_max_left (0 : ℝ) (C 0 1), le_max_left (0 : ℝ) (C 1 0)]
        have hnn0 : 0 ≤ max 0 (C 0 0) := le_max_left _ _
        have hnn1 : 0 ≤ max 0 (C 1 1) := le_max_left _ _
        linarith
      | succ n =>
        dsimp only
        let e : Fin 2 × Word n ≃ Word (n + 1) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun w => (w 0, Fin.tail w)
            left_inv := fun ⟨a, u⟩ => by simp
            right_inv := fun w => Fin.cons_self_tail w }
        have hEQ : (Matrix.of fun (u v : Word (n + 1)) =>
            (Y (u 0) (v 0)).val n (Fin.tail u) (Fin.tail v)) =
            Matrix.reindex e e (ampMat Y n) := by
          ext u v
          simp [e, ampMat]
        rw [hEQ, l2_opNorm_reindex]
        have hdecomp : ampMat Y n =
            ∑ a : Fin 2, ∑ b : Fin 2,
              Matrix.of fun (p q : Fin 2 × Word n) =>
                if p.1 = a ∧ q.1 = b then (Y a b).val n p.2 q.2 else 0 := by
          ext ⟨a, u⟩ ⟨b, v⟩
          fin_cases a <;> fin_cases b <;> simp [ampMat, Matrix.sum_apply, Fin.sum_univ_two]
        rw [hdecomp]
        calc
          ‖∑ a : Fin 2, ∑ b : Fin 2,
              Matrix.of fun (p q : Fin 2 × Word n) =>
                if p.1 = a ∧ q.1 = b then (Y a b).val n p.2 q.2 else 0‖
              ≤ ∑ a : Fin 2, ∑ b : Fin 2,
                  ‖Matrix.of fun (p q : Fin 2 × Word n) =>
                    if p.1 = a ∧ q.1 = b then (Y a b).val n p.2 q.2 else 0‖ :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
          _ ≤ ∑ a : Fin 2, ∑ b : Fin 2, ‖(Y a b).val n‖ :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                  l2_opNorm_singleBlock_le a b ((Y a b).val n)
          _ ≤ B := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                (hC a b n).trans (le_max_right _ _)⟩

private lemma unshiftCompat_shiftCompat (x : compatibleSubmodule) :
    unshiftCompat (shiftCompat x) = x := by
  ext n u v
  cases n with
  | zero =>
    have hcompat := congrFun (congrFun (x.property.1 0) Fin.elim0) Fin.elim0
    simp only [partialTrace, Matrix.of_apply, Fin.sum_univ_two] at hcompat
    have h0 : (Fin.snoc (Fin.elim0 : Word 0) 0 : Word 1) = Fin.cons 0 (Fin.elim0 : Word 0) := by
      ext i; fin_cases i; rfl
    have h1 : (Fin.snoc (Fin.elim0 : Word 0) 1 : Word 1) = Fin.cons 1 (Fin.elim0 : Word 0) := by
      ext i; fin_cases i; rfl
    have hu : u = Fin.elim0 := Subsingleton.elim _ _
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hu; subst hv
    simpa [unshiftCompat, shiftCompat, firstQubitBlock, h0, h1] using hcompat
  | succ n =>
    simp [unshiftCompat, shiftCompat, firstQubitBlock, Fin.cons_self_tail]

private lemma shiftCompat_unshiftCompat (Y : Matrix (Fin 2) (Fin 2) compatibleSubmodule) :
    shiftCompat (unshiftCompat Y) = Y := by
  ext a b n u v
  simp [shiftCompat, unshiftCompat, firstQubitBlock]

private lemma shiftCompat_norm_eq {k : ℕ}
    (M : Matrix (Fin k) (Fin k) compatibleSubmodule) :
    (double compatibleOpSpace).matNorm k (M.map shiftCompat) = compatibleOpSpace.matNorm k M := by
  have hlevel : ∀ n : ℕ, ‖ampMat (flatten2 (M.map shiftCompat)) n‖ = ‖ampMat M (n + 1)‖ := by
    intro n
    let e : Fin (k * 2) × Word n ≃ Fin k × Word (n + 1) :=
      { toFun := fun p =>
          let q := finProdFinEquiv.symm p.1
          (q.1, Fin.cons q.2 p.2)
        invFun := fun p => (finProdFinEquiv (p.1, p.2 0), Fin.tail p.2)
        left_inv := fun ⟨idx, u⟩ => by
          refine Prod.ext ?_ ?_
          · exact finProdFinEquiv.apply_symm_apply idx
          · simp
        right_inv := fun ⟨i, w⟩ => by
          refine Prod.ext ?_ ?_
          · simp
          · simp [Fin.cons_self_tail] }
    have hEQ : ampMat (flatten2 (M.map shiftCompat)) n =
        Matrix.reindex e.symm e.symm (ampMat M (n + 1)) := by
      ext ⟨idx₁, u⟩ ⟨idx₂, v⟩
      simp [ampMat, flatten2, shiftCompat, firstQubitBlock, e]
    rw [hEQ, l2_opNorm_reindex]
  refine le_antisymm ?_ ?_
  · refine compatibleNorm_le_of_forall (flatten2 (M.map shiftCompat)) fun n => ?_
    rw [hlevel n]
    exact ampMat_le_compatibleNorm M (n + 1)
  · refine compatibleNorm_le_of_forall M fun n => ?_
    calc
      ‖ampMat M n‖ ≤ ‖ampMat M (n + 1)‖ := ampMat_mono M (Nat.le_succ n)
      _ = ‖ampMat (flatten2 (M.map shiftCompat)) n‖ := (hlevel n).symm
      _ ≤ (double compatibleOpSpace).matNorm k (M.map shiftCompat) :=
            ampMat_le_compatibleNorm (flatten2 (M.map shiftCompat)) n

private lemma isUCCS_shiftCompat :
    IsUCCS compatibleOpSpace (double compatibleOpSpace) shiftCompat := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact Matrix.ext fun a b => Subtype.ext (funext fun n => Matrix.ext fun u v => rfl)
  · intro c x
    exact Matrix.ext fun a b => Subtype.ext (funext fun n => Matrix.ext fun u v => rfl)
  · refine Matrix.ext fun a b => Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    by_cases h : a = b
    · subst h
      simp [shiftCompat, firstQubitBlock, double, compatibleOpSpace, Matrix.one_apply]
    · simp [shiftCompat, firstQubitBlock, double, compatibleOpSpace, Matrix.one_apply, h]
  · intro x
    have hcompat := congrFun (congrFun (x.property.1 0) Fin.elim0) Fin.elim0
    simp only [partialTrace, Matrix.of_apply, Fin.sum_univ_two] at hcompat
    have h0 : (Fin.snoc (Fin.elim0 : Word 0) 0 : Word 1) = Fin.cons 0 (Fin.elim0 : Word 0) := by
      ext i; fin_cases i; rfl
    have h1 : (Fin.snoc (Fin.elim0 : Word 0) 1 : Word 1) = Fin.cons 1 (Fin.elim0 : Word 0) := by
      ext i; fin_cases i; rfl
    simpa [double, compatibleOpSpace, shiftCompat, firstQubitBlock, h0, h1] using hcompat
  · intro k M
    exact le_of_eq (shiftCompat_norm_eq M)

private lemma isUCCS_unshiftCompat :
    IsUCCS (double compatibleOpSpace) compatibleOpSpace unshiftCompat := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    cases n with
    | zero =>
      change ((2 : ℂ)⁻¹) * (((X 0 0).val 0 Fin.elim0 Fin.elim0 + (Y 0 0).val 0 Fin.elim0 Fin.elim0) +
          ((X 1 1).val 0 Fin.elim0 Fin.elim0 + (Y 1 1).val 0 Fin.elim0 Fin.elim0)) =
        ((2 : ℂ)⁻¹) * ((X 0 0).val 0 Fin.elim0 Fin.elim0 + (X 1 1).val 0 Fin.elim0 Fin.elim0) +
        ((2 : ℂ)⁻¹) * ((Y 0 0).val 0 Fin.elim0 Fin.elim0 + (Y 1 1).val 0 Fin.elim0 Fin.elim0)
      ring
    | succ n => rfl
  · intro c X
    refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    cases n with
    | zero =>
      change ((2 : ℂ)⁻¹) * (c * (X 0 0).val 0 Fin.elim0 Fin.elim0 +
          c * (X 1 1).val 0 Fin.elim0 Fin.elim0) =
        c * (((2 : ℂ)⁻¹) * ((X 0 0).val 0 Fin.elim0 Fin.elim0 + (X 1 1).val 0 Fin.elim0 Fin.elim0))
      ring
    | succ n => rfl
  · let oneC : compatibleSubmodule := compatibleOpSpace.one
    have h1 : shiftCompat oneC = (double compatibleOpSpace).one := isUCCS_shiftCompat.2.2.1
    have h2 := congrArg unshiftCompat h1
    rw [unshiftCompat_shiftCompat] at h2
    exact h2.symm
  · intro Y
    rfl
  · intro k M
    have hEq : ((M.map unshiftCompat).map shiftCompat :
        Matrix (Fin k) (Fin k) (double compatibleOpSpace).Carrier) = M :=
      Matrix.ext fun i j => shiftCompat_unshiftCompat (M i j)
    have hnorm : (double compatibleOpSpace).matNorm k ((M.map unshiftCompat).map shiftCompat) =
        compatibleOpSpace.matNorm k (M.map unshiftCompat) :=
      shiftCompat_norm_eq (M.map unshiftCompat)
    exact le_of_eq (hnorm.symm.trans (congrArg ((double compatibleOpSpace).matNorm k) hEq))

/-- Iterated coalgebra evaluation alpha^[n] : X -> M_{2^n}(X). -/
private def iterAlpha {X : MatrixNormedWithState} (α : X.Carrier → (double X).Carrier) :
    ∀ n : ℕ, X.Carrier → Matrix (Word n) (Word n) X.Carrier
  | 0, x => Matrix.of fun _ _ => x
  | n + 1, x => Matrix.of fun u v => iterAlpha α n (α x (u 0) (v 0)) (Fin.tail u) (Fin.tail v)

private lemma iterAlpha_add {X : MatrixNormedWithState} {α : X.Carrier → (double X).Carrier}
    (hα : IsUCCS X (double X) α) :
    ∀ (n : ℕ) (x y : X.Carrier), iterAlpha α n (x + y) = iterAlpha α n x + iterAlpha α n y
  | 0, x, y => by ext u v; rfl
  | n + 1, x, y => by
    ext u v
    simp only [iterAlpha, Matrix.of_apply, Matrix.add_apply, hα.1]
    exact congrFun (congrFun (iterAlpha_add hα n _ _) _) _

private lemma iterAlpha_smul {X : MatrixNormedWithState} {α : X.Carrier → (double X).Carrier}
    (hα : IsUCCS X (double X) α) :
    ∀ (n : ℕ) (c : ℂ) (x : X.Carrier), iterAlpha α n (c • x) = c • iterAlpha α n x
  | 0, c, x => by ext u v; rfl
  | n + 1, c, x => by
    ext u v
    simp only [iterAlpha, Matrix.of_apply, Matrix.smul_apply, hα.2.1]
    exact congrFun (congrFun (iterAlpha_smul hα n _ _) _) _

private lemma iterAlpha_zero {X : MatrixNormedWithState} {α : X.Carrier → (double X).Carrier}
    (hα : IsUCCS X (double X) α) (n : ℕ) : iterAlpha α n 0 = 0 := by
  have h := iterAlpha_smul hα n 0 0
  simpa using h

private lemma iterAlpha_one {X : MatrixNormedWithState} {α : X.Carrier → (double X).Carrier}
    (hα : IsUCCS X (double X) α) :
    ∀ (n : ℕ) (u v : Word n), iterAlpha α n X.one u v = if u = v then X.one else 0
  | 0, u, v => by
    have huv : u = v := Subsingleton.elim u v
    simp [iterAlpha, huv]
  | n + 1, u, v => by
    simp only [iterAlpha, Matrix.of_apply, hα.2.2.1]
    change iterAlpha α n (Matrix.diagonal (fun _ : Fin 2 => X.one) (u 0) (v 0))
      (Fin.tail u) (Fin.tail v) = if u = v then X.one else 0
    by_cases h0 : u 0 = v 0
    · rw [Matrix.diagonal_apply, if_pos h0, iterAlpha_one hα n]
      by_cases ht : Fin.tail u = Fin.tail v
      · have huv : u = v := by
          rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, h0, ht]
        simp [huv]
      · have huv : u ≠ v := fun h => ht (congrArg Fin.tail h)
        simp [ht, huv]
    · rw [Matrix.diagonal_apply, if_neg h0, iterAlpha_zero hα n]
      have huv : u ≠ v := fun h => h0 (congrArg (fun f => f 0) h)
      simp [huv]

private lemma iterAlpha_snoc {X : MatrixNormedWithState} (α : X.Carrier → (double X).Carrier) :
    ∀ (n : ℕ) (x : X.Carrier) (u v : Word n) (a b : Fin 2),
      iterAlpha α (n + 1) x (Fin.snoc u a) (Fin.snoc v b) = α (iterAlpha α n x u v) a b
  | 0, x, u, v, a, b => by
    have ha : (Fin.snoc u a : Word 1) 0 = a := rfl
    have hb : (Fin.snoc v b : Word 1) 0 = b := rfl
    simp [iterAlpha, ha, hb]
  | n + 1, x, u, v, a, b => by
    have hu : (Fin.snoc u a : Word (n + 2)) =
        Fin.cons (u 0) (Fin.snoc (Fin.tail u) a : Word (n + 1)) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    have hv : (Fin.snoc v b : Word (n + 2)) =
        Fin.cons (v 0) (Fin.snoc (Fin.tail v) b : Word (n + 1)) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [hu, hv]
    simp only [iterAlpha, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons]
    exact iterAlpha_snoc α n (α x (u 0) (v 0)) (Fin.tail u) (Fin.tail v) a b

private def prodWordEquiv (k n : ℕ) : Fin k × Word n ≃ Fin (k * 2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp [Word])

private def iterAmp {X : MatrixNormedWithState} (α : X.Carrier → (double X).Carrier)
    {k : ℕ} (n : ℕ) (M : Matrix (Fin k) (Fin k) X.Carrier) :
    Matrix (Fin (k * 2 ^ n)) (Fin (k * 2 ^ n)) X.Carrier :=
  Matrix.of fun i j =>
    let p := (prodWordEquiv k n).symm i
    let q := (prodWordEquiv k n).symm j
    iterAlpha α n (M p.1 q.1) p.2 q.2

private lemma iterAmp_contractive {X : MatrixNormedWithState} (hX : IsUnitalOpSpace X)
    {α : X.Carrier → (double X).Carrier} (hα : IsUCCS X (double X) α) :
    ∀ (n : ℕ) (k : ℕ) (M : Matrix (Fin k) (Fin k) X.Carrier),
      X.matNorm (k * 2 ^ n) (iterAmp α n M) ≤ X.matNorm k M
  | 0, k, M => by
    let e : Fin (k * 2 ^ 0) ≃ Fin k :=
      (prodWordEquiv k 0).symm.trans
        { toFun := fun p => p.1
          invFun := fun i => (i, Fin.elim0)
          left_inv := fun ⟨i, u⟩ => Prod.ext rfl (Subsingleton.elim _ _)
          right_inv := fun _ => rfl }
    have hEQ : iterAmp α 0 M = Matrix.reindex e.symm e.symm M := by
      ext i j
      simp [iterAmp, iterAlpha, e]
    rw [hEQ, opSpace_matNorm_reindex hX e]
  | n + 1, k, M => by
    let stepEquiv : Fin k × Word (n + 1) ≃ Fin (k * 2) × Word n :=
      { toFun := fun p => (finProdFinEquiv (p.1, p.2 0), Fin.tail p.2)
        invFun := fun q =>
          let r := finProdFinEquiv.symm q.1
          (r.1, Fin.cons r.2 q.2)
        left_inv := fun ⟨i, w⟩ => Prod.ext (by simp) (by simp [Fin.cons_self_tail])
        right_inv := fun ⟨idx, u⟩ => Prod.ext (finProdFinEquiv.apply_symm_apply idx) (by simp) }
    let e : Fin (k * 2 ^ (n + 1)) ≃ Fin ((k * 2) * 2 ^ n) :=
      ((prodWordEquiv k (n + 1)).symm.trans stepEquiv).trans (prodWordEquiv (k * 2) n)
    have hEQ : iterAmp α (n + 1) M =
        Matrix.reindex e.symm e.symm (iterAmp α n (flatten2 (M.map α))) := by
      ext i j
      simp only [iterAmp, iterAlpha, flatten2, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, e, stepEquiv, Equiv.trans_apply,
        Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      rfl
    rw [hEQ, opSpace_matNorm_reindex hX e]
    calc
      X.matNorm ((k * 2) * 2 ^ n) (iterAmp α n (flatten2 (M.map α)))
          ≤ X.matNorm (k * 2) (flatten2 (M.map α)) :=
            iterAmp_contractive hX hα n (k * 2) (flatten2 (M.map α))
      _ ≤ X.matNorm k M := hα.2.2.2.2 k M

private lemma finality_compatible (X : MatrixNormedWithState) (hX : IsUnitalOpSpace X)
    (α : X.Carrier → (double X).Carrier) (hα : IsUCCS X (double X) α) :
    ∃! u : X.Carrier → compatibleOpSpace.Carrier,
      IsUCCS X compatibleOpSpace u ∧ ∀ x : X.Carrier, shiftCompat (u x) = doubleMap u (α x) := by
  let obs : X.Carrier → compatibleSubmodule := fun x =>
    ⟨fun n => (iterAlpha α n x).map X.state, by
      refine ⟨fun n => ?_, ?_⟩
      · ext u v
        simp only [partialTrace, Matrix.of_apply, Matrix.map_apply, iterAlpha_snoc, Fin.sum_univ_two]
        have hst := hα.2.2.2.1 (iterAlpha α n x u v)
        exact hst
      · refine ⟨X.matNorm 1 (of1 x), fun n => ?_⟩
        dsimp only
        let e : Word n ≃ Fin (1 * 2 ^ n) :=
          { toFun := fun u => prodWordEquiv 1 n (0, u)
            invFun := fun i => ((prodWordEquiv 1 n).symm i).2
            left_inv := fun u => by simp
            right_inv := fun i => by
              have h0 : ((prodWordEquiv 1 n).symm i).1 = 0 := Subsingleton.elim _ _
              calc
                prodWordEquiv 1 n (0, ((prodWordEquiv 1 n).symm i).2)
                    = prodWordEquiv 1 n ((prodWordEquiv 1 n).symm i) := by rw [← h0]
                _ = i := Equiv.apply_symm_apply _ _ }
        have hEQ : (iterAlpha α n x).map X.state =
            Matrix.reindex e.symm e.symm ((iterAmp α n (of1 x)).map X.state) := by
          ext u v
          simp [iterAmp, of1, e]
        rw [hEQ, l2_opNorm_reindex]
        exact (smith_lemma hX (iterAmp α n (of1 x))).trans
          (iterAmp_contractive hX hα n 1 (of1 x))⟩
  refine ⟨obs, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    simp only [obs, Matrix.add_apply, Matrix.map_apply, iterAlpha_add hα]
    exact hX.2.2.2.2.2.2.2.1 _ _
  · intro c x
    refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    simp only [obs, Matrix.smul_apply, Matrix.map_apply, iterAlpha_smul hα]
    exact hX.2.2.2.2.2.2.2.2.1 _ _
  · refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    simp only [obs, compatibleOpSpace, Matrix.map_apply, iterAlpha_one hα, Matrix.one_apply]
    by_cases huv : u = v
    · simp [huv, hX.2.2.2.2.2.2.2.2.2.1]
    · have h0 : X.state 0 = 0 := by simpa using hX.2.2.2.2.2.2.2.2.1 0 0
      simp [huv, h0]
  · intro x
    rfl
  · intro k M
    refine compatibleNorm_le_of_forall (M.map obs) fun n => ?_
    have hEQ : ampMat (M.map obs) n =
        Matrix.reindex (prodWordEquiv k n).symm (prodWordEquiv k n).symm
          ((iterAmp α n M).map X.state) := by
      ext ⟨i, u⟩ ⟨j, v⟩
      simp [ampMat, obs, iterAmp]
    rw [hEQ, l2_opNorm_reindex]
    exact (smith_lemma hX (iterAmp α n M)).trans (iterAmp_contractive hX hα n k M)
  · intro x
    refine Matrix.ext fun a b => Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    rfl
  · rintro v ⟨hv, hsq⟩
    funext x
    refine Subtype.ext (funext fun n => Matrix.ext fun u w => ?_)
    have hind : ∀ (n : ℕ) (y : X.Carrier) (u w : Word n),
        (v y).val n u w = (obs y).val n u w := by
      intro n
      induction n with
      | zero =>
        intro y u w
        have hu : u = Fin.elim0 := Subsingleton.elim _ _
        have hw : w = Fin.elim0 := Subsingleton.elim _ _
        subst hu; subst hw
        exact hv.2.2.2.1 y
      | succ n ih =>
        intro y u w
        have hstep := congrFun (congrFun (congrArg (fun M => (M (u 0) (w 0)).val n) (hsq y))
          (Fin.tail u)) (Fin.tail w)
        simp only [shiftCompat, firstQubitBlock, doubleMap, Matrix.of_apply,
          Fin.cons_self_tail] at hstep
        have hstep' : (v y).val (n + 1) u w = (v (α y (u 0) (w 0))).val n (Fin.tail u) (Fin.tail w) :=
          hstep
        rw [hstep', ih (α y (u 0) (w 0)) (Fin.tail u) (Fin.tail w)]
        rfl
    exact hind n x u w

/-! ### Section 4: Tensor-product orthonormal basis and finite left multipliers on TracialHilbert -/

private lemma pauliMat_zero : pauliMat 0 = 1 := by
  ext i j
  simp [pauliMat, Matrix.one_apply]

private lemma pauliMat_orthonormal (p q : Fin 4) :
    ((2 : ℂ)⁻¹) * Matrix.trace ((pauliMat p)ᴴ * pauliMat q) = if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;>
    simp [pauliMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma pauliMat_complete (a b a' b' : Fin 2) :
    ((2 : ℂ)⁻¹) * ∑ p : Fin 4, star (pauliMat p a b) * pauliMat p a' b' =
      if a = a' ∧ b = b' then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [pauliMat, Fin.sum_univ_four] <;> norm_num

private lemma basisMat_zero (n : ℕ) : basisMat (0 : Fin n → Fin 4) = 1 := by
  ext u v
  simp only [basisMat, Matrix.of_apply, Pi.zero_apply, pauliMat_zero, Matrix.one_apply]
  by_cases h : u = v
  · subst h
    simp
  · have ⟨j, hj⟩ : ∃ j : Fin n, u j ≠ v j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma basisMat_snoc {n : ℕ} (p : Fin n → Fin 4) (c : Fin 4) (u v : Word (n + 1)) :
    basisMat (Fin.snoc p c) u v =
      basisMat p (Fin.init u) (Fin.init v) * pauliMat c (u (Fin.last n)) (v (Fin.last n)) := by
  simp only [basisMat, Matrix.of_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

private lemma basisMat_embedStep {n : ℕ} (p : Fin n → Fin 4) :
    embedStep (basisMat p) = basisMat (Fin.snoc p 0) := by
  ext u v
  rw [basisMat_snoc]
  simp [embedStep, pauliMat]

private lemma basisMat_apply_snoc {n : ℕ} (p : Fin (n + 1) → Fin 4)
    (u v : Word n) (a b : Fin 2) :
    basisMat p (Fin.snoc u a) (Fin.snoc v b) =
      basisMat (Fin.init p) u v * pauliMat (p (Fin.last n)) a b := by
  simp only [basisMat, Matrix.of_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

private lemma basisMat_orthonormal :
    ∀ {n : ℕ} (p q : Fin n → Fin 4),
      trNormed ((basisMat p)ᴴ * basisMat q) = if p = q then 1 else 0
  | 0, p, q => by
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    simp [trNormed, Matrix.trace, Matrix.diag, Matrix.mul_apply, basisMat]
  | n + 1, p, q => by
    let e : Word n × Fin 2 ≃ Word (n + 1) :=
      { toFun := fun x => Fin.snoc x.1 x.2
        invFun := fun w => (Fin.init w, w (Fin.last n))
        left_inv := fun ⟨u, a⟩ => by simp
        right_inv := fun w => Fin.snoc_init_self w }
    have hp : p = Fin.snoc (Fin.init p) (p (Fin.last n)) := (Fin.snoc_init_self p).symm
    have hq : q = Fin.snoc (Fin.init q) (q (Fin.last n)) := (Fin.snoc_init_self q).symm
    have htr : Matrix.trace ((basisMat p)ᴴ * basisMat q) =
        Matrix.trace ((basisMat (Fin.init p))ᴴ * basisMat (Fin.init q)) *
          Matrix.trace ((pauliMat (p (Fin.last n)))ᴴ * pauliMat (q (Fin.last n))) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hinner : ∀ (u : Word n) (a : Fin 2),
          (∑ w : Word (n + 1), star (basisMat p w (e (u, a))) * basisMat q w (e (u, a))) =
            (∑ w' : Word n, star (basisMat (Fin.init p) w' u) * basisMat (Fin.init q) w' u) *
              (∑ b : Fin 2, star (pauliMat (p (Fin.last n)) b a) * pauliMat (q (Fin.last n)) b a) := by
        intro u a
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
        congr 1 with w'
        rw [Finset.mul_sum]
        congr 1 with b
        dsimp only [e, Equiv.coe_fn_mk]
        rw [basisMat_apply_snoc, basisMat_apply_snoc, star_mul']
        ring
      calc
        ∑ u : Word n, ∑ a : Fin 2, ∑ w : Word (n + 1),
            star (basisMat p w (e (u, a))) * basisMat q w (e (u, a))
            = ∑ u : Word n, ∑ a : Fin 2,
                (∑ w' : Word n, star (basisMat (Fin.init p) w' u) * basisMat (Fin.init q) w' u) *
                  (∑ b : Fin 2, star (pauliMat (p (Fin.last n)) b a) * pauliMat (q (Fin.last n)) b a) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => hinner u a
        _ = (∑ u : Word n, ∑ w' : Word n,
                star (basisMat (Fin.init p) w' u) * basisMat (Fin.init q) w' u) *
              (∑ a : Fin 2, ∑ b : Fin 2,
                star (pauliMat (p (Fin.last n)) b a) * pauliMat (q (Fin.last n)) b a) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    calc
      trNormed ((basisMat p)ᴴ * basisMat q)
          = ((2 : ℂ) ^ (n + 1))⁻¹ * Matrix.trace ((basisMat p)ᴴ * basisMat q) := rfl
      _ = (((2 : ℂ) ^ n)⁻¹ * Matrix.trace ((basisMat (Fin.init p))ᴴ * basisMat (Fin.init q))) *
            (((2 : ℂ)⁻¹) * Matrix.trace ((pauliMat (p (Fin.last n)))ᴴ * pauliMat (q (Fin.last n)))) := by
          rw [htr, pow_succ, mul_inv]
          ring
      _ = (if Fin.init p = Fin.init q then (1 : ℂ) else 0) *
            (if p (Fin.last n) = q (Fin.last n) then 1 else 0) := by
          rw [← trNormed, basisMat_orthonormal (Fin.init p) (Fin.init q), pauliMat_orthonormal]
      _ = if p = q then 1 else 0 := by
          by_cases h1 : Fin.init p = Fin.init q
          · by_cases h2 : p (Fin.last n) = q (Fin.last n)
            · have hpq : p = q := by rw [hp, hq, h1, h2]
              simp [hpq]
            · have hpq : p ≠ q := fun h => h2 (congrArg (fun f => f (Fin.last n)) h)
              simp [h1, h2, hpq]
          · have hpq : p ≠ q := fun h => h1 (congrArg Fin.init h)
            simp [h1, hpq]

private lemma basisMat_complete :
    ∀ {n : ℕ} (u v u' v' : Word n),
      ((2 : ℂ) ^ n)⁻¹ * ∑ p : Fin n → Fin 4, star (basisMat p u v) * basisMat p u' v' =
        if u = u' ∧ v = v' then 1 else 0
  | 0, u, v, u', v' => by
    have hu : u = u' := Subsingleton.elim _ _
    have hv : v = v' := Subsingleton.elim _ _
    simp [basisMat, hu, hv]
  | n + 1, u, v, u', v' => by
    let e : (Fin n → Fin 4) × Fin 4 ≃ (Fin (n + 1) → Fin 4) :=
      { toFun := fun x => Fin.snoc x.1 x.2
        invFun := fun p => (Fin.init p, p (Fin.last n))
        left_inv := fun ⟨p, c⟩ => by simp
        right_inv := fun p => Fin.snoc_init_self p }
    have hsum : ∑ p : Fin (n + 1) → Fin 4, star (basisMat p u v) * basisMat p u' v' =
        (∑ p : Fin n → Fin 4, star (basisMat p (Fin.init u) (Fin.init v)) *
          basisMat p (Fin.init u') (Fin.init v')) *
          (∑ c : Fin 4, star (pauliMat c (u (Fin.last n)) (v (Fin.last n))) *
            pauliMat c (u' (Fin.last n)) (v' (Fin.last n))) := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
      congr 1 with p
      rw [Finset.mul_sum]
      congr 1 with c
      simp only [e, Equiv.coe_fn_mk, basisMat_snoc, star_mul']
      ring
    calc
      ((2 : ℂ) ^ (n + 1))⁻¹ * ∑ p : Fin (n + 1) → Fin 4, star (basisMat p u v) * basisMat p u' v'
          = (((2 : ℂ) ^ n)⁻¹ * ∑ p : Fin n → Fin 4,
              star (basisMat p (Fin.init u) (Fin.init v)) * basisMat p (Fin.init u') (Fin.init v')) *
            (((2 : ℂ)⁻¹) * ∑ c : Fin 4,
              star (pauliMat c (u (Fin.last n)) (v (Fin.last n))) *
                pauliMat c (u' (Fin.last n)) (v' (Fin.last n))) := by
          rw [hsum, pow_succ, mul_inv]
          ring
      _ = (if Fin.init u = Fin.init u' ∧ Fin.init v = Fin.init v' then (1 : ℂ) else 0) *
            (if u (Fin.last n) = u' (Fin.last n) ∧ v (Fin.last n) = v' (Fin.last n) then 1 else 0) := by
          rw [basisMat_complete, pauliMat_complete]
      _ = if u = u' ∧ v = v' then 1 else 0 := by
          by_cases h : u = u' ∧ v = v'
          · rcases h with ⟨rfl, rfl⟩
            simp
          · simp only [h, ↓reduceIte]
            by_cases h1 : Fin.init u = Fin.init u' ∧ Fin.init v = Fin.init v'
            · by_cases h2 : u (Fin.last n) = u' (Fin.last n) ∧ v (Fin.last n) = v' (Fin.last n)
              · exfalso
                apply h
                exact ⟨by rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self u', h1.1, h2.1],
                  by rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self v', h1.2, h2.2]⟩
              · simp [h1, h2]
            · simp [h1]

private lemma basisMat_expand {n : ℕ} (A : Mat2 n) :
    A = ∑ p : Fin n → Fin 4, trNormed ((basisMat p)ᴴ * A) • basisMat p := by
  ext u' v'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trNormed, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  calc
    A u' v' = ∑ u : Word n, ∑ v : Word n,
        (if u = u' ∧ v = v' then (1 : ℂ) else 0) * A u v := by
      rw [Finset.sum_eq_single u']
      · rw [Finset.sum_eq_single v']
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu; simp [hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    _ = ∑ u : Word n, ∑ v : Word n,
          (((2 : ℂ) ^ n)⁻¹ * ∑ p : Fin n → Fin 4, star (basisMat p u v) * basisMat p u' v') *
            A u v := by
      congr 1 with u
      congr 1 with v
      rw [basisMat_complete]
    _ = ∑ p : Fin n → Fin 4,
          (((2 : ℂ) ^ n)⁻¹ * ∑ v : Word n, ∑ u : Word n, star (basisMat p u v) * A u v) *
            basisMat p u' v' := by
      have h1 : ∀ u v : Word n,
          (((2 : ℂ) ^ n)⁻¹ * ∑ p : Fin n → Fin 4, star (basisMat p u v) * basisMat p u' v') *
              A u v =
            ∑ p : Fin n → Fin 4,
              ((2 : ℂ) ^ n)⁻¹ * (star (basisMat p u v) * (basisMat p u' v' * A u v)) := by
        intro u v
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring
      calc
        ∑ u : Word n, ∑ v : Word n,
              (((2 : ℂ) ^ n)⁻¹ * ∑ p : Fin n → Fin 4, star (basisMat p u v) * basisMat p u' v') *
                A u v
            = ∑ u : Word n, ∑ v : Word n, ∑ p : Fin n → Fin 4,
                ((2 : ℂ) ^ n)⁻¹ * (star (basisMat p u v) * (basisMat p u' v' * A u v)) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h1 u v
        _ = ∑ v : Word n, ∑ u : Word n, ∑ p : Fin n → Fin 4,
              ((2 : ℂ) ^ n)⁻¹ * (star (basisMat p u v) * (basisMat p u' v' * A u v)) :=
              Finset.sum_comm
        _ = ∑ v : Word n, ∑ p : Fin n → Fin 4, ∑ u : Word n,
                ((2 : ℂ) ^ n)⁻¹ * (star (basisMat p u v) * (basisMat p u' v' * A u v)) := by
              congr 1 with v
              exact Finset.sum_comm
        _ = ∑ p : Fin n → Fin 4, ∑ v : Word n, ∑ u : Word n,
              ((2 : ℂ) ^ n)⁻¹ * (star (basisMat p u v) * (basisMat p u' v' * A u v)) :=
              Finset.sum_comm
        _ = ∑ p : Fin n → Fin 4, ∑ v : Word n, ∑ u : Word n,
              ((2 : ℂ) ^ n)⁻¹ * (star (basisMat p u v) * A u v * basisMat p u' v') := by
              congr 1 with p; congr 1 with v; congr 1 with u; ring
        _ = ∑ p : Fin n → Fin 4,
              (((2 : ℂ) ^ n)⁻¹ * ∑ v : Word n, ∑ u : Word n, star (basisMat p u v) * A u v) *
                basisMat p u' v' := by
              congr 1 with p
              rw [Finset.mul_sum, Finset.sum_mul]
              congr 1 with v
              rw [Finset.mul_sum, Finset.sum_mul]
              congr 1 with u
              ring

private lemma trNormed_add {n : ℕ} (A B : Mat2 n) :
    trNormed (A + B) = trNormed A + trNormed B := by
  simp [trNormed, mul_add]

private lemma trNormed_smul {n : ℕ} (c : ℂ) (A : Mat2 n) :
    trNormed (c • A) = c * trNormed A := by
  simp [trNormed, mul_left_comm]

private lemma trNormed_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Mat2 n) :
    trNormed (∑ i ∈ s, f i) = ∑ i ∈ s, trNormed (f i) := by
  simp [trNormed, Finset.mul_sum]

private lemma trNormed_mul_comm {n : ℕ} (A B : Mat2 n) :
    trNormed (A * B) = trNormed (B * A) := by
  rw [trNormed, trNormed, Matrix.trace_mul_comm]

private lemma trNormed_conjTranspose {n : ℕ} (A : Mat2 n) :
    trNormed (Aᴴ) = star (trNormed A) := by
  simp only [trNormed, Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_mul',
    star_inv₀, star_pow]
  have h2 : star (2 : ℂ) = 2 := by simp
  rw [h2, star_sum, mul_comm]

private lemma trNormed_one (n : ℕ) : trNormed (1 : Mat2 n) = 1 := by
  simp [trNormed, Matrix.trace_one, Word]

private lemma trNormed_embedStep {n : ℕ} (A : Mat2 n) :
    trNormed (embedStep A) = trNormed A := by
  let e : Word n × Fin 2 ≃ Word (n + 1) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last n))
      left_inv := fun ⟨u, a⟩ => by simp
      right_inv := fun w => Fin.snoc_init_self w }
  simp only [trNormed, Matrix.trace, Matrix.diag]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, embedStep, Matrix.of_apply, Fin.snoc_last, ↓reduceIte,
    Fin.init_snoc, Fin.sum_univ_two, pow_succ, mul_inv]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hsum : ∑ x : Word n, (A x x + A x x) = 2 * ∑ x : Word n, A x x := by
    rw [Finset.mul_sum]
    congr 1 with x
    ring
  rw [hsum]
  field_simp [h2]

private lemma embedStep_mul {n : ℕ} (A B : Mat2 n) :
    embedStep (A * B) = embedStep A * embedStep B := by
  ext u v
  let e : Word n × Fin 2 ≃ Word (n + 1) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last n))
      left_inv := fun ⟨u, a⟩ => by simp
      right_inv := fun w => Fin.snoc_init_self w }
  simp only [embedStep, Matrix.of_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.init_snoc]
  by_cases h : u (Fin.last n) = v (Fin.last n)
  · simp [h, Finset.sum_ite_eq']
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun c _ => ?_).symm
    by_cases hc : u (Fin.last n) = c
    · subst hc
      simp [h]
    · simp [hc]

private lemma embedStep_conjTranspose {n : ℕ} (A : Mat2 n) :
    embedStep (Aᴴ) = (embedStep A)ᴴ := by
  ext u v
  simp only [embedStep, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases h : u (Fin.last n) = v (Fin.last n)
  · simp [h]
  · have h' : v (Fin.last n) ≠ u (Fin.last n) := Ne.symm h
    simp [h, h']

private lemma embedStep_add {n : ℕ} (A B : Mat2 n) :
    embedStep (A + B) = embedStep A + embedStep B := by
  ext u v
  by_cases h : u (Fin.last n) = v (Fin.last n) <;> simp [embedStep, h]

private lemma embedStep_smul {n : ℕ} (c : ℂ) (A : Mat2 n) :
    embedStep (c • A) = c • embedStep A := by
  ext u v
  by_cases h : u (Fin.last n) = v (Fin.last n) <;> simp [embedStep, h]

private lemma embedStep_one (n : ℕ) : embedStep (1 : Mat2 n) = 1 := by
  ext u v
  simp only [embedStep, Matrix.of_apply, Matrix.one_apply]
  by_cases h : u (Fin.last n) = v (Fin.last n)
  · by_cases hi : Fin.init u = Fin.init v
    · have huv : u = v := by
        rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, hi, h]
      simp [huv]
    · have huv : u ≠ v := fun heq => hi (congrArg Fin.init heq)
      simp [h, hi, huv]
  · have huv : u ≠ v := fun heq => h (congrArg (fun f => f (Fin.last n)) heq)
    simp [h, huv]

private lemma partialTrace_bimodule {n : ℕ} (A : Mat2 n) (X : Mat2 (n + 1)) (B : Mat2 n) :
    partialTrace (embedStep A * X * embedStep B) = A * partialTrace X * B := by
  ext u v
  let e : Word n × Fin 2 ≃ Word (n + 1) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last n))
      left_inv := fun ⟨u, a⟩ => by simp
      right_inv := fun w => Fin.snoc_init_self w }
  simp only [partialTrace, Matrix.of_apply, Matrix.mul_apply, embedStep]
  have hterm : ∀ c : Fin 2,
      (∑ x : Word (n + 1),
          (∑ y : Word (n + 1),
              (if (Fin.snoc u c : Word (n + 1)) (Fin.last n) = y (Fin.last n) then
                A (Fin.init (Fin.snoc u c : Word (n + 1))) (Fin.init y) else 0) * X y x) *
            (if x (Fin.last n) = (Fin.snoc v c : Word (n + 1)) (Fin.last n) then
              B (Fin.init x) (Fin.init (Fin.snoc v c : Word (n + 1))) else 0)) =
        ∑ x' : Word n, (∑ y' : Word n, A u y' * X (Fin.snoc y' c) (Fin.snoc x' c)) * B x' v := by
    intro c
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.init_snoc]
    have h1 : ∀ (x' : Word n) (d : Fin 2),
        (∑ y : Word (n + 1),
            (if c = y (Fin.last n) then A u (Fin.init y) else 0) * X y (Fin.snoc x' d)) *
          (if d = c then B x' v else 0) =
        if d = c then (∑ y' : Word n, A u y' * X (Fin.snoc y' c) (Fin.snoc x' c)) * B x' v else 0 := by
      intro x' d
      by_cases hd : d = c
      · subst hd
        simp only [↓reduceIte]
        congr 1
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        simp [e, Finset.sum_ite_eq]
      · simp [hd]
    simp_rw [h1]
    simp [Finset.sum_ite_eq']
  simp_rw [hterm]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1 with x'
  rw [Finset.sum_comm]
  congr 1 with y'
  congr 1 with c
  ring

private lemma trNormed_partialTrace {n : ℕ} (X : Mat2 (n + 1)) :
    trNormed (partialTrace X) = trNormed X := by
  let e : Word n × Fin 2 ≃ Word (n + 1) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun w => (Fin.init w, w (Fin.last n))
      left_inv := fun ⟨u, a⟩ => by simp
      right_inv := fun w => Fin.snoc_init_self w }
  simp only [trNormed, partialTrace, Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, ← Finset.mul_sum, pow_succ, mul_inv]
  simp only [e, Equiv.coe_fn_mk]
  ring

private lemma trNormed_parseval {n : ℕ} (A B : Mat2 n) :
    trNormed (Aᴴ * B) =
      ∑ p : Fin n → Fin 4, star (trNormed ((basisMat p)ᴴ * A)) * trNormed ((basisMat p)ᴴ * B) := by
  conv_lhs => rw [basisMat_expand A, basisMat_expand B]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, trNormed_sum, trNormed_smul, basisMat_orthonormal]
  congr 1 with p
  rw [Finset.sum_eq_single p]
  · simp [mul_comm]
  · intro q _ hqp
    simp [hqp]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma trNormed_self_sq_re {n : ℕ} (A : Mat2 n) :
    (trNormed (Aᴴ * A)).re = ((2 : ℝ) ^ n)⁻¹ * ∑ v : Word n, ∑ u : Word n, ‖A u v‖ ^ 2 := by
  have h1 : trNormed (Aᴴ * A) =
      (((2 : ℝ) ^ n)⁻¹ * ∑ v : Word n, ∑ u : Word n, ‖A u v‖ ^ 2 : ℝ) := by
    simp only [trNormed, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_sum]
    congr 1
    congr 1 with v
    congr 1 with u
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp
  rw [h1, Complex.ofReal_re]

private lemma sum_coeff_sq_eq {n : ℕ} (A : Mat2 n) :
    ∑ p : Fin n → Fin 4, ‖trNormed ((basisMat p)ᴴ * A)‖ ^ 2 = (trNormed (Aᴴ * A)).re := by
  have h := congrArg Complex.re (trNormed_parseval A A)
  rw [h, Complex.re_sum]
  congr 1 with p
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma sum_coeff_sq_block_mul_le {k n : ℕ}
    (M : Matrix (Fin k) (Fin k) (Mat2 n)) (B : Fin k → Mat2 n) :
    ∑ i : Fin k, ∑ p : Fin n → Fin 4, ‖trNormed ((basisMat p)ᴴ * (∑ j : Fin k, M i j * B j))‖ ^ 2 ≤
      ‖ampMatRaw M‖ ^ 2 * ∑ j : Fin k, ∑ p : Fin n → Fin 4, ‖trNormed ((basisMat p)ᴴ * B j)‖ ^ 2 := by
  simp_rw [sum_coeff_sq_eq, trNormed_self_sq_re, ← Finset.mul_sum]
  have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
  rw [← mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hnonneg
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin k))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  let xv : Fin k × Word n → ℂ := fun q => B q.1 q.2 v
  have hmv : ∀ (i : Fin k) (u : Word n),
      (ampMatRaw M *ᵥ xv) (i, u) = (∑ j : Fin k, M i j * B j) u v := by
    intro i u
    simp [Matrix.mulVec, dotProduct, ampMatRaw, xv, Fintype.sum_prod_type, Matrix.sum_apply,
      Matrix.mul_apply]
  have h := sum_sq_mulVec_le (ampMatRaw M) xv
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa [hmv, xv] using h

private lemma sum_coeff_sq_mul_le {n : ℕ} (A B : Mat2 n) :
    ∑ p : Fin n → Fin 4, ‖trNormed ((basisMat p)ᴴ * (A * B))‖ ^ 2 ≤
      ‖A‖ ^ 2 * ∑ p : Fin n → Fin 4, ‖trNormed ((basisMat p)ᴴ * B)‖ ^ 2 := by
  have h := sum_coeff_sq_block_mul_le (of1 A) (fun _ => B)
  have hamp : ‖ampMatRaw (of1 A)‖ = ‖A‖ := by
    let e : Word n ≃ Fin 1 × Word n :=
      { toFun := fun u => (0, u)
        invFun := fun p => p.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨i, u⟩ => by fin_cases i; rfl }
    have hEQ : ampMatRaw (of1 A) = Matrix.reindex e e A := by
      ext ⟨i, u⟩ ⟨j, v⟩
      fin_cases i; fin_cases j; rfl
    rw [hEQ, l2_opNorm_reindex]
  rw [hamp] at h
  simpa [of1] using h

/-- Prefix/suffix helpers for `PauliIndex = ℕ →₀ Fin 4`. -/
private abbrev Suffix (n : ℕ) := { r : PauliIndex // ∀ m < n, r m = 0 }

private lemma replacePrefix_apply_lt {n : ℕ} (q : Fin n → Fin 4) (s : PauliIndex)
    {m : ℕ} (hm : m < n) : replacePrefix n q s m = q ⟨m, hm⟩ := by
  simp only [replacePrefix, Finsupp.add_apply,
    Finsupp.filter_apply_neg (p := fun m => n ≤ m) s (not_le.mpr hm),
    zero_add, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single ⟨m, hm⟩]
  · simp
  · intro i _ hne
    have hval : i.val ≠ m := fun h => hne (Fin.ext h)
    simp [hval]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma replacePrefix_apply_ge {n : ℕ} (q : Fin n → Fin 4) (s : PauliIndex)
    {m : ℕ} (hm : n ≤ m) : replacePrefix n q s m = s m := by
  simp only [replacePrefix, Finsupp.add_apply,
    Finsupp.filter_apply_pos (p := fun m => n ≤ m) s hm,
    Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h0 : ∑ i : Fin n, (if i.val = m then q i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have hne : i.val ≠ m := ne_of_lt (lt_of_lt_of_le i.isLt hm)
      simp [hne]
  rw [h0, add_zero]

private lemma prefixOf_replacePrefix {n : ℕ} (q : Fin n → Fin 4) (s : PauliIndex) :
    prefixOf n (replacePrefix n q s) = q := by
  funext i
  exact replacePrefix_apply_lt q s i.isLt

private lemma replacePrefix_prefixOf {n : ℕ} (s : PauliIndex) :
    replacePrefix n (prefixOf n s) s = s := by
  refine Finsupp.ext fun m => ?_
  by_cases hm : m < n
  · exact replacePrefix_apply_lt (prefixOf n s) s hm
  · exact replacePrefix_apply_ge (prefixOf n s) s (not_lt.mp hm)

private lemma replacePrefix_replacePrefix {n : ℕ} (q₁ q₂ : Fin n → Fin 4) (s : PauliIndex) :
    replacePrefix n q₁ (replacePrefix n q₂ s) = replacePrefix n q₁ s := by
  refine Finsupp.ext fun m => ?_
  by_cases hm : m < n
  · rw [replacePrefix_apply_lt _ _ hm, replacePrefix_apply_lt _ _ hm]
  · have hge := not_lt.mp hm
    rw [replacePrefix_apply_ge _ _ hge, replacePrefix_apply_ge _ _ hge,
      replacePrefix_apply_ge _ _ hge]

private def suffixOf (n : ℕ) (s : PauliIndex) : Suffix n :=
  ⟨s.filter (fun m => n ≤ m), fun _m hm =>
    Finsupp.filter_apply_neg (p := fun m => n ≤ m) s (not_le.mpr hm)⟩

private def joinIdx (n : ℕ) (q : Fin n → Fin 4) (r : Suffix n) : PauliIndex :=
  replacePrefix n q r.val

private def splitEquiv (n : ℕ) : PauliIndex ≃ (Fin n → Fin 4) × Suffix n where
  toFun s := (prefixOf n s, suffixOf n s)
  invFun p := joinIdx n p.1 p.2
  left_inv s := by
    refine Finsupp.ext fun m => ?_
    by_cases hm : m < n
    · exact replacePrefix_apply_lt _ _ hm
    · have hge := not_lt.mp hm
      dsimp only [joinIdx]
      rw [replacePrefix_apply_ge _ _ hge]
      exact Finsupp.filter_apply_pos (p := fun m => n ≤ m) s hge
  right_inv := fun ⟨q, r⟩ => by
    refine Prod.ext (prefixOf_replacePrefix q r.val) (Subtype.ext (Finsupp.ext fun m => ?_))
    by_cases hm : m < n
    · simp only [suffixOf, Finsupp.filter_apply_neg (p := fun m => n ≤ m) _ (not_le.mpr hm),
        r.property m hm]
    · have hge := not_lt.mp hm
      simp only [suffixOf, Finsupp.filter_apply_pos (p := fun m => n ≤ m) _ hge, joinIdx,
        replacePrefix_apply_ge _ _ hge]

private lemma suffixOf_replacePrefix {n : ℕ} (q : Fin n → Fin 4) (s : PauliIndex) :
    suffixOf n (replacePrefix n q s) = suffixOf n s := by
  refine Subtype.ext (Finsupp.ext fun m => ?_)
  by_cases hm : m < n
  · simp only [suffixOf, Finsupp.filter_apply_neg (p := fun m => n ≤ m) _ (not_le.mpr hm)]
  · have hge := not_lt.mp hm
    simp only [suffixOf, Finsupp.filter_apply_pos (p := fun m => n ≤ m) _ hge,
      replacePrefix_apply_ge _ _ hge]

private lemma replacePrefix_eq_joinIdx {n : ℕ} (q : Fin n → Fin 4) (s : PauliIndex) :
    replacePrefix n q s = joinIdx n q (suffixOf n s) := by
  refine Finsupp.ext fun m => ?_
  by_cases hm : m < n
  · dsimp only [joinIdx]
    rw [replacePrefix_apply_lt _ _ hm, replacePrefix_apply_lt _ _ hm]
  · have hge := not_lt.mp hm
    dsimp only [joinIdx]
    rw [replacePrefix_apply_ge _ _ hge, replacePrefix_apply_ge _ _ hge]
    exact (Finsupp.filter_apply_pos (p := fun m => n ≤ m) s hge).symm

private lemma joinIdx_injective_right (n : ℕ) (q : Fin n → Fin 4) :
    Function.Injective (fun r : Suffix n => joinIdx n q r) := by
  intro r₁ r₂ h
  refine Subtype.ext (Finsupp.ext fun m => ?_)
  by_cases hm : m < n
  · rw [r₁.property m hm, r₂.property m hm]
  · have hge := not_lt.mp hm
    have hm' := congrArg (fun f : PauliIndex => f m) h
    dsimp only [joinIdx] at hm'
    rw [replacePrefix_apply_ge _ _ hge, replacePrefix_apply_ge _ _ hge] at hm'
    exact hm'

private lemma joinIdx_injective (n : ℕ) :
    Function.Injective (fun p : (Fin n → Fin 4) × Suffix n => joinIdx n p.1 p.2) := by
  rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ h
  have hq : q₁ = q₂ := by
    have h1 := congrArg (prefixOf n) h
    dsimp only [joinIdx] at h1
    rwa [prefixOf_replacePrefix, prefixOf_replacePrefix] at h1
  subst hq
  exact Prod.ext rfl (joinIdx_injective_right n q₁ h)

private lemma summable_joinIdx_right (n : ℕ) {g : PauliIndex → ℝ} (hg : Summable g)
    (q : Fin n → Fin 4) : Summable (fun r : Suffix n => g (joinIdx n q r)) :=
  hg.comp_injective (joinIdx_injective_right n q)

private lemma summable_sum_joinIdx (n : ℕ) (g : PauliIndex → ℝ) (hg : Summable g) :
    Summable (fun r : Suffix n => ∑ q : Fin n → Fin 4, g (joinIdx n q r)) :=
  summable_sum fun q _ => summable_joinIdx_right n hg q

private lemma tsum_pauli_eq_tsum_suffix (n : ℕ) {g : PauliIndex → ℝ} (hg : Summable g) :
    ∑' s : PauliIndex, g s = ∑' r : Suffix n, ∑ q : Fin n → Fin 4, g (joinIdx n q r) := by
  have hprod : Summable (fun p : (Fin n → Fin 4) × Suffix n => g (joinIdx n p.1 p.2)) :=
    hg.comp_injective (joinIdx_injective n)
  rw [← (splitEquiv n).symm.tsum_eq]
  change ∑' p : (Fin n → Fin 4) × Suffix n, g (joinIdx n p.1 p.2) = _
  rw [hprod.tsum_prod' (fun q => summable_joinIdx_right n hg q)]
  rw [tsum_fintype, ← Summable.tsum_finsetSum (fun q _ => summable_joinIdx_right n hg q)]

private lemma lp_norm_sq_eq_tsum (f : TracialHilbert) :
    ‖f‖ ^ 2 = ∑' s : PauliIndex, ‖f s‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  simpa using h

private lemma lp_summable_sq (f : TracialHilbert) : Summable (fun s : PauliIndex => ‖f s‖ ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp f.property
  simpa using h

/-- Raw coordinate formula for left multiplication by `A : Mat2 n` on `TracialHilbert`. -/
private def leftMulFun {n : ℕ} (A : Mat2 n) (f : TracialHilbert) (s : PauliIndex) : ℂ :=
  ∑ p : Fin n → Fin 4,
    trNormed ((basisMat (prefixOf n s))ᴴ * A * basisMat p) * f (replacePrefix n p s)

private lemma summable_fintype_prod {α β : Type*} [Fintype α] (g : α → β → ℝ)
    (hnn : ∀ a b, 0 ≤ g a b) (hg : ∀ a, Summable (g a)) :
    Summable (fun p : α × β => g p.1 p.2) :=
  (summable_prod_of_nonneg (f := fun p : α × β => g p.1 p.2) (fun p => hnn p.1 p.2)).mpr
    ⟨hg, Summable.of_finite⟩

private lemma leftMulFun_memℓp_and_bound {n : ℕ} (A : Mat2 n) (f : TracialHilbert) :
    Memℓp (leftMulFun A f) 2 ∧ ∑' s : PauliIndex, ‖leftMulFun A f s‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖f‖ ^ 2 := by
  have hf_sum : Summable (fun s : PauliIndex => ‖f s‖ ^ 2) := lp_summable_sq f
  have hf_r : Summable (fun r : Suffix n => ∑ p : Fin n → Fin 4, ‖f (joinIdx n p r)‖ ^ 2) :=
    summable_sum_joinIdx n (fun s => ‖f s‖ ^ 2) hf_sum
  have hslice : ∀ r : Suffix n,
      ∑ q : Fin n → Fin 4, ‖leftMulFun A f (joinIdx n q r)‖ ^ 2 ≤
        ‖A‖ ^ 2 * ∑ p : Fin n → Fin 4, ‖f (joinIdx n p r)‖ ^ 2 := by
    intro r
    let B : Mat2 n := ∑ p : Fin n → Fin 4, f (joinIdx n p r) • basisMat p
    have hcoeffB : ∀ p : Fin n → Fin 4, trNormed ((basisMat p)ᴴ * B) = f (joinIdx n p r) := by
      intro p
      simp only [B, Matrix.mul_sum, Matrix.mul_smul, trNormed_sum, trNormed_smul,
        basisMat_orthonormal]
      simp
    have hcoeffAB : ∀ q : Fin n → Fin 4,
        leftMulFun A f (joinIdx n q r) = trNormed ((basisMat q)ᴴ * (A * B)) := by
      intro q
      simp only [leftMulFun, B, Matrix.mul_sum, Matrix.mul_smul, trNormed_sum, trNormed_smul,
        joinIdx, prefixOf_replacePrefix, replacePrefix_replacePrefix, Matrix.mul_assoc]
      congr 1 with p
      ring
    simp_rw [hcoeffAB, ← hcoeffB]
    exact sum_coeff_sq_mul_le A B
  have hg_r : Summable (fun r : Suffix n => ∑ q : Fin n → Fin 4, ‖leftMulFun A f (joinIdx n q r)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _) hslice
      (hf_r.mul_left (‖A‖ ^ 2))
  have hg_q : ∀ q : Fin n → Fin 4, Summable (fun r : Suffix n => ‖leftMulFun A f (joinIdx n q r)‖ ^ 2) :=
    fun q => Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun r => Finset.single_le_sum (f := fun q' => ‖leftMulFun A f (joinIdx n q' r)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ q)) hg_r
  have hg_prod : Summable (fun p : (Fin n → Fin 4) × Suffix n =>
      ‖leftMulFun A f (joinIdx n p.1 p.2)‖ ^ 2) :=
    summable_fintype_prod (fun q r => ‖leftMulFun A f (joinIdx n q r)‖ ^ 2)
      (fun _ _ => sq_nonneg _) hg_q
  have hg_sum : Summable (fun s : PauliIndex => ‖leftMulFun A f s‖ ^ 2) :=
    ((splitEquiv n).symm.summable_iff (f := fun s : PauliIndex => ‖leftMulFun A f s‖ ^ 2)).mp hg_prod
  have hmem : Memℓp (leftMulFun A f) 2 :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using hg_sum)
  have hbound : ∑' s : PauliIndex, ‖leftMulFun A f s‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖f‖ ^ 2 := by
    rw [tsum_pauli_eq_tsum_suffix n hg_sum, lp_norm_sq_eq_tsum, tsum_pauli_eq_tsum_suffix n hf_sum,
      ← tsum_mul_left]
    exact Summable.tsum_le_tsum hslice hg_r (hf_r.mul_left (‖A‖ ^ 2))
  exact ⟨hmem, hbound⟩

/-- Bounded left-multiplication operator L_A on `TracialHilbert`. -/
private def leftMulOp {n : ℕ} (A : Mat2 n) : TracialHilbert →L[ℂ] TracialHilbert :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨leftMulFun A f, (leftMulFun_memℓp_and_bound A f).1⟩
      map_add' := fun f g => by
        ext s
        simp only [leftMulFun, lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext s
        simp only [leftMulFun, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        congr 1 with p
        ring }
    ‖A‖
    (fun f => by
      let y : TracialHilbert := ⟨leftMulFun A f, (leftMulFun_memℓp_and_bound A f).1⟩
      have hsq : ‖y‖ ^ 2 ≤ (‖A‖ * ‖f‖) ^ 2 := by
        rw [lp_norm_sq_eq_tsum y, mul_pow]
        exact (leftMulFun_memℓp_and_bound A f).2
      exact (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (norm_nonneg A) (norm_nonneg f))).mp hsq)

private lemma leftMulOp_apply {n : ℕ} (A : Mat2 n) (f : TracialHilbert) (s : PauliIndex) :
    (leftMulOp A f) s = leftMulFun A f s := rfl

private lemma isLeftMulOp_leftMulOp {n : ℕ} (A : Mat2 n) : IsLeftMulOp A (leftMulOp A) := by
  intro s
  ext t
  simp only [leftMulOp_apply, leftMulFun, lp.single_apply]
  have hsum_rhs : ((∑ q : Fin n → Fin 4,
      trNormed ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) •
        lp.single 2 (replacePrefix n q s) (1 : ℂ) : TracialHilbert)) t =
      ∑ q : Fin n → Fin 4,
        trNormed ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) *
          if replacePrefix n q s = t then (1 : ℂ) else 0 := by
    have hcoe := congrFun (lp.coeFn_sum (fun q : Fin n → Fin 4 =>
      trNormed ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) •
        (lp.single 2 (replacePrefix n q s) (1 : ℂ) : TracialHilbert)) Finset.univ) t
    rw [hcoe, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [lp.single_apply, Pi.single_apply, eq_comm]
  rw [hsum_rhs]
  by_cases hsuf : suffixOf n t = suffixOf n s
  · have h1 : ∀ p : Fin n → Fin 4, replacePrefix n p t = s ↔ p = prefixOf n s := by
      intro p
      rw [replacePrefix_eq_joinIdx, hsuf, ← replacePrefix_eq_joinIdx]
      constructor
      · intro h
        simpa [prefixOf_replacePrefix] using congrArg (prefixOf n) h
      · intro h
        rw [h, replacePrefix_prefixOf]
    have h2 : ∀ q : Fin n → Fin 4, replacePrefix n q s = t ↔ q = prefixOf n t := by
      intro q
      rw [replacePrefix_eq_joinIdx, ← hsuf, ← replacePrefix_eq_joinIdx]
      constructor
      · intro h
        simpa [prefixOf_replacePrefix] using congrArg (prefixOf n) h
      · intro h
        rw [h, replacePrefix_prefixOf]
    simp only [Pi.single_apply, h1, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  · have h1 : ∀ p : Fin n → Fin 4, replacePrefix n p t ≠ s := by
      intro p h
      apply hsuf
      have h' := congrArg (suffixOf n) h
      rw [suffixOf_replacePrefix] at h'
      exact h'
    have h2 : ∀ q : Fin n → Fin 4, replacePrefix n q s ≠ t := by
      intro q h
      apply hsuf
      have h' := congrArg (suffixOf n) h
      rw [suffixOf_replacePrefix] at h'
      exact h'.symm
    simp [h1, h2]

private lemma leftMulOp_single {n : ℕ} (A : Mat2 n) (s : PauliIndex) :
    leftMulOp A (lp.single 2 s 1) =
      ∑ q : Fin n → Fin 4,
        trNormed ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) •
          lp.single 2 (replacePrefix n q s) 1 :=
  isLeftMulOp_leftMulOp A s

private lemma clm_ext_single {S T : TracialHilbert →L[ℂ] TracialHilbert}
    (h : ∀ s : PauliIndex, S (lp.single 2 s 1) = T (lp.single 2 s 1)) : S = T := by
  refine ContinuousLinearMap.ext fun f => ?_
  have hsum : HasSum (fun s : PauliIndex => f s • lp.single 2 s (1 : ℂ)) f := by
    have h1 := lp.hasSum_single ENNReal.ofNat_ne_top f
    refine h1.congr_fun fun s => ?_
    ext t
    by_cases hts : t = s
    · subst hts; simp [lp.single_apply]
    · simp [lp.single_apply, Pi.single_eq_of_ne hts]
  have hS : HasSum (fun s : PauliIndex => f s • S (lp.single 2 s 1)) (S f) := by
    simpa [map_smul] using S.hasSum hsum
  have hT : HasSum (fun s : PauliIndex => f s • T (lp.single 2 s 1)) (T f) := by
    simpa [map_smul] using T.hasSum hsum
  have hEq : (fun s : PauliIndex => f s • S (lp.single 2 s 1)) =
      (fun s : PauliIndex => f s • T (lp.single 2 s 1)) := by
    funext s
    rw [h s]
  rw [hEq] at hS
  exact hS.unique hT

private lemma clm_ext_inner_single {S T : TracialHilbert →L[ℂ] TracialHilbert}
    (h : ∀ s t : PauliIndex,
      inner ℂ (lp.single 2 s 1) (S (lp.single 2 t 1)) =
        inner ℂ (lp.single 2 s 1) (T (lp.single 2 t 1))) : S = T := by
  refine clm_ext_single fun t => ?_
  ext s
  have h1 := h s t
  simp only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at h1
  exact h1

private lemma isLeftMulOp_unique {n : ℕ} {A : Mat2 n} {T : TracialHilbert →L[ℂ] TracialHilbert}
    (hT : IsLeftMulOp A T) : T = leftMulOp A :=
  clm_ext_single fun s => (hT s).trans (isLeftMulOp_leftMulOp A s).symm

private lemma leftMulOp_cast {a b : ℕ} (h : a = b) (A : Mat2 a) :
    leftMulOp (cast (congrArg Mat2 h) A) = leftMulOp A := by
  subst h; rfl

private lemma leftMulOp_one (n : ℕ) : leftMulOp (1 : Mat2 n) = 1 := by
  refine clm_ext_single fun s => ?_
  rw [leftMulOp_single]
  simp only [Matrix.mul_one, basisMat_orthonormal, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, replacePrefix_prefixOf]
  rfl

private lemma leftMulOp_add {n : ℕ} (A B : Mat2 n) :
    leftMulOp (A + B) = leftMulOp A + leftMulOp B := by
  refine clm_ext_single fun s => ?_
  simp only [add_apply, leftMulOp_single, Matrix.mul_add, Matrix.add_mul,
    trNormed_add, add_smul, Finset.sum_add_distrib]

private lemma leftMulOp_smul {n : ℕ} (c : ℂ) (A : Mat2 n) :
    leftMulOp (c • A) = c • leftMulOp A := by
  refine clm_ext_single fun s => ?_
  simp only [smul_apply, leftMulOp_single, Matrix.mul_smul,
    Matrix.smul_mul, trNormed_smul, Finset.smul_sum, smul_smul]

private lemma leftMulOp_mul {n : ℕ} (A B : Mat2 n) :
    leftMulOp (A * B) = (leftMulOp A).comp (leftMulOp B) := by
  refine clm_ext_single fun s => ?_
  simp only [ContinuousLinearMap.comp_apply, leftMulOp_single, map_sum, map_smul,
    prefixOf_replacePrefix, replacePrefix_replacePrefix]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ => ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  refine congrArg (· • (lp.single 2 (replacePrefix n q' s) (1 : ℂ) : TracialHilbert)) ?_
  calc
    trNormed ((basisMat q')ᴴ * (A * B) * basisMat (prefixOf n s))
        = trNormed ((basisMat q')ᴴ * A * (B * basisMat (prefixOf n s))) := by
          simp only [Matrix.mul_assoc]
    _ = trNormed ((basisMat q')ᴴ * A *
          (∑ q : Fin n → Fin 4, trNormed ((basisMat q)ᴴ * (B * basisMat (prefixOf n s))) • basisMat q)) := by
          conv_lhs => rw [basisMat_expand (B * basisMat (prefixOf n s))]
    _ = ∑ q : Fin n → Fin 4,
          trNormed ((basisMat q)ᴴ * B * basisMat (prefixOf n s)) *
            trNormed ((basisMat q')ᴴ * A * basisMat q) := by
          simp only [Matrix.mul_sum, Matrix.mul_smul, trNormed_sum, trNormed_smul, Matrix.mul_assoc]

private lemma leftMulOp_star {n : ℕ} (A : Mat2 n) :
    leftMulOp (Aᴴ) = star (leftMulOp A) := by
  refine clm_ext_inner_single fun s t => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [leftMulOp_single, leftMulOp_single]
  simp only [inner_sum, sum_inner, inner_smul_right, inner_smul_left, lp.inner_single_left,
    lp.single_apply, RCLike.inner_apply, map_one, mul_one, Pi.single_apply]
  by_cases hsuf : suffixOf n s = suffixOf n t
  · have h1 : ∀ q : Fin n → Fin 4, s = replacePrefix n q t ↔ q = prefixOf n s := by
      intro q
      rw [eq_comm, replacePrefix_eq_joinIdx, ← hsuf, ← replacePrefix_eq_joinIdx]
      constructor
      · intro h; simpa [prefixOf_replacePrefix] using congrArg (prefixOf n) h
      · intro h; rw [h, replacePrefix_prefixOf]
    have h2 : ∀ q : Fin n → Fin 4, replacePrefix n q s = t ↔ q = prefixOf n t := by
      intro q
      rw [replacePrefix_eq_joinIdx, hsuf, ← replacePrefix_eq_joinIdx]
      constructor
      · intro h; simpa [prefixOf_replacePrefix] using congrArg (prefixOf n) h
      · intro h; rw [h, replacePrefix_prefixOf]
    simp only [h1, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Complex.star_def, ← trNormed_conjTranspose]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · have h1 : ∀ q : Fin n → Fin 4, s ≠ replacePrefix n q t := by
      intro q h
      apply hsuf
      have h' := congrArg (suffixOf n) h
      rw [suffixOf_replacePrefix] at h'
      exact h'
    have h2 : ∀ q : Fin n → Fin 4, replacePrefix n q s ≠ t := by
      intro q h
      apply hsuf
      have h' := congrArg (suffixOf n) h
      rw [suffixOf_replacePrefix] at h'
      exact h'
    simp [h1, h2]

private lemma leftMulOp_embedStep {n : ℕ} (A : Mat2 n) :
    leftMulOp (embedStep A) = leftMulOp A := by
  refine clm_ext_single fun s => ?_
  rw [isLeftMulOp_leftMulOp, isLeftMulOp_leftMulOp]
  let e : (Fin n → Fin 4) × Fin 4 ≃ (Fin (n + 1) → Fin 4) :=
    { toFun := fun x => Fin.snoc x.1 x.2
      invFun := fun p => (Fin.init p, p (Fin.last n))
      left_inv := fun ⟨p, c⟩ => by simp
      right_inv := fun p => Fin.snoc_init_self p }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hp : prefixOf (n + 1) s = Fin.snoc (prefixOf n s) (s n) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [prefixOf]
    · intro j; simp [prefixOf]
  have htr : ∀ (q : Fin n → Fin 4) (c : Fin 4),
      trNormed ((basisMat (Fin.snoc q c))ᴴ * embedStep A * basisMat (prefixOf (n + 1) s)) =
        if c = s n then trNormed ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) else 0 := by
    intro q c
    rw [hp]
    let eW : Word n × Fin 2 ≃ Word (n + 1) :=
      { toFun := fun x => Fin.snoc x.1 x.2
        invFun := fun w => (Fin.init w, w (Fin.last n))
        left_inv := fun ⟨u, a⟩ => by simp
        right_inv := fun w => Fin.snoc_init_self w }
    have hprod : ((basisMat (Fin.snoc q c))ᴴ * embedStep A * basisMat (Fin.snoc (prefixOf n s) (s n))) =
        Matrix.of fun u v =>
          ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) (Fin.init u) (Fin.init v) *
            ((pauliMat c)ᴴ * pauliMat (s n)) (u (Fin.last n)) (v (Fin.last n)) := by
      ext u v
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, embedStep]
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
      have h1 : ∀ (w : Word n) (d : Fin 2),
          (∑ x : Word (n + 1),
              star (basisMat (Fin.snoc q c) x u) *
                (if x (Fin.last n) = (eW (w, d)) (Fin.last n) then
                  A (Fin.init x) (Fin.init (eW (w, d))) else 0)) *
            basisMat (Fin.snoc (prefixOf n s) (s n)) (eW (w, d)) v =
          ((∑ x' : Word n, star (basisMat q x' (Fin.init u)) * A x' w) *
            basisMat (prefixOf n s) w (Fin.init v)) *
            (star (pauliMat c d (u (Fin.last n))) * pauliMat (s n) d (v (Fin.last n))) := by
        intro w d
        rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
        simp only [eW, Equiv.coe_fn_mk, Fin.snoc_last, Fin.init_snoc, basisMat_snoc, star_mul']
        have h2 : ∀ x' : Word n,
            ∑ b : Fin 2,
                (star (basisMat q x' (Fin.init u)) * star (pauliMat c b (u (Fin.last n)))) *
                  (if b = d then A x' w else 0) =
              (star (basisMat q x' (Fin.init u)) * A x' w) * star (pauliMat c d (u (Fin.last n))) := by
          intro x'
          rw [Finset.sum_eq_single d]
          · rw [if_pos rfl]; ring
          · intro b _ hbd; rw [if_neg hbd, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2' : (∑ x' : Word n, ∑ b : Fin 2,
              (star (basisMat q x' (Fin.init u)) * star (pauliMat c b (u (Fin.last n)))) *
                (if b = d then A x' w else 0)) =
            ∑ x' : Word n,
              (star (basisMat q x' (Fin.init u)) * A x' w) * star (pauliMat c d (u (Fin.last n))) :=
          Finset.sum_congr rfl fun x' _ => h2 x'
        refine (congrArg (· * (basisMat (prefixOf n s) w (Fin.init v) *
          pauliMat (s n) d (v (Fin.last n)))) h2').trans ?_
        rw [← Finset.sum_mul]
        ring
      calc
        ∑ w : Word n, ∑ d : Fin 2,
            (∑ x : Word (n + 1),
                star (basisMat (Fin.snoc q c) x u) *
                  (if x (Fin.last n) = (eW (w, d)) (Fin.last n) then
                    A (Fin.init x) (Fin.init (eW (w, d))) else 0)) *
              basisMat (Fin.snoc (prefixOf n s) (s n)) (eW (w, d)) v
            = ∑ w : Word n, ∑ d : Fin 2,
                ((∑ x' : Word n, star (basisMat q x' (Fin.init u)) * A x' w) *
                  basisMat (prefixOf n s) w (Fin.init v)) *
                  (star (pauliMat c d (u (Fin.last n))) * pauliMat (s n) d (v (Fin.last n))) :=
              Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun d _ => h1 w d
        _ = (∑ w : Word n,
                (∑ x' : Word n, star (basisMat q x' (Fin.init u)) * A x' w) *
                  basisMat (prefixOf n s) w (Fin.init v)) *
              (∑ d : Fin 2,
                star (pauliMat c d (u (Fin.last n))) * pauliMat (s n) d (v (Fin.last n))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    rw [hprod]
    simp only [trNormed, Matrix.trace, Matrix.diag, Matrix.of_apply]
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    simp only [eW, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last, ← Finset.sum_mul,
      ← Finset.mul_sum, pow_succ, mul_inv]
    calc
      ((2 : ℂ) ^ n)⁻¹ * (2 : ℂ)⁻¹ *
          ((∑ u : Word n, ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) u u) *
            ∑ a : Fin 2, ((pauliMat c)ᴴ * pauliMat (s n)) a a)
          = (((2 : ℂ) ^ n)⁻¹ * Matrix.trace ((basisMat q)ᴴ * A * basisMat (prefixOf n s))) *
              (((2 : ℂ)⁻¹) * Matrix.trace ((pauliMat c)ᴴ * pauliMat (s n))) := by
            simp only [Matrix.trace, Matrix.diag]
            ring
      _ = trNormed ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) *
            (if c = s n then 1 else 0) := by
            rw [pauliMat_orthonormal c (s n)]
            rfl
      _ = if c = s n then trNormed ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) else 0 := by
            split_ifs <;> ring
  have hrep : ∀ q : Fin n → Fin 4,
      replacePrefix (n + 1) (Fin.snoc q (s n)) s = replacePrefix n q s := by
    intro q
    refine Finsupp.ext fun m => ?_
    by_cases hm : m < n
    · have hm' : m < n + 1 := Nat.lt_succ_of_lt hm
      rw [replacePrefix_apply_lt _ _ hm', replacePrefix_apply_lt _ _ hm]
      change Fin.snoc (α := fun _ => Fin 4) q (s n) (Fin.castSucc ⟨m, hm⟩) = q ⟨m, hm⟩
      exact Fin.snoc_castSucc (α := fun _ => Fin 4) (s n) q ⟨m, hm⟩
    · by_cases heq : m = n
      · subst heq
        rw [replacePrefix_apply_lt _ _ (Nat.lt_succ_self m),
          replacePrefix_apply_ge _ _ (le_refl m)]
        change Fin.snoc (α := fun _ => Fin 4) q (s m) (Fin.last m) = s m
        exact Fin.snoc_last (α := fun _ => Fin 4) (s m) q
      · have hge : n + 1 ≤ m := by omega
        rw [replacePrefix_apply_ge _ _ hge, replacePrefix_apply_ge _ _ (by omega)]
  congr 1 with q
  simp only [e, Equiv.coe_fn_mk, htr, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, hrep]

private def liftEmbed {n : ℕ} : ∀ k : ℕ, Mat2 n → Mat2 (n + k)
  | 0, A => A
  | k + 1, A => embedStep (liftEmbed k A)

private lemma leftMulOp_liftEmbed {n : ℕ} :
    ∀ (k : ℕ) (A : Mat2 n), leftMulOp (liftEmbed k A) = leftMulOp A
  | 0, _ => rfl
  | k + 1, A => by
    rw [liftEmbed, leftMulOp_embedStep, leftMulOp_liftEmbed k A]

private lemma leftMulOp_vacuum {n : ℕ} (A : Mat2 n) :
    inner ℂ tracialVacuum (leftMulOp A tracialVacuum) = trNormed A := by
  simp only [tracialVacuum, leftMulOp_single, inner_sum, inner_smul_right,
    lp.inner_single_left, lp.single_apply, RCLike.inner_apply, map_one, mul_one, Pi.single_apply]
  have hpref : prefixOf n 0 = 0 := by ext i; rfl
  have hrep : ∀ q : Fin n → Fin 4, (0 : PauliIndex) = replacePrefix n q 0 ↔ q = 0 := by
    intro q
    constructor
    · intro h
      funext i
      have hi := congrFun (congrArg DFunLike.coe h) i.val
      rw [replacePrefix_apply_lt q 0 i.isLt] at hi
      exact hi.symm
    · intro h
      subst h
      refine Finsupp.ext fun m => ?_
      by_cases hm : m < n
      · exact (replacePrefix_apply_lt (0 : Fin n → Fin 4) 0 hm).symm
      · exact (replacePrefix_apply_ge (0 : Fin n → Fin 4) 0 (not_lt.mp hm)).symm
  have h0 : replacePrefix n 0 0 = 0 := ((hrep 0).mpr rfl).symm
  rw [Finset.sum_eq_single (0 : Fin n → Fin 4)]
  · simp [hpref, basisMat_zero, h0]
  · intro q _ hq
    have hne : (0 : PauliIndex) ≠ replacePrefix n q 0 := fun h => hq ((hrep q).mp h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Embedding of a finite matrix `A : Mat2 n` as a local vector in `TracialHilbert`. -/
private def embedVec {n : ℕ} (A : Mat2 n) : TracialHilbert :=
  ∑ p : Fin n → Fin 4, trNormed ((basisMat p)ᴴ * A) • lp.single 2 (replacePrefix n p 0) 1

private lemma embedVec_basisMat {n : ℕ} (p : Fin n → Fin 4) :
    embedVec (basisMat p) = lp.single 2 (replacePrefix n p 0) 1 := by
  simp only [embedVec, basisMat_orthonormal, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma embedVec_one (n : ℕ) : embedVec (1 : Mat2 n) = tracialVacuum := by
  rw [← basisMat_zero n, embedVec_basisMat]
  congr 1
  refine Finsupp.ext fun m => ?_
  by_cases hm : m < n
  · exact replacePrefix_apply_lt (0 : Fin n → Fin 4) 0 hm
  · exact replacePrefix_apply_ge (0 : Fin n → Fin 4) 0 (not_lt.mp hm)

private lemma embedVec_cast {a b : ℕ} (h : a = b) (A : Mat2 a) :
    embedVec (cast (congrArg Mat2 h) A) = embedVec A := by
  subst h; rfl

private lemma compatible_val_cast (x : compatibleSubmodule) {a b : ℕ} (h : a = b) :
    cast (congrArg Mat2 h) (x.val a) = x.val b := by
  subst h; rfl

private lemma inner_embedVec {n : ℕ} (A B : Mat2 n) :
    inner ℂ (embedVec A) (embedVec B) = trNormed (Aᴴ * B) := by
  simp only [embedVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    lp.inner_single_left, lp.single_apply, RCLike.inner_apply, map_one, mul_one, Pi.single_apply]
  have hinj : ∀ p q : Fin n → Fin 4, replacePrefix n p 0 = replacePrefix n q 0 ↔ p = q := by
    intro p q
    constructor
    · intro h
      simpa [prefixOf_replacePrefix] using congrArg (prefixOf n) h
    · intro h; rw [h]
  rw [trNormed_parseval A B]
  congr 1 with p
  rw [Finset.sum_eq_single p]
  · simp [mul_comm]
  · intro q _ hqp
    have hne : replacePrefix n q 0 ≠ replacePrefix n p 0 := fun h => hqp ((hinj q p).mp h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma norm_sq_embedVec {n : ℕ} (A : Mat2 n) :
    ‖embedVec A‖ ^ 2 = (trNormed (Aᴴ * A)).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (embedVec A), inner_embedVec]
  rfl

private lemma leftMulOp_embedVec {n : ℕ} (A B : Mat2 n) :
    leftMulOp A (embedVec B) = embedVec (A * B) := by
  have h1 : leftMulOp A (leftMulOp B tracialVacuum) = leftMulOp (A * B) tracialVacuum := by
    rw [leftMulOp_mul]
    rfl
  have hvec : ∀ C : Mat2 n, leftMulOp C tracialVacuum = embedVec C := by
    intro C
    simp only [tracialVacuum, leftMulOp_single, embedVec]
    have hpref : prefixOf n 0 = 0 := by ext i; rfl
    simp [hpref, basisMat_zero]
  rw [← hvec B, h1, hvec (A * B)]

private lemma embedVec_embedStep {n : ℕ} (A : Mat2 n) :
    embedVec (embedStep A) = embedVec A := by
  have hvec : ∀ {m : ℕ} (C : Mat2 m), leftMulOp C tracialVacuum = embedVec C := by
    intro m C
    simp only [tracialVacuum, leftMulOp_single, embedVec]
    have hpref : prefixOf m 0 = 0 := by ext i; rfl
    simp [hpref, basisMat_zero]
  rw [← hvec (embedStep A), leftMulOp_embedStep, hvec A]

private lemma embedVec_liftEmbed {n : ℕ} :
    ∀ (k : ℕ) (A : Mat2 n), embedVec (liftEmbed k A) = embedVec A
  | 0, _ => rfl
  | k + 1, A => by
    rw [liftEmbed, embedVec_embedStep, embedVec_liftEmbed k A]

private lemma embedVec_add {n : ℕ} (A B : Mat2 n) :
    embedVec (A + B) = embedVec A + embedVec B := by
  simp only [embedVec, Matrix.mul_add, trNormed_add, add_smul, Finset.sum_add_distrib]

private lemma embedVec_smul {n : ℕ} (c : ℂ) (A : Mat2 n) :
    embedVec (c • A) = c • embedVec A := by
  simp only [embedVec, Matrix.mul_smul, trNormed_smul, Finset.smul_sum, smul_smul]

private lemma blockOp_apply_ofLp {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (TracialHilbert →L[ℂ] TracialHilbert))
    (x : PiLp 2 (fun _ : Fin k => TracialHilbert)) (i : Fin k) :
    (blockOp M x).ofLp i = ∑ j : Fin k, M i j (x.ofLp j) := by
  simp [blockOp, PiLp.proj_apply]

private lemma sum_tsum_le_mul_sum_tsum {α β : Type*} [Fintype α]
    (F : α → β → ℝ) (G : α → β → ℝ) (c : ℝ)
    (hF : ∀ i, Summable (F i)) (hG : ∀ j, Summable (G j))
    (hle : ∀ r, ∑ i, F i r ≤ c * ∑ j, G j r) :
    ∑ i, ∑' r, F i r ≤ c * ∑ j, ∑' r, G j r := by
  rw [← Summable.tsum_finsetSum (fun i _ => hF i),
    ← Summable.tsum_finsetSum (fun j _ => hG j), ← tsum_mul_left]
  exact Summable.tsum_le_tsum hle (summable_sum fun i _ => hF i)
    ((summable_sum fun j _ => hG j).mul_left c)

private lemma norm_blockOp_leftMulOp {k n : ℕ} (M : Matrix (Fin k) (Fin k) (Mat2 n)) :
    ‖blockOp (M.map leftMulOp)‖ = ‖ampMatRaw M‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ampMatRaw M)) fun x => ?_
    have hsq : ‖blockOp (M.map leftMulOp) x‖ ^ 2 ≤ (‖ampMatRaw M‖ * ‖x‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      let y : Fin k → TracialHilbert := fun i => ∑ j : Fin k, leftMulOp (M i j) (x.ofLp j)
      have hy_eq : ∀ i : Fin k, (blockOp (M.map leftMulOp) x).ofLp i = y i := fun i => by
        rw [blockOp_apply_ofLp]
        exact Finset.sum_congr rfl fun j _ => rfl
      have hsqL : ∑ i : Fin k, ‖(blockOp (M.map leftMulOp) x).ofLp i‖ ^ 2 =
          ∑ i : Fin k, ∑' r : Suffix n, ∑ q : Fin n → Fin 4, ‖(y i) (joinIdx n q r)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hy_eq i, lp_norm_sq_eq_tsum, tsum_pauli_eq_tsum_suffix n (lp_summable_sq (y i))]
      have hsqR : ∑ j : Fin k, ‖x.ofLp j‖ ^ 2 =
          ∑ j : Fin k, ∑' r : Suffix n, ∑ p : Fin n → Fin 4, ‖(x.ofLp j) (joinIdx n p r)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lp_norm_sq_eq_tsum, tsum_pauli_eq_tsum_suffix n (lp_summable_sq (x.ofLp j))]
      rw [hsqL, hsqR]
      refine sum_tsum_le_mul_sum_tsum
        (fun i r => ∑ q : Fin n → Fin 4, ‖(y i) (joinIdx n q r)‖ ^ 2)
        (fun j r => ∑ p : Fin n → Fin 4, ‖(x.ofLp j) (joinIdx n p r)‖ ^ 2)
        (‖ampMatRaw M‖ ^ 2)
        (fun i => summable_sum_joinIdx n (fun s => ‖(y i) s‖ ^ 2) (lp_summable_sq (y i)))
        (fun j => summable_sum_joinIdx n (fun s => ‖(x.ofLp j) s‖ ^ 2) (lp_summable_sq (x.ofLp j)))
        (fun r => ?_)
      let B : Fin k → Mat2 n := fun j => ∑ p : Fin n → Fin 4, (x.ofLp j) (joinIdx n p r) • basisMat p
      have hB : ∀ (j : Fin k) (p : Fin n → Fin 4),
          trNormed ((basisMat p)ᴴ * B j) = (x.ofLp j) (joinIdx n p r) := by
        intro j p
        simp [B, Matrix.mul_sum, trNormed_sum, trNormed_smul, basisMat_orthonormal]
      have hLHS : ∀ (i : Fin k) (q : Fin n → Fin 4),
          (y i) (joinIdx n q r) =
            trNormed ((basisMat q)ᴴ * (∑ j : Fin k, M i j * B j)) := by
        intro i q
        have hcoe : (y i) (joinIdx n q r) =
            ∑ j : Fin k, (leftMulOp (M i j) (x.ofLp j)) (joinIdx n q r) := by
          have h := lp.coeFn_sum (fun j => leftMulOp (M i j) (x.ofLp j)) (Finset.univ : Finset (Fin k))
          exact (congrFun h (joinIdx n q r)).trans (Finset.sum_apply _ _ _)
        rw [hcoe]
        simp only [leftMulOp_apply, leftMulFun, joinIdx, prefixOf_replacePrefix,
          replacePrefix_replacePrefix, Matrix.mul_sum, trNormed_sum]
        congr 1 with j
        simp only [B, joinIdx, Matrix.mul_sum, Matrix.mul_smul, trNormed_sum, trNormed_smul,
          Matrix.mul_assoc]
        congr 1 with p
        ring
      simp_rw [hLHS, ← hB]
      exact sum_coeff_sq_block_mul_le M B
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  · refine l2_opNorm_le_of_sq (ampMatRaw M) (norm_nonneg _) fun ξ => ?_
    let e0 : Word n := fun _ => 0
    let colMat : Fin k → Mat2 n := fun j =>
      Matrix.of fun u w => if w = e0 then ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ξ (j, u) else 0
    let x : PiLp 2 (fun _ : Fin k => TracialHilbert) :=
      WithLp.toLp 2 (fun j => embedVec (colMat j))
    have hx_norm : ‖x‖ ^ 2 = ∑ q : Fin k × Word n, ‖ξ q‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      congr 1 with j
      rw [norm_sq_embedVec, trNormed_self_sq_re]
      have hinner : ∑ w : Word n, ∑ u : Word n,
          ‖colMat j u w‖ ^ 2 = (2 : ℝ) ^ n * ∑ u : Word n, ‖ξ (j, u)‖ ^ 2 := by
        rw [Finset.sum_eq_single e0]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [colMat, Matrix.of_apply, ↓reduceIte, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
        · intro w _ hw
          exact Finset.sum_eq_zero fun u _ => by simp [colMat, hw]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hinner, inv_mul_cancel_left₀ (by positivity)]
    have hy_norm : ‖blockOp (M.map leftMulOp) x‖ ^ 2 =
        ∑ p : Fin k × Word n, ‖(ampMatRaw M *ᵥ ξ) p‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      congr 1 with i
      have hvec : (blockOp (M.map leftMulOp) x).ofLp i =
          embedVec (∑ j : Fin k, M i j * colMat j) := by
        rw [blockOp_apply_ofLp]
        simp only [Matrix.map_apply, x, leftMulOp_embedVec]
        induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
        | empty =>
          have h0 := embedVec_smul (0 : ℂ) (0 : Mat2 n)
          simpa using h0.symm
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, embedVec_add, ih]
      rw [hvec, norm_sq_embedVec, trNormed_self_sq_re]
      have hent : ∀ (u w : Word n),
          (∑ j : Fin k, M i j * colMat j) u w =
            if w = e0 then ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * (ampMatRaw M *ᵥ ξ) (i, u) else 0 := by
        intro u w
        by_cases hw : w = e0
        · subst hw
          simp only [↓reduceIte, Matrix.sum_apply, Matrix.mul_apply, colMat, Matrix.of_apply,
            Matrix.mulVec, dotProduct, ampMatRaw, Fintype.sum_prod_type, Finset.mul_sum]
          congr 1 with j
          congr 1 with v
          ring
        · simp [hw, Matrix.sum_apply, Matrix.mul_apply, colMat]
      simp_rw [hent]
      have hinner : ∑ w : Word n, ∑ u : Word n,
          ‖if w = e0 then ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * (ampMatRaw M *ᵥ ξ) (i, u) else 0‖ ^ 2 =
          (2 : ℝ) ^ n * ∑ u : Word n, ‖(ampMatRaw M *ᵥ ξ) (i, u)‖ ^ 2 := by
        rw [Finset.sum_eq_single e0]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [↓reduceIte, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
        · intro w _ hw
          exact Finset.sum_eq_zero fun u _ => by simp [hw]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hinner, inv_mul_cancel_left₀ (by positivity)]
    have hle : ‖blockOp (M.map leftMulOp) x‖ ^ 2 ≤ (‖blockOp (M.map leftMulOp)‖ * ‖x‖) ^ 2 := by
      gcongr
      exact (blockOp (M.map leftMulOp)).le_opNorm x
    rw [mul_pow, hx_norm, hy_norm] at hle
    exact hle

private lemma norm_blockOp_of1 (T : TracialHilbert →L[ℂ] TracialHilbert) :
    ‖blockOp (of1 T)‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
    have hsq : ‖blockOp (of1 T) x‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, blockOp_apply_ofLp,
        of1, Matrix.of_apply]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mp hsq
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let x : PiLp 2 (fun _ : Fin 1 => TracialHilbert) := WithLp.toLp 2 (fun _ => v)
    have hx : ‖x‖ = ‖v‖ := by
      have hsq : ‖x‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [x]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hy : ‖blockOp (of1 T) x‖ = ‖T v‖ := by
      have hsq : ‖blockOp (of1 T) x‖ ^ 2 = ‖T v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp [blockOp_apply_ofLp, of1, x]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [← hy, ← hx]
    exact (blockOp (of1 T)).le_opNorm x

private lemma norm_leftMulOp {n : ℕ} (A : Mat2 n) : ‖leftMulOp A‖ = ‖A‖ := by
  rw [← norm_blockOp_of1 (leftMulOp A)]
  have hmap : of1 (leftMulOp A) = (of1 A).map leftMulOp := by ext i j; rfl
  rw [hmap, norm_blockOp_leftMulOp]
  let e : Word n ≃ Fin 1 × Word n :=
    { toFun := fun u => (0, u)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨i, u⟩ => by fin_cases i; rfl }
  have hEQ : ampMatRaw (of1 A) = Matrix.reindex e e A := by
    ext ⟨i, u⟩ ⟨j, v⟩; fin_cases i; fin_cases j; rfl
  rw [hEQ, l2_opNorm_reindex]

private lemma finiteLeftMultipliers_eq_starSubalgebra :
    (StarAlgebra.adjoin ℂ finiteLeftMultipliers : Set (TracialHilbert →WOT[ℂ] TracialHilbert)) =
      finiteLeftMultipliers := by
  let S : StarSubalgebra ℂ (TracialHilbert →WOT[ℂ] TracialHilbert) :=
    { carrier := finiteLeftMultipliers
      one_mem' := ⟨0, 1, by
        rw [ContinuousLinearMapWOT.toCLM_one, ← leftMulOp_one 0]
        exact isLeftMulOp_leftMulOp 1⟩
      zero_mem' := ⟨0, 0, by
        have h0 : leftMulOp (0 : Mat2 0) = 0 := by
          have h := leftMulOp_smul (0 : ℂ) (0 : Mat2 0)
          simpa using h
        rw [ContinuousLinearMapWOT.toCLM_zero, ← h0]
        exact isLeftMulOp_leftMulOp 0⟩
      add_mem' := by
        rintro x y ⟨m, A, hA⟩ ⟨n, B, hB⟩
        let k := max m n
        let A' : Mat2 k := cast (congrArg Mat2 (Nat.add_sub_of_le (le_max_left m n)))
          (liftEmbed (k - m) A)
        let B' : Mat2 k := cast (congrArg Mat2 (Nat.add_sub_of_le (le_max_right m n)))
          (liftEmbed (k - n) B)
        have hA' : leftMulOp A' = leftMulOp A :=
          (leftMulOp_cast (Nat.add_sub_of_le (le_max_left m n)) (liftEmbed (k - m) A)).trans
            (leftMulOp_liftEmbed (k - m) A)
        have hB' : leftMulOp B' = leftMulOp B :=
          (leftMulOp_cast (Nat.add_sub_of_le (le_max_right m n)) (liftEmbed (k - n) B)).trans
            (leftMulOp_liftEmbed (k - n) B)
        refine ⟨k, A' + B', ?_⟩
        rw [ContinuousLinearMapWOT.toCLM_add, isLeftMulOp_unique hA, isLeftMulOp_unique hB,
          ← hA', ← hB', ← leftMulOp_add]
        exact isLeftMulOp_leftMulOp (A' + B')
      mul_mem' := by
        rintro x y ⟨m, A, hA⟩ ⟨n, B, hB⟩
        let k := max m n
        let A' : Mat2 k := cast (congrArg Mat2 (Nat.add_sub_of_le (le_max_left m n)))
          (liftEmbed (k - m) A)
        let B' : Mat2 k := cast (congrArg Mat2 (Nat.add_sub_of_le (le_max_right m n)))
          (liftEmbed (k - n) B)
        have hA' : leftMulOp A' = leftMulOp A :=
          (leftMulOp_cast (Nat.add_sub_of_le (le_max_left m n)) (liftEmbed (k - m) A)).trans
            (leftMulOp_liftEmbed (k - m) A)
        have hB' : leftMulOp B' = leftMulOp B :=
          (leftMulOp_cast (Nat.add_sub_of_le (le_max_right m n)) (liftEmbed (k - n) B)).trans
            (leftMulOp_liftEmbed (k - n) B)
        refine ⟨k, A' * B', ?_⟩
        rw [ContinuousLinearMapWOT.toCLM_mul, isLeftMulOp_unique hA, isLeftMulOp_unique hB,
          ← hA', ← hB', ContinuousLinearMap.mul_def, ← leftMulOp_mul]
        exact isLeftMulOp_leftMulOp (A' * B')
      algebraMap_mem' := fun c => ⟨0, c • (1 : Mat2 0), by
        have h1 : ContinuousLinearMapWOT.toCLM (algebraMap ℂ (TracialHilbert →WOT[ℂ] TracialHilbert) c) =
            c • (1 : TracialHilbert →L[ℂ] TracialHilbert) := by
          refine ContinuousLinearMap.ext fun f => ?_
          simp [Algebra.algebraMap_eq_smul_one]
        rw [h1, ← leftMulOp_one 0, ← leftMulOp_smul]
        exact isLeftMulOp_leftMulOp (c • 1)⟩
      star_mem' := by
        rintro x ⟨n, A, hA⟩
        refine ⟨n, Aᴴ, ?_⟩
        have hst : ContinuousLinearMapWOT.toCLM (star x) = star (ContinuousLinearMapWOT.toCLM x) := rfl
        rw [hst, isLeftMulOp_unique hA, ← leftMulOp_star]
        exact isLeftMulOp_leftMulOp (Aᴴ) }
  have hle : StarAlgebra.adjoin ℂ finiteLeftMultipliers ≤ S :=
    StarAlgebra.adjoin_le (le_refl _)
  exact Set.Subset.antisymm hle (StarAlgebra.subset_adjoin ℂ finiteLeftMultipliers)

private lemma hyperfiniteFactor_eq_closure :
    (hyperfiniteFactor : Set (TracialHilbert →WOT[ℂ] TracialHilbert)) =
      closure finiteLeftMultipliers := by
  change closure (StarAlgebra.adjoin ℂ finiteLeftMultipliers : Set _) = closure finiteLeftMultipliers
  rw [finiteLeftMultipliers_eq_starSubalgebra]

private def leftMulFactor {n : ℕ} (A : Mat2 n) : hyperfiniteFactor :=
  ⟨ContinuousLinearMapWOT.ofCLM (leftMulOp A), by
    show ContinuousLinearMapWOT.ofCLM (leftMulOp A) ∈
      (hyperfiniteFactor : Set (TracialHilbert →WOT[ℂ] TracialHilbert))
    rw [hyperfiniteFactor_eq_closure]
    exact subset_closure ⟨n, A, isLeftMulOp_leftMulOp A⟩⟩

private lemma existsUnique_leftMulFactor (n : ℕ) (A : Mat2 n) :
    ∃! T : hyperfiniteFactor,
      IsLeftMulOp A (ContinuousLinearMapWOT.toCLM T.val) ∧
      ‖ContinuousLinearMapWOT.toCLM T.val‖ = ‖A‖ ∧
      tracialState T = trNormed A := by
  refine ⟨leftMulFactor A, ⟨isLeftMulOp_leftMulOp A, norm_leftMulOp A, leftMulOp_vacuum A⟩, ?_⟩
  rintro T ⟨hT, _, _⟩
  apply Subtype.ext
  apply ContinuousLinearMapWOT.toCLM_injective
  exact isLeftMulOp_unique hT

/-! ### Section 5: Operator-space axioms for `hyperfiniteOpSpace` -/

private def liftScalarCLM {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    PiLp 2 (fun _ : Fin m => TracialHilbert) →L[ℂ]
      PiLp 2 (fun _ : Fin n => TracialHilbert) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => TracialHilbert)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ p : Fin m, A i p • PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin m => TracialHilbert) p)

private lemma liftScalarCLM_apply_ofLp {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : PiLp 2 (fun _ : Fin m => TracialHilbert)) (i : Fin n) :
    (liftScalarCLM A x).ofLp i = ∑ p : Fin m, A i p • x.ofLp p := by
  simp [liftScalarCLM, PiLp.proj_apply]

private lemma norm_liftScalarCLM_le {m n : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    ‖liftScalarCLM A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have hsq : ‖liftScalarCLM A x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [liftScalarCLM_apply_ofLp, lp_norm_sq_eq_tsum]
    have hL : ∀ i : Fin n, Summable (fun s : PauliIndex => ‖(∑ p : Fin m, A i p • x.ofLp p) s‖ ^ 2) :=
      fun i => lp_summable_sq _
    have hR : ∀ p : Fin m, Summable (fun s : PauliIndex => ‖(x.ofLp p) s‖ ^ 2) :=
      fun p => lp_summable_sq _
    rw [← Summable.tsum_finsetSum (fun i _ => hL i),
      ← Summable.tsum_finsetSum (fun p _ => hR p), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun s => ?_)
      (summable_sum fun i _ => hL i)
      ((summable_sum fun p _ => hR p).mul_left (‖A‖ ^ 2))
    have hmv : ∀ i : Fin n,
        (∑ p : Fin m, A i p • x.ofLp p) s = (A *ᵥ (fun p => (x.ofLp p) s)) i := by
      intro i
      have hcoe := congrFun (lp.coeFn_sum (fun p => A i p • x.ofLp p) (Finset.univ : Finset (Fin m))) s
      rw [hcoe]
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hmv]
    exact sum_sq_mulVec_le A (fun p => (x.ofLp p) s)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp hsq

private lemma isUnitalOpSpace_hyperfinite : IsUnitalOpSpace hyperfiniteOpSpace := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k M
    exact norm_nonneg _
  · intro k M hM
    have h0 : blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val) = 0 :=
      norm_eq_zero.mp hM
    refine Matrix.ext fun i j => Subtype.ext (ContinuousLinearMapWOT.toCLM_injective
      (ContinuousLinearMap.ext fun v => ?_))
    have hv := congrArg (fun f : PiLp 2 (fun _ : Fin k => TracialHilbert) => f.ofLp i)
      (congrFun (congrArg DFunLike.coe h0) (PiLp.single 2 j v))
    simp only [blockOp_apply_ofLp, Matrix.map_apply, PiLp.single_apply,
      zero_apply, WithLp.ofLp_zero, Pi.zero_apply] at hv
    have hsum : ∑ j' : Fin k, ContinuousLinearMapWOT.toCLM (M i j').val
        (if j' = j then v else 0) =
        ContinuousLinearMapWOT.toCLM (M i j).val v := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    exact hsum.symm.trans hv
  · intro k c M
    have hsmul : blockOp ((c • M).map fun T => ContinuousLinearMapWOT.toCLM T.val) =
        c • blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val) := by
      refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
      simp only [blockOp_apply_ofLp, Matrix.map_apply, Matrix.smul_apply, smul_apply,
        WithLp.ofLp_smul, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => rfl
    change ‖blockOp ((c • M).map fun T => ContinuousLinearMapWOT.toCLM T.val)‖ =
      ‖c‖ * ‖blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)‖
    rw [hsmul, norm_smul]
  · intro k M N
    have hadd : blockOp ((M + N).map fun T => ContinuousLinearMapWOT.toCLM T.val) =
        blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val) +
          blockOp (N.map fun T => ContinuousLinearMapWOT.toCLM T.val) := by
      refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
      simp only [blockOp_apply_ofLp, Matrix.map_apply, Matrix.add_apply, add_apply,
        WithLp.ofLp_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => rfl
    change ‖blockOp ((M + N).map fun T => ContinuousLinearMapWOT.toCLM T.val)‖ ≤ _
    rw [hadd]
    exact norm_add_le _ _
  · intro m n M N
    let TM := blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)
    let TN := blockOp (N.map fun T => ContinuousLinearMapWOT.toCLM T.val)
    let TB := blockOp ((blockDiag M N).map fun T => ContinuousLinearMapWOT.toCLM T.val)
    have hzero_apply : ∀ v : TracialHilbert,
        ContinuousLinearMapWOT.toCLM ((0 : hyperfiniteOpSpace.Carrier).val) v = 0 := fun _ => rfl
    have happlyL : ∀ (x : PiLp 2 (fun _ : Fin (m + n) => TracialHilbert)) (i : Fin m),
        (TB x).ofLp (finSumFinEquiv (Sum.inl i)) =
          (TM (WithLp.toLp 2 fun j : Fin m => x.ofLp (finSumFinEquiv (Sum.inl j)))).ofLp i := by
      intro x i
      simp only [TB, TM, blockOp_apply_ofLp, Matrix.map_apply, blockDiag, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [hzero_apply]
    have happlyR : ∀ (x : PiLp 2 (fun _ : Fin (m + n) => TracialHilbert)) (i : Fin n),
        (TB x).ofLp (finSumFinEquiv (Sum.inr i)) =
          (TN (WithLp.toLp 2 fun j : Fin n => x.ofLp (finSumFinEquiv (Sum.inr j)))).ofLp i := by
      intro x i
      simp only [TB, TN, blockOp_apply_ofLp, Matrix.map_apply, blockDiag, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp [hzero_apply]
    refine le_antisymm ?_ (max_le ?_ ?_)
    · refine ContinuousLinearMap.opNorm_le_bound TB (le_max_of_le_left (norm_nonneg TM)) fun x => ?_
      let xL : PiLp 2 (fun _ : Fin m => TracialHilbert) :=
        WithLp.toLp 2 fun j => x.ofLp (finSumFinEquiv (Sum.inl j))
      let xR : PiLp 2 (fun _ : Fin n => TracialHilbert) :=
        WithLp.toLp 2 fun j => x.ofLp (finSumFinEquiv (Sum.inr j))
      have hsq : ‖TB x‖ ^ 2 ≤ (max ‖TM‖ ‖TN‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
          ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        simp_rw [happlyL, happlyR]
        have hM := pow_le_pow_left₀ (norm_nonneg _) (TM.le_opNorm xL) 2
        have hN := pow_le_pow_left₀ (norm_nonneg _) (TN.le_opNorm xR) 2
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hM hN
        have hMsq : ‖TM‖ ^ 2 ≤ (max ‖TM‖ ‖TN‖) ^ 2 := by gcongr; exact le_max_left _ _
        have hNsq : ‖TN‖ ^ 2 ≤ (max ‖TM‖ ‖TN‖) ^ 2 := by gcongr; exact le_max_right _ _
        calc
          (∑ i : Fin m, ‖(TM xL).ofLp i‖ ^ 2) + (∑ i : Fin n, ‖(TN xR).ofLp i‖ ^ 2)
              ≤ ‖TM‖ ^ 2 * (∑ j : Fin m, ‖xL.ofLp j‖ ^ 2) +
                  ‖TN‖ ^ 2 * (∑ j : Fin n, ‖xR.ofLp j‖ ^ 2) := add_le_add hM hN
          _ ≤ (max ‖TM‖ ‖TN‖) ^ 2 * (∑ j : Fin m, ‖xL.ofLp j‖ ^ 2) +
                (max ‖TM‖ ‖TN‖) ^ 2 * (∑ j : Fin n, ‖xR.ofLp j‖ ^ 2) := by
              apply add_le_add
              · exact mul_le_mul_of_nonneg_right hMsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              · exact mul_le_mul_of_nonneg_right hNsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = (max ‖TM‖ ‖TN‖) ^ 2 *
                ((∑ j : Fin m, ‖x.ofLp (finSumFinEquiv (Sum.inl j))‖ ^ 2) +
                  (∑ j : Fin n, ‖x.ofLp (finSumFinEquiv (Sum.inr j))‖ ^ 2)) := by
              rw [← mul_add]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left (norm_nonneg TM))
        (norm_nonneg x))).mp hsq
    · refine ContinuousLinearMap.opNorm_le_bound TM (norm_nonneg TB) fun xL => ?_
      let x : PiLp 2 (fun _ : Fin (m + n) => TracialHilbert) :=
        WithLp.toLp 2 fun k =>
          match finSumFinEquiv.symm k with
          | Sum.inl i => xL.ofLp i
          | Sum.inr _ => 0
      have hx : ‖x‖ = ‖xL‖ := by
        have hsq : ‖x‖ ^ 2 = ‖xL‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp finSumFinEquiv,
            Fintype.sum_sum_type]
          simp [x]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hy : ‖TB x‖ = ‖TM xL‖ := by
        have hsq : ‖TB x‖ ^ 2 = ‖TM xL‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp finSumFinEquiv,
            Fintype.sum_sum_type]
          simp_rw [happlyL, happlyR]
          have hL : (WithLp.toLp 2 fun j : Fin m => x.ofLp (finSumFinEquiv (Sum.inl j))) = xL := by
            refine PiLp.ext fun j => ?_; simp [x]
          have hR : (WithLp.toLp 2 fun j : Fin n => x.ofLp (finSumFinEquiv (Sum.inr j))) = 0 := by
            refine PiLp.ext fun j => ?_; simp [x]
          rw [hL, hR]
          simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [← hy, ← hx]
      exact TB.le_opNorm x
    · refine ContinuousLinearMap.opNorm_le_bound TN (norm_nonneg TB) fun xR => ?_
      let x : PiLp 2 (fun _ : Fin (m + n) => TracialHilbert) :=
        WithLp.toLp 2 fun k =>
          match finSumFinEquiv.symm k with
          | Sum.inl _ => 0
          | Sum.inr j => xR.ofLp j
      have hx : ‖x‖ = ‖xR‖ := by
        have hsq : ‖x‖ ^ 2 = ‖xR‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp finSumFinEquiv,
            Fintype.sum_sum_type]
          simp [x]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hy : ‖TB x‖ = ‖TN xR‖ := by
        have hsq : ‖TB x‖ ^ 2 = ‖TN xR‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Equiv.sum_comp finSumFinEquiv,
            Fintype.sum_sum_type]
          simp_rw [happlyL, happlyR]
          have hL : (WithLp.toLp 2 fun j : Fin m => x.ofLp (finSumFinEquiv (Sum.inl j))) = 0 := by
            refine PiLp.ext fun j => ?_; simp [x]
          have hR : (WithLp.toLp 2 fun j : Fin n => x.ofLp (finSumFinEquiv (Sum.inr j))) = xR := by
            refine PiLp.ext fun j => ?_; simp [x]
          rw [hL, hR]
          simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [← hy, ← hx]
      exact TB.le_opNorm x
  · intro m n A M B
    have hcomp : blockOp ((matLR A M B).map fun T => ContinuousLinearMapWOT.toCLM T.val) =
        (liftScalarCLM A).comp
          ((blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)).comp (liftScalarCLM B)) := by
      refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
      rw [blockOp_apply_ofLp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        liftScalarCLM_apply_ofLp]
      simp_rw [blockOp_apply_ofLp, liftScalarCLM_apply_ofLp, Matrix.map_apply, matLR,
        Matrix.of_apply]
      have hterm : ∀ j : Fin n,
          ContinuousLinearMapWOT.toCLM
              (∑ p : Fin m, ∑ q : Fin m, (A i p * B q j) • M p q).val (x.ofLp j) =
            ∑ p : Fin m, A i p • ∑ q : Fin m,
              ContinuousLinearMapWOT.toCLM (M p q).val (B q j • x.ofLp j) := by
        intro j
        have hsum_val : ∀ {ι : Type} (s : Finset ι) (g : ι → hyperfiniteOpSpace.Carrier)
            (v : TracialHilbert),
            ContinuousLinearMapWOT.toCLM (∑ a ∈ s, g a).val v =
              ∑ a ∈ s, ContinuousLinearMapWOT.toCLM (g a).val v := by
          intro ι s g v
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact congrArg (fun z => ContinuousLinearMapWOT.toCLM (g a).val v + z) ih
        rw [hsum_val]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hsum_val, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        change (A i p * B q j) • ContinuousLinearMapWOT.toCLM (M p q).val (x.ofLp j) =
          A i p • ContinuousLinearMapWOT.toCLM (M p q).val (B q j • x.ofLp j)
        rw [map_smul, smul_smul]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.smul_sum]
      refine congrArg (A i p • ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← map_sum]
    change ‖blockOp ((matLR A M B).map fun T => ContinuousLinearMapWOT.toCLM T.val)‖ ≤ _
    rw [hcomp]
    calc
      ‖(liftScalarCLM A).comp
          ((blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)).comp (liftScalarCLM B))‖
          ≤ ‖liftScalarCLM A‖ *
              ‖(blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)).comp (liftScalarCLM B)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖liftScalarCLM A‖ *
            (‖blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)‖ * ‖liftScalarCLM B‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖liftScalarCLM A‖ * ‖blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)‖ *
            ‖liftScalarCLM B‖ := by ring
      _ ≤ ‖A‖ * ‖blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)‖ * ‖B‖ :=
            mul3_le (norm_liftScalarCLM_le A) le_rfl (norm_liftScalarCLM_le B)
              (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg A) (norm_nonneg _)
  · change ‖blockOp ((of1 (1 : hyperfiniteFactor)).map fun T => ContinuousLinearMapWOT.toCLM T.val)‖ = 1
    have hmap : ((of1 (1 : hyperfiniteFactor)).map fun T => ContinuousLinearMapWOT.toCLM T.val) =
        of1 (1 : TracialHilbert →L[ℂ] TracialHilbert) := by
      ext i j; rfl
    rw [hmap, norm_blockOp_of1]
    have : Nontrivial TracialHilbert := ⟨⟨tracialVacuum, 0, by
      intro h
      have h1 := congrArg (fun f : TracialHilbert => f (0 : PauliIndex)) h
      simp [tracialVacuum, lp.single_apply] at h1⟩⟩
    exact ContinuousLinearMap.norm_id
  · intro S T
    change inner ℂ tracialVacuum
      (ContinuousLinearMapWOT.toCLM S.val tracialVacuum +
        ContinuousLinearMapWOT.toCLM T.val tracialVacuum) = _
    rw [inner_add_right]
    rfl
  · intro c T
    change inner ℂ tracialVacuum (c • ContinuousLinearMapWOT.toCLM T.val tracialVacuum) = _
    rw [inner_smul_right]
    rfl
  · change inner ℂ tracialVacuum (ContinuousLinearMapWOT.toCLM (1 : hyperfiniteFactor).val tracialVacuum) = 1
    simp [tracialVacuum]
  · intro T
    change ‖inner ℂ tracialVacuum (ContinuousLinearMapWOT.toCLM T.val tracialVacuum)‖ ≤
        ‖blockOp ((of1 T).map fun S => ContinuousLinearMapWOT.toCLM S.val)‖
    have hmap : ((of1 T).map fun S => ContinuousLinearMapWOT.toCLM S.val) =
        of1 (ContinuousLinearMapWOT.toCLM T.val) := by ext i j; rfl
    rw [hmap, norm_blockOp_of1]
    have hvac : ‖tracialVacuum‖ = 1 := by
      simp [tracialVacuum, lp.norm_single]
    calc
      ‖inner ℂ tracialVacuum (ContinuousLinearMapWOT.toCLM T.val tracialVacuum)‖
          ≤ ‖tracialVacuum‖ * ‖ContinuousLinearMapWOT.toCLM T.val tracialVacuum‖ :=
            norm_inner_le_norm _ _
      _ ≤ ‖tracialVacuum‖ * (‖ContinuousLinearMapWOT.toCLM T.val‖ * ‖tracialVacuum‖) := by
            gcongr
            exact (ContinuousLinearMapWOT.toCLM T.val).le_opNorm _
      _ = ‖ContinuousLinearMapWOT.toCLM T.val‖ := by rw [hvac]; ring

/-! ### Section 6: Complete isometric identification Φ : hyperfiniteOpSpace ≃ compatibleOpSpace -/

private def extractMat (T : TracialHilbert →L[ℂ] TracialHilbert) (n : ℕ) : Mat2 n :=
  Matrix.of fun u v =>
    ((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ))) (T tracialVacuum)

private lemma embedStep_single {n : ℕ} (u v : Word n) :
    embedStep (Matrix.single u v (1 : ℂ)) =
      ∑ c : Fin 2, Matrix.single (Fin.snoc u c) (Fin.snoc v c) (1 : ℂ) := by
  ext w z
  simp only [embedStep, Matrix.of_apply, Matrix.sum_apply, Matrix.single_apply]
  have hiff : ∀ c : Fin 2,
      (Fin.snoc u c = w ∧ Fin.snoc v c = z) ↔
        (w (Fin.last n) = z (Fin.last n) ∧ u = Fin.init w ∧ v = Fin.init z ∧
          c = z (Fin.last n)) := by
    intro c
    constructor
    · rintro ⟨hw, hz⟩
      have h1 : w (Fin.last n) = c := by rw [← hw, Fin.snoc_last]
      have h2 : z (Fin.last n) = c := by rw [← hz, Fin.snoc_last]
      have h3 : u = Fin.init w := by rw [← hw, Fin.init_snoc]
      have h4 : v = Fin.init z := by rw [← hz, Fin.init_snoc]
      exact ⟨h1.trans h2.symm, h3, h4, h2.symm⟩
    · rintro ⟨hlast, hu, hv, hc⟩
      refine ⟨?_, ?_⟩
      · rw [hc, ← hlast, hu, Fin.snoc_init_self]
      · rw [hc, hv, Fin.snoc_init_self]
  simp_rw [hiff]
  by_cases hlast : w (Fin.last n) = z (Fin.last n)
  · by_cases hu : u = Fin.init w
    · by_cases hv : v = Fin.init z
      · simp [hlast, hu, hv]
      · simp [hlast, hu, hv]
    · simp [hlast, hu]
  · simp [hlast]

private lemma extractMat_compatible (T : TracialHilbert →L[ℂ] TracialHilbert) (n : ℕ) :
    partialTrace (extractMat T (n + 1)) = extractMat T n := by
  ext u v
  simp only [partialTrace, extractMat, Matrix.of_apply, ← Finset.mul_sum, ← sum_inner]
  have hsum : ∑ c : Fin 2, embedVec (Matrix.single (Fin.snoc u c) (Fin.snoc v c) (1 : ℂ)) =
      embedVec (Matrix.single u v (1 : ℂ)) := by
    rw [← embedVec_embedStep, embedStep_single]
    simp only [Fin.sum_univ_two, embedVec_add]
  rw [hsum, pow_succ]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [h2]

private lemma trNormed_single_mul {n : ℕ} (u v : Word n) (A : Mat2 n) :
    trNormed ((Matrix.single u v (1 : ℂ))ᴴ * A) = ((2 : ℂ) ^ n)⁻¹ * A u v := by
  simp only [trNormed, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply]
  congr 1
  calc
    ∑ x : Word n, ∑ y : Word n, star (if u = y ∧ v = x then (1 : ℂ) else 0) * A y x
        = ∑ x : Word n, ∑ y : Word n, if u = y ∧ v = x then A u v else 0 := by
          congr 1 with x; congr 1 with y
          by_cases h : u = y ∧ v = x
          · rcases h with ⟨rfl, rfl⟩; simp
          · simp [h]
    _ = A u v := by simp [ite_and]

private lemma trNormed_expand_extractMat {n : ℕ} (A B : Mat2 n)
    (T : TracialHilbert →L[ℂ] TracialHilbert) :
    trNormed (Aᴴ * extractMat T n * B) =
      ∑ u : Word n, ∑ v : Word n,
        (B * Aᴴ) v u * inner ℂ (embedVec (Matrix.single u v (1 : ℂ))) (T tracialVacuum) := by
  rw [trNormed_mul_comm (Aᴴ * extractMat T n) B, ← Matrix.mul_assoc]
  simp only [trNormed, Matrix.trace, Matrix.diag, Matrix.mul_apply, extractMat, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1 with u
  congr 1 with v
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  calc
    ((2 : ℂ) ^ n)⁻¹ * ((B * Aᴴ) v u * (((2 : ℂ) ^ n) *
        inner ℂ (embedVec (Matrix.single u v 1)) (T tracialVacuum)))
        = (((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)) *
            ((B * Aᴴ) v u * inner ℂ (embedVec (Matrix.single u v 1)) (T tracialVacuum)) := by ring
    _ = (B * Aᴴ) v u * inner ℂ (embedVec (Matrix.single u v 1)) (T tracialVacuum) := by
          rw [inv_mul_cancel₀ h2, one_mul]

private def iterPartialTrace {n : ℕ} : ∀ k : ℕ, Mat2 (n + k) → Mat2 n
  | 0, X => X
  | k + 1, X => iterPartialTrace k (partialTrace X)

private lemma iterPartialTrace_bimodule {n : ℕ} :
    ∀ (k : ℕ) (A : Mat2 n) (X : Mat2 (n + k)) (B : Mat2 n),
      iterPartialTrace k (liftEmbed k A * X * liftEmbed k B) = A * iterPartialTrace k X * B
  | 0, _, _, _ => rfl
  | k + 1, A, X, B => by
    simp only [iterPartialTrace, liftEmbed, partialTrace_bimodule]
    exact iterPartialTrace_bimodule k A (partialTrace X) B

private lemma trNormed_iterPartialTrace {n : ℕ} :
    ∀ (k : ℕ) (X : Mat2 (n + k)), trNormed (iterPartialTrace k X) = trNormed X
  | 0, _ => rfl
  | k + 1, X => by
    rw [iterPartialTrace, trNormed_iterPartialTrace k, trNormed_partialTrace]

private lemma iterPartialTrace_eq_of_zero {n k : ℕ} (hk : k = 0) (C : Mat2 n)
    (h : n + k = n) :
    iterPartialTrace k (cast (congrArg Mat2 h.symm) C) = C := by
  subst hk; rfl

private lemma extractMat_leftMulOp_eq {m n : ℕ} (C : Mat2 m) (hnm : n ≤ m) :
    extractMat (leftMulOp C) n =
      iterPartialTrace (m - n) (cast (congrArg Mat2 (Nat.add_sub_of_le hnm).symm) C) := by
  ext u v
  have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hsub : n + (m - n) = m := Nat.add_sub_of_le hnm
  set C' : Mat2 (n + (m - n)) := cast (congrArg Mat2 hsub.symm) C
  have hL : leftMulOp C = leftMulOp C' := (leftMulOp_cast hsub.symm C).symm
  calc
    extractMat (leftMulOp C) n u v
        = ((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v 1)) (leftMulOp C' tracialVacuum) := by
          rw [extractMat, Matrix.of_apply, hL]
    _ = ((2 : ℂ) ^ n) * inner ℂ (embedVec (liftEmbed (m - n) (Matrix.single u v 1))) (embedVec C') := by
          rw [embedVec_liftEmbed, ← embedVec_one (n + (m - n)), leftMulOp_embedVec, Matrix.mul_one]
    _ = ((2 : ℂ) ^ n) * trNormed ((liftEmbed (m - n) (Matrix.single u v 1))ᴴ * C') := by
          rw [inner_embedVec]
    _ = ((2 : ℂ) ^ n) * trNormed ((Matrix.single u v 1)ᴴ * iterPartialTrace (m - n) C') := by
          have hconj : ∀ (k : ℕ) (X : Mat2 n), (liftEmbed k X)ᴴ = liftEmbed k (Xᴴ) := by
            intro k X
            induction k with
            | zero => rfl
            | succ k ih => rw [liftEmbed, ← embedStep_conjTranspose, ih]; rfl
          have hone : ∀ (k : ℕ), liftEmbed k (1 : Mat2 n) = 1 := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih => rw [liftEmbed, ih, embedStep_one]
          rw [hconj, ← trNormed_iterPartialTrace (m - n), ← Matrix.mul_one (liftEmbed (m - n) _ * C'),
            ← hone (m - n), iterPartialTrace_bimodule, Matrix.mul_one]
    _ = iterPartialTrace (m - n) C' u v := by
          rw [trNormed_single_mul, mul_inv_cancel_left₀ h2]

private lemma extractMat_leftMulOp_ge {m n : ℕ} (C : Mat2 m) (hmn : m ≤ n) :
    extractMat (leftMulOp C) n =
      cast (congrArg Mat2 (Nat.add_sub_of_le hmn)) (liftEmbed (n - m) C) := by
  have hsub : m + (n - m) = n := Nat.add_sub_of_le hmn
  set C' : Mat2 n := cast (congrArg Mat2 hsub) (liftEmbed (n - m) C)
  have hL : leftMulOp C = leftMulOp C' :=
    (leftMulOp_liftEmbed (n - m) C).symm.trans (leftMulOp_cast hsub (liftEmbed (n - m) C)).symm
  rw [hL, extractMat_leftMulOp_eq C' (le_refl n)]
  exact iterPartialTrace_eq_of_zero (Nat.sub_self n) C' (Nat.add_sub_of_le (le_refl n))

/-- Fundamental bilinear identity: every operator in `hyperfiniteFactor` is determined on
local vectors `embedVec A, embedVec B` by its extracted matrix `extractMat T n`. -/
private lemma inner_embedVec_hyperfinite (T : hyperfiniteFactor) {n : ℕ} (A B : Mat2 n) :
    inner ℂ (embedVec A) (ContinuousLinearMapWOT.toCLM T.val (embedVec B)) =
      trNormed (Aᴴ * extractMat (ContinuousLinearMapWOT.toCLM T.val) n * B) := by
  let F : (TracialHilbert →WOT[ℂ] TracialHilbert) → ℂ := fun S =>
    inner ℂ (embedVec A) (S (embedVec B)) -
      ∑ u : Word n, ∑ v : Word n,
        (B * Aᴴ) v u * inner ℂ (embedVec (Matrix.single u v (1 : ℂ))) (S tracialVacuum)
  have hcont : Continuous F := by
    refine Continuous.sub ?_ ?_
    · exact (ContinuousLinearMapWOT.continuous_iff.mp continuous_id) (embedVec B) (embedVec A)
    · refine continuous_finsetSum _ fun u _ => continuous_finsetSum _ fun v _ => ?_
      exact continuous_const.mul
        ((ContinuousLinearMapWOT.continuous_iff.mp continuous_id)
          tracialVacuum (embedVec (Matrix.single u v 1)))
  have hclosed : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hcont
  have hsub : finiteLeftMultipliers ⊆ F ⁻¹' {0} := by
    rintro S ⟨m, C, hC⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, F, sub_eq_zero]
    have hS : ContinuousLinearMapWOT.toCLM S = leftMulOp C := isLeftMulOp_unique hC
    change inner ℂ (embedVec A) (ContinuousLinearMapWOT.toCLM S (embedVec B)) =
      ∑ u : Word n, ∑ v : Word n,
        (B * Aᴴ) v u * inner ℂ (embedVec (Matrix.single u v (1 : ℂ)))
          (ContinuousLinearMapWOT.toCLM S tracialVacuum)
    refine Eq.trans ?_ (trNormed_expand_extractMat A B (ContinuousLinearMapWOT.toCLM S))
    rw [hS]
    let k := max n m
    have hnk : n ≤ k := le_max_left n m
    have hmk : m ≤ k := le_max_right n m
    have hsub1 : n + (k - n) = k := Nat.add_sub_of_le hnk
    have hsub2 : m + (k - m) = k := Nat.add_sub_of_le hmk
    let Ck : Mat2 k := cast (congrArg Mat2 hsub2) (liftEmbed (k - m) C)
    have hLC : leftMulOp C = leftMulOp Ck :=
      (leftMulOp_liftEmbed (k - m) C).symm.trans (leftMulOp_cast hsub2 (liftEmbed (k - m) C)).symm
    rw [hLC, extractMat_leftMulOp_eq Ck hnk]
    set Ck' : Mat2 (n + (k - n)) := cast (congrArg Mat2 hsub1.symm) Ck
    have hLCk : leftMulOp Ck = leftMulOp Ck' := (leftMulOp_cast hsub1.symm Ck).symm
    rw [hLCk, ← embedVec_liftEmbed (k - n) A, ← embedVec_liftEmbed (k - n) B,
      leftMulOp_embedVec, inner_embedVec]
    have hconj : ∀ (d : ℕ) (X : Mat2 n), (liftEmbed d X)ᴴ = liftEmbed d (Xᴴ) := by
      intro d X
      induction d with
      | zero => rfl
      | succ d ih => rw [liftEmbed, ← embedStep_conjTranspose, ih]; rfl
    rw [hconj, ← Matrix.mul_assoc, ← trNormed_iterPartialTrace (k - n),
      iterPartialTrace_bimodule]
  have hmem : T.val ∈ closure finiteLeftMultipliers := by
    rw [← hyperfiniteFactor_eq_closure]
    exact T.property
  have h0 := closure_minimal hsub hclosed hmem
  simp only [Set.mem_preimage, Set.mem_singleton_iff, F, sub_eq_zero] at h0
  exact h0.trans (trNormed_expand_extractMat A B (ContinuousLinearMapWOT.toCLM T.val)).symm

/-- Complete contractivity of `extractMat` at every level `n` and amplification `k`. -/
private lemma norm_ampMat_extractMat_le {k : ℕ}
    (M : Matrix (Fin k) (Fin k) hyperfiniteFactor) (n : ℕ) :
    ‖ampMatRaw (M.map fun T => extractMat (ContinuousLinearMapWOT.toCLM T.val) n)‖ ≤
      hyperfiniteOpSpace.matNorm k M := by
  let BM := blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)
  refine l2_opNorm_le_of_sq _ (norm_nonneg BM) fun ξ => ?_
  set η : Fin k × Word n → ℂ :=
    ampMatRaw (M.map fun T => extractMat (ContinuousLinearMapWOT.toCLM T.val) n) *ᵥ ξ
  let e0 : Word n := fun _ => 0
  let colMat : (Fin k × Word n → ℂ) → Fin k → Mat2 n := fun ζ j =>
    Matrix.of fun u w => if w = e0 then ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ζ (j, u) else 0
  let x : PiLp 2 (fun _ : Fin k => TracialHilbert) :=
    WithLp.toLp 2 fun j => embedVec (colMat ξ j)
  let y : PiLp 2 (fun _ : Fin k => TracialHilbert) :=
    WithLp.toLp 2 fun i => embedVec (colMat η i)
  have hnorm_vec : ∀ ζ : Fin k × Word n → ℂ,
      ‖(WithLp.toLp 2 fun j => embedVec (colMat ζ j) :
        PiLp 2 (fun _ : Fin k => TracialHilbert))‖ ^ 2 = ∑ q : Fin k × Word n, ‖ζ q‖ ^ 2 := by
    intro ζ
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    congr 1 with j
    rw [norm_sq_embedVec, trNormed_self_sq_re]
    have hinner : ∑ w : Word n, ∑ u : Word n,
        ‖colMat ζ j u w‖ ^ 2 = (2 : ℝ) ^ n * ∑ u : Word n, ‖ζ (j, u)‖ ^ 2 := by
      rw [Finset.sum_eq_single e0]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [colMat, Matrix.of_apply, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
      · intro w _ hw
        exact Finset.sum_eq_zero fun u _ => by simp [colMat, hw]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hinner, inv_mul_cancel_left₀ (by positivity)]
  have hinner_eq : inner ℂ y (BM x) = ∑ p : Fin k × Word n, ((‖η p‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin k,
        inner ℂ (y.ofLp i) ((BM x).ofLp i) = ∑ u : Word n, ((‖η (i, u)‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      simp only [BM, blockOp_apply_ofLp, Matrix.map_apply, x, y, inner_sum]
      have h1 : ∀ j : Fin k,
          inner ℂ (embedVec (colMat η i))
              (ContinuousLinearMapWOT.toCLM (M i j).val (embedVec (colMat ξ j))) =
            ∑ u : Word n, ∑ v : Word n,
              star (η (i, u)) * extractMat (ContinuousLinearMapWOT.toCLM (M i j).val) n u v *
                ξ (j, v) := by
        intro j
        rw [inner_embedVec_hyperfinite]
        simp only [trNormed, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply, colMat, Matrix.of_apply]
        have h2 : ∀ w : Word n,
            (∑ v : Word n,
                (∑ u : Word n,
                    star (if w = e0 then ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * η (i, u) else 0) *
                      extractMat (ContinuousLinearMapWOT.toCLM (M i j).val) n u v) *
                  (if w = e0 then ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ξ (j, v) else 0)) =
              if w = e0 then
                ((2 : ℂ) ^ n) * ∑ u : Word n, ∑ v : Word n,
                  star (η (i, u)) * extractMat (ContinuousLinearMapWOT.toCLM (M i j).val) n u v *
                    ξ (j, v)
              else 0 := by
          intro w
          by_cases hw : w = e0
          · subst hw
            have hst : ∀ u : Word n,
                star (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * η (i, u)) =
                  star (η (i, u)) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := fun u => by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal]
              exact mul_comm _ _
            simp only [↓reduceIte, hst, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1 with u
            congr 1 with v
            have hs : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) *
                ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) = (2 : ℂ) ^ n := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
              simp
            calc
              star (η (i, u)) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) *
                  extractMat (ContinuousLinearMapWOT.toCLM (M i j).val) n u v *
                  (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ξ (j, v))
                  = (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) *
                      (star (η (i, u)) *
                        extractMat (ContinuousLinearMapWOT.toCLM (M i j).val) n u v * ξ (j, v)) := by
                    ring
              _ = (2 : ℂ) ^ n * (star (η (i, u)) *
                    extractMat (ContinuousLinearMapWOT.toCLM (M i j).val) n u v * ξ (j, v)) := by
                    rw [hs]
          · simp [hw]
        simp_rw [h2]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2ne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
        rw [inv_mul_cancel_left₀ h2ne]
      simp_rw [h1]
      rw [Finset.sum_comm]
      congr 1 with u
      have hη : η (i, u) =
          ∑ j : Fin k, ∑ v : Word n,
            extractMat (ContinuousLinearMapWOT.toCLM (M i j).val) n u v * ξ (j, v) := by
        simp [η, Matrix.mulVec, dotProduct, ampMatRaw, Fintype.sum_prod_type]
      calc
        ∑ j : Fin k, ∑ v : Word n,
            star (η (i, u)) * extractMat (ContinuousLinearMapWOT.toCLM (M i j).val) n u v *
              ξ (j, v)
            = star (η (i, u)) * η (i, u) := by
              rw [hη, Finset.mul_sum]
              congr 1 with j
              rw [Finset.mul_sum]
              congr 1 with v
              ring
        _ = ((‖η (i, u)‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Fintype.sum_prod_type]
    congr 1 with i
    exact hterm i
  have hSy_eq : ∑ p : Fin k × Word n, ‖η p‖ ^ 2 = ‖inner ℂ y (BM x)‖ := by
    rw [hinner_eq, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hbound : ∑ p : Fin k × Word n, ‖η p‖ ^ 2 ≤ ‖y‖ * (‖BM‖ * ‖x‖) := by
    rw [hSy_eq]
    calc
      ‖inner ℂ y (BM x)‖ ≤ ‖y‖ * ‖BM x‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖BM‖ * ‖x‖) := mul_le_mul_of_nonneg_left (BM.le_opNorm x) (norm_nonneg y)
  set Sy := ∑ p : Fin k × Word n, ‖η p‖ ^ 2
  set Sx := ∑ q : Fin k × Word n, ‖ξ q‖ ^ 2
  have hy_eq : ‖y‖ ^ 2 = Sy := hnorm_vec η
  have hx_eq : ‖x‖ ^ 2 = Sx := hnorm_vec ξ
  by_cases h0 : ‖y‖ = 0
  · have hSy0 : Sy = 0 := by rw [← hy_eq, h0]; norm_num
    rw [hSy0]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm h0)
    have hle : ‖y‖ ≤ ‖BM‖ * ‖x‖ := by
      have h1 : ‖y‖ * ‖y‖ ≤ ‖y‖ * (‖BM‖ * ‖x‖) := by
        rw [← sq, hy_eq]
        exact hbound
      exact le_of_mul_le_mul_left h1 hpos
    have hsq := pow_le_pow_left₀ (norm_nonneg y) hle 2
    rw [hy_eq, mul_pow, hx_eq] at hsq
    exact hsq

/-- Forward map Φ : hyperfiniteFactor -> compatibleSubmodule. -/
private def phiMap (T : hyperfiniteFactor) : compatibleSubmodule :=
  ⟨extractMat (ContinuousLinearMapWOT.toCLM T.val), by
    refine ⟨extractMat_compatible _, ‖ContinuousLinearMapWOT.toCLM T.val‖, fun n => ?_⟩
    have h := norm_ampMat_extractMat_le (of1 T) n
    have h1 : ‖ampMatRaw ((of1 T).map fun S => extractMat (ContinuousLinearMapWOT.toCLM S.val) n)‖ =
        ‖extractMat (ContinuousLinearMapWOT.toCLM T.val) n‖ := by
      let e : Word n ≃ Fin 1 × Word n :=
        { toFun := fun u => (0, u)
          invFun := fun p => p.2
          left_inv := fun _ => rfl
          right_inv := fun ⟨i, u⟩ => by fin_cases i; rfl }
      have hEQ : ampMatRaw ((of1 T).map fun S => extractMat (ContinuousLinearMapWOT.toCLM S.val) n) =
          Matrix.reindex e e (extractMat (ContinuousLinearMapWOT.toCLM T.val) n) := by
        ext ⟨i, u⟩ ⟨j, v⟩; fin_cases i; fin_cases j; rfl
      rw [hEQ, l2_opNorm_reindex]
    have h2 : hyperfiniteOpSpace.matNorm 1 (of1 T) = ‖ContinuousLinearMapWOT.toCLM T.val‖ := by
      have hmap : ((of1 T).map fun S => ContinuousLinearMapWOT.toCLM S.val) =
          of1 (ContinuousLinearMapWOT.toCLM T.val) := by ext i j; rfl
      change ‖blockOp ((of1 T).map fun S => ContinuousLinearMapWOT.toCLM S.val)‖ = _
      rw [hmap, norm_blockOp_of1]
    exact (h1.symm.trans_le h).trans_eq h2⟩

private lemma isUCCS_phiMap : IsUCCS hyperfiniteOpSpace compatibleOpSpace phiMap := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S T
    refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    change ((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ)))
        (ContinuousLinearMapWOT.toCLM S.val tracialVacuum +
          ContinuousLinearMapWOT.toCLM T.val tracialVacuum) =
      ((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ)))
          (ContinuousLinearMapWOT.toCLM S.val tracialVacuum) +
        ((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ)))
          (ContinuousLinearMapWOT.toCLM T.val tracialVacuum)
    rw [inner_add_right, mul_add]
  · intro c T
    refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    change ((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ)))
        (c • ContinuousLinearMapWOT.toCLM T.val tracialVacuum) =
      c * (((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ)))
        (ContinuousLinearMapWOT.toCLM T.val tracialVacuum))
    rw [inner_smul_right]
    ring
  · refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    have h1 : ContinuousLinearMapWOT.toCLM (1 : hyperfiniteFactor).val = leftMulOp (1 : Mat2 n) := by
      rw [leftMulOp_one]
      rfl
    change extractMat (ContinuousLinearMapWOT.toCLM (1 : hyperfiniteFactor).val) n u v = (1 : Mat2 n) u v
    rw [h1, extractMat_leftMulOp_eq (1 : Mat2 n) (le_refl n),
      iterPartialTrace_eq_of_zero (Nat.sub_self n) (1 : Mat2 n) (Nat.add_sub_of_le (le_refl n))]
  · intro T
    change extractMat (ContinuousLinearMapWOT.toCLM T.val) 0 Fin.elim0 Fin.elim0 = tracialState T
    have hsingle : Matrix.single (Fin.elim0 : Word 0) (Fin.elim0 : Word 0) (1 : ℂ) = 1 := by
      ext u v
      have hu : u = Fin.elim0 := Subsingleton.elim _ _
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      subst hu; subst hv
      simp
    simp only [extractMat, Matrix.of_apply, pow_zero, one_mul, hsingle, embedVec_one]
    rfl
  · intro k M
    refine compatibleNorm_le_of_forall (M.map phiMap) fun n => ?_
    have hEQ : ampMat (M.map phiMap) n =
        ampMatRaw (M.map fun T => extractMat (ContinuousLinearMapWOT.toCLM T.val) n) := by
      ext ⟨i, u⟩ ⟨j, v⟩; rfl
    rw [hEQ]
    exact norm_ampMat_extractMat_le M n

/-- Helper for SOT convergence of `leftMulOp (x.val n)` on a compatible family `x`. -/
private lemma compatible_iterPartialTrace (x : compatibleSubmodule) :
    ∀ (n k : ℕ), iterPartialTrace k (x.val (n + k)) = x.val n
  | _, 0 => rfl
  | n, k + 1 => by
    change iterPartialTrace k (partialTrace (x.val ((n + k) + 1))) = x.val n
    rw [x.property.1 (n + k)]
    exact compatible_iterPartialTrace x n k

private lemma leftMulOp_compatible_pythagoras (x : compatibleSubmodule)
    {m n₁ n₂ : ℕ} (hm : m ≤ n₁) (h12 : n₁ ≤ n₂) (B : Mat2 m) :
    ‖leftMulOp (x.val n₂) (embedVec B) - leftMulOp (x.val n₁) (embedVec B)‖ ^ 2 =
      ‖leftMulOp (x.val n₂) (embedVec B)‖ ^ 2 - ‖leftMulOp (x.val n₁) (embedVec B)‖ ^ 2 := by
  have hsub1 : m + (n₁ - m) = n₁ := Nat.add_sub_of_le hm
  have hsub2 : n₁ + (n₂ - n₁) = n₂ := Nat.add_sub_of_le h12
  let B₁ : Mat2 n₁ := cast (congrArg Mat2 hsub1) (liftEmbed (n₁ - m) B)
  have hB₁ : embedVec B₁ = embedVec B :=
    (embedVec_cast hsub1 (liftEmbed (n₁ - m) B)).trans (embedVec_liftEmbed (n₁ - m) B)
  let u₁ : TracialHilbert := leftMulOp (x.val n₁) (embedVec B)
  let u₂ : TracialHilbert := leftMulOp (x.val n₂) (embedVec B)
  have horth : inner ℂ u₁ (u₂ - u₁) = 0 := by
    have hu₁ : u₁ = embedVec (x.val n₁ * B₁) := by
      simp only [u₁, ← hB₁, leftMulOp_embedVec]
    let x₂' : Mat2 (n₁ + (n₂ - n₁)) := cast (congrArg Mat2 hsub2.symm) (x.val n₂)
    have hx₂ : leftMulOp (x.val n₂) = leftMulOp x₂' := (leftMulOp_cast hsub2.symm (x.val n₂)).symm
    have hu₂ : u₂ = embedVec (x₂' * liftEmbed (n₂ - n₁) B₁) := by
      simp only [u₂, hx₂, ← hB₁, ← embedVec_liftEmbed (n₂ - n₁) B₁, leftMulOp_embedVec]
    have hu₁' : u₁ = embedVec (liftEmbed (n₂ - n₁) (x.val n₁ * B₁)) := by
      rw [hu₁, embedVec_liftEmbed]
    have hdiff : u₂ - u₁ = embedVec (x₂' * liftEmbed (n₂ - n₁) B₁ -
        liftEmbed (n₂ - n₁) (x.val n₁ * B₁)) := by
      rw [hu₂, hu₁']
      have hneg := embedVec_smul (-1 : ℂ) (liftEmbed (n₂ - n₁) (x.val n₁ * B₁))
      have hadd := embedVec_add (x₂' * liftEmbed (n₂ - n₁) B₁)
        ((-1 : ℂ) • liftEmbed (n₂ - n₁) (x.val n₁ * B₁))
      simp only [neg_one_smul] at hneg hadd
      rw [sub_eq_add_neg, sub_eq_add_neg, ← hneg, ← hadd]
    rw [hdiff, hu₁', inner_embedVec]
    have hconj : ∀ (d : ℕ) (Y : Mat2 n₁), (liftEmbed d Y)ᴴ = liftEmbed d (Yᴴ) := by
      intro d Y
      induction d with
      | zero => rfl
      | succ d ih => rw [liftEmbed, ← embedStep_conjTranspose, ih]; rfl
    have hmul_lift : ∀ (d : ℕ) (Y Z : Mat2 n₁),
        liftEmbed d (Y * Z) = liftEmbed d Y * liftEmbed d Z := by
      intro d Y Z
      induction d with
      | zero => rfl
      | succ d ih => rw [liftEmbed, liftEmbed, liftEmbed, ih, embedStep_mul]
    have hE : iterPartialTrace (n₂ - n₁) x₂' = x.val n₁ := by
      have hcast : x₂' = x.val (n₁ + (n₂ - n₁)) := compatible_val_cast x hsub2.symm
      rw [hcast]
      exact compatible_iterPartialTrace x n₁ (n₂ - n₁)
    rw [Matrix.mul_sub, sub_eq_add_neg, trNormed_add, ← Matrix.mul_assoc, hconj,
      ← trNormed_iterPartialTrace (n₂ - n₁) (liftEmbed (n₂ - n₁) (x.val n₁ * B₁)ᴴ * x₂' *
        liftEmbed (n₂ - n₁) B₁),
      iterPartialTrace_bimodule, hE]
    have hneg_tr : trNormed (-(liftEmbed (n₂ - n₁) (x.val n₁ * B₁)ᴴ *
        liftEmbed (n₂ - n₁) (x.val n₁ * B₁))) =
        -trNormed ((x.val n₁ * B₁)ᴴ * (x.val n₁ * B₁)) := by
      have hs := trNormed_smul (-1 : ℂ) (liftEmbed (n₂ - n₁) (x.val n₁ * B₁)ᴴ *
        liftEmbed (n₂ - n₁) (x.val n₁ * B₁))
      simp only [neg_one_smul, neg_one_mul] at hs
      rw [hs, ← hmul_lift]
      have htr_lift : ∀ (d : ℕ) (Y : Mat2 n₁), trNormed (liftEmbed d Y) = trNormed Y := by
        intro d Y
        induction d with
        | zero => rfl
        | succ d ih => rw [liftEmbed, trNormed_embedStep, ih]
      rw [htr_lift]
    rw [Matrix.mul_assoc, hneg_tr]
    ring
  have hnorm2 : ‖u₂‖ ^ 2 = ‖u₁ + (u₂ - u₁)‖ ^ 2 := by rw [add_sub_cancel]
  rw [hnorm2, norm_add_sq (𝕜 := ℂ), horth]
  simp
  ring

private lemma cauchySeq_leftMulOp_single (x : compatibleSubmodule) (s : PauliIndex) :
    CauchySeq (fun n : ℕ => leftMulOp (x.val n) (lp.single 2 s 1)) := by
  let m : ℕ := s.support.sup id + 1
  have hs_eq : lp.single 2 s (1 : ℂ) = embedVec (basisMat (prefixOf m s)) := by
    rw [embedVec_basisMat]
    congr 1
    refine Finsupp.ext fun k => ?_
    by_cases hk : k < m
    · exact (replacePrefix_apply_lt (prefixOf m s) 0 hk).symm
    · rw [replacePrefix_apply_ge _ _ (not_lt.mp hk)]
      simp only [Finsupp.zero_apply]
      by_contra hne
      have hmem : k ∈ s.support := Finsupp.mem_support_iff.mpr hne
      have hle : k ≤ s.support.sup id := Finset.le_sup (f := id) hmem
      omega
  rcases x.property.2 with ⟨C, hC⟩
  let seq : ℕ → ℝ := fun k => ‖leftMulOp (x.val (m + k)) (embedVec (basisMat (prefixOf m s)))‖ ^ 2
  have hmono : Monotone seq := by
    refine monotone_nat_of_le_succ fun k => ?_
    have hpy := leftMulOp_compatible_pythagoras x (Nat.le_add_right m k) (Nat.le_succ (m + k))
      (basisMat (prefixOf m s))
    have hnn : 0 ≤ ‖leftMulOp (x.val (m + (k + 1))) (embedVec (basisMat (prefixOf m s))) -
        leftMulOp (x.val (m + k)) (embedVec (basisMat (prefixOf m s)))‖ ^ 2 := sq_nonneg _
    change ‖leftMulOp (x.val (m + (k + 1))) (embedVec (basisMat (prefixOf m s))) -
        leftMulOp (x.val (m + k)) (embedVec (basisMat (prefixOf m s)))‖ ^ 2 =
      ‖leftMulOp (x.val (m + (k + 1))) (embedVec (basisMat (prefixOf m s)))‖ ^ 2 -
        ‖leftMulOp (x.val (m + k)) (embedVec (basisMat (prefixOf m s)))‖ ^ 2 at hpy
    dsimp [seq]
    linarith
  have hbdd : BddAbove (Set.range seq) := by
    refine ⟨(max 0 C) ^ 2 * ‖embedVec (basisMat (prefixOf m s))‖ ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [seq]
    have h1 : ‖leftMulOp (x.val (m + k)) (embedVec (basisMat (prefixOf m s)))‖ ≤
        max 0 C * ‖embedVec (basisMat (prefixOf m s))‖ := by
      calc
        ‖leftMulOp (x.val (m + k)) (embedVec (basisMat (prefixOf m s)))‖
            ≤ ‖leftMulOp (x.val (m + k))‖ * ‖embedVec (basisMat (prefixOf m s))‖ :=
              (leftMulOp _).le_opNorm _
        _ = ‖x.val (m + k)‖ * ‖embedVec (basisMat (prefixOf m s))‖ := by rw [norm_leftMulOp]
        _ ≤ max 0 C * ‖embedVec (basisMat (prefixOf m s))‖ := by
              gcongr
              exact (hC (m + k)).trans (le_max_right _ _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at hsq
    exact hsq
  have hcauchy_seq : CauchySeq seq := (tendsto_atTop_ciSup hmono hbdd).cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy_seq ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy_seq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨m + N, fun a ha b hb => ?_⟩
  rw [dist_eq_norm, hs_eq]
  wlog hab : a ≤ b generalizing a b
  · rw [norm_sub_rev]
    exact this b hb a ha (le_of_not_ge hab)
  have hpy := leftMulOp_compatible_pythagoras x (by omega : m ≤ a) hab (basisMat (prefixOf m s))
  have ha_eq : a = m + (a - m) := by omega
  have hb_eq : b = m + (b - m) := by omega
  have hdist := hN (b - m) (by omega) (a - m) (by omega)
  rw [Real.dist_eq] at hdist
  have hsq : ‖leftMulOp (x.val a) (embedVec (basisMat (prefixOf m s))) -
      leftMulOp (x.val b) (embedVec (basisMat (prefixOf m s)))‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_rev, hpy]
    have hle : seq (b - m) - seq (a - m) ≤ |seq (b - m) - seq (a - m)| := le_abs_self _
    have hseq_eq : ‖leftMulOp (x.val b) (embedVec (basisMat (prefixOf m s)))‖ ^ 2 -
        ‖leftMulOp (x.val a) (embedVec (basisMat (prefixOf m s)))‖ ^ 2 =
        seq (b - m) - seq (a - m) := by
      dsimp [seq]
      rw [← ha_eq, ← hb_eq]
    rw [hseq_eq]
    exact lt_of_le_of_lt hle hdist
  exact (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hε)).mp hsq

private lemma cauchySeq_leftMulOp_apply (x : compatibleSubmodule) (ξ : TracialHilbert) :
    CauchySeq (fun n : ℕ => leftMulOp (x.val n) ξ) := by
  rcases x.property.2 with ⟨C, hC⟩
  let M : ℝ := max 0 C + 1
  have hMpos : 0 < M := by positivity
  have hbound : ∀ n : ℕ, ‖leftMulOp (x.val n)‖ ≤ M := fun n => by
    rw [norm_leftMulOp]
    have := (hC n).trans (le_max_right 0 C)
    linarith
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsum : HasSum (fun s : PauliIndex => ξ s • lp.single 2 s (1 : ℂ)) ξ := by
    have h1 := lp.hasSum_single ENNReal.ofNat_ne_top ξ
    refine h1.congr_fun fun s => ?_
    ext t
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    split_ifs <;> ring
  have hδ : 0 < ε / (3 * M) := by positivity
  have hsum' : Tendsto (fun s : Finset PauliIndex => ∑ b ∈ s, ξ b • lp.single 2 b (1 : ℂ))
      atTop (nhds ξ) := hsum
  rw [Metric.tendsto_atTop] at hsum'
  obtain ⟨F, hF⟩ := hsum' (ε / (3 * M)) hδ
  have hFdist : ‖(∑ s ∈ F, ξ s • lp.single 2 s (1 : ℂ)) - ξ‖ < ε / (3 * M) := by
    simpa [dist_eq_norm] using hF F (le_refl F)
  let v : TracialHilbert := ∑ s ∈ F, ξ s • lp.single 2 s (1 : ℂ)
  have hv_cauchy : CauchySeq (fun n : ℕ => leftMulOp (x.val n) v) := by
    have hsingle : ∀ s : PauliIndex, ∃ y : TracialHilbert,
        Tendsto (fun n : ℕ => leftMulOp (x.val n) (lp.single 2 s (1 : ℂ))) atTop (nhds y) :=
      fun s => cauchySeq_tendsto_of_complete (cauchySeq_leftMulOp_single x s)
    choose y hy using hsingle
    have ht : Tendsto (fun n : ℕ => ∑ s ∈ F, ξ s • leftMulOp (x.val n) (lp.single 2 s (1 : ℂ)))
        atTop (nhds (∑ s ∈ F, ξ s • y s)) :=
      tendsto_finsetSum F fun s _ => (hy s).const_smul (ξ s)
    have hdecomp : (fun n : ℕ => leftMulOp (x.val n) v) =
        fun n => ∑ s ∈ F, ξ s • leftMulOp (x.val n) (lp.single 2 s (1 : ℂ)) := by
      funext n
      simp [v, map_sum, map_smul]
    rw [hdecomp]
    exact ht.cauchySeq
  rw [Metric.cauchySeq_iff] at hv_cauchy
  obtain ⟨N, hN⟩ := hv_cauchy (ε / 3) (by positivity)
  refine ⟨N, fun a ha b hb => ?_⟩
  rw [dist_eq_norm]
  have hsplit : leftMulOp (x.val a) ξ - leftMulOp (x.val b) ξ =
      leftMulOp (x.val a) (ξ - v) + (leftMulOp (x.val a) v - leftMulOp (x.val b) v) +
        leftMulOp (x.val b) (v - ξ) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  have h1 : ‖leftMulOp (x.val a) (ξ - v)‖ < ε / 3 := by
    calc
      ‖leftMulOp (x.val a) (ξ - v)‖ ≤ ‖leftMulOp (x.val a)‖ * ‖ξ - v‖ := (leftMulOp _).le_opNorm _
      _ ≤ M * ‖v - ξ‖ := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_right (hbound a) (norm_nonneg _)
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hFdist hMpos
      _ = ε / 3 := by field_simp [ne_of_gt hMpos]
  have h2 : ‖leftMulOp (x.val a) v - leftMulOp (x.val b) v‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN a ha b hb
  have h3 : ‖leftMulOp (x.val b) (v - ξ)‖ < ε / 3 := by
    calc
      ‖leftMulOp (x.val b) (v - ξ)‖ ≤ ‖leftMulOp (x.val b)‖ * ‖v - ξ‖ := (leftMulOp _).le_opNorm _
      _ ≤ M * ‖v - ξ‖ := mul_le_mul_of_nonneg_right (hbound b) (norm_nonneg _)
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hFdist hMpos
      _ = ε / 3 := by field_simp [ne_of_gt hMpos]
  calc
    ‖leftMulOp (x.val a) (ξ - v) + (leftMulOp (x.val a) v - leftMulOp (x.val b) v) +
        leftMulOp (x.val b) (v - ξ)‖
        ≤ ‖leftMulOp (x.val a) (ξ - v) + (leftMulOp (x.val a) v - leftMulOp (x.val b) v)‖ +
            ‖leftMulOp (x.val b) (v - ξ)‖ := norm_add_le _ _
    _ ≤ (‖leftMulOp (x.val a) (ξ - v)‖ + ‖leftMulOp (x.val a) v - leftMulOp (x.val b) v‖) +
          ‖leftMulOp (x.val b) (v - ξ)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private def psiFun (x : compatibleSubmodule) (ξ : TracialHilbert) : TracialHilbert :=
  limUnder atTop (fun n : ℕ => leftMulOp (x.val n) ξ)

private lemma tendsto_leftMulOp_psiFun (x : compatibleSubmodule) (ξ : TracialHilbert) :
    Tendsto (fun n : ℕ => leftMulOp (x.val n) ξ) atTop (nhds (psiFun x ξ)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_leftMulOp_apply x ξ)
  have hlim : psiFun x ξ = y := hy.limUnder_eq
  rw [hlim]
  exact hy

private def psiCLM (x : compatibleSubmodule) : TracialHilbert →L[ℂ] TracialHilbert :=
  LinearMap.mkContinuous
    { toFun := psiFun x
      map_add' := fun ξ η => by
        have h1 := tendsto_leftMulOp_psiFun x (ξ + η)
        have h2 := (tendsto_leftMulOp_psiFun x ξ).add (tendsto_leftMulOp_psiFun x η)
        simp only [map_add] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun c ξ => by
        have h1 := tendsto_leftMulOp_psiFun x (c • ξ)
        have h2 := (tendsto_leftMulOp_psiFun x ξ).const_smul c
        simp only [map_smul] at h1
        exact tendsto_nhds_unique h1 h2 }
    (compatibleOpSpace.matNorm 1 (of1 x))
    (fun ξ => by
      have ht := (tendsto_leftMulOp_psiFun x ξ).norm
      refine le_of_tendsto ht (Eventually.of_forall fun n => ?_)
      calc
        ‖leftMulOp (x.val n) ξ‖ ≤ ‖leftMulOp (x.val n)‖ * ‖ξ‖ := (leftMulOp _).le_opNorm ξ
        _ = ‖x.val n‖ * ‖ξ‖ := by rw [norm_leftMulOp]
        _ = ‖ampMat (of1 x) n‖ * ‖ξ‖ := by rw [l2_opNorm_ampMat_of1]
        _ ≤ compatibleOpSpace.matNorm 1 (of1 x) * ‖ξ‖ :=
              mul_le_mul_of_nonneg_right (ampMat_le_compatibleNorm (of1 x) n) (norm_nonneg ξ))

private lemma tendsto_leftMulOp_psiCLM_wot (x : compatibleSubmodule) :
    Tendsto (fun n : ℕ => ContinuousLinearMapWOT.ofCLM (leftMulOp (x.val n))) atTop
      (nhds (ContinuousLinearMapWOT.ofCLM (psiCLM x))) := by
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro ξ η
  exact Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := η))
    (tendsto_leftMulOp_psiFun x ξ)

/-- Inverse map Ψ : compatibleSubmodule -> hyperfiniteFactor. -/
private def psiMap (x : compatibleSubmodule) : hyperfiniteFactor :=
  ⟨ContinuousLinearMapWOT.ofCLM (psiCLM x), by
    show ContinuousLinearMapWOT.ofCLM (psiCLM x) ∈
      (hyperfiniteFactor : Set (TracialHilbert →WOT[ℂ] TracialHilbert))
    rw [hyperfiniteFactor_eq_closure]
    exact mem_closure_of_tendsto (tendsto_leftMulOp_psiCLM_wot x)
      (Eventually.of_forall fun n => ⟨n, x.val n, isLeftMulOp_leftMulOp (x.val n)⟩)⟩

private lemma phiMap_psiMap (x : compatibleSubmodule) : phiMap (psiMap x) = x := by
  refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
  have ht : Tendsto (fun m : ℕ =>
      ((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ)))
        (leftMulOp (x.val m) tracialVacuum)) atTop
      (nhds (extractMat (psiCLM x) n u v)) := by
    have hinner := Filter.Tendsto.inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := embedVec (Matrix.single u v (1 : ℂ))))
      (tendsto_leftMulOp_psiFun x tracialVacuum)
    change Tendsto _ atTop
      (nhds (((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ))) (psiFun x tracialVacuum)))
    exact hinner.const_mul ((2 : ℂ) ^ n)
  have hev : ∀ᶠ m in atTop,
      ((2 : ℂ) ^ n) * inner ℂ (embedVec (Matrix.single u v (1 : ℂ)))
        (leftMulOp (x.val m) tracialVacuum) = x.val n u v := by
    refine Filter.eventually_atTop.mpr ⟨n, fun m hnm => ?_⟩
    have hex := congrFun (congrFun (extractMat_leftMulOp_eq (x.val m) hnm) u) v
    have hsub : n + (m - n) = m := Nat.add_sub_of_le hnm
    have hc : iterPartialTrace (m - n) (cast (congrArg Mat2 hsub.symm) (x.val m)) = x.val n := by
      rw [compatible_val_cast x hsub.symm]
      exact compatible_iterPartialTrace x n (m - n)
    rw [hc] at hex
    exact hex
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma psiMap_phiMap (T : hyperfiniteFactor) : psiMap (phiMap T) = T := by
  apply Subtype.ext
  apply ContinuousLinearMapWOT.toCLM_injective
  refine clm_ext_inner_single fun s t => ?_
  let n : ℕ := max (s.support.sup id) (t.support.sup id) + 1
  have hs_eq : lp.single 2 s (1 : ℂ) = embedVec (basisMat (prefixOf n s)) := by
    rw [embedVec_basisMat]
    congr 1
    refine Finsupp.ext fun k => ?_
    by_cases hk : k < n
    · exact (replacePrefix_apply_lt (prefixOf n s) 0 hk).symm
    · rw [replacePrefix_apply_ge _ _ (not_lt.mp hk)]
      simp only [Finsupp.zero_apply]
      by_contra hne
      have hmem : k ∈ s.support := Finsupp.mem_support_iff.mpr hne
      have hle : k ≤ s.support.sup id := Finset.le_sup (f := id) hmem
      omega
  have ht_eq : lp.single 2 t (1 : ℂ) = embedVec (basisMat (prefixOf n t)) := by
    rw [embedVec_basisMat]
    congr 1
    refine Finsupp.ext fun k => ?_
    by_cases hk : k < n
    · exact (replacePrefix_apply_lt (prefixOf n t) 0 hk).symm
    · rw [replacePrefix_apply_ge _ _ (not_lt.mp hk)]
      simp only [Finsupp.zero_apply]
      by_contra hne
      have hmem : k ∈ t.support := Finsupp.mem_support_iff.mpr hne
      have hle : k ≤ t.support.sup id := Finset.le_sup (f := id) hmem
      omega
  rw [hs_eq, ht_eq]
  change inner ℂ (embedVec (basisMat (prefixOf n s)))
      (ContinuousLinearMapWOT.toCLM (psiMap (phiMap T)).val (embedVec (basisMat (prefixOf n t)))) =
    inner ℂ (embedVec (basisMat (prefixOf n s)))
      (ContinuousLinearMapWOT.toCLM T.val (embedVec (basisMat (prefixOf n t))))
  rw [inner_embedVec_hyperfinite (psiMap (phiMap T)), inner_embedVec_hyperfinite T]
  have hphi : extractMat (ContinuousLinearMapWOT.toCLM (psiMap (phiMap T)).val) n =
      extractMat (ContinuousLinearMapWOT.toCLM T.val) n :=
    congrFun (congrArg Subtype.val (phiMap_psiMap (phiMap T))) n
  rw [hphi]

private lemma isUCCS_psiMap : IsUCCS compatibleOpSpace hyperfiniteOpSpace psiMap := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    let x' : compatibleSubmodule := x
    let y' : compatibleSubmodule := y
    have h : phiMap (psiMap x' + psiMap y') = x' + y' := by
      have h1 : phiMap (psiMap x' + psiMap y') = phiMap (psiMap x') + phiMap (psiMap y') :=
        isUCCS_phiMap.1 (psiMap x') (psiMap y')
      rw [phiMap_psiMap x', phiMap_psiMap y'] at h1
      exact h1
    exact (congrArg psiMap h).symm.trans (psiMap_phiMap _)
  · intro c x
    let x' : compatibleSubmodule := x
    have h : phiMap (c • psiMap x') = c • x' := by
      have h1 : phiMap (c • psiMap x') = c • phiMap (psiMap x') :=
        isUCCS_phiMap.2.1 c (psiMap x')
      rw [phiMap_psiMap x'] at h1
      exact h1
    exact (congrArg psiMap h).symm.trans (psiMap_phiMap _)
  · have h : phiMap (1 : hyperfiniteFactor) = compatibleOpSpace.one := isUCCS_phiMap.2.2.1
    exact (congrArg psiMap h).symm.trans (psiMap_phiMap _)
  · intro x
    let x' : compatibleSubmodule := x
    have h : compatibleOpSpace.state (phiMap (psiMap x')) = hyperfiniteOpSpace.state (psiMap x') :=
      isUCCS_phiMap.2.2.2.1 (psiMap x')
    rw [phiMap_psiMap x'] at h
    exact h.symm
  · intro k M
    change ‖blockOp ((M.map psiMap).map fun T => ContinuousLinearMapWOT.toCLM T.val)‖ ≤
      compatibleOpSpace.matNorm k M
    refine ContinuousLinearMap.opNorm_le_bound _ (isUnitalOpSpace_compatible.1 k M) fun ξ => ?_
    have hlim : Tendsto (fun n : ℕ =>
        blockOp ((M.map fun x => x.val n).map leftMulOp) ξ) atTop
        (nhds (blockOp ((M.map psiMap).map fun T => ContinuousLinearMapWOT.toCLM T.val) ξ)) := by
      have hcoord : ∀ i : Fin k,
          Tendsto (fun n : ℕ =>
              (blockOp ((M.map fun x => x.val n).map leftMulOp) ξ).ofLp i) atTop
            (nhds ((blockOp ((M.map psiMap).map fun T =>
              ContinuousLinearMapWOT.toCLM T.val) ξ).ofLp i)) := by
        intro i
        simp only [blockOp_apply_ofLp, Matrix.map_apply]
        exact tendsto_finsetSum _ fun j _ => tendsto_leftMulOp_psiFun (M i j) (ξ.ofLp j)
      have hpi : Tendsto (fun n : ℕ =>
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => TracialHilbert))
            (blockOp ((M.map fun x => x.val n).map leftMulOp) ξ)) atTop
          (nhds ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => TracialHilbert))
            (blockOp ((M.map psiMap).map fun T => ContinuousLinearMapWOT.toCLM T.val) ξ))) :=
        tendsto_pi_nhds.mpr hcoord
      have hback := ((PiLp.continuousLinearEquiv 2 ℂ
        (fun _ : Fin k => TracialHilbert)).symm.continuous.tendsto _).comp hpi
      have hlim_eq : (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => TracialHilbert)).symm
          ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => TracialHilbert))
            (blockOp ((M.map psiMap).map fun T => ContinuousLinearMapWOT.toCLM T.val) ξ)) =
          blockOp ((M.map psiMap).map fun T => ContinuousLinearMapWOT.toCLM T.val) ξ :=
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => TracialHilbert)).symm_apply_apply _
      rw [hlim_eq] at hback
      exact hback.congr fun n =>
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => TracialHilbert)).symm_apply_apply _
    refine le_of_tendsto hlim.norm (Eventually.of_forall fun n => ?_)
    calc
      ‖blockOp ((M.map fun x => x.val n).map leftMulOp) ξ‖
          ≤ ‖blockOp ((M.map fun x => x.val n).map leftMulOp)‖ * ‖ξ‖ :=
            (blockOp _).le_opNorm ξ
      _ = ‖ampMat M n‖ * ‖ξ‖ := by
            rw [norm_blockOp_leftMulOp]
            rfl
      _ ≤ compatibleOpSpace.matNorm k M * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right (ampMat_le_compatibleNorm M n) (norm_nonneg ξ)

private lemma unitBall_eq_closure_unitBallFiniteLeftMultipliers :
    ({T : TracialHilbert →WOT[ℂ] TracialHilbert |
        T ∈ hyperfiniteFactor ∧ ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} =
      closure unitBallFiniteLeftMultipliers) := by
  ext T
  constructor
  · rintro ⟨hmem, hnorm⟩
    let Tf : hyperfiniteFactor := ⟨T, hmem⟩
    let x : compatibleSubmodule := phiMap Tf
    have ht : Tendsto (fun n : ℕ => ContinuousLinearMapWOT.ofCLM (leftMulOp (x.val n))) atTop
        (nhds T) := by
      have h1 := tendsto_leftMulOp_psiCLM_wot x
      have h2 : ContinuousLinearMapWOT.ofCLM (psiCLM x) = T :=
        congrArg Subtype.val (psiMap_phiMap Tf)
      rw [h2] at h1
      exact h1
    refine mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_)
    refine ⟨n, x.val n, ?_, isLeftMulOp_leftMulOp (x.val n)⟩
    calc
      ‖x.val n‖ = ‖ampMat (of1 x) n‖ := (l2_opNorm_ampMat_of1 x n).symm
      _ ≤ compatibleOpSpace.matNorm 1 (of1 x) := ampMat_le_compatibleNorm (of1 x) n
      _ ≤ hyperfiniteOpSpace.matNorm 1 (of1 Tf) := isUCCS_phiMap.2.2.2.2 1 (of1 Tf)
      _ = ‖ContinuousLinearMapWOT.toCLM T‖ := by
            have hmap : ((of1 Tf).map fun S => ContinuousLinearMapWOT.toCLM S.val) =
                of1 (ContinuousLinearMapWOT.toCLM T) := by ext i j; rfl
            change ‖blockOp ((of1 Tf).map fun S => ContinuousLinearMapWOT.toCLM S.val)‖ = _
            rw [hmap, norm_blockOp_of1]
      _ ≤ 1 := hnorm
  · intro hT
    have hmem : T ∈ hyperfiniteFactor := by
      show T ∈ (hyperfiniteFactor : Set (TracialHilbert →WOT[ℂ] TracialHilbert))
      rw [hyperfiniteFactor_eq_closure]
      refine closure_mono ?_ hT
      rintro S ⟨n, A, _, hA⟩
      exact ⟨n, A, hA⟩
    refine ⟨hmem, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
    have hinner_le : ∀ η : TracialHilbert,
        ‖inner ℂ η (ContinuousLinearMapWOT.toCLM T ξ)‖ ≤ ‖η‖ * ‖ξ‖ := by
      intro η
      let Sset : Set (TracialHilbert →WOT[ℂ] TracialHilbert) :=
        { S | ‖inner ℂ η (S ξ)‖ ≤ ‖η‖ * ‖ξ‖ }
      have hclosed : IsClosed Sset := by
        have hcont : Continuous (fun S : TracialHilbert →WOT[ℂ] TracialHilbert =>
            ‖inner ℂ η (S ξ)‖) :=
          ((ContinuousLinearMapWOT.continuous_iff.mp continuous_id) ξ η).norm
        exact isClosed_Iic.preimage hcont
      have hsub : unitBallFiniteLeftMultipliers ⊆ Sset := by
        rintro S ⟨n, A, hA_norm, hA⟩
        simp only [Set.mem_ofPred_eq, Sset]
        have hS : ContinuousLinearMapWOT.toCLM S = leftMulOp A := isLeftMulOp_unique hA
        change ‖inner ℂ η (ContinuousLinearMapWOT.toCLM S ξ)‖ ≤ ‖η‖ * ‖ξ‖
        rw [hS]
        calc
          ‖inner ℂ η (leftMulOp A ξ)‖ ≤ ‖η‖ * ‖leftMulOp A ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖η‖ * (‖leftMulOp A‖ * ‖ξ‖) :=
                mul_le_mul_of_nonneg_left ((leftMulOp A).le_opNorm ξ) (norm_nonneg η)
          _ = ‖η‖ * (‖A‖ * ‖ξ‖) := by rw [norm_leftMulOp]
          _ ≤ ‖η‖ * (1 * ‖ξ‖) := by gcongr
          _ = ‖η‖ * ‖ξ‖ := by ring
      exact closure_minimal hsub hclosed hT
    have hself := hinner_le (ContinuousLinearMapWOT.toCLM T ξ)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hself
    by_cases h0 : ‖ContinuousLinearMapWOT.toCLM T ξ‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖ContinuousLinearMapWOT.toCLM T ξ‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [sq] at hself
      have hle := le_of_mul_le_mul_left hself hpos
      simpa using hle

/-! ### Section 7: Hyperfinite II_1 factor properties (trace, faithfulness, factor, projections) -/

private lemma tendsto_sot_phi (T : hyperfiniteFactor) (ξ : TracialHilbert) :
    Tendsto (fun n : ℕ => leftMulOp ((phiMap T).val n) ξ) atTop
      (nhds (ContinuousLinearMapWOT.toCLM T.val ξ)) := by
  have h1 := tendsto_leftMulOp_psiFun (phiMap T) ξ
  have h2 : psiFun (phiMap T) ξ = ContinuousLinearMapWOT.toCLM T.val ξ := by
    have hEq := congrArg (fun S : hyperfiniteFactor => ContinuousLinearMapWOT.toCLM S.val ξ)
      (psiMap_phiMap T)
    exact hEq
  rw [h2] at h1
  exact h1

private lemma norm_phi_val_le (T : hyperfiniteFactor) (n : ℕ) :
    ‖(phiMap T).val n‖ ≤ ‖ContinuousLinearMapWOT.toCLM T.val‖ := by
  calc
    ‖(phiMap T).val n‖ = ‖ampMat (of1 (phiMap T)) n‖ := (l2_opNorm_ampMat_of1 _ n).symm
    _ ≤ compatibleOpSpace.matNorm 1 (of1 (phiMap T)) := ampMat_le_compatibleNorm _ n
    _ ≤ hyperfiniteOpSpace.matNorm 1 (of1 T) := isUCCS_phiMap.2.2.2.2 1 (of1 T)
    _ = ‖ContinuousLinearMapWOT.toCLM T.val‖ := by
          have hmap : ((of1 T).map fun S => ContinuousLinearMapWOT.toCLM S.val) =
              of1 (ContinuousLinearMapWOT.toCLM T.val) := by ext i j; rfl
          change ‖blockOp ((of1 T).map fun S => ContinuousLinearMapWOT.toCLM S.val)‖ = _
          rw [hmap, norm_blockOp_of1]

private lemma tendsto_sot_mul_apply (S T : hyperfiniteFactor) (ξ : TracialHilbert) :
    Tendsto (fun n : ℕ => leftMulOp ((phiMap S).val n * (phiMap T).val n) ξ) atTop
      (nhds (ContinuousLinearMapWOT.toCLM (S * T).val ξ)) := by
  have hT := tendsto_sot_phi T ξ
  have hS := tendsto_sot_phi S (ContinuousLinearMapWOT.toCLM T.val ξ)
  rw [Metric.tendsto_atTop] at hT hS ⊢
  intro ε hε
  let M : ℝ := ‖ContinuousLinearMapWOT.toCLM S.val‖ + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨N₁, hN₁⟩ := hT (ε / (2 * M)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hS (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [dist_eq_norm, leftMulOp_mul, ContinuousLinearMap.comp_apply]
  have hmul : ContinuousLinearMapWOT.toCLM (S * T).val ξ =
      ContinuousLinearMapWOT.toCLM S.val (ContinuousLinearMapWOT.toCLM T.val ξ) := rfl
  rw [hmul]
  have hsplit : leftMulOp ((phiMap S).val n) (leftMulOp ((phiMap T).val n) ξ) -
      ContinuousLinearMapWOT.toCLM S.val (ContinuousLinearMapWOT.toCLM T.val ξ) =
      leftMulOp ((phiMap S).val n)
        (leftMulOp ((phiMap T).val n) ξ - ContinuousLinearMapWOT.toCLM T.val ξ) +
      (leftMulOp ((phiMap S).val n) (ContinuousLinearMapWOT.toCLM T.val ξ) -
        ContinuousLinearMapWOT.toCLM S.val (ContinuousLinearMapWOT.toCLM T.val ξ)) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  have h1 : ‖leftMulOp ((phiMap S).val n)
      (leftMulOp ((phiMap T).val n) ξ - ContinuousLinearMapWOT.toCLM T.val ξ)‖ < ε / 2 := by
    calc
      ‖leftMulOp ((phiMap S).val n)
          (leftMulOp ((phiMap T).val n) ξ - ContinuousLinearMapWOT.toCLM T.val ξ)‖
          ≤ ‖leftMulOp ((phiMap S).val n)‖ *
              ‖leftMulOp ((phiMap T).val n) ξ - ContinuousLinearMapWOT.toCLM T.val ξ‖ :=
            (leftMulOp _).le_opNorm _
      _ = ‖(phiMap S).val n‖ *
            ‖leftMulOp ((phiMap T).val n) ξ - ContinuousLinearMapWOT.toCLM T.val ξ‖ := by
            rw [norm_leftMulOp]
      _ ≤ M * ‖leftMulOp ((phiMap T).val n) ξ - ContinuousLinearMapWOT.toCLM T.val ξ‖ := by
            have hle := norm_phi_val_le S n
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < M * (ε / (2 * M)) := by
            have hdist := hN₁ n (le_trans (le_max_left _ _) hn)
            rw [dist_eq_norm] at hdist
            exact mul_lt_mul_of_pos_left hdist hMpos
      _ = ε / 2 := by field_simp [ne_of_gt hMpos]
  have h2 : ‖leftMulOp ((phiMap S).val n) (ContinuousLinearMapWOT.toCLM T.val ξ) -
      ContinuousLinearMapWOT.toCLM S.val (ContinuousLinearMapWOT.toCLM T.val ξ)‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN₂ n (le_trans (le_max_right _ _) hn)
  calc
    ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

private lemma tracialState_mul_comm (S T : hyperfiniteFactor) :
    tracialState (S * T) = tracialState (T * S) := by
  have hST : Tendsto (fun n : ℕ => trNormed ((phiMap S).val n * (phiMap T).val n)) atTop
      (nhds (tracialState (S * T))) := by
    have h := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := tracialVacuum))
      (tendsto_sot_mul_apply S T tracialVacuum)
    refine h.congr fun n => ?_
    exact leftMulOp_vacuum _
  have hTS : Tendsto (fun n : ℕ => trNormed ((phiMap T).val n * (phiMap S).val n)) atTop
      (nhds (tracialState (T * S))) := by
    have h := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := tracialVacuum))
      (tendsto_sot_mul_apply T S tracialVacuum)
    refine h.congr fun n => ?_
    exact leftMulOp_vacuum _
  have hEq : (fun n : ℕ => trNormed ((phiMap S).val n * (phiMap T).val n)) =
      (fun n : ℕ => trNormed ((phiMap T).val n * (phiMap S).val n)) := by
    funext n
    exact trNormed_mul_comm _ _
  rw [hEq] at hST
  exact tendsto_nhds_unique hST hTS

private lemma tracialState_faithful (T : hyperfiniteFactor)
    (h : tracialState (star T * T) = 0) : T = 0 := by
  have hvac : ContinuousLinearMapWOT.toCLM T.val tracialVacuum = 0 := by
    have hinner : inner ℂ (ContinuousLinearMapWOT.toCLM T.val tracialVacuum)
        (ContinuousLinearMapWOT.toCLM T.val tracialVacuum) = 0 := by
      have hadj : inner ℂ (ContinuousLinearMapWOT.toCLM T.val tracialVacuum)
          (ContinuousLinearMapWOT.toCLM T.val tracialVacuum) =
          inner ℂ tracialVacuum (ContinuousLinearMapWOT.toCLM (star T * T).val tracialVacuum) := by
        change inner ℂ _ _ =
          inner ℂ tracialVacuum
            ((star (ContinuousLinearMapWOT.toCLM T.val))
              (ContinuousLinearMapWOT.toCLM T.val tracialVacuum))
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hadj]
      exact h
    exact inner_self_eq_zero.mp hinner
  have hphi : phiMap T = 0 := by
    refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    simp [phiMap, extractMat, hvac]
  have hT := congrArg psiMap hphi
  rw [psiMap_phiMap] at hT
  have hpsi0 : psiMap 0 = 0 := by
    have h0 : psiMap ((0 : ℂ) • (0 : compatibleSubmodule)) = (0 : ℂ) • psiMap 0 :=
      isUCCS_psiMap.2.1 0 0
    rw [zero_smul, zero_smul] at h0
    exact h0
  rw [hT, hpsi0]

private lemma trNormed_cast {a b : ℕ} (h : a = b) (A : Mat2 a) :
    trNormed (cast (congrArg Mat2 h) A) = trNormed A := by
  subst h; rfl

private lemma hyperfiniteFactor_center (T : hyperfiniteFactor)
    (hcomm : ∀ S : hyperfiniteFactor, T * S = S * T) :
    T = tracialState T • (1 : hyperfiniteFactor) := by
  have hphi : phiMap T = tracialState T • (phiMap 1) := by
    refine Subtype.ext (funext fun n => Matrix.ext fun u v => ?_)
    let M : Mat2 n := (phiMap T).val n
    have hcomm_mat : ∀ A : Mat2 n, M * A = A * M := by
      intro A
      ext p q
      have hcommA := congrArg (fun S : hyperfiniteFactor =>
        inner ℂ (embedVec (Matrix.single p q (1 : ℂ)))
          (ContinuousLinearMapWOT.toCLM S.val tracialVacuum)) (hcomm (leftMulFactor A))
      have hLHS : inner ℂ (embedVec (Matrix.single p q (1 : ℂ)))
          (ContinuousLinearMapWOT.toCLM (T * leftMulFactor A).val tracialVacuum) =
          ((2 : ℂ) ^ n)⁻¹ * (M * A) p q := by
        have hv : ContinuousLinearMapWOT.toCLM (T * leftMulFactor A).val tracialVacuum =
            ContinuousLinearMapWOT.toCLM T.val (embedVec A) := by
          change ContinuousLinearMapWOT.toCLM T.val (leftMulOp A tracialVacuum) = _
          rw [← embedVec_one n, leftMulOp_embedVec, Matrix.mul_one]
        rw [hv, inner_embedVec_hyperfinite T, Matrix.mul_assoc, trNormed_single_mul]
        rfl
      have hRHS : inner ℂ (embedVec (Matrix.single p q (1 : ℂ)))
          (ContinuousLinearMapWOT.toCLM (leftMulFactor A * T).val tracialVacuum) =
          ((2 : ℂ) ^ n)⁻¹ * (A * M) p q := by
        have hv : inner ℂ (embedVec (Matrix.single p q (1 : ℂ)))
            (ContinuousLinearMapWOT.toCLM (leftMulFactor A * T).val tracialVacuum) =
            inner ℂ (embedVec (Aᴴ * Matrix.single p q (1 : ℂ)))
              (ContinuousLinearMapWOT.toCLM T.val (embedVec (1 : Mat2 n))) := by
          change inner ℂ (embedVec (Matrix.single p q (1 : ℂ)))
              (leftMulOp A (ContinuousLinearMapWOT.toCLM T.val tracialVacuum)) = _
          rw [embedVec_one n, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, ← leftMulOp_star, leftMulOp_embedVec]
        rw [hv, inner_embedVec_hyperfinite T, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_one, Matrix.mul_assoc,
          trNormed_single_mul]
        rfl
      rw [hLHS, hRHS] at hcommA
      have h2 : ((2 : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (by norm_num))
      exact mul_left_cancel₀ h2 hcommA
    have hdiag : ∀ w z : Word n, w ≠ z → M w z = 0 := by
      intro w z hne
      have h := congrFun (congrFun (hcomm_mat (Matrix.single z z 1)) w) z
      have hL : (M * Matrix.single z z (1 : ℂ)) w z = M w z := by
        simp only [Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single z]
        · simp
        · intro k _ hkz; simp [hkz.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hR : (Matrix.single z z (1 : ℂ) * M) w z = 0 := by
        simp only [Matrix.mul_apply, Matrix.single_apply]
        exact Finset.sum_eq_zero fun k _ => by simp [hne.symm]
      exact hL.symm.trans (h.trans hR)
    have heq_diag : ∀ w z : Word n, M w w = M z z := by
      intro w z
      have h := congrFun (congrFun (hcomm_mat (Matrix.single w z 1)) w) z
      have hL : (M * Matrix.single w z (1 : ℂ)) w z = M w w := by
        simp only [Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single w]
        · simp
        · intro k _ hkw; simp [hkw.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hR : (Matrix.single w z (1 : ℂ) * M) w z = M z z := by
        simp only [Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single z]
        · simp
        · intro k _ hkz; simp [hkz.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      exact hL.symm.trans (h.trans hR)
    have htr : trNormed M = tracialState T := by
      have hc := compatible_iterPartialTrace (phiMap T) 0 n
      have htr1 : trNormed ((phiMap T).val (0 + n)) = trNormed ((phiMap T).val 0) := by
        rw [← hc, trNormed_iterPartialTrace]
      have htr0 : trNormed M = trNormed ((phiMap T).val (0 + n)) := by
        have hcast : (phiMap T).val (0 + n) = cast (congrArg Mat2 (Nat.zero_add n).symm) M :=
          (compatible_val_cast (phiMap T) (Nat.zero_add n).symm).symm
        rw [hcast, trNormed_cast (Nat.zero_add n).symm]
      have h0 : trNormed ((phiMap T).val 0) = tracialState T := by
        have hst : (phiMap T).val 0 Fin.elim0 Fin.elim0 = tracialState T :=
          isUCCS_phiMap.2.2.2.1 T
        simp only [trNormed, Matrix.trace, Matrix.diag, pow_zero, inv_one, one_mul,
          Finset.univ_unique, Finset.sum_singleton]
        exact hst
      exact htr0.trans (htr1.trans h0)
    have hdiag_val : ∀ w : Word n, M w w = tracialState T := by
      intro w
      rw [← htr]
      simp only [trNormed, Matrix.trace, Matrix.diag]
      have hsum : ∑ z : Word n, M z z = ∑ _z : Word n, M w w :=
        Finset.sum_congr rfl fun z _ => (heq_diag w z).symm
      have hcard : (Fintype.card (Word n) : ℂ) = (2 : ℂ) ^ n := by
        simp [Word]
      rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have h2 : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    have h1 : (phiMap 1).val n = (1 : Mat2 n) :=
      congrFun (congrArg Subtype.val (isUCCS_phiMap.2.2.1 : phiMap (1 : hyperfiniteFactor) = compatibleOpSpace.one)) n
    change M u v = tracialState T * (phiMap 1).val n u v
    rw [h1, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp [hdiag_val u]
    · simp [huv, hdiag u v huv]
  have hT := congrArg psiMap hphi
  have hsmul : psiMap (tracialState T • phiMap (1 : hyperfiniteFactor)) =
      tracialState T • psiMap (phiMap 1) :=
    isUCCS_psiMap.2.1 (tracialState T) (phiMap 1)
  rw [psiMap_phiMap, hsmul, psiMap_phiMap] at hT
  exact hT

/-- Binary integer value of a word `w : Word n` satisfying `wordVal (Fin.snoc u c) = 2 * wordVal u + c`. -/
private def wordVal : ∀ {n : ℕ}, Word n → ℕ
  | 0, _ => 0
  | _ + 1, w => 2 * wordVal (Fin.init w) + (w (Fin.last _)).val

private lemma wordVal_snoc {n : ℕ} (u : Word n) (c : Fin 2) :
    wordVal (Fin.snoc u c) = 2 * wordVal u + c.val := by
  simp [wordVal]

private lemma wordVal_inj : ∀ {n : ℕ} {u v : Word n}, wordVal u = wordVal v → u = v
  | 0, u, v, _ => Subsingleton.elim u v
  | n + 1, u, v, h => by
    simp only [wordVal] at h
    have hu_lt : (u (Fin.last n)).val < 2 := (u (Fin.last n)).isLt
    have hv_lt : (v (Fin.last n)).val < 2 := (v (Fin.last n)).isLt
    have hinit : wordVal (Fin.init u) = wordVal (Fin.init v) := by omega
    have hlast : u (Fin.last n) = v (Fin.last n) := Fin.ext (by omega)
    rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, wordVal_inj hinit, hlast]

private lemma clamp_half_avg (s : ℝ) :
    (2 : ℝ)⁻¹ * (max 0 (min 1 (2 * s)) + max 0 (min 1 (2 * s - 1))) = max 0 (min 1 s) := by
  by_cases h1 : s ≤ 0
  · have h2 : 2 * s ≤ 0 := by linarith
    have h3 : 2 * s - 1 ≤ 0 := by linarith
    have h4 : min 1 s = s := min_eq_right (by linarith)
    have h5 : min 1 (2 * s) = 2 * s := min_eq_right (by linarith)
    have h6 : min 1 (2 * s - 1) = 2 * s - 1 := min_eq_right (by linarith)
    rw [h4, h5, h6, max_eq_left h1, max_eq_left h2, max_eq_left h3]
    ring
  · by_cases h2 : s ≤ (2 : ℝ)⁻¹
    · have h3 : 2 * s ≤ 1 := by linarith
      have h4 : 2 * s - 1 ≤ 0 := by linarith
      have h5 : 0 ≤ s := by linarith
      have h6 : 0 ≤ 2 * s := by linarith
      rw [min_eq_right (by linarith : s ≤ 1), min_eq_right h3,
        min_eq_right (by linarith : 2 * s - 1 ≤ 1), max_eq_right h5, max_eq_right h6,
        max_eq_left h4]
      ring
    · by_cases h3 : s ≤ 1
      · have h4 : 1 ≤ 2 * s := by linarith
        have h5 : 0 ≤ 2 * s - 1 := by linarith
        have h6 : 2 * s - 1 ≤ 1 := by linarith
        have h7 : 0 ≤ s := by linarith
        rw [min_eq_right h3, min_eq_left h4, min_eq_right h6, max_eq_right h7,
          max_eq_right (by norm_num : (0 : ℝ) ≤ 1), max_eq_right h5]
        ring
      · have h4 : 1 ≤ s := by linarith
        have h5 : 1 ≤ 2 * s := by linarith
        have h6 : 1 ≤ 2 * s - 1 := by linarith
        rw [min_eq_left h4, min_eq_left h5, min_eq_left h6,
          max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        ring

private lemma exists_projection_of_trace (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ P : hyperfiniteFactor, star P = P ∧ P * P = P ∧ tracialState P = (t : ℂ) := by
  let d : ∀ n : ℕ, Word n → ℝ := fun n w => max 0 (min 1 (t * (2 : ℝ) ^ n - (wordVal w : ℝ)))
  let A : ∀ n : ℕ, Mat2 n := fun n => Matrix.diagonal (fun w => ((d n w : ℝ) : ℂ))
  have hd_bounds : ∀ (n : ℕ) (w : Word n), 0 ≤ d n w ∧ d n w ≤ 1 := fun n w => by
    refine ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcompat : IsCompatible A := by
    intro n
    ext u v
    simp only [partialTrace, A, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have h0 : wordVal (Fin.snoc u 0) = 2 * wordVal u := by simp [wordVal_snoc]
      have h1 : wordVal (Fin.snoc u 1) = 2 * wordVal u + 1 := by simp [wordVal_snoc]
      have hreal : (2 : ℝ)⁻¹ * (d (n + 1) (Fin.snoc u 0) + d (n + 1) (Fin.snoc u 1)) = d n u := by
        dsimp [d]
        rw [h0, h1, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          pow_succ]
        have hs0 : t * ((2 : ℝ) ^ n * 2) - 2 * (wordVal u : ℝ) =
            2 * (t * (2 : ℝ) ^ n - (wordVal u : ℝ)) := by ring
        have hs1 : t * ((2 : ℝ) ^ n * 2) - (2 * (wordVal u : ℝ) + 1) =
            2 * (t * (2 : ℝ) ^ n - (wordVal u : ℝ)) - 1 := by ring
        rw [hs0, hs1]
        exact clamp_half_avg _
      have hcast := congrArg (fun r : ℝ => (r : ℂ)) hreal
      simpa using hcast
    · have hne : ∀ c : Fin 2, (Fin.snoc u c : Word (n + 1)) ≠ Fin.snoc v c := fun c hc =>
        huv (by have h' := congrArg Fin.init hc; simpa using h')
      simp [huv, hne 0, hne 1]
  have hbdd : IsUniformlyBounded A := by
    refine ⟨1, fun n => ?_⟩
    simp only [A, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro w
    rw [Complex.norm_real, Real.norm_of_nonneg (hd_bounds n w).1]
    exact (hd_bounds n w).2
  let x : compatibleSubmodule := ⟨A, hcompat, hbdd⟩
  let P : hyperfiniteFactor := psiMap x
  refine ⟨P, ?_, ?_, ?_⟩
  · have hstar_seq : ∀ n : ℕ, star (ContinuousLinearMapWOT.ofCLM (leftMulOp (A n))) =
        ContinuousLinearMapWOT.ofCLM (leftMulOp (A n)) := by
      intro n
      apply ContinuousLinearMapWOT.toCLM_injective
      change star (leftMulOp (A n)) = leftMulOp (A n)
      rw [← leftMulOp_star]
      congr 1
      ext u v
      simp only [A, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : v ≠ u := Ne.symm huv
        simp [huv, hne]
    have ht1' := tendsto_leftMulOp_psiCLM_wot x
    have ht2' : Tendsto (fun n : ℕ => ContinuousLinearMapWOT.ofCLM (leftMulOp (A n))) atTop
        (nhds (star P.val)) := by
      have h := (continuous_star.tendsto P.val).comp ht1'
      refine h.congr fun n => ?_
      exact hstar_seq n
    apply Subtype.ext
    exact tendsto_nhds_unique ht2' ht1'
  · have hphiP : phiMap P = x := phiMap_psiMap x
    have hdiff_zero : ContinuousLinearMapWOT.toCLM (P * P - P).val tracialVacuum = 0 := by
      have ht_mul := tendsto_sot_mul_apply P P tracialVacuum
      have ht_P := tendsto_sot_phi P tracialVacuum
      have ht_diff := ht_mul.sub ht_P
      have hnorm_lim : Tendsto (fun n : ℕ =>
          ‖leftMulOp (A n * A n) tracialVacuum - leftMulOp (A n) tracialVacuum‖ ^ 2) atTop
          (nhds (‖ContinuousLinearMapWOT.toCLM (P * P - P).val tracialVacuum‖ ^ 2)) := by
        have hsub : ContinuousLinearMapWOT.toCLM (P * P - P).val tracialVacuum =
            ContinuousLinearMapWOT.toCLM (P * P).val tracialVacuum -
              ContinuousLinearMapWOT.toCLM P.val tracialVacuum := rfl
        rw [hsub]
        have hsq := (ht_diff.norm).pow 2
        refine hsq.congr fun n => ?_
        rw [hphiP]
      have hle_pow : ∀ n : ℕ,
          ‖leftMulOp (A n * A n) tracialVacuum - leftMulOp (A n) tracialVacuum‖ ^ 2 ≤
            ((2 : ℝ) ^ n)⁻¹ := by
        intro n
        have hvec : leftMulOp (A n * A n) tracialVacuum - leftMulOp (A n) tracialVacuum =
            embedVec (A n * A n - A n) := by
          have h1 : ∀ C : Mat2 n, leftMulOp C tracialVacuum = embedVec C := fun C => by
            rw [← embedVec_one n, leftMulOp_embedVec, Matrix.mul_one]
          rw [h1, h1]
          have hneg := embedVec_smul (-1 : ℂ) (A n)
          have hadd := embedVec_add (A n * A n) ((-1 : ℂ) • A n)
          simp only [neg_one_smul] at hneg hadd
          rw [sub_eq_add_neg, sub_eq_add_neg, ← hneg, ← hadd]
        rw [hvec, norm_sq_embedVec, trNormed_self_sq_re]
        have hent : ∀ u v : Word n,
            (A n * A n - A n) u v =
              if u = v then (((d n u * d n u - d n u : ℝ)) : ℂ) else 0 := by
          intro u v
          simp only [A, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
            Complex.ofReal_sub, Complex.ofReal_mul]
          by_cases h : u = v <;> simp [h]
        have hsum_eq : ∑ v : Word n, ∑ u : Word n, ‖(A n * A n - A n) u v‖ ^ 2 =
            ∑ w : Word n, (d n w * d n w - d n w) ^ 2 := by
          congr 1 with v
          simp_rw [hent]
          simp only [apply_ite norm, norm_zero, sq, mul_ite, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
            abs_mul_abs_self]
        rw [hsum_eq]
        have hsum_le : ∑ w : Word n, (d n w * d n w - d n w) ^ 2 ≤ 1 := by
          have hzero : ∀ w : Word n,
              (d n w * d n w - d n w) ^ 2 ≠ 0 →
                0 < t * (2 : ℝ) ^ n - (wordVal w : ℝ) ∧
                  t * (2 : ℝ) ^ n - (wordVal w : ℝ) < 1 := by
            intro w hne
            constructor
            · by_contra hle
              push Not at hle
              have hd0 : d n w = 0 := by
                dsimp [d]
                rw [min_eq_right (by linarith), max_eq_left hle]
              apply hne; rw [hd0]; norm_num
            · by_contra hge
              push Not at hge
              have hd1 : d n w = 1 := by
                dsimp [d]
                rw [min_eq_left hge, max_eq_right zero_le_one]
              apply hne; rw [hd1]; norm_num
          by_cases hex : ∃ w₀ : Word n, (d n w₀ * d n w₀ - d n w₀) ^ 2 ≠ 0
          · rcases hex with ⟨w₀, hw₀⟩
            have huniq : ∀ w : Word n, w ≠ w₀ → (d n w * d n w - d n w) ^ 2 = 0 := by
              intro w hne
              by_contra hw
              have h1 := hzero w₀ hw₀
              have h2 := hzero w hw
              have hval_eq : wordVal w = wordVal w₀ := by
                have hdiff1 : ((wordVal w : ℝ) - (wordVal w₀ : ℝ)) < 1 := by linarith
                have hdiff2 : ((wordVal w₀ : ℝ) - (wordVal w : ℝ)) < 1 := by linarith
                have hlt1 : (wordVal w : ℤ) - (wordVal w₀ : ℤ) < 1 := by exact_mod_cast hdiff1
                have hlt2 : (wordVal w₀ : ℤ) - (wordVal w : ℤ) < 1 := by exact_mod_cast hdiff2
                omega
              exact hne (wordVal_inj hval_eq)
            rw [Finset.sum_eq_single w₀ (fun w _ hne => huniq w hne)
              (fun h => (h (Finset.mem_univ w₀)).elim)]
            have hb := hd_bounds n w₀
            have h1 : |d n w₀ * d n w₀ - d n w₀| ≤ 1 := by
              rw [abs_le]
              constructor <;> nlinarith
            have h2 : |d n w₀ * d n w₀ - d n w₀| ^ 2 ≤ (1 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h1 2
            rw [sq_abs, one_pow] at h2
            exact h2
          · push Not at hex
            simp [hex]
        calc
          ((2 : ℝ) ^ n)⁻¹ * ∑ w : Word n, (d n w * d n w - d n w) ^ 2
              ≤ ((2 : ℝ) ^ n)⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((2 : ℝ) ^ n)⁻¹ := mul_one _
      have ht_zero : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (nhds 0) := by
        simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hsq_le : ‖ContinuousLinearMapWOT.toCLM (P * P - P).val tracialVacuum‖ ^ 2 ≤ 0 :=
        le_of_tendsto_of_tendsto hnorm_lim ht_zero (Eventually.of_forall hle_pow)
      have hsq_eq : ‖ContinuousLinearMapWOT.toCLM (P * P - P).val tracialVacuum‖ ^ 2 = 0 :=
        le_antisymm hsq_le (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
    have htr0 : tracialState (star (P * P - P) * (P * P - P)) = 0 := by
      change inner ℂ tracialVacuum
        ((star (ContinuousLinearMapWOT.toCLM (P * P - P).val))
          (ContinuousLinearMapWOT.toCLM (P * P - P).val tracialVacuum)) = 0
      rw [hdiff_zero, map_zero, inner_zero_right]
    exact sub_eq_zero.mp (tracialState_faithful (P * P - P) htr0)
  · have hst := isUCCS_psiMap.2.2.2.1 x
    change hyperfiniteOpSpace.state (psiMap x) = (t : ℂ)
    rw [hst]
    change A 0 Fin.elim0 Fin.elim0 = (t : ℂ)
    simp only [A, Matrix.diagonal_apply_eq, d, wordVal, pow_zero, mul_one, Nat.cast_zero, sub_zero]
    rw [min_eq_right ht1, max_eq_right ht0]

/-! ### Section 8: Coalgebra structure δ on `hyperfiniteOpSpace` and finality -/

private lemma isUCCS_comp {X Y Z : MatrixNormedWithState}
    {f : X.Carrier → Y.Carrier} {g : Y.Carrier → Z.Carrier}
    (hf : IsUCCS X Y f) (hg : IsUCCS Y Z g) :
    IsUCCS X Z (g ∘ f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y; simp [hf.1, hg.1]
  · intro c x; simp [hf.2.1, hg.2.1]
  · simp [hf.2.2.1, hg.2.2.1]
  · intro x; simp [hf.2.2.2.1, hg.2.2.2.1]
  · intro k M
    have hmap : M.map (g ∘ f) = (M.map f).map g := by ext i j; rfl
    rw [hmap]
    exact (hg.2.2.2.2 k (M.map f)).trans (hf.2.2.2.2 k M)

private def deltaHyperfinite :
    hyperfiniteOpSpace.Carrier → (double hyperfiniteOpSpace).Carrier :=
  (doubleMap (X := compatibleOpSpace) (Y := hyperfiniteOpSpace) psiMap) ∘
    (fun x : compatibleOpSpace.Carrier => (shiftCompat x : (double compatibleOpSpace).Carrier)) ∘
    (fun T : hyperfiniteOpSpace.Carrier => (phiMap T : compatibleOpSpace.Carrier))

private def deltaInvHyperfinite :
    (double hyperfiniteOpSpace).Carrier → hyperfiniteOpSpace.Carrier :=
  (fun x : compatibleOpSpace.Carrier => (psiMap x : hyperfiniteOpSpace.Carrier)) ∘
    (fun Y : (double compatibleOpSpace).Carrier => (unshiftCompat Y : compatibleOpSpace.Carrier)) ∘
    (doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap)

private lemma isUCCS_deltaHyperfinite :
    IsUCCS hyperfiniteOpSpace (double hyperfiniteOpSpace) deltaHyperfinite :=
  isUCCS_comp (isUCCS_comp isUCCS_phiMap isUCCS_shiftCompat)
    (isUCCS_doubleMap compatibleOpSpace hyperfiniteOpSpace psiMap isUCCS_psiMap)

private lemma isUCCS_deltaInvHyperfinite :
    IsUCCS (double hyperfiniteOpSpace) hyperfiniteOpSpace deltaInvHyperfinite :=
  isUCCS_comp
    (isUCCS_comp (isUCCS_doubleMap hyperfiniteOpSpace compatibleOpSpace phiMap isUCCS_phiMap)
      isUCCS_unshiftCompat)
    isUCCS_psiMap

private lemma deltaInv_delta (T : hyperfiniteFactor) :
    deltaInvHyperfinite (deltaHyperfinite T) = T := by
  have h1 : doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap
      (doubleMap (X := compatibleOpSpace) (Y := hyperfiniteOpSpace) psiMap (shiftCompat (phiMap T))) =
      shiftCompat (phiMap T) :=
    Matrix.ext fun a b => phiMap_psiMap _
  change psiMap (unshiftCompat
    (doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap
      (doubleMap (X := compatibleOpSpace) (Y := hyperfiniteOpSpace) psiMap (shiftCompat (phiMap T))))) = T
  rw [h1, unshiftCompat_shiftCompat, psiMap_phiMap]

private lemma delta_deltaInv (M : Matrix (Fin 2) (Fin 2) hyperfiniteFactor) :
    deltaHyperfinite (deltaInvHyperfinite M) = M := by
  have h1 : doubleMap (X := compatibleOpSpace) (Y := hyperfiniteOpSpace) psiMap
      (doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap M) = M :=
    Matrix.ext fun a b => psiMap_phiMap _
  have h0 : shiftCompat (phiMap (psiMap (unshiftCompat
      (doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap M)))) =
      doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap M :=
    (congrArg shiftCompat (phiMap_psiMap _)).trans (shiftCompat_unshiftCompat _)
  exact (congrArg (doubleMap (X := compatibleOpSpace) (Y := hyperfiniteOpSpace) psiMap) h0).trans h1

private lemma firstQubitBlock_embedStep {n : ℕ} (A : Mat2 (n + 1)) (a b : Fin 2) :
    firstQubitBlock (embedStep A) a b = embedStep (firstQubitBlock A a b) := by
  ext u v
  simp only [firstQubitBlock, embedStep, Matrix.of_apply]
  have hlu : Fin.cons (α := fun _ => Fin 2) a u (Fin.last (n + 1)) = u (Fin.last n) := by
    have hlast : Fin.last (n + 1) = (Fin.last n).succ := rfl
    rw [hlast, Fin.cons_succ]
  have hlv : Fin.cons (α := fun _ => Fin 2) b v (Fin.last (n + 1)) = v (Fin.last n) := by
    have hlast : Fin.last (n + 1) = (Fin.last n).succ := rfl
    rw [hlast, Fin.cons_succ]
  have hiu : Fin.init (Fin.cons (α := fun _ => Fin 2) a u) = Fin.cons a (Fin.init u) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.init]
    · intro j; simp [Fin.init]
  have hiv : Fin.init (Fin.cons (α := fun _ => Fin 2) b v) = Fin.cons b (Fin.init v) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.init]
    · intro j; simp [Fin.init]
  rw [hlu, hlv, hiu, hiv]

private lemma firstQubitBlock_liftEmbed {n : ℕ} :
    ∀ (k : ℕ) (A : Mat2 (n + 1)) (a b : Fin 2),
      firstQubitBlock (cast (congrArg Mat2 (Nat.add_right_comm n 1 k)) (liftEmbed k A)) a b =
        liftEmbed k (firstQubitBlock A a b)
  | 0, _, _, _ => rfl
  | k + 1, A, a, b => by
    have h1 : cast (congrArg Mat2 (Nat.add_right_comm n 1 (k + 1))) (liftEmbed (k + 1) A) =
        embedStep (cast (congrArg Mat2 (Nat.add_right_comm n 1 k)) (liftEmbed k A)) := by
      have hcast_es : ∀ {p q : ℕ} (h : p = q) (B : Mat2 p),
          cast (congrArg Mat2 (congrArg (· + 1) h)) (embedStep B) =
            embedStep (cast (congrArg Mat2 h) B) := by
        intro p q h B; subst h; rfl
      exact hcast_es (Nat.add_right_comm n 1 k) (liftEmbed k A)
    rw [h1, firstQubitBlock_embedStep, firstQubitBlock_liftEmbed k A a b]
    rfl

private lemma firstQubitBlock_cast {a b : ℕ} (h : a = b) (A : Mat2 (a + 1)) (x y : Fin 2) :
    firstQubitBlock (cast (congrArg Mat2 (congrArg (· + 1) h)) A) x y =
      cast (congrArg Mat2 h) (firstQubitBlock A x y) := by
  subst h; rfl

private lemma deltaHyperfinite_leftMulOp {n : ℕ} (A : Mat2 (n + 1)) (T : hyperfiniteFactor)
    (a b : Fin 2) (hT : IsLeftMulOp A (ContinuousLinearMapWOT.toCLM T.val)) :
    IsLeftMulOp (firstQubitBlock A a b)
      (ContinuousLinearMapWOT.toCLM (deltaHyperfinite T a b).val) := by
  have hTeq : T = leftMulFactor A := by
    apply Subtype.ext
    apply ContinuousLinearMapWOT.toCLM_injective
    exact isLeftMulOp_unique hT
  have hcompat_eq : shiftCompat (phiMap T) a b = phiMap (leftMulFactor (firstQubitBlock A a b)) := by
    refine Subtype.ext (funext fun m => Matrix.ext fun u v => ?_)
    by_cases hnm : n ≤ m
    · have hsub2 : n + (m - n) = m := Nat.add_sub_of_le hnm
      have hsub1 : (n + 1) + (m - n) = m + 1 := by omega
      have h1 : (phiMap T).val (m + 1) =
          cast (congrArg Mat2 hsub1) (liftEmbed (m - n) A) := by
        rw [hTeq]
        change extractMat (leftMulOp A) (m + 1) = _
        have hex := extractMat_leftMulOp_ge A (by omega : n + 1 ≤ m + 1)
        have hdiff : m + 1 - (n + 1) = m - n := by omega
        rw [hex]
        have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (h₁ : (n + 1) + k₁ = m + 1)
            (h₂ : (n + 1) + k₂ = m + 1),
            cast (congrArg Mat2 h₁) (liftEmbed k₁ A) = cast (congrArg Mat2 h₂) (liftEmbed k₂ A) := by
          intro k₁ k₂ hk h₁ h₂
          subst hk; rfl
        exact hcast hdiff (Nat.add_sub_of_le (by omega : n + 1 ≤ m + 1)) hsub1
      have h2 : (phiMap (leftMulFactor (firstQubitBlock A a b))).val m =
          cast (congrArg Mat2 hsub2) (liftEmbed (m - n) (firstQubitBlock A a b)) := by
        change extractMat (leftMulOp (firstQubitBlock A a b)) m = _
        exact extractMat_leftMulOp_ge (firstQubitBlock A a b) hnm
      change firstQubitBlock ((phiMap T).val (m + 1)) a b u v =
        (phiMap (leftMulFactor (firstQubitBlock A a b))).val m u v
      rw [h1, h2]
      have hfq : firstQubitBlock (cast (congrArg Mat2 hsub1) (liftEmbed (m - n) A)) a b =
          cast (congrArg Mat2 hsub2) (liftEmbed (m - n) (firstQubitBlock A a b)) := by
        have h1' : firstQubitBlock (cast (congrArg Mat2 (congrArg (· + 1) hsub2))
            (cast (congrArg Mat2 (Nat.add_right_comm n 1 (m - n))) (liftEmbed (m - n) A))) a b =
            cast (congrArg Mat2 hsub2) (firstQubitBlock
              (cast (congrArg Mat2 (Nat.add_right_comm n 1 (m - n))) (liftEmbed (m - n) A)) a b) :=
          firstQubitBlock_cast hsub2 _ a b
        have hcc : cast (congrArg Mat2 hsub1) (liftEmbed (m - n) A) =
            cast (congrArg Mat2 (congrArg (· + 1) hsub2))
              (cast (congrArg Mat2 (Nat.add_right_comm n 1 (m - n))) (liftEmbed (m - n) A)) := by
          rw [cast_cast]
        rw [hcc, h1', firstQubitBlock_liftEmbed (m - n) A a b]
      rw [hfq]
    · have hmn : m < n := Nat.lt_of_not_ge hnm
      have hsub : m + (n - m) = n := Nat.add_sub_of_le (le_of_lt hmn)
      have hcompat1 : (shiftCompat (phiMap T) a b).val m =
          iterPartialTrace (n - m)
            (cast (congrArg Mat2 hsub.symm) ((shiftCompat (phiMap T) a b).val n)) := by
        rw [compatible_val_cast (shiftCompat (phiMap T) a b) hsub.symm]
        exact (compatible_iterPartialTrace (shiftCompat (phiMap T) a b) m (n - m)).symm
      have hcompat2 : (phiMap (leftMulFactor (firstQubitBlock A a b))).val m =
          iterPartialTrace (n - m)
            (cast (congrArg Mat2 hsub.symm)
              ((phiMap (leftMulFactor (firstQubitBlock A a b))).val n)) := by
        rw [compatible_val_cast (phiMap (leftMulFactor (firstQubitBlock A a b))) hsub.symm]
        exact (compatible_iterPartialTrace
          (phiMap (leftMulFactor (firstQubitBlock A a b))) m (n - m)).symm
      have hleveln : (shiftCompat (phiMap T) a b).val n =
          (phiMap (leftMulFactor (firstQubitBlock A a b))).val n := by
        rw [hTeq]
        change firstQubitBlock (extractMat (leftMulOp A) (n + 1)) a b =
          extractMat (leftMulOp (firstQubitBlock A a b)) n
        rw [extractMat_leftMulOp_eq A (le_refl (n + 1)),
          iterPartialTrace_eq_of_zero (Nat.sub_self (n + 1)) A (Nat.add_sub_of_le (le_refl (n + 1))),
          extractMat_leftMulOp_eq (firstQubitBlock A a b) (le_refl n),
          iterPartialTrace_eq_of_zero (Nat.sub_self n) (firstQubitBlock A a b)
            (Nat.add_sub_of_le (le_refl n))]
      rw [hcompat1, hcompat2, hleveln]
  have hdelta_eq : deltaHyperfinite T a b = leftMulFactor (firstQubitBlock A a b) := by
    change psiMap (shiftCompat (phiMap T) a b) = _
    rw [hcompat_eq, psiMap_phiMap]
  rw [hdelta_eq]
  exact isLeftMulOp_leftMulOp (firstQubitBlock A a b)

private lemma finality_hyperfinite (X : MatrixNormedWithState) (hX : IsUnitalOpSpace X)
    (α : X.Carrier → (double X).Carrier) (hα : IsUCCS X (double X) α) :
    ∃! u : X.Carrier → hyperfiniteOpSpace.Carrier,
      IsUCCS X hyperfiniteOpSpace u ∧
        ∀ x : X.Carrier, deltaHyperfinite (u x) = doubleMap u (α x) := by
  obtain ⟨uc, ⟨huc, huc_sq⟩, huc_uniq⟩ := finality_compatible X hX α hα
  refine ⟨psiMap ∘ uc, ⟨isUCCS_comp huc isUCCS_psiMap, ?_⟩, ?_⟩
  · intro x
    have h0 : shiftCompat (phiMap (psiMap (uc x))) =
        doubleMap (X := X) (Y := compatibleOpSpace) uc (α x) :=
      (congrArg shiftCompat (phiMap_psiMap (uc x))).trans (huc_sq x)
    exact (congrArg (doubleMap (X := compatibleOpSpace) (Y := hyperfiniteOpSpace) psiMap) h0).trans
      (Matrix.ext fun a b => rfl)
  · rintro v ⟨hv, hv_sq⟩
    have hcomp_uccs : IsUCCS X compatibleOpSpace (phiMap ∘ v) :=
      isUCCS_comp hv isUCCS_phiMap
    have hcomp_sq : ∀ x : X.Carrier,
        shiftCompat ((phiMap ∘ v) x) = doubleMap (X := X) (Y := compatibleOpSpace) (phiMap ∘ v) (α x) := by
      intro x
      have h := congrArg (doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap) (hv_sq x)
      have hL : doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap
          (deltaHyperfinite (v x)) = shiftCompat (phiMap (v x)) :=
        Matrix.ext fun a b => phiMap_psiMap _
      have hR : doubleMap (X := hyperfiniteOpSpace) (Y := compatibleOpSpace) phiMap
          (doubleMap (X := X) (Y := hyperfiniteOpSpace) v (α x)) =
          doubleMap (X := X) (Y := compatibleOpSpace) (phiMap ∘ v) (α x) :=
        Matrix.ext fun a b => rfl
      rw [hL, hR] at h
      exact h
    have heq : phiMap ∘ v = uc := huc_uniq (phiMap ∘ v) ⟨hcomp_uccs, hcomp_sq⟩
    funext x
    have hvx : v x = psiMap (phiMap (v x)) := (psiMap_phiMap (v x)).symm
    exact hvx.trans (congrArg psiMap (congrFun heq x))

theorem main_proof :
    IsUnitalOpSpace hyperfiniteOpSpace ∧
    IsUnitalOpSpace compatibleOpSpace ∧
    (∀ X : MatrixNormedWithState, IsUnitalOpSpace X → IsUnitalOpSpace (double X)) ∧
    (∀ (X Y : MatrixNormedWithState) (f : X.Carrier → Y.Carrier),
      IsUCCS X Y f → IsUCCS (double X) (double Y) (doubleMap f)) ∧
    (∀ (n : ℕ) (A : Mat2 n), ∃! T : hyperfiniteFactor,
      IsLeftMulOp A (ContinuousLinearMapWOT.toCLM T.val) ∧
      ‖ContinuousLinearMapWOT.toCLM T.val‖ = ‖A‖ ∧
      tracialState T = trNormed A) ∧
    ((hyperfiniteFactor : Set (TracialHilbert →WOT[ℂ] TracialHilbert)) =
      closure finiteLeftMultipliers) ∧
    (∀ S T : hyperfiniteFactor, tracialState (S * T) = tracialState (T * S)) ∧
    (∀ T : hyperfiniteFactor, tracialState (star T * T) = 0 → T = 0) ∧
    (∀ T : hyperfiniteFactor, (∀ S : hyperfiniteFactor, T * S = S * T) →
      T = tracialState T • (1 : hyperfiniteFactor)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ P : hyperfiniteFactor, star P = P ∧ P * P = P ∧ tracialState P = (t : ℂ)) ∧
    ({T : TracialHilbert →WOT[ℂ] TracialHilbert |
        T ∈ hyperfiniteFactor ∧ ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} =
      closure unitBallFiniteLeftMultipliers) ∧
    (∃ (Φ : hyperfiniteOpSpace.Carrier → compatibleOpSpace.Carrier)
       (Ψ : compatibleOpSpace.Carrier → hyperfiniteOpSpace.Carrier),
      IsUCCS hyperfiniteOpSpace compatibleOpSpace Φ ∧
      IsUCCS compatibleOpSpace hyperfiniteOpSpace Ψ ∧
      (∀ T, Ψ (Φ T) = T) ∧
      (∀ x, Φ (Ψ x) = x)) ∧
    (∃ (δ : hyperfiniteOpSpace.Carrier → (double hyperfiniteOpSpace).Carrier)
       (δ_inv : (double hyperfiniteOpSpace).Carrier → hyperfiniteOpSpace.Carrier),
      IsUCCS hyperfiniteOpSpace (double hyperfiniteOpSpace) δ ∧
      IsUCCS (double hyperfiniteOpSpace) hyperfiniteOpSpace δ_inv ∧
      (∀ T, δ_inv (δ T) = T) ∧
      (∀ M, δ (δ_inv M) = M) ∧
      (∀ (n : ℕ) (A : Mat2 (n + 1)) (T : hyperfiniteFactor) (a b : Fin 2),
        IsLeftMulOp A (ContinuousLinearMapWOT.toCLM T.val) →
        IsLeftMulOp (firstQubitBlock A a b) (ContinuousLinearMapWOT.toCLM (δ T a b).val)) ∧
      (∀ (X : MatrixNormedWithState), IsUnitalOpSpace X →
        ∀ (α : X.Carrier → (double X).Carrier), IsUCCS X (double X) α →
          ∃! u : X.Carrier → hyperfiniteOpSpace.Carrier,
            IsUCCS X hyperfiniteOpSpace u ∧ ∀ x : X.Carrier, δ (u x) = doubleMap u (α x))) :=
  ⟨isUnitalOpSpace_hyperfinite,
   isUnitalOpSpace_compatible,
   isUnitalOpSpace_double,
   isUCCS_doubleMap,
   existsUnique_leftMulFactor,
   hyperfiniteFactor_eq_closure,
   tracialState_mul_comm,
   tracialState_faithful,
   hyperfiniteFactor_center,
   exists_projection_of_trace,
   unitBall_eq_closure_unitBallFiniteLeftMultipliers,
   ⟨phiMap, psiMap, isUCCS_phiMap, isUCCS_psiMap, psiMap_phiMap, phiMap_psiMap⟩,
   ⟨deltaHyperfinite, deltaInvHyperfinite, isUCCS_deltaHyperfinite, isUCCS_deltaInvHyperfinite,
     deltaInv_delta, delta_deltaInv, fun _ A T a b hT => deltaHyperfinite_leftMulOp A T a b hT,
     finality_hyperfinite⟩⟩

end

end OMA.P_mo_2100

theorem OMA.solution : type_of% @OMA.S_mo_2100.main :=
  OMA.P_mo_2100.main_proof
