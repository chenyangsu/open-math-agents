import OMAStatements.S_mo_478187

open Matrix MeasureTheory Topology Filter

namespace OMA.S_mo_478187.Proof

/-! ### Section 1: Basic algebraic properties of `O(n, m)` and `indefInner` -/

@[simp] private lemma indef_one_val {n m : ℕ} : (1 : IndefiniteOrthogonal n m).1 = 1 := rfl
@[simp] private lemma indef_mul_val {n m : ℕ} (g h : IndefiniteOrthogonal n m) :
    (g * h).1 = g.1 * h.1 := rfl
@[simp] private lemma indef_inv_val {n m : ℕ} (g : IndefiniteOrthogonal n m) :
    (g⁻¹).1 = sigMatrix n m * g.1ᵀ * sigMatrix n m := rfl
@[simp] private lemma orth_one_val {k : ℕ} : (1 : OrthogonalMat k).1 = 1 := rfl
@[simp] private lemma orth_mul_val {k : ℕ} (A B : OrthogonalMat k) : (A * B).1 = A.1 * B.1 := rfl
@[simp] private lemma orth_inv_val {k : ℕ} (A : OrthogonalMat k) : (A⁻¹).1 = A.1ᵀ := rfl
@[simp] private lemma maxCompactEmb_val {n m : ℕ} (k : MaxCompact n m) :
    (maxCompactEmb n m k).1 = Matrix.fromBlocks k.1.1 0 0 k.2.1 := rfl

private lemma continuous_indef_val {n m : ℕ} :
    Continuous (fun g : IndefiniteOrthogonal n m => g.1) :=
  continuous_subtype_val

private lemma continuous_orth_val {k : ℕ} :
    Continuous (fun A : OrthogonalMat k => A.1) :=
  continuous_subtype_val

private lemma continuous_matrix_entry {ι κ α X : Type*} [TopologicalSpace α] [TopologicalSpace X]
    {f : X → Matrix ι κ α} (hf : Continuous f) (i : ι) (j : κ) :
    Continuous (fun x => f x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (show Continuous (fun x => Matrix.of.symm (f x)) from hf))

private lemma sigMatrix_sq (n m : ℕ) : sigMatrix n m * sigMatrix n m = 1 := by
  rw [sigMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  cases i <;> cases j <;> simp [Matrix.diagonal, Matrix.one_apply]

private lemma sigMatrix_transpose (n m : ℕ) : (sigMatrix n m)ᵀ = sigMatrix n m :=
  Matrix.diagonal_transpose _

private lemma indefOrth_mul_sig_transpose {n m : ℕ} (g : IndefiniteOrthogonal n m) :
    g.1 * sigMatrix n m * g.1ᵀ = sigMatrix n m := by
  have hright : g.1 * (sigMatrix n m * g.1ᵀ * sigMatrix n m) = 1 :=
    congrArg Subtype.val (mul_inv_cancel g)
  calc g.1 * sigMatrix n m * g.1ᵀ
      = (g.1 * sigMatrix n m * g.1ᵀ) * 1 := (Matrix.mul_one _).symm
    _ = (g.1 * sigMatrix n m * g.1ᵀ) * (sigMatrix n m * sigMatrix n m) := by rw [sigMatrix_sq]
    _ = (g.1 * (sigMatrix n m * g.1ᵀ * sigMatrix n m)) * sigMatrix n m := by
        simp [Matrix.mul_assoc]
    _ = 1 * sigMatrix n m := by rw [hright]
    _ = sigMatrix n m := Matrix.one_mul _

private lemma indefInner_eq_dotProduct (n m : ℕ) (x y : Fin n ⊕ Fin m → ℝ) :
    indefInner n m x y = dotProduct x ((sigMatrix n m).mulVec y) := by
  unfold indefInner sigMatrix
  rw [dotProduct, Fintype.sum_sum_type]
  simp [Matrix.mulVec_diagonal, sub_eq_add_neg, add_comm]

private lemma indefInner_symm (n m : ℕ) (x y : Fin n ⊕ Fin m → ℝ) :
    indefInner n m x y = indefInner n m y x := by
  unfold indefInner
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

private lemma indefInner_add_left (n m : ℕ) (x y z : Fin n ⊕ Fin m → ℝ) :
    indefInner n m (x + y) z = indefInner n m x z + indefInner n m y z := by
  rw [indefInner_eq_dotProduct, indefInner_eq_dotProduct, indefInner_eq_dotProduct,
    add_dotProduct]

private lemma indefInner_smul_left (n m : ℕ) (c : ℝ) (x y : Fin n ⊕ Fin m → ℝ) :
    indefInner n m (c • x) y = c * indefInner n m x y := by
  rw [indefInner_eq_dotProduct, indefInner_eq_dotProduct, smul_dotProduct, smul_eq_mul]

private lemma indefInner_add_right (n m : ℕ) (x y z : Fin n ⊕ Fin m → ℝ) :
    indefInner n m x (y + z) = indefInner n m x y + indefInner n m x z := by
  rw [indefInner_symm, indefInner_add_left, indefInner_symm, indefInner_symm n m z x]

private lemma indefInner_smul_right (n m : ℕ) (c : ℝ) (x y : Fin n ⊕ Fin m → ℝ) :
    indefInner n m x (c • y) = c * indefInner n m x y := by
  rw [indefInner_symm, indefInner_smul_left, indefInner_symm]

private lemma indefInner_sum_left {ι : Type*} (s : Finset ι) (n m : ℕ)
    (f : ι → Fin n ⊕ Fin m → ℝ) (y : Fin n ⊕ Fin m → ℝ) :
    indefInner n m (∑ i ∈ s, f i) y = ∑ i ∈ s, indefInner n m (f i) y := by
  rw [indefInner_eq_dotProduct, sum_dotProduct]
  simp_rw [indefInner_eq_dotProduct]

private lemma indefInner_sum_right {ι : Type*} (s : Finset ι) (n m : ℕ)
    (x : Fin n ⊕ Fin m → ℝ) (f : ι → Fin n ⊕ Fin m → ℝ) :
    indefInner n m x (∑ i ∈ s, f i) = ∑ i ∈ s, indefInner n m x (f i) := by
  rw [indefInner_symm, indefInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => indefInner_symm n m (f i) x

private lemma indefInner_mulVec {n m : ℕ} (g : IndefiniteOrthogonal n m)
    (x y : Fin n ⊕ Fin m → ℝ) :
    indefInner n m (g.1.mulVec x) (g.1.mulVec y) = indefInner n m x y := by
  rw [indefInner_eq_dotProduct, indefInner_eq_dotProduct]
  have h1 : Matrix.vecMul (g.1.mulVec x) (sigMatrix n m) =
      Matrix.vecMul x (g.1ᵀ * sigMatrix n m) := by
    rw [← Matrix.vecMul_vecMul]
    congr 1
    ext i
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  calc dotProduct (g.1.mulVec x) ((sigMatrix n m).mulVec (g.1.mulVec y))
      = dotProduct (g.1.mulVec x) ((sigMatrix n m * g.1).mulVec y) := by
        rw [Matrix.mulVec_mulVec]
    _ = Matrix.vecMul (g.1.mulVec x) (sigMatrix n m * g.1) ⬝ᵥ y :=
        Matrix.dotProduct_mulVec _ _ _
    _ = Matrix.vecMul (Matrix.vecMul (g.1.mulVec x) (sigMatrix n m)) g.1 ⬝ᵥ y := by
        rw [← Matrix.vecMul_vecMul]
    _ = Matrix.vecMul (Matrix.vecMul x (g.1ᵀ * sigMatrix n m)) g.1 ⬝ᵥ y := by rw [h1]
    _ = Matrix.vecMul x (g.1ᵀ * sigMatrix n m * g.1) ⬝ᵥ y := by rw [Matrix.vecMul_vecMul]
    _ = Matrix.vecMul x (sigMatrix n m) ⬝ᵥ y := by rw [g.2]
    _ = x ⬝ᵥ (sigMatrix n m).mulVec y := (Matrix.dotProduct_mulVec _ _ _).symm

private lemma indefInner_baseFrame (n m : ℕ) (i j : Fin m) :
    indefInner n m (baseFrame n m i) (baseFrame n m j) = if i = j then 1 else 0 := by
  unfold indefInner baseFrame
  simp only [Pi.single_apply]
  have h1 : ∑ k : Fin n,
      (if Sum.inl k = (Sum.inr i : Fin n ⊕ Fin m) then (1 : ℝ) else 0) *
      (if Sum.inl k = (Sum.inr j : Fin n ⊕ Fin m) then (1 : ℝ) else 0) = 0 := by
    simp
  rw [h1, sub_zero]
  simp [eq_comm]

private lemma frameAction_mul {n m : ℕ} (g h : IndefiniteOrthogonal n m)
    (x : Fin m → Fin n ⊕ Fin m → ℝ) :
    frameAction (g * h) x = frameAction g (frameAction h x) := by
  funext j
  change (g.1 * h.1).mulVec (x j) = g.1.mulVec (h.1.mulVec (x j))
  exact (Matrix.mulVec_mulVec _ _ _).symm

private lemma frameAction_one {n m : ℕ} (x : Fin m → Fin n ⊕ Fin m → ℝ) :
    frameAction (1 : IndefiniteOrthogonal n m) x = x := by
  funext j
  change (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).mulVec (x j) = x j
  rw [Matrix.one_mulVec]

/-! ### Section 2: Stabilizer and orbit characterization for `O(n, m)` on `m`-frames -/

private lemma frameStab_eq (n m : ℕ) :
    frameStab n m = Set.range (fun A : OrthogonalMat n => maxCompactEmb n m (A, 1)) := by
  ext g
  constructor
  · intro hg
    have hcol : ∀ j : Fin m, g.1.mulVec (Pi.single (Sum.inr j) 1) = Pi.single (Sum.inr j) 1 :=
      fun j => congrFun hg j
    have hgb : ∀ (p : Fin n ⊕ Fin m) (j : Fin m),
        g.1 p (Sum.inr j) = if p = Sum.inr j then 1 else 0 := by
      intro p j
      have hp := congrFun (hcol j) p
      simpa [Matrix.mulVec_single, Pi.single_apply] using hp
    have hgc : ∀ (j : Fin m) (i : Fin n), g.1 (Sum.inr j) (Sum.inl i) = 0 := by
      intro j i
      have h0 : (g.1ᵀ * sigMatrix n m * g.1) (Sum.inl i) (Sum.inr j) =
          sigMatrix n m (Sum.inl i) (Sum.inr j) := by rw [g.2]
      have hrhs : sigMatrix n m (Sum.inl i) (Sum.inr j) = 0 := by
        simp [sigMatrix, Matrix.diagonal]
      rw [hrhs] at h0
      have hlhs : (g.1ᵀ * sigMatrix n m * g.1) (Sum.inl i) (Sum.inr j) =
          g.1 (Sum.inr j) (Sum.inl i) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sigMatrix, Matrix.diagonal_apply,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        simp [hgb]
      linarith
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i₁ i₂ => g.1 (Sum.inl i₁) (Sum.inl i₂)
    have hA : Aᵀ * A = 1 := by
      ext i₁ i₂
      have h0 : (g.1ᵀ * sigMatrix n m * g.1) (Sum.inl i₁) (Sum.inl i₂) =
          sigMatrix n m (Sum.inl i₁) (Sum.inl i₂) := by rw [g.2]
      have hlhs : (g.1ᵀ * sigMatrix n m * g.1) (Sum.inl i₁) (Sum.inl i₂) = -(Aᵀ * A) i₁ i₂ := by
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sigMatrix, Matrix.diagonal_apply,
          Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hgc, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero, A, Matrix.of_apply]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [Finset.sum_ite_eq']
      have hrhs : sigMatrix n m (Sum.inl i₁) (Sum.inl i₂) = -(1 : Matrix (Fin n) (Fin n) ℝ) i₁ i₂ := by
        simp [sigMatrix, Matrix.diagonal, Matrix.one_apply]
        split_ifs <;> simp
      linarith
    refine ⟨⟨A, hA⟩, Subtype.ext ?_⟩
    ext p q
    rw [maxCompactEmb_val]
    cases p with
    | inl i =>
      cases q with
      | inl i' => simp [Matrix.fromBlocks, A]
      | inr j => simp [Matrix.fromBlocks, hgb]
    | inr j =>
      cases q with
      | inl i => simp [Matrix.fromBlocks, hgc]
      | inr j' => simp [Matrix.fromBlocks, hgb, Matrix.one_apply]
  · rintro ⟨A, rfl⟩
    funext j
    ext p
    simp only [frameAction, baseFrame, maxCompactEmb_val, orth_one_val]
    cases p with
    | inl i => simp [Matrix.mulVec_single, Matrix.fromBlocks]
    | inr r => simp [Matrix.mulVec_single, Matrix.fromBlocks, Matrix.one_apply, Pi.single_apply, eq_comm]

private lemma frameOrbit_eq (n m : ℕ) :
    frameOrbit n m =
      { x : Fin m → Fin n ⊕ Fin m → ℝ |
        ∀ i j : Fin m, indefInner n m (x i) (x j) = if i = j then 1 else 0 } := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩ i j
    change indefInner n m (g.1.mulVec (baseFrame n m i)) (g.1.mulVec (baseFrame n m j)) = _
    rw [indefInner_mulVec, indefInner_baseFrame]
  · intro hx
    change ∀ i j : Fin m, indefInner n m (x i) (x j) = if i = j then 1 else 0 at hx
    let L : (Fin n ⊕ Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      { toFun := fun w j => indefInner n m (x j) w
        map_add' := fun u v => by funext j; exact indefInner_add_right n m (x j) u v
        map_smul' := fun c u => by funext j; exact indefInner_smul_right n m c (x j) u }
    let W : Submodule ℝ (Fin n ⊕ Fin m → ℝ) := LinearMap.ker L
    have hL_surj : Function.Surjective L := by
      intro c
      refine ⟨∑ i : Fin m, c i • x i, ?_⟩
      funext j
      change indefInner n m (x j) (∑ i : Fin m, c i • x i) = c j
      rw [indefInner_sum_right]
      simp [indefInner_smul_right, hx, eq_comm]
    have hW_dim : Module.finrank ℝ W = n := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL_surj
      have hdom : Module.finrank ℝ (Fin n ⊕ Fin m → ℝ) = n + m := by
        rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have hcod : Module.finrank ℝ (LinearMap.range L) = m := by
        rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_fin]
      change Module.finrank ℝ (LinearMap.ker L) = n
      omega
    have hW_neg : ∀ w ∈ W, w ≠ 0 → indefInner n m w w < 0 := by
      intro w hw hw0
      by_contra hge
      push_neg at hge
      let N₀ : Submodule ℝ (Fin n ⊕ Fin m → ℝ) :=
        { carrier := { v | ∀ j : Fin m, v (Sum.inr j) = 0 }
          add_mem' := fun hu hv j => by simp [hu j, hv j]
          zero_mem' := fun _ => rfl
          smul_mem' := fun c _ hv j => by simp [hv j] }
      have hN₀_dim : Module.finrank ℝ N₀ = n := by
        let e : (Fin n → ℝ) ≃ₗ[ℝ] N₀ :=
          { toFun := fun u => ⟨Sum.elim u 0, fun _ => rfl⟩
            map_add' := fun u v => Subtype.ext <| by funext p; cases p <;> simp
            map_smul' := fun c u => Subtype.ext <| by funext p; cases p <;> simp
            invFun := fun v i => v.1 (Sum.inl i)
            left_inv := fun _ => rfl
            right_inv := fun v => Subtype.ext <| by
              funext p; cases p with | inl i => rfl | inr j => exact (v.2 j).symm }
        rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
      let φ : (Option (Fin m) → ℝ) →ₗ[ℝ] (Fin n ⊕ Fin m → ℝ) :=
        { toFun := fun c => c none • w + ∑ j : Fin m, c (some j) • x j
          map_add' := fun c d => by
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            abel
          map_smul' := fun r c => by
            simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]
            rfl }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have hcj : ∀ j : Fin m, c (some j) = 0 := by
          intro j
          have hinner : indefInner n m (x j) (φ c) = 0 := by
            rw [hc]; unfold indefInner; simp
          have hwj : indefInner n m (x j) w = 0 := congrFun (LinearMap.mem_ker.mp hw) j
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, indefInner_add_right,
            indefInner_smul_right, hwj, mul_zero, zero_add, indefInner_sum_right] at hinner
          simpa [hx, eq_comm] using hinner
        have hcn : c none = 0 := by
          have h1 : c none • w = 0 := by simpa [φ, hcj] using hc
          exact (smul_eq_zero.mp h1).resolve_right hw0
        funext o
        cases o with
        | none => exact hcn
        | some j => exact hcj j
      let Vp : Submodule ℝ (Fin n ⊕ Fin m → ℝ) := LinearMap.range φ
      have hVp_dim : Module.finrank ℝ Vp = m + 1 := by
        rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_pi, Fintype.card_option,
          Fintype.card_fin]
      have hinf_pos : 0 < Module.finrank ℝ (Vp ⊓ N₀ : Submodule ℝ (Fin n ⊕ Fin m → ℝ)) := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq Vp N₀
        have hle : Module.finrank ℝ (Vp ⊔ N₀ : Submodule ℝ (Fin n ⊕ Fin m → ℝ)) ≤ n + m := by
          have := Submodule.finrank_le (Vp ⊔ N₀)
          simpa [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] using this
        omega
      have hinf_ne : (Vp ⊓ N₀ : Submodule ℝ (Fin n ⊕ Fin m → ℝ)) ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hinf_pos
        exact lt_irrefl 0 hinf_pos
      obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
      obtain ⟨hzVp, hzN₀⟩ := hz_mem
      obtain ⟨c, rfl⟩ := hzVp
      have hpos : 0 ≤ indefInner n m (φ c) (φ c) := by
        have hwj : ∀ j : Fin m, indefInner n m (x j) w = 0 :=
          fun j => congrFun (LinearMap.mem_ker.mp hw) j
        have hcalc : indefInner n m (φ c) (φ c) =
            (c none) ^ 2 * indefInner n m w w + ∑ j : Fin m, (c (some j)) ^ 2 := by
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, indefInner_add_left, indefInner_add_right,
            indefInner_smul_left, indefInner_smul_right, indefInner_sum_left, indefInner_sum_right]
          have hcross1 : ∑ j : Fin m, c (some j) * indefInner n m (x j) w = 0 := by
            refine Finset.sum_eq_zero fun j _ => by rw [hwj j, mul_zero]
          have hcross2 : ∑ j : Fin m, c (some j) * (c none * indefInner n m w (x j)) = 0 := by
            refine Finset.sum_eq_zero fun j _ => by rw [indefInner_symm, hwj j, mul_zero, mul_zero]
          have hdiag : ∑ i : Fin m, c (some i) *
              (c none * indefInner n m w (x i) + ∑ j : Fin m, c (some j) * indefInner n m (x j) (x i)) =
              ∑ i : Fin m, (c (some i)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [indefInner_symm n m w (x i), hwj i, mul_zero, zero_add]
            simp [hx, sq]
          rw [hcross1, hdiag]
          ring
        rw [hcalc]
        exact add_nonneg (mul_nonneg (sq_nonneg _) hge)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hneg : indefInner n m (φ c) (φ c) < 0 := by
        have hsum0 : ∑ j : Fin m, φ c (Sum.inr j) * φ c (Sum.inr j) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hzN₀ j, zero_mul]
        unfold indefInner
        rw [hsum0, zero_sub, neg_lt_zero]
        have hex : ∃ i : Fin n, φ c (Sum.inl i) ≠ 0 := by
          by_contra hall
          push_neg at hall
          apply hz0
          funext p
          cases p with
          | inl i => exact hall i
          | inr j => exact hzN₀ j
        obtain ⟨i₀, hi₀⟩ := hex
        calc (0 : ℝ) < φ c (Sum.inl i₀) * φ c (Sum.inl i₀) := mul_self_pos.mpr hi₀
          _ ≤ ∑ i : Fin n, φ c (Sum.inl i) * φ c (Sum.inl i) :=
            Finset.single_le_sum (f := fun i => φ c (Sum.inl i) * φ c (Sum.inl i))
              (fun i _ => mul_self_nonneg _) (Finset.mem_univ i₀)
      linarith
    have hgs : ∀ k ≤ n, ∃ e : Fin k → Fin n ⊕ Fin m → ℝ,
        (∀ i, e i ∈ W) ∧ ∀ i j, indefInner n m (e i) (e j) = if i = j then -1 else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ k ih =>
        intro hk
        obtain ⟨e, heW, he_orth⟩ := ih (Nat.le_of_succ_le hk)
        let M : W →ₗ[ℝ] (Fin k → ℝ) :=
          { toFun := fun u i => indefInner n m (e i) u.1
            map_add' := fun u v => by funext i; exact indefInner_add_right n m (e i) u.1 v.1
            map_smul' := fun c u => by funext i; exact indefInner_smul_right n m c (e i) u.1 }
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker M) := by
          have hrn := LinearMap.finrank_range_add_finrank_ker M
          have hle : Module.finrank ℝ (LinearMap.range M) ≤ k := by
            have := Submodule.finrank_le (LinearMap.range M)
            simpa [Module.finrank_pi, Fintype.card_fin] using this
          rw [hW_dim] at hrn
          omega
        have hker_ne : LinearMap.ker M ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hker_pos
          exact lt_irrefl 0 hker_pos
        obtain ⟨u, hu_ker, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hu1_ne : (u : Fin n ⊕ Fin m → ℝ) ≠ 0 := fun h => hu0 (Subtype.ext h)
        have hc_pos : 0 < -indefInner n m u.1 u.1 := neg_pos.mpr (hW_neg u.1 u.2 hu1_ne)
        let v : Fin n ⊕ Fin m → ℝ := (Real.sqrt (-indefInner n m u.1 u.1))⁻¹ • u.1
        have hvW : v ∈ W := W.smul_mem _ u.2
        have hv_norm : indefInner n m v v = -1 := by
          simp only [v, indefInner_smul_left, indefInner_smul_right]
          have hsq : Real.sqrt (-indefInner n m u.1 u.1) ^ 2 = -indefInner n m u.1 u.1 :=
            Real.sq_sqrt hc_pos.le
          have hne : Real.sqrt (-indefInner n m u.1 u.1) ≠ 0 :=
            (Real.sqrt_pos.mpr hc_pos).ne'
          field_simp [hne]
          linarith
        have hv_orth : ∀ i : Fin k, indefInner n m (e i) v = 0 := by
          intro i
          simp only [v, indefInner_smul_right]
          have := congrFun (LinearMap.mem_ker.mp hu_ker) i
          simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
          rw [this, mul_zero]
        refine ⟨Fin.snoc e v, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa using hvW
          · intro j; simpa using heW j
        · intro i j
          refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
          · simp [hv_norm]
          · intro j'
            simp [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne',
              indefInner_symm, hv_orth]
          · intro i'
            simp [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last i').ne, hv_orth]
          · intro i' j'
            simp [Fin.snoc_castSucc, he_orth]
    obtain ⟨e, heW, he_orth⟩ := hgs n le_rfl
    let M : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
      Matrix.of fun r c => Sum.elim e x c r
    have hM : Mᵀ * sigMatrix n m * M = sigMatrix n m := by
      ext p q
      have hentry : (Mᵀ * sigMatrix n m * M) p q =
          indefInner n m (Sum.elim e x p) (Sum.elim e x q) := by
        rw [indefInner_eq_dotProduct, Matrix.mul_apply]
        simp only [sigMatrix, Matrix.mul_diagonal, Matrix.transpose_apply, M, Matrix.of_apply,
          Matrix.mulVec_diagonal, dotProduct]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hentry]
      cases p with
      | inl i₁ =>
        cases q with
        | inl i₂ =>
          by_cases h12 : i₁ = i₂ <;> simp [h12, he_orth, sigMatrix, Matrix.diagonal]
        | inr j =>
          have h0 : indefInner n m (x j) (e i₁) = 0 := congrFun (LinearMap.mem_ker.mp (heW i₁)) j
          simp [indefInner_symm, h0, sigMatrix, Matrix.diagonal]
      | inr j =>
        cases q with
        | inl i =>
          have h0 : indefInner n m (x j) (e i) = 0 := congrFun (LinearMap.mem_ker.mp (heW i)) j
          simp [h0, sigMatrix, Matrix.diagonal]
        | inr j' =>
          by_cases h12 : j = j' <;> simp [h12, hx, sigMatrix, Matrix.diagonal]
    refine ⟨⟨M, hM⟩, ?_⟩
    funext j
    ext r
    simp [frameAction, baseFrame, Matrix.mulVec_single, M]

/-! ### Section 3: Properness, Iwasawa positivity, and properties of `sphericalFn` -/

private lemma isCompact_of_entry_bound {n m : ℕ} (B : ℝ) :
    IsCompact { g : IndefiniteOrthogonal n m | ∀ p q, |g.1 p q| ≤ B } := by
  have hpi : IsCompact
      (Set.univ.pi fun (_ : Fin n ⊕ Fin m) =>
        Set.univ.pi fun (_ : Fin n ⊕ Fin m) => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hbox : IsCompact
      { A : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ | ∀ p q, |A p q| ≤ B } := by
    have heq : (Set.univ.pi fun (_ : Fin n ⊕ Fin m) =>
        Set.univ.pi fun (_ : Fin n ⊕ Fin m) => Set.Icc (-B) B) =
        { A : (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m) → ℝ | ∀ p q, |A p q| ≤ B } := by
      ext A
      simp only [Set.mem_univ_pi, Set.mem_Icc, Set.mem_ofPred_eq, abs_le]
    exact heq ▸ hpi
  have hclosed : IsClosed
      { A : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ |
        Aᵀ * sigMatrix n m * A = sigMatrix n m } :=
    isClosed_eq ((continuous_id.matrix_transpose.mul continuous_const).mul continuous_id)
      continuous_const
  have hcomp_mat : IsCompact
      ({ A : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ |
          Aᵀ * sigMatrix n m * A = sigMatrix n m } ∩
        { A : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ | ∀ p q, |A p q| ≤ B }) :=
    hbox.inter_left hclosed
  have hind : Topology.IsInducing
      (fun g : IndefiniteOrthogonal n m => g.1) :=
    Topology.IsInducing.subtypeVal
  rw [hind.isCompact_iff]
  convert hcomp_mat using 1
  ext A
  constructor
  · rintro ⟨⟨a, ha⟩, hb, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨⟨A, ha⟩, hb, rfl⟩

private lemma frameAction_proper {n m : ℕ} {K₀ : Set (Fin m → Fin n ⊕ Fin m → ℝ)}
    (hK₀ : IsCompact K₀) :
    IsCompact { g : IndefiniteOrthogonal n m | frameAction g⁻¹ (baseFrame n m) ∈ K₀ } := by
  have hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K₀, ∀ (j : Fin m) (p : Fin n ⊕ Fin m), |x j p| ≤ R := by
    obtain ⟨R, hR⟩ := hK₀.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun x hx j p => ?_⟩
    have h1 : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
    have h2 : |x j p| ≤ ‖x‖ := by
      calc |x j p| = ‖x j p‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x j‖ := norm_le_pi_norm (x j) p
        _ ≤ ‖x‖ := norm_le_pi_norm x j
    exact h2.trans (h1.trans (le_max_left _ _))
  obtain ⟨R, hR0, hR⟩ := hbdd
  let B : ℝ := Real.sqrt (1 + (m : ℝ) * (m : ℝ) * R ^ 2) + R
  have hsub : { g : IndefiniteOrthogonal n m | frameAction g⁻¹ (baseFrame n m) ∈ K₀ } ⊆
      { g : IndefiniteOrthogonal n m | ∀ p q, |g.1 p q| ≤ B } := by
    intro g hg p q
    set h := g⁻¹
    have hcol : ∀ (p' : Fin n ⊕ Fin m) (j : Fin m), |h.1 p' (Sum.inr j)| ≤ R := by
      intro p' j
      have := hR (frameAction h (baseFrame n m)) hg j p'
      simpa [frameAction, baseFrame, Matrix.mulVec_single] using this
    have hC : ∀ (r : Fin m) (i : Fin n), (h.1 (Sum.inr r) (Sum.inl i)) ^ 2 ≤ (m : ℝ) * R ^ 2 := by
      intro r i
      have hdiag : (h.1 * sigMatrix n m * h.1ᵀ) (Sum.inr r) (Sum.inr r) = 1 := by
        rw [indefOrth_mul_sig_transpose]; simp [sigMatrix, Matrix.diagonal]
      have hexp : (h.1 * sigMatrix n m * h.1ᵀ) (Sum.inr r) (Sum.inr r) =
          (∑ j : Fin m, (h.1 (Sum.inr r) (Sum.inr j)) ^ 2) -
          (∑ i' : Fin n, (h.1 (Sum.inr r) (Sum.inl i')) ^ 2) := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [sigMatrix, Matrix.mul_diagonal, Matrix.transpose_apply, Sum.elim_inl,
          Sum.elim_inr, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, ← sq]
        ring
      have hsum_le : ∑ i' : Fin n, (h.1 (Sum.inr r) (Sum.inl i')) ^ 2 ≤ (m : ℝ) * R ^ 2 := by
        have h1 : ∑ i' : Fin n, (h.1 (Sum.inr r) (Sum.inl i')) ^ 2 ≤
            ∑ j : Fin m, (h.1 (Sum.inr r) (Sum.inr j)) ^ 2 := by linarith
        have h2 : ∑ j : Fin m, (h.1 (Sum.inr r) (Sum.inr j)) ^ 2 ≤ ∑ _j : Fin m, R ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcol (Sum.inr r) j) 2
        simpa [Finset.sum_const, nsmul_eq_mul] using h1.trans h2
      calc (h.1 (Sum.inr r) (Sum.inl i)) ^ 2
          ≤ ∑ i' : Fin n, (h.1 (Sum.inr r) (Sum.inl i')) ^ 2 :=
            Finset.single_le_sum (f := fun i' => (h.1 (Sum.inr r) (Sum.inl i')) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ ≤ (m : ℝ) * R ^ 2 := hsum_le
    have hA : ∀ (k i : Fin n), (h.1 (Sum.inl k) (Sum.inl i)) ^ 2 ≤
        1 + (m : ℝ) * ((m : ℝ) * R ^ 2) := by
      intro k i
      have hdiag : (h.1ᵀ * sigMatrix n m * h.1) (Sum.inl i) (Sum.inl i) = -1 := by
        rw [h.2]; simp [sigMatrix, Matrix.diagonal]
      have hexp : (h.1ᵀ * sigMatrix n m * h.1) (Sum.inl i) (Sum.inl i) =
          (∑ r : Fin m, (h.1 (Sum.inr r) (Sum.inl i)) ^ 2) -
          (∑ k' : Fin n, (h.1 (Sum.inl k') (Sum.inl i)) ^ 2) := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [sigMatrix, Matrix.mul_diagonal, Matrix.transpose_apply, Sum.elim_inl,
          Sum.elim_inr, mul_neg, mul_one]
        have hl : ∑ x : Fin n, -(h.1 (Sum.inl x) (Sum.inl i) * h.1 (Sum.inl x) (Sum.inl i)) =
            -∑ x : Fin n, (h.1 (Sum.inl x) (Sum.inl i)) ^ 2 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        have hr : ∑ x : Fin m, h.1 (Sum.inr x) (Sum.inl i) * h.1 (Sum.inr x) (Sum.inl i) =
            ∑ x : Fin m, (h.1 (Sum.inr x) (Sum.inl i)) ^ 2 :=
          Finset.sum_congr rfl fun x _ => (sq _).symm
        simp only [neg_mul]
        rw [hl, hr]
        ring
      have hsum_r : ∑ r : Fin m, (h.1 (Sum.inr r) (Sum.inl i)) ^ 2 ≤
          (m : ℝ) * ((m : ℝ) * R ^ 2) := by
        calc ∑ r : Fin m, (h.1 (Sum.inr r) (Sum.inl i)) ^ 2
            ≤ ∑ _r : Fin m, (m : ℝ) * R ^ 2 := Finset.sum_le_sum fun r _ => hC r i
          _ = (m : ℝ) * ((m : ℝ) * R ^ 2) := by simp
      calc (h.1 (Sum.inl k) (Sum.inl i)) ^ 2
          ≤ ∑ k' : Fin n, (h.1 (Sum.inl k') (Sum.inl i)) ^ 2 :=
            Finset.single_le_sum (f := fun k' => (h.1 (Sum.inl k') (Sum.inl i)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        _ = 1 + ∑ r : Fin m, (h.1 (Sum.inr r) (Sum.inl i)) ^ 2 := by linarith
        _ ≤ 1 + (m : ℝ) * ((m : ℝ) * R ^ 2) := by linarith
    have hgh : |g.1 p q| = |h.1 q p| := by
      have hg_eq : g = h⁻¹ := (inv_inv g).symm
      have hval : g.1 p q = (sigMatrix n m * h.1ᵀ * sigMatrix n m) p q := by
        rw [hg_eq]; rfl
      rw [hval]
      simp only [sigMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
      cases p <;> cases q <;> simp
    rw [hgh]
    cases q with
    | inl k =>
      cases p with
      | inl i =>
        have h1 : |h.1 (Sum.inl k) (Sum.inl i)| ≤ Real.sqrt (1 + (m : ℝ) * (m : ℝ) * R ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith [hA k i])
        dsimp only [B]; linarith [hR0]
      | inr j =>
        have h1 := hcol (Sum.inl k) j
        have h2 : 0 ≤ Real.sqrt (1 + (m : ℝ) * (m : ℝ) * R ^ 2) := Real.sqrt_nonneg _
        dsimp only [B]; linarith
    | inr r =>
      cases p with
      | inl i =>
        have h1 : |h.1 (Sum.inr r) (Sum.inl i)| ≤ Real.sqrt (1 + (m : ℝ) * (m : ℝ) * R ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          have hle : (m : ℝ) * R ^ 2 ≤ 1 + (m : ℝ) * (m : ℝ) * R ^ 2 := by
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp
            · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
              have hm2 : (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by nlinarith
              have hm3 : (m : ℝ) * R ^ 2 ≤ (m : ℝ) * (m : ℝ) * R ^ 2 :=
                mul_le_mul_of_nonneg_right hm2 (sq_nonneg R)
              linarith
          exact Real.sqrt_le_sqrt ((hC r i).trans hle)
        dsimp only [B]; linarith [hR0]
      | inr j =>
        have h1 := hcol (Sum.inr r) j
        have h2 : 0 ≤ Real.sqrt (1 + (m : ℝ) * (m : ℝ) * R ^ 2) := Real.sqrt_nonneg _
        dsimp only [B]; linarith
  have hcont : Continuous (fun g : IndefiniteOrthogonal n m => frameAction g⁻¹ (baseFrame n m)) := by
    refine continuous_pi fun j => continuous_pi fun p => ?_
    simp only [frameAction, baseFrame, Matrix.mulVec_single_one, Matrix.col_apply]
    exact continuous_matrix_entry (continuous_indef_val.comp continuous_inv) p (Sum.inr j)
  have hclosed : IsClosed { g : IndefiniteOrthogonal n m | frameAction g⁻¹ (baseFrame n m) ∈ K₀ } :=
    hK₀.isClosed.preimage hcont
  exact (isCompact_of_entry_bound B).of_isClosed_subset hclosed hsub

private lemma indefInner_isotropicVec {n m : ℕ} (hnm : m ≤ n) (i j : Fin m) :
    indefInner n m (isotropicVec hnm i) (isotropicVec hnm j) = 0 := by
  unfold indefInner isotropicVec
  have h1 : ∑ r : Fin m,
      ((Pi.single (Sum.inl (Fin.castLE hnm i)) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) (Sum.inr r) +
        (Pi.single (Sum.inr i) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) (Sum.inr r)) *
      ((Pi.single (Sum.inl (Fin.castLE hnm j)) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) (Sum.inr r) +
        (Pi.single (Sum.inr j) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) (Sum.inr r)) =
      if i = j then 1 else 0 := by
    simp [Pi.single_apply, eq_comm]
  have h2 : ∑ r : Fin n,
      ((Pi.single (Sum.inl (Fin.castLE hnm i)) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) (Sum.inl r) +
        (Pi.single (Sum.inr i) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) (Sum.inl r)) *
      ((Pi.single (Sum.inl (Fin.castLE hnm j)) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) (Sum.inl r) +
        (Pi.single (Sum.inr j) (1 : ℝ) : Fin n ⊕ Fin m → ℝ) (Sum.inl r)) =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp [Pi.single_apply]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
      by_cases hri : r = Fin.castLE hnm i
      · subst hri
        have hne : Fin.castLE hnm i ≠ Fin.castLE hnm j := fun h =>
          hij (Fin.ext (by simpa [Fin.ext_iff] using h))
        simp [hne]
      · simp [hri]
  simp only [Pi.add_apply]
  rw [h1, h2, sub_self]

private lemma iwasawaMinor_pos {n m : ℕ} (hnm : m ≤ n) (g : IndefiniteOrthogonal n m)
    (k : ℕ) (hk : k ≤ m) :
    0 < iwasawaMinor hnm g k hk := by
  unfold iwasawaMinor
  let A : Matrix (Fin m) (Fin k) ℝ := (iwasawaMat hnm g).submatrix id (Fin.castLE hk)
  have hsub_eq : ((iwasawaMat hnm g)ᵀ * iwasawaMat hnm g).submatrix
      (Fin.castLE hk) (Fin.castLE hk) = Aᵀ * A := by
    ext i j
    simp [A, Matrix.mul_apply]
  rw [hsub_eq]
  have hpd : (Aᵀ * A).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · intro c hc
      simp only [star_trivial]
      have hdot : c ⬝ᵥ (Aᵀ * A).mulVec c = ∑ r : Fin m, (A.mulVec c r) ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [hdot]
      by_contra hle
      push_neg at hle
      have hzero : ∀ r : Fin m, A.mulVec c r = 0 := by
        intro r
        have hsq : (A.mulVec c r) ^ 2 ≤ 0 :=
          (Finset.single_le_sum (f := fun r' => (A.mulVec c r') ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ r)).trans hle
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      let w : Fin n ⊕ Fin m → ℝ := ∑ j : Fin k, c j • isotropicVec hnm (Fin.castLE hk j)
      have hgw_inr : ∀ r : Fin m, (g.1.mulVec w) (Sum.inr r) = 0 := by
        intro r
        have h1 : (g.1.mulVec w) (Sum.inr r) = A.mulVec c r := by
          simp only [w, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            A, iwasawaMat, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring
        rw [h1, hzero r]
      have hww : indefInner n m w w = 0 := by
        simp only [w, indefInner_sum_left, indefInner_sum_right, indefInner_smul_left,
          indefInner_smul_right, indefInner_isotropicVec, mul_zero, Finset.sum_const_zero]
      have hgww : indefInner n m (g.1.mulVec w) (g.1.mulVec w) = 0 := by
        rw [indefInner_mulVec, hww]
      have hgw_inl : ∀ i : Fin n, (g.1.mulVec w) (Sum.inl i) = 0 := by
        intro i
        have hsum : ∑ i' : Fin n, (g.1.mulVec w) (Sum.inl i') * (g.1.mulVec w) (Sum.inl i') = 0 := by
          unfold indefInner at hgww
          have hrinr : ∑ r : Fin m, (g.1.mulVec w) (Sum.inr r) * (g.1.mulVec w) (Sum.inr r) = 0 :=
            Finset.sum_eq_zero fun r _ => by rw [hgw_inr r, zero_mul]
          linarith
        have hle0 : (g.1.mulVec w) (Sum.inl i) * (g.1.mulVec w) (Sum.inl i) ≤ 0 := by
          rw [← hsum]
          exact Finset.single_le_sum
            (f := fun i' => (g.1.mulVec w) (Sum.inl i') * (g.1.mulVec w) (Sum.inl i'))
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
        exact mul_self_eq_zero.mp (le_antisymm hle0 (mul_self_nonneg _))
      have hgw0 : g.1.mulVec w = 0 := by
        funext p
        cases p with
        | inl i => exact hgw_inl i
        | inr r => exact hgw_inr r
      have hw0 : w = 0 := by
        calc w = (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).mulVec w :=
              (Matrix.one_mulVec w).symm
          _ = (g⁻¹ * g).1.mulVec w := by rw [inv_mul_cancel, indef_one_val]
          _ = g⁻¹.1.mulVec (g.1.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hgw0, Matrix.mulVec_zero]
      apply hc
      funext j
      have hval := congrFun hw0 (Sum.inr (Fin.castLE hk j))
      have hsum : (w (Sum.inr (Fin.castLE hk j))) = c j := by
        simp only [w, isotropicVec, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, Pi.single_apply,
          smul_eq_mul, reduceCtorEq, ↓reduceIte, zero_add, Sum.inr.injEq]
        have hinj : ∀ x : Fin k, (Fin.castLE hk j = Fin.castLE hk x) ↔ x = j := by
          intro x; simp [Fin.ext_iff, eq_comm]
        simp_rw [hinj]
        simp
      rw [← hsum]
      exact hval
  exact hpd.det_pos

private lemma iwasawaMat_left_K {n m : ℕ} (hnm : m ≤ n) (k : MaxCompact n m)
    (g : IndefiniteOrthogonal n m) :
    iwasawaMat hnm (maxCompactEmb n m k * g) = k.2.1 * iwasawaMat hnm g := by
  ext r j
  simp only [iwasawaMat, Matrix.of_apply, Matrix.mul_apply, indef_mul_val, maxCompactEmb_val]
  rw [← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type]

private lemma iwasawaH_left_K {n m : ℕ} (hnm : m ≤ n) (k : MaxCompact n m)
    (g : IndefiniteOrthogonal n m) (j : Fin m) :
    iwasawaH hnm (maxCompactEmb n m k * g) j = iwasawaH hnm g j := by
  have hgram : (iwasawaMat hnm (maxCompactEmb n m k * g))ᵀ *
      iwasawaMat hnm (maxCompactEmb n m k * g) =
      (iwasawaMat hnm g)ᵀ * iwasawaMat hnm g := by
    rw [iwasawaMat_left_K, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (k.2.1)ᵀ, k.2.2, Matrix.one_mul]
  simp only [iwasawaH, iwasawaMinor, hgram]

private lemma iwasawaH_one {n m : ℕ} (hnm : m ≤ n) (j : Fin m) :
    iwasawaH hnm (1 : IndefiniteOrthogonal n m) j = 0 := by
  have hM : iwasawaMat hnm (1 : IndefiniteOrthogonal n m) = 1 := by
    ext r c
    change ((1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).mulVec (isotropicVec hnm c)) (Sum.inr r) = _
    rw [Matrix.one_mulVec]
    simp [isotropicVec, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hmin : ∀ (k : ℕ) (hk : k ≤ m), iwasawaMinor hnm (1 : IndefiniteOrthogonal n m) k hk = 1 := by
    intro k hk
    unfold iwasawaMinor
    rw [hM, Matrix.transpose_one, Matrix.one_mul]
    have hsub : (1 : Matrix (Fin m) (Fin m) ℝ).submatrix (Fin.castLE hk) (Fin.castLE hk) = 1 := by
      ext a b
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hsub, Matrix.det_one]
  simp [iwasawaH, hmin]

private lemma iwasawaH_continuous {n m : ℕ} (hnm : m ≤ n) (j : Fin m) :
    Continuous (fun g : IndefiniteOrthogonal n m => iwasawaH hnm g j) := by
  have hMcont : Continuous (fun g : IndefiniteOrthogonal n m => iwasawaMat hnm g) := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    simp only [iwasawaMat, Matrix.of_apply, Matrix.mulVec, dotProduct]
    refine continuous_finset_sum _ fun p _ => ?_
    exact (continuous_matrix_entry continuous_indef_val (Sum.inr r) p).mul continuous_const
  have hminor : ∀ (k : ℕ) (hk : k ≤ m),
      Continuous (fun g : IndefiniteOrthogonal n m => iwasawaMinor hnm g k hk) := by
    intro k hk
    unfold iwasawaMinor
    have hprod : Continuous (fun g : IndefiniteOrthogonal n m =>
        (iwasawaMat hnm g)ᵀ * iwasawaMat hnm g) :=
      hMcont.matrix_transpose.mul hMcont
    have hsub : Continuous (fun g : IndefiniteOrthogonal n m =>
        ((iwasawaMat hnm g)ᵀ * iwasawaMat hnm g).submatrix (Fin.castLE hk) (Fin.castLE hk)) :=
      continuous_pi fun a => continuous_pi fun b =>
        continuous_matrix_entry hprod (Fin.castLE hk a) (Fin.castLE hk b)
    exact hsub.matrix_det
  unfold iwasawaH
  refine continuous_const.mul (Continuous.log ?_ ?_)
  · exact (hminor (j.1 + 1) j.2).div (hminor j.1 (Nat.le_of_lt j.2))
      (fun g => (iwasawaMinor_pos hnm g j.1 (Nat.le_of_lt j.2)).ne')
  · intro g
    exact (div_pos (iwasawaMinor_pos hnm g (j.1 + 1) j.2)
      (iwasawaMinor_pos hnm g j.1 (Nat.le_of_lt j.2))).ne'

private lemma haarMaxCompact_isProbability (n m : ℕ) :
    IsProbabilityMeasure (haarMaxCompact n m) :=
  ⟨Measure.haarMeasure_self⟩

private lemma maxCompactEmb_continuous (n m : ℕ) :
    Continuous (maxCompactEmb n m) := by
  have hind : Topology.IsInducing (fun g : IndefiniteOrthogonal n m => g.1) :=
    Topology.IsInducing.subtypeVal
  rw [hind.continuous_iff]
  change Continuous (fun k : MaxCompact n m => Matrix.fromBlocks k.1.1 0 0 k.2.1)
  refine continuous_pi fun p => continuous_pi fun q => ?_
  cases p with
  | inl i =>
    cases q with
    | inl i' => exact continuous_matrix_entry (continuous_orth_val.comp continuous_fst) i i'
    | inr j => exact continuous_const
  | inr j =>
    cases q with
    | inl i => exact continuous_const
    | inr j' => exact continuous_matrix_entry (continuous_orth_val.comp continuous_snd) j j'

private lemma sphericalFn_left_K {n m : ℕ} (hnm : m ≤ n) (lam : Fin m → ℂ)
    (k : MaxCompact n m) (g : IndefiniteOrthogonal n m) :
    sphericalFn hnm lam (maxCompactEmb n m k * g) = sphericalFn hnm lam g := by
  unfold sphericalFn
  refine integral_congr_ae (Filter.Eventually.of_forall fun k' => ?_)
  apply congrArg Complex.exp
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg (fun r : ℝ => (-lam j - (rhoVec n m j : ℂ)) * (r : ℂ))
  have hassoc : maxCompactEmb n m k * g * maxCompactEmb n m k' =
      maxCompactEmb n m k * (g * maxCompactEmb n m k') := mul_assoc _ _ _
  rw [hassoc, iwasawaH_left_K]

private lemma sphericalFn_one {n m : ℕ} (hnm : m ≤ n) (lam : Fin m → ℂ) :
    sphericalFn hnm lam 1 = 1 := by
  haveI : IsProbabilityMeasure (haarMaxCompact n m) := haarMaxCompact_isProbability n m
  unfold sphericalFn
  have h0 : ∀ (k : MaxCompact n m) (j : Fin m), iwasawaH hnm (maxCompactEmb n m k) j = 0 := by
    intro k j
    rw [← mul_one (maxCompactEmb n m k), iwasawaH_left_K, iwasawaH_one]
  simp [h0]

private lemma sphericalFn_continuous {n m : ℕ} (hnm : m ≤ n) :
    Continuous (fun p : (Fin m → ℂ) × IndefiniteOrthogonal n m => sphericalFn hnm p.1 p.2) := by
  haveI : IsProbabilityMeasure (haarMaxCompact n m) := haarMaxCompact_isProbability n m
  let F : ((Fin m → ℂ) × IndefiniteOrthogonal n m) → MaxCompact n m → ℂ :=
    fun p k => Complex.exp (∑ j : Fin m,
      (-p.1 j - (rhoVec n m j : ℂ)) * (iwasawaH hnm (p.2 * maxCompactEmb n m k) j : ℂ))
  have hF_cont : Continuous (fun q : ((Fin m → ℂ) × IndefiniteOrthogonal n m) × MaxCompact n m =>
      F q.1 q.2) := by
    refine Complex.continuous_exp.comp ?_
    refine continuous_finset_sum _ fun j _ => ?_
    have h1 : Continuous (fun q : ((Fin m → ℂ) × IndefiniteOrthogonal n m) × MaxCompact n m =>
        -q.1.1 j - (rhoVec n m j : ℂ)) :=
      ((continuous_apply j).comp (continuous_fst.comp continuous_fst)).neg.sub continuous_const
    have h2 : Continuous (fun q : ((Fin m → ℂ) × IndefiniteOrthogonal n m) × MaxCompact n m =>
        (iwasawaH hnm (q.1.2 * maxCompactEmb n m q.2) j : ℂ)) :=
      Complex.continuous_ofReal.comp <| (iwasawaH_continuous hnm j).comp <|
        (continuous_snd.comp continuous_fst).mul ((maxCompactEmb_continuous n m).comp continuous_snd)
    exact h1.mul h2
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨N, hN_comp, hN_nhds⟩ := exists_compact_mem_nhds p₀
  have hprod_comp : IsCompact (N ×ˢ (Set.univ : Set (MaxCompact n m))) :=
    hN_comp.prod isCompact_univ
  obtain ⟨C, hC⟩ := hprod_comp.exists_bound_of_continuousOn
    (hF_cont.continuousOn.mono (Set.subset_univ _))
  have hcontOn : ContinuousOn (fun p => ∫ k, F p k ∂haarMaxCompact n m) N := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => max C 0) ?_ ?_ ?_ ?_
    · intro p _
      exact (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro p hp
      exact Filter.Eventually.of_forall fun k =>
        (hC (p, k) ⟨hp, Set.mem_univ k⟩).trans (le_max_left _ _)
    · exact integrable_const (max C 0)
    · exact Filter.Eventually.of_forall fun k =>
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact hcontOn.continuousAt hN_nhds

/-! ### Section 4: Proof of Part 1 (Affirmative for `O(n, m)`, `H = O(n) ⊆ K`) -/

private lemma part1 (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) :
    frameOrbit n m =
      { x : Fin m → Fin n ⊕ Fin m → ℝ |
        ∀ i j : Fin m, indefInner n m (x i) (x j) = if i = j then 1 else 0 } ∧
    frameStab n m =
      Set.range (fun A : OrthogonalMat n => maxCompactEmb n m (A, 1)) ∧
    ∀ (μ : Measure (IndefiniteOrthogonal n m)) [Measure.IsHaarMeasure μ]
      (C : Set (Fin m → ℂ)), IsCompact C →
      ∃ S : (Fin m → Fin n ⊕ Fin m → ℝ) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) S ∧ HasCompactSupport S ∧
        ∀ lam ∈ C,
          Integrable (fun g : IndefiniteOrthogonal n m =>
            (S (frameAction g⁻¹ (baseFrame n m)) : ℂ) *
              sphericalFn (Nat.le_of_lt hmn) lam g) μ ∧
          (∫ g : IndefiniteOrthogonal n m,
            (S (frameAction g⁻¹ (baseFrame n m)) : ℂ) *
              sphericalFn (Nat.le_of_lt hmn) lam g ∂μ) ≠ 0 := by
  refine ⟨frameOrbit_eq n m, frameStab_eq n m, ?_⟩
  intro μ _ C hC
  have hnm : m ≤ n := Nat.le_of_lt hmn
  let W : Set (IndefiniteOrthogonal n m) :=
    { g | ∀ lam ∈ C, (1 / 2 : ℝ) < (sphericalFn hnm lam g).re }
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro g₀ hg₀
    have hre_cont : Continuous (fun p : (Fin m → ℂ) × IndefiniteOrthogonal n m =>
        (sphericalFn hnm p.1 p.2).re) :=
      Complex.continuous_re.comp (sphericalFn_continuous hnm)
    have hopen : IsOpen { p : (Fin m → ℂ) × IndefiniteOrthogonal n m |
        (1 / 2 : ℝ) < (sphericalFn hnm p.1 p.2).re } :=
      isOpen_lt continuous_const hre_cont
    have hsub : C ×ˢ ({g₀} : Set (IndefiniteOrthogonal n m)) ⊆
        { p : (Fin m → ℂ) × IndefiniteOrthogonal n m |
          (1 / 2 : ℝ) < (sphericalFn hnm p.1 p.2).re } := by
      rintro ⟨lam, g⟩ ⟨hlam, rfl⟩
      exact hg₀ lam hlam
    obtain ⟨U, V, _, hV_open, hCU, hg₀V, hUV⟩ :=
      generalized_tube_lemma hC isCompact_singleton hopen hsub
    refine Filter.mem_of_superset (hV_open.mem_nhds (hg₀V rfl)) ?_
    intro g hg lam hlam
    exact hUV (Set.mk_mem_prod (hCU hlam) hg)
  have hStab_sub_W : frameStab n m ⊆ W := by
    intro g hg lam _
    rw [frameStab_eq] at hg
    obtain ⟨A, rfl⟩ := hg
    dsimp only
    rw [← mul_one (maxCompactEmb n m (A, 1)), sphericalFn_left_K, sphericalFn_one]
    norm_num
  let q : IndefiniteOrthogonal n m → (Fin m → Fin n ⊕ Fin m → ℝ) :=
    fun g => frameAction g⁻¹ (baseFrame n m)
  have hq_cont : Continuous q := by
    refine continuous_pi fun j => continuous_pi fun p => ?_
    simp only [q, frameAction, baseFrame, Matrix.mulVec_single_one, Matrix.col_apply]
    exact continuous_matrix_entry (continuous_indef_val.comp continuous_inv) p (Sum.inr j)
  have hK₁ : IsCompact { g : IndefiniteOrthogonal n m | q g ∈ Metric.closedBall (baseFrame n m) 1 } :=
    frameAction_proper (isCompact_closedBall (baseFrame n m) 1)
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ g : IndefiniteOrthogonal n m,
      q g ∈ Metric.closedBall (baseFrame n m) ε → g ∈ W := by
    let D := { g : IndefiniteOrthogonal n m | q g ∈ Metric.closedBall (baseFrame n m) 1 } \ W
    by_cases hD : D.Nonempty
    · have hD_comp : IsCompact D := hK₁.diff hW_open
      obtain ⟨g₀, hg₀D, hg₀_min⟩ := hD_comp.exists_isMinOn hD
        (hq_cont.dist continuous_const).continuousOn
      have hm₀_pos : 0 < dist (q g₀) (baseFrame n m) := by
        rw [dist_pos]
        intro hq0
        dsimp only [q] at hq0
        have hg₀_stab : g₀ ∈ frameStab n m := by
          change frameAction g₀ (baseFrame n m) = baseFrame n m
          calc frameAction g₀ (baseFrame n m)
              = frameAction g₀ (frameAction g₀⁻¹ (baseFrame n m)) := by rw [hq0]
            _ = frameAction (g₀ * g₀⁻¹) (baseFrame n m) := (frameAction_mul g₀ g₀⁻¹ _).symm
            _ = baseFrame n m := by rw [mul_inv_cancel, frameAction_one]
        exact hg₀D.2 (hStab_sub_W hg₀_stab)
      refine ⟨min 1 (dist (q g₀) (baseFrame n m) / 2), lt_min zero_lt_one (half_pos hm₀_pos), ?_⟩
      intro g hg
      rw [Metric.mem_closedBall] at hg
      have hgK₁ : q g ∈ Metric.closedBall (baseFrame n m) 1 :=
        hg.trans (min_le_left _ _)
      by_contra hgW
      have hmin : dist (q g₀) (baseFrame n m) ≤ dist (q g) (baseFrame n m) :=
        hg₀_min ⟨hgK₁, hgW⟩
      have hlt : dist (q g) (baseFrame n m) < dist (q g₀) (baseFrame n m) :=
        lt_of_le_of_lt (hg.trans (min_le_right _ _)) (half_lt_self hm₀_pos)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hD
      refine ⟨1, zero_lt_one, fun g hg => ?_⟩
      by_contra hgW
      have : g ∈ D := ⟨hg, hgW⟩
      rw [hD] at this
      exact this
  obtain ⟨ε, hε_pos, hεW⟩ := hε
  let b : ContDiffBump (baseFrame n m) := ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, ?_⟩
  let F : IndefiniteOrthogonal n m → ℝ := fun g => b (q g)
  have hF_cont : Continuous F := b.continuous.comp hq_cont
  have hF_nonneg : ∀ g, 0 ≤ F g := fun g => b.nonneg
  have hF_supp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      (frameAction_proper (isCompact_closedBall (baseFrame n m) ε)) ?_
    intro g hg
    have hmem : q g ∈ Metric.ball (baseFrame n m) ε := by
      have : q g ∈ Function.support b := hg
      rwa [b.support_eq] at this
    exact Metric.ball_subset_closedBall hmem
  have hF_int : Integrable F μ := hF_cont.integrable_of_hasCompactSupport hF_supp
  have hF_pos : 0 < ∫ g, F g ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hF_nonneg hF_int]
    have hopen_supp : IsOpen (Function.support F) :=
      isOpen_ne_fun hF_cont continuous_const
    have h1_mem : (1 : IndefiniteOrthogonal n m) ∈ Function.support F := by
      simp only [Function.mem_support, F, q, inv_one, frameAction_one]
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hε_pos).le)]
      exact one_ne_zero
    exact hopen_supp.measure_pos μ ⟨1, h1_mem⟩
  intro lam hlam
  have hprod_cont : Continuous (fun g : IndefiniteOrthogonal n m =>
      (F g : ℂ) * sphericalFn hnm lam g) :=
    (Complex.continuous_ofReal.comp hF_cont).mul
      ((sphericalFn_continuous hnm).comp (continuous_const.prodMk continuous_id))
  have hprod_supp : HasCompactSupport (fun g : IndefiniteOrthogonal n m =>
      (F g : ℂ) * sphericalFn hnm lam g) := by
    refine HasCompactSupport.of_support_subset_isCompact hF_supp.isCompact ?_
    intro g hg
    apply subset_tsupport F
    intro hFg
    apply hg
    simp [hFg]
  have hprod_int : Integrable (fun g : IndefiniteOrthogonal n m =>
      (F g : ℂ) * sphericalFn hnm lam g) μ :=
    hprod_cont.integrable_of_hasCompactSupport hprod_supp
  refine ⟨hprod_int, ?_⟩
  have hre_eq : (∫ g, (F g : ℂ) * sphericalFn hnm lam g ∂μ).re =
      ∫ g, F g * (sphericalFn hnm lam g).re ∂μ := by
    have := Complex.reCLM.integral_comp_comm hprod_int
    simpa [Complex.reCLM_apply] using this.symm
  have hre_ge : (1 / 2 : ℝ) * (∫ g, F g ∂μ) ≤
      ∫ g, F g * (sphericalFn hnm lam g).re ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    have hre_int : Integrable (fun g => F g * (sphericalFn hnm lam g).re) μ := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.integrable_comp hprod_int
    refine MeasureTheory.integral_mono (hF_int.const_mul _) hre_int ?_
    intro g
    by_cases hFg : F g = 0
    · simp [hFg]
    · have hqmem : q g ∈ Metric.closedBall (baseFrame n m) ε := by
        have hmem : q g ∈ Function.support b := hFg
        rw [b.support_eq] at hmem
        exact Metric.ball_subset_closedBall hmem
      have hgt := hεW g hqmem lam hlam
      have hposF : 0 < F g := lt_of_le_of_ne (hF_nonneg g) (Ne.symm hFg)
      nlinarith
  have hre_pos : 0 < (∫ g, (F g : ℂ) * sphericalFn hnm lam g ∂μ).re := by
    rw [hre_eq]
    linarith
  intro hzero
  rw [hzero, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-! ### Section 5: Archimedes hat-box theorem on `O(3)` -/

private noncomputable def haarOrthogonal (k : ℕ) : Measure (OrthogonalMat k) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

private lemma haarOrthogonal_isProbability (k : ℕ) :
    IsProbabilityMeasure (haarOrthogonal k) :=
  ⟨Measure.haarMeasure_self⟩

private lemma haarOrthogonal_isHaar (k : ℕ) :
    Measure.IsHaarMeasure (haarOrthogonal k) :=
  Measure.isHaarMeasure_haarMeasure _

private lemma haarOrthogonal_isMulRightInvariant (k : ℕ) :
    (haarOrthogonal k).IsMulRightInvariant := by
  haveI := haarOrthogonal_isHaar k
  haveI := haarOrthogonal_isProbability k
  refine ⟨fun g => ?_⟩
  let ν : Measure (OrthogonalMat k) := Measure.map (fun x => x * g) (haarOrthogonal k)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ]
    simp
  have hν_left : ν.IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    rw [Measure.map_map (continuous_const_mul a).measurable (continuous_mul_const g).measurable]
    have hcomp : ((fun x : OrthogonalMat k => a * x) ∘ fun x => x * g) =
        ((fun x : OrthogonalMat k => x * g) ∘ fun x => a * x) := by
      funext x; simp [mul_assoc]
    rw [hcomp, ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul a).measurable,
      MeasureTheory.map_mul_left_eq_self]
  let K₀ : TopologicalSpace.PositiveCompacts (OrthogonalMat k) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have huniq := Measure.haarMeasure_unique ν K₀
  have huniv : ν K₀ = 1 := by simp [K₀]
  rw [huniv, one_smul] at huniq
  exact huniq

private lemma haarOrthogonal_isInvInvariant (k : ℕ) :
    (haarOrthogonal k).IsInvInvariant := by
  haveI := haarOrthogonal_isHaar k
  haveI := haarOrthogonal_isProbability k
  haveI := haarOrthogonal_isMulRightInvariant k
  refine ⟨?_⟩
  let ν : Measure (OrthogonalMat k) := Measure.map Inv.inv (haarOrthogonal k)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.map_apply continuous_inv.measurable MeasurableSet.univ]
    simp
  have hν_left : ν.IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    rw [Measure.map_map (continuous_const_mul a).measurable continuous_inv.measurable]
    have hcomp : ((fun x : OrthogonalMat k => a * x) ∘ Inv.inv) =
        (Inv.inv ∘ fun x : OrthogonalMat k => x * a⁻¹) := by
      funext x; simp [_root_.mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_mul_const a⁻¹).measurable,
      MeasureTheory.map_mul_right_eq_self]
  let K₀ : TopologicalSpace.PositiveCompacts (OrthogonalMat k) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have huniq := Measure.haarMeasure_unique ν K₀
  have huniv : ν K₀ = 1 := by simp [K₀]
  rw [huniv, one_smul] at huniq
  exact huniq

private lemma exists_orthogonal3_mulVec_eq (u : Fin 3 → ℝ) (hu : ∑ i : Fin 3, (u i) ^ 2 = 1) :
    ∃ Q : OrthogonalMat 3, Q.1.mulVec (Pi.single 0 1) = u := by
  let e₀ : Fin 3 → ℝ := Pi.single 0 1
  by_cases heq : u = e₀
  · refine ⟨1, ?_⟩
    rw [heq]
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec e₀ = e₀
    rw [Matrix.one_mulVec]
  · let w : Fin 3 → ℝ := u - e₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heq
    have hw_sq_pos : 0 < ∑ i : Fin 3, (w i) ^ 2 := by
      have hex : ∃ i : Fin 3, w i ≠ 0 := by
        by_contra h
        push_neg at h
        exact hw_ne (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      calc (0 : ℝ) < (w i₀) ^ 2 := sq_pos_of_ne_zero hi₀
        _ ≤ ∑ i : Fin 3, (w i) ^ 2 :=
          Finset.single_le_sum (f := fun i => (w i) ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ i₀)
    let S : ℝ := ∑ i : Fin 3, (w i) ^ 2
    have hS_ne : S ≠ 0 := hw_sq_pos.ne'
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j => (if i = j then 1 else 0) - (2 / S) * w i * w j
    have hQ_orth : Qᵀ * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hcalc : ∑ r : Fin 3, Qᵀ i r * Q r j =
          (if i = j then 1 else 0) - (4 / S) * w i * w j +
            (4 / S ^ 2) * w i * w j * ∑ r : Fin 3, (w r) ^ 2 := by
        have hterm : ∀ r : Fin 3, Qᵀ i r * Q r j =
            (if r = i then (if r = j then (1 : ℝ) else 0) else 0) -
            (2 / S) * w i * (if r = j then w r else 0) -
            (2 / S) * (if r = i then w r else 0) * w j +
            (4 / S ^ 2) * w i * w j * (w r) ^ 2 := by
          intro r
          simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
          split_ifs <;> ring
        simp_rw [hterm]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hcalc]
      change (if i = j then 1 else 0) - (4 / S) * w i * w j +
        (4 / S ^ 2) * w i * w j * S = if i = j then 1 else 0
      field_simp [hS_ne]
      ring
    refine ⟨⟨Q, hQ_orth⟩, ?_⟩
    have hS_val : S = 2 * (1 - u 0) := by
      have : S = (u 0 - 1) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
        simp [S, w, e₀, Fin.sum_univ_three]
      have hu3 : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
        simpa [Fin.sum_univ_three] using hu
      linarith
    funext i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Q, Matrix.of_apply]
    have hw0 : w 0 = u 0 - 1 := by simp [w, e₀]
    have hne : 1 - u 0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hS_val
      exact hS_ne hS_val
    fin_cases i
    · change (if (0 : Fin 3) = 0 then (1 : ℝ) else 0) - 2 / S * w 0 * w 0 = u 0
      rw [if_pos rfl, hw0, hS_val]
      field_simp [hne]
      ring
    · have hwi : w 1 = u 1 := by simp [w, e₀]
      change (if (1 : Fin 3) = 0 then (1 : ℝ) else 0) - 2 / S * w 1 * w 0 = u 1
      rw [if_neg (by decide : (1 : Fin 3) ≠ 0), hw0, hwi, hS_val]
      field_simp [hne]
      ring
    · have hwi : w 2 = u 2 := by simp [w, e₀]
      change (if (2 : Fin 3) = 0 then (1 : ℝ) else 0) - 2 / S * w 2 * w 0 = u 2
      rw [if_neg (by decide : (2 : Fin 3) ≠ 0), hw0, hwi, hS_val]
      field_simp [hne]
      ring

private lemma orthogonal3_integral_indep (u v : Fin 3 → ℝ)
    (hu : ∑ i : Fin 3, (u i) ^ 2 = 1) (hv : ∑ i : Fin 3, (v i) ^ 2 = 1)
    (ψ : ℝ → ℂ) :
    (∫ R : OrthogonalMat 3, ψ ((R.1.mulVec u) 0) ∂haarOrthogonal 3) =
      ∫ R : OrthogonalMat 3, ψ ((R.1.mulVec v) 0) ∂haarOrthogonal 3 := by
  haveI := haarOrthogonal_isMulRightInvariant 3
  obtain ⟨Qu, hQu⟩ := exists_orthogonal3_mulVec_eq u hu
  obtain ⟨Qv, hQv⟩ := exists_orthogonal3_mulVec_eq v hv
  have hQ : ∀ Q : OrthogonalMat 3,
      (∫ R : OrthogonalMat 3, ψ ((R.1.mulVec (Q.1.mulVec (Pi.single 0 1))) 0) ∂haarOrthogonal 3) =
        ∫ R : OrthogonalMat 3, ψ ((R.1.mulVec (Pi.single 0 1)) 0) ∂haarOrthogonal 3 := by
    intro Q
    have hmul : ∀ R : OrthogonalMat 3,
        R.1.mulVec (Q.1.mulVec (Pi.single 0 1)) = (R * Q).1.mulVec (Pi.single 0 1) :=
      fun R => Matrix.mulVec_mulVec _ _ _
    simp_rw [hmul]
    exact MeasureTheory.integral_mul_right_eq_self
      (fun R : OrthogonalMat 3 => ψ ((R.1.mulVec (Pi.single 0 1)) 0)) Q
  rw [← hQu, hQ Qu, ← hQv, hQ Qv]

private lemma integral_comp_orthogonal3 (R : OrthogonalMat 3) (f : (Fin 3 → ℝ) → ℂ) :
    (∫ x : Fin 3 → ℝ, f (R.1.mulVec x)) = ∫ x : Fin 3 → ℝ, f x := by
  have hdet_sq : R.1.det ^ 2 = 1 := by
    calc R.1.det ^ 2 = R.1ᵀ.det * R.1.det := by rw [Matrix.det_transpose, sq]
      _ = (R.1ᵀ * R.1).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [R.2, Matrix.det_one]
  have habs_det : |R.1.det| = 1 := by
    have h1 : |R.1.det| ^ 2 = 1 := by rw [sq_abs, hdet_sq]
    nlinarith [abs_nonneg R.1.det]
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => R.1.mulVec x
      map_add' := fun x y => Matrix.mulVec_add _ x y
      map_smul' := fun c x => Matrix.mulVec_smul _ c x
      invFun := fun x => R.1ᵀ.mulVec x
      left_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, R.2, Matrix.one_mulVec]
      right_inv := fun x => by
        dsimp only; rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp R.2, Matrix.one_mulVec] }
  have hdet_inv : |LinearMap.det (e.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))| = 1 := by
    have hlin : (e.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = Matrix.toLin' R.1ᵀ := rfl
    rw [hlin, LinearMap.det_toLin', Matrix.det_transpose, habs_det]
  let em : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving em volume volume := by
    refine ⟨em.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply em.measurable hs]
    have hpre : em ⁻¹' s = e ⁻¹' s := rfl
    rw [hpre]
    have := Measure.addHaar_preimage_linearEquiv (volume : Measure (Fin 3 → ℝ)) e s
    simpa [hdet_inv] using this
  exact hmp.integral_comp' f

private lemma orthogonal3_norm_sq_mulVec (R : OrthogonalMat 3) (x : Fin 3 → ℝ) :
    ∑ i : Fin 3, (R.1.mulVec x i) ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
  have h : dotProduct (R.1.mulVec x) (R.1.mulVec x) = dotProduct x x := by
    rw [Matrix.dotProduct_mulVec]
    have h1 : Matrix.vecMul (R.1.mulVec x) R.1 = Matrix.vecMul x (R.1ᵀ * R.1) := by
      rw [← Matrix.vecMul_vecMul]
      congr 1
      ext j
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, R.2, Matrix.vecMul_one]
  simpa [dotProduct, sq] using h

private lemma integral_orthogonal3_apply_zero (u : Fin 3 → ℝ) (hu : ∑ i : Fin 3, (u i) ^ 2 = 1)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) :
    (∫ R : OrthogonalMat 3, ψ ((R.1.mulVec u) 0) ∂haarOrthogonal 3) =
      (1 / 2 : ℂ) * ∫ z in (-1 : ℝ)..(1 : ℝ), ψ z := by
  haveI := haarOrthogonal_isProbability 3
  let clamp : ℝ → ℝ := fun t => max (-1) (min 1 t)
  let ψc : ℝ → ℂ := fun t => ψ (clamp t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hψc_cont : Continuous ψc := hψ.comp hclamp_cont
  have hψc_eq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ψc t = ψ t := by
    intro t ⟨h1, h2⟩
    simp [ψc, clamp, min_eq_right h2, max_eq_right h1]
  have hψc_bdd : ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, ‖ψc t‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
    refine ⟨max M 1, le_max_right _ _, fun t => ?_⟩
    have hmem : clamp t ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    exact (hM (clamp t) hmem).trans (le_max_left _ _)
  obtain ⟨M, hM1, hM⟩ := hψc_bdd
  have hM0 : 0 ≤ M := by linarith
  let gauss : (Fin 3 → ℝ) → ℝ := fun x => Real.exp (-(∑ i : Fin 3, (x i) ^ 2))
  have hgauss_eq : ∀ x : Fin 3 → ℝ,
      gauss x = Real.exp (-(x 0) ^ 2) * Real.exp (-(x 1) ^ 2) * Real.exp (-(x 2) ^ 2) := by
    intro x
    simp [gauss, Fin.sum_univ_three, ← Real.exp_add]
    ring_nf
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ))))
  have he3_mp : MeasurePreserving e3 (volume : Measure (Fin 3 → ℝ))
      (volume.prod (volume.prod volume)) := by
    have h1 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have h3 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    exact h1.trans ((MeasurePreserving.id volume).prod (h2.trans ((MeasurePreserving.id volume).prod h3)))
  have he3_apply : ∀ x : Fin 3 → ℝ, e3 x = (x 0, (x 1, x 2)) := fun _ => rfl
  have hgauss_int : Integrable gauss (volume : Measure (Fin 3 → ℝ)) := by
    have h1 : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq zero_lt_one
    have hprod3 : Integrable
        (fun p : ℝ × (ℝ × ℝ) => Real.exp (-p.1 ^ 2) * (Real.exp (-p.2.1 ^ 2) * Real.exp (-p.2.2 ^ 2)))
        (volume.prod (volume.prod volume)) :=
      h1.mul_prod (h1.mul_prod h1)
    have hcomp := (he3_mp.integrable_comp_emb e3.measurableEmbedding).mpr hprod3
    refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Function.comp_apply]
    rw [he3_apply, hgauss_eq]
    ring
  have hgauss_int_pos : 0 < ∫ x : Fin 3 → ℝ, gauss x := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hgauss_int]
    have hsupp : Function.support gauss = Set.univ := by
      ext x; simp [gauss, (Real.exp_pos _).ne']
    rw [hsupp]
    exact isOpen_univ.measure_pos volume ⟨0, Set.mem_univ 0⟩
  have hsqrt_exp_int : IntegrableOn (fun w : ℝ => Real.sqrt w * Real.exp (-w)) (Set.Ioi 0) volume := by
    have hexp_half : IntegrableOn (fun w : ℝ => 2 * Real.exp (-(1 / 2 : ℝ) * w)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 2
    refine hexp_half.mono'
      ((Real.continuous_sqrt.mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun w hw => ?_))
    have hw0 : 0 ≤ w := le_of_lt hw
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg w) (Real.exp_pos _).le)]
    have hsqrt_le : Real.sqrt w ≤ 1 + w := by
      have : w ≤ (1 + w) ^ 2 := by nlinarith
      calc Real.sqrt w ≤ Real.sqrt ((1 + w) ^ 2) := Real.sqrt_le_sqrt this
        _ = 1 + w := Real.sqrt_sq (by linarith)
    have h1w : 1 + w ≤ 2 * Real.exp (w / 2) := by
      have := Real.add_one_le_exp (w / 2)
      linarith
    calc Real.sqrt w * Real.exp (-w)
        ≤ (2 * Real.exp (w / 2)) * Real.exp (-w) :=
          mul_le_mul_of_nonneg_right (hsqrt_le.trans h1w) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(1 / 2 : ℝ) * w) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  -- General evaluation of G(φ) for continuous φ bounded by M
  have hG_eval : ∀ (φ : ℝ → ℂ), Continuous φ → (∀ t, ‖φ t‖ ≤ M) →
      (∫ x : Fin 3 → ℝ,
        φ (x 0 / Real.sqrt (∑ i : Fin 3, (x i) ^ 2)) * (gauss x : ℂ)) =
      ((Real.pi : ℂ) * (∫ w in Set.Ioi (0 : ℝ), (Real.sqrt w * Real.exp (-w) : ℂ))) *
        (∫ z in (-1 : ℝ)..(1 : ℝ), φ z) := by
    intro φ hφ_cont hφ_bdd
    let H3 : (Fin 3 → ℝ) → ℂ := fun x =>
      φ (x 0 / Real.sqrt (∑ i : Fin 3, (x i) ^ 2)) * (gauss x : ℂ)
    let Hprod : ℝ × (ℝ × ℝ) → ℂ := fun p =>
      φ (p.1 / Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) *
        (Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) : ℂ)
    have hH3_eq : ∀ x : Fin 3 → ℝ, H3 x = Hprod (e3 x) := by
      intro x
      simp [H3, Hprod, gauss, he3_apply, Fin.sum_univ_three]
    have hH3_meas : AEStronglyMeasurable H3 volume := by
      refine (hφ_cont.measurable.comp ?_).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable
      · exact (measurable_pi_apply 0).div
          (Real.continuous_sqrt.measurable.comp
            (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2))
      · exact Real.continuous_exp.comp
          (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2).neg
    have hHprod_meas : AEStronglyMeasurable Hprod (volume.prod (volume.prod volume)) := by
      have := hH3_meas.comp_measurePreserving he3_mp.symm
      refine this.congr (Filter.Eventually.of_forall fun p => ?_)
      simpa using hH3_eq (e3.symm p)
    have hHprod_int : Integrable Hprod (volume.prod (volume.prod volume)) := by
      have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) =>
          M * Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)))
          (volume.prod (volume.prod volume)) := by
        have hg : Integrable (fun p : ℝ × (ℝ × ℝ) =>
            Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)))
            (volume.prod (volume.prod volume)) :=
          (he3_mp.integrable_comp_emb e3.measurableEmbedding).mp
            (hgauss_int.congr (Filter.Eventually.of_forall fun x => by
              simp [gauss, he3_apply, Fin.sum_univ_three, add_assoc]))
        exact hg.const_mul M
      refine hdom.mono' hHprod_meas (Filter.Eventually.of_forall fun p => ?_)
      simp only [Hprod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hφ_bdd _) (Real.exp_pos _).le
    have step1 : (∫ x : Fin 3 → ℝ, H3 x) =
        ∫ x₀ : ℝ, ∫ q : ℝ × ℝ, Hprod (x₀, q) := by
      calc (∫ x : Fin 3 → ℝ, H3 x)
          = ∫ x : Fin 3 → ℝ, Hprod (e3 x) := integral_congr_ae (Filter.Eventually.of_forall hH3_eq)
        _ = ∫ p : ℝ × (ℝ × ℝ), Hprod p := he3_mp.integral_comp' Hprod
        _ = ∫ x₀ : ℝ, ∫ q : ℝ × ℝ, Hprod (x₀, q) := integral_prod Hprod hHprod_int
    have step2 : ∀ x₀ : ℝ,
        (∫ q : ℝ × ℝ, Hprod (x₀, q)) =
          (Real.pi : ℂ) * ∫ u in Set.Ioi (x₀ ^ 2),
            φ (x₀ / Real.sqrt u) * (Real.exp (-u) : ℂ) := by
      intro x₀
      rw [← integral_comp_polarCoord_symm (fun q : ℝ × ℝ => Hprod (x₀, q))]
      have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
      rw [htarget]
      have hsimp : ∀ p : ℝ × ℝ, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi →
          p.1 • Hprod (x₀, polarCoord.symm p) =
            ((p.1 : ℂ) * φ (x₀ / Real.sqrt (x₀ ^ 2 + p.1 ^ 2)) *
              (Real.exp (-(x₀ ^ 2 + p.1 ^ 2)) : ℂ)) * (1 : ℂ) := by
        rintro ⟨r, θ⟩ _
        simp only [Hprod, polarCoord_symm_apply, Complex.real_smul, mul_one]
        have hcs : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          have := Real.cos_sq_add_sin_sq θ
          nlinarith
        have hadd : x₀ ^ 2 + (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = x₀ ^ 2 + r ^ 2 := by
          linarith
        rw [hadd]
        ring
      rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hsimp]
      rw [Measure.volume_eq_prod]
      have hprod_mul := MeasureTheory.setIntegral_prod_mul (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))
        (f := fun r : ℝ => (r : ℂ) * φ (x₀ / Real.sqrt (x₀ ^ 2 + r ^ 2)) *
          (Real.exp (-(x₀ ^ 2 + r ^ 2)) : ℂ))
        (g := fun _ : ℝ => (1 : ℂ))
        (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi)
      rw [hprod_mul]
      have hlen : (∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℂ)) = (2 * Real.pi : ℂ) := by
        have h2pi : (0 : ℝ) ≤ Real.pi - -Real.pi := by linarith [Real.pi_pos]
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal h2pi,
          Complex.real_smul, mul_one]
        push_cast
        ring
      rw [hlen]
      -- Substitute u = x₀^2 + r^2 on r ∈ (0, ∞)
      let f : ℝ → ℝ := fun r => x₀ ^ 2 + r ^ 2
      have hf_img : f '' Set.Ioi (0 : ℝ) = Set.Ioi (x₀ ^ 2) := by
        ext u
        constructor
        · rintro ⟨r, hr, rfl⟩
          simp only [Set.mem_Ioi, f] at hr ⊢
          nlinarith
        · intro hu
          simp only [Set.mem_Ioi] at hu
          refine ⟨Real.sqrt (u - x₀ ^ 2), Real.sqrt_pos.mpr (sub_pos.mpr hu), ?_⟩
          simp only [f, Real.sq_sqrt (sub_pos.mpr hu).le]
          ring
      have hf_inj : Set.InjOn f (Set.Ioi (0 : ℝ)) := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [Set.mem_Ioi] at hr₁ hr₂
        have hsq : r₁ ^ 2 = r₂ ^ 2 := by linarith
        nlinarith
      have hf_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt f (2 * r) (Set.Ioi (0 : ℝ)) r := by
        intro r _
        have h1 : HasDerivAt f (2 * r) r := by
          have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
            simpa using hasDerivAt_pow 2 r
          exact hpow.const_add (x₀ ^ 2)
        exact h1.hasDerivWithinAt
      have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ioi hf_deriv hf_inj
        (fun u => φ (x₀ / Real.sqrt u) * (Real.exp (-u) : ℂ))
      rw [hf_img] at hsub
      have hsub2 : (∫ u in Set.Ioi (x₀ ^ 2), φ (x₀ / Real.sqrt u) * (Real.exp (-u) : ℂ)) =
          (2 : ℂ) * ∫ r in Set.Ioi (0 : ℝ),
            (r : ℂ) * φ (x₀ / Real.sqrt (x₀ ^ 2 + r ^ 2)) *
              (Real.exp (-(x₀ ^ 2 + r ^ 2)) : ℂ) := by
        rw [hsub, ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        simp only [Set.mem_Ioi] at hr
        rw [abs_of_pos (by linarith : 0 < 2 * r), Complex.real_smul, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        simp only [f]
        ring
      rw [hsub2]
      ring
    -- Swap x₀ and u via Fubini on {(x₀, u) | x₀^2 < u}
    let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ^ 2 < p.2 }
    have hS_meas : MeasurableSet S :=
      isOpen_lt (continuous_fst.pow 2) continuous_snd |>.measurableSet
    let K : ℝ × ℝ → ℂ := S.indicator fun p => φ (p.1 / Real.sqrt p.2) * (Real.exp (-p.2) : ℂ)
    have hK_meas : AEStronglyMeasurable K (volume.prod volume) := by
      refine AEStronglyMeasurable.indicator ?_ hS_meas
      exact (hφ_cont.measurable.comp
        (measurable_fst.div (Real.continuous_sqrt.measurable.comp measurable_snd))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd.neg)).aestronglyMeasurable
    have hK_u_meas : ∀ u : ℝ, AEStronglyMeasurable (fun x₀ : ℝ => K (x₀, u)) volume := by
      intro u
      have hs : MeasurableSet { x₀ : ℝ | x₀ ^ 2 < u } :=
        (isOpen_lt (continuous_id.pow 2) continuous_const).measurableSet
      have hfun : Measurable (fun x₀ : ℝ => φ (x₀ / Real.sqrt u) * (Real.exp (-u) : ℂ)) :=
        (hφ_cont.measurable.comp (measurable_id.div_const _)).mul measurable_const
      have heq : (fun x₀ : ℝ => K (x₀, u)) =
          Set.indicator { x₀ : ℝ | x₀ ^ 2 < u }
            (fun x₀ : ℝ => φ (x₀ / Real.sqrt u) * (Real.exp (-u) : ℂ)) := by
        funext x₀
        by_cases hx : x₀ ^ 2 < u <;> simp [K, S, hx]
      rw [heq]
      exact hfun.aestronglyMeasurable.indicator hs
    have hK_int : Integrable K (volume.prod volume) := by
      rw [MeasureTheory.integrable_prod_iff' hK_meas]
      constructor
      · refine Filter.Eventually.of_forall fun u => ?_
        by_cases hu : 0 < u
        · have hvol : volume (Set.Ioo (-Real.sqrt u) (Real.sqrt u)) < ⊤ := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
          have hdom : IntegrableOn (fun _ : ℝ => M * Real.exp (-u))
              (Set.Ioo (-Real.sqrt u) (Real.sqrt u)) volume :=
            integrableOn_const hvol.ne
          have h1 : Integrable (Set.indicator (Set.Ioo (-Real.sqrt u) (Real.sqrt u))
              (fun _ : ℝ => M * Real.exp (-u))) volume :=
            hdom.integrable_indicator measurableSet_Ioo
          refine h1.mono' (hK_u_meas u) (Filter.Eventually.of_forall fun x₀ => ?_)
          by_cases hx : x₀ ^ 2 < u
          · have hxmem : x₀ ∈ Set.Ioo (-Real.sqrt u) (Real.sqrt u) := by
              rw [Set.mem_Ioo, ← abs_lt, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_lt_sqrt (sq_nonneg x₀) hx
            have hxs : (x₀, u) ∈ S := hx
            simp only [K, Set.indicator_of_mem hxs, Set.indicator_of_mem hxmem, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_right (hφ_bdd _) (Real.exp_pos _).le
          · have hxnot : x₀ ∉ Set.Ioo (-Real.sqrt u) (Real.sqrt u) := by
              rw [Set.mem_Ioo, ← abs_lt]
              intro habs
              apply hx
              have hlt : x₀ ^ 2 < (Real.sqrt u) ^ 2 := by
                rw [← sq_abs x₀]
                exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
              rwa [Real.sq_sqrt hu.le] at hlt
            have hxs : (x₀, u) ∉ S := hx
            simp [K, Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxnot]
        · have hzero : (fun x₀ : ℝ => K (x₀, u)) = 0 := by
            funext x₀
            have hnot : ¬ (x₀ ^ 2 < u) := by nlinarith [sq_nonneg x₀]
            simp [K, S, hnot]
          rw [hzero]
          exact integrable_zero _ _ _
      · have hdom_u : Integrable (Set.indicator (Set.Ioi (0 : ℝ))
            (fun u : ℝ => 2 * M * (Real.sqrt u * Real.exp (-u)))) volume :=
          IntegrableOn.integrable_indicator (hsqrt_exp_int.const_mul (2 * M)) measurableSet_Ioi
        refine hdom_u.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
        · exact (hK_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
        · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          by_cases hu : 0 < u
          · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
            have hvol : volume (Set.Ioo (-Real.sqrt u) (Real.sqrt u)) < ⊤ := by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
            have hpt : ∀ x₀ : ℝ, ‖K (x₀, u)‖ ≤
                Set.indicator (Set.Ioo (-Real.sqrt u) (Real.sqrt u))
                  (fun _ : ℝ => M * Real.exp (-u)) x₀ := by
              intro x₀
              by_cases hx : x₀ ^ 2 < u
              · have hxmem : x₀ ∈ Set.Ioo (-Real.sqrt u) (Real.sqrt u) := by
                  rw [Set.mem_Ioo, ← abs_lt, ← Real.sqrt_sq_eq_abs]
                  exact Real.sqrt_lt_sqrt (sq_nonneg x₀) hx
                have hxs : (x₀, u) ∈ S := hx
                simp only [K, Set.indicator_of_mem hxs, Set.indicator_of_mem hxmem, norm_mul,
                  Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
                exact mul_le_mul_of_nonneg_right (hφ_bdd _) (Real.exp_pos _).le
              · have hxnot : x₀ ∉ Set.Ioo (-Real.sqrt u) (Real.sqrt u) := by
                  rw [Set.mem_Ioo, ← abs_lt]
                  intro habs
                  apply hx
                  have hlt : x₀ ^ 2 < (Real.sqrt u) ^ 2 := by
                    rw [← sq_abs x₀]
                    exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
                  rwa [Real.sq_sqrt hu.le] at hlt
                have hxs : (x₀, u) ∉ S := hx
                simp [K, Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxnot]
            have hbound : ∫ x₀ : ℝ, ‖K (x₀, u)‖ ≤
                ∫ x₀ in Set.Ioo (-Real.sqrt u) (Real.sqrt u), M * Real.exp (-u) := by
              rw [← integral_indicator measurableSet_Ioo]
              have hint_r : Integrable (Set.indicator (Set.Ioo (-Real.sqrt u) (Real.sqrt u))
                  (fun _ : ℝ => M * Real.exp (-u))) volume :=
                (integrableOn_const hvol.ne).integrable_indicator measurableSet_Ioo
              have hint_l : Integrable (fun x₀ : ℝ => ‖K (x₀, u)‖) volume := by
                refine hint_r.mono' (hK_u_meas u).norm (Filter.Eventually.of_forall fun x₀ => ?_)
                rw [Real.norm_of_nonneg (norm_nonneg _)]
                exact hpt x₀
              exact integral_mono hint_l hint_r hpt
            refine hbound.trans_eq ?_
            simp only [setIntegral_const, smul_eq_mul]
            have h2s : 0 ≤ Real.sqrt u - -Real.sqrt u := by linarith [Real.sqrt_nonneg u]
            rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal h2s]
            ring
          · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]
            have hzero : (fun x₀ : ℝ => ‖K (x₀, u)‖) = 0 := by
              funext x₀
              have hnot : ¬ (x₀ ^ 2 < u) := by nlinarith [sq_nonneg x₀]
              simp [K, S, hnot]
            simp [hzero]
    rw [step1]
    simp_rw [step2]
    rw [MeasureTheory.integral_const_mul]
    have hrew1 : (∫ x₀ : ℝ, ∫ u in Set.Ioi (x₀ ^ 2),
        φ (x₀ / Real.sqrt u) * (Real.exp (-u) : ℂ)) =
        ∫ x₀ : ℝ, ∫ u : ℝ, K (x₀, u) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
      dsimp only
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : x₀ ^ 2 < u
      · simp [K, S, hu]
      · simp [K, S, hu]
    have hK_int' : Integrable (Function.uncurry fun x₀ u => K (x₀, u)) (volume.prod volume) := hK_int
    rw [hrew1, MeasureTheory.integral_integral_swap hK_int']
    have hrew2 : (∫ u : ℝ, ∫ x₀ : ℝ, K (x₀, u)) =
        ∫ u in Set.Ioi (0 : ℝ),
          ((Real.sqrt u * Real.exp (-u) : ℂ) * ∫ z in (-1 : ℝ)..(1 : ℝ), φ z) := by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : 0 < u
      · dsimp only
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu)]
        have hinner : (∫ x₀ : ℝ, K (x₀, u)) =
            ∫ x₀ in Set.Ioo (-Real.sqrt u) (Real.sqrt u),
              φ (x₀ / Real.sqrt u) * (Real.exp (-u) : ℂ) := by
          rw [← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
          by_cases hx : x₀ ^ 2 < u
          · have hxmem : x₀ ∈ Set.Ioo (-Real.sqrt u) (Real.sqrt u) := by
              rw [Set.mem_Ioo, ← abs_lt, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_lt_sqrt (sq_nonneg x₀) hx
            have hxs : (x₀, u) ∈ S := hx
            simp [K, Set.indicator_of_mem hxs, Set.indicator_of_mem hxmem]
          · have hxnot : x₀ ∉ Set.Ioo (-Real.sqrt u) (Real.sqrt u) := by
              rw [Set.mem_Ioo, ← abs_lt]
              intro habs
              apply hx
              have hlt : x₀ ^ 2 < (Real.sqrt u) ^ 2 := by
                rw [← sq_abs x₀]
                exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
              rwa [Real.sq_sqrt hu.le] at hlt
            have hxs : (x₀, u) ∉ S := hx
            simp [K, Set.indicator_of_notMem hxs, Set.indicator_of_notMem hxnot]
        rw [hinner, MeasureTheory.integral_mul_const,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg u])]
        have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
        have hscale := intervalIntegral.integral_comp_div
          (f := φ) (a := -Real.sqrt u) (b := Real.sqrt u) (c := Real.sqrt u) hsq_pos.ne'
        rw [hscale, neg_div, div_self hsq_pos.ne']
        simp only [Complex.real_smul, Complex.ofReal_mul]
        ring
      · dsimp only
        rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]
        have hzero : (fun x₀ : ℝ => K (x₀, u)) = 0 := by
          funext x₀
          have hnot : ¬ (x₀ ^ 2 < u) := by nlinarith [sq_nonneg x₀]
          simp [K, S, hnot]
        simp [hzero]
    rw [hrew2, MeasureTheory.integral_mul_const]
    ring
  -- Step 2: Relate G(ψc) to the O(3)-average via orthogonal invariance of volume on ℝ³
  let I_O3 : ℂ := ∫ R : OrthogonalMat 3, ψ ((R.1.mulVec u) 0) ∂haarOrthogonal 3
  have hO3_eq : (∫ x : Fin 3 → ℝ,
      ψc (x 0 / Real.sqrt (∑ i : Fin 3, (x i) ^ 2)) * (gauss x : ℂ)) =
      I_O3 * ∫ x : Fin 3 → ℝ, (gauss x : ℂ) := by
    -- For each R ∈ O(3), G(ψc) = ∫ x, ψc ((R x) 0 / ‖x‖) * gauss x
    have hinvR : ∀ R : OrthogonalMat 3,
        (∫ x : Fin 3 → ℝ, ψc (x 0 / Real.sqrt (∑ i : Fin 3, (x i) ^ 2)) * (gauss x : ℂ)) =
        ∫ x : Fin 3 → ℝ,
          ψc ((R.1.mulVec x) 0 / Real.sqrt (∑ i : Fin 3, (x i) ^ 2)) * (gauss x : ℂ) := by
      intro R
      rw [← integral_comp_orthogonal3 R (fun y : Fin 3 → ℝ =>
        ψc (y 0 / Real.sqrt (∑ i : Fin 3, (y i) ^ 2)) * (gauss y : ℂ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [gauss, orthogonal3_norm_sq_mulVec R x]
    have hconst : (∫ x : Fin 3 → ℝ,
        ψc (x 0 / Real.sqrt (∑ i : Fin 3, (x i) ^ 2)) * (gauss x : ℂ)) =
        ∫ R : OrthogonalMat 3, ∫ x : Fin 3 → ℝ,
          ψc ((R.1.mulVec x) 0 / Real.sqrt (∑ i : Fin 3, (x i) ^ 2)) * (gauss x : ℂ)
          ∂volume ∂haarOrthogonal 3 := by
      simp_rw [← hinvR]
      simp
    rw [hconst]
    let J : OrthogonalMat 3 × (Fin 3 → ℝ) → ℂ := fun p =>
      ψc ((p.1.1.mulVec p.2) 0 / Real.sqrt (∑ i : Fin 3, (p.2 i) ^ 2)) * (gauss p.2 : ℂ)
    have hJ_meas : AEStronglyMeasurable J ((haarOrthogonal 3).prod volume) := by
      have hmul : Continuous (fun p : OrthogonalMat 3 × (Fin 3 → ℝ) => (p.1.1.mulVec p.2) 0) := by
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_finset_sum _ fun j _ => ?_
        exact (continuous_matrix_entry (continuous_orth_val.comp continuous_fst) 0 j).mul
          ((continuous_apply j).comp continuous_snd)
      have hnorm : Continuous (fun p : OrthogonalMat 3 × (Fin 3 → ℝ) =>
          Real.sqrt (∑ i : Fin 3, (p.2 i) ^ 2)) :=
        Real.continuous_sqrt.comp
          (continuous_finset_sum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2)
      refine (hψc_cont.measurable.comp (hmul.measurable.div hnorm.measurable)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          ((Real.continuous_exp.comp
            (continuous_finset_sum _ fun i _ =>
              ((continuous_apply i).comp continuous_snd).pow 2).neg))).aestronglyMeasurable
    have hJ_int : Integrable J ((haarOrthogonal 3).prod volume) := by
      have hdom : Integrable (fun p : OrthogonalMat 3 × (Fin 3 → ℝ) => M * gauss p.2)
          ((haarOrthogonal 3).prod volume) :=
        (integrable_const (1 : ℝ)).mul_prod (hgauss_int.const_mul M) |>.congr
          (Filter.Eventually.of_forall fun _ => by simp)
      refine hdom.mono' hJ_meas (Filter.Eventually.of_forall fun p => ?_)
      simp only [J, gauss, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
    have hJ_int' : Integrable (Function.uncurry fun R x => J (R, x))
        ((haarOrthogonal 3).prod volume) := hJ_int
    rw [MeasureTheory.integral_integral_swap hJ_int']
    have hae : ∀ᵐ x : Fin 3 → ℝ ∂volume,
        (∫ R : OrthogonalMat 3,
          ψc ((R.1.mulVec x) 0 / Real.sqrt (∑ i : Fin 3, (x i) ^ 2)) * (gauss x : ℂ)
          ∂haarOrthogonal 3) = I_O3 * (gauss x : ℂ) := by
      have hne0 : ∀ᵐ x : Fin 3 → ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]
        have hset : { x : Fin 3 → ℝ | ¬ x ≠ 0 } = {0} := by ext x; simp
        rw [hset]
        exact measure_singleton 0
      filter_upwards [hne0] with x hx0
      rw [MeasureTheory.integral_mul_const]
      congr 1
      have hsq_pos : 0 < ∑ i : Fin 3, (x i) ^ 2 := by
        have hex : ∃ i : Fin 3, x i ≠ 0 := by
          by_contra h
          push_neg at h
          exact hx0 (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        calc (0 : ℝ) < (x i₀) ^ 2 := sq_pos_of_ne_zero hi₀
          _ ≤ ∑ i : Fin 3, (x i) ^ 2 :=
            Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ i₀)
      let r := Real.sqrt (∑ i : Fin 3, (x i) ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
      let v : Fin 3 → ℝ := r⁻¹ • x
      have hv : ∑ i : Fin 3, (v i) ^ 2 = 1 := by
        simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        have hsq : r ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := Real.sq_sqrt hsq_pos.le
        rw [← hsq]
        field_simp [hr_pos.ne']
      have hvec : ∀ R : OrthogonalMat 3,
          (R.1.mulVec x) 0 / r = (R.1.mulVec v) 0 := by
        intro R
        dsimp only [v]
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      have hcongr_v : (∫ R : OrthogonalMat 3, ψc ((R.1.mulVec x) 0 / r) ∂haarOrthogonal 3) =
          ∫ R : OrthogonalMat 3, ψc ((R.1.mulVec v) 0) ∂haarOrthogonal 3 :=
        integral_congr_ae (Filter.Eventually.of_forall fun R => congrArg ψc (hvec R))
      change (∫ R : OrthogonalMat 3, ψc ((R.1.mulVec x) 0 / r) ∂haarOrthogonal 3) = I_O3
      rw [hcongr_v, orthogonal3_integral_indep v u hv hu ψc]
      refine integral_congr_ae (Filter.Eventually.of_forall fun R => ?_)
      have hle1 : |(R.1.mulVec u) 0| ≤ 1 := by
        have hsq : ((R.1.mulVec u) 0) ^ 2 ≤ 1 := by
          calc ((R.1.mulVec u) 0) ^ 2
              ≤ ∑ i : Fin 3, (R.1.mulVec u i) ^ 2 :=
                Finset.single_le_sum (f := fun i => (R.1.mulVec u i) ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
            _ = ∑ i : Fin 3, (u i) ^ 2 := orthogonal3_norm_sq_mulVec R u
            _ = 1 := hu
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      exact hψc_eq _ (abs_le.mp hle1)
    rw [integral_congr_ae hae, MeasureTheory.integral_const_mul]
  -- Step 3: Compare hO3_eq and hG_eval on ψc and on 1
  have h1 := hG_eval ψc hψc_cont hM
  have h2 := hG_eval (fun _ => (1 : ℂ)) continuous_const (fun _ => by simpa using hM1)
  have hgauss_ne : (∫ x : Fin 3 → ℝ, (gauss x : ℂ)) ≠ 0 := by
    have hre : (∫ x : Fin 3 → ℝ, (gauss x : ℂ)) = ((∫ x : Fin 3 → ℝ, gauss x : ℝ) : ℂ) :=
      integral_ofReal
    rw [hre]
    exact Complex.ofReal_ne_zero.mpr hgauss_int_pos.ne'
  have h2_simp : (∫ x : Fin 3 → ℝ, (gauss x : ℂ)) =
      ((Real.pi : ℂ) * (∫ w in Set.Ioi (0 : ℝ), (Real.sqrt w * Real.exp (-w) : ℂ))) * 2 := by
    have h2' : (∫ x : Fin 3 → ℝ, (1 : ℂ) * (gauss x : ℂ)) =
        ((Real.pi : ℂ) * (∫ w in Set.Ioi (0 : ℝ), (Real.sqrt w * Real.exp (-w) : ℂ))) *
          (∫ _z in (-1 : ℝ)..(1 : ℝ), (1 : ℂ)) := h2
    simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul] at h2'
    convert h2' using 2
    norm_num
  have hψc_int_eq : (∫ z in (-1 : ℝ)..(1 : ℝ), ψc z) = ∫ z in (-1 : ℝ)..(1 : ℝ), ψ z := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    exact hψc_eq z hz
  rw [hψc_int_eq] at h1
  set C₀ : ℂ := (Real.pi : ℂ) * ∫ w in Set.Ioi (0 : ℝ), (Real.sqrt w * Real.exp (-w) : ℂ)
  have hC₀_ne : C₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2_simp
    exact hgauss_ne h2_simp
  have heq_final : I_O3 * (C₀ * 2) = C₀ * ∫ z in (-1 : ℝ)..(1 : ℝ), ψ z := by
    rw [← h2_simp, ← hO3_eq, h1]
  have hmul2 : I_O3 * 2 = ∫ z in (-1 : ℝ)..(1 : ℝ), ψ z := by
    apply mul_left_cancel₀ hC₀_ne
    linear_combination heq_final
  calc I_O3 = (1 / 2 : ℂ) * (I_O3 * 2) := by ring
    _ = (1 / 2 : ℂ) * ∫ z in (-1 : ℝ)..(1 : ℝ), ψ z := by rw [hmul2]

/-! ### Section 6: Exact spherical function on `O(3, 1)` at `λ = i` and Proof of Part 2 -/

private noncomputable def sincSinhReal (c : ℝ) : ℝ :=
  if c ≤ 1 then 1 else Real.sin (Real.arcosh c) / Real.sinh (Real.arcosh c)

private lemma continuous_sincSinhReal : Continuous sincSinhReal := by
  have hlim_zero : Tendsto (fun u : ℝ => Real.sin u / Real.sinh u) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hsin : Tendsto (fun u : ℝ => Real.sin u / u) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
      simpa [div_eq_inv_mul] using h
    have hsinh : Tendsto (fun u : ℝ => Real.sinh u / u) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
      simpa [div_eq_inv_mul] using h
    have hdiv := hsin.div hsinh one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    simp only [Pi.div_apply]
    field_simp [hu0]
  rw [continuous_iff_continuousAt]
  intro c
  rcases lt_trichotomy c 1 with hlt | rfl | hgt
  · have hev : sincSinhReal =ᶠ[nhds c] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      simp [sincSinhReal, le_of_lt (Set.mem_Iio.mp hx)]
    exact continuousAt_const.congr hev.symm
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · have hev : sincSinhReal =ᶠ[nhdsWithin 1 (Set.Iio 1)] fun _ => (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [sincSinhReal, le_of_lt (Set.mem_Iio.mp hx)]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [sincSinhReal])
    · have harc : Tendsto Real.arcosh (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · have hcont : ContinuousWithinAt Real.arcosh (Set.Ici 1) 1 :=
            Real.continuousOn_arcosh 1 (Set.mem_Ici.mpr le_rfl)
          rw [← Real.arcosh_zero]
          exact hcont.mono Set.Ioi_subset_Ici_self
        · filter_upwards [self_mem_nhdsWithin] with x hx
          have hx1 : 1 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
          intro h0
          have := (Real.arcosh_eq_zero_iff hx1).mp h0
          linarith [Set.mem_Ioi.mp hx]
      have hcomp := hlim_zero.comp harc
      have hev : (fun x => Real.sin (Real.arcosh x) / Real.sinh (Real.arcosh x)) =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
          sincSinhReal := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [sincSinhReal, not_le.mpr (Set.mem_Ioi.mp hx)]
      have hlim : Tendsto sincSinhReal (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
        hcomp.congr' hev
      simpa [ContinuousWithinAt, sincSinhReal] using hlim
  · have hcont_arc : ContinuousAt Real.arcosh c :=
      (Real.continuousOn_arcosh.continuousAt (Ici_mem_nhds hgt))
    have hsinh_ne : Real.sinh (Real.arcosh c) ≠ 0 := by
      have hne0 : Real.arcosh c ≠ 0 := by
        intro h0
        have := (Real.arcosh_eq_zero_iff (le_of_lt hgt)).mp h0
        linarith
      exact Real.sinh_ne_zero.mpr hne0
    have hcont_div : ContinuousAt (fun x => Real.sin (Real.arcosh x) / Real.sinh (Real.arcosh x)) c :=
      (Real.continuous_sin.continuousAt.comp hcont_arc).div
        (Real.continuous_sinh.continuousAt.comp hcont_arc) hsinh_ne
    have hev : sincSinhReal =ᶠ[nhds c] (fun x => Real.sin (Real.arcosh x) / Real.sinh (Real.arcosh x)) := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      simp [sincSinhReal, not_le.mpr (Set.mem_Ioi.mp hx)]
    exact hcont_div.congr hev.symm

private lemma haarMaxCompact_eq_prod (n m : ℕ) :
    haarMaxCompact n m = (haarOrthogonal n).prod (haarOrthogonal m) := by
  haveI := haarOrthogonal_isHaar n
  haveI := haarOrthogonal_isHaar m
  haveI := haarOrthogonal_isProbability n
  haveI := haarOrthogonal_isProbability m
  let μ : Measure (MaxCompact n m) := (haarOrthogonal n).prod (haarOrthogonal m)
  let K₀ : TopologicalSpace.PositiveCompacts (MaxCompact n m) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have huniq := Measure.haarMeasure_unique μ K₀
  have huniv : μ K₀ = 1 := by
    simp [μ, K₀]
  rw [huniv, one_smul] at huniq
  exact huniq.symm

private lemma sphericalFn_31_I (g : IndefiniteOrthogonal 3 1) :
    sphericalFn (by decide : 1 ≤ 3) (fun _ => Complex.I) g =
      (sincSinhReal |g.1 (Sum.inr 0) (Sum.inr 0)| : ℂ) := by
  haveI := haarOrthogonal_isProbability 3
  haveI := haarOrthogonal_isProbability 1
  haveI := haarOrthogonal_isInvInvariant 3
  unfold sphericalFn
  rw [haarMaxCompact_eq_prod 3 1]
  let F : OrthogonalMat 3 × OrthogonalMat 1 → ℂ := fun k =>
    Complex.exp (∑ j : Fin 1,
      (-Complex.I - (rhoVec 3 1 j : ℂ)) *
        (iwasawaH (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 k) j : ℂ))
  have hF_cont : Continuous F := by
    refine Complex.continuous_exp.comp (continuous_finset_sum _ fun j _ => ?_)
    exact continuous_const.mul <| Complex.continuous_ofReal.comp <|
      (iwasawaH_continuous (by decide : 1 ≤ 3) j).comp <|
        continuous_const.mul (maxCompactEmb_continuous 3 1)
  have hF_int : Integrable F ((haarOrthogonal 3).prod (haarOrthogonal 1)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  rw [MeasureTheory.integral_prod_symm F hF_int]
  -- Simplify the integrand for each (R, ε)
  let w : Fin 3 → ℝ := fun j => g.1 (Sum.inr 0) (Sum.inl j)
  let w₄ : ℝ := g.1 (Sum.inr 0) (Sum.inr 0)
  have hw_id : w₄ ^ 2 - ∑ j : Fin 3, (w j) ^ 2 = 1 := by
    have hdiag : (g.1 * sigMatrix 3 1 * g.1ᵀ) (Sum.inr 0) (Sum.inr 0) = 1 := by
      rw [indefOrth_mul_sig_transpose]; simp [sigMatrix, Matrix.diagonal]
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at hdiag
    simp only [sigMatrix, Matrix.mul_diagonal, Matrix.transpose_apply, Sum.elim_inl,
      Sum.elim_inr, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib, ← sq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hdiag
    change w₄ ^ 2 - ∑ j : Fin 3, (w j) ^ 2 = 1
    dsimp only [w, w₄]
    linarith
  have hw₄_ge : 1 ≤ |w₄| := by
    have hsq : 1 ≤ w₄ ^ 2 := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (w j))]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg w₄]
  have hrho : rhoVec 3 1 0 = 1 := by unfold rhoVec; norm_num
  have hF_simp : ∀ (R : OrthogonalMat 3) (ε : OrthogonalMat 1),
      F (R, ε) = Complex.exp ((-Complex.I - 1) *
        (Real.log |∑ j : Fin 3, w j * (R.1.mulVec (Pi.single 0 1) j) + ε.1 0 0 * w₄| : ℂ)) := by
    intro R ε
    have hH : iwasawaH (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 (R, ε)) 0 =
        Real.log |∑ j : Fin 3, w j * (R.1.mulVec (Pi.single 0 1) j) + ε.1 0 0 * w₄| := by
      unfold iwasawaH iwasawaMinor
      have h0 : (((iwasawaMat (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 (R, ε)))ᵀ *
          iwasawaMat (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 (R, ε))).submatrix
          (Fin.castLE (Nat.zero_le 1)) (Fin.castLE (Nat.zero_le 1))).det = 1 :=
        Matrix.det_isEmpty
      have h1 : (((iwasawaMat (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 (R, ε)))ᵀ *
          iwasawaMat (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 (R, ε))).submatrix
          (Fin.castLE (le_refl 1)) (Fin.castLE (le_refl 1))).det =
          (iwasawaMat (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 (R, ε)) 0 0) ^ 2 := by
        rw [Matrix.det_unique]
        simp [Matrix.mul_apply, sq]
      rw [h0, h1, div_one]
      have hM : iwasawaMat (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 (R, ε)) 0 0 =
          ∑ j : Fin 3, w j * (R.1.mulVec (Pi.single 0 1) j) + ε.1 0 0 * w₄ := by
        unfold iwasawaMat
        simp only [Matrix.of_apply, indef_mul_val, maxCompactEmb_val]
        rw [← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, isotropicVec, Pi.add_apply,
          Pi.single_apply, Matrix.fromBlocks, w, w₄]
        simp [mul_comm]
      rw [hM, Real.log_pow, ← Real.log_abs]
      push_cast
      ring
    simp [F, hrho, hH]
  -- Evaluate inner integral over R for each ε : OrthogonalMat 1
  have hinner : ∀ ε : OrthogonalMat 1,
      (∫ R : OrthogonalMat 3, F (R, ε) ∂haarOrthogonal 3) = (sincSinhReal |w₄| : ℂ) := by
    intro ε
    have hε_sq : (ε.1 0 0) ^ 2 = 1 := by
      have h := congrFun (congrFun ε.2 0) 0
      simpa [Matrix.mul_apply, sq] using h
    have hε_abs : |ε.1 0 0| = 1 := by
      have : |ε.1 0 0| ^ 2 = 1 := by rw [sq_abs, hε_sq]
      nlinarith [abs_nonneg (ε.1 0 0)]
    rcases eq_or_lt_of_le hw₄_ge with hw_eq1 | hw_gt1
    · -- Case |w₄| = 1: w = 0 identically
      have hw0 : ∀ j : Fin 3, w j = 0 := by
        have hsum0 : ∑ j : Fin 3, (w j) ^ 2 = 0 := by
          have : w₄ ^ 2 = 1 := by rw [← sq_abs, ← hw_eq1]; norm_num
          linarith
        intro j
        have hle : (w j) ^ 2 ≤ 0 := by
          rw [← hsum0]
          exact Finset.single_le_sum (f := fun j' => (w j') ^ 2) (fun _ _ => sq_nonneg _)
            (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      have hconst1 : ∀ R : OrthogonalMat 3, F (R, ε) = 1 := by
        intro R
        rw [hF_simp R ε]
        simp [hw0, abs_mul, hε_abs, ← hw_eq1]
      simp [hconst1, sincSinhReal, ← hw_eq1]
    · -- Case |w₄| > 1
      let r : ℝ := Real.arcosh |w₄|
      have hr_pos : 0 < r := by
        have hne : r ≠ 0 := by
          intro h0
          have := (Real.arcosh_eq_zero_iff hw₄_ge).mp h0
          linarith
        exact lt_of_le_of_ne (Real.arcosh_nonneg hw₄_ge) (Ne.symm hne)
      have hcosh_r : Real.cosh r = |w₄| := Real.cosh_arcosh hw₄_ge
      have hsinh_r : Real.sinh r = Real.sqrt (|w₄| ^ 2 - 1) := Real.sinh_arcosh hw₄_ge
      have hsinh_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
      have hw_sum : ∑ j : Fin 3, (w j) ^ 2 = Real.sinh r ^ 2 := by
        rw [hsinh_r, Real.sq_sqrt (by nlinarith [hw_gt1]), sq_abs]
        linarith
      let s_w : ℝ := if 0 ≤ w₄ then 1 else -1
      have hs_w_sq : s_w ^ 2 = 1 := by unfold s_w; split_ifs <;> norm_num
      have hs_w_mul : s_w * w₄ = |w₄| := by
        unfold s_w
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      let v : Fin 3 → ℝ := ((ε.1 0 0 * s_w) / Real.sinh r) • w
      have hv_unit : ∑ j : Fin 3, (v j) ^ 2 = 1 := by
        simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hw_sum]
        have hnum : (ε.1 0 0 * s_w) ^ 2 = 1 := by
          calc (ε.1 0 0 * s_w) ^ 2 = (ε.1 0 0) ^ 2 * s_w ^ 2 := by ring
            _ = 1 := by rw [hε_sq, hs_w_sq, mul_one]
        rw [div_pow, hnum]
        field_simp [hsinh_pos.ne']
      -- Continuous extension of z ↦ exp((-I - 1) * log (cosh r + z * sinh r)) to all ℝ
      let ψ : ℝ → ℂ := fun z =>
        Complex.exp ((-Complex.I - 1) *
          (Real.log (Real.cosh r + max (-1) (min 1 z) * Real.sinh r) : ℂ))
      have hpos_arg : ∀ z : ℝ, 0 < Real.cosh r + max (-1) (min 1 z) * Real.sinh r := by
        intro z
        have hge : -1 ≤ max (-1) (min 1 z) := le_max_left _ _
        have hcm : 0 < Real.cosh r - Real.sinh r := by
          rw [Real.cosh_sub_sinh]
          exact Real.exp_pos (-r)
        nlinarith
      have hψ_cont : Continuous ψ := by
        refine Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
        refine Continuous.log ?_ (fun z => (hpos_arg z).ne')
        exact continuous_const.add
          ((continuous_const.max (continuous_const.min continuous_id)).mul continuous_const)
      have hF_eq_ψ : ∀ R : OrthogonalMat 3, F (R, ε) = ψ ((R⁻¹.1.mulVec v) 0) := by
        intro R
        rw [hF_simp R ε]
        have hdot : ∑ j : Fin 3, w j * (R.1.mulVec (Pi.single 0 1) j) =
            (ε.1 0 0 * s_w) * Real.sinh r * ((R⁻¹.1.mulVec v) 0) := by
          have hRinv : (R⁻¹.1.mulVec v) 0 = ∑ j : Fin 3, R.1 j 0 * v j := by
            change (R.1ᵀ.mulVec v) 0 = _
            simp [Matrix.mulVec, dotProduct]
          rw [hRinv, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mulVec_single_one, Matrix.col_apply, v, Pi.smul_apply, smul_eq_mul]
          have hsq : (ε.1 0 0 * s_w) ^ 2 = 1 := by
            calc (ε.1 0 0 * s_w) ^ 2 = (ε.1 0 0) ^ 2 * s_w ^ 2 := by ring
              _ = 1 := by rw [hε_sq, hs_w_sq, mul_one]
          have hne : Real.sinh r ≠ 0 := hsinh_pos.ne'
          calc w j * R.1 j 0
              = (ε.1 0 0 * s_w) ^ 2 * (w j * R.1 j 0) := by rw [hsq, one_mul]
            _ = (ε.1 0 0 * s_w) * Real.sinh r * (R.1 j 0 * (ε.1 0 0 * s_w / Real.sinh r * w j)) := by
                field_simp [hne]
        have hsum_eq : ∑ j : Fin 3, w j * (R.1.mulVec (Pi.single 0 1) j) + ε.1 0 0 * w₄ =
            (ε.1 0 0 * s_w) * (Real.cosh r + ((R⁻¹.1.mulVec v) 0) * Real.sinh r) := by
          rw [hdot, hcosh_r, ← hs_w_mul]
          have hs_sq : s_w * s_w = 1 := by nlinarith [hs_w_sq]
          calc ε.1 0 0 * s_w * Real.sinh r * (R⁻¹.1.mulVec v) 0 + ε.1 0 0 * w₄
              = ε.1 0 0 * s_w * Real.sinh r * (R⁻¹.1.mulVec v) 0 +
                  ε.1 0 0 * (s_w * s_w) * w₄ := by rw [hs_sq, mul_one]
            _ = ε.1 0 0 * s_w * (s_w * w₄ + (R⁻¹.1.mulVec v) 0 * Real.sinh r) := by ring
        have hle1 : |(R⁻¹.1.mulVec v) 0| ≤ 1 := by
          have hsq : ((R⁻¹.1.mulVec v) 0) ^ 2 ≤ 1 := by
            calc ((R⁻¹.1.mulVec v) 0) ^ 2
                ≤ ∑ i : Fin 3, (R⁻¹.1.mulVec v i) ^ 2 :=
                  Finset.single_le_sum (f := fun i => (R⁻¹.1.mulVec v i) ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
              _ = ∑ i : Fin 3, (v i) ^ 2 := orthogonal3_norm_sq_mulVec R⁻¹ v
              _ = 1 := hv_unit
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have hclamp : max (-1) (min 1 ((R⁻¹.1.mulVec v) 0)) = (R⁻¹.1.mulVec v) 0 := by
          obtain ⟨h1, h2⟩ := abs_le.mp hle1
          rw [min_eq_right h2, max_eq_right h1]
        have hpos_val : 0 < Real.cosh r + (R⁻¹.1.mulVec v) 0 * Real.sinh r := by
          rw [← hclamp]; exact hpos_arg _
        have habs_eq : |∑ j : Fin 3, w j * (R.1.mulVec (Pi.single 0 1) j) + ε.1 0 0 * w₄| =
            Real.cosh r + max (-1) (min 1 ((R⁻¹.1.mulVec v) 0)) * Real.sinh r := by
          rw [hsum_eq, abs_mul, abs_mul, hε_abs, one_mul, hclamp, abs_of_pos hpos_val]
          have hs_abs : |s_w| = 1 := by unfold s_w; split_ifs <;> norm_num
          rw [hs_abs, one_mul]
        simp only [ψ, habs_eq]
      simp_rw [hF_eq_ψ]
      rw [MeasureTheory.integral_inv_eq_self (fun R : OrthogonalMat 3 => ψ ((R.1.mulVec v) 0))]
      rw [integral_orthogonal3_apply_zero v hv_unit ψ hψ_cont]
      let prim : ℝ → ℂ := fun z =>
        ((-Complex.I * (Real.sinh r : ℂ))⁻¹) *
          Complex.exp (-Complex.I * (Real.log (Real.cosh r + z * Real.sinh r) : ℂ))
      have harg_pos : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, 0 < Real.cosh r + z * Real.sinh r := by
        intro z hz
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
        have hcm : 0 < Real.cosh r - Real.sinh r := by
          rw [Real.cosh_sub_sinh]; exact Real.exp_pos (-r)
        nlinarith [hz.1, hz.2]
      have hderiv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt prim (ψ z) z := by
        intro z hz
        have hz' : z ∈ Set.Icc (-1 : ℝ) 1 := by
          rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
        have hposz : 0 < Real.cosh r + z * Real.sinh r := harg_pos z hz
        have h1 : HasDerivAt (fun t : ℝ => Real.cosh r + t * Real.sinh r) (Real.sinh r) z := by
          simpa using ((hasDerivAt_id z).mul_const (Real.sinh r)).const_add (Real.cosh r)
        have h2 : HasDerivAt (fun t : ℝ => Real.log (Real.cosh r + t * Real.sinh r))
            (Real.sinh r / (Real.cosh r + z * Real.sinh r)) z :=
          h1.log hposz.ne'
        have h3 : HasDerivAt (fun t : ℝ => (Real.log (Real.cosh r + t * Real.sinh r) : ℂ))
            ((Real.sinh r / (Real.cosh r + z * Real.sinh r) : ℝ) : ℂ) z :=
          h2.ofReal_comp
        have h4 : HasDerivAt (fun t : ℝ => -Complex.I * (Real.log (Real.cosh r + t * Real.sinh r) : ℂ))
            (-Complex.I * ((Real.sinh r / (Real.cosh r + z * Real.sinh r) : ℝ) : ℂ)) z :=
          h3.const_mul (-Complex.I)
        have h5 : HasDerivAt prim
            ((-Complex.I * (Real.sinh r : ℂ))⁻¹ *
              (Complex.exp (-Complex.I * (Real.log (Real.cosh r + z * Real.sinh r) : ℂ)) *
                (-Complex.I * ((Real.sinh r / (Real.cosh r + z * Real.sinh r) : ℝ) : ℂ)))) z :=
          (h4.cexp).const_mul _
        convert h5 using 1
        have hclamp_z : max (-1) (min 1 z) = z := by
          simp [min_eq_right hz'.2, max_eq_right hz'.1]
        simp only [ψ, hclamp_z]
        have hsh_ne : (Real.sinh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh_pos.ne'
        have hexp_neg : Complex.exp (-(Real.log (Real.cosh r + z * Real.sinh r) : ℂ)) =
            ((Real.cosh r + z * Real.sinh r : ℝ) : ℂ)⁻¹ := by
          rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hposz]
        have hsplit : (-Complex.I - 1) * (Real.log (Real.cosh r + z * Real.sinh r) : ℂ) =
            -Complex.I * (Real.log (Real.cosh r + z * Real.sinh r) : ℂ) +
              -(Real.log (Real.cosh r + z * Real.sinh r) : ℂ) := by ring
        rw [hsplit, Complex.exp_add, hexp_neg, Complex.ofReal_div]
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hden : ((Real.cosh r + z * Real.sinh r : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hposz.ne'
        field_simp [hsh_ne, hI, hden]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hψ_cont.intervalIntegrable _ _)]
      have h1_arg : Real.cosh r + 1 * Real.sinh r = Real.exp r := by
        rw [one_mul, Real.cosh_add_sinh]
      have hm1_arg : Real.cosh r + (-1) * Real.sinh r = Real.exp (-r) := by
        rw [neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]
      simp only [prim, h1_arg, hm1_arg, Real.log_exp]
      have hsin_exp : Complex.exp (-Complex.I * (r : ℂ)) - Complex.exp (-Complex.I * ((-r : ℝ) : ℂ)) =
          -2 * Complex.I * (Real.sin r : ℂ) := by
        rw [Complex.ofReal_sin r, Complex.sin]
        have h1 : -Complex.I * (r : ℂ) = -((r : ℂ) * Complex.I) := by ring
        have h2 : -Complex.I * ((-r : ℝ) : ℂ) = (r : ℂ) * Complex.I := by push_cast; ring
        rw [h1, h2]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hsh_ne : (Real.sinh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh_pos.ne'
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hnotle : ¬ |w₄| ≤ 1 := not_le.mpr hw_gt1
      simp only [sincSinhReal, hnotle, ↓reduceIte]
      rw [Complex.ofReal_div]
      change (1 / 2 : ℂ) *
          (((-Complex.I * (Real.sinh r : ℂ))⁻¹ * Complex.exp (-Complex.I * (r : ℂ))) -
           ((-Complex.I * (Real.sinh r : ℂ))⁻¹ * Complex.exp (-Complex.I * ((-r : ℝ) : ℂ)))) =
        (Real.sin r : ℂ) / (Real.sinh r : ℂ)
      calc (1 / 2 : ℂ) *
            (((-Complex.I * (Real.sinh r : ℂ))⁻¹ * Complex.exp (-Complex.I * (r : ℂ))) -
             ((-Complex.I * (Real.sinh r : ℂ))⁻¹ * Complex.exp (-Complex.I * ((-r : ℝ) : ℂ))))
          = (1 / 2 : ℂ) * ((-Complex.I * (Real.sinh r : ℂ))⁻¹ *
              (Complex.exp (-Complex.I * (r : ℂ)) - Complex.exp (-Complex.I * ((-r : ℝ) : ℂ)))) := by ring
        _ = (1 / 2 : ℂ) * ((-Complex.I * (Real.sinh r : ℂ))⁻¹ * (-2 * Complex.I * (Real.sin r : ℂ))) := by
              rw [hsin_exp]
        _ = (Real.sin r : ℂ) / (Real.sinh r : ℂ) := by
              field_simp [hsh_ne, hI]
  change (∫ ε : OrthogonalMat 1, ∫ R : OrthogonalMat 3, F (R, ε) ∂haarOrthogonal 3 ∂haarOrthogonal 1) =
    (sincSinhReal |w₄| : ℂ)
  simp_rw [hinner]
  simp

private noncomputable def conjEmb31 (R : OrthogonalMat 3) : IndefiniteOrthogonal 3 1 :=
  boost31 Real.pi * maxCompactEmb 3 1 (R, 1) * (boost31 Real.pi)⁻¹

private lemma conjEmb31_continuous : Continuous conjEmb31 :=
  (continuous_const.mul ((maxCompactEmb_continuous 3 1).comp
    (continuous_id.prodMk continuous_const))).mul continuous_const

private lemma boost31_inv (r : ℝ) : (boost31 r)⁻¹ = boost31 (-r) := by
  apply Subtype.ext
  ext i j
  change (sigMatrix 3 1 * (boost31Mat r)ᵀ * sigMatrix 3 1) i j = boost31Mat (-r) i j
  fin_cases i <;> fin_cases j <;>
    simp [boost31Mat, sigMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]

private lemma avg_Hpi_sphericalFn_31_I_eq_zero (g : IndefiniteOrthogonal 3 1) :
    (∫ R : OrthogonalMat 3,
      sphericalFn (by decide : 1 ≤ 3) (fun _ => Complex.I) (conjEmb31 R * g)
      ∂haarOrthogonal 3) = 0 := by
  haveI := haarOrthogonal_isProbability 3
  simp_rw [sphericalFn_31_I]
  let x : Fin 3 ⊕ Fin 1 → ℝ := ((boost31 Real.pi)⁻¹ * g).1.mulVec (Pi.single (Sum.inr 0) 1)
  let x_sp : Fin 3 → ℝ := fun i => x (Sum.inl i)
  let x₄ : ℝ := x (Sum.inr 0)
  have hx_id : x₄ ^ 2 - ∑ i : Fin 3, (x_sp i) ^ 2 = 1 := by
    have h1 : indefInner 3 1 x x = 1 := by
      change indefInner 3 1 (((boost31 Real.pi)⁻¹ * g).1.mulVec (Pi.single (Sum.inr 0) 1))
        (((boost31 Real.pi)⁻¹ * g).1.mulVec (Pi.single (Sum.inr 0) 1)) = 1
      rw [indefInner_mulVec]
      unfold indefInner
      simp [Pi.single_apply]
    simpa [indefInner, x_sp, x₄, sq] using h1
  have hx₄_ge : 1 ≤ |x₄| := by
    have hsq : 1 ≤ x₄ ^ 2 := by
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (x_sp i))]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg x₄]
  have hentry : ∀ R : OrthogonalMat 3,
      (conjEmb31 R * g).1 (Sum.inr 0) (Sum.inr 0) =
        Real.sinh Real.pi * (R.1.mulVec x_sp 0) + Real.cosh Real.pi * x₄ := by
    intro R
    have h1 : (conjEmb31 R * g).1 (Sum.inr 0) (Sum.inr 0) =
        ((conjEmb31 R * g).1.mulVec (Pi.single (Sum.inr 0) 1)) (Sum.inr 0) := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [h1]
    have hassoc : conjEmb31 R * g =
        boost31 Real.pi * (maxCompactEmb 3 1 (R, 1) * ((boost31 Real.pi)⁻¹ * g)) := by
      unfold conjEmb31; group
    rw [hassoc]
    change ((boost31 Real.pi).1 * ((maxCompactEmb 3 1 (R, 1)).1 * ((boost31 Real.pi)⁻¹ * g).1)).mulVec
      (Pi.single (Sum.inr 0) 1) (Sum.inr 0) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change ((boost31Mat Real.pi).mulVec ((Matrix.fromBlocks R.1 0 0 1).mulVec x)) (Sum.inr 0) = _
    have hR : ((Matrix.fromBlocks R.1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec x) (Sum.inl 0) =
        R.1.mulVec x_sp 0 := by
      simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type, x_sp]
    have hR4 : ((Matrix.fromBlocks R.1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec x) (Sum.inr 0) = x₄ := by
      simp [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type, x₄]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one]
    have hb0 : boost31Mat Real.pi (Sum.inr 0) (Sum.inl 0) = Real.sinh Real.pi := rfl
    have hb1 : boost31Mat Real.pi (Sum.inr 0) (Sum.inl 1) = 0 := rfl
    have hb2 : boost31Mat Real.pi (Sum.inr 0) (Sum.inl 2) = 0 := rfl
    have hb3 : boost31Mat Real.pi (Sum.inr 0) (Sum.inr 0) = Real.cosh Real.pi := rfl
    rw [hb0, hb1, hb2, hb3, hR, hR4]
    ring
  rcases eq_or_lt_of_le hx₄_ge with hx_eq1 | hx_gt1
  · have hx_sp0 : x_sp = 0 := by
      have hsum0 : ∑ i : Fin 3, (x_sp i) ^ 2 = 0 := by
        have : x₄ ^ 2 = 1 := by rw [← sq_abs, ← hx_eq1]; norm_num
        linarith
      funext i
      have hle : (x_sp i) ^ 2 ≤ 0 := by
        rw [← hsum0]
        exact Finset.single_le_sum (f := fun j => (x_sp j) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hzero : ∀ R : OrthogonalMat 3,
        (sincSinhReal |(conjEmb31 R * g).1 (Sum.inr 0) (Sum.inr 0)| : ℂ) = 0 := by
      intro R
      rw [hentry R, hx_sp0, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, zero_add,
        abs_mul, abs_of_pos (Real.cosh_pos Real.pi), ← hx_eq1, mul_one]
      have hgt : 1 < Real.cosh Real.pi := by
        rw [← Real.cosh_zero]
        exact Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) Real.pi_pos.le Real.pi_pos
      simp [sincSinhReal, not_le.mpr hgt, Real.arcosh_cosh Real.pi_pos.le, Real.sin_pi]
    simp_rw [hzero]
    simp
  · -- Case |x₄| > 1
    let t : ℝ := Real.arcosh |x₄|
    have ht_pos : 0 < t := by
      have hne : t ≠ 0 := by
        intro h0
        have := (Real.arcosh_eq_zero_iff hx₄_ge).mp h0
        linarith
      exact lt_of_le_of_ne (Real.arcosh_nonneg hx₄_ge) (Ne.symm hne)
    have hcosh_t : Real.cosh t = |x₄| := Real.cosh_arcosh hx₄_ge
    have hsinh_t : Real.sinh t = Real.sqrt (|x₄| ^ 2 - 1) := Real.sinh_arcosh hx₄_ge
    have hsinh_t_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
    have hsinh_pi_pos : 0 < Real.sinh Real.pi := Real.sinh_pos_iff.mpr Real.pi_pos
    have hx_sum : ∑ i : Fin 3, (x_sp i) ^ 2 = Real.sinh t ^ 2 := by
      rw [hsinh_t, Real.sq_sqrt (by nlinarith [hx_gt1]), sq_abs]
      linarith
    let s_x : ℝ := if 0 ≤ x₄ then 1 else -1
    have hs_x_sq : s_x ^ 2 = 1 := by unfold s_x; split_ifs <;> norm_num
    have hs_x_mul : s_x * x₄ = |x₄| := by
      unfold s_x
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    let u : Fin 3 → ℝ := (s_x / Real.sinh t) • x_sp
    have hu_unit : ∑ i : Fin 3, (u i) ^ 2 = 1 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hx_sum, div_pow, hs_x_sq]
      field_simp [hsinh_t_pos.ne']
    have habs_entry : ∀ R : OrthogonalMat 3,
        |(conjEmb31 R * g).1 (Sum.inr 0) (Sum.inr 0)| =
          Real.cosh Real.pi * Real.cosh t + Real.sinh Real.pi * Real.sinh t * (R.1.mulVec u 0) := by
      intro R
      rw [hentry R]
      have hRu : R.1.mulVec x_sp 0 = s_x * Real.sinh t * (R.1.mulVec u 0) := by
        simp only [u, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have hs2 : s_x * s_x = 1 := by nlinarith [hs_x_sq]
        have hne : Real.sinh t ≠ 0 := hsinh_t_pos.ne'
        calc R.1.mulVec x_sp 0 = (s_x * s_x) * R.1.mulVec x_sp 0 := by rw [hs2, one_mul]
          _ = s_x * Real.sinh t * (s_x / Real.sinh t * R.1.mulVec x_sp 0) := by field_simp [hne]
      have hfac : Real.sinh Real.pi * (R.1.mulVec x_sp 0) + Real.cosh Real.pi * x₄ =
          s_x * (Real.cosh Real.pi * Real.cosh t + Real.sinh Real.pi * Real.sinh t * (R.1.mulVec u 0)) := by
        rw [hRu, hcosh_t, ← hs_x_mul]
        have hs2 : s_x * s_x = 1 := by nlinarith [hs_x_sq]
        calc Real.sinh Real.pi * (s_x * Real.sinh t * R.1.mulVec u 0) + Real.cosh Real.pi * x₄
            = Real.sinh Real.pi * (s_x * Real.sinh t * R.1.mulVec u 0) +
                Real.cosh Real.pi * ((s_x * s_x) * x₄) := by rw [hs2, one_mul]
          _ = s_x * (Real.cosh Real.pi * (s_x * x₄) +
                Real.sinh Real.pi * Real.sinh t * R.1.mulVec u 0) := by ring
      have hle1 : |(R.1.mulVec u) 0| ≤ 1 := by
        have hsq : ((R.1.mulVec u) 0) ^ 2 ≤ 1 := by
          calc ((R.1.mulVec u) 0) ^ 2
              ≤ ∑ i : Fin 3, (R.1.mulVec u i) ^ 2 :=
                Finset.single_le_sum (f := fun i => (R.1.mulVec u i) ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
            _ = ∑ i : Fin 3, (u i) ^ 2 := orthogonal3_norm_sq_mulVec R u
            _ = 1 := hu_unit
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hge1 : 1 ≤ Real.cosh Real.pi * Real.cosh t +
          Real.sinh Real.pi * Real.sinh t * (R.1.mulVec u 0) := by
        have h1 : Real.cosh (Real.pi - t) =
            Real.cosh Real.pi * Real.cosh t - Real.sinh Real.pi * Real.sinh t :=
          Real.cosh_sub Real.pi t
        have h2 : 1 ≤ Real.cosh (Real.pi - t) := Real.one_le_cosh _
        have h3 : -1 ≤ (R.1.mulVec u) 0 := (abs_le.mp hle1).1
        nlinarith [mul_pos hsinh_pi_pos hsinh_t_pos]
      rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < Real.cosh Real.pi * Real.cosh t +
          Real.sinh Real.pi * Real.sinh t * (R.1.mulVec u 0))]
      have hs_abs : |s_x| = 1 := by unfold s_x; split_ifs <;> norm_num
      rw [hs_abs, one_mul]
    simp_rw [habs_entry]
    let ψ : ℝ → ℂ := fun z =>
      (sincSinhReal (Real.cosh Real.pi * Real.cosh t + Real.sinh Real.pi * Real.sinh t * z) : ℂ)
    have hψ_cont : Continuous ψ :=
      Complex.continuous_ofReal.comp <| continuous_sincSinhReal.comp <|
        continuous_const.add (continuous_const.mul continuous_id)
    rw [integral_orthogonal3_apply_zero u hu_unit ψ hψ_cont]
    -- Show the real integral ∫ z in (-1)..1, sincSinhReal(cosh π cosh t + sinh π sinh t * z) = 0
    have hreal : (∫ z in (-1 : ℝ)..(1 : ℝ),
        sincSinhReal (Real.cosh Real.pi * Real.cosh t + Real.sinh Real.pi * Real.sinh t * z)) = 0 := by
      let den : ℝ := Real.sinh Real.pi * Real.sinh t
      have hden_pos : 0 < den := mul_pos hsinh_pi_pos hsinh_t_pos
      let γ : ℝ → ℝ := fun s => (Real.cosh s - Real.cosh Real.pi * Real.cosh t) / den
      let γ' : ℝ → ℝ := fun s => Real.sinh s / den
      have hγ_deriv : ∀ s ∈ Set.uIcc |Real.pi - t| (Real.pi + t), HasDerivAt γ (γ' s) s := by
        intro s _
        exact ((Real.hasDerivAt_cosh s).sub_const _).div_const den
      have hγ'_cont : ContinuousOn γ' (Set.uIcc |Real.pi - t| (Real.pi + t)) :=
        (Real.continuous_sinh.div_const den).continuousOn
      have hg_cont : Continuous (fun z : ℝ =>
          sincSinhReal (Real.cosh Real.pi * Real.cosh t + den * z)) :=
        continuous_sincSinhReal.comp (continuous_const.add (continuous_const.mul continuous_id))
      have hcomp := intervalIntegral.integral_comp_mul_deriv hγ_deriv hγ'_cont hg_cont
      have hγ_a : γ |Real.pi - t| = -1 := by
        simp only [γ, Real.cosh_abs, Real.cosh_sub, den]
        field_simp [hden_pos.ne']
        ring
      have hγ_b : γ (Real.pi + t) = 1 := by
        simp only [γ, Real.cosh_add, den]
        field_simp [hden_pos.ne']
        ring
      rw [hγ_a, hγ_b] at hcomp
      rw [← hcomp]
      have hcongr : ∀ s ∈ Set.uIcc |Real.pi - t| (Real.pi + t),
          ((fun z : ℝ => sincSinhReal (Real.cosh Real.pi * Real.cosh t + den * z)) ∘ γ) s * γ' s =
            Real.sin s / den := by
        intro s hs
        dsimp only [Function.comp_apply]
        have hs0 : 0 ≤ s := by
          have hle : |Real.pi - t| ≤ Real.pi + t := by
            rw [abs_le]
            constructor <;> linarith [Real.pi_pos, ht_pos]
          rw [Set.uIcc_of_le hle] at hs
          exact (abs_nonneg _).trans hs.1
        have harg : Real.cosh Real.pi * Real.cosh t + den * γ s = Real.cosh s := by
          simp only [γ]
          field_simp [hden_pos.ne']
          ring
        rw [harg]
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp [sincSinhReal, γ']
        · have hgt1 : 1 < Real.cosh s := by
            rw [← Real.cosh_zero]
            exact Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) hs_pos.le hs_pos
          have hsh_ne : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs_pos).ne'
          simp only [sincSinhReal, not_le.mpr hgt1, ↓reduceIte, Real.arcosh_cosh hs_pos.le, γ']
          field_simp [hsh_ne, hden_pos.ne']
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_div,
        integral_sin]
      have hcos_eq : Real.cos |Real.pi - t| = Real.cos (Real.pi + t) := by
        rw [Real.cos_abs, Real.cos_pi_sub, add_comm Real.pi t, Real.cos_add_pi]
      rw [hcos_eq, sub_self, zero_div]
    have hcomplex : (∫ z in (-1 : ℝ)..(1 : ℝ), ψ z) = 0 := by
      change (∫ z in (-1 : ℝ)..(1 : ℝ),
        ((sincSinhReal (Real.cosh Real.pi * Real.cosh t +
          Real.sinh Real.pi * Real.sinh t * z) : ℝ) : ℂ)) = 0
      rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
    rw [hcomplex, mul_zero]

private lemma orbit31_boosted_eq (r : ℝ) :
    orbit31 (boostedVec31 r) = { x : Fin 3 ⊕ Fin 1 → ℝ | indefInner 3 1 x x = 1 } := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    change indefInner 3 1 (g.1.mulVec ((boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1)))
      (g.1.mulVec ((boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1))) = 1
    rw [indefInner_mulVec, indefInner_mulVec]
    unfold indefInner
    simp [Pi.single_apply]
  · intro hx
    -- Suffices to find g₀ with g₀ · e_{inr 0} = x, then take g = g₀ * (boost31 r)⁻¹
    have hex0 : ∃ g₀ : IndefiniteOrthogonal 3 1, g₀.1.mulVec (Pi.single (Sum.inr 0) 1) = x := by
      let x_sp : Fin 3 → ℝ := fun i => x (Sum.inl i)
      let x₄ : ℝ := x (Sum.inr 0)
      have hx_id : x₄ ^ 2 - ∑ i : Fin 3, (x_sp i) ^ 2 = 1 := by
        simpa [indefInner, x_sp, x₄, sq] using hx
      have hx₄_ge : 1 ≤ |x₄| := by
        have hsq : 1 ≤ x₄ ^ 2 := by
          linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (x_sp i))]
        rw [← sq_abs] at hsq
        nlinarith [abs_nonneg x₄]
      let s_x : ℝ := if 0 ≤ x₄ then 1 else -1
      have hs_sq : s_x ^ 2 = 1 := by unfold s_x; split_ifs <;> norm_num
      let epsMat : OrthogonalMat 1 :=
        ⟨Matrix.of fun _ _ => s_x, by
          ext i j; fin_cases i; fin_cases j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
            ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          nlinarith [hs_sq]⟩
      rcases eq_or_lt_of_le hx₄_ge with hx_eq1 | hx_gt1
      · have hx_sp0 : ∀ i : Fin 3, x_sp i = 0 := by
          have hsum0 : ∑ i : Fin 3, (x_sp i) ^ 2 = 0 := by
            have : x₄ ^ 2 = 1 := by rw [← sq_abs, ← hx_eq1]; norm_num
            linarith
          intro i
          have hle : (x_sp i) ^ 2 ≤ 0 := by
            rw [← hsum0]
            exact Finset.single_le_sum (f := fun j => (x_sp j) ^ 2) (fun _ _ => sq_nonneg _)
              (Finset.mem_univ i)
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
        refine ⟨maxCompactEmb 3 1 (1, epsMat), ?_⟩
        funext p
        rw [maxCompactEmb_val]
        cases p with
        | inl i =>
          have := hx_sp0 i
          simpa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.fromBlocks, x_sp] using this.symm
        | inr j =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.fromBlocks_apply₂₂,
            epsMat, Matrix.of_apply, s_x]
          split_ifs with h
          · calc (1 : ℝ) = |x₄| := hx_eq1
              _ = x₄ := abs_of_nonneg h
          · have hneg : -x₄ = 1 := by rw [← abs_of_neg (not_le.mp h)]; exact hx_eq1.symm
            change (-1 : ℝ) = x₄
            linarith
      · let t : ℝ := Real.arcosh |x₄|
        have hcosh_t : Real.cosh t = |x₄| := Real.cosh_arcosh hx₄_ge
        have hsinh_t : Real.sinh t = Real.sqrt (|x₄| ^ 2 - 1) := Real.sinh_arcosh hx₄_ge
        have hsinh_pos : 0 < Real.sinh t :=
          Real.sinh_pos_iff.mpr (lt_of_le_of_ne (Real.arcosh_nonneg hx₄_ge) (by
            intro h0; have := (Real.arcosh_eq_zero_iff hx₄_ge).mp h0.symm; linarith))
        let u : Fin 3 → ℝ := (Real.sinh t)⁻¹ • x_sp
        have hu : ∑ i : Fin 3, (u i) ^ 2 = 1 := by
          simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
          have hsum : ∑ i : Fin 3, (x_sp i) ^ 2 = Real.sinh t ^ 2 := by
            rw [hsinh_t, Real.sq_sqrt (by nlinarith [hx_gt1]), sq_abs]; linarith
          rw [hsum]
          field_simp [hsinh_pos.ne']
        obtain ⟨Q, hQ⟩ := exists_orthogonal3_mulVec_eq u hu
        refine ⟨maxCompactEmb 3 1 (Q, epsMat) * boost31 t, ?_⟩
        change ((Matrix.fromBlocks Q.1 0 0 epsMat.1) * boost31Mat t).mulVec
          (Pi.single (Sum.inr 0) 1) = x
        rw [← Matrix.mulVec_mulVec]
        funext p
        cases p with
        | inl i =>
          have h1 : ((Matrix.fromBlocks Q.1 0 0 epsMat.1).mulVec
              ((boost31Mat t).mulVec (Pi.single (Sum.inr 0) 1))) (Sum.inl i) =
              Real.sinh t * (Q.1.mulVec (Pi.single 0 1) i) := by
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
              Matrix.fromBlocks, boost31Mat, Matrix.mulVec_single_one, Matrix.col_apply]
            simp [mul_comm]
          rw [h1, hQ]
          simp only [u, Pi.smul_apply, smul_eq_mul, x_sp]
          field_simp [hsinh_pos.ne']
        | inr j =>
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have h1 : ((Matrix.fromBlocks Q.1 0 0 epsMat.1).mulVec
              ((boost31Mat t).mulVec (Pi.single (Sum.inr 0) 1))) (Sum.inr 0) =
              s_x * Real.cosh t := by
            simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks,
              boost31Mat, Matrix.mulVec_single_one, Matrix.col_apply, epsMat]
          rw [h1, hcosh_t]
          simp only [s_x, x₄]
          split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]
    obtain ⟨g₀, hg₀⟩ := hex0
    refine ⟨g₀ * (boost31 r)⁻¹, ?_⟩
    change (g₀.1 * (boost31 r)⁻¹.1).mulVec ((boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1)) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hmul : (boost31 r)⁻¹.1 * (boost31 r).1 = 1 := by
      change ((boost31 r)⁻¹ * boost31 r).1 = 1
      rw [inv_mul_cancel]; rfl
    rw [hmul, Matrix.mul_one, hg₀]

private lemma stab31_boosted_eq (r : ℝ) :
    stab31 (boostedVec31 r) =
      Set.range (fun R : OrthogonalMat 3 =>
        boost31 r * maxCompactEmb 3 1 (R, 1) * (boost31 r)⁻¹) := by
  ext g
  constructor
  · intro hg
    have hg' : g.1.mulVec ((boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1)) =
        (boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1) := hg
    have hconj : (boost31 r)⁻¹ * g * boost31 r ∈ frameStab 3 1 := by
      funext j
      fin_cases j
      change (((boost31 r)⁻¹ * g * boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1)) =
        Pi.single (Sum.inr 0) 1
      calc (((boost31 r)⁻¹ * g * boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1))
          = (boost31 r)⁻¹.1.mulVec (g.1.mulVec ((boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1))) := by
            change ((boost31 r)⁻¹.1 * g.1 * (boost31 r).1).mulVec _ = _
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (boost31 r)⁻¹.1.mulVec ((boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1)) := by
            rw [hg']
        _ = ((boost31 r)⁻¹ * boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1) :=
            Matrix.mulVec_mulVec _ _ _
        _ = Pi.single (Sum.inr 0) 1 := by
            rw [inv_mul_cancel, indef_one_val, Matrix.one_mulVec]
    rw [frameStab_eq] at hconj
    obtain ⟨R, hR⟩ := hconj
    dsimp only at hR
    refine ⟨R, ?_⟩
    calc boost31 r * maxCompactEmb 3 1 (R, 1) * (boost31 r)⁻¹
        = boost31 r * ((boost31 r)⁻¹ * g * boost31 r) * (boost31 r)⁻¹ := by rw [hR]
      _ = g := by group
  · rintro ⟨R, rfl⟩
    change ((boost31 r * maxCompactEmb 3 1 (R, 1) * (boost31 r)⁻¹).1.mulVec (boostedVec31 r)) =
      boostedVec31 r
    have h1 : (boost31 r * maxCompactEmb 3 1 (R, 1) * (boost31 r)⁻¹).1.mulVec (boostedVec31 r) =
        (boost31 r).1.mulVec ((maxCompactEmb 3 1 (R, 1)).1.mulVec (Pi.single (Sum.inr 0) 1)) := by
      unfold boostedVec31
      rw [Matrix.mulVec_mulVec]
      have hassoc : (boost31 r * maxCompactEmb 3 1 (R, 1) * (boost31 r)⁻¹) * boost31 r =
          boost31 r * maxCompactEmb 3 1 (R, 1) := by group
      change ((boost31 r * maxCompactEmb 3 1 (R, 1) * (boost31 r)⁻¹) * boost31 r).1.mulVec _ = _
      rw [hassoc, indef_mul_val]
      exact (Matrix.mulVec_mulVec _ _ _).symm
    rw [h1]
    have hfix : (maxCompactEmb 3 1 (R, 1)).1.mulVec (Pi.single (Sum.inr 0) 1) =
        Pi.single (Sum.inr 0) 1 := by
      have hm : maxCompactEmb 3 1 (R, 1) ∈ frameStab 3 1 := by
        rw [frameStab_eq]; exact ⟨R, rfl⟩
      exact congrFun hm 0
    rw [hfix]
    rfl

private lemma part2 :
    orbit31 (boostedVec31 Real.pi) =
        { x : Fin 3 ⊕ Fin 1 → ℝ | indefInner 3 1 x x = 1 } ∧
      IsCompact (stab31 (boostedVec31 Real.pi)) ∧
      ∀ (μ : Measure (IndefiniteOrthogonal 3 1)) [Measure.IsHaarMeasure μ]
        (s : orbit31 (boostedVec31 Real.pi) → ℂ),
        Continuous s → HasCompactSupport s →
        Integrable (fun g : IndefiniteOrthogonal 3 1 =>
          s ⟨g⁻¹.1.mulVec (boostedVec31 Real.pi), ⟨g⁻¹, rfl⟩⟩ *
            sphericalFn (by decide : 1 ≤ 3) (fun _ => Complex.I) g) μ ∧
        (∫ g : IndefiniteOrthogonal 3 1,
          s ⟨g⁻¹.1.mulVec (boostedVec31 Real.pi), ⟨g⁻¹, rfl⟩⟩ *
            sphericalFn (by decide : 1 ≤ 3) (fun _ => Complex.I) g ∂μ) = 0 := by
  haveI := haarOrthogonal_isProbability 3
  refine ⟨orbit31_boosted_eq Real.pi, ?_, ?_⟩
  · rw [stab31_boosted_eq Real.pi]
    change IsCompact (Set.range conjEmb31)
    rw [← Set.image_univ]
    exact isCompact_univ.image conjEmb31_continuous
  · intro μ _ s hs_cont hs_supp
    let q : IndefiniteOrthogonal 3 1 → orbit31 (boostedVec31 Real.pi) :=
      fun g => ⟨g⁻¹.1.mulVec (boostedVec31 Real.pi), ⟨g⁻¹, rfl⟩⟩
    have hq_cont : Continuous q := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun p => ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finset_sum _ fun r _ => ?_
      exact (continuous_matrix_entry (continuous_indef_val.comp continuous_inv) p r).mul
        continuous_const
    let F : IndefiniteOrthogonal 3 1 → ℂ := fun g => s (q g)
    have hF_cont : Continuous F := hs_cont.comp hq_cont
    have hF_supp : HasCompactSupport F := by
      let K_amb : Set (Fin 3 ⊕ Fin 1 → ℝ) := Subtype.val '' tsupport s
      have hK_amb : IsCompact K_amb := hs_supp.isCompact.image continuous_subtype_val
      let K_frame : Set (Fin 1 → Fin 3 ⊕ Fin 1 → ℝ) := (fun v _ => v) '' K_amb
      have hK_frame : IsCompact K_frame := hK_amb.image (continuous_pi fun _ => continuous_id)
      have hK_g : IsCompact
          { h : IndefiniteOrthogonal 3 1 | frameAction h⁻¹ (baseFrame 3 1) ∈ K_frame } :=
        frameAction_proper hK_frame
      have hK_shift : IsCompact
          ((fun h : IndefiniteOrthogonal 3 1 => boost31 Real.pi * h) ''
            { h : IndefiniteOrthogonal 3 1 | frameAction h⁻¹ (baseFrame 3 1) ∈ K_frame }) :=
        hK_g.image (continuous_mul_left _)
      refine HasCompactSupport.of_support_subset_isCompact hK_shift ?_
      intro g hg
      have hqs : q g ∈ tsupport s := subset_tsupport s hg
      refine ⟨(boost31 Real.pi)⁻¹ * g, ?_, by group⟩
      refine ⟨(q g).1, ⟨q g, hqs, rfl⟩, ?_⟩
      funext j
      fin_cases j
      change (q g).1 = (((boost31 Real.pi)⁻¹ * g)⁻¹).1.mulVec (Pi.single (Sum.inr 0) 1)
      have hinv : ((boost31 Real.pi)⁻¹ * g)⁻¹ = g⁻¹ * boost31 Real.pi := by group
      rw [hinv]
      change g⁻¹.1.mulVec ((boost31 Real.pi).1.mulVec (Pi.single (Sum.inr 0) 1)) =
        (g⁻¹.1 * (boost31 Real.pi).1).mulVec (Pi.single (Sum.inr 0) 1)
      exact Matrix.mulVec_mulVec _ _ _
    let φ : IndefiniteOrthogonal 3 1 → ℂ :=
      sphericalFn (by decide : 1 ≤ 3) (fun _ => Complex.I)
    have hφ_cont : Continuous φ :=
      (sphericalFn_continuous (by decide : 1 ≤ 3)).comp (continuous_const.prodMk continuous_id)
    have hprod_cont : Continuous (fun g => F g * φ g) := hF_cont.mul hφ_cont
    have hprod_supp : HasCompactSupport (fun g => F g * φ g) := by
      refine HasCompactSupport.of_support_subset_isCompact hF_supp.isCompact ?_
      intro g hg
      apply subset_tsupport F
      intro hFg
      apply hg
      simp [hFg]
    have hprod_int : Integrable (fun g => F g * φ g) μ :=
      hprod_cont.integrable_of_hasCompactSupport hprod_supp
    refine ⟨hprod_int, ?_⟩
    have hF_inv : ∀ (R : OrthogonalMat 3) (g : IndefiniteOrthogonal 3 1),
        F (conjEmb31 R * g) = F g := by
      intro R g
      have hstab : conjEmb31 R ∈ stab31 (boostedVec31 Real.pi) := by
        rw [stab31_boosted_eq Real.pi]; exact ⟨R, rfl⟩
      have hstab_inv : (conjEmb31 R)⁻¹.1.mulVec (boostedVec31 Real.pi) = boostedVec31 Real.pi := by
        calc (conjEmb31 R)⁻¹.1.mulVec (boostedVec31 Real.pi)
            = (conjEmb31 R)⁻¹.1.mulVec ((conjEmb31 R).1.mulVec (boostedVec31 Real.pi)) := by
              rw [hstab]
          _ = ((conjEmb31 R)⁻¹ * conjEmb31 R).1.mulVec (boostedVec31 Real.pi) :=
              Matrix.mulVec_mulVec _ _ _
          _ = boostedVec31 Real.pi := by
              rw [inv_mul_cancel, indef_one_val, Matrix.one_mulVec]
      simp only [F, q]
      congr 1
      apply Subtype.ext
      change (conjEmb31 R * g)⁻¹.1.mulVec (boostedVec31 Real.pi) =
        g⁻¹.1.mulVec (boostedVec31 Real.pi)
      rw [_root_.mul_inv_rev]
      change (g⁻¹.1 * (conjEmb31 R)⁻¹.1).mulVec (boostedVec31 Real.pi) = _
      rw [← Matrix.mulVec_mulVec, hstab_inv]
    have hshift : ∀ R : OrthogonalMat 3,
        (∫ g, F g * φ g ∂μ) = ∫ g, F g * φ (conjEmb31 R * g) ∂μ := by
      intro R
      rw [← MeasureTheory.integral_mul_left_eq_self (fun g => F g * φ g) (conjEmb31 R)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      dsimp only
      rw [hF_inv R g]
    have havg : (∫ g, F g * φ g ∂μ) =
        ∫ R : OrthogonalMat 3, ∫ g : IndefiniteOrthogonal 3 1,
          F g * φ (conjEmb31 R * g) ∂μ ∂haarOrthogonal 3 := by
      simp_rw [← hshift]
      simp
    rw [havg]
    -- Joint integrability on O(3) × O(3, 1) (continuous with compact support)
    let J : OrthogonalMat 3 × IndefiniteOrthogonal 3 1 → ℂ :=
      fun p => F p.2 * φ (conjEmb31 p.1 * p.2)
    have hJ_cont : Continuous J :=
      (hF_cont.comp continuous_snd).mul
        (hφ_cont.comp ((conjEmb31_continuous.comp continuous_fst).mul continuous_snd))
    have hJ_supp : HasCompactSupport J := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ.prod hF_supp.isCompact) ?_
      rintro ⟨R, g⟩ hne
      refine ⟨Set.mem_univ R, subset_tsupport F ?_⟩
      intro hFg
      apply hne
      simp [J, hFg]
    have hJ_int : Integrable J ((haarOrthogonal 3).prod μ) :=
      hJ_cont.integrable_of_hasCompactSupport hJ_supp
    rw [MeasureTheory.integral_integral_swap hJ_int]
    have hinner0 : ∀ g : IndefiniteOrthogonal 3 1,
        (∫ R : OrthogonalMat 3, F g * φ (conjEmb31 R * g) ∂haarOrthogonal 3) = 0 := by
      intro g
      rw [MeasureTheory.integral_const_mul, avg_Hpi_sphericalFn_31_I_eq_zero g, mul_zero]
    simp [hinner0]

/-! ### Section 7: Noncompact stabilizer obstruction and Proof of Part 3 -/

private lemma not_integrable_of_noncompact_stabilizer
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] (H : Subgroup G)
    (hH_closed : IsClosed (H : Set G)) (hH_noncomp : ¬ IsCompact (H : Set G))
    (F : G → ℂ) (hF_cont : Continuous F) (hF_inv : ∀ h ∈ H, ∀ g : G, F (h * g) = F g)
    (hF_ne : ∃ g : G, F g ≠ 0) :
    ¬ Integrable F μ := by
  intro hF_int
  obtain ⟨g₀, hg₀⟩ := hF_ne
  let ε : ℝ := ‖F g₀‖ / 2
  have hε_pos : 0 < ε := half_pos (norm_pos_iff.mpr hg₀)
  let E : Set G := { g : G | ε < ‖F g‖ }
  have hE_open : IsOpen E := isOpen_lt continuous_const hF_cont.norm
  have hg₀E : g₀ ∈ E := by
    change ‖F g₀‖ / 2 < ‖F g₀‖
    linarith [norm_pos_iff.mpr hg₀]
  obtain ⟨K₀, hK₀_comp, hK₀_int, hK₀_sub⟩ := exists_compact_subset hE_open hg₀E
  have hK₀_pos : 0 < μ K₀ := by
    have hint_open : IsOpen (interior K₀) := isOpen_interior
    have hint_ne : (interior K₀).Nonempty := ⟨g₀, hK₀_int⟩
    exact (hint_open.measure_pos μ hint_ne).trans_le (measure_mono interior_subset)
  have hK₀_lt : μ K₀ < ⊤ := hK₀_comp.measure_lt_top
  have hstep : ∀ s : Finset G, ∃ h : G, h ∈ H ∧ ∀ a ∈ s, ∀ x ∈ K₀, ∀ y ∈ K₀, h * x ≠ a * y := by
    intro s
    let KK : Set G := (fun p : G × G => p.1 * p.2⁻¹) '' (K₀ ×ˢ K₀)
    have hKK_comp : IsCompact KK :=
      (hK₀_comp.prod hK₀_comp).image (continuous_fst.mul (continuous_snd.inv))
    let B : Set G := ⋃ a ∈ s, (fun z => a * z) '' KK
    have hB_comp : IsCompact B :=
      s.isCompact_biUnion fun a _ => hKK_comp.image (continuous_mul_left a)
    have hnot_sub : ¬ ((H : Set G) ⊆ B) := fun hsub =>
      hH_noncomp (hB_comp.of_isClosed_subset hH_closed hsub)
    obtain ⟨h, hhH, hhB⟩ := Set.not_subset.mp hnot_sub
    refine ⟨h, hhH, fun a ha x hx y hy heq => hhB ?_⟩
    refine Set.mem_biUnion ha ⟨y * x⁻¹, ⟨(y, x), ⟨hy, hx⟩, rfl⟩, ?_⟩
    calc a * (y * x⁻¹) = (a * y) * x⁻¹ := (mul_assoc a y x⁻¹).symm
      _ = (h * x) * x⁻¹ := by rw [heq]
      _ = h := mul_inv_cancel_right h x
  have hseq_exists : ∃ h : ℕ → G, (∀ n, h n ∈ H) ∧
      Pairwise (fun i j => Disjoint ((fun x => h i * x) '' K₀) ((fun x => h j * x) '' K₀)) := by
    classical
    let chooseNext : List G → G := fun l =>
      Classical.choose (hstep l.toFinset)
    have hchoose_spec : ∀ l : List G,
        chooseNext l ∈ H ∧ ∀ a ∈ l, ∀ x ∈ K₀, ∀ y ∈ K₀, chooseNext l * x ≠ a * y := by
      intro l
      have hc := Classical.choose_spec (hstep l.toFinset)
      exact ⟨hc.1, fun a ha => hc.2 a (List.mem_toFinset.mpr ha)⟩
    let build : ℕ → List G := Nat.rec [] (fun _ l => chooseNext l :: l)
    let h : ℕ → G := fun n => chooseNext (build n)
    have hmem_build : ∀ i j, i < j → h i ∈ build j := by
      intro i j hij
      induction j with
      | zero => omega
      | succ j ih =>
        change h i ∈ chooseNext (build j) :: build j
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
        · exact List.mem_cons_of_mem _ (ih hlt)
        · exact List.mem_cons_self
    refine ⟨h, fun n => (hchoose_spec (build n)).1, ?_⟩
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hchoose_spec (build j)).2 (h i) (hmem_build i j hlt) y hy x hx heq
    · exact (hchoose_spec (build i)).2 (h j) (hmem_build j i hgt) x hx y hy heq.symm
  obtain ⟨h, hhH, hdisj⟩ := hseq_exists
  -- Each translate h n • K₀ is measurable, contained in E, and has measure μ K₀
  have hmeas_tr : ∀ n, MeasurableSet ((fun x => h n * x) '' K₀) := fun n =>
    (hK₀_comp.image (continuous_mul_left (h n))).measurableSet
  have hsub_E : ∀ n, (fun x => h n * x) '' K₀ ⊆ E := by
    rintro n _ ⟨x, hx, rfl⟩
    change ε < ‖F (h n * x)‖
    rw [hF_inv (h n) (hhH n) x]
    exact hK₀_sub hx
  have hmeas_eq : ∀ n, μ ((fun x => h n * x) '' K₀) = μ K₀ := by
    intro n
    have heq : (fun x => h n * x) '' K₀ = (fun x => (h n)⁻¹ * x) ⁻¹' K₀ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [inv_mul_cancel_left] using hx
      · intro hy
        exact ⟨(h n)⁻¹ * y, hy, mul_inv_cancel_left (h n) y⟩
    rw [heq, MeasureTheory.measure_preimage_mul]
  have hE_inf : μ E = ⊤ := by
    have hge : ∀ N : ℕ, (N : ENNReal) * μ K₀ ≤ μ E := by
      intro N
      have hdisj_fin : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
          (fun n => (fun x => h n * x) '' K₀) :=
        fun i _ j _ hij => hdisj hij
      calc (N : ENNReal) * μ K₀
          = ∑ n ∈ Finset.range N, μ ((fun x => h n * x) '' K₀) := by
            simp [hmeas_eq]
        _ = μ (⋃ n ∈ Finset.range N, (fun x => h n * x) '' K₀) :=
            (measure_biUnion_finset hdisj_fin (fun n _ => hmeas_tr n)).symm
        _ ≤ μ E := measure_mono (Set.iUnion₂_subset fun n _ => hsub_E n)
    rw [eq_top_iff]
    by_contra hlt
    have hne : μ E ≠ ⊤ := fun h => hlt (le_of_eq h.symm)
    obtain ⟨N, hN⟩ := exists_nat_gt ((μ E).toReal / (μ K₀).toReal)
    have hK_real_pos : 0 < (μ K₀).toReal := ENNReal.toReal_pos hK₀_pos.ne' hK₀_lt.ne
    have h1 := hge N
    have h2 : (N : ℝ) * (μ K₀).toReal ≤ (μ E).toReal := by
      have hto := ENNReal.toReal_mono hne h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
    have h3 : (μ E).toReal < (N : ℝ) * (μ K₀).toReal := (div_lt_iff₀ hK_real_pos).mp hN
    linarith
  -- Contradicts Integrable F μ via Markov inequality
  have hmarkov : ENNReal.ofReal ε * μ E ≤ ∫⁻ g, ‖F g‖ₑ ∂μ := by
    calc ENNReal.ofReal ε * μ E
        ≤ ENNReal.ofReal ε * μ { g : G | ENNReal.ofReal ε ≤ ‖F g‖ₑ } := by
          gcongr
          intro g hg
          change ε < ‖F g‖ at hg
          change ENNReal.ofReal ε ≤ ‖F g‖ₑ
          rw [← ofReal_norm_eq_enorm]
          exact ENNReal.ofReal_le_ofReal hg.le
      _ ≤ ∫⁻ g, ‖F g‖ₑ ∂μ :=
          MeasureTheory.mul_meas_ge_le_lintegral₀ hF_cont.aestronglyMeasurable.enorm _
  rw [hE_inf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε_pos).ne'] at hmarkov
  exact not_lt_of_ge hmarkov hF_int.2

private lemma orbit31_spacelike_eq :
    orbit31 spacelikeVec31 = { x : Fin 3 ⊕ Fin 1 → ℝ | indefInner 3 1 x x = -1 } := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    change indefInner 3 1 (g.1.mulVec spacelikeVec31) (g.1.mulVec spacelikeVec31) = -1
    rw [indefInner_mulVec]
    unfold indefInner spacelikeVec31
    simp [Pi.single_apply]
  · intro hx
    let x_sp : Fin 3 → ℝ := fun i => x (Sum.inl i)
    let x₄ : ℝ := x (Sum.inr 0)
    have hx_id : ∑ i : Fin 3, (x_sp i) ^ 2 = 1 + x₄ ^ 2 := by
      have : x₄ ^ 2 - ∑ i : Fin 3, (x_sp i) ^ 2 = -1 := by
        simpa [indefInner, x_sp, x₄, sq] using hx
      linarith
    let t : ℝ := Real.arsinh x₄
    have hsinh_t : Real.sinh t = x₄ := Real.sinh_arsinh x₄
    have hcosh_t : Real.cosh t = Real.sqrt (1 + x₄ ^ 2) := by
      rw [Real.cosh_arsinh, add_comm]
    have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
    let u : Fin 3 → ℝ := (Real.cosh t)⁻¹ • x_sp
    have hu : ∑ i : Fin 3, (u i) ^ 2 = 1 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hx_id]
      have hsq : Real.cosh t ^ 2 = 1 + x₄ ^ 2 := by
        rw [hcosh_t, Real.sq_sqrt (by positivity)]
      rw [← hsq]
      field_simp [hcosh_pos.ne']
    obtain ⟨Q, hQ⟩ := exists_orthogonal3_mulVec_eq u hu
    refine ⟨maxCompactEmb 3 1 (Q, 1) * boost31 t, ?_⟩
    change ((Matrix.fromBlocks Q.1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) * boost31Mat t).mulVec
      spacelikeVec31 = x
    rw [← Matrix.mulVec_mulVec]
    funext p
    cases p with
    | inl i =>
      have h1 : ((Matrix.fromBlocks Q.1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec
          ((boost31Mat t).mulVec spacelikeVec31)) (Sum.inl i) =
          Real.cosh t * (Q.1.mulVec (Pi.single 0 1) i) := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          Matrix.fromBlocks, boost31Mat, spacelikeVec31, Matrix.mulVec_single_one, Matrix.col_apply]
        simp [mul_comm]
      rw [h1, hQ]
      simp only [u, Pi.smul_apply, smul_eq_mul, x_sp]
      field_simp [hcosh_pos.ne']
    | inr j =>
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have h1 : ((Matrix.fromBlocks Q.1 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).mulVec
          ((boost31Mat t).mulVec spacelikeVec31)) (Sum.inr 0) = Real.sinh t := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
          Matrix.fromBlocks, boost31Mat, spacelikeVec31, Matrix.mulVec_single_one, Matrix.col_apply]
      rw [h1, hsinh_t]

private noncomputable def boost14Mat (r : ℝ) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl 0, Sum.inl 0 => 1
    | Sum.inl 1, Sum.inl 1 => Real.cosh r
    | Sum.inl 1, Sum.inr 0 => Real.sinh r
    | Sum.inr 0, Sum.inl 1 => Real.sinh r
    | Sum.inr 0, Sum.inr 0 => Real.cosh r
    | Sum.inl 2, Sum.inl 2 => 1
    | _, _ => 0

private noncomputable def boost14 (r : ℝ) : IndefiniteOrthogonal 3 1 :=
  ⟨boost14Mat r, by
    ext i j
    have hcs : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
    fin_cases i <;> fin_cases j <;>
      simp [boost14Mat, sigMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three] <;>
      nlinarith⟩

private lemma stab31_spacelike_closed_noncompact :
    IsClosed (stab31 spacelikeVec31) ∧ ¬ IsCompact (stab31 spacelikeVec31) := by
  have hcont_act : Continuous (fun g : IndefiniteOrthogonal 3 1 => g.1.mulVec spacelikeVec31) := by
    refine continuous_pi fun p => ?_
    simp only [spacelikeVec31, Matrix.mulVec_single_one, Matrix.col_apply]
    exact continuous_matrix_entry continuous_indef_val p (Sum.inl 0)
  refine ⟨isClosed_eq hcont_act continuous_const, ?_⟩
  intro hcomp
  have hcont_entry : Continuous (fun g : IndefiniteOrthogonal 3 1 => g.1 (Sum.inr 0) (Sum.inr 0)) :=
    continuous_matrix_entry continuous_indef_val (Sum.inr 0) (Sum.inr 0)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_entry.continuousOn
  have hmem : ∀ r : ℝ, boost14 r ∈ stab31 spacelikeVec31 := by
    intro r
    funext p
    fin_cases p <;>
      simp [boost14, boost14Mat, spacelikeVec31, Matrix.mulVec_single_one, Matrix.col_apply]
  have hle : Real.cosh (max B 0 + 1) ≤ B := by
    have h1 := hB (boost14 (max B 0 + 1)) (hmem (max B 0 + 1))
    have h2 : (boost14 (max B 0 + 1)).1 (Sum.inr 0) (Sum.inr 0) = Real.cosh (max B 0 + 1) := rfl
    rw [h2, Real.norm_of_nonneg (Real.cosh_pos _).le] at h1
    exact h1
  have hgt : max B 0 + 1 < Real.cosh (max B 0 + 1) := by
    have hpos : 0 < Real.exp (-(max B 0 + 1)) := Real.exp_pos _
    rw [Real.cosh_eq]
    have hexp2 : 2 * (max B 0 + 1) < Real.exp (max B 0 + 1) + Real.exp (-(max B 0 + 1)) := by
      have h4 : (max B 0 + 1) ^ 2 / 2 + (max B 0 + 1) + 1 ≤ Real.exp (max B 0 + 1) := by
        have ht : 0 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
        have := Real.sum_le_exp_of_nonneg ht 3
        simp [Finset.sum_range_succ, Nat.factorial] at this
        linarith
      nlinarith [le_max_right B 0]
    linarith
  linarith [le_max_left B 0]

private lemma sphericalFn_31_neg_one (g : IndefiniteOrthogonal 3 1) :
    sphericalFn (by decide : 1 ≤ 3) (fun _ => (-1 : ℂ)) g = 1 := by
  haveI := haarMaxCompact_isProbability 3 1
  unfold sphericalFn
  have hrho : rhoVec 3 1 0 = 1 := by unfold rhoVec; norm_num
  have hconst : ∀ k : MaxCompact 3 1,
      Complex.exp (∑ j : Fin 1,
        (-(-1 : ℂ) - (rhoVec 3 1 j : ℂ)) *
          (iwasawaH (by decide : 1 ≤ 3) (g * maxCompactEmb 3 1 k) j : ℂ)) = 1 := by
    intro k
    simp [hrho]
  simp_rw [hconst]
  simp

private lemma part3 :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
        (μ : Measure G) [Measure.IsHaarMeasure μ] (H : Subgroup G),
        IsClosed (H : Set G) → ¬ IsCompact (H : Set G) →
        ∀ (F : G → ℂ), Continuous F → (∀ h ∈ H, ∀ g : G, F (h * g) = F g) →
          (∃ g : G, F g ≠ 0) → ¬ Integrable F μ) ∧
      orbit31 spacelikeVec31 =
        { x : Fin 3 ⊕ Fin 1 → ℝ | indefInner 3 1 x x = -1 } ∧
      IsClosed (stab31 spacelikeVec31) ∧
      ¬ IsCompact (stab31 spacelikeVec31) ∧
      (∀ g : IndefiniteOrthogonal 3 1,
        sphericalFn (by decide : 1 ≤ 3) (fun _ => (-1 : ℂ)) g = 1) ∧
      ∀ (μ : Measure (IndefiniteOrthogonal 3 1)) [Measure.IsHaarMeasure μ]
        (s : orbit31 spacelikeVec31 → ℂ),
        Continuous s → (∃ x, s x ≠ 0) →
        ¬ Integrable (fun g : IndefiniteOrthogonal 3 1 =>
          s ⟨g⁻¹.1.mulVec spacelikeVec31, ⟨g⁻¹, rfl⟩⟩ *
            sphericalFn (by decide : 1 ≤ 3) (fun _ => (-1 : ℂ)) g) μ := by
  refine ⟨not_integrable_of_noncompact_stabilizer, orbit31_spacelike_eq,
    stab31_spacelike_closed_noncompact.1, stab31_spacelike_closed_noncompact.2,
    sphericalFn_31_neg_one, ?_⟩
  intro μ _ s hs_cont ⟨⟨x, hx_orb⟩, hsx⟩
  let H : Subgroup (IndefiniteOrthogonal 3 1) :=
    { carrier := stab31 spacelikeVec31
      mul_mem' := fun {a b} ha hb => by
        change (a.1 * b.1).mulVec spacelikeVec31 = spacelikeVec31
        rw [← Matrix.mulVec_mulVec, hb, ha]
      one_mem' := by
        change (1 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ).mulVec spacelikeVec31 = spacelikeVec31
        exact Matrix.one_mulVec _
      inv_mem' := fun {a} ha => by
        change a⁻¹.1.mulVec spacelikeVec31 = spacelikeVec31
        calc a⁻¹.1.mulVec spacelikeVec31
            = a⁻¹.1.mulVec (a.1.mulVec spacelikeVec31) := by rw [ha]
          _ = (a⁻¹ * a).1.mulVec spacelikeVec31 := Matrix.mulVec_mulVec _ _ _
          _ = spacelikeVec31 := by
            rw [inv_mul_cancel, indef_one_val, Matrix.one_mulVec] }
  let F : IndefiniteOrthogonal 3 1 → ℂ := fun g =>
    s ⟨g⁻¹.1.mulVec spacelikeVec31, ⟨g⁻¹, rfl⟩⟩ *
      sphericalFn (by decide : 1 ≤ 3) (fun _ => (-1 : ℂ)) g
  have hF_eq : ∀ g : IndefiniteOrthogonal 3 1,
      F g = s ⟨g⁻¹.1.mulVec spacelikeVec31, ⟨g⁻¹, rfl⟩⟩ := fun g => by
    simp [F, sphericalFn_31_neg_one]
  have hF_cont : Continuous F := by
    have hfun : F = fun g => s ⟨g⁻¹.1.mulVec spacelikeVec31, ⟨g⁻¹, rfl⟩⟩ := funext hF_eq
    rw [hfun]
    refine hs_cont.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun p => ?_
    simp only [spacelikeVec31, Matrix.mulVec_single_one, Matrix.col_apply]
    exact continuous_matrix_entry (continuous_indef_val.comp continuous_inv) p (Sum.inl 0)
  have hF_inv : ∀ h ∈ H, ∀ g : IndefiniteOrthogonal 3 1, F (h * g) = F g := by
    intro h hh g
    rw [hF_eq, hF_eq]
    congr 1
    apply Subtype.ext
    have hh_inv : h⁻¹.1.mulVec spacelikeVec31 = spacelikeVec31 := H.inv_mem hh
    change (h * g)⁻¹.1.mulVec spacelikeVec31 = g⁻¹.1.mulVec spacelikeVec31
    rw [_root_.mul_inv_rev]
    change (g⁻¹.1 * h⁻¹.1).mulVec spacelikeVec31 = _
    rw [← Matrix.mulVec_mulVec, hh_inv]
  have hF_ne : ∃ g : IndefiniteOrthogonal 3 1, F g ≠ 0 := by
    obtain ⟨g, rfl⟩ := hx_orb
    refine ⟨g⁻¹, ?_⟩
    rw [hF_eq]
    simpa using hsx
  exact not_integrable_of_noncompact_stabilizer (IndefiniteOrthogonal 3 1) μ H
    stab31_spacelike_closed_noncompact.1 stab31_spacelike_closed_noncompact.2
    F hF_cont hF_inv hF_ne

end OMA.S_mo_478187.Proof

theorem OMA.solution : type_of% @OMA.S_mo_478187.main :=
  ⟨OMA.S_mo_478187.Proof.part1, OMA.S_mo_478187.Proof.part2, OMA.S_mo_478187.Proof.part3⟩
