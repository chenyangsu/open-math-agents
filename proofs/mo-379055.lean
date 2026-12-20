import OMAStatements.S_mo_379055

/-!
# Proof of MathOverflow 379055

Complete formal verification of `OMA.S_mo_379055.main`:
1. Exact compilation of arbitrary combinatorial algebraic-structure specifications (`AlgSpec`)
   to finite coordinate polynomial systems (`compileSpecReal` over `ℝ` and `compileSpecComplex`
   over `ℂ`).
2. Certified rational grid-search algorithm (`gridSearch`) with exact coverage at every
   resolution and eventual localization into every open neighborhood of the exact solution
   variety (including singular, positive-dimensional, and empty varieties).
3. Fundamental limitations:
   - Exponential grid size `(2 * R * (m + 1) + 1) ^ n` (`d ^ 3` real and `2 * d ^ 3` complex
     coordinates for `d`-dimensional associative algebras).
   - Non-zero-residual false positives at every resolution and tolerance (both over `ℝ` via
     `f ∘ f + q • id = 0` and over `ℂ` via `f = 0, f = q • id`).
   - Continuous `GL` basis-change invariance for arbitrary specifications and infinite bounded
     `GL(d)` gauge orbits of unital commutative associative algebras for every `d ≥ 2`, `R ≥ 1`.
-/

namespace OMA.P_mo_379055

open OMA.S_mo_379055

/-! ### Section 1: Tensor basis multi-indices and list enumeration -/

private lemma mem_tensorIdxList {s : ℕ} (dims : Fin s → ℕ) :
    ∀ (w : List (Fin s)) (x : TensorIdx dims w), x ∈ tensorIdxList dims w
  | [], () => by simp [tensorIdxList]
  | a :: w, (i, rest) => by
      simp only [tensorIdxList, List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, rest, mem_tensorIdxList dims w rest, rfl⟩

private lemma nodup_tensorIdxList {s : ℕ} (dims : Fin s → ℕ) :
    ∀ (w : List (Fin s)), (tensorIdxList dims w).Nodup
  | [] => by simp [tensorIdxList]
  | a :: w => by
      simp only [tensorIdxList]
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => (nodup_tensorIdxList dims w).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      refine (List.nodup_finRange (dims a)).pairwise_of_forall_ne fun i _ j _ hij => ?_
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact hij (Prod.mk.inj h).1.symm

private lemma sum_tensorIdxList {s : ℕ} (dims : Fin s → ℕ) {M : Type*} [AddCommMonoid M]
    (w : List (Fin s)) (f : TensorIdx dims w → M) :
    ((tensorIdxList dims w).map f).sum = ∑ x : TensorIdx dims w, f x := by
  have hnodup := nodup_tensorIdxList dims w
  have htoFinset : (tensorIdxList dims w).toFinset = Finset.univ := by
    ext x
    simp [mem_tensorIdxList dims w x]
  rw [← htoFinset, List.sum_toFinset f hnodup]

private lemma splitIdx_appendIdx {s : ℕ} (dims : Fin s → ℕ) :
    ∀ (u₁ u₂ : List (Fin s)) (x : TensorIdx dims u₁) (y : TensorIdx dims u₂),
      splitIdx dims u₁ u₂ (appendIdx dims u₁ u₂ x y) = (x, y)
  | [], _, (), _ => rfl
  | _ :: u₁, u₂, (i, rest), y => by
      simp only [appendIdx, splitIdx, splitIdx_appendIdx dims u₁ u₂ rest y]

private lemma appendIdx_splitIdx {s : ℕ} (dims : Fin s → ℕ) :
    ∀ (u₁ u₂ : List (Fin s)) (z : TensorIdx dims (u₁ ++ u₂)),
      appendIdx dims u₁ u₂ (splitIdx dims u₁ u₂ z).1 (splitIdx dims u₁ u₂ z).2 = z
  | [], _, _ => rfl
  | _ :: u₁, u₂, (i, rest) => by
      simp only [splitIdx, appendIdx, appendIdx_splitIdx dims u₁ u₂ rest]

private def splitIdxEquiv {s : ℕ} (dims : Fin s → ℕ) (u₁ u₂ : List (Fin s)) :
    TensorIdx dims (u₁ ++ u₂) ≃ TensorIdx dims u₁ × TensorIdx dims u₂ where
  toFun := splitIdx dims u₁ u₂
  invFun := fun p => appendIdx dims u₁ u₂ p.1 p.2
  left_inv := appendIdx_splitIdx dims u₁ u₂
  right_inv := fun ⟨x, y⟩ => splitIdx_appendIdx dims u₁ u₂ x y

/-! ### Section 2: `PolyExpr` evaluation, continuity, and certified bounds -/

private lemma evalQ_cast {n : ℕ} (p : PolyExpr n) (x : Fin n → ℚ) :
    ((p.evalQ x : ℚ) : ℝ) = p.evalR (fun i => (x i : ℝ)) := by
  induction p with
  | const q => rfl
  | var i => rfl
  | add p q ihp ihq => simp [PolyExpr.evalQ, PolyExpr.evalR, ihp, ihq]
  | sub p q ihp ihq => simp [PolyExpr.evalQ, PolyExpr.evalR, ihp, ihq]
  | mul p q ihp ihq => simp [PolyExpr.evalQ, PolyExpr.evalR, ihp, ihq]

private lemma evalR_polySum {n : ℕ} (ls : List (PolyExpr n)) (x : Fin n → ℝ) :
    (polySum ls).evalR x = (ls.map fun p => p.evalR x).sum := by
  induction ls with
  | nil => simp [polySum, PolyExpr.evalR]
  | cons p ps ih => simp [polySum, PolyExpr.evalR, ih]

private lemma evalR_cPolySum {n : ℕ} (ls : List (PolyExpr n × PolyExpr n)) (x : Fin n → ℝ) :
    (cPolySum ls).1.evalR x = (ls.map fun p => p.1.evalR x).sum ∧
    (cPolySum ls).2.evalR x = (ls.map fun p => p.2.evalR x).sum := by
  induction ls with
  | nil => simp [cPolySum, PolyExpr.evalR]
  | cons p ps ih =>
      simp [cPolySum, cPolyAdd, PolyExpr.evalR, ih.1, ih.2]

private lemma valBound_nonneg {n : ℕ} (R : ℕ) (p : PolyExpr n) : 0 ≤ p.valBound R := by
  induction p with
  | const q => exact abs_nonneg q
  | var _ => exact Nat.cast_nonneg R
  | add _ _ ihp ihq => exact add_nonneg ihp ihq
  | sub _ _ ihp ihq => exact add_nonneg ihp ihq
  | mul _ _ ihp ihq => exact mul_nonneg ihp ihq

private lemma lipBound_nonneg {n : ℕ} (R : ℕ) (p : PolyExpr n) : 0 ≤ p.lipBound R := by
  induction p with
  | const _ => exact le_rfl
  | var _ => exact zero_le_one
  | add _ _ ihp ihq => exact add_nonneg ihp ihq
  | sub _ _ ihp ihq => exact add_nonneg ihp ihq
  | mul p q ihp ihq =>
      exact add_nonneg (mul_nonneg ihp (valBound_nonneg R q)) (mul_nonneg (valBound_nonneg R p) ihq)

private lemma abs_evalR_le_valBound {n R : ℕ} (p : PolyExpr n) {x : Fin n → ℝ}
    (hx : x ∈ Box n R) : |p.evalR x| ≤ (p.valBound R : ℝ) := by
  induction p with
  | const q =>
      simp [PolyExpr.evalR, PolyExpr.valBound]
  | var i =>
      simpa [PolyExpr.evalR, PolyExpr.valBound] using hx i
  | add p q ihp ihq =>
      simp only [PolyExpr.evalR, PolyExpr.valBound, Rat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add ihp ihq)
  | sub p q ihp ihq =>
      simp only [PolyExpr.evalR, PolyExpr.valBound, Rat.cast_add]
      exact (abs_sub _ _).trans (add_le_add ihp ihq)
  | mul p q ihp ihq =>
      simp only [PolyExpr.evalR, PolyExpr.valBound, Rat.cast_mul, abs_mul]
      exact mul_le_mul ihp ihq (abs_nonneg _) (by exact_mod_cast valBound_nonneg R p)

private lemma abs_evalR_sub_le_lipBound {n R : ℕ} (p : PolyExpr n) {x y : Fin n → ℝ} {δ : ℝ}
    (hx : x ∈ Box n R) (hy : y ∈ Box n R) (hxy : ∀ i : Fin n, |x i - y i| ≤ δ) (hδ : 0 ≤ δ) :
    |p.evalR x - p.evalR y| ≤ (p.lipBound R : ℝ) * δ := by
  induction p with
  | const q =>
      simp [PolyExpr.evalR, PolyExpr.lipBound]
  | var i =>
      simpa [PolyExpr.evalR, PolyExpr.lipBound] using hxy i
  | add p q ihp ihq =>
      simp only [PolyExpr.evalR, PolyExpr.lipBound, Rat.cast_add]
      have h1 : p.evalR x + q.evalR x - (p.evalR y + q.evalR y) =
          (p.evalR x - p.evalR y) + (q.evalR x - q.evalR y) := by ring
      rw [h1, add_mul]
      exact (abs_add_le _ _).trans (add_le_add ihp ihq)
  | sub p q ihp ihq =>
      simp only [PolyExpr.evalR, PolyExpr.lipBound, Rat.cast_add]
      have h1 : p.evalR x - q.evalR x - (p.evalR y - q.evalR y) =
          (p.evalR x - p.evalR y) - (q.evalR x - q.evalR y) := by ring
      rw [h1, add_mul]
      exact (abs_sub _ _).trans (add_le_add ihp ihq)
  | mul p q ihp ihq =>
      simp only [PolyExpr.evalR, PolyExpr.lipBound, Rat.cast_add, Rat.cast_mul]
      have h1 : p.evalR x * q.evalR x - p.evalR y * q.evalR y =
          (p.evalR x - p.evalR y) * q.evalR x + p.evalR y * (q.evalR x - q.evalR y) := by ring
      rw [h1]
      have hqx := abs_evalR_le_valBound q hx
      have hpy := abs_evalR_le_valBound p hy
      have hlp : (0 : ℝ) ≤ (p.lipBound R : ℝ) := by exact_mod_cast lipBound_nonneg R p
      have hvp : (0 : ℝ) ≤ (p.valBound R : ℝ) := by exact_mod_cast valBound_nonneg R p
      have hterm1 : |(p.evalR x - p.evalR y) * q.evalR x| ≤
          (p.lipBound R : ℝ) * δ * (q.valBound R : ℝ) := by
        rw [abs_mul]
        exact mul_le_mul ihp hqx (abs_nonneg _) (mul_nonneg hlp hδ)
      have hterm2 : |p.evalR y * (q.evalR x - q.evalR y)| ≤
          (p.valBound R : ℝ) * ((q.lipBound R : ℝ) * δ) := by
        rw [abs_mul]
        exact mul_le_mul hpy ihq (abs_nonneg _) hvp
      calc |(p.evalR x - p.evalR y) * q.evalR x + p.evalR y * (q.evalR x - q.evalR y)|
          ≤ |(p.evalR x - p.evalR y) * q.evalR x| + |p.evalR y * (q.evalR x - q.evalR y)| :=
            abs_add_le _ _
        _ ≤ (p.lipBound R : ℝ) * δ * (q.valBound R : ℝ) +
            (p.valBound R : ℝ) * ((q.lipBound R : ℝ) * δ) := add_le_add hterm1 hterm2
        _ = ((p.lipBound R : ℝ) * (q.valBound R : ℝ) +
            (p.valBound R : ℝ) * (q.lipBound R : ℝ)) * δ := by ring

private lemma continuous_evalR {n : ℕ} (p : PolyExpr n) :
    Continuous (fun x : Fin n → ℝ => p.evalR x) := by
  induction p with
  | const q => exact continuous_const
  | var i => exact continuous_apply i
  | add _ _ ihp ihq => exact ihp.add ihq
  | sub _ _ ihp ihq => exact ihp.sub ihq
  | mul _ _ ihp ihq => exact ihp.mul ihq

/-! ### Section 3: Exact compilation of real and complex combinatorial specifications -/

private def realOpsEntry {sig : AlgSignature} (ops : OpFamily sig ℝ)
    (p : Σ k : Fin sig.numOps,
      TensorIdx sig.dims (sig.opType k).cod × TensorIdx sig.dims (sig.opType k).dom) : ℝ :=
  ops p.1 p.2.1 p.2.2

private def complexOpsEntry {sig : AlgSignature} (ops : OpFamily sig ℂ)
    (p : Σ k : Fin sig.numOps,
      TensorIdx sig.dims (sig.opType k).cod × TensorIdx sig.dims (sig.opType k).dom) : ℂ :=
  ops p.1 p.2.1 p.2.2

private lemma realOpsToVec_apply (sig : AlgSignature) (ops : OpFamily sig ℝ)
    (k : Fin sig.numOps) (r : TensorIdx sig.dims (sig.opType k).cod)
    (c : TensorIdx sig.dims (sig.opType k).dom) :
    realOpsToVec sig ops (sigCoordEquiv sig ⟨k, r, c⟩) = ops k r c := by
  change realOpsEntry ops ((sigCoordEquiv sig).symm (sigCoordEquiv sig ⟨k, r, c⟩)) =
    realOpsEntry ops ⟨k, r, c⟩
  rw [Equiv.symm_apply_apply]

private lemma complexOpsToVec_apply_re (sig : AlgSignature) (ops : OpFamily sig ℂ)
    (k : Fin sig.numOps) (r : TensorIdx sig.dims (sig.opType k).cod)
    (c : TensorIdx sig.dims (sig.opType k).dom) :
    complexOpsToVec sig ops (complexIndexRe sig k r c) = (ops k r c).re := by
  dsimp only [complexOpsToVec, complexIndexRe]
  rw [Equiv.symm_apply_apply]
  simp only [↓reduceIte]
  change (complexOpsEntry ops ((sigCoordEquiv sig).symm (sigCoordEquiv sig ⟨k, r, c⟩))).re =
    (complexOpsEntry ops ⟨k, r, c⟩).re
  rw [Equiv.symm_apply_apply]

private lemma complexOpsToVec_apply_im (sig : AlgSignature) (ops : OpFamily sig ℂ)
    (k : Fin sig.numOps) (r : TensorIdx sig.dims (sig.opType k).cod)
    (c : TensorIdx sig.dims (sig.opType k).dom) :
    complexOpsToVec sig ops (complexIndexIm sig k r c) = (ops k r c).im := by
  dsimp only [complexOpsToVec, complexIndexIm]
  rw [Equiv.symm_apply_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte]
  change (complexOpsEntry ops ((sigCoordEquiv sig).symm (sigCoordEquiv sig ⟨k, r, c⟩))).im =
    (complexOpsEntry ops ⟨k, r, c⟩).im
  rw [Equiv.symm_apply_apply]

private lemma realVecToOps_realOpsToVec (sig : AlgSignature) (ops : OpFamily sig ℝ) :
    realVecToOps sig (realOpsToVec sig ops) = ops := by
  funext k r c
  exact realOpsToVec_apply sig ops k r c

private lemma realOpsToVec_realVecToOps (sig : AlgSignature)
    (x : Fin (realCoordCount sig) → ℝ) :
    realOpsToVec sig (realVecToOps sig x) = x := by
  funext idx
  simp [realOpsToVec, realVecToOps]

private lemma complexVecToOps_complexOpsToVec (sig : AlgSignature) (ops : OpFamily sig ℂ) :
    complexVecToOps sig (complexOpsToVec sig ops) = ops := by
  funext k r c
  apply Complex.ext
  · exact complexOpsToVec_apply_re sig ops k r c
  · exact complexOpsToVec_apply_im sig ops k r c

private lemma complexOpsToVec_complexVecToOps (sig : AlgSignature)
    (x : Fin (complexCoordCount sig) → ℝ) :
    complexOpsToVec sig (complexVecToOps sig x) = x := by
  funext idx
  dsimp only [complexOpsToVec, complexVecToOps]
  rcases h : finProdFinEquiv.symm idx with ⟨b, j⟩
  have hidx : finProdFinEquiv (b, j) = idx := by
    rw [← h, Equiv.apply_symm_apply]
  have hsig : sigCoordEquiv sig
      ⟨((sigCoordEquiv sig).symm j).1, (((sigCoordEquiv sig).symm j).2.1,
        ((sigCoordEquiv sig).symm j).2.2)⟩ = j :=
    Equiv.apply_symm_apply (sigCoordEquiv sig) j
  fin_cases b
  · simp only [Fin.zero_eta, ↓reduceIte, complexIndexRe, hsig]
    exact congrArg x hidx
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, complexIndexIm, hsig]
    exact congrArg x hidx

private lemma evalR_compileDiagramReal {sig : AlgSignature} (ops : OpFamily sig ℝ) :
    ∀ {u v : List (Fin sig.numSorts)} (e : DiagramExpr sig u v)
      (r : TensorIdx sig.dims v) (c : TensorIdx sig.dims u),
      (compileDiagramReal e r c).evalR (realOpsToVec sig ops) = evalDiagram ops e r c
  | _, _, .gen k, r, c => by
      simpa [compileDiagramReal, PolyExpr.evalR, evalDiagram] using
        realOpsToVec_apply sig ops k r c
  | _, _, .id _, r, c => by
      by_cases h : r = c <;> simp [compileDiagramReal, evalDiagram, PolyExpr.evalR, Matrix.one_apply, h]
  | _, _, .swap a b, r, c => by
      by_cases h : r.1 = c.2.1 ∧ r.2.1 = c.1 <;>
        simp [compileDiagramReal, evalDiagram, swapMat, PolyExpr.evalR, h]
  | _, _, .zero _ _, r, c => by
      simp [compileDiagramReal, evalDiagram, PolyExpr.evalR]
  | _, _, .comp f g, r, c => by
      simp only [compileDiagramReal, evalDiagram, evalR_polySum, List.map_map, Matrix.mul_apply]
      have hfun : (fun k => (PolyExpr.mul (compileDiagramReal f r k) (compileDiagramReal g k c)).evalR
          (realOpsToVec sig ops)) =
          (fun k => evalDiagram ops f r k * evalDiagram ops g k c) := by
        funext k
        simp [PolyExpr.evalR, evalR_compileDiagramReal ops f r k, evalR_compileDiagramReal ops g k c]
      simpa [Function.comp_def, hfun] using
        sum_tensorIdxList sig.dims _ (fun k => evalDiagram ops f r k * evalDiagram ops g k c)
  | _, _, .tensor f g, r, c => by
      simp [compileDiagramReal, evalDiagram, tensorMat, PolyExpr.evalR,
        evalR_compileDiagramReal ops f, evalR_compileDiagramReal ops g]
  | _, _, .add f g, r, c => by
      simp [compileDiagramReal, evalDiagram, PolyExpr.evalR,
        evalR_compileDiagramReal ops f r c, evalR_compileDiagramReal ops g r c]
  | _, _, .sub f g, r, c => by
      simp [compileDiagramReal, evalDiagram, PolyExpr.evalR,
        evalR_compileDiagramReal ops f r c, evalR_compileDiagramReal ops g r c]
  | _, _, .qsmul q f, r, c => by
      simp [compileDiagramReal, evalDiagram, PolyExpr.evalR, evalR_compileDiagramReal ops f r c]

private lemma satisfiesSpec_iff_compileSpecReal (spec : AlgSpec) (ops : OpFamily spec.sig ℝ) :
    SatisfiesSpec spec ops ↔
      ∀ p ∈ compileSpecReal spec, p.evalR (realOpsToVec spec.sig ops) = 0 := by
  constructor
  · intro h p hp
    simp only [compileSpecReal, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨eq, heq, r, _, c, _, rfl⟩
    simp only [PolyExpr.evalR, evalR_compileDiagramReal, h eq heq, sub_self]
  · intro h eq heq
    ext r c
    have hmem : PolyExpr.sub (compileDiagramReal eq.lhs r c) (compileDiagramReal eq.rhs r c) ∈
        compileSpecReal spec := by
      simp only [compileSpecReal, List.mem_flatMap, List.mem_map]
      exact ⟨eq, heq, r, mem_tensorIdxList _ _ r, c, mem_tensorIdxList _ _ c, rfl⟩
    have h0 := h _ hmem
    simp only [PolyExpr.evalR, evalR_compileDiagramReal] at h0
    exact sub_eq_zero.mp h0

private lemma evalR_compileDiagramComplex {sig : AlgSignature} (ops : OpFamily sig ℂ) :
    ∀ {u v : List (Fin sig.numSorts)} (e : DiagramExpr sig u v)
      (r : TensorIdx sig.dims v) (c : TensorIdx sig.dims u),
      (compileDiagramComplex e r c).1.evalR (complexOpsToVec sig ops) =
        (evalDiagram ops e r c).re ∧
      (compileDiagramComplex e r c).2.evalR (complexOpsToVec sig ops) =
        (evalDiagram ops e r c).im
  | _, _, .gen k, r, c => by
      exact ⟨by simpa [compileDiagramComplex, PolyExpr.evalR, evalDiagram] using
          complexOpsToVec_apply_re sig ops k r c,
        by simpa [compileDiagramComplex, PolyExpr.evalR, evalDiagram] using
          complexOpsToVec_apply_im sig ops k r c⟩
  | _, _, .id _, r, c => by
      by_cases h : r = c <;>
        simp [compileDiagramComplex, evalDiagram, PolyExpr.evalR, Matrix.one_apply, h]
  | _, _, .swap a b, r, c => by
      by_cases h : r.1 = c.2.1 ∧ r.2.1 = c.1 <;>
        simp [compileDiagramComplex, evalDiagram, swapMat, PolyExpr.evalR, h]
  | _, _, .zero _ _, r, c => by
      simp [compileDiagramComplex, evalDiagram, PolyExpr.evalR]
  | _, _, .comp f g, r, c => by
      simp only [compileDiagramComplex, evalDiagram, Matrix.mul_apply, Complex.re_sum,
        Complex.im_sum]
      have hsum := evalR_cPolySum
        ((tensorIdxList sig.dims _).map fun k =>
          cPolyMul (compileDiagramComplex f r k) (compileDiagramComplex g k c))
        (complexOpsToVec sig ops)
      constructor
      · rw [hsum.1, List.map_map]
        have hfun : (fun k => (cPolyMul (compileDiagramComplex f r k)
            (compileDiagramComplex g k c)).1.evalR (complexOpsToVec sig ops)) =
            (fun k => (evalDiagram ops f r k * evalDiagram ops g k c).re) := by
          funext k
          have hf := evalR_compileDiagramComplex ops f r k
          have hg := evalR_compileDiagramComplex ops g k c
          simp [cPolyMul, PolyExpr.evalR, Complex.mul_re, hf.1, hf.2, hg.1, hg.2]
        simpa [Function.comp_def, hfun] using
          sum_tensorIdxList sig.dims _ (fun k => (evalDiagram ops f r k * evalDiagram ops g k c).re)
      · rw [hsum.2, List.map_map]
        have hfun : (fun k => (cPolyMul (compileDiagramComplex f r k)
            (compileDiagramComplex g k c)).2.evalR (complexOpsToVec sig ops)) =
            (fun k => (evalDiagram ops f r k * evalDiagram ops g k c).im) := by
          funext k
          have hf := evalR_compileDiagramComplex ops f r k
          have hg := evalR_compileDiagramComplex ops g k c
          simp [cPolyMul, PolyExpr.evalR, Complex.mul_im, hf.1, hf.2, hg.1, hg.2]
        simpa [Function.comp_def, hfun] using
          sum_tensorIdxList sig.dims _ (fun k => (evalDiagram ops f r k * evalDiagram ops g k c).im)
  | _, _, .tensor f g, r, c => by
      have hf := evalR_compileDiagramComplex ops f (splitIdx sig.dims _ _ r).1
        (splitIdx sig.dims _ _ c).1
      have hg := evalR_compileDiagramComplex ops g (splitIdx sig.dims _ _ r).2
        (splitIdx sig.dims _ _ c).2
      constructor <;>
        simp [compileDiagramComplex, evalDiagram, tensorMat, cPolyMul, PolyExpr.evalR,
          Complex.mul_re, Complex.mul_im, hf.1, hf.2, hg.1, hg.2]
  | _, _, .add f g, r, c => by
      have hf := evalR_compileDiagramComplex ops f r c
      have hg := evalR_compileDiagramComplex ops g r c
      simp [compileDiagramComplex, evalDiagram, cPolyAdd, PolyExpr.evalR, hf.1, hf.2, hg.1, hg.2]
  | _, _, .sub f g, r, c => by
      have hf := evalR_compileDiagramComplex ops f r c
      have hg := evalR_compileDiagramComplex ops g r c
      simp [compileDiagramComplex, evalDiagram, cPolySub, PolyExpr.evalR, hf.1, hf.2, hg.1, hg.2]
  | _, _, .qsmul q f, r, c => by
      have hf := evalR_compileDiagramComplex ops f r c
      simp [compileDiagramComplex, evalDiagram, PolyExpr.evalR, hf.1, hf.2]

private lemma satisfiesSpec_iff_compileSpecComplex (spec : AlgSpec) (ops : OpFamily spec.sig ℂ) :
    SatisfiesSpec spec ops ↔
      ∀ p ∈ compileSpecComplex spec, p.evalR (complexOpsToVec spec.sig ops) = 0 := by
  constructor
  · intro h p hp
    simp only [compileSpecComplex, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨eq, heq, r, _, c, _, rfl | rfl⟩
    · have hL := (evalR_compileDiagramComplex ops eq.lhs r c).1
      have hR := (evalR_compileDiagramComplex ops eq.rhs r c).1
      simp [PolyExpr.evalR, hL, hR, h eq heq]
    · have hL := (evalR_compileDiagramComplex ops eq.lhs r c).2
      have hR := (evalR_compileDiagramComplex ops eq.rhs r c).2
      simp [PolyExpr.evalR, hL, hR, h eq heq]
  · intro h eq heq
    ext r c
    have hmemRe : PolyExpr.sub (compileDiagramComplex eq.lhs r c).1
        (compileDiagramComplex eq.rhs r c).1 ∈ compileSpecComplex spec := by
      simp only [compileSpecComplex, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨eq, heq, r, mem_tensorIdxList _ _ r, c, mem_tensorIdxList _ _ c, Or.inl rfl⟩
    have hmemIm : PolyExpr.sub (compileDiagramComplex eq.lhs r c).2
        (compileDiagramComplex eq.rhs r c).2 ∈ compileSpecComplex spec := by
      simp only [compileSpecComplex, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨eq, heq, r, mem_tensorIdxList _ _ r, c, mem_tensorIdxList _ _ c, Or.inr rfl⟩
    have hre := h _ hmemRe
    have him := h _ hmemIm
    simp only [PolyExpr.evalR, (evalR_compileDiagramComplex ops eq.lhs r c).1,
      (evalR_compileDiagramComplex ops eq.rhs r c).1,
      (evalR_compileDiagramComplex ops eq.lhs r c).2,
      (evalR_compileDiagramComplex ops eq.rhs r c).2] at hre him
    exact Complex.ext (sub_eq_zero.mp hre) (sub_eq_zero.mp him)

/-! ### Section 4: Certified rational grid search — coverage and eventual localization -/

private lemma abs_gridCoord1D_le (R m : ℕ) (j : Fin (2 * R * (m + 1) + 1)) :
    |(gridCoord1D R m j : ℝ)| ≤ (R : ℝ) := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hjle : (j.val : ℝ) ≤ (2 * R * (m + 1) : ℕ) := by
    exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hcast : (gridCoord1D R m j : ℝ) =
      ((j.val : ℝ) - ((R * (m + 1) : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
    simp [gridCoord1D]
  rw [hcast, abs_le]
  constructor
  · rw [le_div_iff₀ hm]
    have h0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
    push_cast
    nlinarith
  · rw [div_le_iff₀ hm]
    push_cast at hjle ⊢
    nlinarith

private lemma gridPointR_mem_box (n R m : ℕ) (idx : GridIndex n R m) :
    gridPointR n R m idx ∈ Box n R :=
  fun i => abs_gridCoord1D_le R m (idx i)

private lemma exists_gridCoord1D_close (R m : ℕ) {t : ℝ} (ht : |t| ≤ (R : ℝ)) :
    ∃ j : Fin (2 * R * (m + 1) + 1),
      |t - (gridCoord1D R m j : ℝ)| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set u : ℝ := t * ((m + 1 : ℕ) : ℝ)
  set k : ℤ := ⌊u⌋
  have ht_bounds := abs_le.mp ht
  have hu_lo : ((-((R * (m + 1) : ℕ) : ℤ) : ℤ) : ℝ) ≤ u := by
    dsimp only [u]
    push_cast
    nlinarith [ht_bounds.1]
  have hu_hi : u ≤ (((R * (m + 1) : ℕ) : ℤ) : ℝ) := by
    dsimp only [u]
    push_cast
    nlinarith [ht_bounds.2]
  have hk_lo : -((R * (m + 1) : ℕ) : ℤ) ≤ k := Int.le_floor.mpr hu_lo
  have hk_hi : k ≤ ((R * (m + 1) : ℕ) : ℤ) := by
    have : (k : ℝ) ≤ (((R * (m + 1) : ℕ) : ℤ) : ℝ) := (Int.floor_le u).trans hu_hi
    exact_mod_cast this
  have hnonneg : 0 ≤ k + ((R * (m + 1) : ℕ) : ℤ) := by omega
  set jval : ℕ := (k + ((R * (m + 1) : ℕ) : ℤ)).toNat
  have hjval_cast : (jval : ℤ) = k + ((R * (m + 1) : ℕ) : ℤ) := Int.toNat_of_nonneg hnonneg
  have hjlt : jval < 2 * R * (m + 1) + 1 := by
    have h1 : (jval : ℤ) ≤ 2 * ((R * (m + 1) : ℕ) : ℤ) := by omega
    have h2 : jval ≤ 2 * (R * (m + 1)) := by exact_mod_cast h1
    rw [mul_assoc]
    omega
  refine ⟨⟨jval, hjlt⟩, ?_⟩
  have hgrid : (gridCoord1D R m ⟨jval, hjlt⟩ : ℝ) = (k : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    simp only [gridCoord1D]
    have hz : (((jval : ℤ) : ℚ) - (((R * (m + 1) : ℕ) : ℤ) : ℚ)) = (k : ℚ) := by
      exact_mod_cast (by omega : (jval : ℤ) - ((R * (m + 1) : ℕ) : ℤ) = k)
    rw [hz]
    simp
  rw [hgrid]
  have hdiff : t - (k : ℝ) / ((m + 1 : ℕ) : ℝ) = (u - (k : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
    have hmne : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm
    dsimp only [u]
    field_simp [hmne]
  rw [hdiff, abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ (le_of_lt hm)
  have hfl : (k : ℝ) ≤ u := Int.floor_le u
  have hlt : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
  rw [abs_of_nonneg (sub_nonneg.mpr hfl)]
  linarith

private lemma gridSearch_coverage (n R m : ℕ) (sys : List (PolyExpr n)) (x : Fin n → ℝ)
    (hx : x ∈ SolSet sys R) :
    ∃ idx ∈ gridSearch sys R m,
      ∀ i : Fin n, |x i - gridPointR n R m idx i| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
  have hchoice : ∀ i : Fin n, ∃ j : Fin (2 * R * (m + 1) + 1),
      |x i - (gridCoord1D R m j : ℝ)| ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
    fun i => exists_gridCoord1D_close R m (hx.1 i)
  choose idx hidx using hchoice
  refine ⟨idx, ?_, hidx⟩
  simp only [gridSearch, Finset.mem_filter, Finset.mem_univ, true_and, gridAccepts, List.all_eq_true,
    decide_eq_true_eq]
  intro p hp
  have hδ : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
  have hlip := abs_evalR_sub_le_lipBound p (gridPointR_mem_box n R m idx) hx.1
    (fun i => by simpa only [gridPointR, gridPoint, abs_sub_comm] using hidx i) hδ
  rw [hx.2 p hp, sub_zero] at hlip
  have hcast : ((|p.evalQ (gridPoint n R m idx)| : ℚ) : ℝ) ≤
      ((p.lipBound R / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
    rw [Rat.cast_abs, evalQ_cast]
    change |p.evalR (gridPointR n R m idx)| ≤ ((p.lipBound R / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ)
    simpa [div_eq_mul_inv] using hlip
  exact_mod_cast hcast

private lemma isCompact_box (n R : ℕ) : IsCompact (Box n R) := by
  have hEq : Box n R = Set.univ.pi (fun _ : Fin n => Set.Icc (-(R : ℝ)) (R : ℝ)) := by
    ext x
    simp only [Box, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  rw [hEq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private def residualSum {n : ℕ} : List (PolyExpr n) → (Fin n → ℝ) → ℝ
  | [], _ => 0
  | p :: ps, x => |p.evalR x| + residualSum ps x

private def lipSum {n : ℕ} (R : ℕ) : List (PolyExpr n) → ℚ
  | [] => 0
  | p :: ps => p.lipBound R + lipSum R ps

private lemma continuous_residualSum {n : ℕ} (sys : List (PolyExpr n)) :
    Continuous (residualSum sys) := by
  induction sys with
  | nil => exact continuous_const
  | cons p ps ih => exact (continuous_evalR p).abs.add ih

private lemma residualSum_nonneg {n : ℕ} (sys : List (PolyExpr n)) (x : Fin n → ℝ) :
    0 ≤ residualSum sys x := by
  induction sys with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (abs_nonneg _) ih

private lemma residualSum_pos_of_ne_zero {n : ℕ} (sys : List (PolyExpr n)) {x : Fin n → ℝ}
    (h : ∃ p ∈ sys, p.evalR x ≠ 0) : 0 < residualSum sys x := by
  induction sys with
  | nil =>
      rcases h with ⟨_, hp, _⟩
      simp at hp
  | cons p ps ih =>
      rcases h with ⟨q, hq, hne⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hne) (residualSum_nonneg ps x)
      · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (ih ⟨q, hq, hne⟩)

private lemma residualSum_le_lipSum_of_gridAccepts {n R m : ℕ} (sys : List (PolyExpr n))
    {x : Fin n → ℚ} (hacc : gridAccepts sys R m x = true) :
    residualSum sys (fun i => (x i : ℝ)) ≤ (lipSum R sys : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  induction sys with
  | nil => simp [residualSum, lipSum]
  | cons p ps ih =>
      simp only [gridAccepts, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hacc
      have hp : |p.evalR (fun i => (x i : ℝ))| ≤ (p.lipBound R : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        have h1 : ((|p.evalQ x| : ℚ) : ℝ) ≤ ((p.lipBound R / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
          exact_mod_cast hacc.1
        rw [Rat.cast_abs, evalQ_cast] at h1
        simpa using h1
      have hps := ih hacc.2
      simp only [residualSum, lipSum, Rat.cast_add, add_div]
      exact add_le_add hp hps

private lemma gridSearch_localization (n R : ℕ) (sys : List (PolyExpr n)) (U : Set (Fin n → ℝ))
    (hU : IsOpen U) (hsub : SolSet sys R ⊆ U) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∀ idx ∈ gridSearch sys R m, gridPointR n R m idx ∈ U := by
  set K : Set (Fin n → ℝ) := Box n R \ U
  by_cases hK : K.Nonempty
  · have hKcomp : IsCompact K := (isCompact_box n R).diff hU
    obtain ⟨x₀, hx₀K, hmin⟩ := hKcomp.exists_isMinOn hK (continuous_residualSum sys).continuousOn
    have hx₀_not_sol : x₀ ∉ SolSet sys R := fun hsol => hx₀K.2 (hsub hsol)
    have hne : ∃ p ∈ sys, p.evalR x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx₀_not_sol ⟨hx₀K.1, hall⟩
    have hcpos : 0 < residualSum sys x₀ := residualSum_pos_of_ne_zero sys hne
    obtain ⟨M, hM⟩ := exists_nat_gt ((lipSum R sys : ℝ) / residualSum sys x₀)
    refine ⟨M, fun m hm idx hidx => ?_⟩
    by_contra hnotU
    have hyK : gridPointR n R m idx ∈ K := ⟨gridPointR_mem_box n R m idx, hnotU⟩
    have hge : residualSum sys x₀ ≤ residualSum sys (gridPointR n R m idx) := hmin hyK
    simp only [gridSearch, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    have hle := residualSum_le_lipSum_of_gridAccepts sys hidx
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hMlt : (lipSum R sys : ℝ) / residualSum sys x₀ < ((m + 1 : ℕ) : ℝ) := by
      have : (M : ℝ) < ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_of_le hm
      exact lt_trans hM this
    have hstrict : (lipSum R sys : ℝ) / ((m + 1 : ℕ) : ℝ) < residualSum sys x₀ := by
      rw [div_lt_iff₀ hm1pos]
      have h1 := (div_lt_iff₀ hcpos).mp hMlt
      linarith
    exact not_lt_of_ge hge (lt_of_le_of_lt hle hstrict)
  · rw [Set.not_nonempty_iff_eq_empty] at hK
    refine ⟨0, fun m _ idx _ => ?_⟩
    by_contra hnotU
    have : gridPointR n R m idx ∈ K := ⟨gridPointR_mem_box n R m idx, hnotU⟩
    rw [hK] at this
    exact this

/-! ### Section 5: Limitation 1 — Grid cardinality and associative algebra scaling -/

private lemma card_gridIndex (n R m : ℕ) :
    Fintype.card (GridIndex n R m) = (2 * R * (m + 1) + 1) ^ n := by
  simp [GridIndex]

private lemma assocAlgSpec_counts (d R m : ℕ) :
    realCoordCount (assocAlgSpec d).sig = d ^ 3 ∧
    complexCoordCount (assocAlgSpec d).sig = 2 * d ^ 3 ∧
    Fintype.card (GridIndex (realCoordCount (assocAlgSpec d).sig) R m) =
      (2 * R * (m + 1) + 1) ^ (d ^ 3) ∧
    Fintype.card (GridIndex (complexCoordCount (assocAlgSpec d).sig) R m) =
      (2 * R * (m + 1) + 1) ^ (2 * d ^ 3) := by
  have hreal : realCoordCount (assocAlgSpec d).sig = d ^ 3 := by
    simp only [realCoordCount, opCoordCount, assocAlgSpec, wordDim, Finset.univ_unique,
      Finset.sum_singleton]
    ring
  have hcomp : complexCoordCount (assocAlgSpec d).sig = 2 * d ^ 3 := by
    simp [complexCoordCount, hreal]
  refine ⟨hreal, hcomp, ?_, ?_⟩
  · rw [card_gridIndex, hreal]
  · rw [card_gridIndex, hcomp]

/-! ### Section 6: Limitation 2 — Non-zero-residual false positives over `ℝ` and `ℂ` -/

private abbrev oneDimSig : AlgSignature where
  numSorts := 1
  dims := fun _ => 1
  numOps := 1
  opType := fun _ => { dom := [0], cod := [0] }

private abbrev realSquareSpec (q : ℚ) : AlgSpec where
  sig := oneDimSig
  eqs :=
    [ { dom := [0]
        cod := [0]
        lhs := .add (.comp (.gen 0) (.gen 0)) (.qsmul q (.id [0]))
        rhs := .zero [0] [0] } ]

private abbrev complexInconsistentSpec (q : ℚ) : AlgSpec where
  sig := oneDimSig
  eqs :=
    [ { dom := [0]
        cod := [0]
        lhs := .gen 0
        rhs := .zero [0] [0] }
    , { dom := [0]
        cod := [0]
        lhs := .gen 0
        rhs := .qsmul q (.id [0]) } ]

private def zeroGridIndex (n R m : ℕ) : GridIndex n R m :=
  fun _ => ⟨R * (m + 1), by
    have h : R * (m + 1) ≤ 2 * (R * (m + 1)) := Nat.le_mul_of_pos_left _ (by omega)
    rw [mul_assoc]
    omega⟩

private lemma gridPoint_zeroGridIndex (n R m : ℕ) (i : Fin n) :
    gridPoint n R m (zeroGridIndex n R m) i = 0 := by
  simp [gridPoint, zeroGridIndex, gridCoord1D]

private lemma real_false_positive (R m : ℕ) (ε : ℝ) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ spec : AlgSpec,
      spec.sig.numSorts = 1 ∧ (∀ a, spec.sig.dims a = 1) ∧ spec.eqs.length = 1 ∧
      (∀ ops : OpFamily spec.sig ℝ, ¬ SatisfiesSpec spec ops) ∧
      ∃ idx ∈ gridSearch (compileSpecReal spec) R m,
        ∀ p ∈ compileSpecReal spec,
          |p.evalR (gridPointR (realCoordCount spec.sig) R m idx)| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ε) ((m + 1 : ℕ) : ℝ))
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  set q : ℚ := 1 / ((N + 1 : ℕ) : ℚ)
  have hq_pos : (0 : ℚ) < q := by positivity
  have hq_lt_eps : (q : ℝ) < ε := by
    have h1 : 1 / ε < ((N + 1 : ℕ) : ℝ) := by
      have : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      push_cast
      linarith
    have h2 : (q : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by simp [q]
    rw [h2, div_lt_iff₀ hN1_pos]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have hq_le_step : q ≤ 1 / ((m + 1 : ℕ) : ℚ) := by
    have hm_lt_N : ((m + 1 : ℕ) : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hm_le_N1 : (m + 1 : ℕ) ≤ N + 1 := by
      have : m + 1 < N := by exact_mod_cast hm_lt_N
      omega
    have hm1q : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    exact one_div_le_one_div_of_le hm1q (by exact_mod_cast hm_le_N1)
  refine ⟨realSquareSpec q, rfl, fun _ => rfl, rfl, ?_, ?_⟩
  · intro ops hsat
    have heq := hsat _ (List.mem_singleton_self _)
    have hentry := congrFun (congrFun heq (0, ())) (0, ())
    simp only [evalDiagram, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.zero_apply, smul_eq_mul, mul_one, eq_ratCast] at hentry
    have hsum : ∑ x : TensorIdx oneDimSig.dims [0], ops 0 (0, ()) x * ops 0 x (0, ()) =
        ops 0 (0, ()) (0, ()) * ops 0 (0, ()) (0, ()) := by
      have huniv : (Finset.univ : Finset (TensorIdx oneDimSig.dims [0])) = {(0, ())} := by
        ext ⟨i, u⟩
        fin_cases i
        cases u
        simp
      rw [huniv, Finset.sum_singleton]
    rw [hsum] at hentry
    have hsq : 0 ≤ ops 0 (0, ()) (0, ()) * ops 0 (0, ()) (0, ()) := mul_self_nonneg _
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    linarith
  · set idx := zeroGridIndex (realCoordCount oneDimSig) R m
    have hzero : gridPoint (realCoordCount oneDimSig) R m idx = fun _ => 0 := by
      funext i; exact gridPoint_zeroGridIndex _ R m i
    have hzeroR : gridPointR (realCoordCount oneDimSig) R m idx = fun _ => 0 := by
      funext i; simp [gridPointR, hzero]
    have hlist : compileSpecReal (realSquareSpec q) =
        [.sub (.add (.add (.mul (.var (sigCoordEquiv oneDimSig ⟨0, (0, ()), (0, ())⟩))
            (.var (sigCoordEquiv oneDimSig ⟨0, (0, ()), (0, ())⟩))) (.const 0))
            (.mul (.const q) (.const 1))) (.const 0)] := by
      rfl
    refine ⟨idx, ?_, ?_⟩
    · simp only [gridSearch, Finset.mem_filter, Finset.mem_univ, true_and, gridAccepts, hlist,
        hzero, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      simp only [PolyExpr.evalQ, PolyExpr.lipBound, PolyExpr.valBound]
      ring_nf
      rw [abs_of_pos hq_pos]
      have hR2 : (1 : ℚ) ≤ (R : ℚ) * 2 := by
        have : (1 : ℚ) ≤ (R : ℚ) := by exact_mod_cast hR
        linarith
      have hdiv : (1 : ℚ) / ((m + 1 : ℕ) : ℚ) ≤ ((R : ℚ) * 2) / ((m + 1 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right hR2 (by positivity)
      have hle := hq_le_step.trans hdiv
      have hcomm : 1 + m = m + 1 := Nat.add_comm 1 m
      rw [hcomm]
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hle
    · intro p hp
      rw [hlist, List.mem_singleton] at hp
      subst hp
      rw [hzeroR]
      simp only [PolyExpr.evalR, mul_zero, add_zero, zero_add, mul_one, sub_zero, Rat.cast_zero,
        Rat.cast_one]
      rw [abs_of_pos (by exact_mod_cast hq_pos)]
      exact hq_lt_eps

private lemma complex_false_positive (R m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ spec : AlgSpec,
      spec.sig.numSorts = 1 ∧ (∀ a, spec.sig.dims a = 1) ∧
      (∀ ops : OpFamily spec.sig ℂ, ¬ SatisfiesSpec spec ops) ∧
      ∃ idx ∈ gridSearch (compileSpecComplex spec) R m,
        ∀ p ∈ compileSpecComplex spec,
          |p.evalR (gridPointR (complexCoordCount spec.sig) R m idx)| < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / ε) ((m + 1 : ℕ) : ℝ))
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  set q : ℚ := 1 / ((N + 1 : ℕ) : ℚ)
  have hq_pos : (0 : ℚ) < q := by positivity
  have hq_lt_eps : (q : ℝ) < ε := by
    have h1 : 1 / ε < ((N + 1 : ℕ) : ℝ) := by
      have : 1 / ε < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
      push_cast
      linarith
    have h2 : (q : ℝ) = 1 / ((N + 1 : ℕ) : ℝ) := by simp [q]
    rw [h2, div_lt_iff₀ hN1_pos]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  have hq_le_step : q ≤ 1 / ((m + 1 : ℕ) : ℚ) := by
    have hm_lt_N : ((m + 1 : ℕ) : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hm_le_N1 : (m + 1 : ℕ) ≤ N + 1 := by
      have : m + 1 < N := by exact_mod_cast hm_lt_N
      omega
    have hm1q : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    exact one_div_le_one_div_of_le hm1q (by exact_mod_cast hm_le_N1)
  refine ⟨complexInconsistentSpec q, rfl, fun _ => rfl, ?_, ?_⟩
  · intro ops hsat
    have h1 := hsat _ (List.mem_cons_self ..)
    have h2 := hsat _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have he1 := congrFun (congrFun h1 (0, ())) (0, ())
    have he2 := congrFun (congrFun h2 (0, ())) (0, ())
    simp only [evalDiagram, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, eq_ratCast] at he1 he2
    have hq0 : (q : ℂ) = 0 := he2.symm.trans he1
    have hq0' : q = 0 := by exact_mod_cast hq0
    exact ne_of_gt hq_pos hq0'
  · set idx := zeroGridIndex (complexCoordCount oneDimSig) R m
    have hzero : gridPoint (complexCoordCount oneDimSig) R m idx = fun _ => 0 := by
      funext i; exact gridPoint_zeroGridIndex _ R m i
    have hzeroR : gridPointR (complexCoordCount oneDimSig) R m idx = fun _ => 0 := by
      funext i; simp [gridPointR, hzero]
    have hlist : compileSpecComplex (complexInconsistentSpec q) =
        [ .sub (.var (complexIndexRe oneDimSig 0 (0, ()) (0, ()))) (.const 0)
        , .sub (.var (complexIndexIm oneDimSig 0 (0, ()) (0, ()))) (.const 0)
        , .sub (.var (complexIndexRe oneDimSig 0 (0, ()) (0, ()))) (.mul (.const q) (.const 1))
        , .sub (.var (complexIndexIm oneDimSig 0 (0, ()) (0, ()))) (.mul (.const q) (.const 0)) ] := by
      rfl
    refine ⟨idx, ?_, ?_⟩
    · simp only [gridSearch, Finset.mem_filter, Finset.mem_univ, true_and, gridAccepts, hlist,
        hzero, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      simp only [PolyExpr.evalQ, PolyExpr.lipBound, PolyExpr.valBound]
      have h0 : (0 : ℚ) ≤ 1 / ((m + 1 : ℕ) : ℚ) := by positivity
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using h0
      · simpa using h0
      · simpa [abs_of_pos hq_pos] using hq_le_step
      · simpa using h0
    · intro p hp
      rw [hlist] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp [hzeroR, PolyExpr.evalR, hε]
      · simp [hzeroR, PolyExpr.evalR, hε]
      · simp only [hzeroR, PolyExpr.evalR, Rat.cast_one, mul_one, zero_sub, abs_neg]
        rw [abs_of_pos (by exact_mod_cast hq_pos)]
        exact hq_lt_eps
      · simp [hzeroR, PolyExpr.evalR, hε]

/-! ### Section 7: Limitation 3 — Continuous `GL` invariance and infinite bounded gauge orbits -/

private lemma wordAction_one {s : ℕ} (dims : Fin s → ℕ) {𝕂 : Type*} [CommRing 𝕂] :
    ∀ (w : List (Fin s)),
      wordAction dims (fun _ => (1 : Matrix (Fin (dims _)) (Fin (dims _)) 𝕂)) w = 1
  | [] => by
      ext ⟨⟩ ⟨⟩
      simp [wordAction]
  | a :: w => by
      ext ⟨i, is⟩ ⟨j, js⟩
      simp only [wordAction, wordAction_one dims w, Matrix.one_apply, Prod.mk.injEq]
      by_cases hi : i = j <;> by_cases his : is = js <;> simp [hi, his]

private lemma wordAction_mul {s : ℕ} (dims : Fin s → ℕ) {𝕂 : Type*} [CommRing 𝕂]
    (M N : ∀ a : Fin s, Matrix (Fin (dims a)) (Fin (dims a)) 𝕂) :
    ∀ (w : List (Fin s)),
      wordAction dims (fun a => M a * N a) w = wordAction dims M w * wordAction dims N w
  | [] => by
      ext ⟨⟩ ⟨⟩
      rw [Matrix.mul_apply]
      simp [wordAction]
  | a :: w => by
      ext ⟨i, is⟩ ⟨j, js⟩
      rw [Matrix.mul_apply]
      simp only [wordAction, wordAction_mul dims M N w, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ks _ => ?_
      ring

private lemma wordAction_append {s : ℕ} (dims : Fin s → ℕ) {𝕂 : Type*} [CommRing 𝕂]
    (M : ∀ a : Fin s, Matrix (Fin (dims a)) (Fin (dims a)) 𝕂) :
    ∀ (w₁ w₂ : List (Fin s)),
      wordAction dims M (w₁ ++ w₂) = tensorMat (wordAction dims M w₁) (wordAction dims M w₂)
  | [], w₂ => by
      ext r c
      simp [wordAction, tensorMat, splitIdx]
  | a :: w₁, w₂ => by
      ext ⟨i, is⟩ ⟨j, js⟩
      simp only [List.cons_append, wordAction, wordAction_append dims M w₁ w₂, tensorMat, splitIdx]
      ring

private lemma tensorMat_mul_tensorMat {s : ℕ} {dims : Fin s → ℕ} {𝕂 : Type*} [CommRing 𝕂]
    {u₁ v₁ w₁ u₂ v₂ w₂ : List (Fin s)}
    (A₁ : Matrix (TensorIdx dims w₁) (TensorIdx dims v₁) 𝕂)
    (B₁ : Matrix (TensorIdx dims w₂) (TensorIdx dims v₂) 𝕂)
    (A₂ : Matrix (TensorIdx dims v₁) (TensorIdx dims u₁) 𝕂)
    (B₂ : Matrix (TensorIdx dims v₂) (TensorIdx dims u₂) 𝕂) :
    tensorMat A₁ B₁ * tensorMat A₂ B₂ = tensorMat (A₁ * A₂) (B₁ * B₂) := by
  ext r c
  rw [Matrix.mul_apply]
  simp only [tensorMat, Matrix.mul_apply]
  have heq :
      (∑ j : TensorIdx dims (v₁ ++ v₂),
        (A₁ (splitIdx dims w₁ w₂ r).1 (splitIdx dims v₁ v₂ j).1 *
          B₁ (splitIdx dims w₁ w₂ r).2 (splitIdx dims v₁ v₂ j).2) *
        (A₂ (splitIdx dims v₁ v₂ j).1 (splitIdx dims u₁ u₂ c).1 *
          B₂ (splitIdx dims v₁ v₂ j).2 (splitIdx dims u₁ u₂ c).2)) =
      ∑ p : TensorIdx dims v₁ × TensorIdx dims v₂,
        (A₁ (splitIdx dims w₁ w₂ r).1 p.1 * B₁ (splitIdx dims w₁ w₂ r).2 p.2) *
        (A₂ p.1 (splitIdx dims u₁ u₂ c).1 * B₂ p.2 (splitIdx dims u₁ u₂ c).2) :=
    Equiv.sum_comp (splitIdxEquiv dims v₁ v₂)
      (fun p => (A₁ (splitIdx dims w₁ w₂ r).1 p.1 * B₁ (splitIdx dims w₁ w₂ r).2 p.2) *
        (A₂ p.1 (splitIdx dims u₁ u₂ c).1 * B₂ p.2 (splitIdx dims u₁ u₂ c).2))
  rw [heq, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  ring

private lemma wordAction_swapMat {s : ℕ} (dims : Fin s → ℕ) {𝕂 : Type*} [CommRing 𝕂]
    (M : ∀ a : Fin s, Matrix (Fin (dims a)) (Fin (dims a)) 𝕂) (a b : Fin s) :
    wordAction dims M [b, a] * swapMat dims 𝕂 a b =
      swapMat dims 𝕂 a b * wordAction dims M [a, b] := by
  ext ⟨r₁, r₂, ru⟩ ⟨c₁, c₂, cu⟩
  cases ru
  cases cu
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [wordAction, swapMat]
  have hL : (∑ x : TensorIdx dims [b, a],
      M b r₁ x.1 * (M a r₂ x.2.1 * 1) * (if x.1 = c₂ ∧ x.2.1 = c₁ then (1 : 𝕂) else 0)) =
      M b r₁ c₂ * M a r₂ c₁ := by
    rw [Finset.sum_eq_single (c₂, (c₁, ()))]
    · simp
    · intro ⟨x₁, x₂, xu⟩ _ hne
      cases xu
      have : ¬ (x₁ = c₂ ∧ x₂ = c₁) := fun ⟨h1, h2⟩ => hne (by simp [h1, h2])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (∑ x : TensorIdx dims [a, b],
      (if r₁ = x.2.1 ∧ r₂ = x.1 then (1 : 𝕂) else 0) * (M a x.1 c₁ * (M b x.2.1 c₂ * 1))) =
      M a r₂ c₁ * M b r₁ c₂ := by
    rw [Finset.sum_eq_single (r₂, (r₁, ()))]
    · simp
    · intro ⟨x₁, x₂, xu⟩ _ hne
      cases xu
      have : ¬ (r₁ = x₂ ∧ r₂ = x₁) := fun ⟨h1, h2⟩ => hne (by simp [h1, h2])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, mul_comm]

private lemma wordAction_val_mul_inv {sig : AlgSignature} {𝕂 : Type*} [CommRing 𝕂]
    (g : ∀ a : Fin sig.numSorts, Matrix.GeneralLinearGroup (Fin (sig.dims a)) 𝕂)
    (w : List (Fin sig.numSorts)) :
    wordAction sig.dims (fun a => (g a).val) w *
      wordAction sig.dims (fun a => (g a).inv) w = 1 := by
  rw [← wordAction_mul]
  have h : (fun a => (g a).val * (g a).inv) =
      (fun a => (1 : Matrix (Fin (sig.dims a)) (Fin (sig.dims a)) 𝕂)) := by
    funext a; exact (g a).val_inv
  rw [h, wordAction_one]

private lemma wordAction_inv_mul_val {sig : AlgSignature} {𝕂 : Type*} [CommRing 𝕂]
    (g : ∀ a : Fin sig.numSorts, Matrix.GeneralLinearGroup (Fin (sig.dims a)) 𝕂)
    (w : List (Fin sig.numSorts)) :
    wordAction sig.dims (fun a => (g a).inv) w *
      wordAction sig.dims (fun a => (g a).val) w = 1 := by
  rw [← wordAction_mul]
  have h : (fun a => (g a).inv * (g a).val) =
      (fun a => (1 : Matrix (Fin (sig.dims a)) (Fin (sig.dims a)) 𝕂)) := by
    funext a; exact (g a).inv_val
  rw [h, wordAction_one]

private lemma evalDiagram_conjOps {sig : AlgSignature} {𝕂 : Type*} [CommRing 𝕂] [Algebra ℚ 𝕂]
    (g : ∀ a : Fin sig.numSorts, Matrix.GeneralLinearGroup (Fin (sig.dims a)) 𝕂)
    (ops : OpFamily sig 𝕂) :
    ∀ {u v : List (Fin sig.numSorts)} (e : DiagramExpr sig u v),
      evalDiagram (conjOps g ops) e =
        wordAction sig.dims (fun a => (g a).val) v *
        evalDiagram ops e *
        wordAction sig.dims (fun a => (g a).inv) u
  | _, _, .gen k => rfl
  | _, _, .id w => by
      simp only [evalDiagram, Matrix.mul_one, wordAction_val_mul_inv]
  | _, _, .swap a b => by
      simp only [evalDiagram]
      rw [wordAction_swapMat, Matrix.mul_assoc, wordAction_val_mul_inv, Matrix.mul_one]
  | _, _, .zero _ _ => by
      simp only [evalDiagram, Matrix.mul_zero, Matrix.zero_mul]
  | u, w, .comp (v := v) f h => by
      simp only [evalDiagram, evalDiagram_conjOps g ops f, evalDiagram_conjOps g ops h]
      rw [Matrix.mul_assoc (wordAction sig.dims (fun a => (g a).val) w * evalDiagram ops f),
        ← Matrix.mul_assoc (wordAction sig.dims (fun a => (g a).inv) v),
        ← Matrix.mul_assoc (wordAction sig.dims (fun a => (g a).inv) v),
        wordAction_inv_mul_val, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
  | _, _, .tensor f h => by
      simp only [evalDiagram, evalDiagram_conjOps g ops f, evalDiagram_conjOps g ops h]
      rw [wordAction_append, wordAction_append, tensorMat_mul_tensorMat, tensorMat_mul_tensorMat]
  | _, _, .add f h => by
      simp only [evalDiagram, evalDiagram_conjOps g ops f, evalDiagram_conjOps g ops h,
        Matrix.mul_add, Matrix.add_mul]
  | _, _, .sub f h => by
      simp only [evalDiagram, evalDiagram_conjOps g ops f, evalDiagram_conjOps g ops h,
        Matrix.mul_sub, Matrix.sub_mul]
  | _, _, .qsmul q f => by
      simp only [evalDiagram, evalDiagram_conjOps g ops f, Matrix.mul_smul, Matrix.smul_mul]

private lemma satisfiesSpec_conjOps_iff (spec : AlgSpec) {𝕂 : Type*} [CommRing 𝕂] [Algebra ℚ 𝕂]
    (g : ∀ a : Fin spec.sig.numSorts, Matrix.GeneralLinearGroup (Fin (spec.sig.dims a)) 𝕂)
    (ops : OpFamily spec.sig 𝕂) :
    SatisfiesSpec spec (conjOps g ops) ↔ SatisfiesSpec spec ops := by
  constructor
  · intro h eq heq
    have hconj := h eq heq
    rw [evalDiagram_conjOps, evalDiagram_conjOps] at hconj
    have h1 := congrArg
      (fun M => wordAction spec.sig.dims (fun a => (g a).inv) eq.cod * M *
        wordAction spec.sig.dims (fun a => (g a).val) eq.dom) hconj
    simp only [← Matrix.mul_assoc] at h1
    rw [wordAction_inv_mul_val, Matrix.one_mul, Matrix.one_mul] at h1
    simp only [Matrix.mul_assoc, wordAction_inv_mul_val, Matrix.mul_one] at h1
    exact h1
  · intro h eq heq
    rw [evalDiagram_conjOps, evalDiagram_conjOps, h eq heq]

/-! ### Section 7b: Infinite bounded `GL(d)` gauge orbits of unital commutative associative algebras -/

private def shearMat (d : ℕ) (hd : 2 ≤ d) {𝕂 : Type*} [CommRing 𝕂] (t : 𝕂) :
    Matrix (Fin d) (Fin d) 𝕂 :=
  fun i j =>
    (if i = j then 1 else 0) + (if i = ⟨1, hd⟩ ∧ j = ⟨0, by omega⟩ then t else 0)

private lemma shearMat_mul (d : ℕ) (hd : 2 ≤ d) {𝕂 : Type*} [CommRing 𝕂] (s t : 𝕂) :
    shearMat d hd s * shearMat d hd t = shearMat d hd (s + t) := by
  ext i j
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, hd⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  simp only [Matrix.mul_apply, shearMat, add_mul, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin d, (if i = k then (1 : 𝕂) else 0) * (if k = j then 1 else 0)) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ k : Fin d, (if i = k then (1 : 𝕂) else 0) *
      (if k = i₁ ∧ j = i₀ then t else 0)) = if i = i₁ ∧ j = i₀ then t else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [Ne.symm hki]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (∑ k : Fin d, (if i = i₁ ∧ k = i₀ then s else 0) *
      (if k = j then 1 else 0)) = if i = i₁ ∧ j = i₀ then s else 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (∑ k : Fin d, (if i = i₁ ∧ k = i₀ then s else 0) *
      (if k = i₁ ∧ j = i₀ then t else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i₀
    · subst hk; simp [hne]
    · simp [hk]
  rw [h1, h2, h3, h4]
  by_cases h : i = i₁ ∧ j = i₀
  · simp [h, i₀, i₁]
  · simp [h, i₀, i₁]

private def shearGL (d : ℕ) (hd : 2 ≤ d) {𝕂 : Type*} [CommRing 𝕂] (t : 𝕂) :
    Matrix.GeneralLinearGroup (Fin d) 𝕂 where
  val := shearMat d hd t
  inv := shearMat d hd (-t)
  val_inv := by
    rw [shearMat_mul, add_neg_cancel]
    ext i j
    simp [shearMat, Matrix.one_apply]
  inv_val := by
    rw [shearMat_mul, neg_add_cancel]
    ext i j
    simp [shearMat, Matrix.one_apply]

private def baseMul (d : ℕ) (hd : 2 ≤ d) (𝕂 : Type*) [CommRing 𝕂] :
    Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0])
      (TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0]) 𝕂 :=
  fun r c =>
    let i₀ : Fin d := ⟨0, by omega⟩
    if c.1 = i₀ then (if c.2.1 = r.1 then 1 else 0)
    else if c.2.1 = i₀ then (if c.1 = r.1 then 1 else 0)
    else 0

private def baseUnit (d : ℕ) (hd : 2 ≤ d) (𝕂 : Type*) [CommRing 𝕂] :
    Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0])
      (TensorIdx (unitalCommAssocSpec d).sig.dims []) 𝕂 :=
  fun r _ =>
    let i₀ : Fin d := ⟨0, by omega⟩
    if r.1 = i₀ then 1 else 0

private def baseUnitalOps (d : ℕ) (hd : 2 ≤ d) (𝕂 : Type*) [CommRing 𝕂] :
    OpFamily (unitalCommAssocSpec d).sig 𝕂 :=
  fun k =>
    match k with
    | ⟨0, _⟩ => baseMul d hd 𝕂
    | ⟨1, _⟩ => baseUnit d hd 𝕂

private lemma baseUnitalOps_zero (d : ℕ) (hd : 2 ≤ d) (𝕂 : Type*) [CommRing 𝕂] :
    baseUnitalOps d hd 𝕂 0 = baseMul d hd 𝕂 := rfl

private lemma baseUnitalOps_one (d : ℕ) (hd : 2 ≤ d) (𝕂 : Type*) [CommRing 𝕂] :
    baseUnitalOps d hd 𝕂 1 = baseUnit d hd 𝕂 := rfl

private lemma baseUnitalOps_satisfies (d : ℕ) (hd : 2 ≤ d) (𝕂 : Type*)
    [CommRing 𝕂] [Algebra ℚ 𝕂] :
    SatisfiesSpec (unitalCommAssocSpec d) (baseUnitalOps d hd 𝕂) := by
  intro eq heq
  set i₀ : Fin d := ⟨0, by omega⟩
  simp only [unitalCommAssocSpec, List.mem_cons, List.not_mem_nil, or_false] at heq
  rcases heq with rfl | rfl | rfl | rfl
  · -- Associativity
    ext ⟨m, mu⟩ ⟨i, j, k, ku⟩
    cases mu; cases ku
    let I₁ : Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0])
        (TensorIdx (unitalCommAssocSpec d).sig.dims [0]) 𝕂 := 1
    let T₁ : Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0])
        (TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0, 0]) 𝕂 := tensorMat (baseMul d hd 𝕂) I₁
    let T₂ : Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0])
        (TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0, 0]) 𝕂 := tensorMat I₁ (baseMul d hd 𝕂)
    change (baseMul d hd 𝕂 * T₁) (m, ()) (i, (j, (k, ()))) =
      (baseMul d hd 𝕂 * T₂) (m, ()) (i, (j, (k, ())))
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [T₁, T₂, tensorMat, splitIdx, I₁, Matrix.one_apply, baseMul]
    have hL : (∑ x : TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0],
        (if x.1 = i₀ then if x.2.1 = m then (1 : 𝕂) else 0
          else if x.2.1 = i₀ then if x.1 = m then 1 else 0 else 0) *
        ((if i = i₀ then if j = x.1 then 1 else 0
          else if j = i₀ then if i = x.1 then 1 else 0 else 0) *
          if x.2.1 = k then 1 else 0)) =
        (∑ a : Fin d,
          (if a = i₀ then if k = m then (1 : 𝕂) else 0
            else if k = i₀ then if a = m then 1 else 0 else 0) *
          (if i = i₀ then if j = a then 1 else 0
            else if j = i₀ then if i = a then 1 else 0 else 0)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (k, ())]
      · simp
      · intro ⟨b, bu⟩ _ hb
        cases bu
        have hbk : b ≠ k := fun h => hb (by simp [h])
        simp [hbk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ x : TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0],
        (if x.1 = i₀ then if x.2.1 = m then (1 : 𝕂) else 0
          else if x.2.1 = i₀ then if x.1 = m then 1 else 0 else 0) *
        ((if x.1 = i then 1 else 0) *
          if j = i₀ then if k = x.2.1 then 1 else 0
          else if k = i₀ then if j = x.2.1 then 1 else 0 else 0)) =
        (∑ b : Fin d,
          (if i = i₀ then if b = m then (1 : 𝕂) else 0
            else if b = i₀ then if i = m then 1 else 0 else 0) *
          (if j = i₀ then if k = b then 1 else 0
            else if k = i₀ then if j = b then 1 else 0 else 0)) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_unique]
        simp
      · intro a _ hai
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp [hai]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hgoal : (∑ x : TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0],
        (if x.1 = i₀ then if x.2.1 = m then (1 : 𝕂) else 0
          else if x.2.1 = i₀ then if x.1 = m then 1 else 0 else 0) *
        ((if i = i₀ then if j = x.1 then 1 else 0
          else if j = i₀ then if i = x.1 then 1 else 0 else 0) *
          if x.2.1 = k then 1 else 0)) =
        (∑ x : TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0],
        (if x.1 = i₀ then if x.2.1 = m then (1 : 𝕂) else 0
          else if x.2.1 = i₀ then if x.1 = m then 1 else 0 else 0) *
        ((if x.1 = i then 1 else 0) *
          if j = i₀ then if k = x.2.1 then 1 else 0
          else if k = i₀ then if j = x.2.1 then 1 else 0 else 0)) := by
      rw [hL, hR]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> by_cases hk : k = i₀
      · subst hi; subst hj; subst hk; simp
      · subst hi; subst hj; simp [hk]
      · subst hi; subst hk; simp [hj]
      · subst hi; simp [hj, hk]
      · subst hj; subst hk; simp [hi]
      · subst hj; simp [hi, hk]
      · subst hk; simp [hi, hj]
      · simp [hi, hj, hk]
    convert hgoal using 2 <;> (simp only [Prod.ext_iff, and_true, i₀]; rfl)
  · -- Commutativity
    ext ⟨m, mu⟩ ⟨i, j, ju⟩
    cases mu; cases ju
    change (baseMul d hd 𝕂 * swapMat (unitalCommAssocSpec d).sig.dims 𝕂 0 0) (m, ()) (i, (j, ())) =
      baseMul d hd 𝕂 (m, ()) (i, (j, ()))
    rw [Matrix.mul_apply]
    simp only [swapMat, baseMul]
    rw [Finset.sum_eq_single (j, (i, ()))]
    · by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj, i₀]
    · intro ⟨a, b, bu⟩ _ hne
      cases bu
      have : ¬ (a = j ∧ b = i) := fun ⟨h1, h2⟩ => hne (by simp [h1, h2])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Left unit
    ext ⟨m, mu⟩ ⟨j, ju⟩
    cases mu; cases ju
    let I₁ : Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0])
        (TensorIdx (unitalCommAssocSpec d).sig.dims [0]) 𝕂 := 1
    let T₁ : Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0])
        (TensorIdx (unitalCommAssocSpec d).sig.dims [0]) 𝕂 := tensorMat (baseUnit d hd 𝕂) I₁
    change (baseMul d hd 𝕂 * T₁) (m, ()) (j, ()) =
      I₁ (m, ()) (j, ())
    rw [Matrix.mul_apply]
    simp only [T₁, tensorMat, splitIdx, I₁, Matrix.one_apply, baseMul, baseUnit]
    rw [Finset.sum_eq_single (i₀, (j, ()))]
    · by_cases h : m = j <;> simp [h, i₀, eq_comm]
    · intro ⟨a, b, bu⟩ _ hne
      cases bu
      by_cases ha : a = i₀
      · subst ha
        have hbj : b ≠ j := fun h => hne (by simp [h])
        simp [hbj, i₀]
      · simp [ha, i₀]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Right unit
    ext ⟨m, mu⟩ ⟨i, iu⟩
    cases mu; cases iu
    let I₁ : Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0])
        (TensorIdx (unitalCommAssocSpec d).sig.dims [0]) 𝕂 := 1
    let T₁ : Matrix (TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0])
        (TensorIdx (unitalCommAssocSpec d).sig.dims [0]) 𝕂 := tensorMat I₁ (baseUnit d hd 𝕂)
    change (baseMul d hd 𝕂 * T₁) (m, ()) (i, ()) =
      I₁ (m, ()) (i, ())
    rw [Matrix.mul_apply]
    simp only [T₁, tensorMat, splitIdx, I₁, Matrix.one_apply, baseMul, baseUnit]
    rw [Finset.sum_eq_single (i, (i₀, ()))]
    · by_cases hi : i = i₀ <;> by_cases h : m = i <;> simp [hi, h, i₀, eq_comm]
    · intro ⟨a, b, bu⟩ _ hne
      cases bu
      by_cases ha : a = i
      · subst ha
        have hbi : b ≠ i₀ := fun h => hne (by simp [h])
        simp [hbi, i₀]
      · simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma conj_baseUnitalOps_unit (d : ℕ) (hd : 2 ≤ d) {𝕂 : Type*} [CommRing 𝕂] (t : 𝕂)
    (m : Fin d) :
    conjOps (fun _ => shearGL d hd t) (baseUnitalOps d hd 𝕂) 1 (m, ()) () =
      (if m = ⟨0, by omega⟩ then 1 else 0) + (if m = ⟨1, hd⟩ then t else 0) := by
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, hd⟩
  change ((wordAction (unitalCommAssocSpec d).sig.dims (fun _ => shearMat d hd t) [0] *
      baseUnit d hd 𝕂) *
      wordAction (unitalCommAssocSpec d).sig.dims (fun _ => shearMat d hd (-t)) []) (m, ()) () = _
  simp only [Matrix.mul_apply]
  simp only [wordAction, baseUnit, shearMat]
  rw [Finset.sum_eq_single ()]
  · simp only [mul_one]
    rw [Finset.sum_eq_single (i₀, ())]
    · simp [i₀, i₁]
    · intro ⟨a, au⟩ _ ha
      cases au
      have hai : a ≠ i₀ := fun h => ha (by simp [h])
      simp [hai, i₀]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu; cases u; exact absurd rfl hu
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma conj_baseUnitalOps_mul (d : ℕ) (hd : 2 ≤ d) {𝕂 : Type*} [CommRing 𝕂] (t : 𝕂)
    (m i j : Fin d) :
    conjOps (fun _ => shearGL d hd t) (baseUnitalOps d hd 𝕂) 0 (m, ()) (i, (j, ())) =
      if i = ⟨0, by omega⟩ ∧ j = ⟨0, by omega⟩ then
        (if m = ⟨0, by omega⟩ then 1 else 0) + (if m = ⟨1, hd⟩ then -t else 0)
      else if i = ⟨0, by omega⟩ then (if m = j then 1 else 0)
      else if j = ⟨0, by omega⟩ then (if m = i then 1 else 0)
      else 0 := by
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, hd⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  have hne' : i₁ ≠ i₀ := hne.symm
  change ((wordAction (unitalCommAssocSpec d).sig.dims (fun _ => shearMat d hd t) [0] *
      baseMul d hd 𝕂) *
      wordAction (unitalCommAssocSpec d).sig.dims (fun _ => shearMat d hd (-t)) [0, 0])
      (m, ()) (i, (j, ())) = _
  simp only [Matrix.mul_apply]
  simp only [wordAction, baseMul, shearMat]
  have hinner : ∀ a : Fin d,
      (∑ x : TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0],
        (if x.1 = i₀ then if x.2.1 = a then (1 : 𝕂) else 0
          else if x.2.1 = i₀ then if x.1 = a then 1 else 0 else 0) *
        (((if x.1 = i then 1 else 0) + (if x.1 = i₁ ∧ i = i₀ then -t else 0)) *
          (((if x.2.1 = j then 1 else 0) + (if x.2.1 = i₁ ∧ j = i₀ then -t else 0)) * 1))) =
      if i = i₀ ∧ j = i₀ then
        (if a = i₀ then 1 else 0) + (if a = i₁ then -t + -t else 0)
      else if i = i₀ then (if a = j then 1 else 0)
      else if j = i₀ then (if a = i then 1 else 0)
      else 0 := by
    intro a
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ u : Fin d,
        (∑ v : TensorIdx (unitalCommAssocSpec d).sig.dims [0],
          (if u = i₀ then if v.1 = a then (1 : 𝕂) else 0
            else if v.1 = i₀ then if u = a then 1 else 0 else 0) *
          (((if u = i then 1 else 0) + (if u = i₁ ∧ i = i₀ then -t else 0)) *
            (((if v.1 = j then 1 else 0) + (if v.1 = i₁ ∧ j = i₀ then -t else 0)) * 1))) =
        if u = i₀ then
          ((if i₀ = i then 1 else 0)) *
            ((if a = j then 1 else 0) + (if a = i₁ ∧ j = i₀ then -t else 0))
        else if u = a then
          ((if a = i then 1 else 0) + (if a = i₁ ∧ i = i₀ then -t else 0)) *
            (if i₀ = j then 1 else 0)
        else 0 := by
      intro u
      by_cases hu : u = i₀
      · subst hu
        rw [Finset.sum_eq_single (a, ())]
        · simp [hne]
        · intro ⟨v, vu⟩ _ hv
          cases vu
          have hva : v ≠ a := fun h => hv (by simp [h])
          simp [hva]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (i₀, ())]
        · by_cases hua : u = a
          · subst hua; simp [hu, hne]
          · simp [hu, hua]
        · intro ⟨v, vu⟩ _ hv
          cases vu
          have hvi : v ≠ i₀ := fun h => hv (by simp [h])
          simp [hu, hvi]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit]
    by_cases ha : a = i₀
    · subst ha
      rw [Finset.sum_eq_single i₀]
      · by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj, hne, eq_comm]
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hsum2 : (∑ u : Fin d,
          if u = i₀ then
            (if i₀ = i then (1 : 𝕂) else 0) *
              ((if a = j then 1 else 0) + (if a = i₁ ∧ j = i₀ then -t else 0))
          else if u = a then
            ((if a = i then 1 else 0) + (if a = i₁ ∧ i = i₀ then -t else 0)) *
              (if i₀ = j then 1 else 0)
          else 0) =
          (if i₀ = i then (1 : 𝕂) else 0) *
            ((if a = j then 1 else 0) + (if a = i₁ ∧ j = i₀ then -t else 0)) +
          ((if a = i then 1 else 0) + (if a = i₁ ∧ i = i₀ then -t else 0)) *
            (if i₀ = j then 1 else 0) := by
        rw [Finset.sum_eq_add i₀ a (Ne.symm ha)]
        · simp [ha]
        · intro u _ hu2; simp [hu2]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum2]
      by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> by_cases ha1 : a = i₁ <;>
        simp [hi, hj, ha, ha1, hne', eq_comm]
  have houter :
      (∑ x : TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0],
        (∑ y : TensorIdx (unitalCommAssocSpec d).sig.dims [0],
          ((if m = y.1 then (1 : 𝕂) else 0) + (if m = i₁ ∧ y.1 = i₀ then t else 0)) * 1 *
          (if x.1 = i₀ then if x.2.1 = y.1 then 1 else 0
            else if x.2.1 = i₀ then if x.1 = y.1 then 1 else 0 else 0)) *
        (((if x.1 = i then 1 else 0) + (if x.1 = i₁ ∧ i = i₀ then -t else 0)) *
          (((if x.2.1 = j then 1 else 0) + (if x.2.1 = i₁ ∧ j = i₀ then -t else 0)) * 1))) =
      ∑ a : Fin d,
        ((if m = a then (1 : 𝕂) else 0) + (if m = i₁ ∧ a = i₀ then t else 0)) *
        (∑ x : TensorIdx (unitalCommAssocSpec d).sig.dims [0, 0],
          (if x.1 = i₀ then if x.2.1 = a then (1 : 𝕂) else 0
            else if x.2.1 = i₀ then if x.1 = a then 1 else 0 else 0) *
          (((if x.1 = i then 1 else 0) + (if x.1 = i₁ ∧ i = i₀ then -t else 0)) *
            (((if x.2.1 = j then 1 else 0) + (if x.2.1 = i₁ ∧ j = i₀ then -t else 0)) * 1))) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_unique, mul_one, mul_assoc]
  rw [houter]
  simp_rw [hinner]
  by_cases hi : i = i₀ <;> by_cases hj : j = i₀
  · simp only [hi, hj, and_self, ↓reduceIte]
    rw [Finset.sum_eq_add i₀ i₁ hne]
    · by_cases hm0 : m = i₀ <;> by_cases hm1 : m = i₁ <;>
        simp [hm0, hm1, hne, hne']
    · intro a _ ha1; simp [ha1]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi, hj, and_false, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro a _ haj; simp [haj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hi, hj, false_and, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro a _ hai; simp [hai]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hi, hj]

private lemma infinite_real_gauge_orbit (d R : ℕ) (hd : 2 ≤ d) (hR : 1 ≤ R) :
    ∃ ops₀ : OpFamily (unitalCommAssocSpec d).sig ℝ,
      SatisfiesSpec (unitalCommAssocSpec d) ops₀ ∧
      { x : Fin (realCoordCount (unitalCommAssocSpec d).sig) → ℝ |
        x ∈ Box (realCoordCount (unitalCommAssocSpec d).sig) R ∧
        ∃ g : Matrix.GeneralLinearGroup (Fin d) ℝ,
          x = realOpsToVec (unitalCommAssocSpec d).sig (conjOps (fun _ => g) ops₀) }.Infinite := by
  refine ⟨baseUnitalOps d hd ℝ, baseUnitalOps_satisfies d hd ℝ, ?_⟩
  let t : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ)
  let f : ℕ → (Fin (realCoordCount (unitalCommAssocSpec d).sig) → ℝ) :=
    fun n => realOpsToVec (unitalCommAssocSpec d).sig
      (conjOps (fun _ => shearGL d hd (t n)) (baseUnitalOps d hd ℝ))
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n => by dsimp [t]; positivity
  have ht_le_one : ∀ n : ℕ, t n ≤ 1 := fun n => by
    dsimp [t]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_pos n
  have ht_inj : Function.Injective t := by
    intro a b hab
    dsimp [t] at hab
    have h1 : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := by
      have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hb : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [ha, hb] at hab
      linarith
    have : a + 1 = b + 1 := by exact_mod_cast h1
    omega
  have hf_inj : Function.Injective f := by
    intro a b hab
    let r₁ : TensorIdx (unitalCommAssocSpec d).sig.dims
        ((unitalCommAssocSpec d).sig.opType 1).cod := (⟨1, hd⟩, ())
    let c₁ : TensorIdx (unitalCommAssocSpec d).sig.dims
        ((unitalCommAssocSpec d).sig.opType 1).dom := ()
    let idx1 := sigCoordEquiv (unitalCommAssocSpec d).sig ⟨1, r₁, c₁⟩
    have hval := congrFun hab idx1
    dsimp only [f, idx1] at hval
    rw [realOpsToVec_apply, realOpsToVec_apply] at hval
    change conjOps (fun _ => shearGL d hd (t a)) (baseUnitalOps d hd ℝ) 1 (⟨1, hd⟩, ()) () =
      conjOps (fun _ => shearGL d hd (t b)) (baseUnitalOps d hd ℝ) 1 (⟨1, hd⟩, ()) () at hval
    rw [conj_baseUnitalOps_unit, conj_baseUnitalOps_unit] at hval
    have hne : (⟨1, hd⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    simp only [hne, ↓reduceIte, zero_add] at hval
    exact ht_inj hval
  have hf_mem : ∀ n : ℕ, f n ∈
      { x : Fin (realCoordCount (unitalCommAssocSpec d).sig) → ℝ |
        x ∈ Box (realCoordCount (unitalCommAssocSpec d).sig) R ∧
        ∃ g : Matrix.GeneralLinearGroup (Fin d) ℝ,
          x = realOpsToVec (unitalCommAssocSpec d).sig
            (conjOps (fun _ => g) (baseUnitalOps d hd ℝ)) } := by
    intro n
    refine ⟨?_, shearGL d hd (t n), rfl⟩
    intro idx
    dsimp only [f, realOpsToVec]
    rcases (sigCoordEquiv (unitalCommAssocSpec d).sig).symm idx with ⟨k, r, c⟩
    have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have ht1 : |t n| ≤ (R : ℝ) := by
      rw [abs_of_pos (ht_pos n)]
      exact (ht_le_one n).trans h1R
    have hne : (⟨1, hd⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, hd⟩
    fin_cases k
    · rcases r with ⟨m, mu⟩
      rcases c with ⟨i, j, ju⟩
      cases mu; cases ju
      change |conjOps (fun _ => shearGL d hd (t n)) (baseUnitalOps d hd ℝ) 0 (m, ()) (i, (j, ()))| ≤
        (R : ℝ)
      rw [conj_baseUnitalOps_mul]
      split_ifs <;> try simp only [add_zero, zero_add, abs_zero, abs_one, abs_neg]
      · exact absurd (by assumption : m = i₀) (by
          intro hm0
          have hm1 : m = i₁ := by assumption
          exact hne (hm1.symm.trans hm0))
      · exact h1R
      · exact ht1
      · exact Nat.cast_nonneg R
      · exact h1R
      · exact Nat.cast_nonneg R
      · exact h1R
      · exact Nat.cast_nonneg R
      · exact Nat.cast_nonneg R
    · rcases r with ⟨m, mu⟩
      cases mu; cases c
      change |conjOps (fun _ => shearGL d hd (t n)) (baseUnitalOps d hd ℝ) 1 (m, ()) ()| ≤ (R : ℝ)
      rw [conj_baseUnitalOps_unit]
      split_ifs <;> try simp only [add_zero, zero_add, abs_zero, abs_one]
      · exact absurd (by assumption : m = i₀) (by
          intro hm0
          have hm1 : m = i₁ := by assumption
          exact hne (hm1.symm.trans hm0))
      · exact h1R
      · exact ht1
      · exact Nat.cast_nonneg R
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

private lemma infinite_complex_gauge_orbit (d R : ℕ) (hd : 2 ≤ d) (hR : 1 ≤ R) :
    ∃ ops₀ : OpFamily (unitalCommAssocSpec d).sig ℂ,
      SatisfiesSpec (unitalCommAssocSpec d) ops₀ ∧
      { x : Fin (complexCoordCount (unitalCommAssocSpec d).sig) → ℝ |
        x ∈ Box (complexCoordCount (unitalCommAssocSpec d).sig) R ∧
        ∃ g : Matrix.GeneralLinearGroup (Fin d) ℂ,
          x = complexOpsToVec (unitalCommAssocSpec d).sig (conjOps (fun _ => g) ops₀) }.Infinite := by
  refine ⟨baseUnitalOps d hd ℂ, baseUnitalOps_satisfies d hd ℂ, ?_⟩
  let tR : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ)
  let tC : ℕ → ℂ := fun n => (tR n : ℂ)
  let f : ℕ → (Fin (complexCoordCount (unitalCommAssocSpec d).sig) → ℝ) :=
    fun n => complexOpsToVec (unitalCommAssocSpec d).sig
      (conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ))
  have ht_pos : ∀ n : ℕ, 0 < tR n := fun n => by dsimp [tR]; positivity
  have ht_le_one : ∀ n : ℕ, tR n ≤ 1 := fun n => by
    dsimp [tR]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_pos n
  have ht_inj : Function.Injective tR := by
    intro a b hab
    dsimp [tR] at hab
    have h1 : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := by
      have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hb : ((b + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [ha, hb] at hab
      linarith
    have : a + 1 = b + 1 := by exact_mod_cast h1
    omega
  have hf_inj : Function.Injective f := by
    intro a b hab
    let r₁ : TensorIdx (unitalCommAssocSpec d).sig.dims
        ((unitalCommAssocSpec d).sig.opType 1).cod := (⟨1, hd⟩, ())
    let c₁ : TensorIdx (unitalCommAssocSpec d).sig.dims
        ((unitalCommAssocSpec d).sig.opType 1).dom := ()
    let idx1 := complexIndexRe (unitalCommAssocSpec d).sig 1 r₁ c₁
    have hval := congrFun hab idx1
    dsimp only [f, idx1] at hval
    rw [complexOpsToVec_apply_re, complexOpsToVec_apply_re] at hval
    change (conjOps (fun _ => shearGL d hd (tC a)) (baseUnitalOps d hd ℂ) 1 (⟨1, hd⟩, ()) ()).re =
      (conjOps (fun _ => shearGL d hd (tC b)) (baseUnitalOps d hd ℂ) 1 (⟨1, hd⟩, ()) ()).re at hval
    rw [conj_baseUnitalOps_unit, conj_baseUnitalOps_unit] at hval
    have hne : (⟨1, hd⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    simp only [hne, ↓reduceIte, zero_add, tC, Complex.ofReal_re] at hval
    exact ht_inj hval
  have hf_mem : ∀ n : ℕ, f n ∈
      { x : Fin (complexCoordCount (unitalCommAssocSpec d).sig) → ℝ |
        x ∈ Box (complexCoordCount (unitalCommAssocSpec d).sig) R ∧
        ∃ g : Matrix.GeneralLinearGroup (Fin d) ℂ,
          x = complexOpsToVec (unitalCommAssocSpec d).sig
            (conjOps (fun _ => g) (baseUnitalOps d hd ℂ)) } := by
    intro n
    refine ⟨?_, shearGL d hd (tC n), rfl⟩
    intro idx
    dsimp only [f, complexOpsToVec]
    rcases finProdFinEquiv.symm idx with ⟨b, j⟩
    rcases (sigCoordEquiv (unitalCommAssocSpec d).sig).symm j with ⟨k, r, c⟩
    have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have ht1 : |tR n| ≤ (R : ℝ) := by
      rw [abs_of_pos (ht_pos n)]
      exact (ht_le_one n).trans h1R
    have hne : (⟨1, hd⟩ : Fin d) ≠ ⟨0, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hcomplex_bound : ∀ z : ℂ,
        (z = 0 ∨ z = 1 ∨ z = tC n ∨ z = -tC n) →
        |(if b = 0 then z.re else z.im)| ≤ (R : ℝ) := by
      intro z hz
      rcases hz with rfl | rfl | rfl | rfl
      · split_ifs <;> simp [Nat.cast_nonneg]
      · split_ifs <;> simp [h1R, Nat.cast_nonneg]
      · split_ifs <;> simp [tC, ht1, Nat.cast_nonneg]
      · split_ifs <;> simp [tC, ht1, Nat.cast_nonneg]
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, hd⟩
    apply hcomplex_bound
    fin_cases k
    · rcases r with ⟨m, mu⟩
      rcases c with ⟨i, j', ju⟩
      cases mu; cases ju
      change conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ) 0 (m, ()) (i, (j', ())) = 0 ∨
        conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ) 0 (m, ()) (i, (j', ())) = 1 ∨
        conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ) 0 (m, ()) (i, (j', ())) = tC n ∨
        conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ) 0 (m, ()) (i, (j', ())) = -tC n
      rw [conj_baseUnitalOps_mul]
      split_ifs
      · exact absurd (by assumption : m = i₀) (by
          intro hm0
          have hm1 : m = i₁ := by assumption
          exact hne (hm1.symm.trans hm0))
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Or.inr (by simp)))
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inl rfl
    · rcases r with ⟨m, mu⟩
      cases mu; cases c
      change conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ) 1 (m, ()) () = 0 ∨
        conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ) 1 (m, ()) () = 1 ∨
        conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ) 1 (m, ()) () = tC n ∨
        conjOps (fun _ => shearGL d hd (tC n)) (baseUnitalOps d hd ℂ) 1 (m, ()) () = -tC n
      rw [conj_baseUnitalOps_unit]
      split_ifs
      · exact absurd (by assumption : m = i₀) (by
          intro hm0
          have hm1 : m = i₁ := by assumption
          exact hne (hm1.symm.trans hm0))
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inr (Or.inr (Or.inl (by simp)))
      · exact Or.inl (by simp)
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

end OMA.P_mo_379055

theorem OMA.solution : type_of% @OMA.S_mo_379055.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_379055.satisfiesSpec_iff_compileSpecReal
  · exact OMA.P_mo_379055.satisfiesSpec_iff_compileSpecComplex
  · exact OMA.P_mo_379055.gridSearch_coverage
  · exact OMA.P_mo_379055.gridSearch_localization
  · intro spec R
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m ops hsat hbox
      have hsol : OMA.S_mo_379055.realOpsToVec spec.sig ops ∈
          OMA.S_mo_379055.SolSet (OMA.S_mo_379055.compileSpecReal spec) R :=
        ⟨hbox, (OMA.P_mo_379055.satisfiesSpec_iff_compileSpecReal spec ops).mp hsat⟩
      exact OMA.P_mo_379055.gridSearch_coverage _ R m _ _ hsol
    · intro U hU hsub
      apply OMA.P_mo_379055.gridSearch_localization _ R _ U hU
      intro x hx
      apply hsub
      refine ⟨hx.1, ?_⟩
      rw [OMA.P_mo_379055.satisfiesSpec_iff_compileSpecReal,
        OMA.P_mo_379055.realOpsToVec_realVecToOps]
      exact hx.2
    · intro m ops hsat hbox
      have hsol : OMA.S_mo_379055.complexOpsToVec spec.sig ops ∈
          OMA.S_mo_379055.SolSet (OMA.S_mo_379055.compileSpecComplex spec) R :=
        ⟨hbox, (OMA.P_mo_379055.satisfiesSpec_iff_compileSpecComplex spec ops).mp hsat⟩
      exact OMA.P_mo_379055.gridSearch_coverage _ R m _ _ hsol
    · intro U hU hsub
      apply OMA.P_mo_379055.gridSearch_localization _ R _ U hU
      intro x hx
      apply hsub
      refine ⟨hx.1, ?_⟩
      rw [OMA.P_mo_379055.satisfiesSpec_iff_compileSpecComplex,
        OMA.P_mo_379055.complexOpsToVec_complexVecToOps]
      exact hx.2
  · exact OMA.P_mo_379055.card_gridIndex
  · exact OMA.P_mo_379055.assocAlgSpec_counts
  · exact OMA.P_mo_379055.real_false_positive
  · exact OMA.P_mo_379055.complex_false_positive
  · exact fun spec g ops => OMA.P_mo_379055.satisfiesSpec_conjOps_iff spec g ops
  · exact fun spec g ops => OMA.P_mo_379055.satisfiesSpec_conjOps_iff spec g ops
  · exact OMA.P_mo_379055.infinite_real_gauge_orbit
  · exact OMA.P_mo_379055.infinite_complex_gauge_orbit
