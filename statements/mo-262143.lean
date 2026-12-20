import Mathlib

/-!
# How can this argument calculating the Haar measure on a parabolic subgroup be generalized to the non-split case?

Source: https://mathoverflow.net/questions/262143
Credit: @chenyangsu

MathOverflow 262143 recalls the split-case calculation of the Haar measure and modular character
of a parabolic subgroup P = M N of a connected reductive group G over a local field F, and asks how
that argument generalizes to the non-split case where the relative root subgroups U_alpha need not
be one-dimensional copies of F and need not be abelian.

In the non-split case, over any locally compact second-countable Hausdorff topological field F
(covering R, C, and every non-archimedean local field simultaneously), the unipotent radical N
admits a finite M-equivariant central Borel-Tits filtration with finite-dimensional F-vector space
graded pieces V_i = N_i / N_{i+1} = F^{d_i}. In these graded coordinates, N is homeomorphic to the
product of the V_i with lower-triangular unipotent multiplication and a lower-triangular F-linear
conjugation action of M whose diagonal blocks A_i(m) lie in GL(d_i, F).

We formalize the complete non-split generalization in three parts:
1. For any such triangularly filtered unipotent group N with Levi action of M over F, the product
   Haar measure mu_N is bi-invariant (so N is unimodular without assuming N is abelian), conjugation
   by m in M scales mu_N by the product of the Haar moduli of det(A_i(m)), the reciprocal
   delta(m) = (prod_i |det A_i(m)|_F)^{-1} is a positive group homomorphism M -> R>=0 satisfying
   mu_N(E) = delta(m) * mu_N(m . E) and vanishing on commutators [M, M], and the twisted product
   delta(m) dn d_L m is left-invariant on the semidirect product P = N M.
2. Specialization to a maximal F-split torus T acting diagonally via relative roots alpha with
   arbitrary multiplicities m_alpha = dim_F(g_alpha), giving the scaling factor
   prod_alpha |alpha(a)|_F^{m_alpha}.
3. Concrete non-split quasi-split SU(2, 1) benchmark: the 3-dimensional non-abelian Heisenberg
   unipotent radical N = C x R with relative root multiplicities dim_R(g_alpha) = 2 and
   dim_R(g_{2 alpha}) = 1, Levi action of C* (scaling by |w|^4), and split torus R* (scaling by
   |a|^4 = |a|^2 * |a^2|^1).
-/

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal

namespace OMA.S_mo_262143

/-- Graded finite-dimensional F-vector space underlying a Borel-Tits filtration of length r
with graded dimensions d_0, ..., d_{r-1}. -/
abbrev GradedVec (F : Type) {r : ℕ} (d : Fin r → ℕ) : Type :=
  ∀ i : Fin r, Fin (d i) → F

/-- The canonical Haar modulus on a locally compact topological field F, extending
MeasureTheory.distribHaarChar F : Fˣ →* ℝ≥0 by 0 at 0. -/
noncomputable def fieldModulus (F : Type) [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [LocallyCompactSpace F] (a : F) : ℝ≥0 := by
  classical
  exact if h : a = 0 then 0 else MeasureTheory.distribHaarChar F (Units.mk0 a h)

/-- Product of additive Haar measures on the graded pieces of GradedVec F d. -/
noncomputable def gradedMeasure {F : Type} [MeasurableSpace F] (μF : Measure F)
    {r : ℕ} (d : Fin r → ℕ) : Measure (GradedVec F d) :=
  Measure.pi fun i => Measure.pi fun _ : Fin (d i) => μF

/-- Pushforward of the graded product measure along a Borel-Tits coordinate homeomorphism. -/
noncomputable def unipotentMeasure {F N : Type} [TopologicalSpace F] [MeasurableSpace F]
    [TopologicalSpace N] [MeasurableSpace N] (μF : Measure F) {r : ℕ} (d : Fin r → ℕ)
    (e : N ≃ₜ GradedVec F d) : Measure N :=
  (gradedMeasure μF d).map e.symm

/-- A Borel-Tits triangular unipotent coordinate chart on a topological group N acted on by M
via group automorphisms: multiplication has lower-triangular cocycle form and the M-action has
lower-triangular F-linear form on the graded pieces V_i = F^{d_i}. -/
structure TriangularUnipotentChart (F : Type) [Field F] [TopologicalSpace F]
    {r : ℕ} (d : Fin r → ℕ)
    (M : Type) [Group M]
    (N : Type) [Group N] [TopologicalSpace N] [MulDistribMulAction M N] where
  toHomeomorph : N ≃ₜ GradedVec F d
  cocycle : ∀ i : Fin r, GradedVec F d → GradedVec F d → (Fin (d i) → F)
  mul_coord : ∀ (x y : N) (i : Fin r),
    toHomeomorph (x * y) i =
      toHomeomorph x i + toHomeomorph y i + cocycle i (toHomeomorph x) (toHomeomorph y)
  cocycle_lt : ∀ (i : Fin r) (u₁ u₂ v₁ v₂ : GradedVec F d),
    (∀ j : Fin r, j < i → u₁ j = u₂ j ∧ v₁ j = v₂ j) →
    cocycle i u₁ v₁ = cocycle i u₂ v₂
  actLin : M → ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) F
  actShift : M → ∀ i : Fin r, GradedVec F d → (Fin (d i) → F)
  act_coord : ∀ (m : M) (x : N) (i : Fin r),
    toHomeomorph (m • x) i =
      (actLin m i).mulVec (toHomeomorph x i) + actShift m i (toHomeomorph x)
  actShift_lt : ∀ (m : M) (i : Fin r) (u₁ u₂ : GradedVec F d),
    (∀ j : Fin r, j < i → u₁ j = u₂ j) →
    actShift m i u₁ = actShift m i u₂

/-- Multiplicity dim_F(g_beta) of a relative root beta across all graded pieces. -/
def rootMult {r : ℕ} {d : Fin r → ℕ} {Φ : Type} [DecidableEq Φ]
    (rootOf : ∀ i : Fin r, Fin (d i) → Φ) (β : Φ) : ℕ :=
  ∑ i : Fin r, (Finset.univ.filter (fun k : Fin (d i) => rootOf i k = β)).card

/-- The 3-dimensional non-abelian Heisenberg unipotent radical of the minimal parabolic subgroup
of the non-split quasi-split real group SU(2, 1)(R), parameterized by (z, t) in C x R. -/
structure Heisenberg3 where
  z : ℂ
  t : ℝ

/-- Graded real dimensions [2, 1] of Heisenberg3 corresponding to dim_R(g_alpha) = 2 and
dim_R(g_{2 alpha}) = 1. -/
def heisenbergDim : Fin 2 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1

noncomputable instance : TopologicalSpace Heisenberg3 :=
  TopologicalSpace.induced (fun x : Heisenberg3 => (x.z, x.t)) inferInstance

noncomputable instance : MeasurableSpace Heisenberg3 :=
  MeasurableSpace.comap (fun x : Heisenberg3 => (x.z, x.t)) inferInstance

instance : BorelSpace Heisenberg3 where
  measurable_eq := by
    change MeasurableSpace.comap (fun x : Heisenberg3 => (x.z, x.t)) inferInstance =
      borel Heisenberg3
    rw [BorelSpace.measurable_eq (α := ℂ × ℝ), borel_comap]

instance : Group Heisenberg3 where
  one := ⟨0, 0⟩
  mul x y := ⟨x.z + y.z, x.t + y.t + (starRingEnd ℂ x.z * y.z).im⟩
  inv x := ⟨-x.z, -x.t⟩
  mul_assoc a b c := by
    cases a with | mk az at_ =>
    cases b with | mk bz bt =>
    cases c with | mk cz ct =>
    change Heisenberg3.mk ((az + bz) + cz)
        ((at_ + bt + (starRingEnd ℂ az * bz).im) + ct +
          (starRingEnd ℂ (az + bz) * cz).im) =
      Heisenberg3.mk (az + (bz + cz))
        (at_ + (bt + ct + (starRingEnd ℂ bz * cz).im) +
          (starRingEnd ℂ az * (bz + cz)).im)
    congr 1
    · ring
    · simp only [map_add, add_mul, mul_add, Complex.add_im]
      ring
  one_mul a := by
    cases a with | mk az at_ =>
    change Heisenberg3.mk (0 + az) (0 + at_ + (starRingEnd ℂ 0 * az).im) = ⟨az, at_⟩
    simp
  mul_one a := by
    cases a with | mk az at_ =>
    change Heisenberg3.mk (az + 0) (at_ + 0 + (starRingEnd ℂ az * 0).im) = ⟨az, at_⟩
    simp
  inv_mul_cancel a := by
    cases a with | mk az at_ =>
    change Heisenberg3.mk (-az + az) (-at_ + at_ + (starRingEnd ℂ (-az) * az).im) = ⟨0, 0⟩
    congr 1
    · ring
    · simp only [map_neg, neg_mul, Complex.neg_im, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_im]
      ring

instance : IsTopologicalGroup Heisenberg3 where
  continuous_mul := by
    rw [continuous_induced_rng]
    have hproj : Continuous (fun x : Heisenberg3 => (x.z, x.t)) := continuous_induced_dom
    have hz1 : Continuous (fun p : Heisenberg3 × Heisenberg3 => p.1.z) :=
      continuous_fst.comp (hproj.comp continuous_fst)
    have ht1 : Continuous (fun p : Heisenberg3 × Heisenberg3 => p.1.t) :=
      continuous_snd.comp (hproj.comp continuous_fst)
    have hz2 : Continuous (fun p : Heisenberg3 × Heisenberg3 => p.2.z) :=
      continuous_fst.comp (hproj.comp continuous_snd)
    have ht2 : Continuous (fun p : Heisenberg3 × Heisenberg3 => p.2.t) :=
      continuous_snd.comp (hproj.comp continuous_snd)
    exact (hz1.add hz2).prodMk
      ((ht1.add ht2).add (Complex.continuous_im.comp ((Complex.continuous_conj.comp hz1).mul hz2)))
  continuous_inv := by
    rw [continuous_induced_rng]
    have hproj : Continuous (fun x : Heisenberg3 => (x.z, x.t)) := continuous_induced_dom
    exact (continuous_fst.comp hproj).neg.prodMk (continuous_snd.comp hproj).neg

instance : MulDistribMulAction ℂˣ Heisenberg3 where
  smul w x := ⟨(w : ℂ) * x.z, Complex.normSq (w : ℂ) * x.t⟩
  one_smul x := by
    cases x with | mk xz xt =>
    change Heisenberg3.mk ((1 : ℂ) * xz) (Complex.normSq (1 : ℂ) * xt) = ⟨xz, xt⟩
    simp
  mul_smul w₁ w₂ x := by
    cases x with | mk xz xt =>
    change Heisenberg3.mk (((w₁ : ℂ) * (w₂ : ℂ)) * xz)
        (Complex.normSq ((w₁ : ℂ) * (w₂ : ℂ)) * xt) =
      Heisenberg3.mk ((w₁ : ℂ) * ((w₂ : ℂ) * xz))
        (Complex.normSq (w₁ : ℂ) * (Complex.normSq (w₂ : ℂ) * xt))
    congr 1
    · ring
    · rw [map_mul, mul_assoc]
  smul_one w := by
    change Heisenberg3.mk ((w : ℂ) * 0) (Complex.normSq (w : ℂ) * 0) = ⟨0, 0⟩
    simp
  smul_mul w x y := by
    cases x with | mk xz xt =>
    cases y with | mk yz yt =>
    change Heisenberg3.mk ((w : ℂ) * (xz + yz))
        (Complex.normSq (w : ℂ) * (xt + yt + (starRingEnd ℂ xz * yz).im)) =
      Heisenberg3.mk ((w : ℂ) * xz + (w : ℂ) * yz)
        (Complex.normSq (w : ℂ) * xt + Complex.normSq (w : ℂ) * yt +
          (starRingEnd ℂ ((w : ℂ) * xz) * ((w : ℂ) * yz)).im)
    congr 1
    · ring
    · have hconj : starRingEnd ℂ ((w : ℂ) * xz) * ((w : ℂ) * yz) =
          ((Complex.normSq (w : ℂ) : ℂ) * (starRingEnd ℂ xz * yz)) := by
        rw [map_mul]
        calc
          starRingEnd ℂ (w : ℂ) * starRingEnd ℂ xz * ((w : ℂ) * yz)
              = (starRingEnd ℂ (w : ℂ) * (w : ℂ)) * (starRingEnd ℂ xz * yz) := by ring
          _ = (Complex.normSq (w : ℂ) : ℂ) * (starRingEnd ℂ xz * yz) := by
              rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hconj, Complex.im_ofReal_mul]
      ring

instance : ContinuousConstSMul ℂˣ Heisenberg3 where
  continuous_const_smul w := by
    rw [continuous_induced_rng]
    have hproj : Continuous (fun x : Heisenberg3 => (x.z, x.t)) := continuous_induced_dom
    exact (continuous_const.mul (continuous_fst.comp hproj)).prodMk
      (continuous_const.mul (continuous_snd.comp hproj))

/-- Graded real coordinate homeomorphism identifying Heisenberg3 with R^2 x R^1. -/
noncomputable def heisenbergHomeomorph : Heisenberg3 ≃ₜ GradedVec ℝ heisenbergDim where
  toFun x i :=
    match i with
    | ⟨0, _⟩ => fun k =>
      match k with
      | ⟨0, _⟩ => x.z.re
      | ⟨1, _⟩ => x.z.im
    | ⟨1, _⟩ => fun _ => x.t
  invFun u := ⟨⟨u ⟨0, by decide⟩ ⟨0, by decide⟩, u ⟨0, by decide⟩ ⟨1, by decide⟩⟩,
    u ⟨1, by decide⟩ ⟨0, by decide⟩⟩
  left_inv x := by
    cases x with | mk xz xt =>
    cases xz
    rfl
  right_inv u := by
    funext i k
    match i with
    | ⟨0, _⟩ =>
      match k with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
    | ⟨1, _⟩ =>
      match k with
      | ⟨0, _⟩ => rfl
  continuous_toFun := by
    have hproj : Continuous (fun x : Heisenberg3 => (x.z, x.t)) := continuous_induced_dom
    refine continuous_pi fun i => ?_
    match i with
    | ⟨0, _⟩ =>
      refine continuous_pi fun k => ?_
      match k with
      | ⟨0, _⟩ => exact Complex.continuous_re.comp (continuous_fst.comp hproj)
      | ⟨1, _⟩ => exact Complex.continuous_im.comp (continuous_fst.comp hproj)
    | ⟨1, _⟩ =>
      refine continuous_pi fun _ => continuous_snd.comp hproj
  continuous_invFun := by
    rw [continuous_induced_rng]
    have h00 : Continuous (fun u : GradedVec ℝ heisenbergDim =>
        u ⟨0, by decide⟩ ⟨0, by decide⟩) :=
      (continuous_apply _).comp (continuous_apply _)
    have h01 : Continuous (fun u : GradedVec ℝ heisenbergDim =>
        u ⟨0, by decide⟩ ⟨1, by decide⟩) :=
      (continuous_apply _).comp (continuous_apply _)
    have h10 : Continuous (fun u : GradedVec ℝ heisenbergDim =>
        u ⟨1, by decide⟩ ⟨0, by decide⟩) :=
      (continuous_apply _).comp (continuous_apply _)
    exact (Complex.equivRealProdCLM.symm.continuous.comp (h00.prodMk h01)).prodMk h10

/-- The product Lebesgue Haar measure on Heisenberg3. -/
noncomputable def heisenbergMeasure : Measure Heisenberg3 :=
  unipotentMeasure (volume : Measure ℝ) heisenbergDim heisenbergHomeomorph

theorem main :
    (∀ {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
        [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
        [MeasurableSpace F] [BorelSpace F]
        (μF : Measure F) [μF.IsAddHaarMeasure]
        {r : ℕ} {d : Fin r → ℕ}
        {M : Type} [Group M]
        {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
        [MeasurableSpace N] [BorelSpace N]
        [MulDistribMulAction M N] [ContinuousConstSMul M N]
        (chart : TriangularUnipotentChart F d M N),
      let μN := unipotentMeasure μF d chart.toHomeomorph
      μN.IsHaarMeasure ∧
      μN.IsMulRightInvariant ∧
      ∃ δ : M →* ℝ≥0,
        (∀ m : M, δ m = (∏ i : Fin r, fieldModulus F (chart.actLin m i).det)⁻¹) ∧
        (∀ m : M, 0 < δ m) ∧
        (∀ (m : M) (E : Set N),
          μN ((fun x => m • x) '' E) =
            (∏ i : Fin r, fieldModulus F (chart.actLin m i).det) • μN E) ∧
        (∀ (m : M) (E : Set N),
          μN E = δ m • μN ((fun x => m • x) '' E)) ∧
        (∀ m₁ m₂ : M, δ (m₁ * m₂ * m₁⁻¹ * m₂⁻¹) = 1) ∧
        (∀ [MeasurableSpace M] [MeasurableMul M] (μM : Measure M) [μM.IsMulLeftInvariant]
            (m₀ : M) (n₀ : N) (f : N × M → ℝ≥0∞),
          ∫⁻ m, (δ m : ℝ≥0∞) * ∫⁻ n, f (n₀ * (m₀ • n), m₀ * m) ∂μN ∂μM =
            ∫⁻ m, (δ m : ℝ≥0∞) * ∫⁻ n, f (n, m) ∂μN ∂μM)) ∧
    (∀ {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
        [LocallyCompactSpace F] [SecondCountableTopology F] [T2Space F]
        [MeasurableSpace F] [BorelSpace F]
        (μF : Measure F) [μF.IsAddHaarMeasure]
        {r : ℕ} {d : Fin r → ℕ}
        {M : Type} [Group M]
        {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
        [MeasurableSpace N] [BorelSpace N]
        [MulDistribMulAction M N] [ContinuousConstSMul M N]
        (chart : TriangularUnipotentChart F d M N)
        {T : Type} [Group T] (ι : T →* M)
        {Φ : Type} [Fintype Φ] [DecidableEq Φ]
        (α : Φ → (T →* Fˣ))
        (rootOf : ∀ i : Fin r, Fin (d i) → Φ),
      (∀ (a : T) (i : Fin r),
        chart.actLin (ι a) i = Matrix.diagonal (fun k : Fin (d i) => (α (rootOf i k) a : F))) →
      let μN := unipotentMeasure μF d chart.toHomeomorph
      ∀ (a : T) (E : Set N),
        μN ((fun x => (ι a) • x) '' E) =
          (∏ β : Φ, fieldModulus F (α β a : F) ^ rootMult rootOf β) • μN E ∧
        μN E =
          (∏ β : Φ, fieldModulus F (α β a : F) ^ rootMult rootOf β)⁻¹ •
            μN ((fun x => (ι a) • x) '' E)) ∧
    ((∃ x y : Heisenberg3, x * y ≠ y * x) ∧
      heisenbergMeasure.IsHaarMeasure ∧
      heisenbergMeasure.IsMulRightInvariant ∧
      (∀ (w : ℂˣ) (E : Set Heisenberg3),
        heisenbergMeasure ((fun x => w • x) '' E) =
          (‖(w : ℂ)‖₊ ^ 4) • heisenbergMeasure E) ∧
      (∀ (a : ℝˣ) (E : Set Heisenberg3),
        heisenbergMeasure ((fun x => (Units.map Complex.ofRealHom.toMonoidHom a) • x) '' E) =
          (‖(a : ℝ)‖₊ ^ 4) • heisenbergMeasure E)) := by
  sorry

end OMA.S_mo_262143
