import OMAStatements.S_mo_396196
import Mathlib

open MeasureTheory Filter Topology BigOperators OMA.S_mo_396196

namespace OMA.P_mo_396196

/-! ### Section 1: Weighted-homogeneous smooth functions are weighted-homogeneous polynomials -/

def dilationCLM {n : ℕ} (α : Fin n → ℕ) (t : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (t ^ (α i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

lemma dilationCLM_apply {n : ℕ} (α : Fin n → ℕ) (t : ℝ) (x : Fin n → ℝ) :
    dilationCLM α t x = dilation α t x := by
  ext i
  simp [dilationCLM, dilation]

lemma contDiff_dilation {n : ℕ} (α : Fin n → ℕ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dilation α t) := by
  have h : dilation α t = dilationCLM α t := funext (fun x => (dilationCLM_apply α t x).symm)
  rw [h]
  exact (dilationCLM α t).contDiff

lemma tendsto_dilation_zero {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (x : Fin n → ℝ) :
    Tendsto (fun t : ℝ => dilation α t x) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [dilation, Pi.zero_apply]
  have h0 : Tendsto (fun t : ℝ => t ^ (α i)) (𝓝[>] 0) (𝓝 (0 ^ (α i))) :=
    (continuous_pow (α i)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_pow (Nat.one_le_iff_ne_zero.mp (hα i))] at h0
  simpa using h0.mul_const (x i)

lemma eq_zero_of_homog_lt {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {a b : ℕ} (hab : a < b)
    (hhom : ∀ t > 0, ∀ x, t ^ a * g x = t ^ b * g (dilation α t x)) :
    ∀ x, g x = 0 := by
  intro x
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), g x = t ^ (b - a) * g (dilation α t x) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := hhom t ht x
    have hpow : t ^ b = t ^ a * t ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab.le]
    rw [hpow, mul_assoc] at h1
    exact mul_left_cancel₀ (pow_ne_zero a ht.ne') h1
  have ht1 : Tendsto (fun _ : ℝ => g x) (𝓝[>] 0) (𝓝 (g x)) := tendsto_const_nhds
  have ht2 : Tendsto (fun t : ℝ => t ^ (b - a) * g (dilation α t x)) (𝓝[>] 0) (𝓝 (0 * g 0)) := by
    have hpow : Tendsto (fun t : ℝ => t ^ (b - a)) (𝓝[>] 0) (𝓝 (0 ^ (b - a))) :=
      (continuous_pow (b - a)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [zero_pow (Nat.sub_ne_zero_of_lt hab)] at hpow
    exact hpow.mul ((hg.tendsto 0).comp (tendsto_dilation_zero hα x))
  have ht1' : Tendsto (fun _ : ℝ => g x) (𝓝[>] 0) (𝓝 (0 * g 0)) :=
    ht2.congr' (heq.mono fun t ht => ht.symm)
  simpa using tendsto_nhds_unique ht1 ht1'

lemma eq_const_of_homog_zero {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    (hhom : ∀ t > 0, ∀ x, g (dilation α t x) = g x) :
    ∀ x, g x = g 0 := by
  intro x
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (dilation α t x) = g x := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hhom t ht x
  have ht1 : Tendsto (fun t : ℝ => g (dilation α t x)) (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg.tendsto 0).comp (tendsto_dilation_zero hα x)
  have ht2 : Tendsto (fun t : ℝ => g (dilation α t x)) (𝓝[>] 0) (𝓝 (g x)) :=
    tendsto_const_nhds.congr' (heq.mono fun t ht => ht.symm)
  exact (tendsto_nhds_unique ht1 ht2).symm

lemma fderiv_comp_dilation {n : ℕ} (α : Fin n → ℕ) (t : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin n → ℝ) → E} (hg : Differentiable ℝ g) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y => g (dilation α t y)) x v =
      fderiv ℝ g (dilation α t x) (dilation α t v) := by
  have h1 : HasFDerivAt (fun y => g (dilation α t y))
      ((fderiv ℝ g (dilation α t x)).comp (dilationCLM α t)) x := by
    have hd : HasFDerivAt (dilation α t) (dilationCLM α t) x := by
      have heq : dilation α t = dilationCLM α t := funext (fun y => (dilationCLM_apply α t y).symm)
      rw [heq]
      exact (dilationCLM α t).hasFDerivAt
    exact (hg (dilation α t x)).hasFDerivAt.comp x hd
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, dilationCLM_apply]

lemma euler_identity {n : ℕ} (α : Fin n → ℕ) {g : (Fin n → ℝ) → ℝ}
    (hg : Differentiable ℝ g) (d : ℕ)
    (hhom : ∀ t > 0, ∀ x, g (dilation α t x) = t ^ d * g x) (x : Fin n → ℝ) :
    (d : ℝ) * g x = ∑ r : Fin n, (α r : ℝ) * x r * fderiv ℝ g x (Pi.single r 1) := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ d * g x) ((d : ℝ) * g x) 1 := by
    have hp := (hasDerivAt_pow d (1 : ℝ)).mul_const (g x)
    simpa using hp
  have hdil : HasDerivAt (fun t : ℝ => dilation α t x) (fun r => (α r : ℝ) * x r) 1 := by
    rw [hasDerivAt_pi]
    intro r
    have hp := (hasDerivAt_pow (α r) (1 : ℝ)).mul_const (x r)
    simpa [dilation] using hp
  have h2 : HasDerivAt (fun t : ℝ => g (dilation α t x))
      (fderiv ℝ g (dilation α 1 x) (fun r => (α r : ℝ) * x r)) 1 :=
    (hg (dilation α 1 x)).hasFDerivAt.comp_hasDerivAt 1 hdil
  have hdil1 : dilation α 1 x = x := by
    ext r; simp [dilation]
  rw [hdil1] at h2
  have hev : (fun t : ℝ => g (dilation α t x)) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ => t ^ d * g x) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hhom t ht x
  have heq : (d : ℝ) * g x = fderiv ℝ g x (fun r => (α r : ℝ) * x r) :=
    h1.unique (h2.congr_of_eventuallyEq hev.symm)
  rw [heq]
  have hvec : (fun r => (α r : ℝ) * x r) = ∑ r : Fin n, ((α r : ℝ) * x r) • Pi.single r (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Weighted degree of a monomial exponent vector. -/
def wdeg {n : ℕ} (α : Fin n → ℕ) (m : Fin n →₀ ℕ) : ℕ :=
  m.sum fun i k => k * α i

def IsWeightedHomogPoly {n : ℕ} (α : Fin n → ℕ) (d : ℕ) (P : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ m ∈ P.support, wdeg α m = d

lemma isWeightedHomogPoly_zero {n : ℕ} (α : Fin n → ℕ) (d : ℕ) :
    IsWeightedHomogPoly α d 0 := by
  intro m hm; simp at hm

lemma isWeightedHomogPoly_C {n : ℕ} (α : Fin n → ℕ) (c : ℝ) :
    IsWeightedHomogPoly α 0 (MvPolynomial.C c) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  have hm0 : m = 0 := by
    by_contra h
    exact hm (if_neg (Ne.symm h))
  subst hm0
  simp [wdeg]

lemma isWeightedHomogPoly_add {n : ℕ} (α : Fin n → ℕ) (d : ℕ)
    {P Q : MvPolynomial (Fin n) ℝ} (hP : IsWeightedHomogPoly α d P)
    (hQ : IsWeightedHomogPoly α d Q) : IsWeightedHomogPoly α d (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

lemma isWeightedHomogPoly_smul {n : ℕ} (α : Fin n → ℕ) (d : ℕ) (c : ℝ)
    {P : MvPolynomial (Fin n) ℝ} (hP : IsWeightedHomogPoly α d P) :
    IsWeightedHomogPoly α d (c • P) := by
  intro m hm
  exact hP m (MvPolynomial.support_smul hm)

lemma isWeightedHomogPoly_sum {n : ℕ} (α : Fin n → ℕ) (d : ℕ) {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (hf : ∀ i ∈ s, IsWeightedHomogPoly α d (f i)) :
    IsWeightedHomogPoly α d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWeightedHomogPoly_zero α d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isWeightedHomogPoly_add α d (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma wdeg_add {n : ℕ} (α : Fin n → ℕ) (m₁ m₂ : Fin n →₀ ℕ) :
    wdeg α (m₁ + m₂) = wdeg α m₁ + wdeg α m₂ := by
  simp only [wdeg]
  rw [Finsupp.sum_add_index']
  · intro i; simp
  · intro i a b; ring

lemma wdeg_single {n : ℕ} (α : Fin n → ℕ) (r : Fin n) (k : ℕ) :
    wdeg α (Finsupp.single r k) = k * α r := by
  simp [wdeg]

lemma isWeightedHomogPoly_X_mul {n : ℕ} (α : Fin n → ℕ) (r : Fin n) (d : ℕ)
    {P : MvPolynomial (Fin n) ℝ} (hP : IsWeightedHomogPoly α d P) :
    IsWeightedHomogPoly α (α r + d) (MvPolynomial.X r * P) := by
  intro m hm
  have hmul := MvPolynomial.support_mul (MvPolynomial.X r) P hm
  rcases Finset.mem_add.mp hmul with ⟨a, ha, b, hb, hab⟩
  have ha' : a = Finsupp.single r 1 := by
    have := MvPolynomial.support_X (R := ℝ) (n := r)
    rw [this] at ha
    simpa using ha
  rw [← hab, wdeg_add, ha', wdeg_single, one_mul, hP b hb]

lemma exists_weightedHomogPoly_of_contDiff {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) :
    ∀ (d : ℕ) (g : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ t > 0, ∀ x, g (dilation α t x) = t ^ d * g x) →
      ∃ P : MvPolynomial (Fin n) ℝ, IsWeightedHomogPoly α d P ∧
        ∀ x, g x = MvPolynomial.eval x P := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g hg hhom
    by_cases hd : d = 0
    · subst hd
      refine ⟨MvPolynomial.C (g 0), isWeightedHomogPoly_C α (g 0), fun x => ?_⟩
      simp only [MvPolynomial.eval_C]
      exact eq_const_of_homog_zero hα hg.continuous (fun t ht y => by simpa using hhom t ht y) x
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      have hpart : ∀ r : Fin n, ∃ Pr : MvPolynomial (Fin n) ℝ,
          (if α r ≤ d then IsWeightedHomogPoly α (d - α r) Pr else Pr = 0) ∧
          ∀ x, fderiv ℝ g x (Pi.single r 1) = MvPolynomial.eval x Pr := by
        intro r
        let gr : (Fin n → ℝ) → ℝ := fun x => fderiv ℝ g x (Pi.single r 1)
        have hgr_smooth : ContDiff ℝ (⊤ : ℕ∞) gr := by
          have hfderiv : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
            hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
          exact hfderiv.clm_apply contDiff_const
        have hgr_hom : ∀ t > 0, ∀ x,
            t ^ (α r) * gr (dilation α t x) = t ^ d * gr x := by
          intro t ht x
          have hcomp := fderiv_comp_dilation α t (hg.differentiable (by simp)) x (Pi.single r 1)
          have hfeq : (fun y => g (dilation α t y)) = fun y => t ^ d * g y :=
            funext (hhom t ht)
          rw [hfeq] at hcomp
          have hsmul : fderiv ℝ (fun y => t ^ d * g y) x (Pi.single r 1) =
              t ^ d * fderiv ℝ g x (Pi.single r 1) := by
            have := ((hg.differentiable (by simp) x).hasFDerivAt.const_mul (t ^ d)).fderiv
            rw [this]
            simp
          rw [hsmul] at hcomp
          have hdil_single : dilation α t (Pi.single r (1 : ℝ)) =
              (t ^ (α r)) • Pi.single r (1 : ℝ) := by
            ext i
            by_cases hi : i = r <;> simp [dilation, hi]
          rw [hdil_single, map_smul, smul_eq_mul] at hcomp
          exact hcomp.symm
        by_cases har : α r ≤ d
        · have hlt : d - α r < d := Nat.sub_lt hd_pos (hα r)
          have hgr_hom' : ∀ t > 0, ∀ x, gr (dilation α t x) = t ^ (d - α r) * gr x := by
            intro t ht x
            have h1 := hgr_hom t ht x
            have hpow : t ^ d = t ^ (α r) * t ^ (d - α r) := by
              rw [← pow_add, Nat.add_sub_of_le har]
            rw [hpow, mul_assoc] at h1
            exact mul_left_cancel₀ (pow_ne_zero (α r) ht.ne') h1
          rcases ih (d - α r) hlt gr hgr_smooth hgr_hom' with ⟨Pr, hPr_hom, hPr_eval⟩
          exact ⟨Pr, by simp [har, hPr_hom], hPr_eval⟩
        · have hlt : d < α r := Nat.lt_of_not_ge har
          have hzero : ∀ x, gr x = 0 :=
            eq_zero_of_homog_lt hα hgr_smooth.continuous hlt
              (fun t ht x => (hgr_hom t ht x).symm)
          exact ⟨0, by simp [har], fun x => by simp [gr, hzero x]⟩
      choose P hP_hom hP_eval using hpart
      let Q : MvPolynomial (Fin n) ℝ :=
        ((d : ℝ)⁻¹) • ∑ r : Fin n, ((α r : ℝ)) • (MvPolynomial.X r * P r)
      refine ⟨Q, ?_, ?_⟩
      · apply isWeightedHomogPoly_smul
        apply isWeightedHomogPoly_sum
        intro r _
        apply isWeightedHomogPoly_smul
        by_cases har : α r ≤ d
        · have hPr := hP_hom r
          simp only [har, ↓reduceIte] at hPr
          have hmul := isWeightedHomogPoly_X_mul α r (d - α r) hPr
          rwa [Nat.add_sub_of_le har] at hmul
        · have hPr := hP_hom r
          simp only [har, ↓reduceIte] at hPr
          rw [hPr, mul_zero]
          exact isWeightedHomogPoly_zero α d
      · intro x
        have heul := euler_identity α (hg.differentiable (by simp)) d hhom x
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
        have hgx : g x = (d : ℝ)⁻¹ * ∑ r : Fin n, (α r : ℝ) * x r * fderiv ℝ g x (Pi.single r 1) := by
          rw [← heul, inv_mul_cancel_left₀ hd_ne]
        rw [hgx]
        simp only [Q, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, map_sum,
          MvPolynomial.eval_X]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hP_eval r x]
        ring

lemma mvPolynomial_eval_injective {n : ℕ} :
    Function.Injective (fun P : MvPolynomial (Fin n) ℝ => fun x : Fin n → ℝ => MvPolynomial.eval x P) := by
  intro P Q h
  exact MvPolynomial.funext fun x => congr_fun h x

/-! ### Section 2: Homogeneous vector fields, polynomial representation, and grading of lieAlg X -/

def HomogVF {n : ℕ} (α : Fin n → ℕ) (k : ℕ) : Submodule ℝ ((Fin n → ℝ) → (Fin n → ℝ)) where
  carrier := {V | ContDiff ℝ (⊤ : ℕ∞) V ∧
    ∀ t > 0, ∀ x i, t ^ (α i) * V x i = t ^ k * V (dilation α t x) i}
  add_mem' := fun {Y Z} hY hZ => by
    refine ⟨hY.1.add hZ.1, fun t ht x i => ?_⟩
    simp only [Pi.add_apply]
    linarith [hY.2 t ht x i, hZ.2 t ht x i]
  zero_mem' := ⟨contDiff_const, fun _ _ _ _ => by simp⟩
  smul_mem' := fun c {Y} hY => by
    refine ⟨contDiff_const.smul hY.1, fun t ht x i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have := hY.2 t ht x i
    linarith [congr_arg (c * ·) this]

lemma mem_homogVF_one_of_H1 {n m : ℕ} {α : Fin n → ℕ}
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX_smooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j))
    (hH1 : ∀ (j : Fin m) (t : ℝ), 0 < t →
      ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ x : Fin n → ℝ,
        applyVF (X j) (f ∘ dilation α t) x =
          t * applyVF (X j) f (dilation α t x))
    (j : Fin m) : X j ∈ HomogVF α 1 := by
  refine ⟨hX_smooth j, fun t ht x i => ?_⟩
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin n → ℝ => y i) := contDiff_apply ℝ ℝ i
  have h := hH1 j t ht (fun y => y i) hf x
  simp only [applyVF] at h
  have h1 : fderiv ℝ (fun y : Fin n → ℝ => y i) (dilation α t x) (X j (dilation α t x)) =
      X j (dilation α t x) i := by
    have hp : (fun y : Fin n → ℝ => y i) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i := rfl
    rw [hp, ContinuousLinearMap.fderiv]
    rfl
  have h2 : fderiv ℝ ((fun y : Fin n → ℝ => y i) ∘ dilation α t) x (X j x) =
      t ^ (α i) * X j x i := by
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      (t ^ (α i)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
    have hp : ((fun y : Fin n → ℝ => y i) ∘ dilation α t) = L := by
      ext y; simp [L, dilation]
    rw [hp, L.fderiv]
    simp [L]
  rw [h1, h2] at h
  simpa using h

lemma lieBracket_mem_homogVF {n : ℕ} {α : Fin n → ℕ} {k ℓ : ℕ}
    {Y Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hY : Y ∈ HomogVF α k) (hZ : Z ∈ HomogVF α ℓ) :
    lieBracket Y Z ∈ HomogVF α (k + ℓ) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (lieBracket Y Z) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ Z x (Y x)) :=
      (hZ.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hY.1
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ Y x (Z x)) :=
      (hY.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hZ.1
    exact h1.sub h2
  refine ⟨hsm, fun t ht x i => ?_⟩
  have haux : ∀ {A B : (Fin n → ℝ) → (Fin n → ℝ)} {a b : ℕ},
      A ∈ HomogVF α a → B ∈ HomogVF α b →
      t ^ (α i) * fderiv ℝ B x (A x) i = t ^ (a + b) * fderiv ℝ B (dilation α t x) (A (dilation α t x)) i := by
    intro A B a b hA hB
    have hB_eq : (fun y => dilation α t (B y)) = fun y => (t ^ b) • B (dilation α t y) := by
      ext y r
      simp [dilation, hB.2 t ht y r]
    have hderiv1 : HasFDerivAt (fun y => dilation α t (B y))
        ((dilationCLM α t).comp (fderiv ℝ B x)) x := by
      have hd : HasFDerivAt (dilation α t) (dilationCLM α t) (B x) := by
        have heq : dilation α t = dilationCLM α t := funext (fun y => (dilationCLM_apply α t y).symm)
        rw [heq]; exact (dilationCLM α t).hasFDerivAt
      exact hd.comp x (hB.1.differentiable (by simp) x).hasFDerivAt
    have hderiv2 : HasFDerivAt (fun y => (t ^ b) • B (dilation α t y))
        ((t ^ b) • ((fderiv ℝ B (dilation α t x)).comp (dilationCLM α t))) x := by
      have hd : HasFDerivAt (dilation α t) (dilationCLM α t) x := by
        have heq : dilation α t = dilationCLM α t := funext (fun y => (dilationCLM_apply α t y).symm)
        rw [heq]; exact (dilationCLM α t).hasFDerivAt
      exact ((hB.1.differentiable (by simp) (dilation α t x)).hasFDerivAt.comp x hd).const_smul (t ^ b)
    rw [hB_eq] at hderiv1
    have hfeq := hderiv1.unique hderiv2
    have happ := congr_arg (fun L => L (A x) i) hfeq
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul,
      dilationCLM_apply, Pi.smul_apply, smul_eq_mul, dilation] at happ
    have hA_eq : dilation α t (A x) = (t ^ a) • A (dilation α t x) := by
      ext r; simp [dilation, hA.2 t ht x r]
    rw [hA_eq, map_smul, Pi.smul_apply, smul_eq_mul] at happ
    rw [happ, pow_add]
    ring
  simp only [lieBracket, Pi.sub_apply]
  have h1 := haux hY hZ
  have h2 := haux hZ hY
  rw [add_comm ℓ k] at h2
  linarith

lemma homogVF_coord_zero_of_lt {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {k : ℕ} {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : V ∈ HomogVF α k)
    {i : Fin n} (hi : α i < k) (x : Fin n → ℝ) : V x i = 0 := by
  exact eq_zero_of_homog_lt hα ((continuous_apply i).comp hV.1.continuous) hi
    (fun t ht y => hV.2 t ht y i) x

lemma homogVF_coord_const_of_eq {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {k : ℕ} {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : V ∈ HomogVF α k)
    {i : Fin n} (hi : α i = k) (x : Fin n → ℝ) : V x i = V 0 i := by
  apply eq_const_of_homog_zero hα ((continuous_apply i).comp hV.1.continuous)
  intro t ht y
  have h := hV.2 t ht y i
  rw [hi] at h
  exact (mul_left_cancel₀ (pow_ne_zero k ht.ne') h).symm

lemma homogVF_coord_zero_at_zero_of_gt {n : ℕ} {α : Fin n → ℕ}
    {k : ℕ} {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : V ∈ HomogVF α k)
    {i : Fin n} (hi : k < α i) : V 0 i = 0 := by
  have h := hV.2 2 (by norm_num) 0 i
  have hdil0 : dilation α 2 (0 : Fin n → ℝ) = 0 := by ext r; simp [dilation]
  rw [hdil0] at h
  have hne : (2 : ℝ) ^ (α i) ≠ (2 : ℝ) ^ k := by
    intro heq
    have : (2 : ℝ) ^ k < (2 : ℝ) ^ (α i) := pow_lt_pow_right₀ (by norm_num) hi
    linarith
  by_contra hv
  exact hne (mul_right_cancel₀ hv h)

lemma homogVF_eq_zero_of_gt_max {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s k : ℕ} (hs : ∀ i, α i ≤ s) (hk : s < k)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : V ∈ HomogVF α k) : V = 0 := by
  ext x i
  exact homogVF_coord_zero_of_lt hα hV (lt_of_le_of_lt (hs i) hk) x

lemma homogVF_exists_poly {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {k : ℕ} {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : V ∈ HomogVF α k) (i : Fin n) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      (∀ m ∈ P.support, wdeg α m + k = α i) ∧
      ∀ x, V x i = MvPolynomial.eval x P := by
  by_cases hi : k ≤ α i
  · have hhom : ∀ t > 0, ∀ x, V (dilation α t x) i = t ^ (α i - k) * V x i := by
      intro t ht x
      have h := hV.2 t ht x i
      have hpow : t ^ (α i) = t ^ k * t ^ (α i - k) := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      rw [hpow, mul_assoc] at h
      exact (mul_left_cancel₀ (pow_ne_zero k ht.ne') h).symm
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x => V x i) :=
      (contDiff_apply ℝ ℝ i).comp hV.1
    rcases exists_weightedHomogPoly_of_contDiff hα (α i - k) (fun x => V x i) hsm hhom with
      ⟨P, hP_hom, hP_eval⟩
    refine ⟨P, fun m hm => ?_, hP_eval⟩
    rw [hP_hom m hm, Nat.sub_add_cancel hi]
  · refine ⟨0, fun m hm => by simp at hm, fun x => ?_⟩
    simp [homogVF_coord_zero_of_lt hα hV (Nat.lt_of_not_ge hi) x]

/-- Polynomials of weighted degree <= d. -/
def polyLe {n : ℕ} (α : Fin n → ℕ) (d : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  carrier := {P | ∀ m ∈ P.support, wdeg α m ≤ d}
  add_mem' := fun {P Q} hP hQ m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hP m h
    · exact hQ m h
  zero_mem' := fun m hm => by simp at hm
  smul_mem' := fun c {P} hP m hm => hP m (MvPolynomial.support_smul hm)

lemma finiteDimensional_polyLe {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (d : ℕ) :
    FiniteDimensional ℝ (polyLe α d) := by
  let S : Finset (MvPolynomial (Fin n) ℝ) :=
    Finset.univ.image (fun f : Fin n → Fin (d + 1) =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i : ℕ))) (1 : ℝ))
  have hle : polyLe α d ≤ Submodule.span ℝ (S : Set (MvPolynomial (Fin n) ℝ)) := by
    intro P hP
    rw [MvPolynomial.as_sum P]
    apply Submodule.sum_mem
    intro m hm
    have hm_le : ∀ i : Fin n, m i ≤ d := by
      intro i
      have h1 : m i * α i ≤ wdeg α m := by
        by_cases hmi : m i = 0
        · simp [hmi]
        · exact Finset.single_le_sum (f := fun r => m r * α r) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hmi)
      have h2 : m i ≤ m i * α i := Nat.le_mul_of_pos_right (m i) (hα i)
      exact le_trans (le_trans h2 h1) (hP m hm)
    have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m P) =
        (MvPolynomial.coeff m P) • MvPolynomial.monomial m (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hm_le i)⟩, ?_⟩
    congr 1
    ext i
    simp
  have : FiniteDimensional ℝ (Submodule.span ℝ (S : Set (MvPolynomial (Fin n) ℝ))) :=
    FiniteDimensional.span_of_finite ℝ S.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

lemma homogVF_indep {n : ℕ} {α : Fin n → ℕ} (s : ℕ)
    {Y : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hY : ∀ k ∈ Finset.Icc 1 s, Y k ∈ HomogVF α k)
    (hsum : ∑ k ∈ Finset.Icc 1 s, Y k = 0) :
    ∀ k ∈ Finset.Icc 1 s, Y k = 0 := by
  intro k₀ hk₀
  ext x i
  have hval : ∀ t : ℝ, 0 < t → ∑ k ∈ Finset.Icc 1 s, Y k x i * t ^ (s - k) = 0 := by
    intro t ht
    have h0 : (∑ k ∈ Finset.Icc 1 s, Y k) (dilation α t x) i = 0 := by
      rw [hsum]; simp
    rw [Finset.sum_apply, Finset.sum_apply] at h0
    have h1 : ∑ k ∈ Finset.Icc 1 s, t ^ (s - k) * (t ^ k * Y k (dilation α t x) i) = 0 := by
      have : ∀ k ∈ Finset.Icc 1 s,
          t ^ (s - k) * (t ^ k * Y k (dilation α t x) i) = t ^ s * Y k (dilation α t x) i := by
        intro k hk
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.mem_Icc.mp hk).2]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h0, mul_zero]
    have h2 : ∑ k ∈ Finset.Icc 1 s, t ^ (s - k) * (t ^ (α i) * Y k x i) = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(hY k hk).2 t ht x i]
    have h3 : t ^ (α i) * ∑ k ∈ Finset.Icc 1 s, Y k x i * t ^ (s - k) = 0 := by
      rw [Finset.mul_sum, ← h2]
      refine Finset.sum_congr rfl fun k _ => by ring
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero (α i) ht.ne')
  let P : Polynomial ℝ := ∑ k ∈ Finset.Icc 1 s, Polynomial.C (Y k x i) * Polynomial.X ^ (s - k)
  have hP_eval : ∀ t > 0, P.eval t = 0 := by
    intro t ht
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact hval t ht
  have hP_zero : P = 0 := by
    by_contra hne
    have hfin : {t : ℝ | P.IsRoot t}.Finite := by
      have hsub : {t : ℝ | P.IsRoot t} ⊆ (P.roots.toFinset : Set ℝ) := by
        intro t ht
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact ht
      exact (P.roots.toFinset.finite_toSet).subset hsub
    have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    have hsub2 : Set.Ioi (0 : ℝ) ⊆ {t : ℝ | P.IsRoot t} := fun t ht => hP_eval t ht
    exact hinf (hfin.subset hsub2)
  have hcoeff : P.coeff (s - k₀) = 0 := by rw [hP_zero]; simp
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  rw [Finset.sum_eq_single k₀] at hcoeff
  · simpa using hcoeff
  · intro k hk hne
    have hne_sub : s - k₀ ≠ s - k := by
      intro heq
      have hk1 := (Finset.mem_Icc.mp hk).2
      have hk0 := (Finset.mem_Icc.mp hk₀).2
      omega
    simp [hne_sub]
  · intro h; exact absurd hk₀ h

/-- Sum of homogeneous vector fields of degrees 1..s. -/
def HomogPolySpace {n : ℕ} (α : Fin n → ℕ) (s : ℕ) :
    Submodule ℝ ((Fin n → ℝ) → (Fin n → ℝ)) :=
  ⨆ k ∈ Finset.Icc 1 s, HomogVF α k

lemma mem_homogPolySpace_iff {n : ℕ} (α : Fin n → ℕ) (s : ℕ)
    (V : (Fin n → ℝ) → (Fin n → ℝ)) :
    V ∈ HomogPolySpace α s ↔
      ∃ Y : ℕ → (Fin n → ℝ) → (Fin n → ℝ),
        (∀ k ∈ Finset.Icc 1 s, Y k ∈ HomogVF α k) ∧
        V = ∑ k ∈ Finset.Icc 1 s, Y k := by
  constructor
  · intro hV
    have hspan : HomogPolySpace α s =
        Submodule.span ℝ (⋃ k ∈ Finset.Icc 1 s, (HomogVF α k : Set ((Fin n → ℝ) → (Fin n → ℝ)))) := by
      simp [HomogPolySpace, Submodule.span_iUnion]
    rw [hspan] at hV
    refine Submodule.span_induction (p := fun V _ =>
      ∃ Y : ℕ → (Fin n → ℝ) → (Fin n → ℝ),
        (∀ k ∈ Finset.Icc 1 s, Y k ∈ HomogVF α k) ∧
        V = ∑ k ∈ Finset.Icc 1 s, Y k) ?_ ?_ ?_ ?_ hV
    · intro x hx
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx
      rcases hx with ⟨k, hk, hxk⟩
      refine ⟨fun r => if r = k then x else 0, fun r _ => ?_, ?_⟩
      · dsimp only
        split_ifs with h
        · subst h; exact hxk
        · exact zero_mem _
      · rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd hk h
    · exact ⟨fun _ => 0, fun _ _ => zero_mem _, by simp⟩
    · intro x y _ _ ⟨Yx, hYx, hx⟩ ⟨Yy, hYy, hy⟩
      refine ⟨fun k => Yx k + Yy k, fun k hk => add_mem (hYx k hk) (hYy k hk), ?_⟩
      rw [hx, hy, Finset.sum_add_distrib]
    · intro c x _ ⟨Yx, hYx, hx⟩
      refine ⟨fun k => c • Yx k, fun k hk => Submodule.smul_mem _ c (hYx k hk), ?_⟩
      rw [hx, Finset.smul_sum]
  · rintro ⟨Y, hY, rfl⟩
    apply Submodule.sum_mem
    intro k hk
    exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk (hY k hk))

lemma lieBracket_add_left {n : ℕ} {Y₁ Y₂ Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hY₁ : Differentiable ℝ Y₁) (hY₂ : Differentiable ℝ Y₂) :
    lieBracket (Y₁ + Y₂) Z = lieBracket Y₁ Z + lieBracket Y₂ Z := by
  ext x i
  simp only [lieBracket, Pi.add_apply, Pi.sub_apply, map_add]
  have hf : fderiv ℝ (Y₁ + Y₂) x = fderiv ℝ Y₁ x + fderiv ℝ Y₂ x :=
    ((hY₁ x).hasFDerivAt.add (hY₂ x).hasFDerivAt).fderiv
  rw [hf]
  change fderiv ℝ Z x (Y₁ x) i + fderiv ℝ Z x (Y₂ x) i -
      (fderiv ℝ Y₁ x (Z x) i + fderiv ℝ Y₂ x (Z x) i) =
    fderiv ℝ Z x (Y₁ x) i - fderiv ℝ Y₁ x (Z x) i +
      (fderiv ℝ Z x (Y₂ x) i - fderiv ℝ Y₂ x (Z x) i)
  ring

lemma lieBracket_add_right {n : ℕ} {Y Z₁ Z₂ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hZ₁ : Differentiable ℝ Z₁) (hZ₂ : Differentiable ℝ Z₂) :
    lieBracket Y (Z₁ + Z₂) = lieBracket Y Z₁ + lieBracket Y Z₂ := by
  ext x i
  simp only [lieBracket, Pi.add_apply, Pi.sub_apply, map_add]
  have hf : fderiv ℝ (Z₁ + Z₂) x = fderiv ℝ Z₁ x + fderiv ℝ Z₂ x :=
    ((hZ₁ x).hasFDerivAt.add (hZ₂ x).hasFDerivAt).fderiv
  rw [hf]
  change (fderiv ℝ Z₁ x (Y x) i + fderiv ℝ Z₂ x (Y x) i) -
      (fderiv ℝ Y x (Z₁ x) i + fderiv ℝ Y x (Z₂ x) i) =
    fderiv ℝ Z₁ x (Y x) i - fderiv ℝ Y x (Z₁ x) i +
      (fderiv ℝ Z₂ x (Y x) i - fderiv ℝ Y x (Z₂ x) i)
  ring

lemma lieBracket_sum_left {n : ℕ} {ι : Type*} (t : Finset ι)
    (Y : ι → (Fin n → ℝ) → (Fin n → ℝ)) (Z : (Fin n → ℝ) → (Fin n → ℝ))
    (hY : ∀ k ∈ t, Differentiable ℝ (Y k)) :
    lieBracket (∑ k ∈ t, Y k) Z = ∑ k ∈ t, lieBracket (Y k) Z := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    ext x i
    simp [lieBracket]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_diff : Differentiable ℝ (∑ k ∈ t, Y k) := by
      have heq : (∑ k ∈ t, Y k) = fun y => ∑ k ∈ t, Y k y := by ext y; simp
      rw [heq]
      exact Differentiable.fun_sum fun k hk => hY k (Finset.mem_insert_of_mem hk)
    rw [lieBracket_add_left (hY a (Finset.mem_insert_self a t)) hsum_diff,
      ih (fun k hk => hY k (Finset.mem_insert_of_mem hk))]

lemma lieBracket_sum_right {n : ℕ} {ι : Type*} (t : Finset ι)
    (Y : (Fin n → ℝ) → (Fin n → ℝ)) (Z : ι → (Fin n → ℝ) → (Fin n → ℝ))
    (hZ : ∀ k ∈ t, Differentiable ℝ (Z k)) :
    lieBracket Y (∑ k ∈ t, Z k) = ∑ k ∈ t, lieBracket Y (Z k) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    ext x i
    simp [lieBracket]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_diff : Differentiable ℝ (∑ k ∈ t, Z k) := by
      have heq : (∑ k ∈ t, Z k) = fun y => ∑ k ∈ t, Z k y := by ext y; simp
      rw [heq]
      exact Differentiable.fun_sum fun k hk => hZ k (Finset.mem_insert_of_mem hk)
    rw [lieBracket_add_right (hZ a (Finset.mem_insert_self a t)) hsum_diff,
      ih (fun k hk => hZ k (Finset.mem_insert_of_mem hk))]

lemma lieBracket_smul_left {n : ℕ} (c : ℝ) {Y Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hY : Differentiable ℝ Y) :
    lieBracket (c • Y) Z = c • lieBracket Y Z := by
  ext x i
  simp only [lieBracket, Pi.smul_apply, Pi.sub_apply, map_smul, smul_eq_mul]
  have hf : fderiv ℝ (c • Y) x = c • fderiv ℝ Y x :=
    ((hY x).hasFDerivAt.const_smul c).fderiv
  rw [hf]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma lieBracket_smul_right {n : ℕ} (c : ℝ) {Y Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hZ : Differentiable ℝ Z) :
    lieBracket Y (c • Z) = c • lieBracket Y Z := by
  ext x i
  simp only [lieBracket, Pi.smul_apply, Pi.sub_apply, map_smul, smul_eq_mul]
  have hf : fderiv ℝ (c • Z) x = c • fderiv ℝ Z x :=
    ((hZ x).hasFDerivAt.const_smul c).fderiv
  rw [hf]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma homogPolySpace_contDiff {n : ℕ} {α : Fin n → ℕ} {s : ℕ}
    {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : V ∈ HomogPolySpace α s) :
    ContDiff ℝ (⊤ : ℕ∞) V := by
  rcases (mem_homogPolySpace_iff α s V).mp hV with ⟨Y, hY, rfl⟩
  have heq : (∑ k ∈ Finset.Icc 1 s, Y k) = fun x => ∑ k ∈ Finset.Icc 1 s, Y k x := by ext x; simp
  rw [heq]
  exact ContDiff.sum fun k hk => (hY k hk).1

lemma homogPolySpace_lieBracket_mem {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs : ∀ i, α i ≤ s)
    {Y Z : (Fin n → ℝ) → (Fin n → ℝ)}
    (hY : Y ∈ HomogPolySpace α s) (hZ : Z ∈ HomogPolySpace α s) :
    lieBracket Y Z ∈ HomogPolySpace α s := by
  rcases (mem_homogPolySpace_iff α s Y).mp hY with ⟨f, hf, rfl⟩
  rcases (mem_homogPolySpace_iff α s Z).mp hZ with ⟨g, hg, rfl⟩
  rw [lieBracket_sum_left _ _ _ (fun k hk => (hf k hk).1.differentiable (by simp))]
  apply Submodule.sum_mem
  intro k hk
  rw [lieBracket_sum_right _ _ _ (fun ℓ hℓ => (hg ℓ hℓ).1.differentiable (by simp))]
  apply Submodule.sum_mem
  intro ℓ hℓ
  have hbr := lieBracket_mem_homogVF (hf k hk) (hg ℓ hℓ)
  by_cases hle : k + ℓ ≤ s
  · have hmem : k + ℓ ∈ Finset.Icc 1 s :=
      Finset.mem_Icc.mpr ⟨le_trans (Finset.mem_Icc.mp hk).1 (Nat.le_add_right k ℓ), hle⟩
    exact Submodule.mem_iSup_of_mem (k + ℓ) (Submodule.mem_iSup_of_mem hmem hbr)
  · rw [homogVF_eq_zero_of_gt_max hα hs (Nat.lt_of_not_ge hle) hbr]
    exact zero_mem _

lemma lieAlg_le_homogPolySpace {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    lieAlg X ≤ HomogPolySpace α s := by
  apply sInf_le
  refine ⟨fun j => ?_, fun Y hY Z hZ => homogPolySpace_lieBracket_mem hα hs hY hZ⟩
  exact Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 j))

lemma lieAlg_eq_iSup_homog {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    lieAlg X = ⨆ k ∈ Finset.Icc 1 s, (lieAlg X ⊓ HomogVF α k) := by
  apply le_antisymm
  · apply sInf_le
    refine ⟨fun j => ?_, fun Y hY Z hZ => ?_⟩
    · have hXj_mem : X j ∈ lieAlg X := by
        apply Submodule.mem_sInf.mpr
        intro S hS; exact hS.1 j
      exact Submodule.mem_iSup_of_mem 1
        (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) ⟨hXj_mem, hX1 j⟩)
    · have hle_hom : (⨆ k ∈ Finset.Icc 1 s, (lieAlg X ⊓ HomogVF α k)) ≤ HomogPolySpace α s :=
        iSup₂_le fun k hk => le_trans inf_le_right
          (le_iSup₂ (f := fun k _ => HomogVF α k) k hk)
      have hspan : (⨆ k ∈ Finset.Icc 1 s, (lieAlg X ⊓ HomogVF α k)) =
          Submodule.span ℝ (⋃ k ∈ Finset.Icc 1 s,
            ((lieAlg X ⊓ HomogVF α k : Submodule ℝ _) : Set _)) := by
        simp [Submodule.span_iUnion]
      rw [hspan] at hY hZ
      refine Submodule.span_induction (p := fun A hA => lieBracket A Z ∈ _) ?_ ?_ ?_ ?_ hY
      · intro A hA
        simp only [Set.mem_iUnion, SetLike.mem_coe] at hA
        rcases hA with ⟨k, hk, hAk_alg, hAk_hom⟩
        refine Submodule.span_induction (p := fun B hB => lieBracket A B ∈ _) ?_ ?_ ?_ ?_ hZ
        · intro B hB
          simp only [Set.mem_iUnion, SetLike.mem_coe] at hB
          rcases hB with ⟨ℓ, hℓ, hBℓ_alg, hBℓ_hom⟩
          have hbr_alg : lieBracket A B ∈ lieAlg X := by
            apply Submodule.mem_sInf.mpr
            intro S hS
            exact hS.2 A (Submodule.mem_sInf.mp hAk_alg S hS) B (Submodule.mem_sInf.mp hBℓ_alg S hS)
          have hbr_hom := lieBracket_mem_homogVF hAk_hom hBℓ_hom
          by_cases hle : k + ℓ ≤ s
          · have hmem : k + ℓ ∈ Finset.Icc 1 s :=
              Finset.mem_Icc.mpr ⟨le_trans (Finset.mem_Icc.mp hk).1 (Nat.le_add_right k ℓ), hle⟩
            exact Submodule.mem_iSup_of_mem (k + ℓ) (Submodule.mem_iSup_of_mem hmem ⟨hbr_alg, hbr_hom⟩)
          · rw [homogVF_eq_zero_of_gt_max hα hs (Nat.lt_of_not_ge hle) hbr_hom]
            exact zero_mem _
        · have : lieBracket A 0 = 0 := by ext x i; simp [lieBracket]
          rw [this]; exact zero_mem _
        · intro B₁ B₂ hB₁ hB₂ ih₁ ih₂
          have h1 := (homogPolySpace_contDiff (hle_hom (hspan ▸ hB₁))).differentiable (by simp)
          have h2 := (homogPolySpace_contDiff (hle_hom (hspan ▸ hB₂))).differentiable (by simp)
          rw [lieBracket_add_right h1 h2]
          exact add_mem ih₁ ih₂
        · intro c B hB ih
          have h1 := (homogPolySpace_contDiff (hle_hom (hspan ▸ hB))).differentiable (by simp)
          rw [lieBracket_smul_right c h1]
          exact Submodule.smul_mem _ c ih
      · have : lieBracket 0 Z = 0 := by ext x i; simp [lieBracket]
        rw [this]; exact zero_mem _
      · intro A₁ A₂ hA₁ hA₂ ih₁ ih₂
        have h1 := (homogPolySpace_contDiff (hle_hom (hspan ▸ hA₁))).differentiable (by simp)
        have h2 := (homogPolySpace_contDiff (hle_hom (hspan ▸ hA₂))).differentiable (by simp)
        rw [lieBracket_add_left h1 h2]
        exact add_mem ih₁ ih₂
      · intro c A hA ih
        have h1 := (homogPolySpace_contDiff (hle_hom (hspan ▸ hA))).differentiable (by simp)
        rw [lieBracket_smul_left c h1]
        exact Submodule.smul_mem _ c ih
  · exact iSup₂_le fun _ _ => inf_le_left

/-! ### Section 3: Polynomial derivations, nilpotent exp/log, Duhamel, and BCH -/

/-- The derivation D_P(Q) = ∑ i, (∂_i Q) * P i on MvPolynomial (Fin n) ℝ. -/
noncomputable def polyDeriv {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, (LinearMap.mulRight ℝ (P i)).comp (MvPolynomial.pderiv i).toLinearMap

lemma polyDeriv_apply {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) (Q : MvPolynomial (Fin n) ℝ) :
    polyDeriv P Q = ∑ i : Fin n, MvPolynomial.pderiv i Q * P i := by
  simp [polyDeriv, LinearMap.sum_apply]

lemma polyDeriv_X {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) (i : Fin n) :
    polyDeriv P (MvPolynomial.X i) = P i := by
  rw [polyDeriv_apply]
  rw [Finset.sum_eq_single i]
  · simp [MvPolynomial.pderiv_X]
  · intro j _ hji
    simp [MvPolynomial.pderiv_X, Ne.symm hji]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma polyDeriv_C {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) (c : ℝ) :
    polyDeriv P (MvPolynomial.C c) = 0 := by
  simp [polyDeriv_apply]

lemma polyDeriv_mul {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (Q₁ Q₂ : MvPolynomial (Fin n) ℝ) :
    polyDeriv P (Q₁ * Q₂) = polyDeriv P Q₁ * Q₂ + Q₁ * polyDeriv P Q₂ := by
  simp only [polyDeriv_apply, MvPolynomial.pderiv_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma polyDeriv_lowers_wdeg {n : ℕ} {α : Fin n → ℕ} {k : ℕ}
    {P : Fin n → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, ∀ m ∈ (P i).support, wdeg α m + k ≤ α i)
    {d : ℕ} {Q : MvPolynomial (Fin n) ℝ} (hQ : Q ∈ polyLe α d) :
    ∀ m ∈ (polyDeriv P Q).support, wdeg α m + k ≤ d := by
  rw [polyDeriv_apply]
  intro m hm
  have hsum := MvPolynomial.support_sum hm
  rcases Finset.mem_biUnion.mp hsum with ⟨i, _, hmi⟩
  have hmul := MvPolynomial.support_mul (MvPolynomial.pderiv i Q) (P i) hmi
  rcases Finset.mem_add.mp hmul with ⟨a, ha, b, hb, hab⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at ha
  have haQ : a + Finsupp.single i 1 ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    rw [h0, zero_mul] at ha
    exact ha rfl
  have hwa : wdeg α a + α i ≤ d := by
    have := hQ (a + Finsupp.single i 1) haQ
    rwa [wdeg_add, wdeg_single, one_mul] at this
  have hwb := hP i b hb
  rw [← hab, wdeg_add]
  omega

lemma eval_polyDeriv_eq_fderiv {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (Q : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval x (polyDeriv P Q) =
      fderiv ℝ (fun y : Fin n → ℝ => MvPolynomial.eval y Q) x (fun i => MvPolynomial.eval x (P i)) := by
  have hdiff : ∀ R : MvPolynomial (Fin n) ℝ,
      HasFDerivAt (fun y : Fin n → ℝ => MvPolynomial.eval y R)
        (∑ i : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv i R)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C c =>
      simpa using hasFDerivAt_const c x
    | add R₁ R₂ ih₁ ih₂ =>
      have h := ih₁.fun_add ih₂
      have heq : (fun y => MvPolynomial.eval y (R₁ + R₂)) =
          fun y => MvPolynomial.eval y R₁ + MvPolynomial.eval y R₂ := by
        ext y; simp
      rw [heq]
      refine h.congr_fderiv ?_
      ext v
      simp [map_add, add_smul, Finset.sum_add_distrib]
    | mul_X R i ih =>
      have hx : HasFDerivAt (fun y : Fin n → ℝ => y i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      have h := ih.fun_mul hx
      have heq : (fun y => MvPolynomial.eval y (R * MvPolynomial.X i)) =
          fun y => MvPolynomial.eval y R * y i := by
        ext y; simp
      rw [heq]
      refine h.congr_fderiv ?_
      ext v
      have hL : ((MvPolynomial.eval x R • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i +
          x i • ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j R) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) v) =
          MvPolynomial.eval x R * v i +
            x i * ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j R) * v j := by
        simp [smul_eq_mul]
      have hR : (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j (R * MvPolynomial.X i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j) v =
          ∑ j : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv j R) * x i +
            MvPolynomial.eval x R * (if j = i then 1 else 0)) * v j := by
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
          ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i <;> simp [hji]
      rw [hL, hR]
      have hsplit : ∑ j : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv j R) * x i +
            MvPolynomial.eval x R * (if j = i then 1 else 0)) * v j =
          (∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j R) * x i * v j) +
          (∑ j : Fin n, MvPolynomial.eval x R * (if j = i then 1 else 0) * v j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsum2 : ∑ j : Fin n, MvPolynomial.eval x R * (if j = i then (1 : ℝ) else 0) * v j =
          MvPolynomial.eval x R * v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hsum1 : ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j R) * x i * v j =
          x i * ∑ j : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv j R) * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, hsum1, hsum2, add_comm]
  rw [(hdiff Q).fderiv]
  simp only [polyDeriv_apply, map_sum, map_mul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]

/-! ### Nilpotent associative algebra BCH machinery on a normed algebra A -/
section NilpotentBCH

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

noncomputable def nilExp (s : ℕ) (T : A) : A :=
  ∑ k ∈ Finset.range (s + 1), ((Nat.factorial k : ℝ)⁻¹) • T ^ k

noncomputable def nilLog (s : ℕ) (U : A) : A :=
  ∑ k ∈ Finset.Icc 1 (s + 1), (((-1 : ℝ) ^ (k - 1)) / (k : ℝ)) • (U - 1) ^ k

lemma nilExp_zero (s : ℕ) : nilExp s (0 : A) = 1 := by
  unfold nilExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h

lemma nilLog_one (s : ℕ) : nilLog s (1 : A) = 0 := by
  unfold nilLog
  apply Finset.sum_eq_zero
  intro k hk
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
  simp [zero_pow hk0]

lemma neg_pow_smul (B : A) (k : ℕ) : (-B) ^ k = ((-1 : ℝ) ^ k) • B ^ k := by
  rw [← neg_one_smul ℝ B, smul_pow]

omit [NormedAlgebra ℝ A] in
lemma geom_mul_one_add (m : ℕ) (B : A) :
    (∑ k ∈ Finset.range m, (-B) ^ k) * (1 + B) = 1 - (-B) ^ m := by
  rw [mul_add, mul_one, Finset.sum_mul]
  have hstep : ∀ k, (-B) ^ k * B = -((-B) ^ (k + 1)) := by
    intro k; rw [pow_succ]; simp
  simp_rw [hstep]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have : (∑ k ∈ Finset.range m, (-B) ^ k + (-B) ^ m) +
        (∑ k ∈ Finset.range m, -(-B) ^ (k + 1) + -(-B) ^ (m + 1)) =
        ((∑ k ∈ Finset.range m, (-B) ^ k) + ∑ k ∈ Finset.range m, -(-B) ^ (k + 1)) +
        ((-B) ^ m - (-B) ^ (m + 1)) := by abel
    rw [this, ih]
    abel

omit [NormedAlgebra ℝ A] in
lemma geom_mul_one_add_eq_one {m : ℕ} {B : A} (hB : B ^ m = 0) :
    (∑ k ∈ Finset.range m, (-B) ^ k) * (1 + B) = 1 := by
  rw [geom_mul_one_add, neg_pow, hB, mul_zero, sub_zero]

omit [NormedAlgebra ℝ A] in
lemma one_add_mul_geom_eq_one {m : ℕ} {B : A} (hB : B ^ m = 0) :
    (1 + B) * (∑ k ∈ Finset.range m, (-B) ^ k) = 1 := by
  have hcomm : (1 + B) * (∑ k ∈ Finset.range m, (-B) ^ k) =
      (∑ k ∈ Finset.range m, (-B) ^ k) * (1 + B) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_mul, mul_add, one_mul, mul_one]
    congr 1
    exact ((Commute.neg_right (Commute.refl B)).pow_right k).eq
  rw [hcomm, geom_mul_one_add_eq_one hB]

lemma hasDerivAt_nilExp_smul (s : ℕ) (T : A) (hT : T ^ (s + 1) = 0) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => nilExp s (τ • T)) (T * nilExp s (t • T)) t := by
  have h1 : HasDerivAt (fun τ : ℝ => ∑ k ∈ Finset.range (s + 1),
      ((Nat.factorial k : ℝ)⁻¹ * τ ^ k) • T ^ k)
      (∑ k ∈ Finset.range (s + 1), ((Nat.factorial k : ℝ)⁻¹ * ((k : ℝ) * t ^ (k - 1))) • T ^ k) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact ((hasDerivAt_pow k t).const_mul ((Nat.factorial k : ℝ)⁻¹)).smul_const (T ^ k)
  have hfun : (fun τ : ℝ => nilExp s (τ • T)) =
      fun τ : ℝ => ∑ k ∈ Finset.range (s + 1), ((Nat.factorial k : ℝ)⁻¹ * τ ^ k) • T ^ k := by
    ext τ
    simp only [nilExp, smul_pow, smul_smul]
  rw [hfun]
  refine h1.congr_deriv ?_
  rw [nilExp, Finset.mul_sum, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, add_zero]
  rw [Finset.sum_range_succ]
  have hlast : T * ((Nat.factorial s : ℝ)⁻¹ • (t • T) ^ s) = 0 := by
    rw [smul_pow, smul_smul, mul_smul_comm, ← pow_succ', hT, smul_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, smul_smul, mul_smul_comm, ← pow_succ', Nat.add_sub_cancel,
    Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  congr 1
  field_simp [hk1]

lemma nilExp_smul_comm (s : ℕ) (T : A) (t : ℝ) :
    T * nilExp s (t • T) = nilExp s (t • T) * T := by
  simp only [nilExp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_pow, smul_smul, mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]

lemma nilExp_mul_neg (s : ℕ) (T : A) (hT : T ^ (s + 1) = 0) :
    nilExp s T * nilExp s (-T) = 1 := by
  let f : ℝ → A := fun t => nilExp s (t • T) * nilExp s (t • (-T))
  have hneg : (-T) ^ (s + 1) = 0 := by rw [neg_pow, hT, mul_zero]
  have hd : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hmul := (hasDerivAt_nilExp_smul s T hT t).fun_mul (hasDerivAt_nilExp_smul s (-T) hneg t)
    refine hmul.congr_deriv ?_
    rw [nilExp_smul_comm s T t]
    simp only [neg_mul, mul_neg, mul_assoc, add_neg_cancel]
  have hconst : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  simp only [f, one_smul, zero_smul, nilExp_zero, mul_one] at hconst
  exact hconst

lemma nilExp_neg_mul (s : ℕ) (T : A) (hT : T ^ (s + 1) = 0) :
    nilExp s (-T) * nilExp s T = 1 := by
  have hneg : (-T) ^ (s + 1) = 0 := by rw [neg_pow, hT, mul_zero]
  simpa using nilExp_mul_neg s (-T) hneg

lemma hasDerivAt_pow_comm {B : ℝ → A} {B' : A} {t : ℝ}
    (hB : HasDerivAt B B' t) (hcomm : B t * B' = B' * B t) :
    ∀ k : ℕ, HasDerivAt (fun τ => (B τ) ^ k) ((k : ℝ) • ((B t) ^ (k - 1) * B')) t := by
  intro k
  induction k with
  | zero => simpa using hasDerivAt_const t (1 : A)
  | succ k ih =>
    have hpow : (fun τ => (B τ) ^ (k + 1)) = fun τ => (B τ) ^ k * B τ := by
      ext τ; rw [pow_succ]
    rw [hpow]
    refine (ih.fun_mul hB).congr_deriv ?_
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ, add_smul, one_smul, add_mul, smul_mul_assoc]
      have hmove : B t ^ k * B' * B t = B t ^ (k + 1) * B' := by
        rw [mul_assoc, ← hcomm, ← mul_assoc, ← pow_succ]
      rw [hmove]

lemma hasDerivAt_nilExp_comm (s : ℕ) {L : ℝ → A} {L' : A} {t : ℝ}
    (hL : HasDerivAt L L' t) (hcomm : L t * L' = L' * L t) (hpow : (L t) ^ s * L' = 0) :
    HasDerivAt (fun τ => nilExp s (L τ)) (nilExp s (L t) * L') t := by
  have hsum : HasDerivAt (fun τ => ∑ k ∈ Finset.range (s + 1), ((Nat.factorial k : ℝ)⁻¹) • (L τ) ^ k)
      (∑ k ∈ Finset.range (s + 1), ((Nat.factorial k : ℝ)⁻¹) • ((k : ℝ) • ((L t) ^ (k - 1) * L'))) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hasDerivAt_pow_comm hL hcomm k).const_smul ((Nat.factorial k : ℝ)⁻¹)
  refine hsum.congr_deriv ?_
  rw [nilExp, Finset.sum_mul, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero]
  rw [Finset.sum_range_succ]
  rw [smul_mul_assoc, hpow, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.add_sub_cancel, smul_smul, smul_mul_assoc, Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  congr 1
  field_simp [hk1]

lemma hasDerivAt_nilLog_comm (s : ℕ) {B : ℝ → A} {B' : A} {t : ℝ}
    (hB : HasDerivAt B B' t) (hcomm : B t * B' = B' * B t) :
    HasDerivAt (fun τ => nilLog s (1 + B τ))
      ((∑ k ∈ Finset.range (s + 1), (-B t) ^ k) * B') t := by
  have hfun : (fun τ => nilLog s (1 + B τ)) =
      fun τ => ∑ k ∈ Finset.Icc 1 (s + 1), (((-1 : ℝ) ^ (k - 1)) / (k : ℝ)) • (B τ) ^ k := by
    ext τ; simp [nilLog]
  rw [hfun]
  have hsum : HasDerivAt (fun τ => ∑ k ∈ Finset.Icc 1 (s + 1), (((-1 : ℝ) ^ (k - 1)) / (k : ℝ)) • (B τ) ^ k)
      (∑ k ∈ Finset.Icc 1 (s + 1), (((-1 : ℝ) ^ (k - 1)) / (k : ℝ)) • ((k : ℝ) • ((B t) ^ (k - 1) * B'))) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hasDerivAt_pow_comm hB hcomm k).const_smul (((-1 : ℝ) ^ (k - 1)) / (k : ℝ))
  refine hsum.congr_deriv ?_
  rw [Finset.sum_mul]
  have hIcc : Finset.Icc 1 (s + 1) = (Finset.range (s + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
    neg_pow_smul (B t) k, smul_mul_assoc]

lemma nilLog_nilExp (s : ℕ) (T : A) (hT : T ^ (s + 1) = 0) :
    nilLog s (nilExp s T) = T := by
  let B : ℝ → A := fun t => nilExp s (t • T) - 1
  have hB_pow : ∀ t : ℝ, (B t) ^ (s + 1) = 0 := by
    intro t
    let R : A := ∑ k ∈ Finset.range s, (((Nat.factorial (k + 1) : ℝ)⁻¹ * t ^ (k + 1)) • T ^ k)
    have hB_eq : B t = T * R := by
      simp only [B, R, nilExp, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
        inv_one, one_smul, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_pow, smul_smul, mul_smul_comm, ← pow_succ']
    have hcommTR : Commute T R := by
      change T * R = R * T
      simp only [R, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
    rw [hB_eq, hcommTR.mul_pow, hT, zero_mul]
  let f : ℝ → A := fun t => nilLog s (nilExp s (t • T)) - t • T
  have hd : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hBt : HasDerivAt B (T * nilExp s (t • T)) t :=
      (hasDerivAt_nilExp_smul s T hT t).sub_const 1
    have hcomm : B t * (T * nilExp s (t • T)) = (T * nilExp s (t • T)) * B t := by
      have h1 := nilExp_smul_comm s T t
      simp only [B, sub_mul, mul_sub, one_mul, mul_one]
      rw [← mul_assoc, h1, mul_assoc, ← mul_assoc (nilExp s (t • T)) T, ← h1]
    have hlog := hasDerivAt_nilLog_comm s hBt hcomm
    have hfun : (fun τ => nilLog s (nilExp s (τ • T))) = fun τ => nilLog s (1 + B τ) := by
      ext τ; simp [B]
    rw [← hfun] at hlog
    have hsub := hlog.fun_sub ((hasDerivAt_id t).smul_const T)
    refine hsub.congr_deriv ?_
    have hgeom : (∑ k ∈ Finset.range (s + 1), (-B t) ^ k) * (nilExp s (t • T)) = 1 := by
      have hU : nilExp s (t • T) = 1 + B t := by simp [B]
      rw [hU, geom_mul_one_add_eq_one (hB_pow t)]
    rw [nilExp_smul_comm s T t, ← mul_assoc, hgeom, one_mul, one_smul, sub_self]
  have hconst : f 1 = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  have h0 : f 0 = 0 := by simp [f, nilExp_zero, nilLog_one]
  rw [h0] at hconst
  simpa [f, sub_eq_zero] using hconst

lemma nilExp_nilLog (s : ℕ) (B : A) (hB : B ^ (s + 1) = 0) :
    nilExp s (nilLog s (1 + B)) = 1 + B := by
  let L : ℝ → A := fun t => nilLog s (1 + t • B)
  let G : ℝ → A := fun t => ∑ k ∈ Finset.range (s + 1), (-(t • B)) ^ k
  have hBpow : ∀ t : ℝ, (t • B) ^ (s + 1) = 0 := fun t => by rw [smul_pow, hB, smul_zero]
  have hcomm_BG : ∀ t : ℝ, B * G t = G t * B := by
    intro t
    simp only [G, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow_smul, smul_pow, smul_smul, mul_smul_comm, smul_mul_assoc,
      ← pow_succ', ← pow_succ]
  have hcomm_BL : ∀ t : ℝ, B * L t = L t * B := by
    intro t
    simp only [L, nilLog, add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_pow, smul_smul, mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
  have hcomm_GL : ∀ t : ℝ, L t * (G t * B) = (G t * B) * L t := by
    intro t
    have hLG : L t * G t = G t * L t := by
      simp only [G, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_pow_smul, smul_pow, smul_smul, mul_smul_comm, smul_mul_assoc]
      congr 1
      exact ((Commute.symm (hcomm_BL t)).pow_right k).eq
    rw [← mul_assoc, hLG, mul_assoc, ← hcomm_BL t, ← mul_assoc]
  have hL_pow : ∀ t : ℝ, (L t) ^ s * (G t * B) = 0 := by
    intro t
    let R : A := ∑ k ∈ Finset.Icc 1 (s + 1), (((-1 : ℝ) ^ (k - 1) / (k : ℝ)) * t ^ k) • B ^ (k - 1)
    have hL_eq : L t = B * R := by
      simp only [L, R, nilLog, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [smul_pow, smul_smul, mul_smul_comm, ← pow_succ', Nat.sub_add_cancel hk1]
    have hcommBR : Commute B R := by
      change B * R = R * B
      simp only [R, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]
    rw [hL_eq, hcommBR.mul_pow, ← hcomm_BG t]
    have hcommRB : R ^ s * B = B * R ^ s := (hcommBR.pow_right s).eq.symm
    calc B ^ s * R ^ s * (B * G t)
        = B ^ s * (R ^ s * B) * G t := by simp only [mul_assoc]
      _ = B ^ s * (B * R ^ s) * G t := by rw [hcommRB]
      _ = (B ^ s * B) * R ^ s * G t := by simp only [mul_assoc]
      _ = B ^ (s + 1) * R ^ s * G t := by rw [pow_succ]
      _ = 0 := by rw [hB, zero_mul, zero_mul]
  have hL_deriv : ∀ t : ℝ, HasDerivAt L (G t * B) t := by
    intro t
    have hBt : HasDerivAt (fun τ : ℝ => τ • B) B t := by
      simpa using (hasDerivAt_id t).smul_const B
    have hcomm : (t • B) * B = B * (t • B) := by rw [smul_mul_assoc, mul_smul_comm]
    exact hasDerivAt_nilLog_comm s hBt hcomm
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (-(G t * B * G t)) t := by
    intro t
    have hG_diff : HasDerivAt G (∑ k ∈ Finset.range (s + 1),
        (((-1 : ℝ) ^ k) * ((k : ℝ) * t ^ (k - 1))) • B ^ k) t := by
      have hfun : G = fun τ => ∑ k ∈ Finset.range (s + 1), (((-1 : ℝ) ^ k) * τ ^ k) • B ^ k := by
        ext τ
        simp only [G]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [neg_pow_smul, smul_pow, smul_smul]
      rw [hfun]
      apply HasDerivAt.fun_sum
      intro k _
      exact ((hasDerivAt_pow k t).const_mul ((-1 : ℝ) ^ k)).smul_const (B ^ k)
    have hprod : HasDerivAt (fun τ => G τ * (1 + τ • B)) 0 t := by
      have hconst : (fun τ => G τ * (1 + τ • B)) = fun _ => (1 : A) := by
        ext τ; exact geom_mul_one_add_eq_one (hBpow τ)
      rw [hconst]
      exact hasDerivAt_const t 1
    have hprod2 : HasDerivAt (fun τ => G τ * (1 + τ • B))
        ((∑ k ∈ Finset.range (s + 1), (((-1 : ℝ) ^ k) * ((k : ℝ) * t ^ (k - 1))) • B ^ k) * (1 + t • B) +
          G t * B) t := by
      have h2 : HasDerivAt (fun τ => (1 : A) + τ • B) B t := by
        simpa using (hasDerivAt_const t (1 : A)).fun_add ((hasDerivAt_id t).smul_const B)
      exact hG_diff.fun_mul h2
    have heq := hprod2.unique hprod
    set G' := ∑ k ∈ Finset.range (s + 1), (((-1 : ℝ) ^ k) * ((k : ℝ) * t ^ (k - 1))) • B ^ k
    have hG' : G' = -(G t * B * G t) := by
      have h1 : G' * (1 + t • B) = -(G t * B) := eq_neg_of_add_eq_zero_left heq
      have h2 : G' * ((1 + t • B) * G t) = -(G t * B) * G t := by rw [← mul_assoc, h1]
      rw [one_add_mul_geom_eq_one (hBpow t), mul_one, neg_mul] at h2
      exact h2
    rwa [hG'] at hG_diff
  let w : ℝ → A := fun t => nilExp s (L t) * G t
  have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := by
    intro t
    have h1 := hasDerivAt_nilExp_comm s (hL_deriv t) (hcomm_GL t) (hL_pow t)
    have h2 := hG_deriv t
    refine (h1.fun_mul h2).congr_deriv ?_
    have hcomm_eG : nilExp s (L t) * (G t * B) = (G t * B) * nilExp s (L t) := by
      simp only [nilExp, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      have : Commute (L t) (G t * B) := hcomm_GL t
      exact (this.pow_left k).eq
    rw [mul_neg, ← mul_assoc (nilExp s (L t)) (G t * B), add_neg_cancel]
  have hconst : w 1 = w 0 :=
    is_const_of_deriv_eq_zero (fun t => (hw_deriv t).differentiableAt) (fun t => (hw_deriv t).deriv) 1 0
  have hw0 : w 0 = 1 := by
    have hG0 : G 0 = 1 := by
      simp only [G, zero_smul, neg_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [zero_pow hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h
    simp [w, L, nilLog_one, nilExp_zero, hG0]
  rw [hw0] at hconst
  have h1 : w 1 * (1 + B) = 1 + B := by rw [hconst, one_mul]
  simpa [w, L, G, mul_assoc, geom_mul_one_add_eq_one hB] using h1

/-- Iterated commutator ad_Z^k(W) = [Z, [Z, ..., W]]. -/
def adPow (Z : A) : ℕ → A → A
  | 0, W => W
  | k + 1, W => Z * adPow Z k W - adPow Z k W * Z

lemma adPow_conj_exp (s : ℕ) (Z W : A) (hZ : Z ^ (s + 1) = 0)
    (hW : ∀ k ≥ 2 * s + 1, adPow Z k W = 0) (u : ℝ) :
    nilExp s (u • Z) * W * nilExp s (-(u • Z)) =
      ∑ k ∈ Finset.range (2 * s + 1), ((Nat.factorial k : ℝ)⁻¹ * u ^ k) • adPow Z k W := by
  let S : ℝ → A := fun τ => ∑ k ∈ Finset.range (2 * s + 1), ((Nat.factorial k : ℝ)⁻¹ * τ ^ k) • adPow Z k W
  let f : ℝ → A := fun τ => nilExp s (-(τ • Z)) * S τ * nilExp s (τ • Z)
  have hneg : (-Z) ^ (s + 1) = 0 := by rw [neg_pow, hZ, mul_zero]
  have hS_deriv : ∀ τ : ℝ, HasDerivAt S (Z * S τ - S τ * Z) τ := by
    intro τ
    have h1 : HasDerivAt S
        (∑ k ∈ Finset.range (2 * s + 1), ((Nat.factorial k : ℝ)⁻¹ * ((k : ℝ) * τ ^ (k - 1))) • adPow Z k W) τ := by
      apply HasDerivAt.fun_sum
      intro k _
      exact ((hasDerivAt_pow k τ).const_mul ((Nat.factorial k : ℝ)⁻¹)).smul_const (adPow Z k W)
    refine h1.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_smul, add_zero]
    have hsub : Z * S τ - S τ * Z =
        ∑ k ∈ Finset.range (2 * s + 1), ((Nat.factorial k : ℝ)⁻¹ * τ ^ k) • adPow Z (k + 1) W := by
      simp only [S, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      rfl
    rw [hsub, Finset.sum_range_succ, hW (2 * s + 1) le_rfl, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    congr 1
    field_simp [hk1]
  have hf_deriv : ∀ τ : ℝ, HasDerivAt f 0 τ := by
    intro τ
    have hE1 : HasDerivAt (fun t => nilExp s (-(t • Z))) ((-Z) * nilExp s (-(τ • Z))) τ := by
      have heq : (fun t : ℝ => nilExp s (-(t • Z))) = fun t => nilExp s (t • (-Z)) := by
        ext t; rw [smul_neg]
      rw [heq]
      simpa [smul_neg] using hasDerivAt_nilExp_smul s (-Z) hneg τ
    have hE2 := hasDerivAt_nilExp_smul s Z hZ τ
    refine ((hE1.fun_mul (hS_deriv τ)).fun_mul hE2).congr_deriv ?_
    have hcomm1 : (-Z) * nilExp s (-(τ • Z)) = nilExp s (-(τ • Z)) * (-Z) := by
      simpa [smul_neg] using nilExp_smul_comm s (-Z) τ
    rw [hcomm1]
    noncomm_ring
  have hconst : f u = f 0 :=
    is_const_of_deriv_eq_zero (fun τ => (hf_deriv τ).differentiableAt) (fun τ => (hf_deriv τ).deriv) u 0
  have hf0 : f 0 = W := by
    have hS0 : S 0 = W := by
      simp only [S]
      rw [Finset.sum_eq_single 0]
      · simp [adPow]
      · intro k _ hk; simp [zero_pow hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ (2 * s))) h
    simp [f, nilExp_zero, hS0]
  rw [hf0] at hconst
  have hmul : nilExp s (u • Z) * f u * nilExp s (-(u • Z)) = S u := by
    have huZ : (u • Z) ^ (s + 1) = 0 := by rw [smul_pow, hZ, smul_zero]
    calc nilExp s (u • Z) * (nilExp s (-(u • Z)) * S u * nilExp s (u • Z)) * nilExp s (-(u • Z))
        = (nilExp s (u • Z) * nilExp s (-(u • Z))) * S u * (nilExp s (u • Z) * nilExp s (-(u • Z))) := by
          simp only [mul_assoc]
      _ = 1 * S u * 1 := by rw [nilExp_mul_neg s (u • Z) huZ]
      _ = S u := by simp
  rw [hconst] at hmul
  exact hmul

/-- Derivative of a power of a general (noncommuting) curve Z : ℝ → A. -/
lemma hasDerivAt_pow_general {Z : ℝ → A} {Z' : A} {t : ℝ} (hZ : HasDerivAt Z Z' t) :
    ∀ k : ℕ, HasDerivAt (fun τ => (Z τ) ^ k)
      (∑ j ∈ Finset.range k, (Z t) ^ j * Z' * (Z t) ^ (k - 1 - j)) t := by
  intro k
  induction k with
  | zero => simpa using hasDerivAt_const t (1 : A)
  | succ k ih =>
    have hpow : (fun τ => (Z τ) ^ (k + 1)) = fun τ => (Z τ) ^ k * Z τ := by
      ext τ; rw [pow_succ]
    rw [hpow]
    refine (ih.fun_mul hZ).congr_deriv ?_
    rw [Finset.sum_range_succ, Finset.sum_mul, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hsub : k - j = (k - 1 - j) + 1 := by omega
    rw [mul_assoc, mul_assoc, ← pow_succ, ← hsub, ← mul_assoc]

lemma hasDerivAt_nilExp_general (s : ℕ) {Z : ℝ → A} {Z' : A} {t : ℝ} (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun τ => nilExp s (Z τ))
      (∑ k ∈ Finset.range (s + 1), ((Nat.factorial k : ℝ)⁻¹) •
        (∑ j ∈ Finset.range k, (Z t) ^ j * Z' * (Z t) ^ (k - 1 - j))) t := by
  apply HasDerivAt.fun_sum
  intro k _
  exact (hasDerivAt_pow_general hZ k).const_smul ((Nat.factorial k : ℝ)⁻¹)

/-- Duhamel formula: for a nilpotent element Z and Z',
    nilExp s (-Z) * D_Z(Z') = ∑_{k ≤ 2s} ((-1)^k / (k+1)!) ad_Z^k (Z'). -/
lemma duhamel_formula (s : ℕ) (Z Z' : A)
    (hZpow : Z ^ (s + 1) = 0)
    (hprod : ∀ j ≤ s, Z ^ j * Z' * Z ^ (s - j) = 0)
    (hW : ∀ k ≥ 2 * s + 1, adPow Z k Z' = 0) :
    nilExp s (-Z) *
      (∑ k ∈ Finset.range (s + 1), ((Nat.factorial k : ℝ)⁻¹) •
        (∑ j ∈ Finset.range k, Z ^ j * Z' * Z ^ (k - 1 - j))) =
      ∑ k ∈ Finset.range (2 * s + 1),
        (((-1 : ℝ) ^ k / (Nat.factorial (k + 1) : ℝ))) • adPow Z k Z' := by
  let D : ℝ → A := fun u =>
    ∑ k ∈ Finset.range (s + 1), ((Nat.factorial k : ℝ)⁻¹ * u ^ k) •
      (∑ j ∈ Finset.range k, Z ^ j * Z' * Z ^ (k - 1 - j))
  let F : ℝ → A := fun u => nilExp s (-(u • Z)) * D u
  let I : ℝ → A := fun u =>
    ∑ k ∈ Finset.range (2 * s + 1),
      (((-1 : ℝ) ^ k / (Nat.factorial (k + 1) : ℝ)) * u ^ (k + 1)) • adPow Z k Z'
  have hneg : (-Z) ^ (s + 1) = 0 := by rw [neg_pow, hZpow, mul_zero]
  have hD_deriv : ∀ u : ℝ, HasDerivAt D (Z * D u + Z' * nilExp s (u • Z)) u := by
    intro u
    have h1 : HasDerivAt D
        (∑ k ∈ Finset.range (s + 1),
          ((Nat.factorial k : ℝ)⁻¹ * ((k : ℝ) * u ^ (k - 1))) •
            (∑ j ∈ Finset.range k, Z ^ j * Z' * Z ^ (k - 1 - j))) u := by
      apply HasDerivAt.fun_sum
      intro k _
      exact ((hasDerivAt_pow k u).const_mul ((Nat.factorial k : ℝ)⁻¹)).smul_const _
    refine h1.congr_deriv ?_
    rw [Finset.sum_range_succ']
    have hzero0 : ((Nat.factorial 0 : ℝ)⁻¹ * ((0 : ℕ) * u ^ (0 - 1))) •
        (∑ j ∈ Finset.range 0, Z ^ j * Z' * Z ^ (0 - 1 - j)) = 0 := by simp
    rw [hzero0, add_zero]
    have hstep : ∀ k ∈ Finset.range s,
        ((Nat.factorial (k + 1) : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * u ^ k)) •
          (∑ j ∈ Finset.range (k + 1), Z ^ j * Z' * Z ^ (k - j)) =
        ((Nat.factorial k : ℝ)⁻¹ * u ^ k) • (Z' * Z ^ k) +
        Z * (((Nat.factorial k : ℝ)⁻¹ * u ^ k) •
          (∑ j ∈ Finset.range k, Z ^ j * Z' * Z ^ (k - 1 - j))) := by
      intro k _
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : (Nat.factorial (k + 1) : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * u ^ k) =
          (Nat.factorial k : ℝ)⁻¹ * u ^ k := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hk1]
      rw [hfac, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.sub_zero, smul_add, mul_smul_comm]
      rw [add_comm]
      congr 1
      apply congr_arg (((Nat.factorial k : ℝ)⁻¹ * u ^ k) • ·)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← pow_succ']
      have hsub : k - (j + 1) = k - 1 - j := by omega
      rw [hsub]
    have hsum1 : ∑ k ∈ Finset.range s,
        ((Nat.factorial (k + 1) : ℝ)⁻¹ * (((k + 1 : ℕ) : ℝ) * u ^ (k + 1 - 1))) •
          (∑ j ∈ Finset.range (k + 1), Z ^ j * Z' * Z ^ (k + 1 - 1 - j)) =
        ∑ k ∈ Finset.range s,
          (((Nat.factorial k : ℝ)⁻¹ * u ^ k) • (Z' * Z ^ k) +
           Z * (((Nat.factorial k : ℝ)⁻¹ * u ^ k) •
             (∑ j ∈ Finset.range k, Z ^ j * Z' * Z ^ (k - 1 - j)))) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Nat.add_sub_cancel]
      exact hstep k hk
    rw [hsum1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htail1 : ((Nat.factorial s : ℝ)⁻¹ * u ^ s) • (Z' * Z ^ s) = 0 := by
      have := hprod 0 (Nat.zero_le s)
      simp only [pow_zero, one_mul, Nat.sub_zero] at this
      rw [this, smul_zero]
    have htail2 : Z * (((Nat.factorial s : ℝ)⁻¹ * u ^ s) •
        (∑ j ∈ Finset.range s, Z ^ j * Z' * Z ^ (s - 1 - j))) = 0 := by
      rw [mul_smul_comm, Finset.mul_sum]
      have h0 : ∑ j ∈ Finset.range s, Z * (Z ^ j * Z' * Z ^ (s - 1 - j)) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjlt : j < s := Finset.mem_range.mp hj
        have hsub : s - 1 - j = s - (j + 1) := by omega
        rw [← mul_assoc, ← mul_assoc, ← pow_succ', hsub]
        exact hprod (j + 1) hjlt
      rw [h0, smul_zero]
    have hD_eq : Z * D u = Z * ∑ k ∈ Finset.range s, ((Nat.factorial k : ℝ)⁻¹ * u ^ k) •
        (∑ j ∈ Finset.range k, Z ^ j * Z' * Z ^ (k - 1 - j)) := by
      simp only [D, Finset.sum_range_succ, mul_add, htail2, add_zero]
    have hE_eq : Z' * nilExp s (u • Z) =
        ∑ k ∈ Finset.range s, ((Nat.factorial k : ℝ)⁻¹ * u ^ k) • (Z' * Z ^ k) := by
      simp only [nilExp, Finset.sum_range_succ, Finset.mul_sum, smul_pow, smul_smul,
        mul_smul_comm, mul_add, htail1, add_zero]
    rw [hD_eq, hE_eq, add_comm]
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (nilExp s (-(u • Z)) * Z' * nilExp s (u • Z)) u := by
    intro u
    have hE : HasDerivAt (fun τ => nilExp s (-(τ • Z))) ((-Z) * nilExp s (-(u • Z))) u := by
      have heq : (fun τ : ℝ => nilExp s (-(τ • Z))) = fun τ => nilExp s (τ • (-Z)) := by
        ext τ; rw [smul_neg]
      rw [heq]
      simpa [smul_neg] using hasDerivAt_nilExp_smul s (-Z) hneg u
    refine (hE.fun_mul (hD_deriv u)).congr_deriv ?_
    have hcomm : (-Z) * nilExp s (-(u • Z)) = nilExp s (-(u • Z)) * (-Z) := by
      simpa [smul_neg] using nilExp_smul_comm s (-Z) u
    rw [hcomm, mul_add, mul_neg, neg_mul, mul_assoc]
    simp only [mul_assoc, neg_add_cancel_left]
  have hI_deriv : ∀ u : ℝ, HasDerivAt I (nilExp s (-(u • Z)) * Z' * nilExp s (u • Z)) u := by
    intro u
    have h1 : HasDerivAt I
        (∑ k ∈ Finset.range (2 * s + 1),
          (((-1 : ℝ) ^ k / (Nat.factorial (k + 1) : ℝ)) * (((k + 1 : ℕ) : ℝ) * u ^ k)) •
            adPow Z k Z') u := by
      apply HasDerivAt.fun_sum
      intro k _
      exact ((hasDerivAt_pow (k + 1) u).const_mul _).smul_const (adPow Z k Z')
    refine h1.congr_deriv ?_
    have hconj := adPow_conj_exp s Z Z' hZpow hW (-u)
    simp only [neg_smul, neg_neg] at hconj
    rw [hconj]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hpow : (-1 : ℝ) ^ k * u ^ k = (-u) ^ k := by rw [← mul_pow, neg_one_mul]
    rw [← hpow]
    field_simp [hk1]
  have hdiff : ∀ u : ℝ, HasDerivAt (fun τ => F τ - I τ) 0 u := fun u => by
    simpa using (hF_deriv u).fun_sub (hI_deriv u)
  have hconst : (F 1 - I 1) = (F 0 - I 0) :=
    is_const_of_deriv_eq_zero (fun u => (hdiff u).differentiableAt) (fun u => (hdiff u).deriv) 1 0
  have hF0 : F 0 = 0 := by
    have hD0 : D 0 = 0 := by
      simp only [D]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [zero_pow hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h
    simp [F, hD0]
  have hI0 : I 0 = 0 := by
    simp only [I]
    apply Finset.sum_eq_zero
    intro k _; simp
  rw [hF0, hI0, sub_self, sub_eq_zero] at hconst
  simpa [F, D, I] using hconst

/-- BCH Closure Theorem on a finite-dimensional normed algebra A with a nilpotent filtration N. -/
lemma bch_mem_lieSubalgebra [FiniteDimensional ℝ A] (s : ℕ)
    (N : ℕ → Submodule ℝ A)
    (hN_mono : ∀ a b, a ≤ b → N b ≤ N a)
    (hN_mul : ∀ a b, ∀ x ∈ N a, ∀ y ∈ N b, x * y ∈ N (a + b))
    (hN_bot : N (s + 1) = ⊥)
    (L : Submodule ℝ A) (hL_le : L ≤ N 1)
    (hL_br : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (X Y : A) (hX : X ∈ L) (hY : Y ∈ L) :
    nilLog s (nilExp s X * nilExp s Y) ∈ L := by
  have hN_pow : ∀ a k, 1 ≤ k → ∀ x ∈ N a, x ^ k ∈ N (k * a) := by
    intro a k hk x hx
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hx
      | succ k =>
        rw [pow_succ, Nat.succ_mul]
        exact hN_mul _ _ _ (ih (Nat.succ_pos k)) _ hx
  have hN1_pow0 : ∀ x ∈ N 1, x ^ (s + 1) = 0 := by
    intro x hx
    have hmem := hN_pow 1 (s + 1) (Nat.succ_pos s) x hx
    rw [mul_one, hN_bot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  have hN_exp_sub : ∀ x ∈ N 1, nilExp s x - 1 ∈ N 1 := by
    intro x hx
    have heq : nilExp s x - 1 = ∑ k ∈ Finset.range s, ((Nat.factorial (k + 1) : ℝ)⁻¹) • x ^ (k + 1) := by
      simp [nilExp, Finset.sum_range_succ']
    rw [heq]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    have hmem := hN_pow 1 (k + 1) (Nat.succ_pos k) x hx
    rw [mul_one] at hmem
    exact hN_mono 1 (k + 1) (Nat.succ_pos k) hmem
  have hN_mul_exp : ∀ x ∈ N 1, ∀ y ∈ N 1, nilExp s x * nilExp s y - 1 ∈ N 1 := by
    intro x hx y hy
    set a := nilExp s x - 1
    set b := nilExp s y - 1
    have ha : a ∈ N 1 := hN_exp_sub x hx
    have hb : b ∈ N 1 := hN_exp_sub y hy
    have heq : nilExp s x * nilExp s y - 1 = a + b + a * b := by
      simp only [a, b]; noncomm_ring
    rw [heq]
    exact add_mem (add_mem ha hb) (hN_mono 1 2 (by norm_num) (hN_mul 1 1 a ha b hb))
  have hN_log : ∀ b ∈ N 1, nilLog s (1 + b) ∈ N 1 := by
    intro b hb
    simp only [nilLog, add_sub_cancel_left]
    apply Submodule.sum_mem
    intro k hk
    apply Submodule.smul_mem
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hmem := hN_pow 1 k hk1 b hb
    rw [mul_one] at hmem
    exact hN_mono 1 k hk1 hmem
  let B : ℝ → A := fun t => nilExp s X * nilExp s (t • Y) - 1
  let B' : ℝ → A := fun t => nilExp s X * (Y * nilExp s (t • Y))
  let Z : ℝ → A := fun t => nilLog s (1 + B t)
  let Z' : ℝ → A := fun t =>
    ∑ k ∈ Finset.Icc 1 (s + 1), (((-1 : ℝ) ^ (k - 1)) / (k : ℝ)) •
      (∑ j ∈ Finset.range k, (B t) ^ j * B' t * (B t) ^ (k - 1 - j))
  have hX1 : X ∈ N 1 := hL_le hX
  have hY1 : Y ∈ N 1 := hL_le hY
  have hB_mem : ∀ t, B t ∈ N 1 := fun t => hN_mul_exp X hX1 (t • Y) (Submodule.smul_mem _ t hY1)
  have hB'_mem : ∀ t, B' t ∈ N 1 := by
    intro t
    have h1 : nilExp s X = 1 + (nilExp s X - 1) := by abel
    have h2 : nilExp s (t • Y) = 1 + (nilExp s (t • Y) - 1) := by abel
    have hYexp : Y * nilExp s (t • Y) ∈ N 1 := by
      rw [h2, mul_add, mul_one]
      exact add_mem hY1 (hN_mono 1 2 (by norm_num) (hN_mul 1 1 Y hY1 _ (hN_exp_sub _ (Submodule.smul_mem _ t hY1))))
    show nilExp s X * (Y * nilExp s (t • Y)) ∈ N 1
    rw [h1, add_mul, one_mul]
    exact add_mem hYexp (hN_mono 1 2 (by norm_num) (hN_mul 1 1 _ (hN_exp_sub X hX1) _ hYexp))
  have hZ_mem : ∀ t, Z t ∈ N 1 := fun t => hN_log (B t) (hB_mem t)
  have hZ'_mem : ∀ t, Z' t ∈ N 1 := by
    intro t
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    have hmul_left : ∀ m, (B t) ^ m * B' t ∈ N 1 := by
      intro m
      cases m with
      | zero => simpa using hB'_mem t
      | succ m =>
        have hbm := hN_pow 1 (m + 1) (Nat.succ_pos m) (B t) (hB_mem t)
        rw [mul_one] at hbm
        exact hN_mono 1 (m + 1 + 1) (by omega) (hN_mul _ _ _ hbm _ (hB'_mem t))
    have hmul_right : ∀ m, ((B t) ^ j * B' t) * (B t) ^ m ∈ N 1 := by
      intro m
      cases m with
      | zero => simpa using hmul_left j
      | succ m =>
        have hbm := hN_pow 1 (m + 1) (Nat.succ_pos m) (B t) (hB_mem t)
        rw [mul_one] at hbm
        exact hN_mono 1 (1 + (m + 1)) (by omega) (hN_mul _ _ _ (hmul_left j) _ hbm)
    exact hmul_right (k - 1 - j)
  have hB_deriv : ∀ t, HasDerivAt B (B' t) t := by
    intro t
    have h1 := hasDerivAt_nilExp_smul s Y (hN1_pow0 Y hY1) t
    have h2 : HasDerivAt (fun τ => nilExp s X * nilExp s (τ • Y)) (B' t) t := by
      simpa [B'] using (hasDerivAt_const t (nilExp s X)).fun_mul h1
    exact h2.sub_const 1
  have hZ_deriv : ∀ t, HasDerivAt Z (Z' t) t := by
    intro t
    have hfun : Z = fun τ => ∑ k ∈ Finset.Icc 1 (s + 1), (((-1 : ℝ) ^ (k - 1)) / (k : ℝ)) • (B τ) ^ k := by
      ext τ; simp [Z, nilLog]
    rw [hfun]
    apply HasDerivAt.fun_sum
    intro k _
    exact (hasDerivAt_pow_general (hB_deriv t) k).const_smul (((-1 : ℝ) ^ (k - 1)) / (k : ℝ))
  have hZ_exp : ∀ t, nilExp s (Z t) = nilExp s X * nilExp s (t • Y) := by
    intro t
    have h := nilExp_nilLog s (B t) (hN1_pow0 (B t) (hB_mem t))
    simpa [Z, B] using h
  have had_N : ∀ a k, ∀ u ∈ N 1, ∀ w ∈ N a, adPow u k w ∈ N (a + k) := by
    intro a k u hu w hw
    induction k with
    | zero => simpa [adPow] using hw
    | succ k ih =>
      simp only [adPow]
      have h1 := hN_mul 1 (a + k) u hu _ ih
      have h2 := hN_mul (a + k) 1 _ ih u hu
      have heq1 : 1 + (a + k) = a + (k + 1) := by omega
      have heq2 : (a + k) + 1 = a + (k + 1) := by omega
      rw [heq1] at h1; rw [heq2] at h2
      exact sub_mem h1 h2
  have hduhamel : ∀ t, ∑ k ∈ Finset.range (2 * s + 1),
      (((-1 : ℝ) ^ k / (Nat.factorial (k + 1) : ℝ))) • adPow (Z t) k (Z' t) = Y := by
    intro t
    have hderiv1 := hasDerivAt_nilExp_general s (hZ_deriv t)
    have hderiv2 : HasDerivAt (fun τ => nilExp s (Z τ)) (nilExp s X * (Y * nilExp s (t • Y))) t := by
      have heq : (fun τ => nilExp s (Z τ)) = fun τ => nilExp s X * nilExp s (τ • Y) := funext hZ_exp
      rw [heq]
      simpa using (hasDerivAt_const t (nilExp s X)).fun_mul (hasDerivAt_nilExp_smul s Y (hN1_pow0 Y hY1) t)
    have huniq := hderiv1.unique hderiv2
    have hprod0 : ∀ j ≤ s, (Z t) ^ j * Z' t * (Z t) ^ (s - j) = 0 := by
      intro j hj
      have hmem : (Z t) ^ j * Z' t * (Z t) ^ (s - j) ∈ N (s + 1) := by
        have h1 : (Z t) ^ j * Z' t ∈ N (j + 1) := by
          cases j with
          | zero => simpa using hZ'_mem t
          | succ j =>
            have hzj := hN_pow 1 (j + 1) (Nat.succ_pos j) (Z t) (hZ_mem t)
            rw [mul_one] at hzj
            exact hN_mul (j + 1) 1 _ hzj _ (hZ'_mem t)
        cases hsub : s - j with
        | zero =>
          have hj_eq : j = s := by omega
          subst hj_eq
          simpa using h1
        | succ m =>
          have hzm := hN_pow 1 (m + 1) (Nat.succ_pos m) (Z t) (hZ_mem t)
          rw [mul_one] at hzm
          have hm := hN_mul (j + 1) (m + 1) _ h1 _ hzm
          have heq : j + 1 + (m + 1) = s + 1 := by omega
          rwa [heq] at hm
      rw [hN_bot] at hmem
      exact (Submodule.mem_bot ℝ).mp hmem
    have hW0 : ∀ k ≥ 2 * s + 1, adPow (Z t) k (Z' t) = 0 := by
      intro k hk
      have hmem := had_N 1 k (Z t) (hZ_mem t) (Z' t) (hZ'_mem t)
      have hle := hN_mono (s + 1) (1 + k) (by omega) hmem
      rw [hN_bot] at hle
      exact (Submodule.mem_bot ℝ).mp hle
    have hduh := duhamel_formula s (Z t) (Z' t) (hN1_pow0 (Z t) (hZ_mem t)) hprod0 hW0
    rw [← hduh, huniq, nilExp_smul_comm s Y t, ← mul_assoc, ← mul_assoc,
      mul_assoc (nilExp s (-Z t)), ← hZ_exp t,
      nilExp_neg_mul s (Z t) (hN1_pow0 (Z t) (hZ_mem t)), one_mul]
  let U : ℝ → A →ₗ[ℝ] A := fun t =>
    { toFun := fun w => ∑ k ∈ Finset.range (2 * s),
        (((-1 : ℝ) ^ (k + 1) / (Nat.factorial (k + 2) : ℝ))) • adPow (Z t) (k + 1) w
      map_add' := fun w₁ w₂ => by
        have had_add : ∀ k, adPow (Z t) k (w₁ + w₂) = adPow (Z t) k w₁ + adPow (Z t) k w₂ := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [adPow, ih, mul_add, add_mul]
            abel
        simp only [had_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        have had_smul : ∀ k, adPow (Z t) k (c • w) = c • adPow (Z t) k w := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [adPow, ih, mul_smul_comm, smul_mul_assoc, smul_sub]
        simp only [RingHom.id_apply, had_smul, smul_comm _ c, ← Finset.smul_sum] }
  have hU_eq : ∀ t, Z' t + U t (Z' t) = Y := by
    intro t
    have h := hduhamel t
    rw [Finset.sum_range_succ'] at h
    have h0 : (((-1 : ℝ) ^ 0 / (Nat.factorial (0 + 1) : ℝ))) • adPow (Z t) 0 (Z' t) = Z' t := by
      simp [adPow]
    rw [h0, add_comm] at h
    exact h
  have hU_N : ∀ t a, ∀ w ∈ N a, U t w ∈ N (a + 1) := by
    intro t a w hw
    change ∑ k ∈ Finset.range (2 * s),
        (((-1 : ℝ) ^ (k + 1) / (Nat.factorial (k + 2) : ℝ))) • adPow (Z t) (k + 1) w ∈ N (a + 1)
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    exact hN_mono (a + 1) (a + (k + 1)) (by omega) (had_N a (k + 1) (Z t) (hZ_mem t) w hw)
  have hU_iter_N : ∀ t a j, ∀ w ∈ N a, ((U t) ^ j) w ∈ N (a + j) := by
    intro t a j w hw
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      have := hU_N t (a + j) _ ih
      rwa [add_assoc] at this
  have hZ'_expr : ∀ t, Z' t = ∑ j ∈ Finset.range (s + 1), ((-1 : ℝ) ^ j) • ((U t) ^ j) Y := by
    intro t
    have htelesc : ∀ m, (∑ j ∈ Finset.range m, ((-1 : ℝ) ^ j) • ((U t) ^ j) (Z' t + U t (Z' t))) =
        Z' t - ((-1 : ℝ) ^ m) • ((U t) ^ m) (Z' t) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, map_add, smul_add, ← Module.End.mul_apply, ← pow_succ]
        have hneg : ((-1 : ℝ) ^ (m + 1)) • ((U t) ^ (m + 1)) (Z' t) =
            -(((-1 : ℝ) ^ m) • ((U t) ^ (m + 1)) (Z' t)) := by
          rw [pow_succ, mul_neg_one, neg_smul]
        rw [hneg]
        abel
    have h := htelesc (s + 1)
    rw [hU_eq t] at h
    have htail : ((U t) ^ (s + 1)) (Z' t) = 0 := by
      have hmem := hU_iter_N t 1 (s + 1) (Z' t) (hZ'_mem t)
      have hle := hN_mono (s + 1) (1 + (s + 1)) (by omega) hmem
      rw [hN_bot] at hle
      exact (Submodule.mem_bot ℝ).mp hle
    rw [htail, smul_zero, sub_zero] at h
    exact h.symm
  have hZ0 : Z 0 = X := by
    simp only [Z, B, zero_smul, nilExp_zero, mul_one, add_sub_cancel]
    exact nilLog_nilExp s X (hN1_pow0 X hX1)
  have hind : ∀ r, 1 ≤ r → ∀ t, Z t ∈ L ⊔ N r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        intro t
        exact Submodule.mem_sup_right (hZ_mem t)
      | succ r =>
        have ih' := ih (Nat.succ_pos r)
        set M : Submodule ℝ A := L ⊔ N (r + 2)
        have hM_br : ∀ t, ∀ w ∈ M, Z t * w - w * Z t ∈ M := by
          intro t w hw
          rcases Submodule.mem_sup.mp (ih' t) with ⟨zL, hzL, zN, hzN, hz_eq⟩
          rcases Submodule.mem_sup.mp hw with ⟨wL, hwL, wN, hwN, hw_eq⟩
          rw [← hz_eq, ← hw_eq]
          have hsplit : (zL + zN) * (wL + wN) - (wL + wN) * (zL + zN) =
              (zL * wL - wL * zL) + (zL * wN - wN * zL) + (zN * wL - wL * zN) + (zN * wN - wN * zN) := by
            noncomm_ring
          rw [hsplit]
          have h1 : zL * wL - wL * zL ∈ M := Submodule.mem_sup_left (hL_br zL hzL wL hwL)
          have h2 : zL * wN - wN * zL ∈ M := Submodule.mem_sup_right (sub_mem
            (hN_mono (r + 2) (1 + (r + 2)) (by omega) (hN_mul 1 (r + 2) zL (hL_le hzL) wN hwN))
            (hN_mono (r + 2) ((r + 2) + 1) (by omega) (hN_mul (r + 2) 1 wN hwN zL (hL_le hzL))))
          have h3 : zN * wL - wL * zN ∈ M := Submodule.mem_sup_right (sub_mem
            (hN_mono (r + 2) ((r + 1) + 1) (by omega) (hN_mul (r + 1) 1 zN hzN wL (hL_le hwL)))
            (hN_mono (r + 2) (1 + (r + 1)) (by omega) (hN_mul 1 (r + 1) wL (hL_le hwL) zN hzN)))
          have h4 : zN * wN - wN * zN ∈ M := Submodule.mem_sup_right (sub_mem
            (hN_mono (r + 2) ((r + 1) + (r + 2)) (by omega) (hN_mul (r + 1) (r + 2) zN hzN wN hwN))
            (hN_mono (r + 2) ((r + 2) + (r + 1)) (by omega) (hN_mul (r + 2) (r + 1) wN hwN zN hzN)))
          exact add_mem (add_mem (add_mem h1 h2) h3) h4
        have hM_ad : ∀ t k, ∀ w ∈ M, adPow (Z t) k w ∈ M := by
          intro t k w hw
          induction k with
          | zero => exact hw
          | succ k ihk => exact hM_br t _ ihk
        have hM_U : ∀ t, ∀ w ∈ M, U t w ∈ M := by
          intro t w hw
          change ∑ k ∈ Finset.range (2 * s),
              (((-1 : ℝ) ^ (k + 1) / (Nat.factorial (k + 2) : ℝ))) • adPow (Z t) (k + 1) w ∈ M
          apply Submodule.sum_mem
          intro k _
          exact Submodule.smul_mem _ _ (hM_ad t (k + 1) w hw)
        have hM_Uiter : ∀ t j, ∀ w ∈ M, ((U t) ^ j) w ∈ M := by
          intro t j w hw
          induction j with
          | zero => simpa using hw
          | succ j ihj =>
            rw [pow_succ', Module.End.mul_apply]
            exact hM_U t _ ihj
        have hZ'_M : ∀ t, Z' t ∈ M := by
          intro t
          rw [hZ'_expr t]
          apply Submodule.sum_mem
          intro j _
          exact Submodule.smul_mem _ _ (hM_Uiter t j Y (Submodule.mem_sup_left hY))
        obtain ⟨P, hPM⟩ := Submodule.exists_isCompl M
        let π : A →L[ℝ] A := (P.subtype.comp (Submodule.projectionOnto P M hPM.symm)).toContinuousLinearMap
        have hπ_ker : ∀ a : A, π a = 0 ↔ a ∈ M := by
          intro a
          simp only [π, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, Submodule.coe_subtype,
            ZeroMemClass.coe_eq_zero]
          constructor
          · intro h0
            have hdecomp : a = (Submodule.projectionOnto P M hPM.symm a : A) +
                (Submodule.projectionOnto M P hPM a : A) := by
              have hsup : P ⊔ M = ⊤ := hPM.symm.sup_eq_top
              have ha : a ∈ P ⊔ M := by rw [hsup]; trivial
              rcases Submodule.mem_sup.mp ha with ⟨p, hp, m, hm, rfl⟩
              rw [map_add, map_add,
                Submodule.projectionOnto_apply_left hPM.symm ⟨p, hp⟩,
                Submodule.projectionOnto_apply_right hPM.symm ⟨m, hm⟩,
                Submodule.projectionOnto_apply_right hPM ⟨p, hp⟩,
                Submodule.projectionOnto_apply_left hPM ⟨m, hm⟩]
              simp
            rw [h0, ZeroMemClass.coe_zero, zero_add] at hdecomp
            rw [hdecomp]
            exact (Submodule.projectionOnto M P hPM a).2
          · intro ha
            exact Submodule.projectionOnto_apply_right hPM.symm ⟨a, ha⟩
        have hq_deriv : ∀ t, HasDerivAt (fun τ => π (Z τ)) 0 t := by
          intro t
          have h := π.hasFDerivAt.comp_hasDerivAt t (hZ_deriv t)
          rwa [(hπ_ker (Z' t)).mpr (hZ'_M t)] at h
        intro t
        have hconst : π (Z t) = π (Z 0) :=
          is_const_of_deriv_eq_zero (fun τ => (hq_deriv τ).differentiableAt)
            (fun τ => (hq_deriv τ).deriv) t 0
        have h0 : π (Z 0) = 0 := (hπ_ker (Z 0)).mpr (by rw [hZ0]; exact Submodule.mem_sup_left hX)
        rw [h0] at hconst
        exact (hπ_ker (Z t)).mp hconst
  have h1 := hind (s + 1) (Nat.succ_pos s) 1
  rw [hN_bot, sup_bot_eq] at h1
  simpa [Z, B] using h1

end NilpotentBCH

/-! ### Section 4: Polynomial representation, exponential algebra homomorphism, BCH group, and flow -/

lemma homogPolySpace_exists_poly {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    {V : (Fin n → ℝ) → (Fin n → ℝ)} (hV : V ∈ HomogPolySpace α s) :
    ∃ P : Fin n → MvPolynomial (Fin n) ℝ,
      (∀ i, ∀ m ∈ (P i).support, wdeg α m + 1 ≤ α i) ∧
      ∀ x i, V x i = MvPolynomial.eval x (P i) := by
  rcases (mem_homogPolySpace_iff α s V).mp hV with ⟨Y, hY, rfl⟩
  have hpart : ∀ k ∈ Finset.Icc 1 s, ∀ i : Fin n, ∃ P : MvPolynomial (Fin n) ℝ,
      (∀ m ∈ P.support, wdeg α m + k = α i) ∧ ∀ x, Y k x i = MvPolynomial.eval x P :=
    fun k hk i => homogVF_exists_poly hα (hY k hk) i
  classical
  let Pcomp : ℕ → Fin n → MvPolynomial (Fin n) ℝ := fun k i =>
    if hk : k ∈ Finset.Icc 1 s then (hpart k hk i).choose else 0
  refine ⟨fun i => ∑ k ∈ Finset.Icc 1 s, Pcomp k i, ?_, ?_⟩
  · intro i m hm
    have hsum := MvPolynomial.support_sum hm
    rcases Finset.mem_biUnion.mp hsum with ⟨k, hk, hmk⟩
    have hP := (hpart k hk i).choose_spec.1
    simp only [Pcomp, hk, ↓reduceDIte] at hmk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdeg := hP m hmk
    omega
  · intro x i
    simp only [Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Pcomp, hk, ↓reduceDIte]
    exact (hpart k hk i).choose_spec.2 x

noncomputable def vfPoly {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (V : HomogPolySpace α s) : Fin n → MvPolynomial (Fin n) ℝ :=
  (homogPolySpace_exists_poly hα s V.2).choose

lemma vfPoly_wdeg {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (V : HomogPolySpace α s) (i : Fin n) {m : Fin n →₀ ℕ} (hm : m ∈ (vfPoly hα s V i).support) :
    wdeg α m + 1 ≤ α i :=
  (homogPolySpace_exists_poly hα s V.2).choose_spec.1 i m hm

lemma eval_vfPoly {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (V : HomogPolySpace α s) (x : Fin n → ℝ) (i : Fin n) :
    V.1 x i = MvPolynomial.eval x (vfPoly hα s V i) :=
  (homogPolySpace_exists_poly hα s V.2).choose_spec.2 x i

lemma vfPoly_eq_of_eval {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (V : HomogPolySpace α s) (P : Fin n → MvPolynomial (Fin n) ℝ)
    (h : ∀ x i, V.1 x i = MvPolynomial.eval x (P i)) :
    vfPoly hα s V = P := by
  funext i
  exact mvPolynomial_eval_injective (funext fun x => (eval_vfPoly hα s V x i).symm.trans (h x i))

lemma vfPoly_ext {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    {V : HomogPolySpace α s} {i : Fin n} {P : MvPolynomial (Fin n) ℝ}
    (h : ∀ x, V.1 x i = MvPolynomial.eval x P) :
    vfPoly hα s V i = P :=
  mvPolynomial_eval_injective (funext fun x => (eval_vfPoly hα s V x i).symm.trans (h x))

lemma vfPoly_add {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (Y Z : HomogPolySpace α s) (i : Fin n) :
    vfPoly hα s (Y + Z) i = vfPoly hα s Y i + vfPoly hα s Z i := by
  apply vfPoly_ext
  intro x
  simp only [Submodule.coe_add, Pi.add_apply, map_add, ← eval_vfPoly]

lemma vfPoly_zero {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) (i : Fin n) :
    vfPoly hα s 0 i = 0 := by
  apply vfPoly_ext
  intro x; simp

lemma vfPoly_smul {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (c : ℝ) (Y : HomogPolySpace α s) (i : Fin n) :
    vfPoly hα s (c • Y) i = c • vfPoly hα s Y i := by
  apply vfPoly_ext
  intro x
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, ← eval_vfPoly]

lemma vfPoly_wdeg_of_homog {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    {k : ℕ} (V : HomogPolySpace α s) (hV : V.1 ∈ HomogVF α k) (i : Fin n)
    {m : Fin n →₀ ℕ} (hm : m ∈ (vfPoly hα s V i).support) :
    wdeg α m + k = α i := by
  rcases homogVF_exists_poly hα hV i with ⟨P, hP_deg, hP_eval⟩
  have heq : vfPoly hα s V i = P := vfPoly_ext hα s hP_eval
  rw [heq] at hm
  exact hP_deg m hm

lemma finiteDimensional_homogPolySpace {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs : ∀ i, α i ≤ s) :
    FiniteDimensional ℝ (HomogPolySpace α s) := by
  let f : HomogPolySpace α s →ₗ[ℝ] (Fin n → polyLe α s) :=
    { toFun := fun V i => ⟨vfPoly hα s V i, fun m hm => by
        have h1 := vfPoly_wdeg hα s V i hm
        have h2 := hs i
        omega⟩
      map_add' := fun Y Z => by ext i; exact congr_arg _ (vfPoly_add hα s Y Z i)
      map_smul' := fun c Y => by ext i; exact congr_arg _ (vfPoly_smul hα s c Y i) }
  have hinj : Function.Injective f := by
    intro Y Z hYZ
    ext x i
    have hi : (f Y i : MvPolynomial (Fin n) ℝ) = (f Z i : MvPolynomial (Fin n) ℝ) :=
      congr_arg (fun g => (g i : MvPolynomial (Fin n) ℝ)) hYZ
    rw [eval_vfPoly hα s Y, eval_vfPoly hα s Z]
    exact congr_arg (MvPolynomial.eval x) hi
  have : FiniteDimensional ℝ (polyLe α s) := finiteDimensional_polyLe hα s
  exact FiniteDimensional.of_injective f hinj

lemma polyDeriv_lieBracket {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs : ∀ i, α i ≤ s) (Y Z : HomogPolySpace α s) :
    polyDeriv (vfPoly hα s ⟨lieBracket Y.1 Z.1, homogPolySpace_lieBracket_mem hα hs Y.2 Z.2⟩) =
      (polyDeriv (vfPoly hα s Y)).comp (polyDeriv (vfPoly hα s Z)) -
      (polyDeriv (vfPoly hα s Z)).comp (polyDeriv (vfPoly hα s Y)) := by
  set br : HomogPolySpace α s := ⟨lieBracket Y.1 Z.1, homogPolySpace_lieBracket_mem hα hs Y.2 Z.2⟩
  set D₁ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ := polyDeriv (vfPoly hα s br)
  set D₂ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
    (polyDeriv (vfPoly hα s Y)).comp (polyDeriv (vfPoly hα s Z)) -
    (polyDeriv (vfPoly hα s Z)).comp (polyDeriv (vfPoly hα s Y))
  have hD₂_C : ∀ c : ℝ, D₂ (MvPolynomial.C c) = 0 := by
    intro c; simp [D₂, polyDeriv_C]
  have hD₂_mul : ∀ Q₁ Q₂, D₂ (Q₁ * Q₂) = D₂ Q₁ * Q₂ + Q₁ * D₂ Q₂ := by
    intro Q₁ Q₂
    simp only [D₂, LinearMap.sub_apply, LinearMap.comp_apply, polyDeriv_mul, map_add]
    ring
  have hD_X : ∀ i : Fin n, D₁ (MvPolynomial.X i) = D₂ (MvPolynomial.X i) := by
    intro i
    apply mvPolynomial_eval_injective
    ext x
    simp only [D₁, D₂, LinearMap.sub_apply, LinearMap.comp_apply, polyDeriv_X, map_sub]
    rw [← eval_vfPoly hα s br x i]
    have hYeq : (fun j => MvPolynomial.eval x (vfPoly hα s Y j)) = Y.1 x := by
      ext j; exact (eval_vfPoly hα s Y x j).symm
    have hZeq : (fun j => MvPolynomial.eval x (vfPoly hα s Z j)) = Z.1 x := by
      ext j; exact (eval_vfPoly hα s Z x j).symm
    rw [eval_polyDeriv_eq_fderiv, eval_polyDeriv_eq_fderiv, hYeq, hZeq]
    have hZfun : (fun y => MvPolynomial.eval y (vfPoly hα s Z i)) = fun y => Z.1 y i := by
      ext y; exact (eval_vfPoly hα s Z y i).symm
    have hYfun : (fun y => MvPolynomial.eval y (vfPoly hα s Y i)) = fun y => Y.1 y i := by
      ext y; exact (eval_vfPoly hα s Y y i).symm
    rw [hZfun, hYfun]
    have hproj : ∀ {F : (Fin n → ℝ) → (Fin n → ℝ)}, Differentiable ℝ F → ∀ v,
        fderiv ℝ (fun y => F y i) x v = fderiv ℝ F x v i := by
      intro F hF v
      have h1 : HasFDerivAt (fun y => F y i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (fderiv ℝ F x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp x (hF x).hasFDerivAt
      rw [h1.fderiv]
      rfl
    rw [hproj ((homogPolySpace_contDiff Z.2).differentiable (by simp)),
        hproj ((homogPolySpace_contDiff Y.2).differentiable (by simp))]
    rfl
  apply LinearMap.ext
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C c => simp [D₁, polyDeriv_C, hD₂_C]
  | add Q₁ Q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X Q i ih =>
    rw [polyDeriv_mul, hD₂_mul, ih, hD_X i]

/-- Iterated polynomial derivation lowers weighted degree by k. -/
lemma polyDeriv_pow_lowers_wdeg {n : ℕ} {α : Fin n → ℕ}
    {P : Fin n → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, ∀ m ∈ (P i).support, wdeg α m + 1 ≤ α i) :
    ∀ k d, ∀ Q ∈ polyLe α d, ∀ m ∈ (((polyDeriv P) ^ k) Q).support, wdeg α m + k ≤ d := by
  intro k
  induction k with
  | zero =>
    intro d Q hQ m hm
    simpa using hQ m hm
  | succ k ih =>
    intro d Q hQ m hm
    rw [pow_succ', Module.End.mul_apply] at hm
    have hprev : ((polyDeriv P) ^ k) Q ∈ polyLe α (d - k) := by
      intro m' hm'
      have := ih d Q hQ m' hm'
      omega
    have hstep := polyDeriv_lowers_wdeg hP hprev m hm
    by_cases hk : k ≤ d
    · omega
    · have hzero : ((polyDeriv P) ^ k) Q = 0 := by
        ext m'
        by_contra hne
        have hm' : m' ∈ (((polyDeriv P) ^ k) Q).support := MvPolynomial.mem_support_iff.mpr hne
        have := ih d Q hQ m' hm'
        omega
      rw [hzero, map_zero] at hm
      simp at hm

lemma polyDeriv_pow_eq_zero_of_gt {n : ℕ} {α : Fin n → ℕ}
    {P : Fin n → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, ∀ m ∈ (P i).support, wdeg α m + 1 ≤ α i)
    {d k : ℕ} (hdk : d < k) {Q : MvPolynomial (Fin n) ℝ} (hQ : Q ∈ polyLe α d) :
    ((polyDeriv P) ^ k) Q = 0 := by
  ext m
  by_contra hne
  have hm : m ∈ (((polyDeriv P) ^ k) Q).support := MvPolynomial.mem_support_iff.mpr hne
  have := polyDeriv_pow_lowers_wdeg hP k d Q hQ m hm
  omega

/-- Leibniz rule for iterated polynomial derivation. -/
lemma polyDeriv_pow_mul {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ)
    (Q₁ Q₂ : MvPolynomial (Fin n) ℝ) :
    ∀ k : ℕ, ((polyDeriv P) ^ k) (Q₁ * Q₂) =
      ∑ a ∈ Finset.range (k + 1),
        (Nat.choose k a : ℝ) • (((polyDeriv P) ^ a) Q₁ * ((polyDeriv P) ^ (k - a)) Q₂) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    have hterm : ∀ a ∈ Finset.range (k + 1),
        polyDeriv P ((Nat.choose k a : ℝ) • (((polyDeriv P) ^ a) Q₁ * ((polyDeriv P) ^ (k - a)) Q₂)) =
        (Nat.choose k a : ℝ) • (((polyDeriv P) ^ (a + 1)) Q₁ * ((polyDeriv P) ^ (k - a)) Q₂) +
        (Nat.choose k a : ℝ) • (((polyDeriv P) ^ a) Q₁ * ((polyDeriv P) ^ (k - a + 1)) Q₂) := by
      intro a _
      rw [map_smul, polyDeriv_mul, smul_add]
      congr 2 <;> rw [pow_succ', Module.End.mul_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ a ∈ Finset.range (k + 1),
          (Nat.choose k a : ℝ) • (((polyDeriv P) ^ (a + 1)) Q₁ * ((polyDeriv P) ^ (k - a)) Q₂) =
        ∑ a ∈ Finset.range (k + 1),
          (Nat.choose k a : ℝ) • (((polyDeriv P) ^ (a + 1)) Q₁ * ((polyDeriv P) ^ ((k + 1) - (a + 1))) Q₂) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.add_sub_add_right]
    have h2 : ∑ a ∈ Finset.range (k + 1),
          (Nat.choose k a : ℝ) • (((polyDeriv P) ^ a) Q₁ * ((polyDeriv P) ^ (k - a + 1)) Q₂) =
        ∑ a ∈ Finset.range (k + 1),
          (Nat.choose k a : ℝ) • (((polyDeriv P) ^ a) Q₁ * ((polyDeriv P) ^ ((k + 1) - a)) Q₂) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hale : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : k - a + 1 = k + 1 - a := by omega
      rw [hsub]
    rw [h1, h2]
    rw [Finset.sum_range_succ' (f := fun a => (Nat.choose (k + 1) a : ℝ) •
      (((polyDeriv P) ^ a) Q₁ * ((polyDeriv P) ^ (k + 1 - a)) Q₂))]
    rw [Finset.sum_range_succ' (f := fun a => (Nat.choose k a : ℝ) •
      (((polyDeriv P) ^ a) Q₁ * ((polyDeriv P) ^ (k + 1 - a)) Q₂))]
    rw [Finset.sum_range_succ (f := fun a => (Nat.choose k a : ℝ) •
      (((polyDeriv P) ^ (a + 1)) Q₁ * ((polyDeriv P) ^ (k + 1 - (a + 1))) Q₂))]
    rw [Finset.sum_range_succ (f := fun a => (Nat.choose (k + 1) (a + 1) : ℝ) •
      (((polyDeriv P) ^ (a + 1)) Q₁ * ((polyDeriv P) ^ (k + 1 - (a + 1))) Q₂))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul]
    have hmid : ∑ a ∈ Finset.range k, (Nat.choose (k + 1) (a + 1) : ℝ) •
          (((polyDeriv P) ^ (a + 1)) Q₁ * ((polyDeriv P) ^ (k + 1 - (a + 1))) Q₂) =
        (∑ a ∈ Finset.range k, (Nat.choose k a : ℝ) •
          (((polyDeriv P) ^ (a + 1)) Q₁ * ((polyDeriv P) ^ (k + 1 - (a + 1))) Q₂)) +
        (∑ a ∈ Finset.range k, (Nat.choose k (a + 1) : ℝ) •
          (((polyDeriv P) ^ (a + 1)) Q₁ * ((polyDeriv P) ^ (k + 1 - (a + 1))) Q₂)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_smul]
    rw [hmid]
    abel

/-- Polynomial exponential map truncated at order N. -/
noncomputable def polyExp {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) (N : ℕ)
    (Q : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ k ∈ Finset.range (N + 1), ((Nat.factorial k : ℝ)⁻¹) • ((polyDeriv P) ^ k) Q

lemma polyExp_eq_of_le {n : ℕ} {α : Fin n → ℕ}
    {P : Fin n → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, ∀ m ∈ (P i).support, wdeg α m + 1 ≤ α i)
    {d N : ℕ} (hdN : d ≤ N) {Q : MvPolynomial (Fin n) ℝ} (hQ : Q ∈ polyLe α d) :
    polyExp P N Q = polyExp P d Q := by
  unfold polyExp
  rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdN))]
  intro k _ hk
  have hlt : d < k := by
    simp only [Finset.mem_range] at hk
    omega
  rw [polyDeriv_pow_eq_zero_of_gt hP hlt hQ, smul_zero]

lemma polyExp_mul {n : ℕ} {α : Fin n → ℕ}
    {P : Fin n → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, ∀ m ∈ (P i).support, wdeg α m + 1 ≤ α i)
    {d₁ d₂ : ℕ} {Q₁ Q₂ : MvPolynomial (Fin n) ℝ}
    (hQ₁ : Q₁ ∈ polyLe α d₁) (hQ₂ : Q₂ ∈ polyLe α d₂) :
    polyExp P (d₁ + d₂) (Q₁ * Q₂) = polyExp P d₁ Q₁ * polyExp P d₂ Q₂ := by
  have hLHS : polyExp P (d₁ + d₂) (Q₁ * Q₂) =
      ∑ k ∈ Finset.range (d₁ + d₂ + 1), ∑ a ∈ Finset.range (k + 1),
        (((Nat.factorial a : ℝ)⁻¹ * (Nat.factorial (k - a) : ℝ)⁻¹)) •
          (((polyDeriv P) ^ a) Q₁ * ((polyDeriv P) ^ (k - a)) Q₂) := by
    unfold polyExp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [polyDeriv_pow_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_smul]
    congr 1
    have hale : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hch := Nat.choose_mul_factorial_mul_factorial hale
    have hchR : (Nat.choose k a : ℝ) * (Nat.factorial a : ℝ) * (Nat.factorial (k - a) : ℝ) =
        (Nat.factorial k : ℝ) := by exact_mod_cast hch
    have hfa : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hfb : (Nat.factorial (k - a) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hch_ne : (Nat.choose k a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hale).ne'
    rw [← hchR]
    field_simp [hfa, hfb, hch_ne]
  rw [hLHS]
  have hRHS : polyExp P d₁ Q₁ * polyExp P d₂ Q₂ =
      ∑ p ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
        (((Nat.factorial p.1 : ℝ)⁻¹ * (Nat.factorial p.2 : ℝ)⁻¹)) •
          (((polyDeriv P) ^ p.1) Q₁ * ((polyDeriv P) ^ p.2) Q₂) := by
    simp only [polyExp, Finset.sum_mul]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_smul_comm]
  rw [hRHS]
  let f : ℕ × ℕ → MvPolynomial (Fin n) ℝ := fun p =>
    (((Nat.factorial p.1 : ℝ)⁻¹ * (Nat.factorial p.2 : ℝ)⁻¹)) •
      (((polyDeriv P) ^ p.1) Q₁ * ((polyDeriv P) ^ p.2) Q₂)
  let S : Finset (ℕ × ℕ) := (Finset.range (d₁ + d₂ + 1)).biUnion fun k =>
    (Finset.range (k + 1)).image fun a => (a, k - a)
  have hL2 : (∑ k ∈ Finset.range (d₁ + d₂ + 1), ∑ a ∈ Finset.range (k + 1), f (a, k - a)) =
      ∑ p ∈ S, f p := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ heq
      exact (Prod.mk.inj heq).1
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨a₂, ha₂, heq⟩
      have h1 : a₁ = a₂ := (Prod.mk.inj heq).1.symm
      have h2 : k₁ - a₁ = k₂ - a₂ := (Prod.mk.inj heq).2.symm
      have ha₁le : a₁ ≤ k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
      have ha₂le : a₂ ≤ k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
      omega
  change (∑ k ∈ Finset.range (d₁ + d₂ + 1), ∑ a ∈ Finset.range (k + 1), f (a, k - a)) =
    ∑ p ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1), f p
  rw [hL2]
  symm
  apply Finset.sum_subset
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    simp only [Finset.mem_range] at hp1 hp2
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨p.1 + p.2, by omega, p.1, by omega, ?_⟩
    ext <;> simp
  · intro p _ hp
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    rcases hp with h1 | h2
    · have hlt : d₁ < p.1 := by omega
      simp only [f, polyDeriv_pow_eq_zero_of_gt hP hlt hQ₁, zero_mul, smul_zero]
    · have hlt : d₂ < p.2 := by omega
      simp only [f, polyDeriv_pow_eq_zero_of_gt hP hlt hQ₂, mul_zero, smul_zero]

lemma exists_wdeg_bound {n : ℕ} (α : Fin n → ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    ∃ d : ℕ, Q ∈ polyLe α d := by
  refine ⟨Q.support.sup (wdeg α), fun m hm => Finset.le_sup hm⟩

/-- Flow defined directly via the nilpotent polynomial exponential. -/
noncomputable def flowPoly {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) (s : ℕ)
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  MvPolynomial.eval x (polyExp P s (MvPolynomial.X i))

lemma eval_polyExp_eq_eval_flowPoly {n : ℕ} {α : Fin n → ℕ}
    {s : ℕ} (hs : ∀ i, α i ≤ s)
    {P : Fin n → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, ∀ m ∈ (P i).support, wdeg α m + 1 ≤ α i)
    (x : Fin n → ℝ) (Q : MvPolynomial (Fin n) ℝ) {d : ℕ} (hQ : Q ∈ polyLe α d) :
    MvPolynomial.eval x (polyExp P d Q) = MvPolynomial.eval (flowPoly P s x) Q := by
  suffices h : ∀ R : MvPolynomial (Fin n) ℝ, ∀ d, R ∈ polyLe α d →
      MvPolynomial.eval x (polyExp P d R) = MvPolynomial.eval (flowPoly P s x) R from h Q d hQ
  intro R
  induction R using MvPolynomial.induction_on with
  | C c =>
    intro d _
    have hC0 : MvPolynomial.C c ∈ polyLe α 0 := fun m hm => (isWeightedHomogPoly_C α c m hm).le
    rw [polyExp_eq_of_le hP (Nat.zero_le d) hC0]
    simp [polyExp]
  | add R₁ R₂ ih₁ ih₂ =>
    intro d hR
    rcases exists_wdeg_bound α R₁ with ⟨d₁, hR₁⟩
    rcases exists_wdeg_bound α R₂ with ⟨d₂, hR₂⟩
    let D := max d (max d₁ d₂)
    have h1 : polyExp P d (R₁ + R₂) = polyExp P D (R₁ + R₂) :=
      (polyExp_eq_of_le hP (le_max_left _ _) hR).symm
    have hadd : polyExp P D (R₁ + R₂) = polyExp P D R₁ + polyExp P D R₂ := by
      simp [polyExp, map_add, smul_add, Finset.sum_add_distrib]
    rw [h1, hadd, map_add, map_add,
      polyExp_eq_of_le hP (le_trans (le_max_left _ _) (le_max_right _ _)) hR₁,
      polyExp_eq_of_le hP (le_trans (le_max_right _ _) (le_max_right _ _)) hR₂,
      ih₁ d₁ hR₁, ih₂ d₂ hR₂]
  | mul_X R i ih =>
    intro d hR
    rcases exists_wdeg_bound α R with ⟨d₁, hR₁⟩
    have hXi : MvPolynomial.X i ∈ polyLe α s := by
      intro m hm
      rw [MvPolynomial.support_X (R := ℝ) (n := i), Finset.mem_singleton] at hm
      subst hm
      rw [wdeg_single, one_mul]
      exact hs i
    have hprod_le : R * MvPolynomial.X i ∈ polyLe α (d₁ + s) := by
      intro m hm
      rcases Finset.mem_add.mp (MvPolynomial.support_mul R (MvPolynomial.X i) hm) with ⟨a, ha, b, hb, rfl⟩
      rw [wdeg_add]
      exact Nat.add_le_add (hR₁ a ha) (hXi b hb)
    let D := max d (d₁ + s)
    rw [(polyExp_eq_of_le hP (le_max_left _ _) hR).symm,
      polyExp_eq_of_le hP (le_max_right _ _) hprod_le,
      polyExp_mul hP hR₁ hXi, map_mul, map_mul, ih d₁ hR₁]
    simp [flowPoly]

lemma polyDeriv_smul_eq {n : ℕ} (t : ℝ) (P : Fin n → MvPolynomial (Fin n) ℝ) :
    polyDeriv (t • P) = t • polyDeriv P := by
  apply LinearMap.ext
  intro Q
  simp only [polyDeriv_apply, LinearMap.smul_apply, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

lemma hasDerivAt_flowPoly {n : ℕ} {α : Fin n → ℕ}
    {s : ℕ} (hs : ∀ i, α i ≤ s)
    {P : Fin n → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, ∀ m ∈ (P i).support, wdeg α m + 1 ≤ α i)
    (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => flowPoly (τ • P) s x)
      (fun i => MvPolynomial.eval (flowPoly (t • P) s x) (P i)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hfun : (fun τ : ℝ => flowPoly (τ • P) s x i) =
      fun τ : ℝ => ∑ k ∈ Finset.range (s + 1),
        ((Nat.factorial k : ℝ)⁻¹ * MvPolynomial.eval x (((polyDeriv P) ^ k) (MvPolynomial.X i))) * τ ^ k := by
    ext τ
    simp only [flowPoly, polyExp, polyDeriv_smul_eq, smul_pow, LinearMap.smul_apply,
      MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfun]
  have h1 : HasDerivAt (fun τ : ℝ => ∑ k ∈ Finset.range (s + 1),
      ((Nat.factorial k : ℝ)⁻¹ * MvPolynomial.eval x (((polyDeriv P) ^ k) (MvPolynomial.X i))) * τ ^ k)
      (∑ k ∈ Finset.range (s + 1),
        ((Nat.factorial k : ℝ)⁻¹ * MvPolynomial.eval x (((polyDeriv P) ^ k) (MvPolynomial.X i))) *
          ((k : ℝ) * t ^ (k - 1))) t := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (hasDerivAt_pow k t).const_mul _
  refine h1.congr_deriv ?_
  have hPi_le : P i ∈ polyLe α s := fun m hm => by
    have := hP i m hm; have := hs i; omega
  have htP : ∀ j, ∀ m ∈ ((t • P) j).support, wdeg α m + 1 ≤ α j := by
    intro j m hm
    exact hP j m (MvPolynomial.support_smul hm)
  rw [← eval_polyExp_eq_eval_flowPoly hs htP x (P i) hPi_le]
  simp only [polyExp, polyDeriv_smul_eq, smul_pow, LinearMap.smul_apply,
    MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.eval_C]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [Finset.sum_range_succ]
  have hlast : ((Nat.factorial s : ℝ)⁻¹) * (t ^ s * MvPolynomial.eval x (((polyDeriv P) ^ s) (P i))) = 0 := by
    by_cases hai : α i = 0
    · have h0 : P i = 0 := by
        ext m; by_contra hne
        have := hP i m (MvPolynomial.mem_support_iff.mpr hne); omega
      rw [h0, map_zero, map_zero, mul_zero, mul_zero]
    · have hPi_lt : P i ∈ polyLe α (α i - 1) := fun m hm => by
        have := hP i m hm; omega
      have hlt : α i - 1 < s := by
        have := hs i; omega
      have hz : ((polyDeriv P) ^ s) (P i) = 0 := polyDeriv_pow_eq_zero_of_gt hP hlt hPi_lt
      rw [hz, map_zero, mul_zero, mul_zero]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hpow : ((polyDeriv P) ^ (k + 1)) (MvPolynomial.X i) = ((polyDeriv P) ^ k) (P i) := by
    rw [pow_succ, Module.End.mul_apply, polyDeriv_X]
  rw [hpow, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hk1]

lemma contDiff_eval_mvPolynomial {n : ℕ} (Q : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ => MvPolynomial.eval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add Q₁ Q₂ ih₁ ih₂ =>
    have heq : (fun x => MvPolynomial.eval x (Q₁ + Q₂)) =
        fun x => MvPolynomial.eval x Q₁ + MvPolynomial.eval x Q₂ := by ext x; simp
    rw [heq]; exact ih₁.add ih₂
  | mul_X Q i ih =>
    have heq : (fun x => MvPolynomial.eval x (Q * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x Q * x i := by ext x; simp
    rw [heq]; exact ih.mul (contDiff_apply ℝ ℝ i)

lemma contDiff_flowPoly_pair {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : ℕ) (P : E →ₗ[ℝ] (Fin n → MvPolynomial (Fin n) ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E × (Fin n → ℝ) => flowPoly (P p.1) s p.2) := by
  let b := Module.finBasis ℝ E
  let d := Module.finrank ℝ E
  have hpolyDeriv_lin : ∀ v : E,
      polyDeriv (P v) = ∑ j : Fin d, (b.equivFun v j) • polyDeriv (P (b j)) := by
    intro v
    have hv : v = ∑ j : Fin d, (b.equivFun v j) • b j := (b.sum_equivFun v).symm
    conv_lhs => rw [hv, map_sum]
    apply LinearMap.ext
    intro Q
    simp only [polyDeriv_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, map_smul, Pi.smul_apply, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
  have hpow_smooth : ∀ k : ℕ, ∀ Q : MvPolynomial (Fin n) ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : E × (Fin n → ℝ) =>
        MvPolynomial.eval p.2 (((polyDeriv (P p.1)) ^ k) Q)) := by
    intro k
    induction k with
    | zero =>
      intro Q
      exact (contDiff_eval_mvPolynomial Q).comp contDiff_snd
    | succ k ih =>
      intro Q
      have heq : (fun p : E × (Fin n → ℝ) => MvPolynomial.eval p.2 (((polyDeriv (P p.1)) ^ (k + 1)) Q)) =
          fun p => ∑ j : Fin d, (b.equivFun p.1 j) *
            MvPolynomial.eval p.2 (((polyDeriv (P p.1)) ^ k) (polyDeriv (P (b j)) Q)) := by
        ext p
        rw [pow_succ, Module.End.mul_apply, hpolyDeriv_lin p.1, LinearMap.sum_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.smul_apply, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      rw [heq]
      apply ContDiff.sum
      intro j _
      have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × (Fin n → ℝ) => b.equivFun p.1 j) := by
        let φ : E →L[ℝ] ℝ :=
          ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp b.equivFun.toLinearMap).toContinuousLinearMap
        exact φ.contDiff.comp contDiff_fst
      exact hcoord.mul (ih (polyDeriv (P (b j)) Q))
  rw [contDiff_pi]
  intro i
  have heq : (fun p : E × (Fin n → ℝ) => flowPoly (P p.1) s p.2 i) =
      fun p => ∑ k ∈ Finset.range (s + 1),
        (Nat.factorial k : ℝ)⁻¹ * MvPolynomial.eval p.2 (((polyDeriv (P p.1)) ^ k) (MvPolynomial.X i)) := by
    ext p
    simp only [flowPoly, polyExp, MvPolynomial.smul_eq_C_mul, map_sum, map_mul, MvPolynomial.eval_C]
  rw [heq]
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (hpow_smooth k (MvPolynomial.X i))

/-! ### Section 5A: Subunit curves, Carnot-Caratheodory balls, and upper bound -/

lemma mem_ccBall_iff {n m : ℕ}
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    {x y : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    y ∈ ccBall X x r ↔ ∃ T < r, IsSubunitCurve X y x T := by
  simp only [ccBall, Set.mem_ofPred_eq, ccDist, sInf_lt_iff]
  constructor
  · rintro ⟨d, ⟨T, hT, rfl⟩, hlt⟩
    refine ⟨T, ?_, hT⟩
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hlt
  · rintro ⟨T, hTr, hT⟩
    exact ⟨ENNReal.ofReal T, ⟨T, hT, rfl⟩, (ENNReal.ofReal_lt_ofReal_iff hr).mpr hTr⟩

lemma isSubunitCurve_refl {n m : ℕ}
    (X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    IsSubunitCurve X x x 0 :=
  ⟨le_rfl, fun _ => x, 0, fun _ => 0, rfl, rfl, rfl, rfl, fun p => Fin.elim0 p⟩

lemma isSubunitCurve_symm {n m : ℕ}
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x y : Fin n → ℝ} {T : ℝ}
    (h : IsSubunitCurve X x y T) : IsSubunitCurve X y x T := by
  rcases h with ⟨hT0, γ, k, t, hγ0, hγT, ht0, htk, hseg⟩
  refine ⟨hT0, fun s => γ (T - s), k, fun i => T - t i.rev, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hγT]
  · simp [hγ0]
  · simp [Fin.rev_zero, htk]
  · simp [Fin.rev_last, ht0]
  · intro p
    have hprev := hseg p.rev
    have hle : t p.rev.castSucc ≤ t p.rev.succ := hprev.1
    have hcast : p.succ.rev = p.rev.castSucc := by ext; simp [Fin.rev]
    have hsucc : p.castSucc.rev = p.rev.succ := by ext; simp [Fin.rev]; omega
    dsimp only
    rw [hcast, hsucc]
    refine ⟨by linarith, fun s hs => ?_⟩
    have hs' : T - s ∈ Set.Icc (t p.rev.castSucc) (t p.rev.succ) := by
      rcases hs with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rcases hprev.2 (T - s) hs' with ⟨u, hu_le, hderiv⟩
    refine ⟨fun j => -u j, ?_, ?_⟩
    · simpa using hu_le
    · have hsub : HasDerivWithinAt (fun τ : ℝ => T - τ) (-1 : ℝ)
          (Set.Icc (T - t p.rev.succ) (T - t p.rev.castSucc)) s := by
        simpa using ((hasDerivAt_const s T).fun_sub (hasDerivAt_id s)).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun τ : ℝ => T - τ)
          (Set.Icc (T - t p.rev.succ) (T - t p.rev.castSucc))
          (Set.Icc (t p.rev.castSucc) (t p.rev.succ)) := by
        intro τ ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      have hcomp := hderiv.scomp s hsub hmaps
      refine hcomp.congr_deriv ?_
      simp only [neg_smul, one_smul, Finset.sum_neg_distrib]

lemma isSubunitCurve_trans {n m : ℕ}
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} {x y z : Fin n → ℝ} {T₁ T₂ : ℝ}
    (h₁ : IsSubunitCurve X x y T₁) (h₂ : IsSubunitCurve X y z T₂) :
    IsSubunitCurve X x z (T₁ + T₂) := by
  rcases h₁ with ⟨hT₁, γ₁, k₁, t₁, hγ₁0, hγ₁T, ht₁0, ht₁k, hseg₁⟩
  rcases h₂ with ⟨hT₂, γ₂, k₂, t₂, hγ₂0, hγ₂T, ht₂0, ht₂k, hseg₂⟩
  have ht₁_mono : Monotone t₁ := by
    intro a b hab
    have hstep : ∀ p : Fin k₁, t₁ p.castSucc ≤ t₁ p.succ := fun p => (hseg₁ p).1
    exact Fin.monotone_iff_le_succ.mpr hstep hab
  have ht₂_mono : Monotone t₂ := by
    intro a b hab
    have hstep : ∀ p : Fin k₂, t₂ p.castSucc ≤ t₂ p.succ := fun p => (hseg₂ p).1
    exact Fin.monotone_iff_le_succ.mpr hstep hab
  let γ : ℝ → (Fin n → ℝ) := fun s => if s ≤ T₁ then γ₁ s else γ₂ (s - T₁)
  let t : Fin (k₁ + k₂ + 1) → ℝ := fun i =>
    if hi : (i : ℕ) ≤ k₁ then t₁ ⟨i, Nat.lt_succ_of_le hi⟩
    else T₁ + t₂ ⟨(i : ℕ) - k₁, by omega⟩
  refine ⟨add_nonneg hT₁ hT₂, γ, k₁ + k₂, t, ?_, ?_, ?_, ?_, ?_⟩
  · simp [γ, hT₁, hγ₁0]
  · simp only [γ]
    split_ifs with h
    · have h0 : T₂ = 0 := by linarith
      subst h0; simp [hγ₁T, ← hγ₂0, hγ₂T]
    · simp [hγ₂T]
  · simp [t, ht₁0]
  · simp only [t, Fin.val_last]
    split_ifs with h
    · have hk₂ : k₂ = 0 := by omega
      subst hk₂
      have h0 : T₂ = 0 := by
        have := ht₂k; rw [← ht₂0]; exact this.symm
      have heq : (⟨k₁ + 0, Nat.lt_succ_of_le h⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by ext; simp
      rw [heq, ht₁k, h0, add_zero]
    · have heq : (⟨k₁ + k₂ - k₁, by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by ext; simp
      rw [heq, ht₂k]
  · intro p
    by_cases hp : (p : ℕ) < k₁
    · have hta : t p.castSucc = t₁ ⟨p, by omega⟩ := by simp [t, hp.le]
      have htb : t p.succ = t₁ ⟨p + 1, by omega⟩ := by simp [t, hp]
      rw [hta, htb]
      have hp' : (⟨p, hp⟩ : Fin k₁).castSucc = ⟨p, by omega⟩ := rfl
      have hp'' : (⟨p, hp⟩ : Fin k₁).succ = ⟨p + 1, by omega⟩ := rfl
      have hseg := hseg₁ ⟨p, hp⟩
      rw [hp', hp''] at hseg
      refine ⟨hseg.1, fun s hs => ?_⟩
      rcases hseg.2 s hs with ⟨u, hu_le, hderiv⟩
      have hsT₁ : ∀ τ ∈ Set.Icc (t₁ ⟨p, by omega⟩) (t₁ ⟨p + 1, by omega⟩), γ τ = γ₁ τ := by
        intro τ hτ
        have hτle : τ ≤ T₁ := le_trans hτ.2 (by rw [← ht₁k]; exact ht₁_mono (Fin.le_last _))
        simp [γ, hτle]
      refine ⟨u, hu_le, ?_⟩
      rw [hsT₁ s hs]
      exact hderiv.congr hsT₁ (hsT₁ s hs)
    · have hge : k₁ ≤ (p : ℕ) := Nat.le_of_not_lt hp
      have hlt2 : (p : ℕ) - k₁ < k₂ := by omega
      let q : Fin k₂ := ⟨(p : ℕ) - k₁, hlt2⟩
      have hta : t p.castSucc = T₁ + t₂ q.castSucc := by
        simp only [t, Fin.val_castSucc]
        split_ifs with h
        · have heq : (p : ℕ) = k₁ := by omega
          have h1 : (⟨(p : ℕ), Nat.lt_succ_of_le h⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by ext; simp [heq]
          have h2 : q.castSucc = 0 := by ext; simp [q, heq]
          rw [h1, ht₁k, h2, ht₂0, add_zero]
        · rfl
      have htb : t p.succ = T₁ + t₂ q.succ := by
        simp only [t, Fin.val_succ]
        have hnot : ¬ ((p : ℕ) + 1 ≤ k₁) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 2; ext; simp [q]; omega
      rw [hta, htb]
      have hseg := hseg₂ q
      refine ⟨by linarith [hseg.1], fun s hs => ?_⟩
      have hs' : s - T₁ ∈ Set.Icc (t₂ q.castSucc) (t₂ q.succ) := by
        rcases hs with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      rcases hseg.2 (s - T₁) hs' with ⟨u, hu_le, hderiv⟩
      have hγ_eq : ∀ τ ∈ Set.Icc (T₁ + t₂ q.castSucc) (T₁ + t₂ q.succ), γ τ = γ₂ (τ - T₁) := by
        intro τ hτ
        have hτge : T₁ ≤ τ := by
          have ht2_nonneg : 0 ≤ t₂ q.castSucc := by rw [← ht₂0]; exact ht₂_mono (Fin.zero_le _)
          linarith [hτ.1]
        simp only [γ]
        split_ifs with h
        · have hEq : τ = T₁ := le_antisymm h hτge
          subst hEq; simp [hγ₁T, hγ₂0]
        · rfl
      have hsub : HasDerivWithinAt (fun τ : ℝ => τ - T₁) (1 : ℝ)
          (Set.Icc (T₁ + t₂ q.castSucc) (T₁ + t₂ q.succ)) s :=
        ((hasDerivAt_id s).sub_const T₁).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun τ : ℝ => τ - T₁)
          (Set.Icc (T₁ + t₂ q.castSucc) (T₁ + t₂ q.succ))
          (Set.Icc (t₂ q.castSucc) (t₂ q.succ)) := by
        intro τ ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      have hcomp := hderiv.scomp s hsub hmaps
      refine ⟨u, hu_le, ?_⟩
      rw [hγ_eq s hs]
      simpa using hcomp.congr hγ_eq (hγ_eq s hs)

lemma isSubunitCurve_dilation {n m : ℕ} {α : Fin n → ℕ}
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX1 : ∀ j, X j ∈ HomogVF α 1)
    {x y : Fin n → ℝ} {T r : ℝ} (hr : 0 < r)
    (h : IsSubunitCurve X x y T) :
    IsSubunitCurve X (dilation α r x) (dilation α r y) (r * T) := by
  rcases h with ⟨hT0, γ, k, t, hγ0, hγT, ht0, htk, hseg⟩
  refine ⟨mul_nonneg hr.le hT0, fun s => dilation α r (γ (s / r)), k, fun i => r * t i, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hγ0]
  · simp [mul_div_cancel_left₀ T hr.ne', hγT]
  · simp [ht0]
  · simp [htk]
  · intro p
    have hsp := hseg p
    refine ⟨mul_le_mul_of_nonneg_left hsp.1 hr.le, fun s hs => ?_⟩
    have hs' : s / r ∈ Set.Icc (t p.castSucc) (t p.succ) := by
      rcases hs with ⟨h1, h2⟩
      exact ⟨(le_div_iff₀ hr).mpr (by linarith), (div_le_iff₀ hr).mpr (by linarith)⟩
    rcases hsp.2 (s / r) hs' with ⟨u, hu_le, hderiv⟩
    refine ⟨u, hu_le, ?_⟩
    have hdiv : HasDerivWithinAt (fun τ : ℝ => τ / r) r⁻¹
        (Set.Icc (r * t p.castSucc) (r * t p.succ)) s := by
      simpa using ((hasDerivAt_id s).div_const r).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun τ : ℝ => τ / r)
        (Set.Icc (r * t p.castSucc) (r * t p.succ))
        (Set.Icc (t p.castSucc) (t p.succ)) := by
      intro τ ⟨h1, h2⟩
      exact ⟨(le_div_iff₀ hr).mpr (by linarith), (div_le_iff₀ hr).mpr (by linarith)⟩
    have hcomp1 := hderiv.scomp s hdiv hmaps
    have hdil : HasFDerivAt (dilation α r) (dilationCLM α r) (γ (s / r)) := by
      have heq : dilation α r = dilationCLM α r := funext (fun z => (dilationCLM_apply α r z).symm)
      rw [heq]; exact (dilationCLM α r).hasFDerivAt
    have hcomp2 := hdil.comp_hasDerivWithinAt s hcomp1
    refine hcomp2.congr_deriv ?_
    ext i
    simp only [dilationCLM_apply, dilation, map_smul, map_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hXj := (hX1 j).2 r hr (γ (s / r)) i
    simp only [pow_one] at hXj
    rw [hXj]
    field_simp [hr.ne']

lemma dilation_inv {n : ℕ} (α : Fin n → ℕ) {r : ℝ} (hr : r ≠ 0) (x : Fin n → ℝ) :
    dilation α r (dilation α r⁻¹ x) = x := by
  ext i
  simp only [dilation, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (α i) hr), one_mul]

lemma ccBall_zero_eq_dilation {n m : ℕ} {α : Fin n → ℕ}
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX1 : ∀ j, X j ∈ HomogVF α 1) {r : ℝ} (hr : 0 < r) :
    ccBall X 0 r = dilation α r '' ccBall X 0 1 := by
  have hdil0 : ∀ t : ℝ, dilation α t (0 : Fin n → ℝ) = 0 := fun t => by ext i; simp [dilation]
  ext y
  rw [mem_ccBall_iff hr]
  simp only [Set.mem_image, mem_ccBall_iff zero_lt_one]
  constructor
  · rintro ⟨T, hTr, hcurve⟩
    refine ⟨dilation α r⁻¹ y, ⟨r⁻¹ * T, ?_, ?_⟩, dilation_inv α hr.ne' y⟩
    · rw [inv_mul_lt_iff₀ hr, mul_one]; exact hTr
    · have h := isSubunitCurve_dilation hX1 (inv_pos.mpr hr) hcurve
      rwa [hdil0] at h
  · rintro ⟨z, ⟨T, hT1, hcurve⟩, rfl⟩
    refine ⟨r * T, by nlinarith, ?_⟩
    have h := isSubunitCurve_dilation hX1 hr hcurve
    rwa [hdil0] at h

lemma isSubunitCurve_map {n m : ℕ}
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : Differentiable ℝ F)
    (hpush : ∀ z j, fderiv ℝ F z (X j z) = X j (F z))
    {x y : Fin n → ℝ} {T : ℝ} (h : IsSubunitCurve X x y T) :
    IsSubunitCurve X (F x) (F y) T := by
  rcases h with ⟨hT0, γ, k, t, hγ0, hγT, ht0, htk, hseg⟩
  refine ⟨hT0, fun s => F (γ s), k, t, by simp [hγ0], by simp [hγT], ht0, htk, fun p => ?_⟩
  refine ⟨(hseg p).1, fun s hs => ?_⟩
  rcases (hseg p).2 s hs with ⟨u, hu_le, hderiv⟩
  refine ⟨u, hu_le, ?_⟩
  have hcomp := (hF (γ s)).hasFDerivAt.comp_hasDerivWithinAt s hderiv
  refine hcomp.congr_deriv ?_
  simp only [map_sum, map_smul, hpush]

lemma ccBall_zero_bounded {n m : ℕ} {α : Fin n → ℕ}
    (hα_pos : ∀ i, 1 ≤ α i) (hα_mono : Monotone α)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)}
    (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ ccBall X 0 1, ∀ i : Fin n, |y i| ≤ M := by
  have hpoly : ∀ j i, ∃ P : MvPolynomial (Fin n) ℝ,
      (∀ m ∈ P.support, wdeg α m + 1 = α i) ∧ ∀ z, X j z i = MvPolynomial.eval z P :=
    fun j i => homogVF_exists_poly hα_pos (hX1 j) i
  choose P hP_deg hP_eval using hpoly
  have hbound : ∀ r ≤ n, ∃ M : ℝ, 0 ≤ M ∧
      ∀ (γ : ℝ → (Fin n → ℝ)) (k : ℕ) (t : Fin (k + 1) → ℝ) (T : ℝ),
        0 ≤ T → T ≤ 1 → γ 0 = 0 → t 0 = 0 → t (Fin.last k) = T →
        (∀ p : Fin k, IsSubunitSegment X γ (t p.castSucc) (t p.succ)) →
        ∀ (i : Fin n), (i : ℕ) < r → ∀ s ∈ Set.Icc 0 T, |γ s i| ≤ M := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ r ih =>
      intro hr
      rcases ih (Nat.le_of_succ_le hr) with ⟨M, hM0, hM⟩
      let i₀ : Fin n := ⟨r, hr⟩
      let B : ℝ := max M 1
      have hB1 : 1 ≤ B := le_max_right M 1
      have hBM : M ≤ B := le_max_left M 1
      let K : ℝ := ∑ j : Fin m, ∑ mon ∈ (P j i₀).support,
        |MvPolynomial.coeff mon (P j i₀)| * B ^ (mon.sum fun _ e => e)
      have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun mon _ =>
        mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)
      refine ⟨max M K, le_trans hM0 (le_max_left M K), fun γ k t T hT0 hT1 hγ0 ht0 htk hseg i hi s hs => ?_⟩
      by_cases hir : (i : ℕ) < r
      · exact le_trans (hM γ k t T hT0 hT1 hγ0 ht0 htk hseg i hir s hs) (le_max_left M K)
      · have hi_eq : i = i₀ := by ext; dsimp [i₀]; omega
        subst hi_eq
        have hX_le : ∀ u ∈ Set.Icc 0 T, ∀ j : Fin m, |X j (γ u) i₀| ≤
            ∑ mon ∈ (P j i₀).support, |MvPolynomial.coeff mon (P j i₀)| * B ^ (mon.sum fun _ e => e) := by
          intro u hu j
          rw [hP_eval j i₀ (γ u), MvPolynomial.eval_eq']
          calc |∑ mon ∈ (P j i₀).support, MvPolynomial.coeff mon (P j i₀) * ∏ q : Fin n, γ u q ^ mon q|
              ≤ ∑ mon ∈ (P j i₀).support, |MvPolynomial.coeff mon (P j i₀) * ∏ q : Fin n, γ u q ^ mon q| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ mon ∈ (P j i₀).support, |MvPolynomial.coeff mon (P j i₀)| * ∏ q : Fin n, |γ u q| ^ mon q := by
                refine Finset.sum_congr rfl fun mon _ => ?_
                rw [abs_mul, Finset.abs_prod]
                congr 1
                exact Finset.prod_congr rfl fun q _ => abs_pow _ _
            _ ≤ ∑ mon ∈ (P j i₀).support, |MvPolynomial.coeff mon (P j i₀)| * B ^ (mon.sum fun _ e => e) := by
                refine Finset.sum_le_sum fun mon hmon => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hsum_eq : (mon.sum fun _ e => e) = ∑ q : Fin n, mon q :=
                  Finsupp.sum_fintype _ _ (fun _ => rfl)
                rw [hsum_eq, ← Finset.prod_pow_eq_pow_sum]
                refine Finset.prod_le_prod (fun q _ => pow_nonneg (abs_nonneg _) _) fun q _ => ?_
                by_cases hmq : mon q = 0
                · simp [hmq]
                · have hqpos : 1 ≤ mon q := Nat.one_le_iff_ne_zero.mpr hmq
                  have hαq : α q < α i₀ := by
                    have h1 : α q ≤ mon q * α q := Nat.le_mul_of_pos_left (α q) hqpos
                    have h2 : mon q * α q ≤ wdeg α mon :=
                      Finset.single_le_sum (f := fun a => mon a * α a) (fun _ _ => Nat.zero_le _)
                        (Finsupp.mem_support_iff.mpr hmq)
                    have h3 := hP_deg j i₀ mon hmon
                    omega
                  have hqlt : (q : ℕ) < r := by
                    by_contra hge
                    have hle : α i₀ ≤ α q := hα_mono (by change r ≤ (q : ℕ); omega)
                    omega
                  have hγq : |γ u q| ≤ B :=
                    le_trans (hM γ k t T hT0 hT1 hγ0 ht0 htk hseg q hqlt u hu) hBM
                  exact pow_le_pow_left₀ (abs_nonneg _) hγq (mon q)
        have ht_mono : Monotone t := Fin.monotone_iff_le_succ.mpr (fun p => (hseg p).1)
        have ht_mem : ∀ p : Fin (k + 1), t p ∈ Set.Icc 0 T := fun p =>
          ⟨by rw [← ht0]; exact ht_mono (Fin.zero_le p),
           by rw [← htk]; exact ht_mono (Fin.le_last p)⟩
        have hseg_lip : ∀ (p : Fin k) (v : ℝ), v ∈ Set.Icc (t p.castSucc) (t p.succ) →
            |γ v i₀ - γ (t p.castSucc) i₀| ≤ K * (v - t p.castSucc) := by
          intro p v hv
          have hchoose : ∀ u ∈ Set.Icc (t p.castSucc) (t p.succ),
              ∃ d : ℝ, HasDerivWithinAt (fun τ => γ τ i₀) d (Set.Icc (t p.castSucc) (t p.succ)) u ∧
                |d| ≤ K := by
            intro u hu
            rcases (hseg p).2 u hu with ⟨c, hc_le, hderiv⟩
            have hd_i : HasDerivWithinAt (fun τ => γ τ i₀) (∑ j : Fin m, c j * X j (γ u) i₀)
                (Set.Icc (t p.castSucc) (t p.succ)) u := by
              have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i₀).hasFDerivAt.comp_hasDerivWithinAt u hderiv
              refine hproj.congr_deriv ?_
              simp [smul_eq_mul]
            refine ⟨∑ j : Fin m, c j * X j (γ u) i₀, hd_i, ?_⟩
            have hu_Icc : u ∈ Set.Icc 0 T :=
              ⟨le_trans (ht_mem p.castSucc).1 hu.1, le_trans hu.2 (ht_mem p.succ).2⟩
            calc |∑ j : Fin m, c j * X j (γ u) i₀|
                ≤ ∑ j : Fin m, |c j * X j (γ u) i₀| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j : Fin m, |c j| * |X j (γ u) i₀| := by
                  refine Finset.sum_congr rfl fun j _ => abs_mul _ _
              _ ≤ ∑ j : Fin m, 1 * ∑ mon ∈ (P j i₀).support,
                    |MvPolynomial.coeff mon (P j i₀)| * B ^ (mon.sum fun _ e => e) := by
                  refine Finset.sum_le_sum fun j _ => mul_le_mul ?_ (hX_le u hu_Icc j) (abs_nonneg _) zero_le_one
                  have hsq : (c j) ^ 2 ≤ 1 := le_trans
                    (Finset.single_le_sum (f := fun a => (c a) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
                    hc_le
                  nlinarith [sq_abs (c j), abs_nonneg (c j)]
              _ = K := by simp [K]
          classical
          let df : ℝ → ℝ := fun u =>
            if hu : u ∈ Set.Icc (t p.castSucc) (t p.succ) then (hchoose u hu).choose else 0
          have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun τ => γ τ i₀) (f' := df) (s := Set.Icc (t p.castSucc) (t p.succ))
            (x := t p.castSucc) (y := v) (C := K)
            (fun u hu => by simp only [df, hu, ↓reduceDIte]; exact (hchoose u hu).choose_spec.1)
            (fun u hu => by simp only [df, hu, ↓reduceDIte, Real.norm_eq_abs]; exact (hchoose u hu).choose_spec.2)
            (convex_Icc _ _) ⟨le_rfl, (hseg p).1⟩ hv
          simp only [Real.norm_eq_abs] at hnorm
          rwa [abs_of_nonneg (sub_nonneg.mpr hv.1)] at hnorm
        have hnode : ∀ j : Fin (k + 1), |γ (t j) i₀| ≤ K * t j := by
          intro j
          induction j using Fin.induction with
          | zero => simp [ht0, hγ0]
          | succ p ih =>
            have h1 := hseg_lip p (t p.succ) ⟨(hseg p).1, le_rfl⟩
            have htri : |γ (t p.succ) i₀| ≤ |γ (t p.succ) i₀ - γ (t p.castSucc) i₀| + |γ (t p.castSucc) i₀| := by
              have := abs_add_le (γ (t p.succ) i₀ - γ (t p.castSucc) i₀) (γ (t p.castSucc) i₀)
              simpa using this
            linarith
        have hex_piece : ∀ u ∈ Set.Icc 0 T, |γ u i₀| ≤ K * u := by
          intro u hu
          have hk0 : k = 0 ∨ 0 < k := Nat.eq_zero_or_pos k
          rcases hk0 with rfl | hk_pos
          · have hT_eq : T = 0 := by rw [← htk, ← ht0]; rfl
            have hu0 : u = 0 := le_antisymm (hT_eq ▸ hu.2) hu.1
            subst hu0; simp [hγ0]
          · have hEx : ∃ p : Fin k, u ∈ Set.Icc (t p.castSucc) (t p.succ) := by
              have hS : (Finset.univ.filter fun p : Fin (k + 1) => t p ≤ u).Nonempty :=
                ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [ht0]; exact hu.1⟩⟩
              let pmax := (Finset.univ.filter fun p : Fin (k + 1) => t p ≤ u).max' hS
              have hpmax_le : t pmax ≤ u := (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
              by_cases hlast : pmax = Fin.last k
              · refine ⟨⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩, ?_, ?_⟩
                · exact le_trans (ht_mono (Fin.le_last _)) (by rw [← hlast]; exact hpmax_le)
                · have hsucc_last : (⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩ : Fin k).succ = Fin.last k := by
                    ext; simp; omega
                  rw [hsucc_last, htk]; exact hu.2
              · have hp_lt : (pmax : ℕ) < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp pmax.isLt)
                  (fun heq => hlast (Fin.ext heq))
                refine ⟨⟨pmax, hp_lt⟩, hpmax_le, ?_⟩
                by_contra hgt
                push Not at hgt
                have hmem : (⟨pmax + 1, Nat.succ_lt_succ hp_lt⟩ : Fin (k + 1)) ∈
                    Finset.univ.filter (fun p : Fin (k + 1) => t p ≤ u) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩
                have hle_max := Finset.le_max' _ _ hmem
                have : (pmax : ℕ) + 1 ≤ (pmax : ℕ) := hle_max
                omega
            rcases hEx with ⟨p, hp⟩
            have h1 := hseg_lip p u hp
            have h2 := hnode p.castSucc
            have htri : |γ u i₀| ≤ |γ u i₀ - γ (t p.castSucc) i₀| + |γ (t p.castSucc) i₀| := by
              have := abs_add_le (γ u i₀ - γ (t p.castSucc) i₀) (γ (t p.castSucc) i₀)
              simpa using this
            linarith
        have hKs : K * s ≤ K := by nlinarith [hs.2]
        exact le_trans (le_trans (hex_piece s hs) hKs) (le_max_right M K)
  rcases hbound n le_rfl with ⟨M, hM0, hM⟩
  refine ⟨M, hM0, fun y hy i => ?_⟩
  rcases (mem_ccBall_iff zero_lt_one).mp hy with ⟨T, hT1, hcurve⟩
  rcases isSubunitCurve_symm hcurve with ⟨hT0, γ, k, t, hγ0, hγT, ht0, htk, hseg⟩
  rw [← hγT]
  exact hM γ k t T hT0 hT1.le hγ0 ht0 htk hseg i i.isLt T ⟨hT0, le_rfl⟩

/-! ### Section 5B: Abstract nilpotent Lie group product and Open Horizontal Ball Theorem -/

def foldBch {α : Type*} (op : α → α → α) (zero : α) : ∀ k : ℕ, (Fin k → α) → α
  | 0, _ => zero
  | k + 1, f => op (foldBch op zero k (fun i => f i.castSucc)) (f (Fin.last k))

section NilpotentGroupOpenBall

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

lemma nilExp_conj_eq (s : ℕ) (E Einv W : A) (hEE : E * Einv = 1) (hEinvE : Einv * E = 1) :
    E * nilExp s W * Einv = nilExp s (E * W * Einv) := by
  have hpow : ∀ k : ℕ, (E * W * Einv) ^ k = E * W ^ k * Einv := by
    intro k
    induction k with
    | zero => simp [hEE]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc E * W ^ k * Einv * (E * W * Einv)
          = E * W ^ k * (Einv * E) * W * Einv := by simp only [mul_assoc]
        _ = E * W ^ k * 1 * W * Einv := by rw [hEinvE]
        _ = E * (W ^ k * W) * Einv := by simp only [mul_one, mul_assoc]
  simp only [nilExp, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hpow k]

lemma contDiff_pow_normedRing (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun x : A => x ^ k) := by
  induction k with
  | zero => simpa using (contDiff_const (c := (1 : A)))
  | succ k ih =>
    have heq : (fun x : A => x ^ (k + 1)) = fun x => x ^ k * x := by ext x; rw [pow_succ]
    rw [heq]
    exact ih.mul contDiff_id

lemma contDiff_nilExp (s : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (nilExp s : A → A) := by
  unfold nilExp
  apply ContDiff.sum
  intro k _
  exact (contDiff_pow_normedRing (A := A) k).const_smul ((Nat.factorial k : ℝ)⁻¹)

lemma contDiff_nilLog (s : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (nilLog s : A → A) := by
  unfold nilLog
  apply ContDiff.sum
  intro k _
  exact ((contDiff_pow_normedRing (A := A) k).comp (contDiff_id.sub contDiff_const)).const_smul
    (((-1 : ℝ) ^ (k - 1)) / (k : ℝ))

/-- Top-level BCH group multiplication on a nilpotent Lie subalgebra L ≤ N 1. -/
noncomputable def bchOp [FiniteDimensional ℝ A] (s : ℕ)
    (N : ℕ → Submodule ℝ A)
    (hN_mono : ∀ a b, a ≤ b → N b ≤ N a)
    (hN_mul : ∀ a b, ∀ x ∈ N a, ∀ y ∈ N b, x * y ∈ N (a + b))
    (hN_bot : N (s + 1) = ⊥)
    (L : Submodule ℝ A) (hL_le : L ≤ N 1)
    (hL_br : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (x y : L) : L :=
  ⟨nilLog s (nilExp s x.1 * nilExp s y.1),
    bch_mem_lieSubalgebra s N hN_mono hN_mul hN_bot L hL_le hL_br x.1 y.1 x.2 y.2⟩

lemma bchOp_pow_zero {s : ℕ} {N : ℕ → Submodule ℝ A}
    (hN_mul : ∀ a b, ∀ x ∈ N a, ∀ y ∈ N b, x * y ∈ N (a + b))
    (hN_bot : N (s + 1) = ⊥) {x : A} (hx : x ∈ N 1) : x ^ (s + 1) = 0 := by
  have hpow : ∀ k, 1 ≤ k → x ^ k ∈ N k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hx
      | succ k => rw [pow_succ]; exact hN_mul _ _ _ (ih (Nat.succ_pos k)) _ hx
  have hmem := hpow (s + 1) (Nat.succ_pos s)
  rw [hN_bot] at hmem
  exact (Submodule.mem_bot ℝ).mp hmem

lemma bchOp_exp_sub_mem {s : ℕ} {N : ℕ → Submodule ℝ A}
    (hN_mono : ∀ a b, a ≤ b → N b ≤ N a)
    (hN_mul : ∀ a b, ∀ x ∈ N a, ∀ y ∈ N b, x * y ∈ N (a + b))
    {x : A} (hx : x ∈ N 1) : nilExp s x - 1 ∈ N 1 := by
  have hpow : ∀ k, 1 ≤ k → x ^ k ∈ N k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hx
      | succ k => rw [pow_succ]; exact hN_mul _ _ _ (ih (Nat.succ_pos k)) _ hx
  have heq : nilExp s x - 1 = ∑ k ∈ Finset.range s, ((Nat.factorial (k + 1) : ℝ)⁻¹) • x ^ (k + 1) := by
    simp [nilExp, Finset.sum_range_succ']
  rw [heq]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (hN_mono 1 (k + 1) (Nat.succ_pos k) (hpow (k + 1) (Nat.succ_pos k)))

lemma bchOp_exp [FiniteDimensional ℝ A] {s : ℕ} {N : ℕ → Submodule ℝ A}
    (hN_mono : ∀ a b, a ≤ b → N b ≤ N a)
    (hN_mul : ∀ a b, ∀ x ∈ N a, ∀ y ∈ N b, x * y ∈ N (a + b))
    (hN_bot : N (s + 1) = ⊥)
    {L : Submodule ℝ A} (hL_le : L ≤ N 1)
    (hL_br : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (x y : L) :
    nilExp s (bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br x y).1 =
      nilExp s x.1 * nilExp s y.1 := by
  have hsub : nilExp s x.1 * nilExp s y.1 - 1 ∈ N 1 := by
    set a := nilExp s x.1 - 1
    set b := nilExp s y.1 - 1
    have ha := bchOp_exp_sub_mem (s := s) hN_mono hN_mul (hL_le x.2)
    have hb := bchOp_exp_sub_mem (s := s) hN_mono hN_mul (hL_le y.2)
    have heq : nilExp s x.1 * nilExp s y.1 - 1 = a + b + a * b := by simp only [a, b]; noncomm_ring
    rw [heq]
    exact add_mem (add_mem ha hb) (hN_mono 1 2 (by norm_num) (hN_mul 1 1 a ha b hb))
  have h := nilExp_nilLog s (nilExp s x.1 * nilExp s y.1 - 1) (bchOp_pow_zero hN_mul hN_bot hsub)
  simpa [bchOp] using h

lemma contDiff_bchOp [FiniteDimensional ℝ A] {s : ℕ} {N : ℕ → Submodule ℝ A}
    (hN_mono : ∀ a b, a ≤ b → N b ≤ N a)
    (hN_mul : ∀ a b, ∀ x ∈ N a, ∀ y ∈ N b, x * y ∈ N (a + b))
    (hN_bot : N (s + 1) = ⊥)
    {L : Submodule ℝ A} (hL_le : L ≤ N 1)
    (hL_br : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : L × L => bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br p.1 p.2) := by
  obtain ⟨P_L, hPL⟩ := Submodule.exists_isCompl L
  let πL : A →L[ℝ] L := (Submodule.projectionOnto L P_L hPL).toContinuousLinearMap
  have heq : (fun p : L × L => bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br p.1 p.2) =
      fun p => πL (nilLog s (nilExp s p.1.1 * nilExp s p.2.1)) := by
    funext p
    exact (Submodule.projectionOnto_apply_left hPL (bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br p.1 p.2)).symm
  rw [heq]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : L × L => nilExp s p.1.1) :=
    (contDiff_nilExp s).comp (L.subtype.toContinuousLinearMap.contDiff.comp contDiff_fst)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : L × L => nilExp s p.2.1) :=
    (contDiff_nilExp s).comp (L.subtype.toContinuousLinearMap.contDiff.comp contDiff_snd)
  exact πL.contDiff.comp ((contDiff_nilLog s).comp (h1.mul h2))

lemma contDiff_foldBch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (op : E → E → E) (zero : E) (hop : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × E => op p.1 p.2))
    (g : Fin m → E) (k : ℕ) (idx : Fin k → Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : Fin k → ℝ => foldBch op zero k (fun i => (t i) • g (idx i))) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih =>
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : Fin (k + 1) → ℝ =>
        foldBch op zero k (fun i => (t i.castSucc) • g (idx i.castSucc))) := by
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : Fin (k + 1) → ℝ => fun i : Fin k => t i.castSucc) :=
        contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.castSucc
      exact (ih (fun i => idx i.castSucc)).comp hlin
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : Fin (k + 1) → ℝ => (t (Fin.last k)) • g (idx (Fin.last k))) :=
      (contDiff_apply ℝ ℝ (Fin.last k)).smul contDiff_const
    exact hop.comp (h1.prodMk h2)

lemma bch_rank_claimA {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (bch : E → E → E) (g : Fin m → E)
    (hbch_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × E => bch p.1 p.2))
    (hbch_zero_left : ∀ x, bch 0 x = x) (hbch_zero_right : ∀ x, bch x 0 = x)
    (hbch_mul_neg : ∀ x, bch x (-x) = 0)
    (k₀ : ℕ) (idx₀ : Fin k₀ → Fin m) (a₀ : Fin k₀ → ℝ)
    (hprodExp_append : ∀ {k₁ k₂ : ℕ} (idx₁ : Fin k₁ → Fin m) (idx₂ : Fin k₂ → Fin m)
      (t₁ : Fin k₁ → ℝ) (t₂ : Fin k₂ → ℝ),
      foldBch bch 0 (k₁ + k₂) (fun i => (Fin.append t₁ t₂ i) • g (Fin.append idx₁ idx₂ i)) =
        bch (foldBch bch 0 k₁ (fun i => (t₁ i) • g (idx₁ i)))
            (foldBch bch 0 k₂ (fun i => (t₂ i) • g (idx₂ i))))
    (hprodExp_neg : ∀ (k : ℕ) (idx : Fin k → Fin m) (t : Fin k → ℝ),
      -(foldBch bch 0 k (fun i => (t i) • g (idx i))) =
        foldBch bch 0 k (fun i => (-(t i.rev)) • g (idx i.rev)))
    (W : Submodule ℝ E)
    (hW_def : W = LinearMap.range (fderiv ℝ (fun t : Fin k₀ → ℝ =>
      bch (foldBch bch 0 k₀ (fun i => (t i) • g (idx₀ i)))
          (-(foldBch bch 0 k₀ (fun i => (a₀ i) • g (idx₀ i))))) a₀).toLinearMap)
    (hmax_mem_W : ∀ (K : ℕ) (IDX : Fin K → Fin m) (A₀ : Fin K → ℝ),
      W ≤ LinearMap.range (fderiv ℝ (fun t : Fin K → ℝ =>
        foldBch bch 0 K (fun i => (t i) • g (IDX i))) A₀).toLinearMap →
      LinearMap.range (fderiv ℝ (fun t : Fin K → ℝ =>
        foldBch bch 0 K (fun i => (t i) • g (IDX i))) A₀).toLinearMap = W)
    (j : Fin m) : g j ∈ W := by
  let prodExp : ∀ k : ℕ, (Fin k → Fin m) → (Fin k → ℝ) → E := fun k idx t =>
    foldBch bch 0 k (fun i => (t i) • g (idx i))
  let G : (Fin k₀ → ℝ) → E := fun t => bch (prodExp k₀ idx₀ t) (-(prodExp k₀ idx₀ a₀))
  let idx_rev : Fin k₀ → Fin m := fun i => idx₀ i.rev
  let a_neg : Fin k₀ → ℝ := fun i => -(a₀ i.rev)
  have hG_a₀ : G a₀ = 0 := hbch_mul_neg _
  have hG_eq : ∀ t : Fin k₀ → ℝ,
      G t = foldBch bch 0 (k₀ + k₀) (fun i => (Fin.append t a_neg i) • g (Fin.append idx₀ idx_rev i)) := by
    intro t; simp only [G, prodExp, idx_rev, a_neg]; rw [hprodExp_append, ← hprodExp_neg]
  let IDX1 : Fin (k₀ + k₀ + 1) → Fin m := Fin.append (Fin.append idx₀ idx_rev) (fun _ : Fin 1 => j)
  let A1 : Fin (k₀ + k₀ + 1) → ℝ := Fin.append (Fin.append a₀ a_neg) (fun _ : Fin 1 => 0)
  have hPhi1_diff : Differentiable ℝ (prodExp (k₀ + k₀ + 1) IDX1) :=
    (contDiff_foldBch bch 0 hbch_contDiff g (k₀ + k₀ + 1) IDX1).differentiable (by simp)
  have hPhi_W : W ≤ LinearMap.range (fderiv ℝ (prodExp (k₀ + k₀ + 1) IDX1) A1).toLinearMap := by
    let emb : (Fin k₀ → ℝ) → (Fin (k₀ + k₀ + 1) → ℝ) :=
      fun t => Fin.append (Fin.append t a_neg) (fun _ : Fin 1 => 0)
    have hemb_diff : Differentiable ℝ emb := by
      rw [differentiable_pi]
      intro i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · refine Fin.addCases (fun c => ?_) (fun d => ?_) a
        · simp only [emb, Fin.append_left]; exact differentiable_apply c
        · simp only [emb, Fin.append_left, Fin.append_right]; exact differentiable_const _
      · simp only [emb, Fin.append_right]; exact differentiable_const _
    have hcomp_eq : (prodExp (k₀ + k₀ + 1) IDX1) ∘ emb = G := by
      funext t
      simp only [Function.comp_apply, IDX1, emb, prodExp]
      rw [hprodExp_append, ← hG_eq t]
      have h0 : foldBch bch 0 1 (fun _ : Fin 1 => (0 : ℝ) • g j) = 0 := by
        simp [foldBch, hbch_zero_left]
      rw [h0, hbch_zero_right]
    have hchain : fderiv ℝ G a₀ =
        (fderiv ℝ (prodExp (k₀ + k₀ + 1) IDX1) A1).comp (fderiv ℝ emb a₀) := by
      have h1 := (hPhi1_diff A1).hasFDerivAt.comp a₀ (hemb_diff a₀).hasFDerivAt
      rw [hcomp_eq] at h1
      exact h1.fderiv
    rw [hW_def]
    rintro v ⟨u, rfl⟩
    exact ⟨fderiv ℝ emb a₀ u, by
      change fderiv ℝ (prodExp (k₀ + k₀ + 1) IDX1) A1 (fderiv ℝ emb a₀ u) = fderiv ℝ G a₀ u
      rw [← ContinuousLinearMap.comp_apply, ← hchain]⟩
  have hPhi_gj : g j ∈ LinearMap.range (fderiv ℝ (prodExp (k₀ + k₀ + 1) IDX1) A1).toLinearMap := by
    let emb : ℝ → (Fin (k₀ + k₀ + 1) → ℝ) :=
      fun τ => Fin.append (Fin.append a₀ a_neg) (fun _ : Fin 1 => τ)
    have hemb_diff : DifferentiableAt ℝ emb 0 := by
      rw [differentiableAt_pi]
      intro i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [emb, Fin.append_left]; exact differentiableAt_const _
      · simp only [emb, Fin.append_right]; exact differentiableAt_id
    have hcomp_eq : (fun τ => prodExp (k₀ + k₀ + 1) IDX1 (emb τ)) = fun τ => τ • g j := by
      funext τ
      simp only [IDX1, emb, prodExp]
      rw [hprodExp_append, ← hG_eq a₀, hG_a₀, hbch_zero_left]
      simp [foldBch, hbch_zero_left]
    have hA1 : emb 0 = A1 := rfl
    have hderiv1 : HasDerivAt (fun τ => prodExp (k₀ + k₀ + 1) IDX1 (emb τ))
        (fderiv ℝ (prodExp (k₀ + k₀ + 1) IDX1) A1 (deriv emb 0)) 0 := by
      rw [← hA1]
      exact (hPhi1_diff (emb 0)).hasFDerivAt.comp_hasDerivAt 0 hemb_diff.hasDerivAt
    have hderiv2 : HasDerivAt (fun τ => prodExp (k₀ + k₀ + 1) IDX1 (emb τ)) (g j) 0 := by
      rw [hcomp_eq]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (g j)
    exact ⟨deriv emb 0, hderiv1.unique hderiv2⟩
  rw [hmax_mem_W (k₀ + k₀ + 1) IDX1 A1 hPhi_W] at hPhi_gj
  exact hPhi_gj

lemma bch_rank_claimB_conj {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (bch : E → E → E) (g : Fin m → E)
    (hbch_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × E => bch p.1 p.2))
    (hbch_assoc : ∀ x y z, bch (bch x y) z = bch x (bch y z))
    (hbch_zero_left : ∀ x, bch 0 x = x) (hbch_zero_right : ∀ x, bch x 0 = x)
    (hbch_mul_neg : ∀ x, bch x (-x) = 0)
    (k₀ : ℕ) (idx₀ : Fin k₀ → Fin m) (a₀ : Fin k₀ → ℝ)
    (hprodExp_append : ∀ {k₁ k₂ : ℕ} (idx₁ : Fin k₁ → Fin m) (idx₂ : Fin k₂ → Fin m)
      (t₁ : Fin k₁ → ℝ) (t₂ : Fin k₂ → ℝ),
      foldBch bch 0 (k₁ + k₂) (fun i => (Fin.append t₁ t₂ i) • g (Fin.append idx₁ idx₂ i)) =
        bch (foldBch bch 0 k₁ (fun i => (t₁ i) • g (idx₁ i)))
            (foldBch bch 0 k₂ (fun i => (t₂ i) • g (idx₂ i))))
    (hprodExp_neg : ∀ (k : ℕ) (idx : Fin k → Fin m) (t : Fin k → ℝ),
      -(foldBch bch 0 k (fun i => (t i) • g (idx i))) =
        foldBch bch 0 k (fun i => (-(t i.rev)) • g (idx i.rev)))
    (W : Submodule ℝ E)
    (hW_def : W = LinearMap.range (fderiv ℝ (fun t : Fin k₀ → ℝ =>
      bch (foldBch bch 0 k₀ (fun i => (t i) • g (idx₀ i)))
          (-(foldBch bch 0 k₀ (fun i => (a₀ i) • g (idx₀ i))))) a₀).toLinearMap)
    (hmax_mem_W : ∀ (K : ℕ) (IDX : Fin K → Fin m) (A₀ : Fin K → ℝ),
      W ≤ LinearMap.range (fderiv ℝ (fun t : Fin K → ℝ =>
        foldBch bch 0 K (fun i => (t i) • g (IDX i))) A₀).toLinearMap →
      LinearMap.range (fderiv ℝ (fun t : Fin K → ℝ =>
        foldBch bch 0 K (fun i => (t i) • g (IDX i))) A₀).toLinearMap = W)
    (j : Fin m) (u : ℝ) (conjLin : E →L[ℝ] E)
    (hconj_eq : ∀ v : E, bch (bch (u • g j) v) (-(u • g j)) = conjLin v)
    (w : E) (hw : w ∈ W) : conjLin w ∈ W := by
  let prodExp : ∀ k : ℕ, (Fin k → Fin m) → (Fin k → ℝ) → E := fun k idx t =>
    foldBch bch 0 k (fun i => (t i) • g (idx i))
  let G : (Fin k₀ → ℝ) → E := fun t => bch (prodExp k₀ idx₀ t) (-(prodExp k₀ idx₀ a₀))
  let idx_rev : Fin k₀ → Fin m := fun i => idx₀ i.rev
  let a_neg : Fin k₀ → ℝ := fun i => -(a₀ i.rev)
  have hG_a₀ : G a₀ = 0 := hbch_mul_neg _
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
    hbch_contDiff.comp ((contDiff_foldBch bch 0 hbch_contDiff g k₀ idx₀).prodMk contDiff_const)
  have hG_eq : ∀ t : Fin k₀ → ℝ,
      G t = foldBch bch 0 (k₀ + k₀) (fun i => (Fin.append t a_neg i) • g (Fin.append idx₀ idx_rev i)) := by
    intro t; simp only [G, prodExp, idx_rev, a_neg]; rw [hprodExp_append, ← hprodExp_neg]
  let K2 := (k₀ + k₀) + (1 + ((k₀ + k₀) + 1))
  let IDX2 : Fin K2 → Fin m :=
    Fin.append (Fin.append idx₀ idx_rev)
      (Fin.append (fun _ : Fin 1 => j)
        (Fin.append (Fin.append idx₀ idx_rev) (fun _ : Fin 1 => j)))
  let A2 : Fin K2 → ℝ :=
    Fin.append (Fin.append a₀ a_neg)
      (Fin.append (fun _ : Fin 1 => u)
        (Fin.append (Fin.append a₀ a_neg) (fun _ : Fin 1 => -u)))
  have hPhi2_diff : Differentiable ℝ (prodExp K2 IDX2) :=
    (contDiff_foldBch bch 0 hbch_contDiff g K2 IDX2).differentiable (by simp)
  have h1g : foldBch bch 0 1 (fun _ : Fin 1 => u • g j) = u • g j := by simp [foldBch, hbch_zero_left]
  have h2g : foldBch bch 0 1 (fun _ : Fin 1 => (-u) • g j) = -(u • g j) := by
    simp [foldBch, hbch_zero_left, neg_smul]
  have hPhi2_W : W ≤ LinearMap.range (fderiv ℝ (prodExp K2 IDX2) A2).toLinearMap := by
    let emb : (Fin k₀ → ℝ) → (Fin K2 → ℝ) := fun t =>
      Fin.append (Fin.append t a_neg)
        (Fin.append (fun _ : Fin 1 => u)
          (Fin.append (Fin.append a₀ a_neg) (fun _ : Fin 1 => -u)))
    have hemb_diff : Differentiable ℝ emb := by
      rw [differentiable_pi]
      intro i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · refine Fin.addCases (fun c => ?_) (fun d => ?_) a
        · simp only [emb, Fin.append_left]; exact differentiable_apply c
        · simp only [emb, Fin.append_left, Fin.append_right]; exact differentiable_const _
      · simp only [emb, Fin.append_right]; exact differentiable_const _
    have hcomp_eq : (prodExp K2 IDX2) ∘ emb = G := by
      funext t
      simp only [Function.comp_apply, IDX2, emb, prodExp]
      rw [hprodExp_append (Fin.append idx₀ idx_rev), ← hG_eq t,
        hprodExp_append (fun _ : Fin 1 => j), hprodExp_append (Fin.append idx₀ idx_rev),
        ← hG_eq a₀, hG_a₀, h1g, h2g, hbch_zero_left, hbch_mul_neg, hbch_zero_right]
    have hchain : fderiv ℝ G a₀ = (fderiv ℝ (prodExp K2 IDX2) A2).comp (fderiv ℝ emb a₀) := by
      have h1 := (hPhi2_diff A2).hasFDerivAt.comp a₀ (hemb_diff a₀).hasFDerivAt
      rw [hcomp_eq] at h1
      exact h1.fderiv
    rw [hW_def]
    rintro v ⟨t, rfl⟩
    exact ⟨fderiv ℝ emb a₀ t, by
      change fderiv ℝ (prodExp K2 IDX2) A2 (fderiv ℝ emb a₀ t) = fderiv ℝ G a₀ t
      rw [← ContinuousLinearMap.comp_apply, ← hchain]⟩
  have hPhi2_conj : conjLin w ∈ LinearMap.range (fderiv ℝ (prodExp K2 IDX2) A2).toLinearMap := by
    let emb : (Fin k₀ → ℝ) → (Fin K2 → ℝ) := fun t =>
      Fin.append (Fin.append a₀ a_neg)
        (Fin.append (fun _ : Fin 1 => u)
          (Fin.append (Fin.append t a_neg) (fun _ : Fin 1 => -u)))
    have hemb_diff : Differentiable ℝ emb := by
      rw [differentiable_pi]
      intro i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [emb, Fin.append_left]; exact differentiable_const _
      · refine Fin.addCases (fun c => ?_) (fun d => ?_) b
        · simp only [emb, Fin.append_right, Fin.append_left]; exact differentiable_const _
        · refine Fin.addCases (fun e => ?_) (fun f => ?_) d
          · refine Fin.addCases (fun p => ?_) (fun q => ?_) e
            · simp only [emb, Fin.append_right, Fin.append_left]; exact differentiable_apply p
            · simp only [emb, Fin.append_right, Fin.append_left]; exact differentiable_const _
          · simp only [emb, Fin.append_right]; exact differentiable_const _
    have hcomp_eq : (prodExp K2 IDX2) ∘ emb = fun t => conjLin (G t) := by
      funext t
      simp only [Function.comp_apply, IDX2, emb, prodExp]
      rw [hprodExp_append (Fin.append idx₀ idx_rev), ← hG_eq a₀,
        hprodExp_append (fun _ : Fin 1 => j), hprodExp_append (Fin.append idx₀ idx_rev),
        ← hG_eq t, hG_a₀, hbch_zero_left, h1g, h2g, ← hbch_assoc, hconj_eq]
    have hchain : conjLin.comp (fderiv ℝ G a₀) =
        (fderiv ℝ (prodExp K2 IDX2) A2).comp (fderiv ℝ emb a₀) := by
      have h1 := (hPhi2_diff A2).hasFDerivAt.comp a₀ (hemb_diff a₀).hasFDerivAt
      have h2 := conjLin.hasFDerivAt.comp a₀ (hG_smooth.differentiable (by simp) a₀).hasFDerivAt
      rw [hcomp_eq] at h1
      exact h2.unique h1
    rw [hW_def] at hw
    rcases hw with ⟨t, rfl⟩
    exact ⟨fderiv ℝ emb a₀ t, by
      change fderiv ℝ (prodExp K2 IDX2) A2 (fderiv ℝ emb a₀ t) = conjLin (fderiv ℝ G a₀ t)
      calc fderiv ℝ (prodExp K2 IDX2) A2 (fderiv ℝ emb a₀ t)
          = ((fderiv ℝ (prodExp K2 IDX2) A2).comp (fderiv ℝ emb a₀)) t := rfl
        _ = (conjLin.comp (fderiv ℝ G a₀)) t := by rw [← hchain]
        _ = conjLin (fderiv ℝ G a₀ t) := rfl⟩
  rw [hmax_mem_W K2 IDX2 A2 hPhi2_W] at hPhi2_conj
  exact hPhi2_conj

lemma bch_rank_deriv_mem_W {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (f : ℝ → E) (v : E)
    (hf_W : ∀ u : ℝ, f u ∈ W) (hderiv : HasDerivAt f v 0) : v ∈ W := by
  obtain ⟨PW, hPW⟩ := Submodule.exists_isCompl W
  let πW : E →L[ℝ] E := (PW.subtype.comp (Submodule.projectionOnto PW W hPW.symm)).toContinuousLinearMap
  have hπW_ker : ∀ x : E, πW x = 0 ↔ x ∈ W := by
    intro x
    simp only [πW, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_eq_zero]
    constructor
    · intro h0
      have hdecomp : x = (Submodule.projectionOnto PW W hPW.symm x : E) +
          (Submodule.projectionOnto W PW hPW x : E) := by
        have hx : x ∈ PW ⊔ W := by rw [hPW.symm.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨p, hp, m, hm, rfl⟩
        rw [map_add, map_add,
          Submodule.projectionOnto_apply_left hPW.symm ⟨p, hp⟩,
          Submodule.projectionOnto_apply_right hPW.symm ⟨m, hm⟩,
          Submodule.projectionOnto_apply_right hPW ⟨p, hp⟩,
          Submodule.projectionOnto_apply_left hPW ⟨m, hm⟩]
        simp
      rw [h0, ZeroMemClass.coe_zero, zero_add] at hdecomp
      rw [hdecomp]
      exact (Submodule.projectionOnto W PW hPW x).2
    · intro hx
      exact Submodule.projectionOnto_apply_right hPW.symm ⟨x, hx⟩
  have h1 : HasDerivAt (fun u => πW (f u)) (πW v) 0 := πW.hasFDerivAt.comp_hasDerivAt 0 hderiv
  have h0 : (fun u => πW (f u)) = fun _ => 0 := funext fun u => (hπW_ker _).mpr (hf_W u)
  have h2 : HasDerivAt (fun u => πW (f u)) 0 0 := by rw [h0]; exact hasDerivAt_const 0 0
  exact (hπW_ker v).mp (h1.unique h2)

lemma bch_rank_ift {m k₀ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (bch : E → E → E) (g : Fin m → E) (idx₀ : Fin k₀ → Fin m) (a₀ : Fin k₀ → ℝ)
    (G : (Fin k₀ → ℝ) → E) (hG_a₀ : G a₀ = 0) (hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G)
    (hG_eq : ∀ t : Fin k₀ → ℝ,
      G t = foldBch bch 0 (k₀ + k₀) (fun i => (Fin.append t (fun r => -(a₀ r.rev)) i) •
        g (Fin.append idx₀ (fun r => idx₀ r.rev) i)))
    (hW_top : LinearMap.range (fderiv ℝ G a₀).toLinearMap = ⊤) :
    ∃ (R₀ : ℝ) (U₀ : Set E), 0 < R₀ ∧ IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      ∀ Y ∈ U₀, ∃ (k : ℕ) (idx : Fin k → Fin m) (t : Fin k → ℝ),
        (∑ i : Fin k, |t i|) < R₀ ∧
        Y = foldBch bch 0 k (fun i => (t i) • g (idx i)) := by
  obtain ⟨σ_lin, hσ_lin⟩ := LinearMap.exists_rightInverse_of_surjective
    (fderiv ℝ G a₀).toLinearMap hW_top
  let σ : E →L[ℝ] (Fin k₀ → ℝ) := σ_lin.toContinuousLinearMap
  have hσ : (fderiv ℝ G a₀).comp σ = ContinuousLinearMap.id ℝ E := by
    ext v; exact LinearMap.congr_fun hσ_lin v
  let H : E → E := fun v => G (a₀ + σ v)
  have hH_zero : H 0 = 0 := by simp [H, hG_a₀]
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) H := hG_smooth.comp (contDiff_const.add σ.contDiff)
  have hH_fderiv : HasFDerivAt H (ContinuousLinearMap.id ℝ E) 0 := by
    have h0 : a₀ + σ 0 = a₀ := by simp
    have hG_at : HasFDerivAt G (fderiv ℝ G a₀) (a₀ + σ 0) := by
      simpa [h0] using (hG_smooth.differentiable (by simp) a₀).hasFDerivAt
    have h1 := hG_at.comp (0 : E)
      ((hasFDerivAt_const a₀ (0 : E)).fun_add σ.hasFDerivAt)
    have hcomp : G ∘ (fun v => a₀ + σ v) = H := rfl
    rw [hcomp, zero_add, hσ] at h1
    exact h1
  have hH_strict : HasStrictFDerivAt H (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    have hs := (hH_smooth.contDiffAt (x := 0)).hasStrictFDerivAt (by simp)
    rwa [hH_fderiv.fderiv] at hs
  let e := hH_strict.toOpenPartialHomeomorph H
  let U₀ : Set E := e.target ∩ e.symm ⁻¹' Metric.ball (0 : E) 1
  have hU₀_open : IsOpen U₀ :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target Metric.isOpen_ball
  have h0_src : (0 : E) ∈ e.source := hH_strict.mem_toOpenPartialHomeomorph_source
  have h0_tgt : (0 : E) ∈ e.target := by
    have := e.map_source h0_src; simpa [e, hH_zero] using this
  have h0_U₀ : (0 : E) ∈ U₀ := by
    refine ⟨h0_tgt, ?_⟩
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have hsymm0 : e.symm 0 = 0 := by have := e.left_inv h0_src; simpa [e, hH_zero] using this
    rw [hsymm0, norm_zero]; exact zero_lt_one
  let R₀ : ℝ := 2 * (∑ i : Fin k₀, |a₀ i|) + (k₀ : ℝ) * ‖σ‖ + 1
  have hR₀_pos : 0 < R₀ := by
    have h1 : 0 ≤ ∑ i : Fin k₀, |a₀ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h2 : 0 ≤ (k₀ : ℝ) * ‖σ‖ := mul_nonneg (Nat.cast_nonneg k₀) (norm_nonneg σ)
    linarith
  refine ⟨R₀, U₀, hR₀_pos, hU₀_open, h0_U₀, fun Y hY => ?_⟩
  let v : E := e.symm Y
  have hv_norm : ‖v‖ < 1 := by simpa [v, Metric.mem_ball, dist_zero_right] using hY.2
  have hHv : H v = Y := e.right_inv hY.1
  refine ⟨k₀ + k₀, Fin.append idx₀ (fun r => idx₀ r.rev), Fin.append (a₀ + σ v) (fun r => -(a₀ r.rev)), ?_, ?_⟩
  · have hsum : ∑ i : Fin (k₀ + k₀), |Fin.append (a₀ + σ v) (fun r => -(a₀ r.rev)) i| =
        (∑ i : Fin k₀, |a₀ i + σ v i|) + ∑ i : Fin k₀, |-(a₀ i.rev)| := by
      rw [Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.append_right]
    rw [hsum]
    have hrev : ∑ i : Fin k₀, |-(a₀ i.rev)| = ∑ i : Fin k₀, |a₀ i| := by
      simp_rw [abs_neg]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun i => rfl
    have htri : ∑ i : Fin k₀, |a₀ i + σ v i| ≤ (∑ i : Fin k₀, |a₀ i|) + (k₀ : ℝ) * ‖σ‖ := by
      calc ∑ i : Fin k₀, |a₀ i + σ v i|
          ≤ ∑ i : Fin k₀, (|a₀ i| + |σ v i|) := Finset.sum_le_sum fun i _ => abs_add_le _ _
        _ = (∑ i : Fin k₀, |a₀ i|) + ∑ i : Fin k₀, |σ v i| := Finset.sum_add_distrib
        _ ≤ (∑ i : Fin k₀, |a₀ i|) + ∑ _i : Fin k₀, ‖σ‖ := by
            gcongr with i
            have h1 : |σ v i| ≤ ‖σ v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (σ v) i
            have h2 : ‖σ v‖ ≤ ‖σ‖ * ‖v‖ := σ.le_opNorm v
            have h3 : ‖σ‖ * ‖v‖ ≤ ‖σ‖ * 1 := mul_le_mul_of_nonneg_left hv_norm.le (norm_nonneg σ)
            linarith
        _ = (∑ i : Fin k₀, |a₀ i|) + (k₀ : ℝ) * ‖σ‖ := by simp
    linarith
  · rw [← hG_eq (a₀ + σ v)]
    exact hHv.symm

lemma bch_conj_eq_adPow [FiniteDimensional ℝ A] {s : ℕ}
    {N : ℕ → Submodule ℝ A}
    (hN_mono : ∀ a b, a ≤ b → N b ≤ N a)
    (hN_mul : ∀ a b, ∀ x ∈ N a, ∀ y ∈ N b, x * y ∈ N (a + b))
    (hN_bot : N (s + 1) = ⊥)
    {L : Submodule ℝ A} (hL_le : L ≤ N 1)
    (hL_br : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L) (a : L) :
    ∃ conjLin : ℝ → L →L[ℝ] L,
      (∀ u v, bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br
        (bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br (u • a) v) (-(u • a)) = conjLin u v) ∧
      (∀ w : L, HasDerivAt (fun u : ℝ => conjLin u w)
        ⟨a.1 * w.1 - w.1 * a.1, hL_br a.1 a.2 w.1 w.2⟩ 0) := by
  have hN1_pow0 : ∀ x ∈ N 1, x ^ (s + 1) = 0 := fun x hx => bchOp_pow_zero hN_mul hN_bot hx
  have had_L : ∀ k : ℕ, ∀ v : L, adPow a.1 k v.1 ∈ L := by
    intro k v; induction k with | zero => exact v.2 | succ k ih => exact hL_br _ a.2 _ ih
  have had_zero : ∀ k ≥ 2 * s + 1, ∀ v : L, adPow a.1 k v.1 = 0 := by
    intro k hk v
    have had_N : ∀ r : ℕ, adPow a.1 r v.1 ∈ N (1 + r) := by
      intro r
      induction r with
      | zero => simpa [adPow] using hL_le v.2
      | succ r ihr =>
        simp only [adPow]
        have h1 := hN_mul 1 (1 + r) _ (hL_le a.2) _ ihr
        have h2 := hN_mul (1 + r) 1 _ ihr _ (hL_le a.2)
        rw [show 1 + (1 + r) = 1 + (r + 1) by omega] at h1
        rw [show (1 + r) + 1 = 1 + (r + 1) by omega] at h2
        exact sub_mem h1 h2
    have hmem := hN_mono (s + 1) (1 + k) (by omega) (had_N k)
    rw [hN_bot] at hmem
    exact (Submodule.mem_bot ℝ).mp hmem
  have had_add : ∀ k : ℕ, ∀ v₁ v₂ : A, adPow a.1 k (v₁ + v₂) = adPow a.1 k v₁ + adPow a.1 k v₂ := by
    intro k; induction k with
    | zero => intro v₁ v₂; rfl
    | succ k ih => intro v₁ v₂; simp only [adPow, ih, mul_add, add_mul]; abel
  have had_smul : ∀ k : ℕ, ∀ c : ℝ, ∀ v : A, adPow a.1 k (c • v) = c • adPow a.1 k v := by
    intro k c; induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; simp only [adPow, ih, mul_smul_comm, smul_mul_assoc, smul_sub]
  let conjLin : ℝ → L →L[ℝ] L := fun u =>
    (∑ k ∈ Finset.range (2 * s + 2),
      ((Nat.factorial k : ℝ)⁻¹ * u ^ k) •
        ({ toFun := fun v : L => ⟨adPow a.1 k v.1, had_L k v⟩
           map_add' := fun v₁ v₂ => Subtype.ext (had_add k v₁.1 v₂.1)
           map_smul' := fun c v => Subtype.ext (had_smul k c v.1) } : L →ₗ[ℝ] L)).toContinuousLinearMap
  refine ⟨conjLin, ?_, ?_⟩
  · intro u v
    apply Subtype.ext
    rw [← nilLog_nilExp s (bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br
          (bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br (u • a) v) (-(u • a))).1
          (hN1_pow0 _ (hL_le (bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br
          (bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br (u • a) v) (-(u • a))).2)),
        ← nilLog_nilExp s (conjLin u v).1 (hN1_pow0 _ (hL_le (conjLin u v).2))]
    congr 1
    rw [bchOp_exp, bchOp_exp]
    have hu_pow : (u • a.1) ^ (s + 1) = 0 := by rw [smul_pow, hN1_pow0 _ (hL_le a.2), smul_zero]
    have hconj := nilExp_conj_eq s (nilExp s (u • a.1)) (nilExp s (-(u • a.1))) v.1
      (nilExp_mul_neg s _ hu_pow) (nilExp_neg_mul s _ hu_pow)
    change nilExp s (u • a.1) * nilExp s v.1 * nilExp s (-(u • a.1)) = _
    rw [hconj, adPow_conj_exp s a.1 v.1 (hN1_pow0 _ (hL_le a.2)) (fun k hk => had_zero k hk v) u]
    congr 1
    symm
    simp only [conjLin, LinearMap.coe_toContinuousLinearMap', LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, SetLike.val_smul]
    rw [Finset.sum_range_succ, had_zero (2 * s + 1) le_rfl v, smul_zero, add_zero]
  · intro w
    have hfun : (fun u : ℝ => conjLin u w) = fun u => ∑ k ∈ Finset.range (2 * s + 2),
        ((Nat.factorial k : ℝ)⁻¹ * u ^ k) • (⟨adPow a.1 k w.1, had_L k w⟩ : L) := by
      funext u; simp [conjLin]
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range (2 * s + 2),
          ((Nat.factorial k : ℝ)⁻¹ * u ^ k) • (⟨adPow a.1 k w.1, had_L k w⟩ : L))
        (∑ k ∈ Finset.range (2 * s + 2),
          ((Nat.factorial k : ℝ)⁻¹ * ((k : ℝ) * (0 : ℝ) ^ (k - 1))) •
            (⟨adPow a.1 k w.1, had_L k w⟩ : L)) 0 := by
      apply HasDerivAt.fun_sum; intro k _
      exact ((hasDerivAt_pow k (0 : ℝ)).const_mul ((Nat.factorial k : ℝ)⁻¹)).smul_const _
    refine h1.congr_deriv ?_
    rw [Finset.sum_eq_single 1]
    · apply Subtype.ext; simp [adPow]
    · intro k _ hk1; cases k with | zero => simp | succ k => simp [zero_pow (by omega : k ≠ 0)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma bch_open_horizontal_ball_aux {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (bch : E → E → E) (br : E → E → E) (g : Fin m → E)
    (hcontDiff_bch : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × E => bch p.1 p.2))
    (hbch_assoc : ∀ x y z, bch (bch x y) z = bch x (bch y z))
    (hbch_zero_left : ∀ x, bch 0 x = x)
    (hbch_zero_right : ∀ x, bch x 0 = x)
    (hbch_mul_neg : ∀ x, bch x (-x) = 0)
    (hbch_neg_mul : ∀ x, bch (-x) x = 0)
    (hbr_add_left : ∀ x₁ x₂ y, br (x₁ + x₂) y = br x₁ y + br x₂ y)
    (hbr_zero_left : ∀ y, br 0 y = 0)
    (hbr_smul_left : ∀ c : ℝ, ∀ x y, br (c • x) y = c • br x y)
    (hbr_jacobi : ∀ x y z, br (br x y) z = br x (br y z) - br y (br x z))
    (hconj_deriv : ∀ j : Fin m, ∃ conjLin : ℝ → E →L[ℝ] E,
      (∀ u v, bch (bch (u • g j) v) (-(u • g j)) = conjLin u v) ∧
      (∀ w, HasDerivAt (fun u : ℝ => conjLin u w) (br (g j) w) 0))
    (hgen : ∀ S : Submodule ℝ E, (∀ j, g j ∈ S) →
      (∀ x ∈ S, ∀ y ∈ S, br x y ∈ S) → S = ⊤) :
    ∃ (R₀ : ℝ) (U₀ : Set E), 0 < R₀ ∧ IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      ∀ Y ∈ U₀, ∃ (k : ℕ) (idx : Fin k → Fin m) (t : Fin k → ℝ),
        (∑ i : Fin k, |t i|) < R₀ ∧
        Y = foldBch bch 0 k (fun i => (t i) • g (idx i)) := by
  have hbch_neg_bch : ∀ x y : E, -(bch x y) = bch (-y) (-x) := fun x y => by
    have h1 : bch (bch x y) (bch (-y) (-x)) = 0 := by
      rw [hbch_assoc, ← hbch_assoc y (-y), hbch_mul_neg, hbch_zero_left, hbch_mul_neg]
    calc -(bch x y) = bch (-(bch x y)) 0 := (hbch_zero_right _).symm
      _ = bch (-(bch x y)) (bch (bch x y) (bch (-y) (-x))) := by rw [h1]
      _ = bch (bch (-(bch x y)) (bch x y)) (bch (-y) (-x)) := (hbch_assoc _ _ _).symm
      _ = bch (-y) (-x) := by rw [hbch_neg_mul, hbch_zero_left]
  have hfold_append : ∀ {k₁ k₂ : ℕ} (v₁ : Fin k₁ → E) (v₂ : Fin k₂ → E),
      foldBch bch 0 (k₁ + k₂) (Fin.append v₁ v₂) =
        bch (foldBch bch 0 k₁ v₁) (foldBch bch 0 k₂ v₂) := by
    intro k₁ k₂
    induction k₂ with
    | zero =>
      intro v₁ v₂
      simp only [foldBch, hbch_zero_right]
      congr 1; funext i; exact Fin.append_left v₁ v₂ i
    | succ k₂ ih =>
      intro v₁ v₂
      have h1 : foldBch bch 0 (k₁ + (k₂ + 1)) (Fin.append v₁ v₂) =
          bch (foldBch bch 0 (k₁ + k₂) (Fin.append v₁ (fun i => v₂ i.castSucc))) (v₂ (Fin.last k₂)) := by
        simp only [foldBch]
        congr 1
        · congr 1; funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · change Fin.append v₁ v₂ (Fin.castAdd (k₂ + 1) a) = Fin.append v₁ (fun i => v₂ i.castSucc) (Fin.castAdd k₂ a)
            simp [Fin.append_left]
          · change Fin.append v₁ v₂ (Fin.natAdd k₁ b.castSucc) = Fin.append v₁ (fun i => v₂ i.castSucc) (Fin.natAdd k₁ b)
            simp [Fin.append_right]
        · change Fin.append v₁ v₂ (Fin.last (k₁ + k₂)) = v₂ (Fin.last k₂)
          have hlast : Fin.last (k₁ + k₂) = Fin.natAdd k₁ (Fin.last k₂) := by ext; simp
          rw [hlast, Fin.append_right]
      rw [h1, ih, hbch_assoc]; rfl
  have hprodExp_append : ∀ {k₁ k₂ : ℕ} (idx₁ : Fin k₁ → Fin m) (idx₂ : Fin k₂ → Fin m)
      (t₁ : Fin k₁ → ℝ) (t₂ : Fin k₂ → ℝ),
      foldBch bch 0 (k₁ + k₂) (fun i => (Fin.append t₁ t₂ i) • g (Fin.append idx₁ idx₂ i)) =
        bch (foldBch bch 0 k₁ (fun i => (t₁ i) • g (idx₁ i)))
            (foldBch bch 0 k₂ (fun i => (t₂ i) • g (idx₂ i))) := by
    intro k₁ k₂ idx₁ idx₂ t₁ t₂
    have heq : (fun i : Fin (k₁ + k₂) => (Fin.append t₁ t₂ i) • g (Fin.append idx₁ idx₂ i)) =
        Fin.append (fun i => (t₁ i) • g (idx₁ i)) (fun i => (t₂ i) • g (idx₂ i)) := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [Fin.append_left, Fin.append_right]
    rw [heq, hfold_append]
  have hfold_cons : ∀ (k : ℕ) (v : Fin (k + 1) → E),
      foldBch bch 0 (k + 1) v = bch (v 0) (foldBch bch 0 k (fun i => v i.succ)) := by
    intro k
    induction k with
    | zero => intro v; simp [foldBch, hbch_zero_left, hbch_zero_right]
    | succ k ih =>
      intro v
      change bch (foldBch bch 0 (k + 1) (fun i => v i.castSucc)) (v (Fin.last (k + 1))) = _
      rw [ih (fun i => v i.castSucc), hbch_assoc]
      rfl
  have hprodExp_neg : ∀ (k : ℕ) (idx : Fin k → Fin m) (t : Fin k → ℝ),
      -(foldBch bch 0 k (fun i => (t i) • g (idx i))) =
        foldBch bch 0 k (fun i => (-(t i.rev)) • g (idx i.rev)) := by
    intro k
    induction k with
    | zero => intro idx t; simp [foldBch]
    | succ k ih =>
      intro idx t
      change -(bch (foldBch bch 0 k (fun i => (t i.castSucc) • g (idx i.castSucc)))
        ((t (Fin.last k)) • g (idx (Fin.last k)))) = _
      rw [hbch_neg_bch, ih, ← neg_smul, hfold_cons]
      simp only [Fin.rev_zero]
      congr 2; funext i
      have hrev : i.succ.rev = i.rev.castSucc := by ext; simp [Fin.rev]
      rw [hrev]
  let Ranks : Set ℕ := {r | ∃ (k : ℕ) (idx : Fin k → Fin m) (a : Fin k → ℝ),
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun t : Fin k → ℝ =>
      foldBch bch 0 k (fun i => (t i) • g (idx i))) a).toLinearMap) = r}
  have hRanks_nonempty : Ranks.Nonempty := ⟨_, 0, Fin.elim0, Fin.elim0, rfl⟩
  have hRanks_bdd : BddAbove Ranks := ⟨Module.finrank ℝ E, by rintro r ⟨_, _, _, rfl⟩; exact Submodule.finrank_le _⟩
  rcases Nat.sSup_mem hRanks_nonempty hRanks_bdd with ⟨k₀, idx₀, a₀, hr_eq⟩
  let r_max := sSup Ranks
  have hr_max : ∀ (k : ℕ) (idx : Fin k → Fin m) (a : Fin k → ℝ),
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (fun t : Fin k → ℝ =>
        foldBch bch 0 k (fun i => (t i) • g (idx i))) a).toLinearMap) ≤ r_max :=
    fun k idx a => le_csSup hRanks_bdd ⟨k, idx, a, rfl⟩
  let y₀ : E := foldBch bch 0 k₀ (fun i => (a₀ i) • g (idx₀ i))
  let G : (Fin k₀ → ℝ) → E := fun t => bch (foldBch bch 0 k₀ (fun i => (t i) • g (idx₀ i))) (-y₀)
  have hG_a₀ : G a₀ = 0 := hbch_mul_neg y₀
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) G :=
    hcontDiff_bch.comp ((contDiff_foldBch bch 0 hcontDiff_bch g k₀ idx₀).prodMk contDiff_const)
  have hG_eq : ∀ t : Fin k₀ → ℝ,
      G t = foldBch bch 0 (k₀ + k₀) (fun i => (Fin.append t (fun r => -(a₀ r.rev)) i) •
        g (Fin.append idx₀ (fun r => idx₀ r.rev) i)) := fun t => by
    simp only [G, y₀]; rw [hprodExp_append, ← hprodExp_neg]
  let W : Submodule ℝ E := LinearMap.range (fderiv ℝ G a₀).toLinearMap
  have hW_finrank : Module.finrank ℝ W = r_max := by
    let R_neg : E → E := fun y => bch y (-y₀)
    let R_pos : E → E := fun y => bch y y₀
    have hR_neg_sm : ContDiff ℝ (⊤ : ℕ∞) R_neg := hcontDiff_bch.comp (contDiff_id.prodMk contDiff_const)
    have hR_pos_sm : ContDiff ℝ (⊤ : ℕ∞) R_pos := hcontDiff_bch.comp (contDiff_id.prodMk contDiff_const)
    have hcomp_id : R_pos ∘ R_neg = id := by
      funext y; simp [R_pos, R_neg, hbch_assoc, hbch_neg_mul, hbch_zero_right]
    have hd_comp : (fderiv ℝ R_pos (R_neg y₀)).comp (fderiv ℝ R_neg y₀) = ContinuousLinearMap.id ℝ E := by
      have h1 := (hR_pos_sm.differentiable (by simp) (R_neg y₀)).hasFDerivAt.comp y₀
        (hR_neg_sm.differentiable (by simp) y₀).hasFDerivAt
      rw [hcomp_id] at h1
      exact h1.unique (hasFDerivAt_id y₀)
    have hR_inj : Function.Injective (fderiv ℝ R_neg y₀).toLinearMap := by
      intro u v huv
      have h1 : fderiv ℝ R_pos (R_neg y₀) (fderiv ℝ R_neg y₀ u) = u := by
        simpa using congr_arg (fun f => f u) hd_comp
      have h2 : fderiv ℝ R_pos (R_neg y₀) (fderiv ℝ R_neg y₀ v) = v := by
        simpa using congr_arg (fun f => f v) hd_comp
      calc u = fderiv ℝ R_pos (R_neg y₀) (fderiv ℝ R_neg y₀ u) := h1.symm
        _ = fderiv ℝ R_pos (R_neg y₀) (fderiv ℝ R_neg y₀ v) := congr_arg _ huv
        _ = v := h2
    have hG_fderiv : fderiv ℝ G a₀ = (fderiv ℝ R_neg y₀).comp
        (fderiv ℝ (fun t : Fin k₀ → ℝ => foldBch bch 0 k₀ (fun i => (t i) • g (idx₀ i))) a₀) := by
      have hG_comp : G = R_neg ∘ (fun t : Fin k₀ → ℝ => foldBch bch 0 k₀ (fun i => (t i) • g (idx₀ i))) := rfl
      rw [hG_comp]
      exact ((hR_neg_sm.differentiable (by simp) y₀).hasFDerivAt.comp a₀
        ((contDiff_foldBch bch 0 hcontDiff_bch g k₀ idx₀).differentiable (by simp) a₀).hasFDerivAt).fderiv
    have hW_eq : W = Submodule.map (fderiv ℝ R_neg y₀).toLinearMap
        (LinearMap.range (fderiv ℝ (fun t : Fin k₀ → ℝ =>
          foldBch bch 0 k₀ (fun i => (t i) • g (idx₀ i))) a₀).toLinearMap) := by
      simp only [W, hG_fderiv]; ext v; simp [LinearMap.mem_range, Submodule.mem_map]
    rw [hW_eq, ← (Submodule.equivMapOfInjective (fderiv ℝ R_neg y₀).toLinearMap hR_inj _).finrank_eq, hr_eq]
  have hmax_mem_W : ∀ (K : ℕ) (IDX : Fin K → Fin m) (A₀ : Fin K → ℝ),
      W ≤ LinearMap.range (fderiv ℝ (fun t : Fin K → ℝ =>
        foldBch bch 0 K (fun i => (t i) • g (IDX i))) A₀).toLinearMap →
      LinearMap.range (fderiv ℝ (fun t : Fin K → ℝ =>
        foldBch bch 0 K (fun i => (t i) • g (IDX i))) A₀).toLinearMap = W :=
    fun K IDX A₀ hle => (Submodule.eq_of_le_of_finrank_le hle (by rw [hW_finrank]; exact hr_max K IDX A₀)).symm
  have hA : ∀ j : Fin m, g j ∈ W := fun j =>
    bch_rank_claimA bch g hcontDiff_bch hbch_zero_left hbch_zero_right hbch_mul_neg
      k₀ idx₀ a₀ hprodExp_append hprodExp_neg W rfl hmax_mem_W j
  have hB : ∀ j : Fin m, ∀ w ∈ W, br (g j) w ∈ W := by
    intro j w hw
    rcases hconj_deriv j with ⟨conjLin, hconj_eq, hderiv_conj⟩
    have hconj_W : ∀ u : ℝ, conjLin u w ∈ W := fun u =>
      bch_rank_claimB_conj bch g hcontDiff_bch hbch_assoc hbch_zero_left hbch_zero_right hbch_mul_neg
        k₀ idx₀ a₀ hprodExp_append hprodExp_neg W rfl hmax_mem_W j u (conjLin u) (hconj_eq u) w hw
    exact bch_rank_deriv_mem_W W (fun u => conjLin u w) _ hconj_W (hderiv_conj w)
  have hW_top : W = ⊤ := by
    let S : Submodule ℝ E :=
      { carrier := {Y | ∀ w ∈ W, br Y w ∈ W}
        add_mem' := fun {Y₁ Y₂} h₁ h₂ w hw => by rw [hbr_add_left]; exact add_mem (h₁ w hw) (h₂ w hw)
        zero_mem' := fun w _ => by rw [hbr_zero_left]; exact zero_mem _
        smul_mem' := fun c {Y} hY w hw => by rw [hbr_smul_left]; exact Submodule.smul_mem _ c (hY w hw) }
    have hS_top : S = ⊤ := by
      apply hgen S (fun j => hB j)
      intro Y hY Z hZ w hw
      rw [hbr_jacobi]; exact sub_mem (hY _ (hZ w hw)) (hZ _ (hY w hw))
    apply hgen W hA
    intro Y _ Z hZ
    have hYS : Y ∈ S := by rw [hS_top]; trivial
    exact hYS Z hZ
  exact bch_rank_ift bch g idx₀ a₀ G hG_a₀ hG_smooth hG_eq hW_top

lemma bch_open_horizontal_ball [FiniteDimensional ℝ A] {m : ℕ} (s : ℕ)
    (N : ℕ → Submodule ℝ A)
    (hN_mono : ∀ a b, a ≤ b → N b ≤ N a)
    (hN_mul : ∀ a b, ∀ x ∈ N a, ∀ y ∈ N b, x * y ∈ N (a + b))
    (hN_bot : N (s + 1) = ⊥)
    (L : Submodule ℝ A) (hL_le : L ≤ N 1)
    (hL_br : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (g : Fin m → L)
    (hgen : ∀ S : Submodule ℝ L, (∀ j, g j ∈ S) →
      (∀ x ∈ S, ∀ y ∈ S, (⟨x.1 * y.1 - y.1 * x.1, hL_br x.1 x.2 y.1 y.2⟩ : L) ∈ S) → S = ⊤) :
    ∃ (R₀ : ℝ) (U₀ : Set L), 0 < R₀ ∧ IsOpen U₀ ∧ (0 : L) ∈ U₀ ∧
      ∀ Y ∈ U₀, ∃ (k : ℕ) (idx : Fin k → Fin m) (t : Fin k → ℝ),
        (∑ i : Fin k, |t i|) < R₀ ∧
        nilExp s Y.1 = List.prod (List.ofFn fun i : Fin k => nilExp s ((t i) • (g (idx i)).1)) := by
  have hN1_pow0 : ∀ x ∈ N 1, x ^ (s + 1) = 0 := fun x hx => bchOp_pow_zero hN_mul hN_bot hx
  let bch : L → L → L := bchOp s N hN_mono hN_mul hN_bot L hL_le hL_br
  let br : L → L → L := fun x y => ⟨x.1 * y.1 - y.1 * x.1, hL_br x.1 x.2 y.1 y.2⟩
  have hbch_exp : ∀ x y : L, nilExp s (bch x y).1 = nilExp s x.1 * nilExp s y.1 :=
    bchOp_exp hN_mono hN_mul hN_bot hL_le hL_br
  have hbch_ext : ∀ x y : L, nilExp s x.1 = nilExp s y.1 → x = y := by
    intro x y h
    apply Subtype.ext
    rw [← nilLog_nilExp s x.1 (hN1_pow0 x.1 (hL_le x.2)),
        ← nilLog_nilExp s y.1 (hN1_pow0 y.1 (hL_le y.2)), h]
  have hprodExp_exp : ∀ (k : ℕ) (idx : Fin k → Fin m) (t : Fin k → ℝ),
      nilExp s (foldBch bch 0 k (fun i => (t i) • g (idx i))).1 =
        List.prod (List.ofFn fun i : Fin k => nilExp s ((t i) • (g (idx i)).1)) := by
    intro k
    induction k with
    | zero => intro idx t; simp [foldBch, nilExp_zero]
    | succ k ih =>
      intro idx t
      simp only [foldBch, hbch_exp, ih, List.ofFn_succ', List.prod_concat]
      rfl
  rcases bch_open_horizontal_ball_aux bch br g
      (contDiff_bchOp hN_mono hN_mul hN_bot hL_le hL_br)
      (fun x y z => hbch_ext _ _ (by simp only [hbch_exp, mul_assoc]))
      (fun x => hbch_ext _ _ (by simp only [hbch_exp, ZeroMemClass.coe_zero, nilExp_zero, one_mul]))
      (fun x => hbch_ext _ _ (by simp only [hbch_exp, ZeroMemClass.coe_zero, nilExp_zero, mul_one]))
      (fun x => hbch_ext _ _ (by
        change nilExp s (bch x (-x)).1 = nilExp s 0
        rw [hbch_exp, nilExp_zero]; exact nilExp_mul_neg s x.1 (hN1_pow0 x.1 (hL_le x.2))))
      (fun x => hbch_ext _ _ (by
        change nilExp s (bch (-x) x).1 = nilExp s 0
        rw [hbch_exp, nilExp_zero]; exact nilExp_neg_mul s x.1 (hN1_pow0 x.1 (hL_le x.2))))
      (fun x₁ x₂ y => by apply Subtype.ext; simp only [br, Submodule.coe_add]; noncomm_ring)
      (fun y => by apply Subtype.ext; simp [br])
      (fun c x y => by apply Subtype.ext; simp only [br, SetLike.val_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
      (fun x y z => by apply Subtype.ext; simp only [br, Submodule.coe_sub]; noncomm_ring)
      (fun j => bch_conj_eq_adPow hN_mono hN_mul hN_bot hL_le hL_br (g j))
      hgen with ⟨R₀, U₀, hR₀_pos, hU₀_open, h0_U₀, hreach⟩
  refine ⟨R₀, U₀, hR₀_pos, hU₀_open, h0_U₀, fun Y hY => ?_⟩
  rcases hreach Y hY with ⟨k, idx, t, ht_lt, hY_eq⟩
  exact ⟨k, idx, t, ht_lt, by rw [hY_eq, hprodExp_exp]⟩

end NilpotentGroupOpenBall

/-! ### Section 5C: Algebra bridge, dilation automorphism, master lower bound, and ball openness -/

section BridgeAndLowerBound

noncomputable def polyDim {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) : ℕ :=
  letI : FiniteDimensional ℝ (polyLe α s) := finiteDimensional_polyLe hα s
  Module.finrank ℝ (polyLe α s)

abbrev EndA (D : ℕ) := (Fin D → ℝ) →L[ℝ] (Fin D → ℝ)

noncomputable def polyEquiv {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    polyLe α s ≃ₗ[ℝ] (Fin (polyDim hα s) → ℝ) :=
  letI : FiniteDimensional ℝ (polyLe α s) := finiteDimensional_polyLe hα s
  (Module.finBasis ℝ (polyLe α s)).equivFun

noncomputable def toEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    Module.End ℝ (polyLe α s) →ₗ[ℝ] EndA (polyDim hα s) where
  toFun T := ((polyEquiv hα s).toLinearMap.comp (T.comp (polyEquiv hα s).symm.toLinearMap)).toContinuousLinearMap
  map_add' T₁ T₂ := by ext v i; simp [LinearMap.comp_apply]
  map_smul' c T := by ext v i; simp [LinearMap.comp_apply]

noncomputable def fromEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    EndA (polyDim hα s) →ₗ[ℝ] Module.End ℝ (polyLe α s) where
  toFun a := (polyEquiv hα s).symm.toLinearMap.comp (a.toLinearMap.comp (polyEquiv hα s).toLinearMap)
  map_add' a₁ a₂ := by ext Q; simp [LinearMap.comp_apply]
  map_smul' c a := by ext Q; simp [LinearMap.comp_apply]

lemma fromEndA_toEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (T : Module.End ℝ (polyLe α s)) :
    fromEndA hα s (toEndA hα s T) = T := by
  ext Q; simp [fromEndA, toEndA]

lemma toEndA_fromEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (a : EndA (polyDim hα s)) :
    toEndA hα s (fromEndA hα s a) = a := by
  ext v i; simp [fromEndA, toEndA]

lemma toEndA_one {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    toEndA hα s 1 = 1 := by
  ext v i; simp [toEndA]

lemma toEndA_mul {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (T₁ T₂ : Module.End ℝ (polyLe α s)) :
    toEndA hα s (T₁ * T₂) = toEndA hα s T₁ * toEndA hα s T₂ := by
  ext v i; simp [toEndA, Module.End.mul_apply]

lemma fromEndA_one {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    fromEndA hα s 1 = 1 := by
  ext Q; simp [fromEndA]

lemma fromEndA_mul {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (a b : EndA (polyDim hα s)) :
    fromEndA hα s (a * b) = fromEndA hα s a * fromEndA hα s b := by
  ext Q; simp [fromEndA, Module.End.mul_apply]

lemma fromEndA_mul_apply {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (a b : EndA (polyDim hα s)) (Q : polyLe α s) :
    fromEndA hα s (a * b) Q = fromEndA hα s a (fromEndA hα s b Q) := by
  rw [fromEndA_mul, Module.End.mul_apply]

lemma fromEndA_pow {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (a : EndA (polyDim hα s)) (k : ℕ) :
    fromEndA hα s (a ^ k) = (fromEndA hα s a) ^ k := by
  induction k with
  | zero => simp [fromEndA_one]
  | succ k ih => rw [pow_succ, pow_succ, fromEndA_mul, ih]

lemma fromEndA_nilExp {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (a : EndA (polyDim hα s)) :
    fromEndA hα s (nilExp s a) =
      ∑ k ∈ Finset.range (s + 1), (Nat.factorial k : ℝ)⁻¹ • (fromEndA hα s a) ^ k := by
  simp only [nilExp, map_sum, map_smul, fromEndA_pow]

noncomputable def dropN {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s r : ℕ) :
    Submodule ℝ (EndA (polyDim hα s)) where
  carrier := {a | ∀ d ≤ s, ∀ Q : polyLe α s, Q.1 ∈ polyLe α d →
    ∀ m ∈ ((fromEndA hα s a Q).1).support, wdeg α m + r ≤ d}
  add_mem' {a b} ha hb d hd Q hQ m hm := by
    rw [map_add, LinearMap.add_apply, Submodule.coe_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact ha d hd Q hQ m h
    · exact hb d hd Q hQ m h
  zero_mem' d _ Q _ m hm := by simp at hm
  smul_mem' c {a} ha d hd Q hQ m hm := by
    rw [map_smul, LinearMap.smul_apply, SetLike.val_smul] at hm
    exact ha d hd Q hQ m (MvPolynomial.support_smul hm)

lemma dropN_mono {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (a b : ℕ) (hab : a ≤ b) :
    dropN hα s b ≤ dropN hα s a := by
  intro x hx d hd Q hQ m hm
  have := hx d hd Q hQ m hm
  omega

lemma dropN_mul {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (a b : ℕ) (x : EndA (polyDim hα s)) (hx : x ∈ dropN hα s a)
    (y : EndA (polyDim hα s)) (hy : y ∈ dropN hα s b) :
    x * y ∈ dropN hα s (a + b) := by
  intro d hd Q hQ m hm
  rw [fromEndA_mul, Module.End.mul_apply] at hm
  by_cases hbd : b ≤ d
  · have hyQ : (fromEndA hα s y Q).1 ∈ polyLe α (d - b) := fun m' hm' => by
      have := hy d hd Q hQ m' hm'; omega
    have hxy := hx (d - b) (by omega) (fromEndA hα s y Q) hyQ m hm
    omega
  · have hy0 : fromEndA hα s y Q = 0 := by
      apply Subtype.ext; ext m'
      by_contra hne
      have := hy d hd Q hQ m' (MvPolynomial.mem_support_iff.mpr hne)
      omega
    rw [hy0, map_zero] at hm; simp at hm

lemma dropN_bot {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    dropN hα s (s + 1) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro a ha
  rw [← toEndA_fromEndA hα s a]
  suffices h : fromEndA hα s a = 0 by rw [h, map_zero]
  apply LinearMap.ext; intro Q
  by_contra hne
  have hQ0 : (fromEndA hα s a Q).1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
  have hsupp : ((fromEndA hα s a Q).1).support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0
  rcases hsupp with ⟨m, hm⟩
  have := ha s le_rfl Q Q.2 m hm
  omega

lemma dropN_annihilate {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s r d : ℕ}
    {a : EndA (polyDim hα s)} (ha : a ∈ dropN hα s r)
    (hdr : d < r) (hds : d ≤ s) {Q : polyLe α s} (hQ : Q.1 ∈ polyLe α d) :
    fromEndA hα s a Q = 0 := by
  apply Subtype.ext; ext m
  by_contra hne
  have := ha d hds Q hQ m (MvPolynomial.mem_support_iff.mpr hne)
  omega

lemma polyDeriv_lowers_wdeg_k {n : ℕ} {α : Fin n → ℕ} {k : ℕ}
    {P : Fin n → MvPolynomial (Fin n) ℝ}
    (hP : ∀ i, ∀ m ∈ (P i).support, wdeg α m + k ≤ α i)
    {d : ℕ} {Q : MvPolynomial (Fin n) ℝ} (hQ : Q ∈ polyLe α d) :
    ∀ m ∈ (polyDeriv P Q).support, wdeg α m + k ≤ d := by
  intro m hm
  rw [polyDeriv_apply] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨i, _, hmi⟩
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmi) with ⟨a, ha, b, hb, rfl⟩
  rw [wdeg_add]
  have ha' : a + Finsupp.single i 1 ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    rw [MvPolynomial.coeff_pderiv] at ha
    intro h0; apply ha; rw [h0]; simp
  have hQa := hQ _ ha'
  rw [wdeg_add, wdeg_single, one_mul] at hQa
  have hPb := hP i b hb
  omega

lemma mem_polyLe_X {n : ℕ} {α : Fin n → ℕ} {d : ℕ} {i : Fin n} (hi : α i ≤ d) :
    (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ∈ polyLe α d := by
  intro m hm
  rw [MvPolynomial.support_X (R := ℝ) (n := i), Finset.mem_singleton] at hm
  subst hm; rw [wdeg_single, one_mul]; exact hi

noncomputable def vfToEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    HomogPolySpace α s →ₗ[ℝ] EndA (polyDim hα s) where
  toFun V := toEndA hα s
    { toFun := fun Q => ⟨polyDeriv (vfPoly hα s V) Q.1, fun m hm => by
        have := polyDeriv_lowers_wdeg (fun i m' hm' => vfPoly_wdeg hα s V i hm') Q.2 m hm
        omega⟩
      map_add' := fun Q₁ Q₂ => Subtype.ext (map_add _ _ _)
      map_smul' := fun c Q => Subtype.ext (map_smul _ _ _) }
  map_add' Y Z := by
    rw [← map_add]; congr 1; ext Q
    have hvf : vfPoly hα s (Y + Z) = vfPoly hα s Y + vfPoly hα s Z := by
      funext i; exact vfPoly_add hα s Y Z i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add, hvf,
      polyDeriv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c Y := by
    rw [← map_smul]; congr 1; ext Q
    have hvf : vfPoly hα s (c • Y) = c • vfPoly hα s Y := by
      funext i; exact vfPoly_smul hα s c Y i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, SetLike.val_smul,
      RingHom.id_apply, hvf, polyDeriv_smul_eq]

lemma fromEndA_vfToEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (V : HomogPolySpace α s) (Q : polyLe α s) :
    (fromEndA hα s (vfToEndA hα s V) Q).1 = polyDeriv (vfPoly hα s V) Q.1 := by
  simp only [vfToEndA, LinearMap.coe_mk, AddHom.coe_mk, fromEndA_toEndA]

lemma fromEndA_vfToEndA_pow {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (V : HomogPolySpace α s) (k : ℕ) (Q : polyLe α s) :
    (((fromEndA hα s (vfToEndA hα s V)) ^ k) Q).1 = ((polyDeriv (vfPoly hα s V)) ^ k) Q.1 := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, fromEndA_vfToEndA, ih]

lemma fromEndA_nilExp_vfToEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (V : HomogPolySpace α s) (Q : polyLe α s) :
    (fromEndA hα s (nilExp s (vfToEndA hα s V)) Q).1 = polyExp (vfPoly hα s V) s Q.1 := by
  rw [fromEndA_nilExp, LinearMap.sum_apply, Submodule.coe_sum]
  simp only [polyExp, LinearMap.smul_apply, SetLike.val_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fromEndA_vfToEndA_pow]

lemma vfToEndA_injective {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs : ∀ i, α i ≤ s) :
    Function.Injective (vfToEndA hα s) := by
  intro Y Z hYZ
  apply Subtype.ext; funext x i
  have hQ : (fromEndA hα s (vfToEndA hα s Y) ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩).1 =
      (fromEndA hα s (vfToEndA hα s Z) ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩).1 := by
    rw [hYZ]
  rw [fromEndA_vfToEndA, fromEndA_vfToEndA, polyDeriv_X, polyDeriv_X] at hQ
  rw [eval_vfPoly hα s Y, eval_vfPoly hα s Z, hQ]

lemma vfToEndA_lieBracket {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs : ∀ i, α i ≤ s) (Y Z : HomogPolySpace α s) :
    vfToEndA hα s ⟨lieBracket Y.1 Z.1, homogPolySpace_lieBracket_mem hα hs Y.2 Z.2⟩ =
      vfToEndA hα s Y * vfToEndA hα s Z - vfToEndA hα s Z * vfToEndA hα s Y := by
  rw [← toEndA_fromEndA hα s (vfToEndA hα s Y * vfToEndA hα s Z - vfToEndA hα s Z * vfToEndA hα s Y),
      ← toEndA_fromEndA hα s (vfToEndA hα s _)]
  congr 1; apply LinearMap.ext; intro Q; apply Subtype.ext
  rw [map_sub, fromEndA_mul, fromEndA_mul, LinearMap.sub_apply, Submodule.coe_sub,
      Module.End.mul_apply, Module.End.mul_apply, fromEndA_vfToEndA, fromEndA_vfToEndA,
      fromEndA_vfToEndA, fromEndA_vfToEndA, fromEndA_vfToEndA]
  exact LinearMap.congr_fun (polyDeriv_lieBracket hα hs Y Z) Q.1

lemma vfToEndA_mem_dropN_one {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    (V : HomogPolySpace α s) :
    vfToEndA hα s V ∈ dropN hα s 1 := by
  intro d _ Q hQ m hm
  rw [fromEndA_vfToEndA] at hm
  exact polyDeriv_lowers_wdeg_k (fun i m' hm' => vfPoly_wdeg hα s V i hm') hQ m hm

lemma vfToEndA_mem_dropN_of_homog {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    {k : ℕ} (V : HomogPolySpace α s) (hV : V.1 ∈ HomogVF α k) :
    vfToEndA hα s V ∈ dropN hα s k := by
  intro d _ Q hQ m hm
  rw [fromEndA_vfToEndA] at hm
  exact polyDeriv_lowers_wdeg_k (fun i m' hm' => (vfPoly_wdeg_of_homog hα s V hV i hm').le) hQ m hm

/-! #### Dilation algebra automorphism and conjugation on EndA -/

noncomputable def polyDilAlg {n : ℕ} (α : Fin n → ℕ) (r : ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun i : Fin n => MvPolynomial.C (r ^ α i) * MvPolynomial.X i)

lemma eval_polyDilAlg {n : ℕ} (α : Fin n → ℕ) (r : ℝ) (x : Fin n → ℝ)
    (Q : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (polyDilAlg α r Q) = MvPolynomial.eval (dilation α r x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [polyDilAlg]
  | add Q₁ Q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X Q i ih =>
    rw [map_mul, map_mul, ih]
    simp [polyDilAlg, dilation]

lemma polyDilAlg_monomial {n : ℕ} (α : Fin n → ℕ) (r : ℝ) (m : Fin n →₀ ℕ) (c : ℝ) :
    polyDilAlg α r (MvPolynomial.monomial m c) = MvPolynomial.monomial m (c * r ^ wdeg α m) := by
  apply mvPolynomial_eval_injective; funext x; dsimp only
  rw [eval_polyDilAlg, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  simp only [dilation, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : wdeg α m = ∑ i ∈ m.support, α i * m i := by
    simp only [wdeg, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hsum]; ring

lemma polyDilAlg_mem_polyLe {n : ℕ} (α : Fin n → ℕ) (r : ℝ) {d : ℕ}
    {Q : MvPolynomial (Fin n) ℝ} (hQ : Q ∈ polyLe α d) :
    polyDilAlg α r Q ∈ polyLe α d := by
  intro m hm
  rw [Q.as_sum, map_sum] at hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨m', hm', hmm'⟩
  rw [polyDilAlg_monomial] at hmm'
  have heq : m = m' := by
    have := MvPolynomial.support_monomial_subset hmm'
    exact Finset.mem_singleton.mp this
  subst heq
  exact hQ m hm'

lemma polyDilAlg_comp {n : ℕ} (α : Fin n → ℕ) (r₁ r₂ : ℝ) (Q : MvPolynomial (Fin n) ℝ) :
    polyDilAlg α r₁ (polyDilAlg α r₂ Q) = polyDilAlg α (r₁ * r₂) Q := by
  apply mvPolynomial_eval_injective; funext x; dsimp only
  rw [eval_polyDilAlg, eval_polyDilAlg, eval_polyDilAlg]
  have hd : dilation α r₂ (dilation α r₁ x) = dilation α (r₁ * r₂) x := by
    funext i; simp only [dilation, mul_pow]; ring
  rw [hd]

lemma polyDilAlg_one {n : ℕ} (α : Fin n → ℕ) (Q : MvPolynomial (Fin n) ℝ) :
    polyDilAlg α 1 Q = Q := by
  apply mvPolynomial_eval_injective; funext x; dsimp only
  rw [eval_polyDilAlg]
  have hd : dilation α 1 x = x := by funext i; simp [dilation]
  rw [hd]

noncomputable def dilEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) (r : ℝ) :
    EndA (polyDim hα s) :=
  toEndA hα s
    { toFun := fun Q => ⟨polyDilAlg α r Q.1, polyDilAlg_mem_polyLe α r Q.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }

lemma fromEndA_dilEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) (r : ℝ) (Q : polyLe α s) :
    (fromEndA hα s (dilEndA hα s r) Q).1 = polyDilAlg α r Q.1 := by
  simp only [dilEndA, fromEndA_toEndA, LinearMap.coe_mk, AddHom.coe_mk]

lemma fromEndA_injective {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    Function.Injective (fromEndA hα s) := by
  intro a b hab
  rw [← toEndA_fromEndA hα s a, ← toEndA_fromEndA hα s b, hab]

lemma dilEndA_mul {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) (r₁ r₂ : ℝ) :
    dilEndA hα s r₁ * dilEndA hα s r₂ = dilEndA hα s (r₁ * r₂) := by
  apply fromEndA_injective hα s
  apply LinearMap.ext; intro Q; apply Subtype.ext
  rw [fromEndA_mul_apply, fromEndA_dilEndA, fromEndA_dilEndA, fromEndA_dilEndA, polyDilAlg_comp]

lemma dilEndA_one {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) :
    dilEndA hα s 1 = 1 := by
  apply fromEndA_injective hα s
  apply LinearMap.ext; intro Q; apply Subtype.ext
  rw [fromEndA_dilEndA, fromEndA_one, Module.End.one_apply, polyDilAlg_one]

noncomputable def dilConj {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) (r : ℝ)
    (a : EndA (polyDim hα s)) : EndA (polyDim hα s) :=
  dilEndA hα s r⁻¹ * a * dilEndA hα s r

lemma dilConj_add {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) (r : ℝ)
    (a b : EndA (polyDim hα s)) :
    dilConj hα s r (a + b) = dilConj hα s r a + dilConj hα s r b := by
  simp only [dilConj, mul_add, add_mul]

lemma dilConj_smul {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) (r c : ℝ)
    (a : EndA (polyDim hα s)) :
    dilConj hα s r (c • a) = c • dilConj hα s r a := by
  simp only [dilConj, mul_smul_comm, smul_mul_assoc]

lemma dilConj_sum {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) (r : ℝ)
    {ι : Type*} (t : Finset ι) (f : ι → EndA (polyDim hα s)) :
    dilConj hα s r (∑ i ∈ t, f i) = ∑ i ∈ t, dilConj hα s r (f i) := by
  simp only [dilConj, Finset.mul_sum, Finset.sum_mul]

lemma dilConj_one {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) {r : ℝ} (hr : r ≠ 0) :
    dilConj hα s r 1 = 1 := by
  simp only [dilConj, mul_one, dilEndA_mul, inv_mul_cancel₀ hr, dilEndA_one]

lemma dilConj_mul {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) {r : ℝ} (hr : r ≠ 0)
    (a b : EndA (polyDim hα s)) :
    dilConj hα s r (a * b) = dilConj hα s r a * dilConj hα s r b := by
  have hinv : dilEndA hα s r * dilEndA hα s r⁻¹ = 1 := by
    rw [dilEndA_mul, mul_inv_cancel₀ hr, dilEndA_one]
  calc dilConj hα s r (a * b)
      = dilEndA hα s r⁻¹ * a * 1 * b * dilEndA hα s r := by simp only [dilConj, mul_one, mul_assoc]
    _ = dilEndA hα s r⁻¹ * a * (dilEndA hα s r * dilEndA hα s r⁻¹) * b * dilEndA hα s r := by rw [hinv]
    _ = dilConj hα s r a * dilConj hα s r b := by simp only [dilConj, mul_assoc]

lemma dilConj_pow {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) {r : ℝ} (hr : r ≠ 0)
    (a : EndA (polyDim hα s)) (k : ℕ) :
    dilConj hα s r (a ^ k) = (dilConj hα s r a) ^ k := by
  induction k with
  | zero => simp [dilConj_one hα s hr]
  | succ k ih => rw [pow_succ, pow_succ, dilConj_mul hα s hr, ih]

lemma dilConj_nilExp {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) {r : ℝ} (hr : r ≠ 0)
    (a : EndA (polyDim hα s)) :
    dilConj hα s r (nilExp s a) = nilExp s (dilConj hα s r a) := by
  simp only [nilExp, dilConj_sum, dilConj_smul, dilConj_pow hα s hr]

lemma dilConj_listProd {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ) {r : ℝ} (hr : r ≠ 0)
    (L : List (EndA (polyDim hα s))) :
    dilConj hα s r L.prod = (L.map (dilConj hα s r)).prod := by
  induction L with
  | nil => simp [dilConj_one hα s hr]
  | cons a L ih => simp [List.prod_cons, dilConj_mul hα s hr, ih]

lemma dilConj_vfToEndA_of_homog {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (s : ℕ)
    {k : ℕ} (V : HomogPolySpace α s) (hV : V.1 ∈ HomogVF α k) {r : ℝ} (hr : 0 < r) :
    dilConj hα s r (vfToEndA hα s V) = r ^ k • vfToEndA hα s V := by
  apply fromEndA_injective hα s
  apply LinearMap.ext; intro Q; apply Subtype.ext
  apply mvPolynomial_eval_injective; funext x; dsimp only
  rw [dilConj, fromEndA_mul_apply, fromEndA_mul_apply, map_smul, LinearMap.smul_apply,
      SetLike.val_smul, fromEndA_dilEndA, fromEndA_vfToEndA, fromEndA_dilEndA, fromEndA_vfToEndA,
      MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_polyDilAlg]
  have hVeval : ∀ y, (fun i => MvPolynomial.eval y (vfPoly hα s V i)) = V.1 y := fun y => by
    funext i; exact (eval_vfPoly hα s V y i).symm
  rw [eval_polyDeriv_eq_fderiv, eval_polyDeriv_eq_fderiv, hVeval, hVeval]
  have hcomp_fun : (fun y => MvPolynomial.eval y (polyDilAlg α r Q.1)) =
      (fun y => MvPolynomial.eval y Q.1) ∘ dilation α r := by
    funext y; exact eval_polyDilAlg α r y Q.1
  rw [hcomp_fun]
  have hQdiff : Differentiable ℝ (fun y => MvPolynomial.eval y Q.1) :=
    (contDiff_eval_mvPolynomial Q.1).differentiable (by simp)
  have hdil_fderiv : HasFDerivAt (dilation α r) (dilationCLM α r) (dilation α r⁻¹ x) := by
    have heq : dilation α r = dilationCLM α r := funext fun z => (dilationCLM_apply α r z).symm
    rw [heq]; exact (dilationCLM α r).hasFDerivAt
  have hchain := (hQdiff (dilation α r (dilation α r⁻¹ x))).hasFDerivAt.comp (dilation α r⁻¹ x) hdil_fderiv
  rw [hchain.fderiv, ContinuousLinearMap.comp_apply, dilationCLM_apply, dilation_inv α hr.ne' x]
  have hhom : dilation α r (V.1 (dilation α r⁻¹ x)) = r ^ k • V.1 x := by
    funext i
    simp only [dilation, Pi.smul_apply, smul_eq_mul]
    have h1 := hV.2 r hr (dilation α r⁻¹ x) i
    rw [dilation_inv α hr.ne' x] at h1
    exact h1
  rw [hhom, map_smul, smul_eq_mul]

/-! #### Flow operator and horizontal curve bridge -/

noncomputable def flowOp {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s : ℕ} (hs : ∀ i, α i ≤ s)
    (M : EndA (polyDim hα s)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => MvPolynomial.eval x (fromEndA hα s M ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩).1

noncomputable def flowA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s : ℕ} (hs : ∀ i, α i ≤ s)
    (a : EndA (polyDim hα s)) (x : Fin n → ℝ) : Fin n → ℝ :=
  flowOp hα hs (nilExp s a) x

lemma flowOp_one {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s : ℕ} (hs : ∀ i, α i ≤ s)
    (x : Fin n → ℝ) :
    flowOp hα hs 1 x = x := by
  funext i; simp [flowOp, fromEndA_one]

lemma flowA_zero {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s : ℕ} (hs : ∀ i, α i ≤ s)
    (x : Fin n → ℝ) :
    flowA hα hs 0 x = x := by
  simp [flowA, nilExp_zero, flowOp_one]

lemma flowA_vfToEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s : ℕ} (hs : ∀ i, α i ≤ s)
    (V : HomogPolySpace α s) (x : Fin n → ℝ) :
    flowA hα hs (vfToEndA hα s V) x = flowPoly (vfPoly hα s V) s x := by
  funext i
  simp only [flowA, flowOp, flowPoly, fromEndA_nilExp_vfToEndA]

lemma flowOp_mul_of_vfToEndA {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s : ℕ} (hs : ∀ i, α i ≤ s)
    (V : HomogPolySpace α s) (M : EndA (polyDim hα s)) (x : Fin n → ℝ) :
    flowOp hα hs (nilExp s (vfToEndA hα s V) * M) x =
      flowOp hα hs M (flowA hα hs (vfToEndA hα s V) x) := by
  funext i
  simp only [flowOp, fromEndA_mul, Module.End.mul_apply, fromEndA_nilExp_vfToEndA, flowA_vfToEndA]
  exact eval_polyExp_eq_eval_flowPoly hs (fun j m hm => vfPoly_wdeg hα s V j hm) x _
    (fromEndA hα s M ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩).2

lemma isSubunitCurve_flowA_single {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1)
    (x : Fin n → ℝ) (j : Fin m) (c : ℝ) :
    let Vj : HomogPolySpace α s := ⟨X j, Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 j))⟩
    IsSubunitCurve X x (flowA hα hs (c • vfToEndA hα s Vj) x) |c| := by
  intro Vj
  have hP : ∀ i, ∀ m ∈ (vfPoly hα s Vj i).support, wdeg α m + 1 ≤ α i :=
    fun i m hm => vfPoly_wdeg hα s Vj i hm
  have hflow_eq : ∀ τ : ℝ, flowA hα hs (τ • vfToEndA hα s Vj) x = flowPoly (τ • vfPoly hα s Vj) s x := by
    intro τ
    rw [← map_smul, flowA_vfToEndA]
    congr 1; funext i; exact vfPoly_smul hα s τ Vj i
  have hflow0 : flowPoly ((0 : ℝ) • vfPoly hα s Vj) s x = x := by
    rw [← hflow_eq 0, zero_smul, flowA_zero]
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · -- c < 0: run backwards along -X j on [0, -c]
    have hT : |c| = -c := abs_of_neg hc
    rw [hT]
    let γ : ℝ → (Fin n → ℝ) := fun τ => flowPoly ((-τ) • vfPoly hα s Vj) s x
    refine ⟨by linarith, γ, 1, ![0, -c], ?_, ?_, rfl, rfl, fun p => ?_⟩
    · dsimp only [γ]; rw [neg_zero]; exact hflow0
    · simp only [γ, neg_neg, hflow_eq]
    · have hp0 : p = 0 := Subsingleton.elim p 0
      subst hp0
      refine ⟨by simp; linarith, fun τ _ => ?_⟩
      refine ⟨Pi.single j (-1), ?_, ?_⟩
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · have hderiv := (hasDerivAt_flowPoly hs hP x (-τ)).scomp τ (hasDerivAt_neg τ)
        have hcomp : (fun u => flowPoly (u • vfPoly hα s Vj) s x) ∘ Neg.neg = γ := rfl
        rw [hcomp] at hderiv
        refine hderiv.hasDerivWithinAt.congr_deriv ?_
        rw [Finset.sum_eq_single j]
        · funext i
          simp only [Pi.single_eq_same, neg_smul, one_smul, Pi.neg_apply, ← eval_vfPoly hα s Vj]
          rw [← neg_smul]
        · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
        · intro h; exact absurd (Finset.mem_univ j) h
  · simp [flowA_zero, isSubunitCurve_refl]
  · -- c > 0: run forwards along X j on [0, c]
    have hT : |c| = c := abs_of_pos hc
    rw [hT]
    let γ : ℝ → (Fin n → ℝ) := fun τ => flowPoly (τ • vfPoly hα s Vj) s x
    refine ⟨hc.le, γ, 1, ![0, c], ?_, ?_, rfl, rfl, fun p => ?_⟩
    · exact hflow0
    · simp only [γ, hflow_eq]
    · have hp0 : p = 0 := Subsingleton.elim p 0
      subst hp0
      refine ⟨by simp; linarith, fun τ _ => ?_⟩
      refine ⟨Pi.single j 1, ?_, ?_⟩
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · have hderiv := hasDerivAt_flowPoly hs hP x τ
        refine hderiv.hasDerivWithinAt.congr_deriv ?_
        rw [Finset.sum_eq_single j]
        · funext i
          simp only [Pi.single_eq_same, one_smul, ← eval_vfPoly hα s Vj]
          rfl
        · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
        · intro h; exact absurd (Finset.mem_univ j) h

lemma isSubunitCurve_listProd {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1)
    (k : ℕ) (idx : Fin k → Fin m) (t : Fin k → ℝ) (x : Fin n → ℝ) :
    IsSubunitCurve X x
      (flowOp hα hs (List.prod (List.ofFn fun i : Fin k =>
        nilExp s ((t i) • vfToEndA hα s ⟨X (idx i), Submodule.mem_iSup_of_mem 1
          (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 (idx i)))⟩))) x)
      (∑ i : Fin k, |t i|) := by
  induction k generalizing x with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, flowOp_one, Finset.univ_eq_empty, Finset.sum_empty]
    exact isSubunitCurve_refl X x
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    let V0 : HomogPolySpace α s := ⟨X (idx 0), Submodule.mem_iSup_of_mem 1
      (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 (idx 0)))⟩
    have hsm : (t 0) • vfToEndA hα s V0 = vfToEndA hα s ((t 0) • V0) := (map_smul _ _ _).symm
    change IsSubunitCurve X x (flowOp hα hs (nilExp s ((t 0) • vfToEndA hα s V0) * _) x) _
    rw [hsm, flowOp_mul_of_vfToEndA, ← hsm]
    exact isSubunitCurve_trans
      (isSubunitCurve_flowA_single hα hs1 hs hX1 x (idx 0) (t 0))
      (ih (fun i => idx i.succ) (fun i => t i.succ) _)

/-! #### Lie algebra subalgebra inside EndA and Master Lower Bound -/

noncomputable def lieAlgEndA {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    Submodule ℝ (EndA (polyDim hα s)) :=
  LinearMap.range ((vfToEndA hα s).comp (Submodule.inclusion (lieAlg_le_homogPolySpace hα hs1 hs hX1)))

lemma lieAlgEndA_le_dropN_one {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    lieAlgEndA hα hs1 hs hX1 ≤ dropN hα s 1 := by
  rintro a ⟨V, rfl⟩
  exact vfToEndA_mem_dropN_one hα s _

lemma lieAlgEndA_lieBracket {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    ∀ a ∈ lieAlgEndA hα hs1 hs hX1, ∀ b ∈ lieAlgEndA hα hs1 hs hX1,
      a * b - b * a ∈ lieAlgEndA hα hs1 hs hX1 := by
  rintro _ ⟨Y, rfl⟩ _ ⟨Z, rfl⟩
  have hbr : lieBracket Y.1 Z.1 ∈ lieAlg X := by
    apply Submodule.mem_sInf.mpr
    intro S hS
    exact hS.2 Y.1 (Submodule.mem_sInf.mp Y.2 S hS) Z.1 (Submodule.mem_sInf.mp Z.2 S hS)
  refine ⟨⟨lieBracket Y.1 Z.1, hbr⟩, ?_⟩
  exact vfToEndA_lieBracket hα hs ⟨Y.1, lieAlg_le_homogPolySpace hα hs1 hs hX1 Y.2⟩
    ⟨Z.1, lieAlg_le_homogPolySpace hα hs1 hs hX1 Z.2⟩

noncomputable def lieAlgEquivEndA {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    lieAlg X ≃ₗ[ℝ] lieAlgEndA hα hs1 hs hX1 :=
  LinearEquiv.ofInjective
    ((vfToEndA hα s).comp (Submodule.inclusion (lieAlg_le_homogPolySpace hα hs1 hs hX1)))
    ((vfToEndA_injective hα hs).comp (Submodule.inclusion_injective _))

lemma lieAlgEquivEndA_val {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1)
    (V : lieAlg X) :
    (lieAlgEquivEndA hα hs1 hs hX1 V).1 =
      vfToEndA hα s ⟨V.1, lieAlg_le_homogPolySpace hα hs1 hs hX1 V.2⟩ := rfl

lemma lieAlgEndA_gen {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    let L := lieAlgEndA hα hs1 hs hX1
    let g : Fin m → L := fun j => lieAlgEquivEndA hα hs1 hs hX1
      ⟨X j, Submodule.mem_sInf.mpr fun _S hS => hS.1 j⟩
    ∀ S : Submodule ℝ L, (∀ j, g j ∈ S) →
      (∀ x ∈ S, ∀ y ∈ S, (⟨x.1 * y.1 - y.1 * x.1,
        lieAlgEndA_lieBracket hα hs1 hs hX1 x.1 x.2 y.1 y.2⟩ : L) ∈ S) → S = ⊤ := by
  intro L g S hSg hSbr
  let e := lieAlgEquivEndA hα hs1 hs hX1
  let S_vf : Submodule ℝ ((Fin n → ℝ) → (Fin n → ℝ)) :=
    Submodule.map ((lieAlg X).subtype.comp e.symm.toLinearMap) S
  have hle : lieAlg X ≤ S_vf := by
    apply sInf_le
    refine ⟨fun j => ?_, ?_⟩
    · refine ⟨g j, hSg j, ?_⟩
      change (e.symm (e ⟨X j, _⟩)).1 = X j
      rw [LinearEquiv.symm_apply_apply]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      refine ⟨⟨a.1 * b.1 - b.1 * a.1, lieAlgEndA_lieBracket hα hs1 hs hX1 a.1 a.2 b.1 b.2⟩,
        hSbr a ha b hb, ?_⟩
      have hbr_mem : lieBracket (e.symm a).1 (e.symm b).1 ∈ lieAlg X :=
        Submodule.mem_sInf.mpr fun T hT =>
          hT.2 _ (Submodule.mem_sInf.mp (e.symm a).2 T hT) _ (Submodule.mem_sInf.mp (e.symm b).2 T hT)
      have heq : e ⟨lieBracket (e.symm a).1 (e.symm b).1, hbr_mem⟩ =
          ⟨a.1 * b.1 - b.1 * a.1, lieAlgEndA_lieBracket hα hs1 hs hX1 a.1 a.2 b.1 b.2⟩ := by
        apply Subtype.ext
        change (e ⟨lieBracket (e.symm a).1 (e.symm b).1, hbr_mem⟩).1 = a.1 * b.1 - b.1 * a.1
        have ha' : vfToEndA hα s ⟨(e.symm a).1, lieAlg_le_homogPolySpace hα hs1 hs hX1 (e.symm a).2⟩ = a.1 :=
          (lieAlgEquivEndA_val hα hs1 hs hX1 (e.symm a)).symm.trans (congr_arg Subtype.val (e.apply_symm_apply a))
        have hb' : vfToEndA hα s ⟨(e.symm b).1, lieAlg_le_homogPolySpace hα hs1 hs hX1 (e.symm b).2⟩ = b.1 :=
          (lieAlgEquivEndA_val hα hs1 hs hX1 (e.symm b)).symm.trans (congr_arg Subtype.val (e.apply_symm_apply b))
        rw [lieAlgEquivEndA_val, ← ha', ← hb']
        exact vfToEndA_lieBracket hα hs ⟨(e.symm a).1, lieAlg_le_homogPolySpace hα hs1 hs hX1 (e.symm a).2⟩
          ⟨(e.symm b).1, lieAlg_le_homogPolySpace hα hs1 hs hX1 (e.symm b).2⟩
      change (e.symm _).1 = lieBracket (e.symm a).1 (e.symm b).1
      rw [← heq, LinearEquiv.symm_apply_apply]
  rw [Submodule.eq_top_iff']
  intro a
  have hmem : (e.symm a).1 ∈ S_vf := hle (e.symm a).2
  rcases hmem with ⟨b, hb, hba⟩
  have heq : b = a := by
    apply e.symm.injective; apply Subtype.ext; exact hba
  rwa [← heq]

lemma lieAlg_open_horizontal_ball {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1) :
    let L := lieAlgEndA hα hs1 hs hX1
    ∃ (R₀ : ℝ) (U₀ : Set L), 0 < R₀ ∧ IsOpen U₀ ∧ (0 : L) ∈ U₀ ∧
      ∀ Y ∈ U₀, ∀ (r : ℝ), 0 < r → ∀ x : Fin n → ℝ,
        flowA hα hs (dilConj hα s (r / R₀) Y.1) x ∈ ccBall X x r := by
  intro L
  let g : Fin m → L := fun j => lieAlgEquivEndA hα hs1 hs hX1
    ⟨X j, Submodule.mem_sInf.mpr fun _S hS => hS.1 j⟩
  rcases bch_open_horizontal_ball s (dropN hα s)
    (dropN_mono hα s) (dropN_mul hα s) (dropN_bot hα s)
    L (lieAlgEndA_le_dropN_one hα hs1 hs hX1) (lieAlgEndA_lieBracket hα hs1 hs hX1)
    g (lieAlgEndA_gen hα hs1 hs hX1) with ⟨R₀, U₀, hR₀_pos, hU₀_open, h0_U₀, hreach⟩
  refine ⟨R₀, U₀, hR₀_pos, hU₀_open, h0_U₀, fun Y hY r hr x => ?_⟩
  rcases hreach Y hY with ⟨k, idx, t, ht_lt, hY_prod⟩
  let ρ : ℝ := r / R₀
  have hρ_pos : 0 < ρ := div_pos hr hR₀_pos
  have hdil_eq : nilExp s (dilConj hα s ρ Y.1) =
      List.prod (List.ofFn fun i : Fin k =>
        nilExp s ((ρ * t i) • vfToEndA hα s ⟨X (idx i), Submodule.mem_iSup_of_mem 1
          (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 (idx i)))⟩)) := by
    rw [← dilConj_nilExp hα s hρ_pos.ne' Y.1, hY_prod, dilConj_listProd hα s hρ_pos.ne', List.map_ofFn]
    congr 1; congr 1; funext i
    simp only [Function.comp_apply, dilConj_nilExp hα s hρ_pos.ne', dilConj_smul]
    have hg_val : (g (idx i)).1 = vfToEndA hα s
        ⟨X (idx i), Submodule.mem_iSup_of_mem 1
          (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 (idx i)))⟩ :=
      lieAlgEquivEndA_val hα hs1 hs hX1 _
    have hg_hom : dilConj hα s ρ (g (idx i)).1 = ρ • vfToEndA hα s
        ⟨X (idx i), Submodule.mem_iSup_of_mem 1
          (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 (idx i)))⟩ := by
      rw [hg_val]
      have h1 := dilConj_vfToEndA_of_homog hα s
        ⟨X (idx i), Submodule.mem_iSup_of_mem 1
          (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 (idx i)))⟩
        (hX1 (idx i)) hρ_pos
      simpa only [pow_one] using h1
    rw [hg_hom, smul_smul, mul_comm]
  have hcurve := isSubunitCurve_listProd hα hs1 hs hX1 k idx (fun i => ρ * t i) x
  rw [← hdil_eq] at hcurve
  rw [mem_ccBall_iff hr]
  refine ⟨∑ i : Fin k, |ρ * t i|, ?_, isSubunitCurve_symm hcurve⟩
  have hsum : ∑ i : Fin k, |ρ * t i| = ρ * ∑ i : Fin k, |t i| := by
    simp_rw [abs_mul, abs_of_pos hρ_pos, ← Finset.mul_sum]
  rw [hsum]
  calc ρ * ∑ i : Fin k, |t i| < ρ * R₀ := mul_lt_mul_of_pos_left ht_lt hρ_pos
    _ = r := div_mul_cancel₀ r hR₀_pos.ne'

lemma det_clm_continuous {n : ℕ} :
    Continuous (fun T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => T.det) := by
  have hmat : ∀ T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ),
      T.det = Matrix.det (Matrix.of fun i j : Fin n => T (Pi.single j 1) i) := fun T => by
    change LinearMap.det T.toLinearMap = _
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
    congr 1
  simp_rw [hmat, Matrix.det_apply]
  exact continuous_finsetSum _ fun σ _ =>
    (continuous_finsetProd _ fun i _ =>
      (continuous_apply (σ i)).comp (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single i 1)).continuous).const_smul _

lemma local_diffeo_nhds_and_box_volume {n : ℕ}
    (Ψ : (Fin n → ℝ) → (Fin n → ℝ))
    (hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hdet0 : (fderiv ℝ Ψ 0).det ≠ 0)
    (R₀ ε : ℝ) (hR₀_pos : 0 < R₀) (hε_pos : 0 < ε)
    (d : Fin n → ℕ) (hd : ∀ j, 1 ≤ d j)
    (S : ℝ → Set (Fin n → ℝ))
    (hbox_sub : ∀ r > 0, ∀ v : Fin n → ℝ,
      (∀ j : Fin n, |v j| ≤ ε * (r / R₀) ^ (d j)) → Ψ v ∈ S r) :
    (∀ r > 0, S r ∈ nhds (Ψ 0)) ∧
    ∃ (c₁ r₁ : ℝ), 0 < c₁ ∧ 0 < r₁ ∧
      ∀ r ∈ Set.Ioc 0 r₁,
        ENNReal.ofReal (c₁ * r ^ (∑ j : Fin n, d j)) ≤ MeasureTheory.volume (S r) := by
  have hunit : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ Ψ 0).toLinearMap).det := by
    rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr hdet0
  let f0_equiv : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofIsUnitDet hunit).toContinuousLinearEquiv
  have hf0_coe : (f0_equiv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ Ψ 0 := by
    ext v i; rfl
  have hΨ_strict : HasStrictFDerivAt Ψ (f0_equiv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 := by
    rw [hf0_coe]
    exact (hΨ_smooth.contDiffAt (x := 0)).hasStrictFDerivAt (by simp)
  let φ := hΨ_strict.toOpenPartialHomeomorph Ψ
  constructor
  · intro r hr
    let ρ : ℝ := r / R₀
    have hρ_pos : 0 < ρ := div_pos hr hR₀_pos
    let OpenBox : Set (Fin n → ℝ) :=
      Set.pi Set.univ fun j => Set.Ioo (-(ε * ρ ^ (d j))) (ε * ρ ^ (d j))
    have hOB_open : IsOpen OpenBox := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    have h0_OB : (0 : Fin n → ℝ) ∈ OpenBox := fun j _ => by
      have hpos : 0 < ε * ρ ^ (d j) := mul_pos hε_pos (pow_pos hρ_pos (d j))
      simp only [Set.mem_Ioo, Pi.zero_apply]
      exact ⟨by linarith, hpos⟩
    have hS_open : IsOpen (φ.source ∩ OpenBox) := φ.open_source.inter hOB_open
    have h0_S : (0 : Fin n → ℝ) ∈ φ.source ∩ OpenBox :=
      ⟨hΨ_strict.mem_toOpenPartialHomeomorph_source, h0_OB⟩
    have himg_open : IsOpen (φ '' (φ.source ∩ OpenBox)) :=
      φ.isOpen_image_of_subset_source hS_open Set.inter_subset_left
    have hx₀_img : Ψ 0 ∈ φ '' (φ.source ∩ OpenBox) := ⟨0, h0_S, rfl⟩
    have himg_sub : φ '' (φ.source ∩ OpenBox) ⊆ S r := by
      rintro y ⟨v, ⟨_, hvB⟩, rfl⟩
      apply hbox_sub r hr v
      intro j
      have hj := hvB j (Set.mem_univ j)
      exact abs_le.mpr ⟨hj.1.le, hj.2.le⟩
    exact Filter.mem_of_superset (himg_open.mem_nhds hx₀_img) himg_sub
  · let c₀ : ℝ := |(fderiv ℝ Ψ 0).det| / 2
    have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hdet0)
    have hdet_cont : Continuous (fun v : Fin n → ℝ => |(fderiv ℝ Ψ v).det|) :=
      (det_clm_continuous.comp (hΨ_smooth.continuous_fderiv (by simp))).abs
    have hgood_open : IsOpen (φ.source ∩ {v | c₀ < |(fderiv ℝ Ψ v).det|}) :=
      φ.open_source.inter (isOpen_lt continuous_const hdet_cont)
    have h0_good : (0 : Fin n → ℝ) ∈ φ.source ∩ {v | c₀ < |(fderiv ℝ Ψ v).det|} :=
      ⟨hΨ_strict.mem_toOpenPartialHomeomorph_source, by dsimp [c₀]; linarith [abs_pos.mpr hdet0]⟩
    rcases Metric.isOpen_iff.mp hgood_open 0 h0_good with ⟨δ', hδ'_pos, hδ'_sub⟩
    let δ : ℝ := δ' / 2
    have hδ_pos : 0 < δ := half_pos hδ'_pos
    let r₁ : ℝ := R₀ * min 1 (δ / ε)
    have hr₁_pos : 0 < r₁ := mul_pos hR₀_pos (lt_min zero_lt_one (div_pos hδ_pos hε_pos))
    let c₁ : ℝ := c₀ * (2 * ε) ^ n / R₀ ^ (∑ j : Fin n, d j)
    have hc₁_pos : 0 < c₁ := div_pos (mul_pos hc₀_pos (pow_pos (by linarith) n)) (pow_pos hR₀_pos _)
    refine ⟨c₁, r₁, hc₁_pos, hr₁_pos, fun r hr => ?_⟩
    have hr_pos : 0 < r := hr.1
    let ρ : ℝ := r / R₀
    have hρ_pos : 0 < ρ := div_pos hr_pos hR₀_pos
    have hρ_le1 : ρ ≤ 1 := by
      have h := le_trans hr.2 (mul_le_mul_of_nonneg_left (min_le_left 1 (δ / ε)) hR₀_pos.le)
      exact (div_le_iff₀ hR₀_pos).mpr (by linarith)
    have hρ_le_δε : ρ ≤ δ / ε := by
      have h := le_trans hr.2 (mul_le_mul_of_nonneg_left (min_le_right 1 (δ / ε)) hR₀_pos.le)
      exact (div_le_iff₀ hR₀_pos).mpr (by linarith)
    let Box : Set (Fin n → ℝ) :=
      Set.pi Set.univ fun j => Set.Icc (-(ε * ρ ^ (d j))) (ε * ρ ^ (d j))
    have hBox_meas : MeasurableSet Box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hBox_sub_good : Box ⊆ φ.source ∩ {v | c₀ < |(fderiv ℝ Ψ v).det|} := by
      intro v hv
      apply hδ'_sub
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ'_pos]
      intro j
      rw [Real.norm_eq_abs]
      have hvj : |v j| ≤ ε * ρ ^ (d j) := abs_le.mpr (hv j (Set.mem_univ j))
      have hpow_le : ρ ^ (d j) ≤ ρ := by
        have h1 : d j = (d j - 1) + 1 := (Nat.sub_add_cancel (hd j)).symm
        rw [h1, pow_succ]
        exact mul_le_of_le_one_left hρ_pos.le (pow_le_one₀ hρ_pos.le hρ_le1)
      have h2 : ε * ρ ^ (d j) ≤ δ := by
        calc ε * ρ ^ (d j) ≤ ε * ρ := mul_le_mul_of_nonneg_left hpow_le hε_pos.le
          _ ≤ ε * (δ / ε) := mul_le_mul_of_nonneg_left hρ_le_δε hε_pos.le
          _ = δ := mul_div_cancel₀ δ hε_pos.ne'
      have h3 : δ < δ' := by dsimp [δ]; linarith
      linarith
    have hBox_img_sub : Ψ '' Box ⊆ S r := by
      rintro y ⟨v, hv, rfl⟩
      exact hbox_sub r hr_pos v fun j => abs_le.mpr (hv j (Set.mem_univ j))
    have hBox_inj : Set.InjOn Ψ Box :=
      φ.injOn.mono (Set.Subset.trans hBox_sub_good Set.inter_subset_left)
    have hBox_fderiv : ∀ v ∈ Box, HasFDerivWithinAt Ψ (fderiv ℝ Ψ v) Box v := fun v _ =>
      (hΨ_smooth.differentiable (by simp) v).hasFDerivAt.hasFDerivWithinAt
    have hvol_img : MeasureTheory.volume (Ψ '' Box) =
        ∫⁻ v in Box, ENNReal.ofReal |(fderiv ℝ Ψ v).det| ∂MeasureTheory.volume := by
      have h1 := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
        MeasureTheory.volume hBox_meas hBox_fderiv hBox_inj (fun _ => 1)
      simpa using h1
    have hvol_Box : MeasureTheory.volume Box =
        ENNReal.ofReal ((2 * ε) ^ n * ρ ^ (∑ j : Fin n, d j)) := by
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
      simp_rw [Real.volume_Icc]
      have hnonneg : ∀ j : Fin n, 0 ≤ ε * ρ ^ (d j) - -(ε * ρ ^ (d j)) := fun j => by
        have := mul_pos hε_pos (pow_pos hρ_pos (d j)); linarith
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => hnonneg j)]
      congr 1
      have hterm : ∀ j : Fin n, ε * ρ ^ (d j) - -(ε * ρ ^ (d j)) = (2 * ε) * ρ ^ (d j) := fun j => by ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum]
    have hlow : ENNReal.ofReal c₀ * MeasureTheory.volume Box ≤ MeasureTheory.volume (Ψ '' Box) := by
      rw [hvol_img]
      calc ENNReal.ofReal c₀ * MeasureTheory.volume Box
          = ∫⁻ _v in Box, ENNReal.ofReal c₀ ∂MeasureTheory.volume := by simp
        _ ≤ ∫⁻ v in Box, ENNReal.ofReal |(fderiv ℝ Ψ v).det| ∂MeasureTheory.volume := by
            apply MeasureTheory.setLIntegral_mono' hBox_meas
            intro v hv
            exact ENNReal.ofReal_le_ofReal (hBox_sub_good hv).2.le
    calc ENNReal.ofReal (c₁ * r ^ (∑ j : Fin n, d j))
        = ENNReal.ofReal c₀ * MeasureTheory.volume Box := by
          rw [hvol_Box, ← ENNReal.ofReal_mul hc₀_pos.le]
          congr 1
          simp only [c₁, ρ, div_pow]; ring
      _ ≤ MeasureTheory.volume (Ψ '' Box) := hlow
      _ ≤ MeasureTheory.volume (S r) := MeasureTheory.measure_mono hBox_img_sub

lemma exists_ball_sum_mem_open {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U₀ : Set E} (hU₀_open : IsOpen U₀) (h0_U₀ : (0 : E) ∈ U₀) (Y : Fin n → E) :
    ∃ ε > 0, ∀ u : Fin n → ℝ, (∀ j, |u j| ≤ ε) → (∑ j : Fin n, (u j) • Y j) ∈ U₀ := by
  have hlin_cont : Continuous (fun u : Fin n → ℝ => ∑ j : Fin n, (u j) • Y j) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  have hpre_open : IsOpen ((fun u : Fin n → ℝ => ∑ j : Fin n, (u j) • Y j) ⁻¹' U₀) :=
    hU₀_open.preimage hlin_cont
  have h0_pre : (0 : Fin n → ℝ) ∈ (fun u : Fin n → ℝ => ∑ j : Fin n, (u j) • Y j) ⁻¹' U₀ := by
    simpa using h0_U₀
  rcases Metric.isOpen_iff.mp hpre_open 0 h0_pre with ⟨ε', hε'_pos, hε'_sub⟩
  refine ⟨ε' / 2, half_pos hε'_pos, fun u hu => ?_⟩
  apply hε'_sub
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε'_pos]
  intro j
  rw [Real.norm_eq_abs]
  linarith [hu j]

lemma contDiff_flowPoly_fst {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : ℕ) (P : E →ₗ[ℝ] (Fin n → MvPolynomial (Fin n) ℝ)) (x₀ : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : E => flowPoly (P v) s x₀) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E => (v, x₀)) := contDiff_id.prodMk contDiff_const
  have h2 := (contDiff_flowPoly_pair s P).comp h1
  have heq : ((fun p : E × (Fin n → ℝ) => flowPoly (P p.1) s p.2) ∘ fun v : E => (v, x₀)) =
      fun v : E => flowPoly (P v) s x₀ := funext fun _ => rfl
  rwa [heq] at h2

lemma fderiv_flowPoly_lin_zero {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs : ∀ i, α i ≤ s)
    (Y_H : Fin n → HomogPolySpace α s) (x₀ : Fin n → ℝ) :
    let P_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → MvPolynomial (Fin n) ℝ) :=
      { toFun := fun v i => ∑ j : Fin n, (v j) • vfPoly hα s (Y_H j) i
        map_add' := fun v w => by funext i; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v => by funext i; simp [mul_smul, Finset.smul_sum] }
    ∀ j : Fin n, fderiv ℝ (fun v => flowPoly (P_lin v) s x₀) 0 (Pi.single j 1) = (Y_H j).1 x₀ := by
  intro P_lin j
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun v => flowPoly (P_lin v) s x₀
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_flowPoly_fst s P_lin x₀
  have hP0 : ∀ i, P_lin 0 i = 0 := fun i => by simp [P_lin]
  have hflow0 : flowPoly ((0 : ℝ) • vfPoly hα s (Y_H j)) s x₀ = x₀ := by
    have hsm : (0 : ℝ) • vfPoly hα s (Y_H j) = vfPoly hα s (0 : HomogPolySpace α s) := by
      funext i; rw [Pi.smul_apply, zero_smul, vfPoly_zero]
    rw [hsm, ← flowA_vfToEndA hα hs, map_zero, flowA_zero]
  have hpath : (fun τ : ℝ => Ψ (τ • Pi.single j 1)) = fun τ => flowPoly (τ • vfPoly hα s (Y_H j)) s x₀ := by
    funext τ
    have hP_eq : P_lin (τ • Pi.single j 1) = τ • vfPoly hα s (Y_H j) := by
      funext i
      simp only [P_lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [Pi.single_eq_of_ne hbj]
      · intro h; exact absurd (Finset.mem_univ j) h
    change flowPoly (P_lin (τ • Pi.single j 1)) s x₀ = _
    rw [hP_eq]
  have hd1 : HasDerivAt (fun τ : ℝ => Ψ (τ • Pi.single j 1)) (fderiv ℝ Ψ 0 (Pi.single j 1)) 0 := by
    have hlin : HasDerivAt (fun τ : ℝ => τ • (Pi.single j (1 : ℝ) : Fin n → ℝ)) (Pi.single j 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin n → ℝ)
    have h0 : (0 : ℝ) • (Pi.single j (1 : ℝ) : Fin n → ℝ) = 0 := zero_smul _ _
    have hΨ0 : HasFDerivAt Ψ (fderiv ℝ Ψ 0) ((0 : ℝ) • (Pi.single j (1 : ℝ) : Fin n → ℝ)) := by
      rw [h0]; exact (hΨ_smooth.differentiable (by simp) 0).hasFDerivAt
    exact hΨ0.comp_hasDerivAt 0 hlin
  have hd2 : HasDerivAt (fun τ : ℝ => flowPoly (τ • vfPoly hα s (Y_H j)) s x₀) ((Y_H j).1 x₀) 0 := by
    have h := hasDerivAt_flowPoly hs (fun i m hm => vfPoly_wdeg hα s (Y_H j) i hm) x₀ 0
    have hderiv_eq : (fun i => MvPolynomial.eval (flowPoly ((0 : ℝ) • vfPoly hα s (Y_H j)) s x₀)
        (vfPoly hα s (Y_H j) i)) = (Y_H j).1 x₀ := by
      funext i; rw [hflow0, ← eval_vfPoly hα s (Y_H j)]
    exact h.congr_deriv hderiv_eq
  rw [hpath] at hd1
  exact hd1.unique hd2

/-- Master Volume Lower Bound and Neighborhood Lemma:
    given n homogeneous vector fields Y_j in Lie(X) of degrees d_j >= 1
    whose values at x_0 form a basis of R^n,
    (1) ccBall X x_0 r is a neighborhood of x_0 for all r > 0, and
    (2) volume (ccBall X x_0 r) >= c_1 * r^(sum d_j) for all small r > 0. -/
lemma master_ccBall_nhds_and_volume_lower {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1)
    (x₀ : Fin n → ℝ) (Y : Fin n → (Fin n → ℝ) → (Fin n → ℝ)) (d : Fin n → ℕ)
    (hd : ∀ j, 1 ≤ d j)
    (hY_alg : ∀ j, Y j ∈ lieAlg X)
    (hY_hom : ∀ j, Y j ∈ HomogVF α (d j))
    (hdet : Matrix.det (fun i j : Fin n => Y j x₀ i) ≠ 0) :
    (∀ r > 0, ccBall X x₀ r ∈ nhds x₀) ∧
    ∃ (c₁ r₁ : ℝ), 0 < c₁ ∧ 0 < r₁ ∧
      ∀ r ∈ Set.Ioc 0 r₁,
        ENNReal.ofReal (c₁ * r ^ (∑ j : Fin n, d j)) ≤ MeasureTheory.volume (ccBall X x₀ r) := by
  let L := lieAlgEndA hα hs1 hs hX1
  have : FiniteDimensional ℝ L := FiniteDimensional.of_injective L.subtype Subtype.val_injective
  let e := lieAlgEquivEndA hα hs1 hs hX1
  let Y_L : Fin n → L := fun j => e ⟨Y j, hY_alg j⟩
  let Y_H : Fin n → HomogPolySpace α s := fun j =>
    ⟨Y j, lieAlg_le_homogPolySpace hα hs1 hs hX1 (hY_alg j)⟩
  rcases lieAlg_open_horizontal_ball hα hs1 hs hX1 with
    ⟨R₀, U₀, hR₀_pos, hU₀_open, h0_U₀, hreach⟩
  let P_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → MvPolynomial (Fin n) ℝ) :=
    { toFun := fun v i => ∑ j : Fin n, (v j) • vfPoly hα s (Y_H j) i
      map_add' := fun v w => by funext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext i; simp [mul_smul, Finset.smul_sum] }
  let Ψ : (Fin n → ℝ) → (Fin n → ℝ) := fun v => flowPoly (P_lin v) s x₀
  have hΨ_eq_flowA : ∀ v : Fin n → ℝ, Ψ v = flowA hα hs (∑ j : Fin n, (v j) • (Y_L j).1) x₀ := by
    intro v
    have hV : ∑ j : Fin n, (v j) • (Y_L j).1 = vfToEndA hα s (∑ j : Fin n, (v j) • Y_H j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [map_smul, lieAlgEquivEndA_val]
    rw [hV, flowA_vfToEndA]
    have hP_eq : P_lin v = vfPoly hα s (∑ j : Fin n, (v j) • Y_H j) := by
      funext i
      have hsum_poly : ∀ (t : Finset (Fin n)),
          vfPoly hα s (∑ j ∈ t, (v j) • Y_H j) i = ∑ j ∈ t, (v j) • vfPoly hα s (Y_H j) i := by
        intro t; classical
        induction t using Finset.induction_on with
        | empty => simp [vfPoly_zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, vfPoly_add, vfPoly_smul, ih]
      exact (hsum_poly Finset.univ).symm
    change flowPoly (P_lin v) s x₀ = _
    rw [hP_eq]
  have hΨ_zero : Ψ 0 = x₀ := by simp [hΨ_eq_flowA, flowA_zero]
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_flowPoly_fst s P_lin x₀
  have hfderiv0_single : ∀ j : Fin n, fderiv ℝ Ψ 0 (Pi.single j 1) = Y j x₀ :=
    fderiv_flowPoly_lin_zero hα hs Y_H x₀
  have hdet_fderiv0 : (fderiv ℝ Ψ 0).det ≠ 0 := by
    have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        (fderiv ℝ Ψ 0).toLinearMap = fun i j => Y j x₀ i := by
      ext i j
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
      exact congr_fun (hfderiv0_single j) i
    change LinearMap.det (fderiv ℝ Ψ 0).toLinearMap ≠ 0
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)), hmat]
    exact hdet
  rcases exists_ball_sum_mem_open hU₀_open h0_U₀ Y_L with ⟨ε, hε_pos, hε_sub⟩
  have hbox_sub : ∀ r > 0, ∀ v : Fin n → ℝ,
      (∀ j : Fin n, |v j| ≤ ε * (r / R₀) ^ (d j)) → Ψ v ∈ ccBall X x₀ r := by
    intro r hr v hv
    let ρ : ℝ := r / R₀
    have hρ_pos : 0 < ρ := div_pos hr hR₀_pos
    let u : Fin n → ℝ := fun j => v j / ρ ^ (d j)
    have hu_mem : (∑ j : Fin n, (u j) • Y_L j) ∈ U₀ := by
      apply hε_sub u
      intro j
      rw [abs_div, abs_of_pos (pow_pos hρ_pos (d j)), div_le_iff₀ (pow_pos hρ_pos (d j))]
      exact hv j
    have hdil_sum : dilConj hα s ρ (∑ j : Fin n, (u j) • Y_L j).1 =
        ∑ j : Fin n, (v j) • (Y_L j).1 := by
      rw [Submodule.coe_sum, dilConj_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [SetLike.val_smul, dilConj_smul]
      have hhom : dilConj hα s ρ (Y_L j).1 = ρ ^ (d j) • (Y_L j).1 := by
        change dilConj hα s ρ (e ⟨Y j, hY_alg j⟩).1 = ρ ^ (d j) • (e ⟨Y j, hY_alg j⟩).1
        rw [lieAlgEquivEndA_val]
        exact dilConj_vfToEndA_of_homog hα s (Y_H j) (hY_hom j) hρ_pos
      rw [hhom, smul_smul, div_mul_cancel₀ _ (pow_pos hρ_pos (d j)).ne']
    have hmem := hreach _ hu_mem r hr x₀
    rwa [hdil_sum, ← hΨ_eq_flowA] at hmem
  simpa only [hΨ_zero] using
    local_diffeo_nhds_and_box_volume Ψ hΨ_smooth hdet_fderiv0 R₀ ε hR₀_pos hε_pos d hd
      (fun r => ccBall X x₀ r) hbox_sub

lemma exists_homog_basis_at_zero {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    (hα_mono : Monotone α) {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1)
    (hH2 : Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v}) = n) :
    ∃ Y : Fin n → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ j, Y j ∈ lieAlg X) ∧
      (∀ j, Y j ∈ HomogVF α (α j)) ∧
      (∀ j, Y j 0 = Pi.single j 1) ∧
      (∀ y : Fin n → ℝ, Matrix.det (fun i j : Fin n => Y j y i) = 1) := by
  have hspan_top : Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hH2, Module.finrank_pi, Fintype.card_fin])
  let ev₀ : lieAlg X →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun V => V.1 0
      map_add' := fun V W => rfl
      map_smul' := fun c V => rfl }
  have hrange_eq : LinearMap.range ev₀ =
      Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v} := by
    have hset : ({v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v} : Set (Fin n → ℝ)) =
        (LinearMap.range ev₀ : Set (Fin n → ℝ)) := by
      ext v; simp [ev₀, LinearMap.mem_range]
    rw [hset, Submodule.span_eq]
  have hev_surj : Function.Surjective ev₀ := by
    rw [← LinearMap.range_eq_top, hrange_eq, hspan_top]
  have hex : ∀ j : Fin n, ∃ Y ∈ lieAlg X, Y ∈ HomogVF α (α j) ∧ Y 0 = Pi.single j 1 := by
    intro j
    rcases hev_surj (Pi.single j 1) with ⟨⟨Z, hZ_alg⟩, hZ0⟩
    have hZ_sup : Z ∈ ⨆ k ∈ Finset.Icc 1 s, (lieAlg X ⊓ HomogVF α k) := by
      rwa [← lieAlg_eq_iSup_homog hα hs1 hs hX1]
    rcases (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hZ_sup with ⟨f, hf_sum⟩
    have hj_mem : α j ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hα j, hs j⟩
    refine ⟨(f (α j)).1, (f (α j)).2.1, (f (α j)).2.2, ?_⟩
    funext i
    have hvan : ∀ k ∈ Finset.Icc 1 s, k ≠ α i → (f k).1 0 i = 0 := fun k _ hne => by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact homogVF_coord_zero_at_zero_of_gt (f k).2.2 hlt
      · exact homogVF_coord_zero_of_lt hα (f k).2.2 hgt 0
    by_cases hαeq : α i = α j
    · have hsum_i : Z 0 i = ∑ k ∈ Finset.Icc 1 s, (f k).1 0 i := by
        rw [← hf_sum]; simp
      rw [Finset.sum_eq_single (α j)] at hsum_i
      · rw [← hsum_i]; exact congr_fun hZ0 i
      · intro k hk hkj; exact hvan k hk (by omega)
      · intro h; exact absurd hj_mem h
    · have hij : i ≠ j := fun h => hαeq (by rw [h])
      rw [Pi.single_eq_of_ne hij]
      exact hvan (α j) hj_mem (Ne.symm hαeq)
  choose Y hY_alg hY_hom hY0 using hex
  refine ⟨Y, hY_alg, hY_hom, hY0, fun y => ?_⟩
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j => Y j y i
  have hlt : M.IsLowerTriangular := by
    intro i j hij
    change Y j y i = 0
    have hle : α i ≤ α j := hα_mono hij.le
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact homogVF_coord_zero_of_lt hα (hY_hom j) hlt' y
    · have hij' : i < j := hij
      rw [homogVF_coord_const_of_eq hα (hY_hom j) heq y, hY0 j, Pi.single_eq_of_ne (ne_of_lt hij')]
  rw [Matrix.det_of_isLowerTriangular M hlt]
  refine Finset.prod_eq_one fun i _ => ?_
  change Y i y i = 1
  rw [homogVF_coord_const_of_eq hα (hY_hom i) rfl y, hY0 i, Pi.single_eq_same]

lemma isOpen_ccBall {n m : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    (hα_mono : Monotone α) {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1)
    (hH2 : Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v}) = n)
    (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    IsOpen (ccBall X x r) := by
  rcases exists_homog_basis_at_zero hα hα_mono hs1 hs hX1 hH2 with
    ⟨Y, hY_alg, hY_hom, _, hY_det⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases (mem_ccBall_iff hr).mp hy with ⟨T, hTr, hcurve⟩
  have hδ : 0 < r - T := sub_pos.mpr hTr
  have hnhds := (master_ccBall_nhds_and_volume_lower hα hs1 hs hX1 y Y α hα hY_alg hY_hom
    (by rw [hY_det y]; exact one_ne_zero)).1 (r - T) hδ
  refine Filter.mem_of_superset hnhds fun z hz => ?_
  rcases (mem_ccBall_iff hδ).mp hz with ⟨T', hT'δ, hcurve'⟩
  rw [mem_ccBall_iff hr]
  exact ⟨T' + T, by linarith, isSubunitCurve_trans hcurve' hcurve⟩

end BridgeAndLowerBound

/-! ### Section 6: Forward direction (N = n implies |B(x, r)| = C * r^Q) -/

section ForwardDirection

lemma dropN_pow_mem {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s : ℕ}
    {x : EndA (polyDim hα s)} (hx : x ∈ dropN hα s 1) :
    ∀ k ≥ 1, x ^ k ∈ dropN hα s 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simpa using hx
    · rw [pow_succ]
      have h1 := dropN_mul hα s 1 1 (x ^ k) (ih (by omega)) x hx
      exact dropN_mono hα s 1 2 (by omega) h1

lemma pow_add_sub_mem_dropN {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s d : ℕ}
    (hd : 1 ≤ d) {x y : EndA (polyDim hα s)}
    (hx : x ∈ dropN hα s 1) (hy : y ∈ dropN hα s d) :
    ∀ k ≥ 2, (x + y) ^ k - x ^ k ∈ dropN hα s (d + 1) := by
  have hy1 : y ∈ dropN hα s 1 := dropN_mono hα s 1 d hd hy
  have hxy1 : x + y ∈ dropN hα s 1 := add_mem hx hy1
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have hid : (x + y) ^ 2 - x ^ 2 = x * y + y * x + y * y := by noncomm_ring
      rw [hid]
      have h1 : x * y ∈ dropN hα s (d + 1) := by
        have := dropN_mul hα s 1 d x hx y hy; rwa [Nat.add_comm] at this
      have h2 : y * x ∈ dropN hα s (d + 1) := dropN_mul hα s d 1 y hy x hx
      have h3 : y * y ∈ dropN hα s (d + 1) :=
        dropN_mono hα s (d + 1) (d + d) (by omega) (dropN_mul hα s d d y hy y hy)
      exact add_mem (add_mem h1 h2) h3
    · have hk2 : 2 ≤ k := by omega
      have hid : (x + y) ^ (k + 1) - x ^ (k + 1) =
          ((x + y) ^ k - x ^ k) * (x + y) + x ^ k * y := by
        rw [pow_succ, pow_succ, sub_mul, mul_add, mul_add]; abel
      rw [hid]
      have h1 : ((x + y) ^ k - x ^ k) * (x + y) ∈ dropN hα s (d + 1) :=
        dropN_mono hα s (d + 1) (d + 1 + 1) (by omega)
          (dropN_mul hα s (d + 1) 1 _ (ih hk2) _ hxy1)
      have h2 : x ^ k * y ∈ dropN hα s (d + 1) := by
        have := dropN_mul hα s 1 d _ (dropN_pow_mem hα hx k (by omega)) _ hy
        rwa [Nat.add_comm] at this
      exact add_mem h1 h2

lemma nilExp_sub_one_mem_dropN {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) {s : ℕ}
    {x : EndA (polyDim hα s)} (hx : x ∈ dropN hα s 1) :
    nilExp s x - 1 ∈ dropN hα s 1 := by
  have heq : nilExp s x - 1 =
      ∑ k ∈ Finset.range s, (Nat.factorial (k + 1) : ℝ)⁻¹ • x ^ (k + 1) := by
    simp only [nilExp, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_smul, add_sub_cancel_right]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (dropN_pow_mem hα hx (k + 1) (Nat.succ_pos k))

lemma nilExp_add_sub_mem_dropN {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s d : ℕ} (hs1 : 1 ≤ s) (hd : 1 ≤ d) {x y : EndA (polyDim hα s)}
    (hx : x ∈ dropN hα s 1) (hy : y ∈ dropN hα s d) :
    nilExp s (x + y) - nilExp s x - y ∈ dropN hα s (d + 1) := by
  have hdiff : nilExp s (x + y) - nilExp s x =
      ∑ k ∈ Finset.range (s + 1), (Nat.factorial k : ℝ)⁻¹ • ((x + y) ^ k - x ^ k) := by
    simp only [nilExp, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
  have hs_eq : s + 1 = (s - 1) + 2 := by omega
  have hsum : nilExp s (x + y) - nilExp s x - y =
      ∑ k ∈ Finset.range (s - 1), (Nat.factorial (k + 2) : ℝ)⁻¹ • ((x + y) ^ (k + 2) - x ^ (k + 2)) := by
    rw [hdiff, hs_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, sub_self, smul_zero, add_zero, pow_one, add_sub_cancel_left,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (pow_add_sub_mem_dropN hα hd hx hy (k + 2) (by omega))

lemma nilLog_add_sub_mem_dropN {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s d : ℕ} (hd : 1 ≤ d) {B₁ C : EndA (polyDim hα s)}
    (hB₁ : B₁ ∈ dropN hα s 1) (hC : C ∈ dropN hα s d) :
    nilLog s (1 + (B₁ + C)) - nilLog s (1 + B₁) - C ∈ dropN hα s (d + 1) := by
  have hdiff : nilLog s (1 + (B₁ + C)) - nilLog s (1 + B₁) =
      ∑ k ∈ Finset.Icc 1 (s + 1),
        ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) • ((B₁ + C) ^ k - B₁ ^ k) := by
    simp only [nilLog, add_sub_cancel_left, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
  have hIcc : Finset.Icc 1 (s + 1) = insert 1 (Finset.Icc 2 (s + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (s + 1) := by simp
  have hsum : nilLog s (1 + (B₁ + C)) - nilLog s (1 + B₁) - C =
      ∑ k ∈ Finset.Icc 2 (s + 1),
        ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) • ((B₁ + C) ^ k - B₁ ^ k) := by
    rw [hdiff, hIcc, Finset.sum_insert hnot]
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_smul, pow_one,
      add_sub_cancel_left, add_sub_cancel_left]
  rw [hsum]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (pow_add_sub_mem_dropN hα hd hB₁ hC k (Finset.mem_Icc.mp hk).1)

lemma bchOp_add_sub_mem_dropN {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i)
    {s d : ℕ} (hs1 : 1 ≤ s) (hd : 1 ≤ d)
    (L : Submodule ℝ (EndA (polyDim hα s))) (hL_le : L ≤ dropN hα s 1)
    (hL_br : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (a x y : L) (hy : y.1 ∈ dropN hα s d) :
    (bchOp s (dropN hα s) (dropN_mono hα s) (dropN_mul hα s) (dropN_bot hα s) L hL_le hL_br a (x + y)).1 -
      (bchOp s (dropN hα s) (dropN_mono hα s) (dropN_mul hα s) (dropN_bot hα s) L hL_le hL_br a x).1 - y.1 ∈
      dropN hα s (d + 1) := by
  let bch := bchOp s (dropN hα s) (dropN_mono hα s) (dropN_mul hα s) (dropN_bot hα s) L hL_le hL_br
  have hpow0 : ∀ u ∈ dropN hα s 1, u ^ (s + 1) = 0 := fun u hu =>
    bchOp_pow_zero (dropN_mul hα s) (dropN_bot hα s) hu
  let E₁ : EndA (polyDim hα s) := nilExp s (x.1 + y.1) - nilExp s x.1 - y.1
  have hE₁ : E₁ ∈ dropN hα s (d + 1) :=
    nilExp_add_sub_mem_dropN hα hs1 hd (hL_le x.2) hy
  let S : EndA (polyDim hα s) := nilExp s a.1 - 1
  have hS : S ∈ dropN hα s 1 := nilExp_sub_one_mem_dropN hα (hL_le a.2)
  have hexp_a : nilExp s a.1 = 1 + S := by simp [S]
  have hexp_xy : nilExp s (x.1 + y.1) = nilExp s x.1 + y.1 + E₁ := by simp [E₁]
  let E₂ : EndA (polyDim hα s) := S * y.1 + E₁ + S * E₁
  have hE₂ : E₂ ∈ dropN hα s (d + 1) := by
    have h1 : S * y.1 ∈ dropN hα s (d + 1) := by
      have := dropN_mul hα s 1 d S hS y.1 hy; rwa [Nat.add_comm] at this
    have h2 : S * E₁ ∈ dropN hα s (d + 1) :=
      dropN_mono hα s (d + 1) (1 + (d + 1)) (by omega) (dropN_mul hα s 1 (d + 1) S hS E₁ hE₁)
    exact add_mem (add_mem h1 hE₁) h2
  let B₁ : EndA (polyDim hα s) := nilExp s (bch a x).1 - 1
  have hB₁ : B₁ ∈ dropN hα s 1 := nilExp_sub_one_mem_dropN hα (hL_le (bch a x).2)
  have h1B₁ : 1 + B₁ = nilExp s (bch a x).1 := by simp [B₁]
  have h1B₂ : 1 + (B₁ + (y.1 + E₂)) = nilExp s (bch a (x + y)).1 := by
    have hb1 : nilExp s (bch a x).1 = nilExp s a.1 * nilExp s x.1 :=
      bchOp_exp (dropN_mono hα s) (dropN_mul hα s) (dropN_bot hα s) hL_le hL_br a x
    have hb2 : nilExp s (bch a (x + y)).1 = nilExp s a.1 * nilExp s (x.1 + y.1) :=
      bchOp_exp (dropN_mono hα s) (dropN_mul hα s) (dropN_bot hα s) hL_le hL_br a (x + y)
    rw [hb2, hexp_xy, ← add_assoc, h1B₁, hb1, hexp_a]
    simp only [E₂]; noncomm_ring
  have hC : y.1 + E₂ ∈ dropN hα s d :=
    add_mem hy (dropN_mono hα s d (d + 1) (by omega) hE₂)
  have hlog := nilLog_add_sub_mem_dropN hα hd hB₁ hC
  rw [h1B₂, h1B₁, nilLog_nilExp s _ (hpow0 _ (hL_le (bch a (x + y)).2)),
      nilLog_nilExp s _ (hpow0 _ (hL_le (bch a x).2))] at hlog
  have hfinal : (bch a (x + y)).1 - (bch a x).1 - y.1 =
      ((bch a (x + y)).1 - (bch a x).1 - (y.1 + E₂)) + E₂ := by abel
  rw [hfinal]
  exact add_mem hlog hE₂

/-- A smooth map F : R^n -> R^n whose nonlinear part F z i - z i depends only on
    earlier coordinates {z j : j < i} has unit lower-triangular Jacobian (det = 1),
    is globally bijective, and its inverse is differentiable with det = 1. -/
lemma triangular_unit_det_and_inv {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F)
    (htri : ∀ (i : Fin n) (z₁ z₂ : Fin n → ℝ),
      (∀ j : Fin n, j < i → z₁ j = z₂ j) → F z₁ i - z₁ i = F z₂ i - z₂ i) :
    (∀ z : Fin n → ℝ, (fderiv ℝ F z).det = 1) ∧
    ∃ hbij : Function.Bijective F,
      let F_inv := (Equiv.ofBijective F hbij).symm
      Differentiable ℝ F_inv ∧ ∀ y : Fin n → ℝ, (fderiv ℝ F_inv y).det = 1 := by
  have hdet : ∀ z : Fin n → ℝ, (fderiv ℝ F z).det = 1 := by
    intro z
    have hfderiv_single : ∀ (i j : Fin n),
        (i < j → fderiv ℝ F z (Pi.single j 1) i = 0) ∧
        (fderiv ℝ F z (Pi.single i 1) i = 1) := by
      intro i j
      have hcoord_deriv : ∀ k : Fin n,
          HasDerivAt (fun τ : ℝ => F (z + τ • Pi.single k 1) i)
            (fderiv ℝ F z (Pi.single k 1) i) 0 := by
        intro k
        have hlin : HasDerivAt (fun τ : ℝ => z + τ • (Pi.single k (1 : ℝ) : Fin n → ℝ))
            (Pi.single k 1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) z).fun_add
            ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ) : Fin n → ℝ))
        have h0 : z + (0 : ℝ) • (Pi.single k (1 : ℝ) : Fin n → ℝ) = z := by simp
        have hFz : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • (Pi.single k (1 : ℝ) : Fin n → ℝ)) := by
          rw [h0]; exact (hF_smooth.differentiable (by simp) z).hasFDerivAt
        have hcomp := hFz.comp_hasDerivAt 0 hlin
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hcomp
      constructor
      · intro hij
        have hconst : (fun τ : ℝ => F (z + τ • Pi.single j 1) i) = fun _ => F z i := by
          funext τ
          have h1 := htri i (z + τ • (Pi.single j (1 : ℝ) : Fin n → ℝ)) z fun q hqi => by
            have hqj : q ≠ j := ne_of_lt (lt_trans hqi hij)
            simp [Pi.single_eq_of_ne hqj]
          have h2 : (z + τ • (Pi.single j (1 : ℝ) : Fin n → ℝ)) i = z i := by
            simp [Pi.single_eq_of_ne (ne_of_lt hij)]
          linarith
        have hd := hcoord_deriv j
        rw [hconst] at hd
        exact hd.unique (hasDerivAt_const 0 (F z i))
      · have haff : (fun τ : ℝ => F (z + τ • Pi.single i 1) i) = fun τ => F z i + τ := by
          funext τ
          have h1 := htri i (z + τ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) z fun q hqi => by
            simp [Pi.single_eq_of_ne (ne_of_lt hqi)]
          have h2 : (z + τ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) i = z i + τ := by
            simp [Pi.single_eq_same]
          linarith
        have hd := hcoord_deriv i
        rw [haff] at hd
        have hd2 : HasDerivAt (fun τ : ℝ => F z i + τ) 1 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (F z i)).fun_add (hasDerivAt_id (0 : ℝ))
        exact hd.unique hd2
    let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (fderiv ℝ F z).toLinearMap
    have hM_entry : ∀ i j : Fin n, M i j = fderiv ℝ F z (Pi.single j 1) i := fun i j => by
      simp only [M, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]; rfl
    have hlt : M.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      rw [hM_entry]
      exact (hfderiv_single i j).1 hij'
    change LinearMap.det (fderiv ℝ F z).toLinearMap = 1
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
    change M.det = 1
    rw [Matrix.det_of_isLowerTriangular M hlt]
    exact Finset.prod_eq_one fun i _ => by rw [hM_entry]; exact (hfderiv_single i i).2
  have hbij : Function.Bijective F := by
    constructor
    · intro z₁ z₂ hF
      have hind : ∀ r ≤ n, ∀ i : Fin n, (i : ℕ) < r → z₁ i = z₂ i := by
        intro r
        induction r with
        | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
        | succ r ih =>
          intro hr i hi
          by_cases hir : (i : ℕ) < r
          · exact ih (Nat.le_of_succ_le hr) i hir
          · have heq := htri i z₁ z₂ fun j hji =>
              ih (Nat.le_of_succ_le hr) j (by have : (j : ℕ) < (i : ℕ) := hji; omega)
            have hFi : F z₁ i = F z₂ i := congr_fun hF i
            linarith
      funext i; exact hind n le_rfl i i.isLt
    · intro y
      have hind : ∀ r ≤ n, ∃ z : Fin n → ℝ, ∀ i : Fin n, (i : ℕ) < r → F z i = y i := by
        intro r
        induction r with
        | zero => intro _; exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        | succ r ih =>
          intro hr
          rcases ih (Nat.le_of_succ_le hr) with ⟨z, hz⟩
          let i₀ : Fin n := ⟨r, hr⟩
          let z' : Fin n → ℝ := Function.update z i₀ (y i₀ - (F z i₀ - z i₀))
          refine ⟨z', fun i hi => ?_⟩
          by_cases hir : (i : ℕ) < r
          · have hii₀ : i ≠ i₀ := fun h => by subst h; dsimp [i₀] at hir; omega
            have hagree : ∀ j : Fin n, j < i → z' j = z j := fun j hji => by
              have hji₀ : j ≠ i₀ := fun h => by
                subst h; have : (i₀ : ℕ) < (i : ℕ) := hji; dsimp [i₀] at this; omega
              simp [z', hji₀]
            have h1 := htri i z' z hagree
            have h2 : z' i = z i := by simp [z', hii₀]
            have h3 := hz i hir
            linarith
          · have hi_eq : i = i₀ := by ext; dsimp [i₀]; omega
            subst hi_eq
            have hagree : ∀ j : Fin n, j < i₀ → z' j = z j := fun j hji => by
              simp [z', ne_of_lt hji]
            have h1 := htri i₀ z' z hagree
            have h2 : z' i₀ = y i₀ - (F z i₀ - z i₀) := by simp [z']
            linarith
      rcases hind n le_rfl with ⟨z, hz⟩
      exact ⟨z, funext fun i => hz i i.isLt⟩
  refine ⟨hdet, hbij, ?_⟩
  let F_inv := (Equiv.ofBijective F hbij).symm
  have hinv_deriv : ∀ y : Fin n → ℝ,
      ∃ L_y : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
        HasFDerivAt F_inv (L_y.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y ∧
        (L_y.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det = 1 := by
    intro y
    let z : Fin n → ℝ := F_inv y
    have hFz : F z = y := Equiv.apply_symm_apply (Equiv.ofBijective F hbij) y
    have hunit : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        (fderiv ℝ F z).toLinearMap).det := by
      rw [LinearMap.det_toMatrix]
      change IsUnit (fderiv ℝ F z).det
      rw [hdet z]; exact isUnit_one
    let L_z : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
      (LinearEquiv.ofIsUnitDet hunit).toContinuousLinearEquiv
    have hLz_coe : (L_z : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ F z := by ext v i; rfl
    have hF_strict : HasStrictFDerivAt F (L_z : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) z := by
      rw [hLz_coe]; exact (hF_smooth.contDiffAt (x := z)).hasStrictFDerivAt (by simp)
    let e_z := hF_strict.toOpenPartialHomeomorph F
    have hy_tgt : y ∈ e_z.target := by
      rw [← hFz]; exact e_z.map_source hF_strict.mem_toOpenPartialHomeomorph_source
    have hev : F_inv =ᶠ[nhds y] e_z.symm := by
      filter_upwards [e_z.open_target.mem_nhds hy_tgt] with u hu
      apply hbij.1
      have h1 : F (F_inv u) = u := Equiv.apply_symm_apply (Equiv.ofBijective F hbij) u
      have h2 : F (e_z.symm u) = u := e_z.right_inv hu
      rw [h1, h2]
    have hcont : ContinuousAt F_inv y :=
      (e_z.continuousOn_symm.continuousAt (e_z.open_target.mem_nhds hy_tgt)).congr hev.symm
    have hF_at : HasFDerivAt F (L_z : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (F_inv y) :=
      hF_strict.hasFDerivAt
    have hderiv_inv : HasFDerivAt F_inv (L_z.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) y :=
      HasFDerivAt.of_local_left_inverse hcont hF_at
        (Filter.Eventually.of_forall fun u => Equiv.apply_symm_apply (Equiv.ofBijective F hbij) u)
    have hdet_inv : (L_z.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det = 1 := by
      have hcomp : ((L_z.symm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).toLinearMap).comp
          (L_z : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).toLinearMap = LinearMap.id := by
        ext v; simp
      have h1 := congr_arg LinearMap.det hcomp
      rw [LinearMap.det_comp, LinearMap.det_id] at h1
      have hLz_det : LinearMap.det (L_z : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).toLinearMap = 1 := by
        rw [hLz_coe]; exact hdet z
      rw [hLz_det, mul_one] at h1
      exact h1
    exact ⟨L_z, hderiv_inv, hdet_inv⟩
  refine ⟨fun y => (hinv_deriv y).choose_spec.1.differentiableAt, fun y => ?_⟩
  rcases hinv_deriv y with ⟨L_y, hdy, hdet_y⟩
  rw [hdy.fderiv]
  exact hdet_y

lemma forward_direction {n m : ℕ} {α : Fin n → ℕ}
    (hα : ∀ i, 1 ≤ α i) (hα_mono : Monotone α)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1)
    (hH2 : Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v}) = n)
    (hfin : Module.finrank ℝ (lieAlg X) = n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
        MeasureTheory.volume (ccBall X x r) =
          ENNReal.ofReal (C * r ^ (∑ i : Fin n, α i)) := by
  rcases exists_homog_basis_at_zero hα hα_mono hs1 hs hX1 hH2 with
    ⟨Y, hY_alg, hY_hom, hY0, _⟩
  let L := lieAlgEndA hα hs1 hs hX1
  have : FiniteDimensional ℝ L := FiniteDimensional.of_injective L.subtype Subtype.val_injective
  let e := lieAlgEquivEndA hα hs1 hs hX1
  let Y_L : Fin n → L := fun j => e ⟨Y j, hY_alg j⟩
  let Y_H : Fin n → HomogPolySpace α s := fun j =>
    ⟨Y j, lieAlg_le_homogPolySpace hα hs1 hs hX1 (hY_alg j)⟩
  let bch : L → L → L := bchOp s (dropN hα s) (dropN_mono hα s) (dropN_mul hα s) (dropN_bot hα s)
    L (lieAlgEndA_le_dropN_one hα hs1 hs hX1) (lieAlgEndA_lieBracket hα hs1 hs hX1)
  have hpow0 : ∀ u ∈ dropN hα s 1, u ^ (s + 1) = 0 := fun u hu =>
    bchOp_pow_zero (dropN_mul hα s) (dropN_bot hα s) hu
  have hbch_exp : ∀ a b : L, nilExp s (bch a b).1 = nilExp s a.1 * nilExp s b.1 :=
    bchOp_exp (dropN_mono hα s) (dropN_mul hα s) (dropN_bot hα s)
      (lieAlgEndA_le_dropN_one hα hs1 hs hX1) (lieAlgEndA_lieBracket hα hs1 hs hX1)
  have hbch_ext : ∀ a b : L, nilExp s a.1 = nilExp s b.1 → a = b := fun a b h => by
    apply Subtype.ext
    rw [← nilLog_nilExp s a.1 (hpow0 _ (lieAlgEndA_le_dropN_one hα hs1 hs hX1 a.2)),
        ← nilLog_nilExp s b.1 (hpow0 _ (lieAlgEndA_le_dropN_one hα hs1 hs hX1 b.2)), h]
  have hbch_assoc : ∀ a b c : L, bch (bch a b) c = bch a (bch b c) := fun a b c =>
    hbch_ext _ _ (by simp only [hbch_exp, mul_assoc])
  have hbch_zero_left : ∀ a : L, bch 0 a = a := fun a =>
    hbch_ext _ _ (by simp only [hbch_exp, ZeroMemClass.coe_zero, nilExp_zero, one_mul])
  have hbch_zero_right : ∀ a : L, bch a 0 = a := fun a =>
    hbch_ext _ _ (by simp only [hbch_exp, ZeroMemClass.coe_zero, nilExp_zero, mul_one])
  have hbch_mul_neg : ∀ a : L, bch a (-a) = 0 := fun a =>
    hbch_ext _ _ (by
      change nilExp s (bch a (-a)).1 = nilExp s 0
      rw [hbch_exp, nilExp_zero]
      exact nilExp_mul_neg s a.1 (hpow0 _ (lieAlgEndA_le_dropN_one hα hs1 hs hX1 a.2)))
  have hbch_neg_mul : ∀ a : L, bch (-a) a = 0 := fun a =>
    hbch_ext _ _ (by
      change nilExp s (bch (-a) a).1 = nilExp s 0
      rw [hbch_exp, nilExp_zero]
      exact nilExp_neg_mul s a.1 (hpow0 _ (lieAlgEndA_le_dropN_one hα hs1 hs hX1 a.2)))
  -- Linear equivalence ev₀_equiv : L ≃ₗ[ℝ] (Fin n → ℝ)
  let ev₀_L : L →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun a => (e.symm a).1 0
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  let basisMap : (Fin n → ℝ) →ₗ[ℝ] L :=
    { toFun := fun z => ∑ j : Fin n, (z j) • Y_L j
      map_add' := fun z w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z => by simp [mul_smul, Finset.smul_sum] }
  have hev_basis : ∀ z : Fin n → ℝ, ev₀_L (basisMap z) = z := by
    intro z
    funext i
    simp only [ev₀_L, basisMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have h1 : (e.symm (Y_L i)).1 = Y i := congr_arg Subtype.val (e.symm_apply_apply ⟨Y i, hY_alg i⟩)
      rw [h1, hY0 i, Pi.single_eq_same, mul_one]
    · intro j _ hji
      have h1 : (e.symm (Y_L j)).1 = Y j := congr_arg Subtype.val (e.symm_apply_apply ⟨Y j, hY_alg j⟩)
      rw [h1, hY0 j, Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hbasis_inj : Function.Injective basisMap := fun z₁ z₂ h => by
    have := congr_arg ev₀_L h; rwa [hev_basis, hev_basis] at this
  have hL_finrank : Module.finrank ℝ L = n := by
    rw [← e.finrank_eq, hfin]
  have hbasis_surj : Function.Surjective basisMap := by
    have hinj' : Function.Injective (L.subtype.comp basisMap) :=
      Subtype.val_injective.comp hbasis_inj
    have hle : LinearMap.range (L.subtype.comp basisMap) ≤ L := by
      rintro _ ⟨z, rfl⟩; exact (basisMap z).2
    have hfin_eq : Module.finrank ℝ L ≤ Module.finrank ℝ (LinearMap.range (L.subtype.comp basisMap)) := by
      rw [LinearMap.finrank_range_of_inj hinj', Module.finrank_pi, Fintype.card_fin, hL_finrank]
    have hrange_eq := Submodule.eq_of_le_of_finrank_le hle hfin_eq
    intro a
    have ha : a.1 ∈ LinearMap.range (L.subtype.comp basisMap) := by rw [hrange_eq]; exact a.2
    rcases ha with ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩
  let ev₀_equiv : L ≃ₗ[ℝ] (Fin n → ℝ) := (LinearEquiv.ofBijective basisMap ⟨hbasis_inj, hbasis_surj⟩).symm
  have hev_eq : ∀ a : L, ev₀_equiv a = ev₀_L a := fun a => by
    have h1 := hev_basis (ev₀_equiv a)
    change ev₀_L (ev₀_equiv.symm (ev₀_equiv a)) = ev₀_equiv a at h1
    rw [LinearEquiv.symm_apply_apply] at h1
    exact h1.symm
  have hev_symm_eq : ∀ z : Fin n → ℝ, ev₀_equiv.symm z = ∑ j : Fin n, (z j) • Y_L j := fun _ => rfl
  -- Key identity: ev₀_equiv a i = eval 0 (fromEndA a (X i))
  have hev_eval0 : ∀ (a : L) (i : Fin n),
      ev₀_equiv a i = MvPolynomial.eval 0 (fromEndA hα s a.1 ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩).1 := by
    intro a i
    let V : HomogPolySpace α s := ⟨(e.symm a).1, lieAlg_le_homogPolySpace hα hs1 hs hX1 (e.symm a).2⟩
    have ha_eq : a.1 = vfToEndA hα s V :=
      (congr_arg Subtype.val (e.apply_symm_apply a)).symm.trans (lieAlgEquivEndA_val hα hs1 hs hX1 (e.symm a))
    rw [ha_eq, fromEndA_vfToEndA, polyDeriv_X, ← eval_vfPoly hα s V, hev_eq]
    rfl
  -- Helper: flowA of BCH product on L
  have hflowA_bch : ∀ (a b : L) (x : Fin n → ℝ),
      flowA hα hs (bch a b).1 x = flowA hα hs b.1 (flowA hα hs a.1 x) := by
    intro a b x
    let V : HomogPolySpace α s := ⟨(e.symm a).1, lieAlg_le_homogPolySpace hα hs1 hs hX1 (e.symm a).2⟩
    have ha_eq : a.1 = vfToEndA hα s V :=
      (congr_arg Subtype.val (e.apply_symm_apply a)).symm.trans (lieAlgEquivEndA_val hα hs1 hs hX1 (e.symm a))
    change flowOp hα hs (nilExp s (bch a b).1) x = _
    rw [hbch_exp, ha_eq, flowOp_mul_of_vfToEndA]
    rfl
  -- Coordinate map φ z = flowA (ev₀_equiv.symm z) 0
  let P_lin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → MvPolynomial (Fin n) ℝ) :=
    { toFun := fun v i => ∑ j : Fin n, (v j) • vfPoly hα s (Y_H j) i
      map_add' := fun v w => by funext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by funext i; simp [mul_smul, Finset.smul_sum] }
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun z => flowPoly (P_lin z) s 0
  have hφ_eq : ∀ z : Fin n → ℝ, φ z = flowA hα hs (ev₀_equiv.symm z).1 0 := by
    intro z
    have hV : (ev₀_equiv.symm z).1 = vfToEndA hα s (∑ j : Fin n, (z j) • Y_H j) := by
      rw [hev_symm_eq, Submodule.coe_sum, map_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [SetLike.val_smul, map_smul, lieAlgEquivEndA_val]
    rw [hV, flowA_vfToEndA]
    have hP_eq : P_lin z = vfPoly hα s (∑ j : Fin n, (z j) • Y_H j) := by
      funext i
      have hsum_poly : ∀ (t : Finset (Fin n)),
          vfPoly hα s (∑ j ∈ t, (z j) • Y_H j) i = ∑ j ∈ t, (z j) • vfPoly hα s (Y_H j) i := by
        intro t; classical
        induction t using Finset.induction_on with
        | empty => simp [vfPoly_zero]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, vfPoly_add, vfPoly_smul, ih]
      exact (hsum_poly Finset.univ).symm
    change flowPoly (P_lin z) s 0 = _
    rw [hP_eq]
  have hφ_zero : φ 0 = 0 := by
    rw [hφ_eq, ev₀_equiv.symm.map_zero, ZeroMemClass.coe_zero, flowA_zero]
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_flowPoly_fst s P_lin 0
  -- Split ev₀_equiv.symm z into lower-weight A_< and weight >= α i part A_>=
  have hsplit : ∀ (i : Fin n) (z : Fin n → ℝ),
      let A_lt : L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z j) • Y_L j
      let A_ge : L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => α i ≤ α j), (z j) • Y_L j
      ev₀_equiv.symm z = A_lt + A_ge ∧ A_ge.1 ∈ dropN hα s (α i) ∧ ev₀_equiv A_ge i = z i := by
    intro i z
    let A_lt : L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z j) • Y_L j
    let A_ge : L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => α i ≤ α j), (z j) • Y_L j
    refine ⟨?_, ?_, ?_⟩
    · rw [hev_symm_eq]
      have hcompl : Finset.univ.filter (fun j : Fin n => α i ≤ α j) =
          Finset.univ.filter (fun j : Fin n => ¬ α j < α i) := by
        ext j; simp [not_lt]
      change ∑ j : Fin n, (z j) • Y_L j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z j) • Y_L j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => α i ≤ α j), (z j) • Y_L j)
      rw [hcompl, Finset.sum_filter_add_sum_filter_not]
    · rw [Submodule.coe_sum]
      apply Submodule.sum_mem
      intro j hj
      rw [SetLike.val_smul]
      apply Submodule.smul_mem
      have hle : α i ≤ α j := (Finset.mem_filter.mp hj).2
      have hmem : (Y_L j).1 ∈ dropN hα s (α j) := by
        change (e ⟨Y j, hY_alg j⟩).1 ∈ dropN hα s (α j)
        rw [lieAlgEquivEndA_val]
        exact vfToEndA_mem_dropN_of_homog hα s (Y_H j) (hY_hom j)
      exact dropN_mono hα s (α i) (α j) hle hmem
    · rw [hev_eq]
      simp only [ev₀_L, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · have h1 : (e.symm (Y_L i)).1 = Y i := congr_arg Subtype.val (e.symm_apply_apply ⟨Y i, hY_alg i⟩)
        rw [h1, hY0 i, Pi.single_eq_same, mul_one]
      · intro j _ hji
        have h1 : (e.symm (Y_L j)).1 = Y j := congr_arg Subtype.val (e.symm_apply_apply ⟨Y j, hY_alg j⟩)
        rw [h1, hY0 j, Pi.single_eq_of_ne (Ne.symm hji), mul_zero]
      · intro h
        have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n => α i ≤ α j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
        exact absurd hi_mem h
  -- φ satisfies triangular condition
  have hφ_tri : ∀ (i : Fin n) (z₁ z₂ : Fin n → ℝ),
      (∀ j : Fin n, j < i → z₁ j = z₂ j) → φ z₁ i - z₁ i = φ z₂ i - z₂ i := by
    intro i z₁ z₂ hagree
    have hformula : ∀ z : Fin n → ℝ,
        φ z i - z i = flowA hα hs (∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z j) • Y_L j).1 0 i := by
      intro z
      rcases hsplit i z with ⟨hsum, hAge_drop, hAge_ev⟩
      let A_lt : L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z j) • Y_L j
      let A_ge : L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => α i ≤ α j), (z j) • Y_L j
      have hdrop := nilExp_add_sub_mem_dropN hα hs1 (hα i)
        (lieAlgEndA_le_dropN_one hα hs1 hs hX1 A_lt.2) hAge_drop
      have hann := dropN_annihilate hα hdrop (Nat.lt_succ_self (α i)) (hs i)
        (Q := ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩) (mem_polyLe_X le_rfl)
      have hev0 : MvPolynomial.eval 0 (fromEndA hα s (nilExp s (A_lt.1 + A_ge.1) - nilExp s A_lt.1 - A_ge.1)
          ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩).1 = 0 := by rw [hann]; simp
      simp only [map_sub, LinearMap.sub_apply, Submodule.coe_sub] at hev0
      rw [← hAge_ev, hev_eval0 A_ge i, hφ_eq, hsum]
      change MvPolynomial.eval 0 (fromEndA hα s (nilExp s (A_lt.1 + A_ge.1)) ⟨MvPolynomial.X i, _⟩).1 -
          MvPolynomial.eval 0 (fromEndA hα s A_ge.1 ⟨MvPolynomial.X i, _⟩).1 =
        MvPolynomial.eval 0 (fromEndA hα s (nilExp s A_lt.1) ⟨MvPolynomial.X i, _⟩).1
      linarith
    rw [hformula z₁, hformula z₂]
    congr 2
    apply Finset.sum_congr rfl; intro j hj
    have hlt : α j < α i := (Finset.mem_filter.mp hj).2
    have hji : j < i := by
      by_contra hge
      have := hα_mono (not_lt.mp hge); omega
    rw [hagree j hji]
  rcases triangular_unit_det_and_inv φ hφ_smooth hφ_tri with ⟨hφ_det, hφ_bij, hφ_inv_diff, hφ_inv_det⟩
  let φ_inv : (Fin n → ℝ) → (Fin n → ℝ) := (Equiv.ofBijective φ hφ_bij).symm
  have hφ_inv_left : ∀ z, φ_inv (φ z) = z := fun z => Equiv.symm_apply_apply (Equiv.ofBijective φ hφ_bij) z
  have hφ_inv_right : ∀ y, φ (φ_inv y) = y := fun y => Equiv.apply_symm_apply (Equiv.ofBijective φ hφ_bij) y
  have hφ_inv_zero : φ_inv 0 = 0 := calc
    φ_inv 0 = φ_inv (φ 0) := by rw [hφ_zero]
    _ = 0 := hφ_inv_left 0
  -- Left translation T a y = φ (ev₀_equiv (bch a (ev₀_equiv.symm (φ_inv y))))
  let T : L → (Fin n → ℝ) → (Fin n → ℝ) := fun a y =>
    φ (ev₀_equiv (bch a (ev₀_equiv.symm (φ_inv y))))
  have hT_props : ∀ a : L,
      Differentiable ℝ (T a) ∧ (∀ y, (fderiv ℝ (T a) y).det = 1) ∧
      T a 0 = φ (ev₀_equiv a) ∧
      (∀ y j, fderiv ℝ (T a) y (X j y) = X j (T a y)) ∧
      (∀ y, T (-a) (T a y) = y) := by
    intro a
    let L_a : (Fin n → ℝ) → (Fin n → ℝ) := fun z => ev₀_equiv (bch a (ev₀_equiv.symm z))
    have hTa_def : T a = fun y => φ (L_a (φ_inv y)) := rfl
    have hLa_smooth : ContDiff ℝ (⊤ : ℕ∞) L_a := by
      let evalEndA : EndA (polyDim hα s) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun M i => MvPolynomial.eval 0 (fromEndA hα s M ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩).1
          map_add' := fun M₁ M₂ => by funext i; simp
          map_smul' := fun c M => by funext i; simp [MvPolynomial.smul_eq_C_mul] }
      have hsum_sm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → ℝ => ∑ j : Fin n, (z j) • (Y_L j).1) :=
        ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).smul contDiff_const
      have hmul_sm : ContDiff ℝ (⊤ : ℕ∞)
          (fun z : Fin n → ℝ => nilExp s a.1 * nilExp s (∑ j : Fin n, (z j) • (Y_L j).1)) :=
        contDiff_const.mul ((contDiff_nilExp (A := EndA (polyDim hα s)) s).comp hsum_sm)
      have hlog_sm : ContDiff ℝ (⊤ : ℕ∞)
          (fun z : Fin n → ℝ => nilLog s (nilExp s a.1 * nilExp s (∑ j : Fin n, (z j) • (Y_L j).1))) :=
        (contDiff_nilLog (A := EndA (polyDim hα s)) s).comp hmul_sm
      have hLa_eq : L_a = fun z => evalEndA.toContinuousLinearMap
          (nilLog s (nilExp s a.1 * nilExp s (∑ j : Fin n, (z j) • (Y_L j).1))) := by
        funext z i
        dsimp only [L_a]
        rw [hev_eval0 (bch a (ev₀_equiv.symm z)) i]
        have hval : (bch a (ev₀_equiv.symm z)).1 =
            nilLog s (nilExp s a.1 * nilExp s (∑ j : Fin n, (z j) • (Y_L j).1)) := by
          rw [← nilLog_nilExp s (bch a (ev₀_equiv.symm z)).1
              (hpow0 _ (lieAlgEndA_le_dropN_one hα hs1 hs hX1 (bch a (ev₀_equiv.symm z)).2)),
              hbch_exp, hev_symm_eq, Submodule.coe_sum]
          rfl
        rw [hval]; rfl
      rw [hLa_eq]
      exact evalEndA.toContinuousLinearMap.contDiff.comp hlog_sm
    have hLa_tri : ∀ (i : Fin n) (z₁ z₂ : Fin n → ℝ),
        (∀ j : Fin n, j < i → z₁ j = z₂ j) → L_a z₁ i - z₁ i = L_a z₂ i - z₂ i := by
      intro i z₁ z₂ hagree
      have hformula : ∀ z : Fin n → ℝ,
          L_a z i - z i = ev₀_equiv (bch a (∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z j) • Y_L j)) i := by
        intro z
        rcases hsplit i z with ⟨hsum, hAge_drop, hAge_ev⟩
        let A_lt : L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z j) • Y_L j
        let A_ge : L := ∑ j ∈ Finset.univ.filter (fun j : Fin n => α i ≤ α j), (z j) • Y_L j
        have hdrop := bchOp_add_sub_mem_dropN hα hs1 (hα i) L
          (lieAlgEndA_le_dropN_one hα hs1 hs hX1) (lieAlgEndA_lieBracket hα hs1 hs hX1)
          a A_lt A_ge hAge_drop
        have hann := dropN_annihilate hα hdrop (Nat.lt_succ_self (α i)) (hs i)
          (Q := ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩) (mem_polyLe_X le_rfl)
        have hev0 : MvPolynomial.eval 0 (fromEndA hα s ((bch a (A_lt + A_ge)).1 - (bch a A_lt).1 - A_ge.1)
            ⟨MvPolynomial.X i, mem_polyLe_X (hs i)⟩).1 = 0 := by rw [hann]; simp
        simp only [map_sub, LinearMap.sub_apply, Submodule.coe_sub] at hev0
        have h1 := hev_eval0 (bch a (A_lt + A_ge)) i
        have h2 := hev_eval0 (bch a A_lt) i
        have h3 := hev_eval0 A_ge i
        dsimp only [L_a]
        rw [hsum, ← hAge_ev]
        linarith
      rw [hformula z₁, hformula z₂]
      have hsum_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z₁ j) • Y_L j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => α j < α i), (z₂ j) • Y_L j := by
        apply Finset.sum_congr rfl; intro j hj
        have hlt : α j < α i := (Finset.mem_filter.mp hj).2
        have hji : j < i := by
          by_contra hge
          have := hα_mono (not_lt.mp hge); omega
        rw [hagree j hji]
      rw [hsum_eq]
    have hLa_det : ∀ z, (fderiv ℝ L_a z).det = 1 :=
      (triangular_unit_det_and_inv L_a hLa_smooth hLa_tri).1
    have hTa_diff : Differentiable ℝ (T a) := fun y =>
      ((hφ_smooth.differentiable (by simp) _).comp y
        ((hLa_smooth.differentiable (by simp) _).comp y (hφ_inv_diff y)))
    have hTa_det : ∀ y, (fderiv ℝ (T a) y).det = 1 := by
      intro y
      have hd1 : HasFDerivAt (fun u => L_a (φ_inv u)) ((fderiv ℝ L_a (φ_inv y)).comp (fderiv ℝ φ_inv y)) y :=
        (hLa_smooth.differentiable (by simp) (φ_inv y)).hasFDerivAt.comp y (hφ_inv_diff y).hasFDerivAt
      have hd2 := (hφ_smooth.differentiable (by simp) (L_a (φ_inv y))).hasFDerivAt.comp y hd1
      have hcomp : φ ∘ (fun u => L_a (φ_inv u)) = T a := rfl
      rw [hcomp] at hd2
      rw [hd2.fderiv]
      change LinearMap.det (((fderiv ℝ φ (L_a (φ_inv y))).toLinearMap).comp
        (((fderiv ℝ L_a (φ_inv y)).toLinearMap).comp (fderiv ℝ φ_inv y).toLinearMap)) = 1
      rw [LinearMap.det_comp, LinearMap.det_comp]
      change (fderiv ℝ φ (L_a (φ_inv y))).det * ((fderiv ℝ L_a (φ_inv y)).det * (fderiv ℝ φ_inv y).det) = 1
      rw [hφ_det, hLa_det, hφ_inv_det]; ring
    have hTa_zero : T a 0 = φ (ev₀_equiv a) := by
      dsimp only [T]
      rw [hφ_inv_zero, ev₀_equiv.symm.map_zero, hbch_zero_right]
    have hTa_push : ∀ y j, fderiv ℝ (T a) y (X j y) = X j (T a y) := by
      intro y j
      let Vj : HomogPolySpace α s := ⟨X j, Submodule.mem_iSup_of_mem 1
        (Submodule.mem_iSup_of_mem (Finset.mem_Icc.mpr ⟨le_rfl, hs1⟩) (hX1 j))⟩
      let gj : L := e ⟨X j, Submodule.mem_sInf.mpr fun _S hS => hS.1 j⟩
      have hgj_val : gj.1 = vfToEndA hα s Vj := lieAlgEquivEndA_val hα hs1 hs hX1 _
      let w : L := ev₀_equiv.symm (φ_inv y)
      have hw_flow : flowA hα hs w.1 0 = y := by
        rw [← hφ_eq, hφ_inv_right]
      have hTaw_flow : flowA hα hs (bch a w).1 0 = T a y := by
        dsimp only [T, w]
        rw [hφ_eq, LinearEquiv.symm_apply_apply]
      have hflow_eq : ∀ (x : Fin n → ℝ) (τ : ℝ),
          flowA hα hs (τ • gj.1) x = flowPoly (τ • vfPoly hα s Vj) s x := fun x τ => by
        rw [hgj_val, ← map_smul, flowA_vfToEndA]
        congr 1; funext i; exact vfPoly_smul hα s τ Vj i
      have hconj : ∀ τ : ℝ, T a (flowPoly (τ • vfPoly hα s Vj) s y) =
          flowPoly (τ • vfPoly hα s Vj) s (T a y) := by
        intro τ
        rw [← hflow_eq y τ, ← hflow_eq (T a y) τ, ← hTaw_flow, ← hw_flow]
        have hsm : τ • gj.1 = (τ • gj).1 := rfl
        rw [hsm, ← hflowA_bch w (τ • gj) 0, ← hflowA_bch (bch a w) (τ • gj) 0]
        have hstep1 : flowA hα hs (bch w (τ • gj)).1 0 = φ (ev₀_equiv (bch w (τ • gj))) := by
          rw [hφ_eq, LinearEquiv.symm_apply_apply]
        rw [hstep1]
        dsimp only [T]
        rw [hφ_inv_left, LinearEquiv.symm_apply_apply, ← hbch_assoc, hφ_eq, LinearEquiv.symm_apply_apply]
      have hP : ∀ i, ∀ m ∈ (vfPoly hα s Vj i).support, wdeg α m + 1 ≤ α i :=
        fun i m hm => vfPoly_wdeg hα s Vj i hm
      have hflow0 : ∀ x, flowPoly ((0 : ℝ) • vfPoly hα s Vj) s x = x := fun x => by
        rw [← hflow_eq x 0, zero_smul, flowA_zero]
      have hd_base : ∀ x, HasDerivAt (fun τ : ℝ => flowPoly (τ • vfPoly hα s Vj) s x) (X j x) 0 := fun x => by
        have h := hasDerivAt_flowPoly hs hP x 0
        have heq : (fun i => MvPolynomial.eval (flowPoly ((0 : ℝ) • vfPoly hα s Vj) s x) (vfPoly hα s Vj i)) = X j x := by
          funext i; rw [hflow0, ← eval_vfPoly hα s Vj]
        exact h.congr_deriv heq
      have hTy : HasFDerivAt (T a) (fderiv ℝ (T a) y) (flowPoly ((0 : ℝ) • vfPoly hα s Vj) s y) := by
        rw [hflow0]; exact (hTa_diff y).hasFDerivAt
      have hd1 := hTy.comp_hasDerivAt 0 (hd_base y)
      have hd2 : HasDerivAt (fun τ : ℝ => flowPoly (τ • vfPoly hα s Vj) s (T a y)) (X j (T a y)) 0 :=
        hd_base (T a y)
      have hfun : (T a ∘ fun τ : ℝ => flowPoly (τ • vfPoly hα s Vj) s y) =
          fun τ => flowPoly (τ • vfPoly hα s Vj) s (T a y) := funext hconj
      rw [hfun] at hd1
      exact hd1.unique hd2
    have hTa_inv : ∀ y, T (-a) (T a y) = y := by
      intro y
      dsimp only [T]
      rw [hφ_inv_left, LinearEquiv.symm_apply_apply, ← hbch_assoc, hbch_neg_mul,
          hbch_zero_left, LinearEquiv.apply_symm_apply, hφ_inv_right]
    exact ⟨hTa_diff, hTa_det, hTa_zero, hTa_push, hTa_inv⟩
  -- Translation invariance of volume (ccBall X x r)
  have hvol_trans : ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
      MeasureTheory.volume (ccBall X x r) = MeasureTheory.volume (ccBall X 0 r) := by
    intro x r hr
    let a : L := ev₀_equiv.symm (φ_inv x)
    rcases hT_props a with ⟨hTa_diff, hTa_det, hTa_zero, hTa_push, hTa_inv⟩
    rcases hT_props (-a) with ⟨hTma_diff, _, _, hTma_push, hTma_inv⟩
    have hTa0_x : T a 0 = x := by
      rw [hTa_zero]
      simp only [a, LinearEquiv.apply_symm_apply, hφ_inv_right]
    have hTma_x : T (-a) x = 0 := by
      rw [← hTa0_x]; exact hTa_inv 0
    have hTa_inj : Function.Injective (T a) := fun y₁ y₂ h => by
      have := congr_arg (T (-a)) h
      rwa [hTa_inv y₁, hTa_inv y₂] at this
    have himg : T a '' ccBall X 0 r = ccBall X x r := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_ccBall_iff hr] at hz ⊢
        rcases hz with ⟨dur, hdur, hcurve⟩
        exact ⟨dur, hdur, by rw [← hTa0_x]; exact isSubunitCurve_map hTa_diff hTa_push hcurve⟩
      · intro hy
        refine ⟨T (-a) y, ?_, ?_⟩
        · rw [mem_ccBall_iff hr] at hy ⊢
          rcases hy with ⟨dur, hdur, hcurve⟩
          exact ⟨dur, hdur, by rw [← hTma_x]; exact isSubunitCurve_map hTma_diff hTma_push hcurve⟩
        · have h1 := hTma_inv y
          have hneg : - -a = a := Subtype.ext (neg_neg a.1)
          rwa [hneg] at h1
    rw [← himg]
    have hopen : IsOpen (ccBall X 0 r) := isOpen_ccBall hα hα_mono hs1 hs hX1 hH2 0 hr
    have h1 := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      MeasureTheory.volume hopen.measurableSet
      (fun z _ => (hTa_diff z).hasFDerivAt.hasFDerivWithinAt)
      (hTa_inj.injOn) (fun _ => 1)
    simp only [hTa_det, abs_one, ENNReal.ofReal_one, one_mul, MeasureTheory.setLIntegral_one] at h1
    exact h1
  -- Dilation scaling: volume (ccBall X 0 r) = r^Q * volume (ccBall X 0 1)
  have hvol_dil : ∀ r : ℝ, 0 < r →
      MeasureTheory.volume (ccBall X 0 r) =
        ENNReal.ofReal (r ^ (∑ i : Fin n, α i)) * MeasureTheory.volume (ccBall X 0 1) := by
    intro r hr
    rw [ccBall_zero_eq_dilation hX1 hr]
    have heq : dilation α r '' ccBall X 0 1 = (dilationCLM α r).toLinearMap '' ccBall X 0 1 := rfl
    rw [heq, MeasureTheory.Measure.addHaar_image_linearMap]
    have hdet_dil : LinearMap.det (dilationCLM α r).toLinearMap = r ^ (∑ i : Fin n, α i) := by
      let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        (dilationCLM α r).toLinearMap
      have hM : ∀ i j : Fin n, M i j = if i = j then r ^ α i else 0 := fun i j => by
        simp only [M, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
          ContinuousLinearMap.coe_coe, dilationCLM_apply, dilation]
        by_cases h : i = j
        · subst h; simp [Pi.single_eq_same]
        · simp [h]
      have hlt : M.IsLowerTriangular := fun i j hij => by
        have hij' : i < j := hij
        rw [hM, if_neg (ne_of_lt hij')]
      rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n))]
      change M.det = _
      rw [Matrix.det_of_isLowerTriangular M hlt]
      have hprod : ∏ i : Fin n, M i i = ∏ i : Fin n, r ^ α i :=
        Finset.prod_congr rfl fun i _ => by rw [hM, if_pos rfl]
      rw [hprod, Finset.prod_pow_eq_pow_sum]
    rw [hdet_dil, abs_of_pos (pow_pos hr _)]
  -- 0 < volume (ccBall X 0 1) < ⊤
  have hpos : 0 < MeasureTheory.volume (ccBall X 0 1) :=
    (isOpen_ccBall hα hα_mono hs1 hs hX1 hH2 0 zero_lt_one).measure_pos MeasureTheory.volume
      ⟨0, (mem_ccBall_iff zero_lt_one).mpr ⟨0, zero_lt_one, isSubunitCurve_refl X 0⟩⟩
  have hlt_top : MeasureTheory.volume (ccBall X 0 1) < ⊤ := by
    rcases ccBall_zero_bounded hα hα_mono hX1 with ⟨M, hM0, hM⟩
    let Cube : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-M) M
    have hsub : ccBall X 0 1 ⊆ Cube := fun y hy i _ => abs_le.mp (hM y hy i)
    have hvol_cube : MeasureTheory.volume Cube = ENNReal.ofReal ((2 * M) ^ n) := by
      rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
      simp_rw [Real.volume_Icc]
      have h2M : M - -M = 2 * M := by ring
      simp_rw [h2M, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by linarith : 0 ≤ 2 * M)]
    calc MeasureTheory.volume (ccBall X 0 1)
        ≤ MeasureTheory.volume Cube := MeasureTheory.measure_mono hsub
      _ = ENNReal.ofReal ((2 * M) ^ n) := hvol_cube
      _ < ⊤ := ENNReal.ofReal_lt_top
  let C : ℝ := (MeasureTheory.volume (ccBall X 0 1)).toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos hpos.ne' hlt_top.ne
  have hC_eq : ENNReal.ofReal C = MeasureTheory.volume (ccBall X 0 1) :=
    ENNReal.ofReal_toReal hlt_top.ne
  refine ⟨C, hC_pos, fun x r hr => ?_⟩
  rw [hvol_trans x r hr, hvol_dil r hr, ← hC_eq, ← ENNReal.ofReal_mul (pow_pos hr _).le, mul_comm]

end ForwardDirection

/-! ### Section 7: Converse direction (|B(x, r)| = C * r^Q implies N = n) -/

section ConverseDirection

lemma converse_direction {n m : ℕ} {α : Fin n → ℕ}
    (hα : ∀ i, 1 ≤ α i) (hα_mono : Monotone α)
    {s : ℕ} (hs1 : 1 ≤ s) (hs : ∀ i, α i ≤ s)
    {X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)} (hX1 : ∀ j, X j ∈ HomogVF α 1)
    (hH2 : Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v}) = n)
    (hvol : ∃ C : ℝ, 0 < C ∧
      ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
        MeasureTheory.volume (ccBall X x r) =
          ENNReal.ofReal (C * r ^ (∑ i : Fin n, α i))) :
    Module.finrank ℝ (lieAlg X) = n := by
  have : FiniteDimensional ℝ (HomogPolySpace α s) := finiteDimensional_homogPolySpace hα hs
  have : FiniteDimensional ℝ (lieAlg X) :=
    FiniteDimensional.of_injective (Submodule.inclusion (lieAlg_le_homogPolySpace hα hs1 hs hX1))
      (Submodule.inclusion_injective _)
  let ev₀ : lieAlg X →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun V => V.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange_eq : LinearMap.range ev₀ =
      Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v} := by
    have hset : ({v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v} : Set (Fin n → ℝ)) =
        (LinearMap.range ev₀ : Set (Fin n → ℝ)) := by
      ext v; simp [ev₀, LinearMap.mem_range]
    rw [hset, Submodule.span_eq]
  have hrange_fin : Module.finrank ℝ (LinearMap.range ev₀) = n := by rw [hrange_eq, hH2]
  have hrank_null := LinearMap.finrank_range_add_finrank_ker ev₀
  rw [hrange_fin] at hrank_null
  by_contra hne
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker ev₀) := by omega
  have hker_nontriv : LinearMap.ker ev₀ ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker_pos; omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv with ⟨⟨W_raw, hW_raw_alg⟩, hW_ker, hW_raw_ne⟩
  have hW_raw_zero : W_raw 0 = 0 := hW_ker
  have hW_raw_ne' : W_raw ≠ 0 := fun h0 => hW_raw_ne (Subtype.ext h0)
  -- Decompose W_raw into homogeneous components in lieAlg X ⊓ HomogVF α k
  have hW_sup : W_raw ∈ ⨆ k ∈ Finset.Icc 1 s, (lieAlg X ⊓ HomogVF α k) := by
    rwa [← lieAlg_eq_iSup_homog hα hs1 hs hX1]
  rcases (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hW_sup with ⟨f, hf_sum⟩
  have hex_nz : ∃ k ∈ Finset.Icc 1 s, (f k).1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hW_raw_ne'
    rw [← hf_sum]
    exact Finset.sum_eq_zero hall
  rcases hex_nz with ⟨k, hk_mem, hW_ne⟩
  let W : (Fin n → ℝ) → (Fin n → ℝ) := (f k).1
  have hW_alg : W ∈ lieAlg X := (f k).2.1
  have hW_hom : W ∈ HomogVF α k := (f k).2.2
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  -- Show W 0 = 0
  have hW_at_zero : W 0 = 0 := by
    funext i
    have hvan : ∀ k' ∈ Finset.Icc 1 s, k' ≠ α i → (f k').1 0 i = 0 := fun k' _ hne' => by
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact homogVF_coord_zero_at_zero_of_gt (f k').2.2 hlt
      · exact homogVF_coord_zero_of_lt hα (f k').2.2 hgt 0
    by_cases hki : k = α i
    · have hsum_i : W_raw 0 i = ∑ k' ∈ Finset.Icc 1 s, (f k').1 0 i := by
        rw [← hf_sum]; simp
      rw [Finset.sum_eq_single k] at hsum_i
      · dsimp only [W]; rw [← hsum_i, hW_raw_zero]
      · intro k' hk' hk'k; exact hvan k' hk' (by omega)
      · intro h; exact absurd hk_mem h
    · exact hvan k hk_mem hki
  -- Pick x₀ with W x₀ ≠ 0 and least index i₀ with W x₀ i₀ ≠ 0
  have hex_pt : ∃ x₀ : Fin n → ℝ, ∃ i : Fin n, W x₀ i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hW_ne; funext x i; exact hall x i
  rcases hex_pt with ⟨x₀, i_wit, hi_wit⟩
  let S_nz : Finset (Fin n) := Finset.univ.filter fun i : Fin n => W x₀ i ≠ 0
  have hS_nz : S_nz.Nonempty := ⟨i_wit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_wit⟩⟩
  let i₀ : Fin n := S_nz.min' hS_nz
  have hW_i₀_ne : W x₀ i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S_nz hS_nz)).2
  have hW_lt_zero : ∀ i : Fin n, i < i₀ → W x₀ i = 0 := by
    intro i hi
    by_contra hne'
    have hmem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
    have hle := Finset.min'_le S_nz i hmem
    exact not_le_of_gt hi hle
  have hk_lt_αi₀ : k < α i₀ := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
    · exact hW_i₀_ne (homogVF_coord_zero_of_lt hα hW_hom hlt x₀)
    · have h1 := homogVF_coord_const_of_eq hα hW_hom heq x₀
      rw [hW_at_zero] at h1
      exact hW_i₀_ne h1
  -- Swap column i₀ of the standard homogeneous basis with W
  rcases exists_homog_basis_at_zero hα hα_mono hs1 hs hX1 hH2 with
    ⟨Y, hY_alg, hY_hom, hY0, _⟩
  let Y' : Fin n → (Fin n → ℝ) → (Fin n → ℝ) := Function.update Y i₀ W
  let d : Fin n → ℕ := Function.update α i₀ k
  have hd_pos : ∀ j : Fin n, 1 ≤ d j := fun j => by
    by_cases h : j = i₀
    · subst h; simp [d, hk1]
    · simp [d, h, hα j]
  have hY'_alg : ∀ j : Fin n, Y' j ∈ lieAlg X := fun j => by
    by_cases h : j = i₀
    · subst h; simp [Y', hW_alg]
    · simp [Y', h, hY_alg j]
  have hY'_hom : ∀ j : Fin n, Y' j ∈ HomogVF α (d j) := fun j => by
    by_cases h : j = i₀
    · subst h; simp [Y', d, hW_hom]
    · simp [Y', d, h, hY_hom j]
  have hM_det : Matrix.det (fun i j : Fin n => Y' j x₀ i) ≠ 0 := by
    let M : Matrix (Fin n) (Fin n) ℝ := fun i j => Y' j x₀ i
    have hlt : M.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := hij
      change Y' j x₀ i = 0
      by_cases hj : j = i₀
      · subst hj; simp [Y', hW_lt_zero i hij']
      · simp only [Y', Function.update_of_ne hj]
        have hle : α i ≤ α j := hα_mono hij'.le
        rcases lt_or_eq_of_le hle with hlt' | heq
        · exact homogVF_coord_zero_of_lt hα (hY_hom j) hlt' x₀
        · rw [homogVF_coord_const_of_eq hα (hY_hom j) heq x₀, hY0 j, Pi.single_eq_of_ne (ne_of_lt hij')]
    change M.det ≠ 0
    rw [Matrix.det_of_isLowerTriangular M hlt]
    rw [Finset.prod_eq_single i₀]
    · change Y' i₀ x₀ i₀ ≠ 0; simpa [Y'] using hW_i₀_ne
    · intro j _ hji₀
      change Y' j x₀ j = 1
      simp only [Y', Function.update_of_ne hji₀]
      rw [homogVF_coord_const_of_eq hα (hY_hom j) rfl x₀, hY0 j, Pi.single_eq_same]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have hD_lt_Q : (∑ j : Fin n, d j) < ∑ j : Fin n, α j := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases h : j = i₀
      · subst h; simp [d]; exact hk_lt_αi₀.le
      · simp [d, h]
    · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
      simp [d, hk_lt_αi₀]
  -- Apply Master Volume Lower Bound at x₀ and contradict |B(x₀, r)| = C * r^Q as r -> 0+
  rcases (master_ccBall_nhds_and_volume_lower hα hs1 hs hX1 x₀ Y' d hd_pos hY'_alg hY'_hom hM_det).2 with
    ⟨c₁, r₁, hc₁_pos, hr₁_pos, hlow⟩
  rcases hvol with ⟨C, hC_pos, hvol_eq⟩
  let D : ℕ := ∑ j : Fin n, d j
  let Q : ℕ := ∑ j : Fin n, α j
  let r : ℝ := min r₁ (min (1 / 2) (c₁ / (2 * C)))
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min (by norm_num) (div_pos hc₁_pos (by linarith)))
  have hr_le_r1 : r ≤ r₁ := min_le_left _ _
  have hr_le_half : r ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_le_ratio : r ≤ c₁ / (2 * C) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hineq_enn : ENNReal.ofReal (c₁ * r ^ D) ≤ ENNReal.ofReal (C * r ^ Q) := by
    calc ENNReal.ofReal (c₁ * r ^ D)
        ≤ MeasureTheory.volume (ccBall X x₀ r) := hlow r ⟨hr_pos, hr_le_r1⟩
      _ = ENNReal.ofReal (C * r ^ Q) := hvol_eq x₀ r hr_pos
  have hineq : c₁ * r ^ D ≤ C * r ^ Q :=
    (ENNReal.ofReal_le_ofReal_iff (mul_pos hC_pos (pow_pos hr_pos Q)).le).mp hineq_enn
  have hrQ_le : r ^ Q ≤ r ^ D * r := by
    have h1 : r ^ Q ≤ r ^ (D + 1) :=
      pow_le_pow_of_le_one hr_pos.le (by linarith) (Nat.succ_le_of_lt hD_lt_Q)
    rwa [pow_succ] at h1
  have hCr : C * r ≤ c₁ / 2 := by
    have := mul_le_mul_of_nonneg_left hr_le_ratio hC_pos.le
    have hsimp : C * (c₁ / (2 * C)) = c₁ / 2 := by field_simp [hC_pos.ne']
    linarith
  have hfinal : c₁ * r ^ D ≤ (c₁ / 2) * r ^ D := by
    calc c₁ * r ^ D ≤ C * r ^ Q := hineq
      _ ≤ C * (r ^ D * r) := mul_le_mul_of_nonneg_left hrQ_le hC_pos.le
      _ = (C * r) * r ^ D := by ring
      _ ≤ (c₁ / 2) * r ^ D := mul_le_mul_of_nonneg_right hCr (pow_pos hr_pos D).le
  have hrD_pos : 0 < r ^ D := pow_pos hr_pos D
  nlinarith

end ConverseDirection

/-! ### Section 8: Main theorem -/

lemma main_proof :
    ∀ (n m : ℕ) (hn : 0 < n) (α : Fin n → ℕ),
      α ⟨0, hn⟩ = 1 →
      Monotone α →
      ∀ (X : Fin m → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ j : Fin m, ContDiff ℝ (⊤ : ℕ∞) (X j)) →
        (∀ (j : Fin m) (t : ℝ), 0 < t →
          ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
          ∀ x : Fin n → ℝ,
            applyVF (X j) (f ∘ dilation α t) x =
              t * applyVF (X j) f (dilation α t x)) →
        Module.finrank ℝ
          (Submodule.span ℝ {v : Fin n → ℝ | ∃ Y ∈ lieAlg X, Y 0 = v}) = n →
        (Module.finrank ℝ (lieAlg X) = n ↔
          ∃ C : ℝ, 0 < C ∧
            ∀ (x : Fin n → ℝ) (r : ℝ), 0 < r →
              MeasureTheory.volume (ccBall X x r) =
                ENNReal.ofReal (C * r ^ (∑ i : Fin n, α i))) := by
  intro n m hn α hα0 hα_mono X hX_smooth hH1 hH2
  have hα : ∀ i : Fin n, 1 ≤ α i := fun i => by
    rw [← hα0]; exact hα_mono (show (0 : ℕ) ≤ (i : ℕ) from Nat.zero_le _)
  let s : ℕ := α ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hs1 : 1 ≤ s := hα ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hs : ∀ i : Fin n, α i ≤ s := fun i =>
    hα_mono (show (i : ℕ) ≤ n - 1 by omega)
  have hX1 : ∀ j : Fin m, X j ∈ HomogVF α 1 := fun j =>
    mem_homogVF_one_of_H1 hX_smooth hH1 j
  constructor
  · exact forward_direction hα hα_mono hs1 hs hX1 hH2
  · exact converse_direction hα hα_mono hs1 hs hX1 hH2

end OMA.P_mo_396196

theorem OMA.solution : type_of% @OMA.S_mo_396196.main :=
  OMA.P_mo_396196.main_proof


