import OMAStatements.S_mo_335820

-- Disproof of MathOverflow 335820:
-- A cohomology associated to a (not necessarily integrable) distribution
-- (Hilbert 16th problem and dynamical Lefschetz trace formula 2)
-- Credit: @chenyangsu
-- Uses: #1683614 (contact counterexample blueprint on S^3 with irrational Reeb flow)

namespace OMA.P_mo_335820

open OMA.S_mo_335820 MeasureTheory Filter
open scoped Topology

/-! ### Part 1: Explicit irrational contact structure and Reeb flow on `S^3` -/

noncomputable def b : ℝ := Real.sqrt 2

lemma hb_pos : 0 < b := Real.sqrt_pos.mpr (by norm_num)
lemma hb_ne : b ≠ 0 := hb_pos.ne'
lemma hb_irrational : Irrational b := irrational_sqrt_two

def dot (p v : Eucl 4) : ℝ :=
  p 0 * v 0 + p 1 * v 1 + p 2 * v 2 + p 3 * v 3

def sqNorm (p : Eucl 4) : ℝ := dot p p

def S3 : Set (Eucl 4) := {p | sqNorm p = 1}

def r1 (p : Eucl 4) : ℝ := p 0 ^ 2 + p 1 ^ 2
def r2 (p : Eucl 4) : ℝ := p 2 ^ 2 + p 3 ^ 2

lemma sqNorm_eq (p : Eucl 4) : sqNorm p = r1 p + r2 p := by
  simp only [sqNorm, dot, r1, r2]; ring

lemma r1_nonneg (p : Eucl 4) : 0 ≤ r1 p := by
  unfold r1; positivity

lemma r2_nonneg (p : Eucl 4) : 0 ≤ r2 p := by
  unfold r2; positivity

def α1Fun (p v : Eucl 4) : ℝ := p 0 * v 1 - p 1 * v 0
def α2Fun (p v : Eucl 4) : ℝ := p 2 * v 3 - p 3 * v 2
noncomputable def θFun (p v : Eucl 4) : ℝ := α1Fun p v + b⁻¹ * α2Fun p v

lemma dot_comm (p v : Eucl 4) : dot p v = dot v p := by
  simp only [dot]; ring

lemma dot_add_right (p v w : Eucl 4) : dot p (v + w) = dot p v + dot p w := by
  simp only [dot, Pi.add_apply]; ring

lemma dot_add_left (p q v : Eucl 4) : dot (p + q) v = dot p v + dot q v := by
  simp only [dot, Pi.add_apply]; ring

lemma dot_sub_right (p v w : Eucl 4) : dot p (v - w) = dot p v - dot p w := by
  simp only [dot, Pi.sub_apply]; ring

lemma dot_sub_left (p q v : Eucl 4) : dot (p - q) v = dot p v - dot q v := by
  simp only [dot, Pi.sub_apply]; ring

lemma dot_smul_right (p : Eucl 4) (c : ℝ) (v : Eucl 4) : dot p (c • v) = c * dot p v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_smul_left (c : ℝ) (p v : Eucl 4) : dot (c • p) v = c * dot p v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]; ring

lemma dot_neg_right (p v : Eucl 4) : dot p (-v) = -dot p v := by
  simp only [dot, Pi.neg_apply]; ring

lemma dot_neg_left (p v : Eucl 4) : dot (-p) v = -dot p v := by
  simp only [dot, Pi.neg_apply]; ring

lemma dot_zero_right (p : Eucl 4) : dot p 0 = 0 := by
  simp [dot]

lemma θFun_add_right (p v w : Eucl 4) : θFun p (v + w) = θFun p v + θFun p w := by
  simp only [θFun, α1Fun, α2Fun, Pi.add_apply]; ring

lemma θFun_smul_right (p : Eucl 4) (c : ℝ) (v : Eucl 4) : θFun p (c • v) = c * θFun p v := by
  simp only [θFun, α1Fun, α2Fun, Pi.smul_apply, smul_eq_mul]; ring

lemma θFun_zero_right (p : Eucl 4) : θFun p 0 = 0 := by
  simp [θFun, α1Fun, α2Fun]

/-- The contact distribution `D_p = T_p S^3 ∩ ker θ_p`. -/
noncomputable def D (p : Eucl 4) : Submodule ℝ (Eucl 4) where
  carrier := {v | dot p v = 0 ∧ θFun p v = 0}
  zero_mem' := ⟨dot_zero_right p, θFun_zero_right p⟩
  add_mem' := by
    intro v w hv hw
    exact ⟨by rw [dot_add_right, hv.1, hw.1, add_zero],
      by rw [θFun_add_right, hv.2, hw.2, add_zero]⟩
  smul_mem' := by
    intro c v hv
    exact ⟨by rw [dot_smul_right, hv.1, mul_zero],
      by rw [θFun_smul_right, hv.2, mul_zero]⟩

/-- Reeb vector field `X` and global quaternion-projected frame `V1, V2` of `D`. -/
noncomputable def X (p : Eucl 4) : Eucl 4 :=
  ![-p 1, p 0, -b * p 3, b * p 2]

def J (p : Eucl 4) : Eucl 4 :=
  ![-p 2, p 3, p 0, -p 1]

def K (p : Eucl 4) : Eucl 4 :=
  ![-p 3, -p 2, p 1, p 0]

noncomputable def V1 (p : Eucl 4) : Eucl 4 := J p - θFun p (J p) • X p
noncomputable def V2 (p : Eucl 4) : Eucl 4 := K p - θFun p (K p) • X p

noncomputable def Δ (p : Eucl 4) : ℝ := 2 * r2 p + 2 * b⁻¹ * r1 p
noncomputable def Δtilde (p : Eucl 4) : ℝ := Δ p + (1 - sqNorm p) ^ 2

lemma dot_X (p : Eucl 4) : dot p (X p) = 0 := by
  simp only [dot, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma dot_J (p : Eucl 4) : dot p (J p) = 0 := by
  simp only [dot, J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma dot_K (p : Eucl 4) : dot p (K p) = 0 := by
  simp only [dot, K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma dot_V1 (p : Eucl 4) : dot p (V1 p) = 0 := by
  simp only [V1, dot_sub_right, dot_smul_right, dot_J, dot_X, mul_zero, sub_zero]

lemma dot_V2 (p : Eucl 4) : dot p (V2 p) = 0 := by
  simp only [V2, dot_sub_right, dot_smul_right, dot_K, dot_X, mul_zero, sub_zero]

lemma θFun_X (p : Eucl 4) : θFun p (X p) = sqNorm p := by
  simp only [θFun, α1Fun, α2Fun, X, sqNorm, dot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hb_ne]
  ring

lemma θFun_V1 {p : Eucl 4} (hp : p ∈ S3) : θFun p (V1 p) = 0 := by
  have hX : θFun p (X p) = 1 := by rw [θFun_X, hp]
  simp only [V1, sub_eq_add_neg, θFun_add_right, ← neg_smul, θFun_smul_right, hX]
  ring

lemma θFun_V2 {p : Eucl 4} (hp : p ∈ S3) : θFun p (V2 p) = 0 := by
  have hX : θFun p (X p) = 1 := by rw [θFun_X, hp]
  simp only [V2, sub_eq_add_neg, θFun_add_right, ← neg_smul, θFun_smul_right, hX]
  ring

lemma V1_mem_D {p : Eucl 4} (hp : p ∈ S3) : V1 p ∈ D p := ⟨dot_V1 p, θFun_V1 hp⟩
lemma V2_mem_D {p : Eucl 4} (hp : p ∈ S3) : V2 p ∈ D p := ⟨dot_V2 p, θFun_V2 hp⟩

lemma Δ_pos {p : Eucl 4} (hp : p ∈ S3) : 0 < Δ p := by
  have h1 : r1 p + r2 p = 1 := by rw [← sqNorm_eq]; exact hp
  have hr1 : 0 ≤ r1 p := r1_nonneg p
  have hr2 : 0 ≤ r2 p := r2_nonneg p
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb_pos
  unfold Δ
  by_cases h : r1 p = 0
  · have hr2' : r2 p = 1 := by linarith
    rw [h, hr2']; positivity
  · have hr1' : 0 < r1 p := lt_of_le_of_ne hr1 (Ne.symm h)
    nlinarith

lemma Δtilde_pos (p : Eucl 4) : 0 < Δtilde p := by
  unfold Δtilde Δ
  have hr1 : 0 ≤ r1 p := r1_nonneg p
  have hr2 : 0 ≤ r2 p := r2_nonneg p
  have hbi : 0 < b⁻¹ := inv_pos.mpr hb_pos
  by_cases h0 : r1 p + r2 p = 0
  · have hsq : sqNorm p = 0 := by rw [sqNorm_eq, h0]
    rw [hsq]
    have h1 : r1 p = 0 := by linarith
    have h2 : r2 p = 0 := by linarith
    rw [h1, h2]; norm_num
  · have hpos : 0 < r1 p + r2 p := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have hΔ : 0 < 2 * r2 p + 2 * b⁻¹ * r1 p := by
      by_cases h1 : r1 p = 0
      · rw [h1]; linarith
      · have : 0 < r1 p := lt_of_le_of_ne hr1 (Ne.symm h1)
        nlinarith
    have hsq : 0 ≤ (1 - sqNorm p) ^ 2 := sq_nonneg _
    linarith

lemma Δtilde_eq_on_S3 {p : Eucl 4} (hp : p ∈ S3) : Δtilde p = Δ p := by
  have : sqNorm p = 1 := hp
  simp [Δtilde, this]

/-- Converting a smooth 1-covector field `Eucl 4 → (Eucl 4 →L[ℝ] ℝ)` to a `Form 4 1`. -/
noncomputable def ofSubsingletonCLM :
    (Eucl 4 →L[ℝ] ℝ) →L[ℝ] (Eucl 4 [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => ContinuousAlternatingMap.ofSubsingleton ℝ (Eucl 4) ℝ (0 : Fin 1) L
      map_add' := fun L₁ L₂ => by ext v; simp
      map_smul' := fun c L => by ext v; simp }

noncomputable def oneFormOfCLM (L : Eucl 4 → (Eucl 4 →L[ℝ] ℝ)) : Form 4 1 :=
  fun p => ofSubsingletonCLM (L p)

lemma oneFormOfCLM_apply (L : Eucl 4 → (Eucl 4 →L[ℝ] ℝ)) (p : Eucl 4) (v : Fin 1 → Eucl 4) :
    oneFormOfCLM L p v = L p (v 0) := rfl

lemma contDiff_oneFormOfCLM {L : Eucl 4 → (Eucl 4 →L[ℝ] ℝ)}
    (hL : ContDiff ℝ (⊤ : ℕ∞) L) : ContDiff ℝ (⊤ : ℕ∞) (oneFormOfCLM L) :=
  ofSubsingletonCLM.contDiff.comp hL

noncomputable def proj4 (i : Fin 4) : Eucl 4 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) i

noncomputable def α1CLM (p : Eucl 4) : Eucl 4 →L[ℝ] ℝ :=
  p 0 • proj4 1 - p 1 • proj4 0

noncomputable def α2CLM (p : Eucl 4) : Eucl 4 →L[ℝ] ℝ :=
  p 2 • proj4 3 - p 3 • proj4 2

noncomputable def θCLM (p : Eucl 4) : Eucl 4 →L[ℝ] ℝ :=
  α1CLM p + b⁻¹ • α2CLM p

noncomputable def α1Form : Form 4 1 := oneFormOfCLM α1CLM
noncomputable def α2Form : Form 4 1 := oneFormOfCLM α2CLM
noncomputable def θForm : Form 4 1 := oneFormOfCLM θCLM

lemma α1Form_apply (p : Eucl 4) (v : Fin 1 → Eucl 4) :
    α1Form p v = α1Fun p (v 0) := by
  simp [α1Form, oneFormOfCLM_apply, α1CLM, proj4, α1Fun]

lemma α2Form_apply (p : Eucl 4) (v : Fin 1 → Eucl 4) :
    α2Form p v = α2Fun p (v 0) := by
  simp [α2Form, oneFormOfCLM_apply, α2CLM, proj4, α2Fun]

lemma θForm_apply (p : Eucl 4) (v : Fin 1 → Eucl 4) :
    θForm p v = θFun p (v 0) := by
  simp [θForm, oneFormOfCLM_apply, θCLM, α1CLM, α2CLM, proj4, θFun, α1Fun, α2Fun]

lemma contDiff_coord (i : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Eucl 4 => p i) :=
  (proj4 i).contDiff

lemma contDiff_α1CLM : ContDiff ℝ (⊤ : ℕ∞) α1CLM :=
  ((contDiff_coord 0).smul contDiff_const).sub ((contDiff_coord 1).smul contDiff_const)

lemma contDiff_α2CLM : ContDiff ℝ (⊤ : ℕ∞) α2CLM :=
  ((contDiff_coord 2).smul contDiff_const).sub ((contDiff_coord 3).smul contDiff_const)

lemma contDiff_θCLM : ContDiff ℝ (⊤ : ℕ∞) θCLM :=
  contDiff_α1CLM.add (contDiff_α2CLM.const_smul b⁻¹)

lemma contDiff_α1Form : ContDiff ℝ (⊤ : ℕ∞) α1Form := contDiff_oneFormOfCLM contDiff_α1CLM
lemma contDiff_α2Form : ContDiff ℝ (⊤ : ℕ∞) α2Form := contDiff_oneFormOfCLM contDiff_α2CLM
lemma contDiff_θForm : ContDiff ℝ (⊤ : ℕ∞) θForm := contDiff_oneFormOfCLM contDiff_θCLM

lemma contDiff_eucl4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Eucl 4} (h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x 0))
    (h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x 1))
    (h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x 2))
    (h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x 3)) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma eucl4_eq_sum_single (u : Eucl 4) :
    u = ∑ i : Fin 4, u i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma contDiff_form1_apply {ω : Form 4 1} {W : Eucl 4 → Eucl 4}
    (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (hW : ContDiff ℝ (⊤ : ℕ∞) W) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ω x ![W x]) := by
  have heq : (fun x => ω x ![W x]) =
      fun x => ∑ i : Fin 4, W x i * ω x ![Pi.single i (1 : ℝ)] := by
    ext x
    conv_lhs => rw [eucl4_eq_sum_single (W x)]
    have hsum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → Eucl 4),
        ω x ![∑ i ∈ s, f i] = ∑ i ∈ s, ω x ![f i] := by
      intro s f
      induction s using Finset.cons_induction with
      | empty =>
        simpa using (ω x).toAlternatingMap.map_vecCons_smul ![] (0 : ℝ) 0
      | cons a s' has ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hadd := (ω x).toAlternatingMap.map_vecCons_add ![] (f a) (∑ i ∈ s', f i)
        simpa [ih] using hadd
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa using (ω x).toAlternatingMap.map_vecCons_smul ![] (W x i) (Pi.single i (1 : ℝ))
  rw [heq]
  refine ContDiff.sum fun i _ => ((proj4 i).contDiff.comp hW).mul ?_
  exact (ContinuousAlternatingMap.apply ℝ (Eucl 4) ℝ ![Pi.single i (1 : ℝ)]).contDiff.comp hω

lemma contDiff_form2_apply {ω : Form 4 2} {U W : Eucl 4 → Eucl 4}
    (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hW : ContDiff ℝ (⊤ : ℕ∞) W) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => ω x ![U x, W x]) := by
  have haddL : ∀ (x : Eucl 4) (u₁ u₂ w : Eucl 4),
      ω x ![u₁ + u₂, w] = ω x ![u₁, w] + ω x ![u₂, w] := fun x u₁ u₂ w => by
    simpa using (ω x).toAlternatingMap.map_vecCons_add ![w] u₁ u₂
  have hsmulL : ∀ (x : Eucl 4) (c : ℝ) (u w : Eucl 4),
      ω x ![c • u, w] = c * ω x ![u, w] := fun x c u w => by
    simpa using (ω x).toAlternatingMap.map_vecCons_smul ![w] c u
  have hswap : ∀ (x : Eucl 4) (u w : Eucl 4), ω x ![w, u] = -ω x ![u, w] := by
    intro x u w
    have h := (ω x).map_swap (i := (0 : Fin 2)) (j := (1 : Fin 2)) ![u, w] (by decide)
    have hsw : ![u, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, u] := by
      ext i; fin_cases i <;> rfl
    rwa [hsw] at h
  have haddR : ∀ (x : Eucl 4) (u w₁ w₂ : Eucl 4),
      ω x ![u, w₁ + w₂] = ω x ![u, w₁] + ω x ![u, w₂] := fun x u w₁ w₂ => by
    rw [hswap, haddL, hswap x w₁ u, hswap x w₂ u]; ring
  have hsmulR : ∀ (x : Eucl 4) (c : ℝ) (u w : Eucl 4),
      ω x ![u, c • w] = c * ω x ![u, w] := fun x c u w => by
    rw [hswap, hsmulL, hswap x w u]; ring
  have hsumL : ∀ (x : Eucl 4) (s : Finset (Fin 4)) (f : Fin 4 → Eucl 4) (w : Eucl 4),
      ω x ![∑ i ∈ s, f i, w] = ∑ i ∈ s, ω x ![f i, w] := by
    intro x s f w
    induction s using Finset.cons_induction with
    | empty => simpa using hsmulL x 0 0 w
    | cons a s' has ih => rw [Finset.sum_cons, Finset.sum_cons, haddL, ih]
  have hsumR : ∀ (x : Eucl 4) (u : Eucl 4) (s : Finset (Fin 4)) (f : Fin 4 → Eucl 4),
      ω x ![u, ∑ j ∈ s, f j] = ∑ j ∈ s, ω x ![u, f j] := by
    intro x u s f
    induction s using Finset.cons_induction with
    | empty => simpa using hsmulR x 0 u 0
    | cons a s' has ih => rw [Finset.sum_cons, Finset.sum_cons, haddR, ih]
  have heq : (fun x => ω x ![U x, W x]) =
      fun x => ∑ i : Fin 4, ∑ j : Fin 4,
        (U x i * W x j) * ω x ![Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)] := by
    ext x
    conv_lhs => rw [eucl4_eq_sum_single (U x), eucl4_eq_sum_single (W x)]
    rw [hsumL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsumR]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmulL, hsmulR]; ring
  rw [heq]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (((proj4 i).contDiff.comp hU).mul ((proj4 j).contDiff.comp hW)).mul ?_
  exact (ContinuousAlternatingMap.apply ℝ (Eucl 4) ℝ
    ![Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)]).contDiff.comp hω

lemma contDiff_X : ContDiff ℝ (⊤ : ℕ∞) X := by
  apply contDiff_eucl4
  · simpa [X] using (contDiff_coord 1).neg
  · simpa [X] using contDiff_coord 0
  · simpa [X] using (contDiff_const.mul (contDiff_coord 3)).neg
  · simpa [X] using contDiff_const.mul (contDiff_coord 2)

lemma contDiff_J : ContDiff ℝ (⊤ : ℕ∞) J := by
  apply contDiff_eucl4
  · simpa [J] using (contDiff_coord 2).neg
  · simpa [J] using contDiff_coord 3
  · simpa [J] using contDiff_coord 0
  · simpa [J] using (contDiff_coord 1).neg

lemma contDiff_K : ContDiff ℝ (⊤ : ℕ∞) K := by
  apply contDiff_eucl4
  · simpa [K] using (contDiff_coord 3).neg
  · simpa [K] using (contDiff_coord 2).neg
  · simpa [K] using contDiff_coord 1
  · simpa [K] using contDiff_coord 0

lemma contDiff_θFun_comp {W : Eucl 4 → Eucl 4} (hW : ContDiff ℝ (⊤ : ℕ∞) W) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => θFun p (W p)) := by
  have hw : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun p => W p i) :=
    fun i => (proj4 i).contDiff.comp hW
  unfold θFun α1Fun α2Fun
  exact ((contDiff_coord 0).mul (hw 1) |>.sub ((contDiff_coord 1).mul (hw 0))).add
    (contDiff_const.mul ((contDiff_coord 2).mul (hw 3) |>.sub ((contDiff_coord 3).mul (hw 2))))

lemma contDiff_V1 : ContDiff ℝ (⊤ : ℕ∞) V1 :=
  contDiff_J.sub ((contDiff_θFun_comp contDiff_J).smul contDiff_X)

lemma contDiff_V2 : ContDiff ℝ (⊤ : ℕ∞) V2 :=
  contDiff_K.sub ((contDiff_θFun_comp contDiff_K).smul contDiff_X)

lemma contDiff_r1 : ContDiff ℝ (⊤ : ℕ∞) r1 :=
  ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)

lemma contDiff_r2 : ContDiff ℝ (⊤ : ℕ∞) r2 :=
  ((contDiff_coord 2).pow 2).add ((contDiff_coord 3).pow 2)

lemma contDiff_sqNorm : ContDiff ℝ (⊤ : ℕ∞) sqNorm := by
  have : sqNorm = fun p => r1 p + r2 p := funext sqNorm_eq
  rw [this]
  exact contDiff_r1.add contDiff_r2

lemma contDiff_Δtilde : ContDiff ℝ (⊤ : ℕ∞) Δtilde := by
  unfold Δtilde Δ
  exact ((contDiff_const.mul contDiff_r2).add (contDiff_const.mul contDiff_r1)).add
    ((contDiff_const.sub contDiff_sqNorm).pow 2)

/-- The irrational rotation flow `φ t`. -/
noncomputable def φ (t : ℝ) (p : Eucl 4) : Eucl 4 :=
  ![Real.cos t * p 0 - Real.sin t * p 1,
    Real.sin t * p 0 + Real.cos t * p 1,
    Real.cos (b * t) * p 2 - Real.sin (b * t) * p 3,
    Real.sin (b * t) * p 2 + Real.cos (b * t) * p 3]

noncomputable def φLM (t : ℝ) : Eucl 4 →ₗ[ℝ] Eucl 4 where
  toFun := φ t
  map_add' := fun p q => by
    ext i; fin_cases i <;> simp [φ] <;> ring
  map_smul' := fun c p => by
    ext i; fin_cases i <;> simp [φ] <;> ring

noncomputable def φCLM (t : ℝ) : Eucl 4 →L[ℝ] Eucl 4 :=
  (φLM t).toContinuousLinearMap

lemma φCLM_apply (t : ℝ) (p : Eucl 4) : φCLM t p = φ t p := rfl

lemma fderiv_φ (t : ℝ) (p : Eucl 4) : fderiv ℝ (φ t) p = φCLM t := by
  change fderiv ℝ (φCLM t) p = φCLM t
  exact (φCLM t).fderiv

lemma φ_zero (p : Eucl 4) : φ 0 p = p := by
  ext i; fin_cases i <;> simp [φ]

lemma φ_add (s t : ℝ) (p : Eucl 4) : φ (s + t) p = φ s (φ t p) := by
  ext i
  fin_cases i <;>
    simp [φ, mul_add, Real.cos_add, Real.sin_add] <;> ring

lemma dot_φ (t : ℝ) (p v : Eucl 4) : dot (φ t p) (φ t v) = dot p v := by
  have hc1 := Real.cos_sq_add_sin_sq t
  have hc2 := Real.cos_sq_add_sin_sq (b * t)
  simp only [dot, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (Real.cos t * p 0 - Real.sin t * p 1) * (Real.cos t * v 0 - Real.sin t * v 1) +
        (Real.sin t * p 0 + Real.cos t * p 1) * (Real.sin t * v 0 + Real.cos t * v 1) +
        (Real.cos (b * t) * p 2 - Real.sin (b * t) * p 3) *
          (Real.cos (b * t) * v 2 - Real.sin (b * t) * v 3) +
        (Real.sin (b * t) * p 2 + Real.cos (b * t) * p 3) *
          (Real.sin (b * t) * v 2 + Real.cos (b * t) * v 3)
      = (Real.cos t ^ 2 + Real.sin t ^ 2) * (p 0 * v 0 + p 1 * v 1) +
        (Real.cos (b * t) ^ 2 + Real.sin (b * t) ^ 2) * (p 2 * v 2 + p 3 * v 3) := by ring
    _ = p 0 * v 0 + p 1 * v 1 + p 2 * v 2 + p 3 * v 3 := by rw [hc1, hc2]; ring

lemma r1_φ (t : ℝ) (p : Eucl 4) : r1 (φ t p) = r1 p := by
  have hc1 := Real.cos_sq_add_sin_sq t
  simp only [r1, φ, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (Real.cos t * p 0 - Real.sin t * p 1) ^ 2 + (Real.sin t * p 0 + Real.cos t * p 1) ^ 2
      = (Real.cos t ^ 2 + Real.sin t ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by ring
    _ = p 0 ^ 2 + p 1 ^ 2 := by rw [hc1, one_mul]

lemma α1Fun_φ (t : ℝ) (p v : Eucl 4) : α1Fun (φ t p) (φ t v) = α1Fun p v := by
  have hc1 := Real.cos_sq_add_sin_sq t
  simp only [α1Fun, φ, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc (Real.cos t * p 0 - Real.sin t * p 1) * (Real.sin t * v 0 + Real.cos t * v 1) -
        (Real.sin t * p 0 + Real.cos t * p 1) * (Real.cos t * v 0 - Real.sin t * v 1)
      = (Real.cos t ^ 2 + Real.sin t ^ 2) * (p 0 * v 1 - p 1 * v 0) := by ring
    _ = p 0 * v 1 - p 1 * v 0 := by rw [hc1, one_mul]

lemma α2Fun_φ (t : ℝ) (p v : Eucl 4) : α2Fun (φ t p) (φ t v) = α2Fun p v := by
  have hc2 := Real.cos_sq_add_sin_sq (b * t)
  simp only [α2Fun, φ, Matrix.cons_val]
  calc (Real.cos (b * t) * p 2 - Real.sin (b * t) * p 3) *
          (Real.sin (b * t) * v 2 + Real.cos (b * t) * v 3) -
        (Real.sin (b * t) * p 2 + Real.cos (b * t) * p 3) *
          (Real.cos (b * t) * v 2 - Real.sin (b * t) * v 3)
      = (Real.cos (b * t) ^ 2 + Real.sin (b * t) ^ 2) * (p 2 * v 3 - p 3 * v 2) := by ring
    _ = p 2 * v 3 - p 3 * v 2 := by rw [hc2, one_mul]

lemma θFun_φ (t : ℝ) (p v : Eucl 4) : θFun (φ t p) (φ t v) = θFun p v := by
  simp only [θFun, α1Fun_φ, α2Fun_φ]

lemma φ_mem_S3 (t : ℝ) {p : Eucl 4} (hp : p ∈ S3) : φ t p ∈ S3 := by
  change sqNorm (φ t p) = 1
  unfold sqNorm
  rw [dot_φ]
  exact hp

/-! ### Part 2: `S^3` is a closed smooth connected submanifold with tangent space `{v | dot p v = 0}` -/

lemma isClosed_S3 : IsClosed S3 :=
  isClosed_eq contDiff_sqNorm.continuous continuous_const

lemma isCompact_S3 : IsCompact S3 := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_S3 ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  have hsq : p i ^ 2 ≤ 1 := by
    have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
      have : sqNorm p = 1 := hp
      simpa [sqNorm, dot, sq] using this
    fin_cases i <;> dsimp <;>
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  nlinarith [sq_abs (p i), abs_nonneg (p i)]

def e0 : Eucl 4 := ![1, 0, 0, 0]
def e1 : Eucl 4 := ![0, 1, 0, 0]
def e2 : Eucl 4 := ![0, 0, 1, 0]

lemma e0_mem_S3 : e0 ∈ S3 := by
  change sqNorm e0 = 1; simp [sqNorm, dot, e0]

lemma e1_mem_S3 : e1 ∈ S3 := by
  change sqNorm e1 = 1; simp [sqNorm, dot, e1]

lemma e2_mem_S3 : e2 ∈ S3 := by
  change sqNorm e2 = 1; simp [sqNorm, dot, e2]

lemma dot_e0_e1 : dot e0 e1 = 0 := by
  simp [dot, e0, e1]

lemma greatCircle_mem_S3 {p w : Eucl 4} (hp : p ∈ S3) (hw : w ∈ S3) (hdot : dot p w = 0)
    (t : ℝ) : Real.cos t • p + Real.sin t • w ∈ S3 := by
  change sqNorm (Real.cos t • p + Real.sin t • w) = 1
  have h1 : dot p p = 1 := hp
  have h2 : dot w w = 1 := hw
  have hc := Real.cos_sq_add_sin_sq t
  unfold sqNorm
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_comm w p,
    hdot, h1, h2]
  nlinarith

lemma eq_zero_of_sqNorm_eq_zero {u : Eucl 4} (h : sqNorm u = 0) : u = 0 := by
  have hsum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
    simpa [sqNorm, dot, sq] using h
  ext i
  fin_cases i <;> dsimp <;>
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]

lemma exists_greatCircle_from_e0 {p : Eucl 4} (hp : p ∈ S3) :
    ∃ (w : Eucl 4) (θ : ℝ), w ∈ S3 ∧ dot e0 w = 0 ∧
      Real.cos θ • e0 + Real.sin θ • w = p := by
  by_cases hneg : p = -e0
  · subst hneg
    exact ⟨e1, Real.pi, e1_mem_S3, dot_e0_e1, by simp⟩
  · by_cases heq : p = e0
    · subst heq
      exact ⟨e1, 0, e1_mem_S3, dot_e0_e1, by simp⟩
    · set c : ℝ := dot p e0
      set u : Eucl 4 := p - c • e0
      have hdot_u : dot e0 u = 0 := by
        have he0 : dot e0 e0 = 1 := e0_mem_S3
        simp only [u, c, dot_sub_right, dot_smul_right, dot_comm e0 p, he0]
        ring
      have hsq_u : sqNorm u = 1 - c ^ 2 := by
        have h1 : dot p p = 1 := hp
        have h2 : dot e0 e0 = 1 := e0_mem_S3
        have h3 : dot p e0 = c := rfl
        unfold sqNorm u
        simp only [dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, dot_comm e0 p,
          h1, h2, h3]
        ring
      have hu_pos : 0 < sqNorm u := by
        have hge : 0 ≤ sqNorm u := by rw [sqNorm_eq]; linarith [r1_nonneg u, r2_nonneg u]
        refine lt_of_le_of_ne hge (fun h0 => ?_)
        have hc2 : c ^ 2 = 1 := by linarith
        have hu0 : u = 0 := eq_zero_of_sqNorm_eq_zero h0.symm
        have hpe : p = c • e0 := sub_eq_zero.mp hu0
        rcases sq_eq_one_iff.mp hc2 with hc1 | hc1
        · exact heq (by rw [hpe, hc1, one_smul])
        · exact hneg (by rw [hpe, hc1, neg_one_smul])
      set s : ℝ := Real.sqrt (sqNorm u)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
      set w : Eucl 4 := s⁻¹ • u
      have hw_S3 : w ∈ S3 := by
        change sqNorm w = 1
        unfold sqNorm w
        rw [dot_smul_left, dot_smul_right]
        have hsq : s * s = sqNorm u := Real.mul_self_sqrt hu_pos.le
        change s⁻¹ * (s⁻¹ * sqNorm u) = 1
        rw [← hsq]; field_simp [hs_pos.ne']
      have hdot_w : dot e0 w = 0 := by simp [w, dot_smul_right, hdot_u]
      have hc_le : |c| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith [hu_pos, hsq_u]
      refine ⟨w, Real.arccos c, hw_S3, hdot_w, ?_⟩
      rw [Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2, Real.sin_arccos, ← hsq_u]
      change c • e0 + s • (s⁻¹ • u) = p
      rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      simp [u]

lemma joinedIn_e0 {p : Eucl 4} (hp : p ∈ S3) : JoinedIn S3 e0 p := by
  rcases exists_greatCircle_from_e0 hp with ⟨w, θ, hw, hdot, hpeq⟩
  let γ : Path e0 p :=
    { toFun := fun t => Real.cos (θ * (t : ℝ)) • e0 + Real.sin (θ * (t : ℝ)) • w
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simpa using hpeq }
  exact ⟨γ, fun t => greatCircle_mem_S3 e0_mem_S3 hw hdot _⟩

lemma isConnected_S3 : IsConnected S3 := by
  have hpc : IsPathConnected S3 := ⟨e0, e0_mem_S3, fun {p} hp => joinedIn_e0 hp⟩
  exact hpc.isConnected

lemma hasFDerivAt_sqNorm (p : Eucl 4) :
    HasFDerivAt sqNorm
      ((2 : ℝ) • (p 0 • proj4 0 + p 1 • proj4 1 + p 2 • proj4 2 + p 3 • proj4 3)) p := by
  have hc : ∀ i : Fin 4, HasFDerivAt (fun q : Eucl 4 => q i ^ 2) ((2 * p i) • proj4 i) p := by
    intro i
    have h := ((proj4 i).hasFDerivAt (x := p)).pow 2
    have hL : (2 * p i) • proj4 i = ((2 : ℕ) • (proj4 i) p ^ (2 - 1)) • proj4 i := by
      ext v; simp [proj4]
    rw [hL]
    exact h
  have hsum : sqNorm = fun q : Eucl 4 => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
    ext q; simp [sqNorm, dot, sq]
  rw [hsum]
  have h4 := (((hc 0).fun_add (hc 1)).fun_add (hc 2)).fun_add (hc 3)
  have hL : (2 : ℝ) • (p 0 • proj4 0 + p 1 • proj4 1 + p 2 • proj4 2 + p 3 • proj4 3) =
      (((2 * p 0) • proj4 0 + (2 * p 1) • proj4 1) + (2 * p 2) • proj4 2) + (2 * p 3) • proj4 3 := by
    ext v; simp [proj4]; ring
  rw [hL]
  exact h4

lemma isClosedSmoothSubmanifold_S3 : IsClosedSmoothSubmanifold (m := 3) (c := 1) S3 := by
  refine ⟨isCompact_S3, ⟨e0, e0_mem_S3⟩, isConnected_S3, fun p hp => ?_⟩
  refine ⟨Set.univ, isOpen_univ, trivial, fun q _ => sqNorm q - 1, ?_, ?_, ?_⟩
  · rw [contDiff_pi]; intro _; exact contDiff_sqNorm.sub contDiff_const
  · intro q _
    constructor
    · intro hq; ext _; exact sub_eq_zero.mpr hq
    · intro hq; exact sub_eq_zero.mp (congr_fun hq 0)
  · intro y
    refine ⟨(y 0 / 2) • p, ?_⟩
    have hF : HasFDerivAt (fun q : Eucl 4 => (fun _ : Fin 1 => sqNorm q - 1))
        (ContinuousLinearMap.pi fun _ : Fin 1 =>
          (2 : ℝ) • (p 0 • proj4 0 + p 1 • proj4 1 + p 2 • proj4 2 + p 3 • proj4 3)) p := by
      rw [hasFDerivAt_pi]
      intro _
      have hsub := (hasFDerivAt_sqNorm p).fun_sub (hasFDerivAt_const (1 : ℝ) p)
      simpa using hsub
    rw [hF.fderiv]
    ext i
    fin_cases i
    dsimp
    simp only [smul_apply, add_apply, proj4, ContinuousLinearMap.proj_apply,
      Pi.smul_apply, smul_eq_mul]
    have h1 : p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 = 1 := hp
    have hcalc : 2 * (p 0 * (y 0 / 2 * p 0) + p 1 * (y 0 / 2 * p 1) +
        p 2 * (y 0 / 2 * p 2) + p 3 * (y 0 / 2 * p 3)) =
        y 0 * (p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3) := by ring
    rw [hcalc, h1, mul_one]

lemma tangentSet_S3 {p : Eucl 4} (hp : p ∈ S3) :
    tangentSet S3 p = {v | dot p v = 0} := by
  ext v
  constructor
  · rintro ⟨γ, hγ, hγM, hγ0, hγ'⟩
    have hconst : (sqNorm ∘ γ) = fun _ => (1 : ℝ) := funext fun t => hγM t
    have hd : HasDerivAt (sqNorm ∘ γ) (2 * dot p v) 0 := by
      have h1 : HasDerivAt γ v 0 := by
        rw [← hγ']
        exact (hγ.differentiable (by simp) 0).hasDerivAt
      have h2 := (hasFDerivAt_sqNorm (γ 0)).comp_hasDerivAt 0 h1
      rw [hγ0] at h2
      have hval : ((2 : ℝ) • (p 0 • proj4 0 + p 1 • proj4 1 + p 2 • proj4 2 + p 3 • proj4 3)) v =
          2 * dot p v := by
        simp [proj4, dot]; ring
      rw [← hval]
      exact h2
    have hd0 : HasDerivAt (sqNorm ∘ γ) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 1
    have h2 : 2 * dot p v = 0 := hd.unique hd0
    change dot p v = 0
    linarith
  · intro hv
    have hv' : dot p v = 0 := hv
    by_cases hv0 : v = 0
    · subst hv0
      exact ⟨fun _ => p, contDiff_const, fun _ => hp, rfl, deriv_const 0 p⟩
    · have hsq_pos : 0 < sqNorm v := by
        have hge : 0 ≤ sqNorm v := by rw [sqNorm_eq]; linarith [r1_nonneg v, r2_nonneg v]
        exact lt_of_le_of_ne hge (fun h0 => hv0 (eq_zero_of_sqNorm_eq_zero h0.symm))
      set r : ℝ := Real.sqrt (sqNorm v)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
      set w : Eucl 4 := r⁻¹ • v
      have hw_S3 : w ∈ S3 := by
        change sqNorm w = 1
        unfold sqNorm w
        rw [dot_smul_left, dot_smul_right]
        have hsq : r * r = sqNorm v := Real.mul_self_sqrt hsq_pos.le
        change r⁻¹ * (r⁻¹ * sqNorm v) = 1
        rw [← hsq]; field_simp [hr_pos.ne']
      have hdot_w : dot p w = 0 := by simp [w, dot_smul_right, hv']
      let γ : ℝ → Eucl 4 := fun t => Real.cos (r * t) • p + Real.sin (r * t) • w
      refine ⟨γ, ?_, fun t => greatCircle_mem_S3 hp hw_S3 hdot_w (r * t), by simp [γ], ?_⟩
      · exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
          ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
      · have hd1 : HasDerivAt (fun t => Real.cos (r * t) • p) (0 • p) 0 := by
          have h := ((Real.hasDerivAt_cos (r * 0)).comp 0
            ((hasDerivAt_id (0 : ℝ)).const_mul r)).smul_const p
          simpa using h
        have hd2 : HasDerivAt (fun t => Real.sin (r * t) • w) (r • w) 0 := by
          have h := ((Real.hasDerivAt_sin (r * 0)).comp 0
            ((hasDerivAt_id (0 : ℝ)).const_mul r)).smul_const w
          simpa using h
        have hd : HasDerivAt γ (0 • p + r • w) 0 := hd1.fun_add hd2
        rw [hd.deriv]
        simp [w, smul_smul, mul_inv_cancel₀ hr_pos.ne']

/-! ### Part 3: Exterior derivative calculus and contact frame on `S^3` -/

lemma removeNth_zero_two {α : Type*} (v w : α) :
    (0 : Fin 2).removeNth ![v, w] = ![w] := by
  ext i; fin_cases i; rfl

lemma removeNth_one_two {α : Type*} (v w : α) :
    (1 : Fin 2).removeNth ![v, w] = ![v] := by
  ext i; fin_cases i; rfl

lemma extDeriv_oneForm_apply {ω : Form 4 1} (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (p v w : Eucl 4) :
    extDeriv ω p ![v, w] =
      fderiv ℝ (fun q => ω q ![w]) p v - fderiv ℝ (fun q => ω q ![v]) p w := by
  rw [extDeriv_apply (hω.differentiable (by simp) p), Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, removeNth_zero_two, removeNth_one_two]
  ring

lemma extDeriv_smul_oneForm {h : Eucl 4 → ℝ} {ω : Form 4 1}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hω : ContDiff ℝ (⊤ : ℕ∞) ω) (p v w : Eucl 4) :
    extDeriv (fun q => h q • ω q) p ![v, w] =
      (fderiv ℝ h p v * ω p ![w] - fderiv ℝ h p w * ω p ![v]) +
      h p * extDeriv ω p ![v, w] := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun q => h q • ω q) := hh.smul hω
  rw [extDeriv_oneForm_apply hcd, extDeriv_oneForm_apply hω]
  have hd_h : DifferentiableAt ℝ h p := hh.differentiable (by simp) p
  have hd_w : DifferentiableAt ℝ (fun q => ω q ![w]) p :=
    ((ContinuousAlternatingMap.apply ℝ (Eucl 4) ℝ ![w]).contDiff.comp hω).differentiable (by simp) p
  have hd_v : DifferentiableAt ℝ (fun q => ω q ![v]) p :=
    ((ContinuousAlternatingMap.apply ℝ (Eucl 4) ℝ ![v]).contDiff.comp hω).differentiable (by simp) p
  have h1 : HasFDerivAt (fun q => h q * ω q ![w])
      (h p • fderiv ℝ (fun q => ω q ![w]) p + ω p ![w] • fderiv ℝ h p) p :=
    hd_h.hasFDerivAt.mul hd_w.hasFDerivAt
  have h2 : HasFDerivAt (fun q => h q * ω q ![v])
      (h p • fderiv ℝ (fun q => ω q ![v]) p + ω p ![v] • fderiv ℝ h p) p :=
    hd_h.hasFDerivAt.mul hd_v.hasFDerivAt
  have heq1 : (fun q => (h q • ω q) ![w]) = fun q => h q * ω q ![w] := rfl
  have heq2 : (fun q => (h q • ω q) ![v]) = fun q => h q * ω q ![v] := rfl
  rw [heq1, heq2, h1.fderiv, h2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma extDeriv_α1Form (p v w : Eucl 4) :
    extDeriv α1Form p ![v, w] = 2 * (v 0 * w 1 - v 1 * w 0) := by
  rw [extDeriv_oneForm_apply contDiff_α1Form]
  have hL : ∀ u : Eucl 4, HasFDerivAt (fun q => α1Form q ![u])
      (u 1 • proj4 0 - u 0 • proj4 1) p := by
    intro u
    have h : (fun q => α1Form q ![u]) = fun q => q 0 * u 1 - q 1 * u 0 := by
      ext q; simp [α1Form_apply, α1Fun]
    rw [h]
    have hd := (((proj4 0).hasFDerivAt (x := p)).mul_const (u 1)).fun_sub
      (((proj4 1).hasFDerivAt (x := p)).mul_const (u 0))
    exact hd
  rw [(hL w).fderiv, (hL v).fderiv]
  simp [proj4]; ring

lemma extDeriv_α2Form (p v w : Eucl 4) :
    extDeriv α2Form p ![v, w] = 2 * (v 2 * w 3 - v 3 * w 2) := by
  rw [extDeriv_oneForm_apply contDiff_α2Form]
  have hL : ∀ u : Eucl 4, HasFDerivAt (fun q => α2Form q ![u])
      (u 3 • proj4 2 - u 2 • proj4 3) p := by
    intro u
    have h : (fun q => α2Form q ![u]) = fun q => q 2 * u 3 - q 3 * u 2 := by
      ext q; simp [α2Form_apply, α2Fun]
    rw [h]
    have hd := (((proj4 2).hasFDerivAt (x := p)).mul_const (u 3)).fun_sub
      (((proj4 3).hasFDerivAt (x := p)).mul_const (u 2))
    exact hd
  rw [(hL w).fderiv, (hL v).fderiv]
  simp [proj4]; ring

lemma extDeriv_θForm (p v w : Eucl 4) :
    extDeriv θForm p ![v, w] =
      2 * (v 0 * w 1 - v 1 * w 0) + 2 * b⁻¹ * (v 2 * w 3 - v 3 * w 2) := by
  have hθ : θForm = α1Form + b⁻¹ • α2Form := by
    ext q u
    change θForm q u = α1Form q u + b⁻¹ • α2Form q u
    simp [θForm_apply, α1Form_apply, α2Form_apply, θFun]
  have hd2 : DifferentiableAt ℝ (b⁻¹ • α2Form) p :=
    (contDiff_α2Form.const_smul b⁻¹).differentiable (by simp) p
  rw [hθ, extDeriv_add (contDiff_α1Form.differentiable (by simp) p) hd2]
  change extDeriv α1Form p ![v, w] + extDeriv (b⁻¹ • α2Form) p ![v, w] = _
  rw [extDeriv_smul]
  change extDeriv α1Form p ![v, w] + b⁻¹ * extDeriv α2Form p ![v, w] = _
  rw [extDeriv_α1Form, extDeriv_α2Form]
  ring

lemma extDeriv_θForm_X (p v : Eucl 4) :
    extDeriv θForm p ![X p, v] = -2 * dot p v := by
  rw [extDeriv_θForm]
  simp only [X, dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hb_ne]
  ring

lemma alt2_add_left (ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ) (u₁ u₂ w : Eucl 4) :
    ω ![u₁ + u₂, w] = ω ![u₁, w] + ω ![u₂, w] := by
  have h := ω.toAlternatingMap.map_vecCons_add ![w] u₁ u₂
  simpa using h

lemma alt2_smul_left (ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (u w : Eucl 4) :
    ω ![c • u, w] = c * ω ![u, w] := by
  have h := ω.toAlternatingMap.map_vecCons_smul ![w] c u
  simpa using h

lemma alt2_swap (ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ) (u w : Eucl 4) :
    ω ![w, u] = -ω ![u, w] := by
  have h := ω.map_swap (i := (0 : Fin 2)) (j := (1 : Fin 2)) ![u, w] (by decide)
  have hsw : ![u, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, u] := by
    ext i; fin_cases i <;> rfl
  rwa [hsw] at h

lemma alt2_add_right (ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ) (u w₁ w₂ : Eucl 4) :
    ω ![u, w₁ + w₂] = ω ![u, w₁] + ω ![u, w₂] := by
  rw [alt2_swap, alt2_add_left, alt2_swap ω w₁ u, alt2_swap ω w₂ u]; ring

lemma alt2_smul_right (ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) (u w : Eucl 4) :
    ω ![u, c • w] = c * ω ![u, w] := by
  rw [alt2_swap, alt2_smul_left, alt2_swap ω w u]; ring

lemma alt2_sub_left (ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ) (u₁ u₂ w : Eucl 4) :
    ω ![u₁ - u₂, w] = ω ![u₁, w] - ω ![u₂, w] := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ u₂, alt2_add_left, alt2_smul_left]; ring

lemma alt2_sub_right (ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ) (u w₁ w₂ : Eucl 4) :
    ω ![u, w₁ - w₂] = ω ![u, w₁] - ω ![u, w₂] := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w₂, alt2_add_right, alt2_smul_right]; ring

lemma alt2_self (ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ) (u : Eucl 4) :
    ω ![u, u] = 0 :=
  ω.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)

lemma extDeriv_θForm_right_X (p v : Eucl 4) :
    extDeriv θForm p ![v, X p] = 2 * dot p v := by
  rw [alt2_swap, extDeriv_θForm_X]; ring

lemma extDeriv_θForm_J_K (p : Eucl 4) :
    extDeriv θForm p ![J p, K p] = Δ p := by
  rw [extDeriv_θForm]
  simp only [J, K, Δ, r1, r2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma extDeriv_θForm_V1_V2 (p : Eucl 4) :
    extDeriv θForm p ![V1 p, V2 p] = Δ p := by
  unfold V1 V2
  rw [alt2_sub_left, alt2_smul_left, alt2_sub_right, alt2_smul_right, alt2_sub_right,
    alt2_smul_right, extDeriv_θForm_J_K, extDeriv_θForm_right_X, extDeriv_θForm_X,
    extDeriv_θForm_X, dot_J, dot_K, dot_X]
  ring

lemma frame4_linearIndependent {p : Eucl 4} (hp : p ∈ S3) :
    LinearIndependent ℝ (![p, X p, V1 p, V2 p] : Fin 4 → Eucl 4) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • p + c 1 • X p + c 2 • V1 p + c 3 • V2 p = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hc
  have hc0 : c 0 = 0 := by
    have h := congr_arg (dot p) hsum
    simp only [dot_add_right, dot_smul_right, dot_zero_right, dot_X, dot_V1, dot_V2] at h
    have hp1 : dot p p = 1 := hp
    rw [hp1] at h
    linarith
  have hc1 : c 1 = 0 := by
    have h := congr_arg (θFun p) hsum
    simp only [θFun_add_right, θFun_smul_right, θFun_zero_right, θFun_X, θFun_V1 hp,
      θFun_V2 hp, hc0, zero_mul, zero_add] at h
    have hp1 : sqNorm p = 1 := hp
    rw [hp1] at h
    linarith
  have hsum' : c 2 • V1 p + c 3 • V2 p = 0 := by
    simpa [hc0, hc1] using hsum
  have hΔ : Δ p ≠ 0 := (Δ_pos hp).ne'
  have hc2 : c 2 = 0 := by
    have h := congr_arg (fun u => extDeriv θForm p ![u, V2 p]) hsum'
    rw [alt2_add_left, alt2_smul_left, alt2_smul_left, alt2_self, extDeriv_θForm_V1_V2] at h
    have h0 : extDeriv θForm p ![0, V2 p] = 0 := by
      simpa using alt2_smul_left (extDeriv θForm p) 0 0 (V2 p)
    rw [h0] at h
    have h2 : c 2 * Δ p = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_right hΔ
  have hc3 : c 3 = 0 := by
    have h := congr_arg (fun u => extDeriv θForm p ![V1 p, u]) hsum'
    rw [alt2_add_right, alt2_smul_right, alt2_smul_right, alt2_self, extDeriv_θForm_V1_V2] at h
    have h0 : extDeriv θForm p ![V1 p, 0] = 0 := by
      simpa using alt2_smul_right (extDeriv θForm p) 0 (V1 p) 0
    rw [h0] at h
    have h3 : c 3 * Δ p = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_right hΔ
  intro i
  fin_cases i <;> assumption

lemma span_frame4_eq_top {p : Eucl 4} (hp : p ∈ S3) :
    Submodule.span ℝ (Set.range (![p, X p, V1 p, V2 p] : Fin 4 → Eucl 4)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (frame4_linearIndependent hp), Fintype.card_fin,
    Module.finrank_fin_fun]

lemma exists_frame4_coords {p : Eucl 4} (hp : p ∈ S3) (v : Eucl 4) :
    ∃ c0 cX c1 c2 : ℝ, v = c0 • p + cX • X p + c1 • V1 p + c2 • V2 p := by
  have hv : v ∈ Submodule.span ℝ (Set.range (![p, X p, V1 p, V2 p] : Fin 4 → Eucl 4)) := by
    rw [span_frame4_eq_top hp]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨c, hc⟩
  refine ⟨c 0, c 1, c 2, c 3, ?_⟩
  simpa [Fin.sum_univ_four, add_assoc] using hc.symm

lemma mem_D_iff_span {p : Eucl 4} (hp : p ∈ S3) (v : Eucl 4) :
    v ∈ D p ↔ ∃ c1 c2 : ℝ, v = c1 • V1 p + c2 • V2 p := by
  constructor
  · intro hv
    rcases exists_frame4_coords hp v with ⟨c0, cX, c1, c2, rfl⟩
    have hc0 : c0 = 0 := by
      have h := hv.1
      simp only [dot_add_right, dot_smul_right, dot_X, dot_V1, dot_V2] at h
      have hp1 : dot p p = 1 := hp
      rw [hp1] at h; linarith
    have hcX : cX = 0 := by
      have h := hv.2
      simp only [θFun_add_right, θFun_smul_right, θFun_X, θFun_V1 hp, θFun_V2 hp,
        hc0, zero_mul, zero_add] at h
      have hp1 : sqNorm p = 1 := hp
      rw [hp1] at h; linarith
    exact ⟨c1, c2, by simp [hc0, hcX]⟩
  · rintro ⟨c1, c2, rfl⟩
    exact (D p).add_mem ((D p).smul_mem c1 (V1_mem_D hp)) ((D p).smul_mem c2 (V2_mem_D hp))

lemma mem_TS3_iff_span {p : Eucl 4} (hp : p ∈ S3) (v : Eucl 4) :
    dot p v = 0 ↔ ∃ cX c1 c2 : ℝ, v = cX • X p + c1 • V1 p + c2 • V2 p := by
  constructor
  · intro hv
    rcases exists_frame4_coords hp v with ⟨c0, cX, c1, c2, rfl⟩
    have hc0 : c0 = 0 := by
      simp only [dot_add_right, dot_smul_right, dot_X, dot_V1, dot_V2] at hv
      have hp1 : dot p p = 1 := hp
      rw [hp1] at hv; linarith
    exact ⟨cX, c1, c2, by simp [hc0]⟩
  · rintro ⟨cX, c1, c2, rfl⟩
    simp only [dot_add_right, dot_smul_right, dot_X, dot_V1, dot_V2]
    ring

lemma fderiv_eq_zero_of_vanishes_on_S3 {f : Eucl 4 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf0 : ∀ q ∈ S3, f q = 0) {p v : Eucl 4} (hp : p ∈ S3) (hv : dot p v = 0) :
    fderiv ℝ f p v = 0 := by
  have hvT : v ∈ tangentSet S3 p := by rw [tangentSet_S3 hp]; exact hv
  rcases hvT with ⟨γ, hγ, hγM, hγ0, hγ'⟩
  have hcomp : f ∘ γ = fun _ => (0 : ℝ) := funext fun t => hf0 _ (hγM t)
  have hd1 : HasDerivAt (f ∘ γ) (fderiv ℝ f p v) 0 := by
    have hγd : HasDerivAt γ v 0 := by
      rw [← hγ']; exact (hγ.differentiable (by simp) 0).hasDerivAt
    have hfd : HasFDerivAt f (fderiv ℝ f p) (γ 0) := by
      rw [hγ0]; exact (hf.differentiable (by simp) p).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hγd
  have hd2 : HasDerivAt (f ∘ γ) 0 0 := by rw [hcomp]; exact hasDerivAt_const 0 0
  exact hd1.unique hd2

lemma hasFDerivAt_dot_comp {U : Eucl 4 → Eucl 4} (hU : ContDiff ℝ (⊤ : ℕ∞) U) (p v : Eucl 4) :
    fderiv ℝ (fun q => dot q (U q)) p v = dot v (U p) + dot p (fderiv ℝ U p v) := by
  have hdU : DifferentiableAt ℝ U p := hU.differentiable (by simp) p
  have hc : ∀ i : Fin 4, HasFDerivAt (fun q : Eucl 4 => q i * U q i)
      (p i • ((proj4 i).comp (fderiv ℝ U p)) + U p i • proj4 i) p := by
    intro i
    exact ((proj4 i).hasFDerivAt (x := p)).mul ((proj4 i).hasFDerivAt.comp p hdU.hasFDerivAt)
  have hfd : HasFDerivAt (fun q => dot q (U q)) _ p :=
    (((hc 0).fun_add (hc 1)).fun_add (hc 2)).fun_add (hc 3)
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, proj4,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dot]
  ring

lemma dot_lieBracket_eq_zero {U W : Eucl 4 → Eucl 4}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hUdot : ∀ q, dot q (U q) = 0) (hWdot : ∀ q, dot q (W q) = 0) (p : Eucl 4) :
    dot p (VectorField.lieBracket ℝ U W p) = 0 := by
  have h1 : fderiv ℝ (fun q => dot q (U q)) p (W p) = 0 := by
    have : (fun q => dot q (U q)) = fun _ => (0 : ℝ) := funext hUdot
    rw [this, fderiv_const_apply]; rfl
  have h2 : fderiv ℝ (fun q => dot q (W q)) p (U p) = 0 := by
    have : (fun q => dot q (W q)) = fun _ => (0 : ℝ) := funext hWdot
    rw [this, fderiv_const_apply]; rfl
  rw [hasFDerivAt_dot_comp hU] at h1
  rw [hasFDerivAt_dot_comp hW] at h2
  rw [VectorField.lieBracket, dot_sub_right]
  rw [dot_comm (W p) (U p)] at h1
  linarith

lemma extDeriv_eq_zero_of_vanishes_on_S3_VF {η : Form 4 1} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη0 : ∀ q ∈ S3, ∀ v, dot q v = 0 → η q ![v] = 0)
    {U W : Eucl 4 → Eucl 4} (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hUdot : ∀ q, dot q (U q) = 0) (hWdot : ∀ q, dot q (W q) = 0)
    {p : Eucl 4} (hp : p ∈ S3) :
    extDeriv η p ![U p, W p] = 0 := by
  let V : Fin 2 → Eucl 4 → Eucl 4 := ![U, W]
  have hV : ∀ i : Fin 2, DifferentiableAt ℝ (V i) p := by
    intro i; fin_cases i
    · exact hU.differentiable (by simp) p
    · exact hW.differentiable (by simp) p
  have heq : (fun i : Fin 2 => V i p) = ![U p, W p] := by
    ext i; fin_cases i <;> rfl
  rw [← heq, extDeriv_apply_vectorField (hη.differentiable (by simp) p) hV]
  rw [sub_eq_zero]
  have hS1 : (∑ i : Fin 2,
      (-1 : ℤ) ^ i.val • fderiv ℝ (fun x => η x (i.removeNth (V · x))) p (V i p)) = 0 := by
    rw [Fin.sum_univ_two]
    have hrem0 : (fun x => η x ((0 : Fin 2).removeNth (V · x))) = fun x => η x ![W x] := by
      ext x; congr 1; ext j; fin_cases j; rfl
    have hrem1 : (fun x => η x ((1 : Fin 2).removeNth (V · x))) = fun x => η x ![U x] := by
      ext x; congr 1; ext j; fin_cases j; rfl
    have hcdW : ContDiff ℝ (⊤ : ℕ∞) (fun x => η x ![W x]) := contDiff_form1_apply hη hW
    have hcdU : ContDiff ℝ (⊤ : ℕ∞) (fun x => η x ![U x]) := contDiff_form1_apply hη hU
    rw [hrem0, hrem1]
    have ht0 : fderiv ℝ (fun x => η x ![W x]) p (U p) = 0 :=
      fderiv_eq_zero_of_vanishes_on_S3 hcdW (fun q hq => hη0 q hq (W q) (hWdot q)) hp (hUdot p)
    have ht1 : fderiv ℝ (fun x => η x ![U x]) p (W p) = 0 :=
      fderiv_eq_zero_of_vanishes_on_S3 hcdU (fun q hq => hη0 q hq (U q) (hUdot q)) hp (hWdot p)
    simp [V, ht0, ht1]
  have hS2 : (∑ i : Fin 1, ∑ j ∈ Finset.Ici i,
      (-1 : ℤ) ^ (i + j : ℕ) •
        η p (Matrix.vecCons (VectorField.lieBracket ℝ (V i.castSucc) (V j.succ) p)
          (j.removeNth (i.castSucc.removeNth (V · p))))) = 0 := by
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    fin_cases i; fin_cases j; dsimp
    have harg : Matrix.vecCons (VectorField.lieBracket ℝ (V 0) (V 1) p)
        ((0 : Fin 1).removeNth ((0 : Fin 2).removeNth (V · p))) =
        ![VectorField.lieBracket ℝ U W p] := by
      ext k; fin_cases k; rfl
    rw [harg, hη0 p hp _ (dot_lieBracket_eq_zero hU hW hUdot hWdot p), smul_zero]
  exact hS1.trans hS2.symm

lemma extDeriv_eq_zero_of_vanishes_on_S3 {η : Form 4 1} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη0 : ∀ q ∈ S3, ∀ v, dot q v = 0 → η q ![v] = 0)
    {p v w : Eucl 4} (hp : p ∈ S3) (hv : dot p v = 0) (hw : dot p w = 0) :
    extDeriv η p ![v, w] = 0 := by
  rcases (mem_TS3_iff_span hp v).mp hv with ⟨aX, a1, a2, rfl⟩
  rcases (mem_TS3_iff_span hp w).mp hw with ⟨bX, b1, b2, rfl⟩
  let ω : Eucl 4 [⋀^Fin 2]→L[ℝ] ℝ := extDeriv η p
  have hXX : ω ![X p, X p] = 0 := alt2_self ω _
  have h11 : ω ![V1 p, V1 p] = 0 := alt2_self ω _
  have h22 : ω ![V2 p, V2 p] = 0 := alt2_self ω _
  have hX1 : ω ![X p, V1 p] = 0 :=
    extDeriv_eq_zero_of_vanishes_on_S3_VF hη hη0 contDiff_X contDiff_V1 dot_X dot_V1 hp
  have hX2 : ω ![X p, V2 p] = 0 :=
    extDeriv_eq_zero_of_vanishes_on_S3_VF hη hη0 contDiff_X contDiff_V2 dot_X dot_V2 hp
  have h12 : ω ![V1 p, V2 p] = 0 :=
    extDeriv_eq_zero_of_vanishes_on_S3_VF hη hη0 contDiff_V1 contDiff_V2 dot_V1 dot_V2 hp
  have h1X : ω ![V1 p, X p] = 0 := by rw [alt2_swap, hX1, neg_zero]
  have h2X : ω ![V2 p, X p] = 0 := by rw [alt2_swap, hX2, neg_zero]
  have h21 : ω ![V2 p, V1 p] = 0 := by rw [alt2_swap, h12, neg_zero]
  change ω ![aX • X p + a1 • V1 p + a2 • V2 p, bX • X p + b1 • V1 p + b2 • V2 p] = 0
  simp only [alt2_add_left, alt2_smul_left, alt2_add_right, alt2_smul_right,
    hXX, h11, h22, hX1, hX2, h12, h1X, h2X, h21, mul_zero, add_zero]

/-! ### Part 4: Distribution, flow, and finitely many nondegenerate periodic orbits -/

lemma isSmoothDistribution_S3_D : IsSmoothDistribution S3 D 2 := by
  refine ⟨fun p hp v hv => by rw [tangentSet_S3 hp]; exact hv.1, fun p _ => ?_⟩
  refine ⟨Set.univ, isOpen_univ, trivial, ![V1, V2], ?_, fun q hq => ?_⟩
  · intro i; fin_cases i
    · exact contDiff_V1
    · exact contDiff_V2
  · have hqS : q ∈ S3 := hq.1
    constructor
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : (0 : ℝ) • q + (0 : ℝ) • X q + c 0 • V1 q + c 1 • V2 q = 0 := by
        simpa [Fin.sum_univ_two] using hc
      have hli := (Fintype.linearIndependent_iff.mp (frame4_linearIndependent hqS))
        ![0, 0, c 0, c 1]
      have hli' := hli (by simpa [Fin.sum_univ_four, add_assoc] using h0)
      intro i; fin_cases i
      · exact hli' 2
      · exact hli' 3
    · ext v
      rw [Submodule.mem_span_range_iff_exists_fun, mem_D_iff_span hqS]
      constructor
      · rintro ⟨c, rfl⟩
        exact ⟨c 0, c 1, by simp [Fin.sum_univ_two]⟩
      · rintro ⟨c1, c2, rfl⟩
        exact ⟨![c1, c2], by simp [Fin.sum_univ_two]⟩

lemma contDiff_φ_joint : ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × Eucl 4 => φ tx.1 tx.2) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × Eucl 4 => tx.1) := contDiff_fst
  have hp : ∀ i : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun tx : ℝ × Eucl 4 => tx.2 i) :=
    fun i => (contDiff_coord i).comp contDiff_snd
  apply contDiff_eucl4
  · exact ((Real.contDiff_cos.comp ht).mul (hp 0)).sub ((Real.contDiff_sin.comp ht).mul (hp 1))
  · exact ((Real.contDiff_sin.comp ht).mul (hp 0)).add ((Real.contDiff_cos.comp ht).mul (hp 1))
  · exact ((Real.contDiff_cos.comp (contDiff_const.mul ht)).mul (hp 2)).sub
      ((Real.contDiff_sin.comp (contDiff_const.mul ht)).mul (hp 3))
  · exact ((Real.contDiff_sin.comp (contDiff_const.mul ht)).mul (hp 2)).add
      ((Real.contDiff_cos.comp (contDiff_const.mul ht)).mul (hp 3))

lemma hasDerivAt_φ (t : ℝ) (p : Eucl 4) : HasDerivAt (fun s => φ s p) (X (φ t p)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> dsimp
  · have h1 := (Real.hasDerivAt_cos t).mul_const (p 0)
    have h2 := (Real.hasDerivAt_sin t).mul_const (p 1)
    have hval : X (φ t p) 0 = -Real.sin t * p 0 - Real.cos t * p 1 := by simp [X, φ]; ring
    rw [hval]
    exact h1.fun_sub h2
  · have h1 := (Real.hasDerivAt_sin t).mul_const (p 0)
    have h2 := (Real.hasDerivAt_cos t).mul_const (p 1)
    have hval : X (φ t p) 1 = Real.cos t * p 0 + -Real.sin t * p 1 := by simp [X, φ]; ring
    rw [hval]
    exact h1.fun_add h2
  · have h1 := ((Real.hasDerivAt_cos (b * t)).comp t ((hasDerivAt_id t).const_mul b)).mul_const (p 2)
    have h2 := ((Real.hasDerivAt_sin (b * t)).comp t ((hasDerivAt_id t).const_mul b)).mul_const (p 3)
    have hval : X (φ t p) 2 =
        -Real.sin (b * t) * (b * 1) * p 2 - Real.cos (b * t) * (b * 1) * p 3 := by
      simp [X, φ]; ring
    rw [hval]
    exact h1.fun_sub h2
  · have h1 := ((Real.hasDerivAt_sin (b * t)).comp t ((hasDerivAt_id t).const_mul b)).mul_const (p 2)
    have h2 := ((Real.hasDerivAt_cos (b * t)).comp t ((hasDerivAt_id t).const_mul b)).mul_const (p 3)
    have hval : X (φ t p) 3 =
        Real.cos (b * t) * (b * 1) * p 2 + -Real.sin (b * t) * (b * 1) * p 3 := by
      simp [X, φ]; ring
    rw [hval]
    exact h1.fun_add h2

lemma isTransversePreservingFlow_S3 : IsTransversePreservingFlow S3 D X φ := by
  refine ⟨contDiff_X, contDiff_φ_joint, φ_zero, φ_add, fun t _ hp => φ_mem_S3 t hp,
    fun t p _ => (hasDerivAt_φ t p).deriv, fun p hp => ?_, fun t p _ v hv => ?_⟩
  · refine ⟨by rw [tangentSet_S3 hp]; exact dot_X p, fun hXD => ?_⟩
    have h1 : θFun p (X p) = 1 := by rw [θFun_X, hp]
    have h0 : θFun p (X p) = 0 := hXD.2
    linarith
  · rw [fderiv_φ, φCLM_apply]
    exact ⟨by rw [dot_φ]; exact hv.1, by rw [θFun_φ]; exact hv.2⟩

lemma rot_fix_cos_eq_one {θ x y : ℝ} (hxy : x ^ 2 + y ^ 2 ≠ 0)
    (hx : Real.cos θ * x - Real.sin θ * y = x)
    (hy : Real.sin θ * x + Real.cos θ * y = y) :
    Real.cos θ = 1 := by
  have h : (x ^ 2 + y ^ 2) * Real.cos θ = (x ^ 2 + y ^ 2) * 1 := by
    calc (x ^ 2 + y ^ 2) * Real.cos θ
        = x * (Real.cos θ * x - Real.sin θ * y) + y * (Real.sin θ * x + Real.cos θ * y) := by ring
      _ = x * x + y * y := by rw [hx, hy]
      _ = (x ^ 2 + y ^ 2) * 1 := by ring
  exact mul_left_cancel₀ hxy h

lemma cos_eq_one_and_cos_b_eq_one_imp_zero {T : ℝ} (hT : 0 < T)
    (h1 : Real.cos T = 1) (h2 : Real.cos (b * T) = 1) : False := by
  rw [Real.cos_eq_one_iff] at h1 h2
  rcases h1 with ⟨k, hk⟩
  rcases h2 with ⟨m, hm⟩
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := by
    intro hk0
    have : T = 0 := by linarith [show (k : ℝ) * (2 * Real.pi) = 0 by rw [hk0, zero_mul]]
    linarith
  have hbk : (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) = b := by
    have h1' : (k : ℝ) * (2 * Real.pi) = T := hk
    have h2' : (m : ℝ) * (2 * Real.pi) = b * T := hm
    have h3 : b * ((k : ℝ) * (2 * Real.pi)) = (m : ℝ) * (2 * Real.pi) := by rw [h1', h2']
    have h4 : b * (k : ℝ) = (m : ℝ) := mul_right_cancel₀ hpi.ne' (by linarith)
    push_cast
    exact (eq_div_of_mul_eq hk_ne h4).symm
  exact hb_irrational ⟨(m : ℚ) / (k : ℚ), hbk⟩

lemma unit_circle_param {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = x ∧ Real.sin t = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    change Real.sqrt (x ^ 2 + y ^ 2) = 1
    rw [h, Real.sqrt_one]
  refine ⟨z.arg, ?_, ?_⟩
  · have hcos := congr_arg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
    rw [hz, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at hcos
    simpa [z, Complex.cos_ofReal_re, Complex.sin_ofReal_im] using hcos
  · have hsin := congr_arg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    rw [hz, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at hsin
    simpa [z, Complex.cos_ofReal_im, Complex.sin_ofReal_re] using hsin

lemma hasFinitelyManyNondegeneratePeriodicOrbits_S3 :
    HasFinitelyManyNondegeneratePeriodicOrbits S3 D φ := by
  constructor
  · refine ⟨{e0, e2}, ?_, ?_⟩
    · intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · refine ⟨e0_mem_S3, 2 * Real.pi, by positivity, ?_⟩
        ext i; fin_cases i <;> simp [φ, e0]
      · refine ⟨e2_mem_S3, 2 * Real.pi / b, div_pos (by positivity) hb_pos, ?_⟩
        have hbt : b * (2 * Real.pi / b) = 2 * Real.pi := mul_div_cancel₀ _ hb_ne
        ext i; fin_cases i <;> simp [φ, e2, hbt]
    · intro p hp ⟨T, hT, hφT⟩
      have h0 : Real.cos T * p 0 - Real.sin T * p 1 = p 0 := congr_fun hφT 0
      have h1 : Real.sin T * p 0 + Real.cos T * p 1 = p 1 := congr_fun hφT 1
      have h2 : Real.cos (b * T) * p 2 - Real.sin (b * T) * p 3 = p 2 := congr_fun hφT 2
      have h3 : Real.sin (b * T) * p 2 + Real.cos (b * T) * p 3 = p 3 := congr_fun hφT 3
      by_cases hr1 : r1 p = 0
      · have hp0 : p 0 = 0 := by unfold r1 at hr1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
        have hp1 : p 1 = 0 := by unfold r1 at hr1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
        have hr2 : p 2 ^ 2 + p 3 ^ 2 = 1 := by
          have : r1 p + r2 p = 1 := by rw [← sqNorm_eq]; exact hp
          unfold r2 at this; linarith
        rcases unit_circle_param hr2 with ⟨θ, hcos, hsin⟩
        refine ⟨e2, by simp, θ / b, ?_⟩
        have hbt : b * (θ / b) = θ := mul_div_cancel₀ _ hb_ne
        ext i; fin_cases i <;> simp [φ, e2, hbt, hcos, hsin, hp0, hp1]
      · have hcos1 : Real.cos T = 1 := rot_fix_cos_eq_one hr1 h0 h1
        have hr2 : r2 p = 0 := by
          by_contra hr2_ne
          exact cos_eq_one_and_cos_b_eq_one_imp_zero hT hcos1 (rot_fix_cos_eq_one hr2_ne h2 h3)
        have hp2 : p 2 = 0 := by unfold r2 at hr2; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
        have hp3 : p 3 = 0 := by unfold r2 at hr2; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
        have hr1' : p 0 ^ 2 + p 1 ^ 2 = 1 := by
          have : r1 p + r2 p = 1 := by rw [← sqNorm_eq]; exact hp
          unfold r1 at this; linarith
        rcases unit_circle_param hr1' with ⟨θ, hcos, hsin⟩
        refine ⟨e0, by simp, θ, ?_⟩
        ext i; fin_cases i <;> simp [φ, e0, hcos, hsin, hp2, hp3]
  · intro p hp T hT hφT v hvD hfv
    rw [fderiv_φ, φCLM_apply] at hfv
    have h0 : Real.cos T * p 0 - Real.sin T * p 1 = p 0 := congr_fun hφT 0
    have h1 : Real.sin T * p 0 + Real.cos T * p 1 = p 1 := congr_fun hφT 1
    have h2 : Real.cos (b * T) * p 2 - Real.sin (b * T) * p 3 = p 2 := congr_fun hφT 2
    have h3 : Real.sin (b * T) * p 2 + Real.cos (b * T) * p 3 = p 3 := congr_fun hφT 3
    have hv0 : Real.cos T * v 0 - Real.sin T * v 1 = v 0 := congr_fun hfv 0
    have hv1 : Real.sin T * v 0 + Real.cos T * v 1 = v 1 := congr_fun hfv 1
    have hv2 : Real.cos (b * T) * v 2 - Real.sin (b * T) * v 3 = v 2 := congr_fun hfv 2
    have hv3 : Real.sin (b * T) * v 2 + Real.cos (b * T) * v 3 = v 3 := congr_fun hfv 3
    by_cases hr1 : r1 p = 0
    · have hp0 : p 0 = 0 := by unfold r1 at hr1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have hp1 : p 1 = 0 := by unfold r1 at hr1; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have hr2 : p 2 ^ 2 + p 3 ^ 2 = 1 := by
        have : r1 p + r2 p = 1 := by rw [← sqNorm_eq]; exact hp
        unfold r2 at this; linarith
      have hcos2 : Real.cos (b * T) = 1 := rot_fix_cos_eq_one (by linarith) h2 h3
      have hdotv : p 2 * v 2 + p 3 * v 3 = 0 := by
        have h := hvD.1; unfold dot at h; rw [hp0, hp1] at h; linarith
      have hθv : p 2 * v 3 - p 3 * v 2 = 0 := by
        have h := hvD.2
        simp only [θFun, α1Fun, α2Fun, hp0, hp1, zero_mul, sub_self, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hb_ne)
      have hv20 : v 2 = 0 := by
        have : (p 2 ^ 2 + p 3 ^ 2) * v 2 = p 2 * (p 2 * v 2 + p 3 * v 3) -
            p 3 * (p 2 * v 3 - p 3 * v 2) := by ring
        rw [hr2, hdotv, hθv] at this; linarith
      have hv30 : v 3 = 0 := by
        have : (p 2 ^ 2 + p 3 ^ 2) * v 3 = p 3 * (p 2 * v 2 + p 3 * v 3) +
            p 2 * (p 2 * v 3 - p 3 * v 2) := by ring
        rw [hr2, hdotv, hθv] at this; linarith
      have hrv1 : v 0 ^ 2 + v 1 ^ 2 = 0 := by
        by_contra hne
        exact cos_eq_one_and_cos_b_eq_one_imp_zero hT (rot_fix_cos_eq_one hne hv0 hv1) hcos2
      have hv00 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv10 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      ext i; fin_cases i <;> dsimp
      · exact hv00
      · exact hv10
      · exact hv20
      · exact hv30
    · have hcos1 : Real.cos T = 1 := rot_fix_cos_eq_one hr1 h0 h1
      have hr2 : r2 p = 0 := by
        by_contra hr2_ne
        exact cos_eq_one_and_cos_b_eq_one_imp_zero hT hcos1 (rot_fix_cos_eq_one hr2_ne h2 h3)
      have hp2 : p 2 = 0 := by unfold r2 at hr2; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      have hp3 : p 3 = 0 := by unfold r2 at hr2; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      have hr1' : p 0 ^ 2 + p 1 ^ 2 = 1 := by
        have : r1 p + r2 p = 1 := by rw [← sqNorm_eq]; exact hp
        unfold r1 at this; linarith
      have hdotv : p 0 * v 0 + p 1 * v 1 = 0 := by
        have h := hvD.1; unfold dot at h; rw [hp2, hp3] at h; linarith
      have hθv : p 0 * v 1 - p 1 * v 0 = 0 := by
        have h := hvD.2
        simp only [θFun, α1Fun, α2Fun, hp2, hp3, zero_mul, sub_self, mul_zero, add_zero] at h
        exact h
      have hv00 : v 0 = 0 := by
        have : (p 0 ^ 2 + p 1 ^ 2) * v 0 = p 0 * (p 0 * v 0 + p 1 * v 1) -
            p 1 * (p 0 * v 1 - p 1 * v 0) := by ring
        rw [hr1', hdotv, hθv] at this; linarith
      have hv10 : v 1 = 0 := by
        have : (p 0 ^ 2 + p 1 ^ 2) * v 1 = p 1 * (p 0 * v 0 + p 1 * v 1) +
            p 0 * (p 0 * v 1 - p 1 * v 0) := by ring
        rw [hr1', hdotv, hθv] at this; linarith
      have hrv2 : v 2 ^ 2 + v 3 ^ 2 = 0 := by
        by_contra hne
        exact cos_eq_one_and_cos_b_eq_one_imp_zero hT hcos1 (rot_fix_cos_eq_one hne hv2 hv3)
      have hv20 : v 2 = 0 := by
        have h1 : 0 ≤ v 2 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ v 3 ^ 2 := sq_nonneg _
        have h3 : v 2 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h3
      have hv30 : v 3 = 0 := by
        have h1 : 0 ≤ v 2 ^ 2 := sq_nonneg _
        have h2 : 0 ≤ v 3 ^ 2 := sq_nonneg _
        have h3 : v 3 ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp h3
      funext i
      match i with
      | ⟨0, _⟩ => exact hv00
      | ⟨1, _⟩ => exact hv10
      | ⟨2, _⟩ => exact hv20
      | ⟨3, _⟩ => exact hv30

/-! ### Part 5: Cohomology in even degrees (`k = 0`, `k = 2`, `k ≥ 3`) is finite-dimensional -/

lemma extDeriv_sub_apply {k : ℕ} {ω₁ ω₂ : Form 4 k}
    (h₁ : ContDiff ℝ (⊤ : ℕ∞) ω₁) (h₂ : ContDiff ℝ (⊤ : ℕ∞) ω₂) (p : Eucl 4) :
    extDeriv (ω₁ - ω₂) p = extDeriv ω₁ p - extDeriv ω₂ p := by
  have heq : ω₁ - ω₂ = ω₁ + (-1 : ℝ) • ω₂ := by
    ext x v
    change ω₁ x v - ω₂ x v = ω₁ x v + (-1 : ℝ) * ω₂ x v
    ring
  have hd₂ : DifferentiableAt ℝ ((-1 : ℝ) • ω₂) p :=
    (h₂.const_smul (-1 : ℝ)).differentiable (by simp) p
  rw [heq, extDeriv_add (h₁.differentiable (by simp) p) hd₂, extDeriv_smul]
  ext v
  change extDeriv ω₁ p v + (-1 : ℝ) * extDeriv ω₂ p v = extDeriv ω₁ p v - extDeriv ω₂ p v
  ring

lemma subcomplex1_vanishes_on_TS3 {ζ : Form 4 1} (hζ : ζ ∈ Subcomplex S3 D 1) :
    ∀ p ∈ S3, ∀ v, dot p v = 0 → ζ p ![v] = 0 := by
  have hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ := hζ.1
  let h : Eucl 4 → ℝ := fun q => ζ q ![X q]
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_form1_apply hζ_cd contDiff_X
  let η : Form 4 1 := ζ - fun q => h q • θForm q
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := hζ_cd.sub (hh_cd.smul contDiff_θForm)
  have hη0 : ∀ q ∈ S3, ∀ v, dot q v = 0 → η q ![v] = 0 := by
    intro q hq v hv
    rcases (mem_TS3_iff_span hq v).mp hv with ⟨cX, c1, c2, rfl⟩
    have hV1 : ζ q ![V1 q] = 0 := hζ.2.1 q hq ![V1 q] (fun i => by fin_cases i; exact V1_mem_D hq)
    have hV2 : ζ q ![V2 q] = 0 := hζ.2.1 q hq ![V2 q] (fun i => by fin_cases i; exact V2_mem_D hq)
    have hζv : ζ q ![cX • X q + c1 • V1 q + c2 • V2 q] = cX * h q := by
      have hadd : ∀ u w : Eucl 4, ζ q ![u + w] = ζ q ![u] + ζ q ![w] := fun u w => by
        simpa using (ζ q).toAlternatingMap.map_vecCons_add ![] u w
      have hsmul : ∀ (c : ℝ) (u : Eucl 4), ζ q ![c • u] = c * ζ q ![u] := fun c u => by
        simpa using (ζ q).toAlternatingMap.map_vecCons_smul ![] c u
      rw [hadd, hadd, hsmul, hsmul, hsmul, hV1, hV2]; ring
    have hθv : θForm q ![cX • X q + c1 • V1 q + c2 • V2 q] = cX := by
      rw [θForm_apply]
      simp only [Matrix.cons_val_zero, θFun_add_right, θFun_smul_right, θFun_X, θFun_V1 hq,
        θFun_V2 hq]
      have hq1 : sqNorm q = 1 := hq
      rw [hq1]; ring
    change ζ q ![cX • X q + c1 • V1 q + c2 • V2 q] -
        h q * θForm q ![cX • X q + c1 • V1 q + c2 • V2 q] = 0
    rw [hζv, hθv]; ring
  intro p hp
  have hηd : extDeriv η p ![V1 p, V2 p] = 0 :=
    extDeriv_eq_zero_of_vanishes_on_S3 hη_cd hη0 hp (dot_V1 p) (dot_V2 p)
  have hζd : extDeriv ζ p ![V1 p, V2 p] = 0 :=
    hζ.2.2 p hp ![V1 p, V2 p] (fun i => by fin_cases i; exact V1_mem_D hp; exact V2_mem_D hp)
  have hsub : extDeriv η p ![V1 p, V2 p] =
      extDeriv ζ p ![V1 p, V2 p] - extDeriv (fun q => h q • θForm q) p ![V1 p, V2 p] := by
    have h := extDeriv_sub_apply hζ_cd (hh_cd.smul contDiff_θForm) p
    exact congr_arg (fun L => L ![V1 p, V2 p]) h
  rw [hsub, hζd, extDeriv_smul_oneForm hh_cd contDiff_θForm] at hηd
  simp only [θForm_apply, Matrix.cons_val_zero, θFun_V1 hp, θFun_V2 hp,
    extDeriv_θForm_V1_V2] at hηd
  have hh0 : h p = 0 := by
    have : h p * Δ p = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (Δ_pos hp).ne'
  intro v hv
  have hηv := hη0 p hp v hv
  change ζ p ![v] - h p * θForm p ![v] = 0 at hηv
  rw [hh0, zero_mul, sub_zero] at hηv
  exact hηv

lemma subcomplex1_extDeriv_vanishes_on_TS3 {ζ : Form 4 1} (hζ : ζ ∈ Subcomplex S3 D 1)
    {p v w : Eucl 4} (hp : p ∈ S3) (hv : dot p v = 0) (hw : dot p w = 0) :
    extDeriv ζ p ![v, w] = 0 :=
  extDeriv_eq_zero_of_vanishes_on_S3 hζ.1 (subcomplex1_vanishes_on_TS3 hζ) hp hv hw

lemma vanishesOn_of_three_le {k : ℕ} (hk : 3 ≤ k) (ω : Form 4 k) :
    VanishesOn S3 D ω := by
  intro p hp v hv
  have hdep : ¬ LinearIndependent ℝ v := by
    intro hli
    have hliD : LinearIndependent ℝ (fun i : Fin k => (⟨v i, hv i⟩ : D p)) := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc
      apply hli c
      simpa using congr_arg Subtype.val hc
    have hcard : Fintype.card (Fin k) ≤ Module.finrank ℝ (D p) :=
      hliD.fintype_card_le_finrank
    have hspan : D p = Submodule.span ℝ (Set.range (![V1 p, V2 p] : Fin 2 → Eucl 4)) := by
      ext u
      rw [mem_D_iff_span hp, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c1, c2, rfl⟩; exact ⟨![c1, c2], by simp [Fin.sum_univ_two]⟩
      · rintro ⟨c, rfl⟩; exact ⟨c 0, c 1, by simp [Fin.sum_univ_two]⟩
    have hle : Module.finrank ℝ (D p) ≤ 2 := by
      rw [hspan]
      exact (finrank_span_le_card (Set.range (![V1 p, V2 p] : Fin 2 → Eucl 4))).trans
        (by simpa using Fintype.card_range_le (![V1 p, V2 p] : Fin 2 → Eucl 4))
    simp only [Fintype.card_fin] at hcard
    omega
  exact (ω p).toAlternatingMap.map_linearDependent v hdep

lemma finite_of_subsingleton_module (M : Type*) [AddCommGroup M] [Module ℝ M] [Subsingleton M] :
    Module.Finite ℝ M :=
  Module.Finite.of_surjective (0 : ℝ →ₗ[ℝ] M) (fun _ => ⟨0, Subsingleton.elim _ _⟩)

lemma finite_H0 : Module.Finite ℝ (ReducedCohomology S3 D 0) := by
  let oneForm : Form 4 0 := fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (Eucl 4) (Fin 0) 1
  have hone_cocycle : oneForm ∈ Cocycles S3 D 0 := by
    refine ⟨contDiff_const, fun p _ v _ => ?_⟩
    rw [extDeriv_constOfIsEmpty, fderiv_const_apply]
    simp
  have hspan : ∀ x : ReducedCohomology S3 D 0,
      x ∈ Submodule.span ℝ ({cohomologyClass ⟨oneForm, hone_cocycle⟩} : Set (ReducedCohomology S3 D 0)) := by
    rintro ⟨q, hq⟩
    rw [Submodule.mem_map] at hq
    rcases hq with ⟨f, hf, rfl⟩
    let g : Eucl 4 → ℝ := fun p => f p ![]
    have hfeq : f = fun p => ContinuousAlternatingMap.constOfIsEmpty ℝ (Eucl 4) (Fin 0) (g p) := by
      ext p v
      have hv : v = ![] := Subsingleton.elim _ _
      simp [hv, g]
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
      (ContinuousAlternatingMap.apply ℝ (Eucl 4) ℝ ![]).contDiff.comp hf.1
    have hed_f : ∀ p v, extDeriv f p ![v] = fderiv ℝ g p v := by
      intro p v
      rw [hfeq, extDeriv_constOfIsEmpty]
      simp
    have hdf_D : ∀ p ∈ S3, ∀ v ∈ D p, fderiv ℝ g p v = 0 := by
      intro p hp v hv
      rw [← hed_f p v]
      exact hf.2 p hp ![v] (fun i => by fin_cases i; exact hv)
    let h : Eucl 4 → ℝ := fun p => fderiv ℝ g p (X p)
    have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := by
      have hdf_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
        hg_cd.fderiv_right (m := (⊤ : ℕ∞)) (by
          rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top)
      exact hdf_cd.clm_apply contDiff_X
    let η : Form 4 1 := extDeriv f - fun p => h p • θForm p
    have hed_cd : ContDiff ℝ (⊤ : ℕ∞) (extDeriv f) := by
      have heq : extDeriv f =
          (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl 4) ℝ) ∘ fderiv ℝ f :=
        funext fun _ => (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm
      rw [heq]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl 4) ℝ).contDiff.comp
        (hf.1.fderiv_right (m := (⊤ : ℕ∞)) (by
          rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top))
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := hed_cd.sub (hh_cd.smul contDiff_θForm)
    have hη0 : ∀ p ∈ S3, ∀ v, dot p v = 0 → η p ![v] = 0 := by
      intro p hp v hv
      rcases (mem_TS3_iff_span hp v).mp hv with ⟨cX, c1, c2, rfl⟩
      change extDeriv f p ![cX • X p + c1 • V1 p + c2 • V2 p] -
          h p * θForm p ![cX • X p + c1 • V1 p + c2 • V2 p] = 0
      rw [hed_f, map_add, map_add, map_smul, map_smul, map_smul,
        hdf_D p hp (V1 p) (V1_mem_D hp), hdf_D p hp (V2 p) (V2_mem_D hp),
        θForm_apply, Matrix.cons_val_zero, θFun_add_right, θFun_add_right,
        θFun_smul_right, θFun_smul_right, θFun_smul_right, θFun_X, θFun_V1 hp, θFun_V2 hp]
      have hp1 : sqNorm p = 1 := hp
      rw [hp1]
      simp only [smul_eq_mul, h]
      ring
    have hdf_TS3 : ∀ p ∈ S3, ∀ v, dot p v = 0 → fderiv ℝ g p v = 0 := by
      intro p hp
      have hηd : extDeriv η p ![V1 p, V2 p] = 0 :=
        extDeriv_eq_zero_of_vanishes_on_S3 hη_cd hη0 hp (dot_V1 p) (dot_V2 p)
      have hdd : extDeriv (extDeriv f) = 0 :=
        extDeriv_extDeriv hf.1 (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.mpr le_top)
      have hsub : extDeriv η p ![V1 p, V2 p] =
          extDeriv (extDeriv f) p ![V1 p, V2 p] -
          extDeriv (fun q => h q • θForm q) p ![V1 p, V2 p] :=
        congr_arg (fun L => L ![V1 p, V2 p]) (extDeriv_sub_apply hed_cd (hh_cd.smul contDiff_θForm) p)
      rw [hsub, hdd] at hηd
      have h0 : (0 : Form 4 2) p ![V1 p, V2 p] = 0 := rfl
      rw [h0, zero_sub, extDeriv_smul_oneForm hh_cd contDiff_θForm] at hηd
      simp only [θForm_apply, Matrix.cons_val_zero, θFun_V1 hp, θFun_V2 hp,
        extDeriv_θForm_V1_V2] at hηd
      have hh0 : h p = 0 := by
        have : h p * Δ p = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right (Δ_pos hp).ne'
      intro v hv
      have hηv := hη0 p hp v hv
      change extDeriv f p ![v] - h p * θForm p ![v] = 0 at hηv
      rw [hed_f, hh0, zero_mul, sub_zero] at hηv
      exact hηv
    have hg_const : ∀ p ∈ S3, g p = g e0 := by
      have hgc : ∀ {p w : Eucl 4}, p ∈ S3 → w ∈ S3 → dot p w = 0 → ∀ t : ℝ,
          g (Real.cos t • p + Real.sin t • w) = g p := by
        intro p w hp hw hdot t
        let γ : ℝ → Eucl 4 := fun s => Real.cos s • p + Real.sin s • w
        have hderiv : ∀ s : ℝ, deriv (g ∘ γ) s = 0 := by
          intro s
          have hγs : γ s ∈ S3 := greatCircle_mem_S3 hp hw hdot s
          have hγ' : HasDerivAt γ (-Real.sin s • p + Real.cos s • w) s :=
            ((Real.hasDerivAt_cos s).smul_const p).fun_add ((Real.hasDerivAt_sin s).smul_const w)
          have hdot' : dot (γ s) (-Real.sin s • p + Real.cos s • w) = 0 := by
            have hp1 : dot p p = 1 := hp
            have hw1 : dot w w = 1 := hw
            simp only [γ, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right,
              dot_comm w p, hdot, hp1, hw1]
            ring
          have hd := ((hg_cd.differentiable (by simp) (γ s)).hasFDerivAt).comp_hasDerivAt s hγ'
          rw [hd.deriv]
          exact hdf_TS3 (γ s) hγs _ hdot'
        have hγ_cd : ContDiff ℝ (⊤ : ℕ∞) γ :=
          (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
        have hconst := is_const_of_deriv_eq_zero
          ((hg_cd.differentiable (by simp)).comp (hγ_cd.differentiable (by simp))) hderiv t 0
        simpa [γ] using hconst
      intro p hp
      rcases exists_greatCircle_from_e0 hp with ⟨w, θ, hw, hdot, hpeq⟩
      rw [← hpeq]
      exact hgc e0_mem_S3 hw hdot θ
    rw [Submodule.mem_span_singleton]
    refine ⟨g e0, ?_⟩
    apply Subtype.ext
    change g e0 • (ClosedCoboundaries S3 D 0).mkQ oneForm = (ClosedCoboundaries S3 D 0).mkQ f
    rw [← map_smul, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change f - g e0 • oneForm ∈ Subcomplex S3 D 0
    have h1_cd : ContDiff ℝ (⊤ : ℕ∞) (g e0 • oneForm) :=
      show ContDiff ℝ (⊤ : ℕ∞) (fun _ : Eucl 4 =>
        g e0 • ContinuousAlternatingMap.constOfIsEmpty ℝ (Eucl 4) (Fin 0) 1) from contDiff_const
    refine ⟨hf.1.sub h1_cd, fun p hp v _ => ?_, fun p hp v hv => ?_⟩
    · have hv0 : v = ![] := Subsingleton.elim _ _
      change f p v - g e0 * oneForm p v = 0
      rw [hv0]
      simp [oneForm, g, hg_const p hp]
    · rw [extDeriv_sub_apply hf.1 h1_cd p]
      change extDeriv f p v - extDeriv (g e0 • oneForm) p v = 0
      rw [extDeriv_smul]
      change extDeriv f p v - g e0 * extDeriv oneForm p v = 0
      rw [hf.2 p hp v hv, hone_cocycle.2 p hp v hv]
      ring
  have htop : Submodule.span ℝ ({cohomologyClass ⟨oneForm, hone_cocycle⟩} : Set (ReducedCohomology S3 D 0)) = ⊤ :=
    eq_top_iff.mpr fun x _ => hspan x
  have hfin : Module.Finite ℝ (⊤ : Submodule ℝ (ReducedCohomology S3 D 0)) := by
    rw [← htop]
    exact Module.Finite.span_of_finite ℝ (Set.finite_singleton _)
  exact Module.Finite.equiv (Submodule.topEquiv : (⊤ : Submodule ℝ (ReducedCohomology S3 D 0)) ≃ₗ[ℝ] _)

lemma finite_H2 : Module.Finite ℝ (ReducedCohomology S3 D 2) := by
  have hsub : Subsingleton (ReducedCohomology S3 D 2) := by
    refine ⟨fun x y => ?_⟩
    suffices h0 : ∀ z : ReducedCohomology S3 D 2, z = 0 by rw [h0 x, h0 y]
    rintro ⟨q, hq⟩
    rw [Submodule.mem_map] at hq
    rcases hq with ⟨ω, hω, rfl⟩
    apply Subtype.ext
    change (ClosedCoboundaries S3 D 2).mkQ ω = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let h : Eucl 4 → ℝ := fun p => ω p ![V1 p, V2 p] / Δtilde p
    have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h :=
      (contDiff_form2_apply hω.1 contDiff_V1 contDiff_V2).div contDiff_Δtilde
        (fun p => (Δtilde_pos p).ne')
    let η : Form 4 1 := fun p => h p • θForm p
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := hh_cd.smul contDiff_θForm
    have hed_cd : ContDiff ℝ (⊤ : ℕ∞) (extDeriv η) := by
      have heq : extDeriv η =
          (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl 4) ℝ) ∘ fderiv ℝ η :=
        funext fun _ => (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm
      rw [heq]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl 4) ℝ).contDiff.comp
        (hη_cd.fderiv_right (m := (⊤ : ℕ∞)) (by
          rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top))
    let ζ : Form 4 2 := ω - extDeriv η
    have hζ_mem : ζ ∈ Subcomplex S3 D 2 := by
      refine ⟨hω.1.sub hed_cd, fun p hp v hv => ?_, vanishesOn_of_three_le (by omega) _⟩
      have hv0 : v 0 ∈ D p := hv 0
      have hv1 : v 1 ∈ D p := hv 1
      rcases (mem_D_iff_span hp (v 0)).mp hv0 with ⟨a1, a2, ha⟩
      rcases (mem_D_iff_span hp (v 1)).mp hv1 with ⟨b1, b2, hb⟩
      have hveq : v = ![a1 • V1 p + a2 • V2 p, b1 • V1 p + b2 • V2 p] := by
        ext i; fin_cases i <;> simp [ha, hb]
      rw [hveq]
      have hV12 : ζ p ![V1 p, V2 p] = 0 := by
        change ω p ![V1 p, V2 p] - extDeriv η p ![V1 p, V2 p] = 0
        rw [extDeriv_smul_oneForm hh_cd contDiff_θForm]
        simp only [θForm_apply, Matrix.cons_val_zero, θFun_V1 hp, θFun_V2 hp,
          extDeriv_θForm_V1_V2, h, Δtilde_eq_on_S3 hp, mul_zero, sub_self, zero_add]
        rw [div_mul_cancel₀ _ (Δ_pos hp).ne', sub_self]
      have hV21 : ζ p ![V2 p, V1 p] = 0 := by rw [alt2_swap, hV12, neg_zero]
      simp only [alt2_add_left, alt2_smul_left, alt2_add_right, alt2_smul_right,
        alt2_self, hV12, hV21, mul_zero, add_zero]
    refine ⟨hω.1, fun m ε hε => ⟨η, hη_cd, ζ, hζ_mem, fun j _ p _ => ?_⟩⟩
    have h0 : ω - extDeriv η - ζ = fun _ => 0 := by
      ext x u; simp [ζ]
    rw [h0, iteratedFDeriv_fun_zero]
    simpa using hε
  exact finite_of_subsingleton_module _

lemma finite_H_of_three_le {k : ℕ} (hk : 3 ≤ k) : Module.Finite ℝ (ReducedCohomology S3 D k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsub : Subsingleton (ReducedCohomology S3 D (k' + 1)) := by
    refine ⟨fun x y => ?_⟩
    suffices h0 : ∀ z : ReducedCohomology S3 D (k' + 1), z = 0 by rw [h0 x, h0 y]
    rintro ⟨q, hq⟩
    rw [Submodule.mem_map] at hq
    rcases hq with ⟨ω, hω, rfl⟩
    apply Subtype.ext
    change (ClosedCoboundaries S3 D (k' + 1)).mkQ ω = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hω_sub : ω ∈ Subcomplex S3 D (k' + 1) :=
      ⟨hω.1, vanishesOn_of_three_le hk ω, vanishesOn_of_three_le (by omega) _⟩
    refine ⟨hω.1, fun m ε hε => ⟨0, contDiff_const, ω, hω_sub, fun j _ p _ => ?_⟩⟩
    have h0 : ω - extDeriv (0 : Form 4 k') - ω = fun _ => 0 := by
      ext x v
      have hed0 : extDeriv (0 : Form 4 k') x = 0 := by
        change ContinuousAlternatingMap.alternatizeUncurryFin
          (fderiv ℝ (fun _ : Eucl 4 => (0 : Eucl 4 [⋀^Fin k']→L[ℝ] ℝ)) x) = 0
        rw [fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
      change ω x v - extDeriv (0 : Form 4 k') x v - ω x v = 0
      simp [hed0]
    rw [h0, iteratedFDeriv_fun_zero]
    simpa using hε
  exact finite_of_subsingleton_module _

lemma finite_H_even {k : ℕ} (hk : Even k) : Module.Finite ℝ (ReducedCohomology S3 D k) := by
  match k with
  | 0 => exact finite_H0
  | 1 => exact absurd hk (by decide)
  | 2 => exact finite_H2
  | k + 3 => exact finite_H_of_three_le (by omega)

/-! ### Part 6: Infinite-dimensional `φ`-invariant subspace in `H^1(S^3, D)` and disproof -/

lemma contDiff_intervalIntegral {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r => ∫ s in (0 : ℝ)..r, f s) := by
  have hdiff : ∀ r : ℝ, HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, f s) (f r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right
      (hf.continuous.intervalIntegrable 0 r)
      (hf.continuous.stronglyMeasurableAtFilter _ _)
      hf.continuous.continuousAt
  have hderiv : deriv (fun x => ∫ s in (0 : ℝ)..x, f s) = f :=
    funext fun r => (hdiff r).deriv
  have hD : Differentiable ℝ (fun x => ∫ s in (0 : ℝ)..x, f s) :=
    fun r => (hdiff r).differentiableAt
  rw [contDiff_infty]
  intro n
  have hfn : ContDiff ℝ (n : ℕ∞) f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsucc : ContDiff ℝ ((n : ℕ∞) + 1) (fun x => ∫ s in (0 : ℝ)..x, f s) := by
    rw [contDiff_succ_iff_deriv]
    exact ⟨hD, fun h => absurd h (by simp), by rw [hderiv]; exact hfn⟩
  exact hsucc.of_le (by exact_mod_cast (by simp : (n : ℕ∞) ≤ (n : ℕ∞) + 1))

/-- Given a smooth `g` supported in `(ε, 1 - ε)` with zero 0th and 1st moments on `[0, 1]`,
build the global smooth `φ`-invariant 1-form `βForm g`. -/
noncomputable def uFn (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, s * g s
noncomputable def vFn (g : ℝ → ℝ) (r : ℝ) : ℝ := b⁻¹ * ∫ s in (0 : ℝ)..r, (1 - s) * g s
noncomputable def AFn (g : ℝ → ℝ) (r : ℝ) : ℝ := uFn g r / r
noncomputable def BFn (g : ℝ → ℝ) (r : ℝ) : ℝ := vFn g r / (1 - r)

noncomputable def βForm (g : ℝ → ℝ) : Form 4 1 :=
  fun p => AFn g (r1 p) • α1Form p + BFn g (r1 p) • α2Form p

structure GoodProfile (g : ℝ → ℝ) where
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  ε : ℝ
  hε_pos : 0 < ε
  hε_lt : ε < 1 / 2
  supp : ∀ s : ℝ, s ≤ ε ∨ 1 - ε ≤ s → g s = 0
  mom1 : ∫ s in (0 : ℝ)..1, s * g s = 0
  mom2 : ∫ s in (0 : ℝ)..1, (1 - s) * g s = 0

lemma uFn_eq_zero_of_le {g : ℝ → ℝ} (hg : GoodProfile g) {r : ℝ} (hr : r ≤ hg.ε) :
    uFn g r = 0 := by
  unfold uFn
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
    intervalIntegral.integral_zero]
  have hsle : s ≤ hg.ε := by
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨_, hsr⟩ | ⟨_, hs0⟩ <;> linarith [hg.hε_pos]
  rw [hg.supp s (Or.inl hsle), mul_zero]

lemma vFn_eq_zero_of_le {g : ℝ → ℝ} (hg : GoodProfile g) {r : ℝ} (hr : r ≤ hg.ε) :
    vFn g r = 0 := by
  unfold vFn
  have : ∫ s in (0 : ℝ)..r, (1 - s) * g s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
      intervalIntegral.integral_zero]
    have hsle : s ≤ hg.ε := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨_, hsr⟩ | ⟨_, hs0⟩ <;> linarith [hg.hε_pos]
    rw [hg.supp s (Or.inl hsle), mul_zero]
  rw [this, mul_zero]

lemma uFn_eq_zero_of_ge {g : ℝ → ℝ} (hg : GoodProfile g) {r : ℝ} (hr : 1 - hg.ε ≤ r) :
    uFn g r = 0 := by
  unfold uFn
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := r) (c := 1)
    ((continuous_id.mul hg.smooth.continuous).intervalIntegrable 0 r)
    ((continuous_id.mul hg.smooth.continuous).intervalIntegrable r 1)
  change (∫ s in (0 : ℝ)..r, s * g s) + (∫ s in r..1, s * g s) =
      ∫ s in (0 : ℝ)..1, s * g s at hsplit
  have htail : ∫ s in r..1, s * g s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
      intervalIntegral.integral_zero]
    have hsge : 1 - hg.ε ≤ s := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨hrs, _⟩ | ⟨h1s, _⟩ <;> linarith [hg.hε_pos]
    rw [hg.supp s (Or.inr hsge), mul_zero]
  rw [htail, add_zero, hg.mom1] at hsplit
  exact hsplit

lemma vFn_eq_zero_of_ge {g : ℝ → ℝ} (hg : GoodProfile g) {r : ℝ} (hr : 1 - hg.ε ≤ r) :
    vFn g r = 0 := by
  unfold vFn
  have hcont : Continuous (fun s : ℝ => (1 - s) * g s) :=
    (continuous_const.sub continuous_id).mul hg.smooth.continuous
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := r) (c := 1)
    (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r 1)
  have htail : ∫ s in r..1, (1 - s) * g s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
      intervalIntegral.integral_zero]
    have hsge : 1 - hg.ε ≤ s := by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨hrs, _⟩ | ⟨h1s, _⟩ <;> linarith [hg.hε_pos]
    rw [hg.supp s (Or.inr hsge), mul_zero]
  rw [htail, add_zero, hg.mom2] at hsplit
  rw [hsplit, mul_zero]

lemma contDiff_uFn {g : ℝ → ℝ} (hg : GoodProfile g) : ContDiff ℝ (⊤ : ℕ∞) (uFn g) :=
  contDiff_intervalIntegral (contDiff_id.mul hg.smooth)

lemma contDiff_vFn {g : ℝ → ℝ} (hg : GoodProfile g) : ContDiff ℝ (⊤ : ℕ∞) (vFn g) :=
  contDiff_const.mul (contDiff_intervalIntegral ((contDiff_const.sub contDiff_id).mul hg.smooth))

lemma contDiff_AFn {g : ℝ → ℝ} (hg : GoodProfile g) : ContDiff ℝ (⊤ : ℕ∞) (AFn g) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r < hg.ε
  · have hev : AFn g =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [AFn, uFn_eq_zero_of_le hg (le_of_lt hs)]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hrpos : r ≠ 0 := by linarith [hg.hε_pos]
    exact (contDiff_uFn hg).contDiffAt.div contDiffAt_id hrpos

lemma contDiff_BFn {g : ℝ → ℝ} (hg : GoodProfile g) : ContDiff ℝ (⊤ : ℕ∞) (BFn g) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : 1 - hg.ε < r
  · have hev : BFn g =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [BFn, vFn_eq_zero_of_ge hg (le_of_lt hs)]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr1 : 1 - r ≠ 0 := by linarith [hg.hε_pos]
    exact (contDiff_vFn hg).contDiffAt.div (contDiffAt_const.sub contDiffAt_id) hr1

lemma contDiff_βForm {g : ℝ → ℝ} (hg : GoodProfile g) : ContDiff ℝ (⊤ : ℕ∞) (βForm g) :=
  (((contDiff_AFn hg).comp contDiff_r1).smul contDiff_α1Form).add
    (((contDiff_BFn hg).comp contDiff_r1).smul contDiff_α2Form)

lemma pullback_βForm (g : ℝ → ℝ) (t : ℝ) (p : Eucl 4) :
    pullbackForm (φ t) (βForm g) p = βForm g p := by
  ext v
  simp only [pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_φ,
    φCLM_apply, βForm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, α1Form_apply, α2Form_apply, Function.comp_apply, r1_φ, α1Fun_φ, α2Fun_φ]

lemma hasDerivAt_AFn {g : ℝ → ℝ} (hg : GoodProfile g) (r : ℝ) :
    HasDerivAt (AFn g) (if r = 0 then 0 else g r - uFn g r / r ^ 2) r := by
  by_cases hr : r < hg.ε
  · have hev : AFn g =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [AFn, uFn_eq_zero_of_le hg (le_of_lt hs)]
    have h0 : HasDerivAt (AFn g) 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    convert h0 using 1
    split_ifs with h0'
    · rfl
    · rw [hg.supp r (Or.inl (le_of_lt hr)), uFn_eq_zero_of_le hg (le_of_lt hr)]; ring
  · have hrne : r ≠ 0 := by linarith [hg.hε_pos]
    have hu : HasDerivAt (uFn g) (r * g r) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_id.mul hg.smooth.continuous).intervalIntegrable 0 r)
        ((continuous_id.mul hg.smooth.continuous).stronglyMeasurableAtFilter _ _)
        (continuous_id.mul hg.smooth.continuous).continuousAt
    have h := hu.fun_div (hasDerivAt_id r) hrne
    have hval : (if r = 0 then 0 else g r - uFn g r / r ^ 2) =
        (r * g r * r - uFn g r * 1) / r ^ 2 := by
      rw [if_neg hrne]; field_simp [hrne]
    rw [hval]
    exact h

lemma hasDerivAt_BFn {g : ℝ → ℝ} (hg : GoodProfile g) (r : ℝ) :
    HasDerivAt (BFn g) (if r = 1 then 0 else b⁻¹ * g r + vFn g r / (1 - r) ^ 2) r := by
  by_cases hr : 1 - hg.ε < r
  · have hev : BFn g =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [BFn, vFn_eq_zero_of_ge hg (le_of_lt hs)]
    have h0 : HasDerivAt (BFn g) 0 r := (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    convert h0 using 1
    split_ifs with h1'
    · rfl
    · rw [hg.supp r (Or.inr (le_of_lt hr)), vFn_eq_zero_of_ge hg (le_of_lt hr)]; ring
  · have hr1 : 1 - r ≠ 0 := by linarith [hg.hε_pos]
    have hrne : r ≠ 1 := (sub_ne_zero.mp hr1).symm
    have hv : HasDerivAt (vFn g) (b⁻¹ * ((1 - r) * g r)) r :=
      (intervalIntegral.integral_hasDerivAt_right
        (((continuous_const.sub continuous_id).mul hg.smooth.continuous).intervalIntegrable 0 r)
        (((continuous_const.sub continuous_id).mul hg.smooth.continuous).stronglyMeasurableAtFilter _ _)
        ((continuous_const.sub continuous_id).mul hg.smooth.continuous).continuousAt).const_mul b⁻¹
    have h := hv.fun_div ((hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)) hr1
    have hval : (if r = 1 then 0 else b⁻¹ * g r + vFn g r / (1 - r) ^ 2) =
        (b⁻¹ * ((1 - r) * g r) * (1 - r) - vFn g r * (0 - 1)) / (1 - r) ^ 2 := by
      rw [if_neg hrne]; field_simp [hr1, hb_ne]; ring
    rw [hval]
    exact h

lemma hasFDerivAt_r1 (p : Eucl 4) :
    HasFDerivAt r1 ((2 : ℝ) • (p 0 • proj4 0 + p 1 • proj4 1)) p := by
  have h0 : HasFDerivAt (fun q : Eucl 4 => q 0 ^ 2) ((2 * p 0) • proj4 0) p := by
    have hL : (2 * p 0) • proj4 0 = ((2 : ℕ) • (proj4 0) p ^ (2 - 1)) • proj4 0 := by
      ext v; simp [proj4]
    rw [hL]; exact ((proj4 0).hasFDerivAt (x := p)).pow 2
  have h1 : HasFDerivAt (fun q : Eucl 4 => q 1 ^ 2) ((2 * p 1) • proj4 1) p := by
    have hL : (2 * p 1) • proj4 1 = ((2 : ℕ) • (proj4 1) p ^ (2 - 1)) • proj4 1 := by
      ext v; simp [proj4]
    rw [hL]; exact ((proj4 1).hasFDerivAt (x := p)).pow 2
  have hL : (2 : ℝ) • (p 0 • proj4 0 + p 1 • proj4 1) =
      (2 * p 0) • proj4 0 + (2 * p 1) • proj4 1 := by
    ext v; simp [proj4]; ring
  rw [hL]
  exact h0.fun_add h1

lemma extDeriv_βForm {g : ℝ → ℝ} (hg : GoodProfile g) {p v w : Eucl 4}
    (hp : p ∈ S3) (hv : dot p v = 0) (hw : dot p w = 0) :
    extDeriv (βForm g) p ![v, w] =
      g (r1 p) * (2 * (p 0 * v 0 + p 1 * v 1) * θFun p w -
        2 * (p 0 * w 0 + p 1 * w 1) * θFun p v) := by
  have hAcd : ContDiff ℝ (⊤ : ℕ∞) (fun q => AFn g (r1 q)) := (contDiff_AFn hg).comp contDiff_r1
  have hBcd : ContDiff ℝ (⊤ : ℕ∞) (fun q => BFn g (r1 q)) := (contDiff_BFn hg).comp contDiff_r1
  have hsplit : extDeriv (βForm g) p ![v, w] =
      extDeriv (fun q => AFn g (r1 q) • α1Form q) p ![v, w] +
      extDeriv (fun q => BFn g (r1 q) • α2Form q) p ![v, w] := by
    have h := extDeriv_add ((hAcd.smul contDiff_α1Form).differentiable (by simp) p)
      ((hBcd.smul contDiff_α2Form).differentiable (by simp) p)
    exact congr_arg (fun L => L ![v, w]) h
  rw [hsplit, extDeriv_smul_oneForm hAcd contDiff_α1Form,
    extDeriv_smul_oneForm hBcd contDiff_α2Form, extDeriv_α1Form, extDeriv_α2Form]
  have hdA : fderiv ℝ (fun q => AFn g (r1 q)) p =
      (if r1 p = 0 then 0 else g (r1 p) - uFn g (r1 p) / r1 p ^ 2) •
        ((2 : ℝ) • (p 0 • proj4 0 + p 1 • proj4 1)) :=
    ((hasDerivAt_AFn hg (r1 p)).comp_hasFDerivAt p (hasFDerivAt_r1 p)).fderiv
  have hdB : fderiv ℝ (fun q => BFn g (r1 q)) p =
      (if r1 p = 1 then 0 else b⁻¹ * g (r1 p) + vFn g (r1 p) / (1 - r1 p) ^ 2) •
        ((2 : ℝ) • (p 0 • proj4 0 + p 1 • proj4 1)) :=
    ((hasDerivAt_BFn hg (r1 p)).comp_hasFDerivAt p (hasFDerivAt_r1 p)).fderiv
  rw [hdA, hdB]
  simp only [smul_apply, add_apply, proj4, ContinuousLinearMap.proj_apply, smul_eq_mul,
    α1Form_apply, α2Form_apply, Matrix.cons_val_zero]
  have hterm1 :
      (2 * (p 0 * v 0 + p 1 * v 1) * (if r1 p = 0 then 0 else g (r1 p) - uFn g (r1 p) / r1 p ^ 2) *
          α1Fun p w -
        2 * (p 0 * w 0 + p 1 * w 1) * (if r1 p = 0 then 0 else g (r1 p) - uFn g (r1 p) / r1 p ^ 2) *
          α1Fun p v) +
        AFn g (r1 p) * (2 * (v 0 * w 1 - v 1 * w 0)) =
      g (r1 p) * (2 * (p 0 * v 0 + p 1 * v 1) * α1Fun p w -
        2 * (p 0 * w 0 + p 1 * w 1) * α1Fun p v) := by
    by_cases hr0 : r1 p = 0
    · have hp0 : p 0 = 0 := by unfold r1 at hr0; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have hp1 : p 1 = 0 := by unfold r1 at hr0; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      simp [hr0, AFn, uFn_eq_zero_of_le hg hg.hε_pos.le, hp0, hp1]
    · rw [if_neg hr0]
      have hid : 2 * (p 0 * v 0 + p 1 * v 1) * α1Fun p w -
          2 * (p 0 * w 0 + p 1 * w 1) * α1Fun p v =
          r1 p * (2 * (v 0 * w 1 - v 1 * w 0)) := by
        simp only [α1Fun, r1]; ring
      unfold AFn
      calc (2 * (p 0 * v 0 + p 1 * v 1) * (g (r1 p) - uFn g (r1 p) / r1 p ^ 2) * α1Fun p w -
              2 * (p 0 * w 0 + p 1 * w 1) * (g (r1 p) - uFn g (r1 p) / r1 p ^ 2) * α1Fun p v) +
              uFn g (r1 p) / r1 p * (2 * (v 0 * w 1 - v 1 * w 0))
          = (g (r1 p) - uFn g (r1 p) / r1 p ^ 2) *
              (2 * (p 0 * v 0 + p 1 * v 1) * α1Fun p w -
                2 * (p 0 * w 0 + p 1 * w 1) * α1Fun p v) +
              uFn g (r1 p) / r1 p * (2 * (v 0 * w 1 - v 1 * w 0)) := by ring
        _ = g (r1 p) * (2 * (p 0 * v 0 + p 1 * v 1) * α1Fun p w -
              2 * (p 0 * w 0 + p 1 * w 1) * α1Fun p v) -
            uFn g (r1 p) / r1 p ^ 2 * (r1 p * (2 * (v 0 * w 1 - v 1 * w 0))) +
            uFn g (r1 p) / r1 p * (2 * (v 0 * w 1 - v 1 * w 0)) := by
            rw [sub_mul, hid]
        _ = g (r1 p) * (2 * (p 0 * v 0 + p 1 * v 1) * α1Fun p w -
              2 * (p 0 * w 0 + p 1 * w 1) * α1Fun p v) := by
            field_simp [hr0]; ring
  have hterm2 :
      (2 * (p 0 * v 0 + p 1 * v 1) *
          (if r1 p = 1 then 0 else b⁻¹ * g (r1 p) + vFn g (r1 p) / (1 - r1 p) ^ 2) * α2Fun p w -
        2 * (p 0 * w 0 + p 1 * w 1) *
          (if r1 p = 1 then 0 else b⁻¹ * g (r1 p) + vFn g (r1 p) / (1 - r1 p) ^ 2) * α2Fun p v) +
        BFn g (r1 p) * (2 * (v 2 * w 3 - v 3 * w 2)) =
      g (r1 p) * b⁻¹ * (2 * (p 0 * v 0 + p 1 * v 1) * α2Fun p w -
        2 * (p 0 * w 0 + p 1 * w 1) * α2Fun p v) := by
    have hr12 : 1 - r1 p = r2 p := by
      have : r1 p + r2 p = 1 := by rw [← sqNorm_eq]; exact hp
      linarith
    by_cases hr1eq : r1 p = 1
    · have hr20 : r2 p = 0 := by linarith
      have hp2 : p 2 = 0 := by unfold r2 at hr20; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      have hp3 : p 3 = 0 := by unfold r2 at hr20; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      simp [hr1eq, BFn, α2Fun, hp2, hp3]
    · rw [if_neg hr1eq]
      have h1r : 1 - r1 p ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1eq)
      have hv_tan : p 0 * v 0 + p 1 * v 1 = -(p 2 * v 2 + p 3 * v 3) := by
        unfold dot at hv; linarith
      have hw_tan : p 0 * w 0 + p 1 * w 1 = -(p 2 * w 2 + p 3 * w 3) := by
        unfold dot at hw; linarith
      have hid : 2 * (p 0 * v 0 + p 1 * v 1) * α2Fun p w -
          2 * (p 0 * w 0 + p 1 * w 1) * α2Fun p v =
          -(1 - r1 p) * (2 * (v 2 * w 3 - v 3 * w 2)) := by
        rw [hv_tan, hw_tan, hr12]
        simp only [α2Fun, r2]; ring
      unfold BFn
      calc (2 * (p 0 * v 0 + p 1 * v 1) * (b⁻¹ * g (r1 p) + vFn g (r1 p) / (1 - r1 p) ^ 2) *
              α2Fun p w -
            2 * (p 0 * w 0 + p 1 * w 1) * (b⁻¹ * g (r1 p) + vFn g (r1 p) / (1 - r1 p) ^ 2) *
              α2Fun p v) +
            vFn g (r1 p) / (1 - r1 p) * (2 * (v 2 * w 3 - v 3 * w 2))
          = (b⁻¹ * g (r1 p) + vFn g (r1 p) / (1 - r1 p) ^ 2) *
              (2 * (p 0 * v 0 + p 1 * v 1) * α2Fun p w -
                2 * (p 0 * w 0 + p 1 * w 1) * α2Fun p v) +
              vFn g (r1 p) / (1 - r1 p) * (2 * (v 2 * w 3 - v 3 * w 2)) := by ring
        _ = g (r1 p) * b⁻¹ * (2 * (p 0 * v 0 + p 1 * v 1) * α2Fun p w -
              2 * (p 0 * w 0 + p 1 * w 1) * α2Fun p v) +
            vFn g (r1 p) / (1 - r1 p) ^ 2 * (-(1 - r1 p) * (2 * (v 2 * w 3 - v 3 * w 2))) +
            vFn g (r1 p) / (1 - r1 p) * (2 * (v 2 * w 3 - v 3 * w 2)) := by
            rw [add_mul, hid]; ring
        _ = g (r1 p) * b⁻¹ * (2 * (p 0 * v 0 + p 1 * v 1) * α2Fun p w -
              2 * (p 0 * w 0 + p 1 * w 1) * α2Fun p v) := by
            field_simp [h1r]; ring
  simp only [θFun]
  linear_combination hterm1 + hterm2

lemma βForm_mem_cocycles {g : ℝ → ℝ} (hg : GoodProfile g) :
    βForm g ∈ Cocycles S3 D 1 := by
  refine ⟨contDiff_βForm hg, fun p hp v hv => ?_⟩
  have hveq : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hveq, extDeriv_βForm hg hp (hv 0).1 (hv 1).1, (hv 0).2, (hv 1).2]
  ring

lemma closedCoboundary1_extDeriv_eq_zero {α : Form 4 1} (hα : α ∈ ClosedCoboundaries S3 D 1)
    {p v w : Eucl 4} (hp : p ∈ S3) (hv : dot p v = 0) (hw : dot p w = 0) :
    extDeriv α p ![v, w] = 0 := by
  by_contra hne
  set M : ℝ := |extDeriv α p ![v, w]|
  have hM : 0 < M := abs_pos.mpr hne
  set C : ℝ := 2 * (‖v‖ + 1) * (‖w‖ + 1)
  have hC : 0 < C := by positivity
  rcases hα.2 1 (M / C) (div_pos hM hC) with ⟨η, hη, ζ, hζ, hbound⟩
  have hb1 : ‖iteratedFDeriv ℝ 1 (α - extDeriv η - ζ) p‖ < M / C :=
    hbound 1 le_rfl p hp
  have hfd : ‖fderiv ℝ (α - extDeriv η - ζ) p‖ = ‖iteratedFDeriv ℝ 1 (α - extDeriv η - ζ) p‖ :=
    (norm_iteratedFDeriv_one (f := α - extDeriv η - ζ) (x := p)).symm
  have hed_norm : ‖extDeriv (α - extDeriv η - ζ) p‖ ≤ 2 * ‖fderiv ℝ (α - extDeriv η - ζ) p‖ := by
    have h := ContinuousAlternatingMap.norm_alternatizeUncurryFin_le
      (f := fderiv ℝ (α - extDeriv η - ζ) p)
    change ‖ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (α - extDeriv η - ζ) p)‖ ≤
      2 * ‖fderiv ℝ (α - extDeriv η - ζ) p‖
    norm_num at h
    exact h
  have hed_eq : extDeriv (α - extDeriv η - ζ) p ![v, w] = extDeriv α p ![v, w] := by
    have hed_η_cd : ContDiff ℝ (⊤ : ℕ∞) (extDeriv η) := by
      have heq : extDeriv η =
          (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl 4) ℝ) ∘ fderiv ℝ η :=
        funext fun _ => (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm
      rw [heq]
      exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Eucl 4) ℝ).contDiff.comp
        (hη.fderiv_right (m := (⊤ : ℕ∞)) (by
          rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top))
    have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (α - extDeriv η) := hα.1.sub hed_η_cd
    rw [extDeriv_sub_apply hcd1 hζ.1 p, extDeriv_sub_apply hα.1 hed_η_cd p]
    change (extDeriv α p ![v, w] - extDeriv (extDeriv η) p ![v, w]) - extDeriv ζ p ![v, w] =
        extDeriv α p ![v, w]
    have hdd : extDeriv (extDeriv η) = 0 :=
      extDeriv_extDeriv hη (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top)
    have hζ0 : extDeriv ζ p ![v, w] = 0 := subcomplex1_extDeriv_vanishes_on_TS3 hζ hp hv hw
    rw [hdd]
    have h0 : (0 : Form 4 2) p ![v, w] = 0 := rfl
    rw [h0, hζ0]; ring
  have hle : M ≤ ‖extDeriv (α - extDeriv η - ζ) p‖ * (‖v‖ * ‖w‖) := by
    have h := (extDeriv (α - extDeriv η - ζ) p).le_opNorm ![v, w]
    rw [hed_eq, Real.norm_eq_abs, Fin.prod_univ_two] at h
    simpa [M] using h
  have hlt : ‖extDeriv (α - extDeriv η - ζ) p‖ * (‖v‖ * ‖w‖) < M := by
    have hvw : ‖v‖ * ‖w‖ ≤ (‖v‖ + 1) * (‖w‖ + 1) := by
      nlinarith [norm_nonneg v, norm_nonneg w]
    have hnorm_lt : ‖extDeriv (α - extDeriv η - ζ) p‖ < 2 * (M / C) := by
      linarith [hed_norm, hfd, hb1]
    calc ‖extDeriv (α - extDeriv η - ζ) p‖ * (‖v‖ * ‖w‖)
        ≤ ‖extDeriv (α - extDeriv η - ζ) p‖ * ((‖v‖ + 1) * (‖w‖ + 1)) :=
          mul_le_mul_of_nonneg_left hvw (norm_nonneg _)
      _ < (2 * (M / C)) * ((‖v‖ + 1) * (‖w‖ + 1)) :=
          mul_lt_mul_of_pos_right hnorm_lt (by positivity)
      _ = M := by simp only [C]; field_simp [hC.ne']
  linarith

/-- Build a nonzero `GoodProfile` supported strictly inside `(a0, b0) ⊂ (0, 1)`. -/
lemma exists_goodProfile_on_Ioo {a0 b0 : ℝ} (ha0 : 0 < a0) (hab : a0 < b0) (hb0 : b0 < 1) :
    ∃ g : ℝ → ℝ, Nonempty (GoodProfile g) ∧ (∀ s, s ≤ a0 ∨ b0 ≤ s → g s = 0) ∧
      ∃ x ∈ Set.Ioo a0 b0, g x ≠ 0 := by
  set w : ℝ := (b0 - a0) / 3
  have hw : 0 < w := by positivity
  let ctr : Fin 3 → ℝ := fun j => a0 + ((j : ℕ) : ℝ) * w + w / 2
  let bump : (j : Fin 3) → ContDiffBump (ctr j) := fun j =>
    { rIn := w / 6
      rOut := w / 3
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsupp_bump : ∀ (j : Fin 3) (s : ℝ),
      |s - ctr j| ≥ w / 3 → bump j s = 0 := fun j s hs =>
    (bump j).zero_of_le_dist (by simpa [Real.dist_eq] using hs)
  have hdisj : ∀ (j k : Fin 3), j ≠ k → bump j (ctr k) = 0 := by
    intro j k hjk
    apply hsupp_bump
    have hdiff : |(ctr k : ℝ) - ctr j| ≥ w := by
      fin_cases j <;> fin_cases k <;> simp_all [ctr] <;>
        (first | rw [abs_of_pos (by linarith)] | rw [abs_of_neg (by linarith)]) <;> linarith
    linarith
  have hself : ∀ j : Fin 3, bump j (ctr j) = 1 := fun j =>
    (bump j).one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  let m1 : Fin 3 → ℝ := fun j => ∫ s in (0 : ℝ)..1, s * bump j s
  let m2 : Fin 3 → ℝ := fun j => ∫ s in (0 : ℝ)..1, (1 - s) * bump j s
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun c => ![∑ j : Fin 3, c j * m1 j, ∑ j : Fin 3, c j * m2 j]
      map_add' := fun c₁ c₂ => by
        ext i; fin_cases i <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun r c => by
        ext i; fin_cases i <;> simp [Finset.mul_sum, mul_assoc] }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp at hle
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨c, hc_ker, hc_ne⟩
  let g : ℝ → ℝ := fun s => ∑ j : Fin 3, c j * bump j s
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    ContDiff.sum fun j _ => contDiff_const.mul (bump j).contDiff
  have hg_out : ∀ s, s ≤ a0 ∨ b0 ≤ s → g s = 0 := by
    intro s hs
    apply Finset.sum_eq_zero; intro j _
    have hdist : |s - ctr j| ≥ w / 3 := by
      have hlo : a0 + w / 2 ≤ ctr j := by
        fin_cases j <;> simp [ctr] <;> linarith
      have hhi : ctr j ≤ b0 - w / 2 := by
        fin_cases j <;> simp [ctr, w] <;> linarith
      rcases hs with hsa | hsb
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    rw [hsupp_bump j s hdist, mul_zero]
  set ε : ℝ := min (a0 / 2) ((1 - b0) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt : ε < 1 / 2 := by
    have h1 : ε ≤ a0 / 2 := min_le_left _ _
    have h2 : ε ≤ (1 - b0) / 2 := min_le_right _ _
    linarith
  have hmom1 : ∫ s in (0 : ℝ)..1, s * g s = 0 := by
    have heq : (fun s => s * g s) = fun s => ∑ j : Fin 3, c j * (s * bump j s) := by
      ext s; simp only [g, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      exact congr_fun hc_ker 0
    · intro j _
      exact (continuous_const.mul (continuous_id.mul (bump j).continuous)).intervalIntegrable 0 1
  have hmom2 : ∫ s in (0 : ℝ)..1, (1 - s) * g s = 0 := by
    have heq : (fun s => (1 - s) * g s) = fun s => ∑ j : Fin 3, c j * ((1 - s) * bump j s) := by
      ext s; simp only [g, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      exact congr_fun hc_ker 1
    · intro j _
      exact (continuous_const.mul ((continuous_const.sub continuous_id).mul
        (bump j).continuous)).intervalIntegrable 0 1
  have hgp : GoodProfile g :=
    { smooth := hg_cd
      ε := ε
      hε_pos := hε_pos
      hε_lt := hε_lt
      supp := fun s hs => hg_out s (by
        have h1 : ε ≤ a0 / 2 := min_le_left _ _
        have h2 : ε ≤ (1 - b0) / 2 := min_le_right _ _
        rcases hs with hlo | hhi
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
      mom1 := hmom1
      mom2 := hmom2 }
  have hex : ∃ x ∈ Set.Ioo a0 b0, g x ≠ 0 := by
    have hj : ∃ j : Fin 3, c j ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    rcases hj with ⟨j₀, hj₀⟩
    refine ⟨ctr j₀, ?_, ?_⟩
    · constructor
      · fin_cases j₀ <;> simp [ctr] <;> linarith
      · fin_cases j₀ <;> simp [ctr, w] <;> linarith
    · have hval : g (ctr j₀) = c j₀ := by
        unfold g
        rw [Finset.sum_eq_single j₀]
        · rw [hself j₀, mul_one]
        · intro k _ hk; rw [hdisj k j₀ hk, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hval]; exact hj₀
  exact ⟨g, ⟨hgp⟩, hg_out, hex⟩

lemma exists_goodProfile_seq :
    ∃ gSeq : ℕ → ℝ → ℝ,
      (∀ k : ℕ, Nonempty (GoodProfile (gSeq k))) ∧
      (∀ (k : ℕ) (s : ℝ), s ≤ (1 : ℝ) / ((k : ℝ) + 3) ∨ (1 : ℝ) / ((k : ℝ) + 2) ≤ s → gSeq k s = 0) ∧
      (∀ k : ℕ, ∃ x ∈ Set.Ioo ((1 : ℝ) / ((k : ℝ) + 3)) ((1 : ℝ) / ((k : ℝ) + 2)), gSeq k x ≠ 0) := by
  have h : ∀ k : ℕ, ∃ g : ℝ → ℝ,
      Nonempty (GoodProfile g) ∧
      (∀ s, s ≤ (1 : ℝ) / ((k : ℝ) + 3) ∨ (1 : ℝ) / ((k : ℝ) + 2) ≤ s → g s = 0) ∧
      ∃ x ∈ Set.Ioo ((1 : ℝ) / ((k : ℝ) + 3)) ((1 : ℝ) / ((k : ℝ) + 2)), g x ≠ 0 := by
    intro k
    have ha0 : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
    have hab : (1 : ℝ) / ((k : ℝ) + 3) < 1 / ((k : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hb0 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    exact exists_goodProfile_on_Ioo ha0 hab hb0
  choose gSeq hgp hsupp hex using h
  exact ⟨gSeq, hgp, hsupp, hex⟩

/-- A compact operator on a Hausdorff TVS over `ℝ` cannot act as a nonzero scalar on an
infinite-dimensional subspace. -/
lemma finiteDimensional_of_isCompactOperator_smul {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) {c : ℝ} (hc : c ≠ 0)
    {W : Submodule ℝ E} (hW : ∀ w ∈ W, T w = c • w) :
    FiniteDimensional ℝ W := by
  let F : Submodule ℝ E := W.topologicalClosure
  have hF_closed : IsClosed (F : Set E) := W.isClosed_topologicalClosure
  have hF_eq : ∀ x ∈ F, T x = c • x := by
    have hclosed : IsClosed {x : E | T x = c • x} :=
      isClosed_eq T.continuous (continuous_const_smul c)
    have hsub : (W : Set E) ⊆ {x : E | T x = c • x} := fun w hw => hW w hw
    exact fun x hx => hclosed.closure_subset_iff.mpr hsub hx
  rcases hT with ⟨K, hK_comp, hK_nhds⟩
  let K' : Set E := (fun x => c⁻¹ • x) '' K
  have hK'_comp : IsCompact K' := hK_comp.image (continuous_const_smul c⁻¹)
  let KF : Set F := ((↑) : F → E) ⁻¹' K'
  have hKF_comp : IsCompact KF := by
    have hcomp_inter : IsCompact (K' ∩ (F : Set E)) := hK'_comp.inter_right hF_closed
    have hemb : Topology.IsClosedEmbedding ((↑) : F → E) := hF_closed.isClosedEmbedding_subtypeVal
    have hpre : ((↑) : F → E) ⁻¹' (K' ∩ (F : Set E)) = KF := by
      ext x; simp [KF]
    rw [← hpre]
    exact hemb.isCompact_preimage hcomp_inter
  have hKF_nhds : KF ∈ (𝓝 (0 : F)) := by
    have hcont : ContinuousAt ((↑) : F → E) 0 := continuous_subtype_val.continuousAt
    have hpre : ((↑) : F → E) ⁻¹' (T ⁻¹' K) ∈ 𝓝 (0 : F) :=
      hcont.preimage_mem_nhds (by simpa using hK_nhds)
    refine Filter.mem_of_superset hpre fun x hx => ?_
    change T (x : E) ∈ K at hx
    rw [hF_eq x.1 x.2] at hx
    show (x : E) ∈ (fun y => c⁻¹ • y) '' K
    refine ⟨c • (x : E), hx, ?_⟩
    dsimp
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hid_comp : IsCompactOperator (id : F → F) := ⟨KF, hKF_comp, hKF_nhds⟩
  have hF_fin : FiniteDimensional ℝ F := FiniteDimensional.of_isCompactOperator_id hid_comp
  let incl : W →ₗ[ℝ] F := Submodule.inclusion W.le_topologicalClosure
  exact Module.Finite.of_injective incl (Submodule.inclusion_injective W.le_topologicalClosure)

lemma not_admitsCompactSmearedPullback_1 : ¬ AdmitsCompactSmearedPullback S3 D φ 1 := by
  rintro ⟨E, _, _, _, _, _, _, ι, hι_inj, hT_all⟩
  let ψB : ContDiffBump (2 : ℝ) :=
    { rIn := 1 / 2
      rOut := 1
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hψ_supp : tsupport (ψB : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ) := by
    rw [ψB.tsupport_eq]
    intro t ht
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    change 0 < t
    linarith [show ψB.rOut = 1 from rfl]
  have hψ_int_pos : 0 < ∫ t : ℝ, ψB t := ψB.integral_pos (μ := volume)
  rcases hT_all ψB ψB.contDiff ψB.hasCompactSupport hψ_supp with ⟨T, hT_comp, hT_inv⟩
  rcases exists_goodProfile_seq with ⟨gSeq, hgp_ne, hsupp, hex⟩
  let hgp : ∀ k, GoodProfile (gSeq k) := fun k => Classical.choice (hgp_ne k)
  let βCoc : ℕ → Cocycles S3 D 1 := fun k => ⟨βForm (gSeq k), βForm_mem_cocycles (hgp k)⟩
  let u : ℕ → E := fun k => ι (cohomologyClass (βCoc k))
  have hu_li : LinearIndependent ℝ u := by
    rw [linearIndependent_iff']
    intro s d hsum k₀ hk₀
    have hsum_H : ∑ k ∈ s, d k • cohomologyClass (βCoc k) = 0 := by
      apply hι_inj
      rw [map_sum, map_zero]
      simpa [u, map_smul] using hsum
    have hmem_cb : (∑ k ∈ s, d k • βForm (gSeq k)) ∈ ClosedCoboundaries S3 D 1 := by
      have hq0 : (ClosedCoboundaries S3 D 1).mkQ (∑ k ∈ s, d k • βForm (gSeq k)) = 0 := by
        have hval := congr_arg Subtype.val hsum_H
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero,
          cohomologyClass] at hval
        simpa [map_sum, map_smul, βCoc] using hval
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq0
    rcases hex k₀ with ⟨x₀, ⟨hx₀_lo, hx₀_hi⟩, hg_ne⟩
    have hx₀_pos : 0 < x₀ := lt_trans (by positivity) hx₀_lo
    have hx₀_lt1 : x₀ < 1 := lt_trans hx₀_hi (by rw [div_lt_one (by positivity)]; linarith)
    let p₀ : Eucl 4 := ![Real.sqrt x₀, 0, Real.sqrt (1 - x₀), 0]
    have hp₀ : p₀ ∈ S3 := by
      change sqNorm p₀ = 1
      simp only [sqNorm, dot, p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.mul_self_sqrt hx₀_pos.le, Real.mul_self_sqrt (by linarith)]
      ring
    have hr1_p₀ : r1 p₀ = x₀ := by
      simp only [r1, p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sq_sqrt hx₀_pos.le]; ring
    let v₀ : Eucl 4 := ![(1 - x₀) * Real.sqrt x₀, 0, -x₀ * Real.sqrt (1 - x₀), 0]
    have hv₀_dot : dot p₀ v₀ = 0 := by
      simp only [dot, p₀, v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h1 : Real.sqrt x₀ * ((1 - x₀) * Real.sqrt x₀) = (1 - x₀) * (Real.sqrt x₀ * Real.sqrt x₀) := by ring
      have h2 : Real.sqrt (1 - x₀) * (-x₀ * Real.sqrt (1 - x₀)) = -x₀ * (Real.sqrt (1 - x₀) * Real.sqrt (1 - x₀)) := by ring
      rw [h1, h2, Real.mul_self_sqrt hx₀_pos.le, Real.mul_self_sqrt (by linarith)]
      ring
    have hv₀_θ : θFun p₀ v₀ = 0 := by
      simp [θFun, α1Fun, α2Fun, p₀, v₀]
    have hed0 : extDeriv (∑ k ∈ s, d k • βForm (gSeq k)) p₀ ![v₀, X p₀] = 0 :=
      closedCoboundary1_extDeriv_eq_zero hmem_cb hp₀ hv₀_dot (dot_X p₀)
    have hed_sum : extDeriv (∑ k ∈ s, d k • βForm (gSeq k)) p₀ ![v₀, X p₀] =
        ∑ k ∈ s, d k * extDeriv (βForm (gSeq k)) p₀ ![v₀, X p₀] := by
      clear hed0 hmem_cb hsum_H hsum hk₀
      induction s using Finset.cons_induction with
      | empty =>
        have h0 : extDeriv (0 : Form 4 1) p₀ = 0 := by
          change ContinuousAlternatingMap.alternatizeUncurryFin
            (fderiv ℝ (fun _ : Eucl 4 => (0 : Eucl 4 [⋀^Fin 1]→L[ℝ] ℝ)) p₀) = 0
          rw [fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
        simp [h0]
      | cons a s' has ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hcd_a : ContDiff ℝ (⊤ : ℕ∞) (d a • βForm (gSeq a)) :=
          (contDiff_βForm (hgp a)).const_smul (d a)
        have hcd_s' : ContDiff ℝ (⊤ : ℕ∞) (∑ k ∈ s', d k • βForm (gSeq k)) := by
          have heq : (∑ k ∈ s', d k • βForm (gSeq k)) =
              fun x => ∑ k ∈ s', d k • βForm (gSeq k) x := by
            ext x v; simp [Finset.sum_apply]
          rw [heq]
          exact ContDiff.sum fun k _ => (contDiff_βForm (hgp k)).const_smul (d k)
        rw [extDeriv_add (hcd_a.differentiable (by simp) p₀) (hcd_s'.differentiable (by simp) p₀)]
        change extDeriv (d a • βForm (gSeq a)) p₀ ![v₀, X p₀] +
            extDeriv (∑ k ∈ s', d k • βForm (gSeq k)) p₀ ![v₀, X p₀] = _
        rw [extDeriv_smul, ih]
        rfl
    rw [hed_sum] at hed0
    have hsingle : ∑ k ∈ s, d k * extDeriv (βForm (gSeq k)) p₀ ![v₀, X p₀] =
        d k₀ * extDeriv (βForm (gSeq k₀)) p₀ ![v₀, X p₀] := by
      apply Finset.sum_eq_single k₀
      · intro k _ hkne
        rw [extDeriv_βForm (hgp k) hp₀ hv₀_dot (dot_X p₀), hr1_p₀]
        have hgk0 : gSeq k x₀ = 0 := by
          apply hsupp k
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · left
            have hle : (k : ℝ) + 3 ≤ (k₀ : ℝ) + 2 := by exact_mod_cast (by omega : k + 3 ≤ k₀ + 2)
            have : (1 : ℝ) / ((k₀ : ℝ) + 2) ≤ 1 / ((k : ℝ) + 3) :=
              one_div_le_one_div_of_le (by positivity) hle
            linarith
          · right
            have hle : (k₀ : ℝ) + 3 ≤ (k : ℝ) + 2 := by exact_mod_cast (by omega : k₀ + 3 ≤ k + 2)
            have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k₀ : ℝ) + 3) :=
              one_div_le_one_div_of_le (by positivity) hle
            linarith
        rw [hgk0, zero_mul, mul_zero]
      · intro h; exact absurd hk₀ h
    rw [hsingle, extDeriv_βForm (hgp k₀) hp₀ hv₀_dot (dot_X p₀), hr1_p₀, hv₀_θ,
      θFun_X, hp₀] at hed0
    have hcoeff : 2 * (p₀ 0 * v₀ 0 + p₀ 1 * v₀ 1) * 1 -
        2 * (p₀ 0 * X p₀ 0 + p₀ 1 * X p₀ 1) * 0 = 2 * x₀ * (1 - x₀) := by
      simp only [p₀, v₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : Real.sqrt x₀ * ((1 - x₀) * Real.sqrt x₀) = (1 - x₀) * (Real.sqrt x₀ * Real.sqrt x₀) := by ring
      rw [h1, Real.mul_self_sqrt hx₀_pos.le]
      ring
    rw [hcoeff] at hed0
    have hnz : gSeq k₀ x₀ * (2 * x₀ * (1 - x₀)) ≠ 0 :=
      mul_ne_zero hg_ne (by positivity)
    exact (mul_eq_zero.mp hed0).resolve_right hnz
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have hTW : ∀ w ∈ W, T w = (∫ t : ℝ, ψB t) • w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      exact hT_inv (βCoc k) (fun t p _ => pullback_βForm (gSeq k) t p)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
    | smul r x _ hx => rw [map_smul, hx, smul_comm]
  have hW_fin : FiniteDimensional ℝ W :=
    finiteDimensional_of_isCompactOperator_smul hT_comp hψ_int_pos.ne' hTW
  let uW : ℕ → W := fun k => ⟨u k, Submodule.subset_span ⟨k, rfl⟩⟩
  have huW_li : LinearIndependent ℝ uW := by
    rw [linearIndependent_iff'] at hu_li ⊢
    intro s d hd
    exact hu_li s d (by simpa [uW] using congr_arg Subtype.val hd)
  have hcard : ∀ n : ℕ, n ≤ Module.finrank ℝ W := by
    intro n
    have hli_n : LinearIndependent ℝ (fun i : Fin n => uW i.val) :=
      huW_li.comp Fin.val Fin.val_injective
    simpa [Fintype.card_fin] using hli_n.fintype_card_le_finrank
  have hlt := hcard (Module.finrank ℝ W + 1)
  omega

end OMA.P_mo_335820

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335820.main) := by
  intro hmain
  open OMA.P_mo_335820 in
  have hres := hmain 2 1 S3 D X φ
    isClosedSmoothSubmanifold_S3
    isSmoothDistribution_S3_D
    isTransversePreservingFlow_S3
    hasFinitelyManyNondegeneratePeriodicOrbits_S3
  rcases hres with hcomp | ⟨⟨k, hk_even, hk_inf⟩, _⟩
  · exact not_admitsCompactSmearedPullback_1 (hcomp 1)
  · exact hk_inf (finite_H_even hk_even)
