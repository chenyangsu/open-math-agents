import Mathlib

/-!
# Subrepresentations and the induced map on Lie algebra cohomology

Source: https://mathoverflow.net/questions/436220
Credit: @chenyangsu

Let G = GL(2n, R) with n >= 2 (the concrete question takes n = 2, G = GL(4, R)), B the upper
triangular Borel subgroup, and P_{(2,...,2)} the standard parabolic subgroup with Levi
GL(2, R)^n. For each odd positive integer i = 2k + 1, let D_i be the unitary discrete series
(gl_2, O(2) R_{>0})-module of GL(2, R) whose lowest non-negative SO(2)-type sends
[[cos t, -sin t], [sin t, cos t]] to exp(-I * (i + 1) * t), embedded in the normalized
principal series Ind_{B_2}^{GL_2}(|·|^{i/2}, |·|^{-i/2}). By normalized parabolic induction
in stages, this yields an inclusion of (g, K)-modules
  phi : Ind_{P_{(2,...,2)}}^G(D_1 ⊗ D_3 ⊗ ... ⊗ D_{2n-1})
        -> Ind_B^G(|·|^{1/2}, |·|^{-1/2}, ..., |·|^{(2n-1)/2}, |·|^{-(2n-1)/2}).

Note on source typos: the MathOverflow post writes SO(2)R^{>0} (and SO(2)R^{>=0}) for the
maximal compact modulo center subgroup of GL(4, R) and D_1 ⊗ ... ⊗ D_{n+1} for the general
case; the faithful groups for GL(2n, R) are K = SO(2n)R_{>0} (and K = O(2n)R_{>0}) and
D_1 ⊗ D_3 ⊗ ... ⊗ D_{2n-1}. We state the answer for both SO(2n)R_{>0} and O(2n)R_{>0} and
for all n >= 2 (specializing at n = 2 to GL(4, R) and degree 4): the induced map phi* on
relative Lie algebra cohomology H^{n^2}(g, K; -) is zero.
-/

namespace OMA.S_mo_436220

open Matrix MeasureTheory

/-- The real Lie algebra gl(2n, R) = M_{2n}(R). -/
abbrev glR (n : ℕ) := Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ

/-- Coordinate view of M_{2n}(R) carrying the canonical real normed space structure. -/
abbrev MatR (n : ℕ) := Fin (2 * n) → Fin (2 * n) → ℝ

/-- The real general linear group GL(2n, R). -/
abbrev GLR (n : ℕ) := Matrix.GeneralLinearGroup (Fin (2 * n)) ℝ

/-- Standard basis matrix E_{p.1, p.2} in gl(2n, R). -/
def matBasis {n : ℕ} (p : Fin (2 * n) × Fin (2 * n)) : glR n :=
  Matrix.of fun i j => if i = p.1 ∧ j = p.2 then 1 else 0

/-- Continuous linear map of left multiplication by B on MatR n. -/
noncomputable def matMulLeftCLM {n : ℕ} (B : glR n) : MatR n →L[ℝ] MatR n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.of.symm (B * Matrix.of A)
      map_add' := fun A₁ A₂ => by
        have h : B * Matrix.of (A₁ + A₂) = B * Matrix.of A₁ + B * Matrix.of A₂ := Matrix.mul_add B _ _
        ext i j; exact congrFun (congrFun h i) j
      map_smul' := fun r A => by
        have h : B * Matrix.of (r • A) = r • (B * Matrix.of A) := Matrix.mul_smul B r _
        ext i j; exact congrFun (congrFun h i) j }

/-- Continuous linear map of right multiplication by X on MatR n. -/
noncomputable def matMulRightCLM {n : ℕ} (X : glR n) : MatR n →L[ℝ] MatR n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.of.symm (Matrix.of A * X)
      map_add' := fun A₁ A₂ => by
        have h : Matrix.of (A₁ + A₂) * X = Matrix.of A₁ * X + Matrix.of A₂ * X := Matrix.add_mul _ _ X
        ext i j; exact congrFun (congrFun h i) j
      map_smul' := fun r A => by
        have h : Matrix.of (r • A) * X = r • (Matrix.of A * X) := Matrix.smul_mul r _ X
        ext i j; exact congrFun (congrFun h i) j }

/-- Lie bracket [X, Y] = X Y - Y X on gl(2n, R). -/
def lieBracket {n : ℕ} (X Y : glR n) : glR n := X * Y - Y * X

/-- Bilinear Lie bracket map on gl(2n, R). -/
def lieBracketLM (n : ℕ) : glR n →ₗ[ℝ] glR n →ₗ[ℝ] glR n where
  toFun X :=
    { toFun := fun Y => X * Y - Y * X
      map_add' := fun Y₁ Y₂ => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r Y => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub] }
  map_add' X₁ X₂ := by ext Y i j; simp [Matrix.add_mul, Matrix.mul_add]; ring
  map_smul' r X := by ext Y i j; simp; ring

/-- Adjoint action Ad(g)(X) = g X g⁻¹ of GL(2n, R) on gl(2n, R). -/
def adAction {n : ℕ} (g : GLR n) (X : glR n) : glR n := g.val * X * (g⁻¹).val

/-- The upper-triangular Borel subgroup B of GL(2n, R). -/
def borelSubgroup (n : ℕ) : Subgroup (GLR n) where
  carrier := { g | g.val.IsUpperTriangular }
  one_mem' := Matrix.blockTriangular_one
  mul_mem' {a b} ha hb := Matrix.BlockTriangular.mul ha hb
  inv_mem' {a} ha := by
    have : Invertible a.val := Units.invertible a
    have hinv : (a⁻¹).val = a.val⁻¹ := by
      have h1 : a.val * (a⁻¹).val = 1 := by exact_mod_cast Units.mul_inv a
      exact (Matrix.inv_eq_right_inv h1).symm
    change (a⁻¹).val.IsUpperTriangular
    rw [hinv]
    exact Matrix.blockTriangular_inv_of_blockTriangular ha

/-- The subgroup SO(2n) R_{>0} <= GL(2n, R). -/
def soRpos (n : ℕ) : Subgroup (GLR n) where
  carrier := { g | 0 < g.val.det ∧ ∃ r : ℝ, 0 < r ∧ g.valᵀ * g.val = (r ^ 2) • (1 : glR n) }
  one_mem' := ⟨by simp, 1, one_pos, by simp⟩
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨hda, ra, hra, hta⟩
    rcases hb with ⟨hdb, rb, hrb, htb⟩
    refine ⟨?_, ra * rb, mul_pos hra hrb, ?_⟩
    · change 0 < (a.val * b.val).det
      rw [Matrix.det_mul]; exact mul_pos hda hdb
    · change (a.val * b.val)ᵀ * (a.val * b.val) = ((ra * rb) ^ 2) • (1 : glR n)
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.valᵀ, hta]
      simp [htb, smul_smul, mul_pow]
  inv_mem' {a} ha := by
    rcases ha with ⟨hda, r, hr, hta⟩
    have hinv : (a⁻¹).val = (r ^ 2)⁻¹ • a.valᵀ := by
      have h1 : ((r ^ 2)⁻¹ • a.valᵀ) * a.val = 1 := by
        rw [Matrix.smul_mul, hta, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
      have h2 : a.val * (a⁻¹).val = 1 := by exact_mod_cast Units.mul_inv a
      calc (a⁻¹).val = 1 * (a⁻¹).val := (Matrix.one_mul _).symm
        _ = (((r ^ 2)⁻¹ • a.valᵀ) * a.val) * (a⁻¹).val := by rw [h1]
        _ = ((r ^ 2)⁻¹ • a.valᵀ) * (a.val * (a⁻¹).val) := Matrix.mul_assoc _ _ _
        _ = (r ^ 2)⁻¹ • a.valᵀ := by rw [h2, Matrix.mul_one]
    have hmul : a.val * a.valᵀ = (r ^ 2) • (1 : glR n) := by
      have h2 : a.val * (a⁻¹).val = 1 := by exact_mod_cast Units.mul_inv a
      rw [hinv, Matrix.mul_smul] at h2
      calc a.val * a.valᵀ = (r ^ 2) • ((r ^ 2)⁻¹ • (a.val * a.valᵀ)) := by
            rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
        _ = (r ^ 2) • (1 : glR n) := by rw [h2]
    refine ⟨?_, r⁻¹, inv_pos.mpr hr, ?_⟩
    · have hdet : a.val.det * (a⁻¹).val.det = 1 := by
        rw [← Matrix.det_mul]
        have h1 : a.val * (a⁻¹).val = 1 := by exact_mod_cast Units.mul_inv a
        rw [h1, Matrix.det_one]
      nlinarith
    · rw [hinv, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
        Matrix.mul_smul, hmul, smul_smul, smul_smul]
      congr 1; field_simp

/-- The subgroup O(2n) R_{>0} <= GL(2n, R). -/
def oRpos (n : ℕ) : Subgroup (GLR n) where
  carrier := { g | ∃ r : ℝ, 0 < r ∧ g.valᵀ * g.val = (r ^ 2) • (1 : glR n) }
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨ra, hra, hta⟩
    rcases hb with ⟨rb, hrb, htb⟩
    refine ⟨ra * rb, mul_pos hra hrb, ?_⟩
    change (a.val * b.val)ᵀ * (a.val * b.val) = ((ra * rb) ^ 2) • (1 : glR n)
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.valᵀ, hta]
    simp [htb, smul_smul, mul_pow]
  inv_mem' {a} ha := by
    rcases ha with ⟨r, hr, hta⟩
    have hinv : (a⁻¹).val = (r ^ 2)⁻¹ • a.valᵀ := by
      have h1 : ((r ^ 2)⁻¹ • a.valᵀ) * a.val = 1 := by
        rw [Matrix.smul_mul, hta, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
      have h2 : a.val * (a⁻¹).val = 1 := by exact_mod_cast Units.mul_inv a
      calc (a⁻¹).val = 1 * (a⁻¹).val := (Matrix.one_mul _).symm
        _ = (((r ^ 2)⁻¹ • a.valᵀ) * a.val) * (a⁻¹).val := by rw [h1]
        _ = ((r ^ 2)⁻¹ • a.valᵀ) * (a.val * (a⁻¹).val) := Matrix.mul_assoc _ _ _
        _ = (r ^ 2)⁻¹ • a.valᵀ := by rw [h2, Matrix.mul_one]
    have hmul : a.val * a.valᵀ = (r ^ 2) • (1 : glR n) := by
      have h2 : a.val * (a⁻¹).val = 1 := by exact_mod_cast Units.mul_inv a
      rw [hinv, Matrix.mul_smul] at h2
      calc a.val * a.valᵀ = (r ^ 2) • ((r ^ 2)⁻¹ • (a.val * a.valᵀ)) := by
            rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
        _ = (r ^ 2) • (1 : glR n) := by rw [h2]
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    rw [hinv, Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul,
      Matrix.mul_smul, hmul, smul_smul, smul_smul]
    congr 1; field_simp

/-- The Lie algebra k = so(2n) ⊕ R I_{2n} of SO(2n) R_{>0} and O(2n) R_{>0}. -/
def kSubalgebra (n : ℕ) : Submodule ℝ (glR n) where
  carrier := { X | ∃ c : ℝ, X + Xᵀ = c • (1 : glR n) }
  zero_mem' := ⟨0, by simp⟩
  add_mem' {X Y} hX hY := by
    rcases hX with ⟨c₁, hc₁⟩; rcases hY with ⟨c₂, hc₂⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [Matrix.transpose_add, add_smul, ← hc₁, ← hc₂]; abel
  smul_mem' r {X} hX := by
    rcases hX with ⟨c, hc⟩
    refine ⟨r * c, ?_⟩
    rw [Matrix.transpose_smul, ← smul_add, hc, smul_smul]

/-- Square root of the modulus character delta_B^{1/2} on the Borel subgroup B of GL(2n, R). -/
noncomputable def deltaBHalf (n : ℕ) (b : glR n) : ℝ :=
  ∏ j : Fin (2 * n), |b j j| ^ (((2 * (n : ℝ) - 1 - 2 * (j.val : ℝ)) / 2) : ℝ)

/-- Inducing character (|·|^{1/2}, |·|^{-1/2}, ..., |·|^{(2n-1)/2}, |·|^{-(2n-1)/2}) on B. -/
noncomputable def principalChar (n : ℕ) (b : glR n) : ℝ :=
  ∏ k : Fin n,
    |b ⟨2 * k.val, by omega⟩ ⟨2 * k.val, by omega⟩| ^ (((2 * (k.val : ℝ) + 1) / 2) : ℝ) *
    |b ⟨2 * k.val + 1, by omega⟩ ⟨2 * k.val + 1, by omega⟩| ^ (-(((2 * (k.val : ℝ) + 1) / 2) : ℝ))

/-- Right translation action of GL(2n, R) on functions gl(2n, R) -> C. -/
def rightTranslate {n : ℕ} (g : GLR n) (f : glR n → ℂ) : glR n → ℂ :=
  fun x => f (x * g.val)

/-- Right infinitesimal Lie algebra action (X · f)(x) = d/dt|_{t=0} f(x exp(t X)). -/
noncomputable def lieDeriv {n : ℕ} (X : glR n) (f : glR n → ℂ) : glR n → ℂ :=
  fun x => if x.det ≠ 0 then
    fderiv ℝ (fun A : MatR n => f (Matrix.of A)) (Matrix.of.symm x) (Matrix.of.symm (x * X))
  else 0

/-- Membership predicate for the Harish-Chandra (g, K)-module of the normalized principal series
Ind_B^G(|·|^{1/2}, |·|^{-1/2}, ..., |·|^{(2n-1)/2}, |·|^{-(2n-1)/2}). -/
def IsPrincipalSeries (n : ℕ) (f : glR n → ℂ) : Prop :=
  (∀ x : glR n, x.det = 0 → f x = 0) ∧
  ContDiffOn ℝ ⊤ (fun A : MatR n => f (Matrix.of A)) { A : MatR n | (Matrix.of A).det ≠ 0 } ∧
  (∀ (b : borelSubgroup n) (x : glR n), x.det ≠ 0 →
    f (b.val.val * x) = ((deltaBHalf n b.val.val * principalChar n b.val.val : ℝ) : ℂ) * f x) ∧
  Module.Finite ℂ (Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val f)))

/-- The normalized principal series (g, K)-module Ind_B^G(|·|^{1/2}, ..., |·|^{-(2n-1)/2}). -/
noncomputable def PrincipalSeries (n : ℕ) : Submodule ℂ (glR n → ℂ) where
  carrier := { f | IsPrincipalSeries n f }
  zero_mem' := by
    refine ⟨fun _ _ => rfl, contDiffOn_const, fun _ _ _ => by simp, ?_⟩
    have hsub : Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val (0 : glR n → ℂ))) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨k, rfl⟩; ext x; rfl
    rw [hsub]; infer_instance
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rcases hf₁ with ⟨h0₁, hs₁, hb₁, hk₁⟩
    rcases hf₂ with ⟨h0₂, hs₂, hb₂, hk₂⟩
    refine ⟨fun x hx => by simp [h0₁ x hx, h0₂ x hx], hs₁.add hs₂, fun b x hx => ?_, ?_⟩
    · simp only [Pi.add_apply, hb₁ b x hx, hb₂ b x hx]; ring
    · let S₁ := Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val f₁))
      let S₂ := Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val f₂))
      have : Module.Finite ℂ S₁ := hk₁
      have : Module.Finite ℂ S₂ := hk₂
      obtain ⟨s₁, hs₁'⟩ := Module.Finite.fg_top (R := ℂ) (M := S₁)
      obtain ⟨s₂, hs₂'⟩ := Module.Finite.fg_top (R := ℂ) (M := S₂)
      let U : Set (glR n → ℂ) := (Subtype.val '' (s₁ : Set S₁)) ∪ (Subtype.val '' (s₂ : Set S₂))
      have hU_fin : U.Finite := (s₁.finite_toSet.image _).union (s₂.finite_toSet.image _)
      have hle : Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val (f₁ + f₂))) ≤
          Submodule.span ℂ U := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        have hm1 : rightTranslate k.val f₁ ∈ Submodule.span ℂ U := by
          have hk1 : (⟨rightTranslate k.val f₁, Submodule.subset_span ⟨k, rfl⟩⟩ : S₁) ∈
              Submodule.span ℂ (s₁ : Set S₁) := by rw [hs₁']; trivial
          refine Submodule.span_induction (p := fun x _ => x.val ∈ Submodule.span ℂ U)
            (fun x hx => Submodule.subset_span (Or.inl ⟨x, hx, rfl⟩))
            (Submodule.zero_mem _)
            (fun _ _ _ _ => Submodule.add_mem _)
            (fun c _ _ => Submodule.smul_mem _ c) hk1
        have hm2 : rightTranslate k.val f₂ ∈ Submodule.span ℂ U := by
          have hk2 : (⟨rightTranslate k.val f₂, Submodule.subset_span ⟨k, rfl⟩⟩ : S₂) ∈
              Submodule.span ℂ (s₂ : Set S₂) := by rw [hs₂']; trivial
          refine Submodule.span_induction (p := fun x _ => x.val ∈ Submodule.span ℂ U)
            (fun x hx => Submodule.subset_span (Or.inr ⟨x, hx, rfl⟩))
            (Submodule.zero_mem _)
            (fun _ _ _ _ => Submodule.add_mem _)
            (fun c _ _ => Submodule.smul_mem _ c) hk2
        exact Submodule.add_mem _ hm1 hm2
      have : Module.Finite ℂ (Submodule.span ℂ U) := Module.Finite.span_of_finite ℂ hU_fin
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  smul_mem' c {f} hf := by
    rcases hf with ⟨h0, hs, hb, hk⟩
    refine ⟨fun x hx => by simp [h0 x hx], contDiffOn_const.smul hs, fun b x hx => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hb b x hx]; ring
    · have hle : Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val (c • f))) ≤
          Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val f)) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
      exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- The 2x2 rotation matrix [[cos t, -sin t], [sin t, cos t]] embedded in the k-th 2x2 diagonal
block of gl(2n, R). -/
noncomputable def blockRot (n : ℕ) (k : Fin n) (θ : ℝ) : glR n :=
  Matrix.of fun i j =>
    if i.val = 2 * k.val ∧ j.val = 2 * k.val then Real.cos θ
    else if i.val = 2 * k.val ∧ j.val = 2 * k.val + 1 then -Real.sin θ
    else if i.val = 2 * k.val + 1 ∧ j.val = 2 * k.val then Real.sin θ
    else if i.val = 2 * k.val + 1 ∧ j.val = 2 * k.val + 1 then Real.cos θ
    else if i = j then 1
    else 0

/-- The 2x2 block rotation matrix as an invertible element of GL(2n, R). -/
noncomputable def blockRotGL (n : ℕ) (k : Fin n) (θ : ℝ) : GLR n :=
  have hmul : ∀ α : ℝ, blockRot n k α * blockRot n k (-α) = 1 := by
    intro α
    let a0 : Fin (2 * n) := ⟨2 * k.val, by omega⟩
    let a1 : Fin (2 * n) := ⟨2 * k.val + 1, by omega⟩
    have ha01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
    have hval : ∀ (β : ℝ) (i j : Fin (2 * n)),
        blockRot n k β i j =
          if i = a0 ∧ j = a0 then Real.cos β
          else if i = a0 ∧ j = a1 then -Real.sin β
          else if i = a1 ∧ j = a0 then Real.sin β
          else if i = a1 ∧ j = a1 then Real.cos β
          else if i = j then 1 else 0 := by
      intro β i j
      simp only [blockRot, Matrix.of_apply, Fin.ext_iff, a0, a1]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi0 : i = a0
    · subst hi0
      rw [← Finset.sum_subset (s₁ := {a0, a1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair ha01]
        by_cases hj0 : j = a0
        · subst hj0
          simp only [hval, ha01, ha01.symm, and_self, and_false, false_and, ite_true, ite_false,
            Real.cos_neg, Real.sin_neg]
          have := Real.cos_sq_add_sin_sq α; nlinarith
        · by_cases hj1 : j = a1
          · subst hj1
            simp only [hval, ha01, ha01.symm, and_self, and_false, false_and, ite_true, ite_false,
              Real.cos_neg, Real.sin_neg]
            ring
          · simp only [hval, ha01, ha01.symm, hj0, hj1, Ne.symm hj0, Ne.symm hj1, and_self, and_false,
              false_and, ite_true, ite_false]
            ring
      · intro l _ hl
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
        have hz : blockRot n k α a0 l = 0 := by
          simp only [hval, ha01, hl.1, hl.2, Ne.symm hl.1, and_false, ite_false]
        rw [hz, zero_mul]
    · by_cases hi1 : i = a1
      · subst hi1
        rw [← Finset.sum_subset (s₁ := {a0, a1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair ha01]
          by_cases hj0 : j = a0
          · subst hj0
            simp only [hval, ha01, ha01.symm, and_self, and_false, false_and, ite_true, ite_false,
              Real.cos_neg, Real.sin_neg]
            ring
          · by_cases hj1 : j = a1
            · subst hj1
              simp only [hval, ha01, ha01.symm, and_self, and_false, false_and, ite_true, ite_false,
                Real.cos_neg, Real.sin_neg]
              have := Real.sin_sq_add_cos_sq α; nlinarith
            · simp only [hval, ha01, ha01.symm, hj0, hj1, Ne.symm hj0, Ne.symm hj1, and_self, and_false,
                false_and, ite_true, ite_false]
              ring
        · intro l _ hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          have hz : blockRot n k α a1 l = 0 := by
            simp only [hval, ha01.symm, hl.1, hl.2, Ne.symm hl.2, and_false, ite_false]
          rw [hz, zero_mul]
      · rw [← Finset.sum_subset (s₁ := {i}) (Finset.subset_univ _)]
        · rw [Finset.sum_singleton]
          have hii : blockRot n k α i i = 1 := by
            simp only [hval, hi0, hi1, false_and, ite_false, ite_true]
          rw [hii, one_mul]
          by_cases hij : i = j
          · subst hij; simp only [hval, hi0, hi1, false_and, ite_false, ite_true]
          · simp only [hval, hi0, hi1, hij, false_and, ite_false]
        · intro l _ hl
          simp only [Finset.mem_singleton] at hl
          have hz : blockRot n k α i l = 0 := by
            simp only [hval, hi0, hi1, Ne.symm hl, false_and, ite_false]
          rw [hz, zero_mul]
  ⟨blockRot n k θ, blockRot n k (-θ), hmul θ, by simpa using hmul (-θ)⟩

/-- Membership predicate for Ind_{P_{(2,...,2)}}^G(D_1 ⊗ D_3 ⊗ ... ⊗ D_{2n-1}) realized inside
the normalized principal series via induction in stages: in each 2x2 block k (corresponding to
D_{2k+1}), all SO(2)-Fourier coefficients of weight |m| <= 2k + 1 vanish. -/
def IsParabolicInd (n : ℕ) (f : glR n → ℂ) : Prop :=
  IsPrincipalSeries n f ∧
  ∀ (g : GLR n) (k : Fin n) (m : ℤ), |m| ≤ 2 * (k.val : ℤ) + 1 →
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (blockRot n k θ * g.val) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) = 0

/-- The parabolically induced (g, K)-module Ind_{P_{(2,...,2)}}^G(D_1 ⊗ D_3 ⊗ ... ⊗ D_{2n-1}). -/
noncomputable def ParabolicInd (n : ℕ) : Submodule ℂ (glR n → ℂ) where
  carrier := { f | IsParabolicInd n f }
  zero_mem' := ⟨(PrincipalSeries n).zero_mem, fun _ _ _ _ => by simp⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine ⟨(PrincipalSeries n).add_mem hf₁.1 hf₂.1, fun g k m hm => ?_⟩
    have hcont : ∀ (f : glR n → ℂ),
        ContDiffOn ℝ ⊤ (fun A : MatR n => f (Matrix.of A)) { A : MatR n | (Matrix.of A).det ≠ 0 } →
        Continuous (fun θ : ℝ => f (blockRot n k θ * g.val) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) := by
      intro f hf
      have hrot_cont : Continuous (fun θ : ℝ => Matrix.of.symm (blockRot n k θ * g.val)) := by
        rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
        change Continuous (fun θ : ℝ => ∑ l : Fin (2 * n), blockRot n k θ i l * g.val l j)
        refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ continuous_const
        dsimp only [blockRot, Matrix.of_apply]
        split_ifs
        · exact Real.continuous_cos
        · exact Real.continuous_sin.neg
        · exact Real.continuous_sin
        · exact Real.continuous_cos
        · exact continuous_const
        · exact continuous_const
      have hdet_rot : ∀ θ : ℝ, (blockRot n k θ * g.val).det ≠ 0 := by
        intro θ
        rw [Matrix.det_mul]
        exact mul_ne_zero (Matrix.GeneralLinearGroup.det (blockRotGL n k θ)).ne_zero
          (Matrix.GeneralLinearGroup.det g).ne_zero
      have hf_cont : Continuous (fun θ : ℝ => f (blockRot n k θ * g.val)) :=
        hf.continuousOn.comp_continuous hrot_cont fun θ => hdet_rot θ
      exact hf_cont.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hint₁ := (hcont f₁ hf₁.1.2.1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hint₂ := (hcont f₂ hf₂.1.2.1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hsplit : (fun θ : ℝ => (f₁ + f₂) (blockRot n k θ * g.val) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        fun θ => f₁ (blockRot n k θ * g.val) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) +
          f₂ (blockRot n k θ * g.val) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
      funext θ; simp [add_mul]
    rw [hsplit, intervalIntegral.integral_add hint₁ hint₂, hf₁.2 g k m hm, hf₂.2 g k m hm, add_zero]
  smul_mem' c {f} hf := by
    refine ⟨(PrincipalSeries n).smul_mem c hf.1, fun g k m hm => ?_⟩
    have hsplit : (fun θ : ℝ => (c • f) (blockRot n k θ * g.val) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
        fun θ => c • (f (blockRot n k θ * g.val) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) := by
      funext θ; simp [mul_assoc]
    rw [hsplit, intervalIntegral.integral_smul, hf.2 g k m hm, smul_zero]

/-- The canonical inclusion phi : Ind_{P_{(2,...,2)}}^G(D_1 ⊗ ... ⊗ D_{2n-1}) -> Ind_B^G(chi_n). -/
noncomputable def phiMap (n : ℕ) : ParabolicInd n →ₗ[ℂ] PrincipalSeries n where
  toFun f := ⟨f.val, f.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Lie algebra action of gl(2n, R) on PrincipalSeries n. -/
noncomputable def principalLieAct (n : ℕ) : glR n →ₗ[ℝ] (PrincipalSeries n →ₗ[ℂ] PrincipalSeries n) where
  toFun X :=
    { toFun := fun f => ⟨lieDeriv X f.val, by
        have hopen : IsOpen { A : MatR n | (Matrix.of A).det ≠ 0 } := by
          have hdet : Continuous (fun A : MatR n => (Matrix.of A).det) := by
            have h : (fun A : MatR n => (Matrix.of A).det) =
                fun A => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i := by
              funext A; rw [Matrix.det_apply]
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Units.smul_def, zsmul_eq_mul]; rfl
            rw [h]
            exact continuous_finsetSum _ fun σ _ =>
              continuous_const.mul (continuous_finsetProd _ fun i _ =>
                (continuous_apply i).comp (continuous_apply (σ i)))
          exact isOpen_ne.preimage hdet
        have hrt_lie : ∀ (k : GLR n) (Y : glR n) (g : glR n → ℂ),
            ContDiffOn ℝ ⊤ (fun A : MatR n => g (Matrix.of A)) { A : MatR n | (Matrix.of A).det ≠ 0 } →
            rightTranslate k (lieDeriv Y g) = lieDeriv (adAction k Y) (rightTranslate k g) := by
          intro k Y g hg
          ext x
          by_cases hx : x.det = 0
          · have hxk : (x * k.val).det = 0 := by rw [Matrix.det_mul, hx, zero_mul]
            simp [rightTranslate, lieDeriv, hx, hxk]
          · have hxk : (x * k.val).det ≠ 0 := by
              rw [Matrix.det_mul]; exact mul_ne_zero hx (Matrix.GeneralLinearGroup.det k).ne_zero
            simp only [rightTranslate, lieDeriv, if_pos hxk, if_pos hx]
            have hUxk : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm (x * k.val)) :=
              hopen.mem_nhds hxk
            have hdiff : DifferentiableAt ℝ (fun A : MatR n => g (Matrix.of A)) (Matrix.of.symm (x * k.val)) :=
              (hg.contDiffAt hUxk).differentiableAt (by simp)
            have hpt : matMulRightCLM k.val (Matrix.of.symm x) = Matrix.of.symm (x * k.val) := rfl
            have hcomp : HasFDerivAt (fun A : MatR n => g (Matrix.of (matMulRightCLM k.val A)))
                ((fderiv ℝ (fun A : MatR n => g (Matrix.of A)) (Matrix.of.symm (x * k.val))).comp
                  (matMulRightCLM k.val)) (Matrix.of.symm x) :=
              (hpt ▸ hdiff.hasFDerivAt).comp (Matrix.of.symm x) (matMulRightCLM k.val).hasFDerivAt
            have heq := congrArg (fun L => L (Matrix.of.symm (x * adAction k Y))) hcomp.fderiv
            have hfun : (fun A : MatR n => g (Matrix.of (matMulRightCLM k.val A))) =
                (fun A : MatR n => g (Matrix.of A * k.val)) := rfl
            rw [hfun] at heq; rw [heq]
            have hkk : (k⁻¹).val * k.val = 1 := by exact_mod_cast Units.inv_mul k
            have hmul : x * adAction k Y * k.val = x * k.val * Y := by
              dsimp only [adAction]
              calc x * (k.val * Y * (k⁻¹).val) * k.val
                  = x * k.val * Y * ((k⁻¹).val * k.val) := by simp [Matrix.mul_assoc]
                _ = x * k.val * Y := by rw [hkk, Matrix.mul_one]
            change fderiv ℝ (fun A : MatR n => g (Matrix.of A)) (Matrix.of.symm (x * k.val)) (Matrix.of.symm (x * k.val * Y)) =
              fderiv ℝ (fun A : MatR n => g (Matrix.of A)) (Matrix.of.symm (x * k.val))
                (Matrix.of.symm (x * adAction k Y * k.val))
            rw [hmul]
        rcases f.property with ⟨h0, hs, hb, hk⟩
        refine ⟨fun x hx => by simp [lieDeriv, hx], ?_, ?_, ?_⟩
        · have h1 := hs.fderiv_of_isOpen (m := ⊤) hopen (by simp)
          have h2 : ContDiffOn ℝ ⊤ (fun A : MatR n => matMulRightCLM X A) { A : MatR n | (Matrix.of A).det ≠ 0 } :=
            (matMulRightCLM X).contDiff.contDiffOn
          refine (h1.clm_apply h2).congr fun A hA => ?_
          have hA' : (Matrix.of A).det ≠ 0 := hA
          simp only [lieDeriv, if_pos hA']; rfl
        · intro b x hx
          have hbx : (b.val.val * x).det ≠ 0 := by
            rw [Matrix.det_mul]; exact mul_ne_zero (Matrix.GeneralLinearGroup.det b.val).ne_zero hx
          simp only [lieDeriv, if_pos hbx, if_pos hx]
          have hUx : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm x) :=
            hopen.mem_nhds hx
          have hUbx : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm (b.val.val * x)) :=
            hopen.mem_nhds hbx
          have hdx := (hs.contDiffAt hUx).differentiableAt (by simp)
          have hdbx := (hs.contDiffAt hUbx).differentiableAt (by simp)
          let c : ℂ := ((deltaBHalf n b.val.val * principalChar n b.val.val : ℝ) : ℂ)
          have hpt : matMulLeftCLM b.val.val (Matrix.of.symm x) = Matrix.of.symm (b.val.val * x) := rfl
          have hL : HasFDerivAt (fun A : MatR n => f.val (Matrix.of (matMulLeftCLM b.val.val A)))
              ((fderiv ℝ (fun A : MatR n => f.val (Matrix.of A)) (Matrix.of.symm (b.val.val * x))).comp
                (matMulLeftCLM b.val.val)) (Matrix.of.symm x) :=
            (hpt ▸ hdbx.hasFDerivAt).comp (Matrix.of.symm x) (matMulLeftCLM b.val.val).hasFDerivAt
          have hR : HasFDerivAt (fun A : MatR n => c * f.val (Matrix.of A))
              (c • fderiv ℝ (fun A : MatR n => f.val (Matrix.of A)) (Matrix.of.symm x)) (Matrix.of.symm x) :=
            hdx.hasFDerivAt.const_smul c
          have hev : (fun A : MatR n => f.val (Matrix.of (matMulLeftCLM b.val.val A))) =ᶠ[nhds (Matrix.of.symm x)]
              (fun A : MatR n => c * f.val (Matrix.of A)) := by
            filter_upwards [hUx] with A hA
            exact hb b (Matrix.of A) hA
          have hEq := (hL.congr_of_eventuallyEq hev.symm).unique hR
          have happ := congrArg (fun L => L (Matrix.of.symm (x * X))) hEq
          change fderiv ℝ (fun A : MatR n => f.val (Matrix.of A)) (Matrix.of.symm (b.val.val * x))
              (Matrix.of.symm (b.val.val * (x * X))) =
            c * fderiv ℝ (fun A : MatR n => f.val (Matrix.of A)) (Matrix.of.symm x) (Matrix.of.symm (x * X)) at happ
          rwa [Matrix.mul_assoc]
        · let W : Submodule ℂ (glR n → ℂ) :=
            Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val f.val))
          have : Module.Finite ℂ W := hk
          have hW_smooth : ∀ h ∈ W,
              ContDiffOn ℝ ⊤ (fun A : MatR n => h (Matrix.of A)) { A : MatR n | (Matrix.of A).det ≠ 0 } := by
            intro h hh
            refine Submodule.span_induction ?_ contDiffOn_const (fun _ _ _ _ h₁ h₂ => h₁.add h₂)
              (fun c _ _ h₁ => contDiffOn_const.smul h₁) hh
            rintro _ ⟨k, rfl⟩
            exact hs.comp (matMulRightCLM k.val.val).contDiff.contDiffOn fun A hA => by
              have hA' : (Matrix.of A).det ≠ 0 := hA
              change (Matrix.of A * k.val.val).det ≠ 0
              rw [Matrix.det_mul]; exact mul_ne_zero hA' (Matrix.GeneralLinearGroup.det k.val).ne_zero
          obtain ⟨s, hs_span⟩ := Module.Finite.fg_top (R := ℂ) (M := W)
          let genSet : Set (glR n → ℂ) :=
            ⋃ p : Fin (2 * n) × Fin (2 * n), (fun h : W => lieDeriv (matBasis p) h.val) '' (s : Set W)
          have hgen_fin : genSet.Finite := Set.finite_iUnion fun _ => s.finite_toSet.image _
          have hle : Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val (lieDeriv X f.val))) ≤
              Submodule.span ℂ genSet := by
            rw [Submodule.span_le]
            rintro _ ⟨k, rfl⟩
            dsimp only
            rw [hrt_lie k.val X f.val hs]
            have hrf : rightTranslate k.val f.val ∈ W := Submodule.subset_span ⟨k, rfl⟩
            have hrf_mem : (⟨rightTranslate k.val f.val, hrf⟩ : W) ∈ Submodule.span ℂ (s : Set W) := by
              rw [hs_span]; trivial
            have hlie_add : ∀ (Y : glR n) (u v : W),
                lieDeriv Y (u.val + v.val) = lieDeriv Y u.val + lieDeriv Y v.val := by
              intro Y u v; ext x
              by_cases hx : x.det = 0
              · simp [lieDeriv, hx]
              · simp only [lieDeriv, if_pos hx, Pi.add_apply]
                have hUx : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm x) := hopen.mem_nhds hx
                have hdu := ((hW_smooth u.val u.2).contDiffAt hUx).differentiableAt (by simp)
                have hdv := ((hW_smooth v.val v.2).contDiffAt hUx).differentiableAt (by simp)
                exact congrArg (fun L => L (Matrix.of.symm (x * Y))) (fderiv_fun_add hdu hdv)
            have hlie_smul : ∀ (Y : glR n) (c : ℂ) (u : W),
                lieDeriv Y (c • u.val) = c • lieDeriv Y u.val := by
              intro Y c u; ext x
              by_cases hx : x.det = 0
              · simp [lieDeriv, hx]
              · simp only [lieDeriv, if_pos hx, Pi.smul_apply]
                have hUx : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm x) := hopen.mem_nhds hx
                have hdu := ((hW_smooth u.val u.2).contDiffAt hUx).differentiableAt (by simp)
                exact congrArg (fun L => L (Matrix.of.symm (x * Y))) (fderiv_fun_const_smul hdu c)
            have hlie_in : ∀ (u : W), u ∈ Submodule.span ℂ (s : Set W) →
                ∀ (Y : glR n), lieDeriv Y u.val ∈ Submodule.span ℂ genSet := by
              intro u hu
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
              · intro h hh Y
                have hY : Y = ∑ p : Fin (2 * n) × Fin (2 * n), Y p.1 p.2 • matBasis p := by
                  ext i j
                  rw [Matrix.sum_apply, ← Finset.sum_subset (s₁ := {(i, j)}) (Finset.subset_univ _)]
                  · simp [matBasis]
                  · intro p _ hp
                    simp only [Finset.mem_singleton] at hp
                    simp only [Matrix.smul_apply, smul_eq_mul, matBasis, Matrix.of_apply]
                    have hne : ¬(i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1.symm h2.symm)
                    simp [hne]
                have hexp : lieDeriv Y h.val =
                    ∑ p : Fin (2 * n) × Fin (2 * n), ((Y p.1 p.2 : ℝ) : ℂ) •
                      lieDeriv (matBasis p) h.val := by
                  ext x
                  by_cases hx : x.det = 0
                  · simp [lieDeriv, hx]
                  · simp only [lieDeriv, if_pos hx, Finset.sum_apply, Pi.smul_apply]
                    have hxY : Matrix.of.symm (x * Y) =
                        ∑ p : Fin (2 * n) × Fin (2 * n),
                          Y p.1 p.2 • Matrix.of.symm (x * matBasis p) := by
                      conv_lhs => rw [hY]
                      rw [Matrix.mul_sum]
                      ext a b; simp [Matrix.sum_apply]
                    rw [hxY, map_sum]
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [map_smul]; rfl
                rw [hexp]
                refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
                exact Set.mem_iUnion.mpr ⟨p, h, hh, rfl⟩
              · intro Y
                have hz : lieDeriv Y (0 : glR n → ℂ) = 0 := by ext x; simp [lieDeriv]
                exact hz ▸ Submodule.zero_mem _
              · intro u₁ u₂ _ _ ih₁ ih₂ Y
                rw [show (u₁ + u₂).val = u₁.val + u₂.val from rfl, hlie_add]
                exact Submodule.add_mem _ (ih₁ Y) (ih₂ Y)
              · intro c u _ ih Y
                rw [show (c • u).val = c • u.val from rfl, hlie_smul]
                exact Submodule.smul_mem _ c (ih Y)
            exact hlie_in ⟨rightTranslate k.val f.val, hrf⟩ hrf_mem (adAction k.val X)
          have : Module.Finite ℂ (Submodule.span ℂ genSet) := Module.Finite.span_of_finite ℂ hgen_fin
          exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; ext x
        by_cases hx : x.det = 0
        · simp [lieDeriv, hx]
        · have hopen : IsOpen { A : MatR n | (Matrix.of A).det ≠ 0 } := by
            have hdet : Continuous (fun A : MatR n => (Matrix.of A).det) := by
              have h : (fun A : MatR n => (Matrix.of A).det) =
                  fun A => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i := by
                funext A; rw [Matrix.det_apply]
                refine Finset.sum_congr rfl fun σ _ => ?_; rw [Units.smul_def, zsmul_eq_mul]; rfl
              rw [h]
              exact continuous_finsetSum _ fun σ _ =>
                continuous_const.mul (continuous_finsetProd _ fun i _ =>
                  (continuous_apply i).comp (continuous_apply (σ i)))
            exact isOpen_ne.preimage hdet
          have hUx : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm x) := hopen.mem_nhds hx
          have hd₁ := (f₁.property.2.1.contDiffAt hUx).differentiableAt (by simp)
          have hd₂ := (f₂.property.2.1.contDiffAt hUx).differentiableAt (by simp)
          have hfa := congrArg (fun L => L (Matrix.of.symm (x * X))) (fderiv_fun_add hd₁ hd₂)
          simpa [lieDeriv, if_pos hx] using hfa
      map_smul' := fun c f => by
        apply Subtype.ext; ext x
        by_cases hx : x.det = 0
        · simp [lieDeriv, hx]
        · have hopen : IsOpen { A : MatR n | (Matrix.of A).det ≠ 0 } := by
            have hdet : Continuous (fun A : MatR n => (Matrix.of A).det) := by
              have h : (fun A : MatR n => (Matrix.of A).det) =
                  fun A => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i := by
                funext A; rw [Matrix.det_apply]
                refine Finset.sum_congr rfl fun σ _ => ?_; rw [Units.smul_def, zsmul_eq_mul]; rfl
              rw [h]
              exact continuous_finsetSum _ fun σ _ =>
                continuous_const.mul (continuous_finsetProd _ fun i _ =>
                  (continuous_apply i).comp (continuous_apply (σ i)))
            exact isOpen_ne.preimage hdet
          have hUx : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm x) := hopen.mem_nhds hx
          have hd := (f.property.2.1.contDiffAt hUx).differentiableAt (by simp)
          have hfs := congrArg (fun L => L (Matrix.of.symm (x * X))) (fderiv_fun_const_smul hd c)
          simpa [lieDeriv, if_pos hx] using hfs }
  map_add' X Y := by
    ext f x
    change lieDeriv (X + Y) f.val x = lieDeriv X f.val x + lieDeriv Y f.val x
    by_cases hx : x.det = 0
    · simp [lieDeriv, hx]
    · simp only [lieDeriv, if_pos hx]
      have hxy : Matrix.of.symm (x * (X + Y)) = Matrix.of.symm (x * X) + Matrix.of.symm (x * Y) := by
        ext i j; simp [Matrix.mul_add]
      rw [hxy, map_add]
  map_smul' r X := by
    ext f x
    change lieDeriv (r • X) f.val x = r • lieDeriv X f.val x
    by_cases hx : x.det = 0
    · simp [lieDeriv, hx]
    · simp only [lieDeriv, if_pos hx]
      have hrx : Matrix.of.symm (x * (r • X)) = r • Matrix.of.symm (x * X) := by
        ext i j; simp
      rw [hrx, map_smul]

/-- The Lie algebra action of gl(2n, R) on ParabolicInd n (restriction of principalLieAct). -/
noncomputable def parabolicLieAct (n : ℕ) : glR n →ₗ[ℝ] (ParabolicInd n →ₗ[ℂ] ParabolicInd n) where
  toFun X :=
    { toFun := fun f => ⟨lieDeriv X f.val, by
        refine ⟨(principalLieAct n X ⟨f.val, f.property.1⟩).property, fun g k m hm => ?_⟩
        have hdet_cont : Continuous (fun A : MatR n => (Matrix.of A).det) := by
          have h : (fun A : MatR n => (Matrix.of A).det) =
              fun A => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i := by
            funext A; rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Units.smul_def, zsmul_eq_mul]; rfl
          rw [h]
          exact continuous_finsetSum _ fun σ _ =>
            continuous_const.mul (continuous_finsetProd _ fun i _ =>
              (continuous_apply i).comp (continuous_apply (σ i)))
        have hopen : IsOpen { A : MatR n | (Matrix.of A).det ≠ 0 } := isOpen_ne.preimage hdet_cont
        have hdet_gt_cont : Continuous (fun t : ℝ => (g.val * ((1 : glR n) + t • X)).det) := by
          have h1 : Continuous (fun t : ℝ => Matrix.of.symm (g.val * ((1 : glR n) + t • X))) := by
            rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
            change Continuous (fun t : ℝ => ∑ l, g.val i l * ((1 : glR n) l j + t * X l j))
            exact continuous_finsetSum _ fun l _ =>
              continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
          exact hdet_cont.comp h1
        have hnhds : ∀ᶠ t in nhds (0 : ℝ), (g.val * ((1 : glR n) + t • X)).det ≠ 0 :=
          (isOpen_ne.preimage hdet_gt_cont).mem_nhds
            (by simpa using (Matrix.GeneralLinearGroup.det g).ne_zero)
        rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
        let δ : ℝ := ε / 2
        have hδ : 0 < δ := half_pos hε
        let F : ℝ → ℝ → ℂ := fun t θ =>
          f.val (blockRot n k θ * (g.val * ((1 : glR n) + t • X))) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
        let F' : ℝ → ℝ → ℂ := fun t θ =>
          fderiv ℝ (fun A : MatR n => f.val (Matrix.of A))
            (Matrix.of.symm (blockRot n k θ * (g.val * ((1 : glR n) + t • X))))
            (Matrix.of.symm (blockRot n k θ * (g.val * X))) *
            Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
        have hcurve_cont : Continuous (fun p : ℝ × ℝ =>
            Matrix.of.symm (blockRot n k p.2 * (g.val * ((1 : glR n) + p.1 • X)))) := by
          rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
          change Continuous (fun p : ℝ × ℝ =>
            ∑ l, blockRot n k p.2 i l * ∑ r, g.val l r * ((1 : glR n) r j + p.1 * X r j))
          refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ ?_
          · dsimp only [blockRot, Matrix.of_apply]
            split_ifs
            · exact Real.continuous_cos.comp continuous_snd
            · exact (Real.continuous_sin.comp continuous_snd).neg
            · exact Real.continuous_sin.comp continuous_snd
            · exact Real.continuous_cos.comp continuous_snd
            · exact continuous_const
            · exact continuous_const
          · exact continuous_finsetSum _ fun r _ =>
              continuous_const.mul (continuous_const.add (continuous_fst.mul continuous_const))
        have hdir_cont : Continuous (fun p : ℝ × ℝ =>
            Matrix.of.symm (blockRot n k p.2 * (g.val * X))) := by
          rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
          change Continuous (fun p : ℝ × ℝ => ∑ l, blockRot n k p.2 i l * (g.val * X) l j)
          refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ continuous_const
          dsimp only [blockRot, Matrix.of_apply]
          split_ifs
          · exact Real.continuous_cos.comp continuous_snd
          · exact (Real.continuous_sin.comp continuous_snd).neg
          · exact Real.continuous_sin.comp continuous_snd
          · exact Real.continuous_cos.comp continuous_snd
          · exact continuous_const
          · exact continuous_const
        have hdet_pt : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (-δ) δ →
            (blockRot n k p.2 * (g.val * ((1 : glR n) + p.1 • X))).det ≠ 0 := by
          intro p hp
          rw [Matrix.det_mul]
          have hdist : dist p.1 0 < ε := by
            rw [Real.dist_eq, sub_zero, abs_lt]
            rcases hp with ⟨h1, h2⟩; dsimp only [δ] at h1 h2; constructor <;> linarith
          exact mul_ne_zero (Matrix.GeneralLinearGroup.det (blockRotGL n k p.2)).ne_zero (hball hdist)
        have hF'_contOn : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2)
            (Set.Icc (-δ) δ ×ˢ Set.Icc 0 (2 * Real.pi)) := by
          have hdf : ContinuousOn (fderiv ℝ (fun A : MatR n => f.val (Matrix.of A)))
              { A : MatR n | (Matrix.of A).det ≠ 0 } :=
            f.property.1.2.1.continuousOn_fderiv_of_isOpen hopen (by simp)
          have h1 : ContinuousOn (fun p : ℝ × ℝ =>
              fderiv ℝ (fun A : MatR n => f.val (Matrix.of A))
                (Matrix.of.symm (blockRot n k p.2 * (g.val * ((1 : glR n) + p.1 • X)))))
              (Set.Icc (-δ) δ ×ˢ Set.Icc 0 (2 * Real.pi)) :=
            hdf.comp hcurve_cont.continuousOn fun p hp => hdet_pt p hp.1
          exact (h1.clm_apply hdir_cont.continuousOn).mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
        obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_contOn
        have hs_mem : Metric.ball (0 : ℝ) δ ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
        have hF_cont : ∀ t ∈ Metric.ball (0 : ℝ) δ, Continuous (F t) := by
          intro t ht
          have ht_icc : t ∈ Set.Icc (-δ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht; exact ⟨ht.1.le, ht.2.le⟩
          have hc : Continuous (fun θ : ℝ => (t, θ)) := continuous_const.prodMk continuous_id
          have h1 : Continuous (fun θ : ℝ =>
              f.val (blockRot n k θ * (g.val * ((1 : glR n) + t • X)))) := by
            have h1' := f.property.1.2.1.continuousOn.comp_continuous (hcurve_cont.comp hc)
              (fun θ => hdet_pt (t, θ) ht_icc)
            simpa [Function.comp_def] using h1'
          have hexp : Continuous (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) :=
            Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
          exact h1.mul hexp
        have h0_cont : Continuous (fun θ : ℝ => ((0 : ℝ), θ)) :=
          continuous_const.prodMk continuous_id
        have hF'_0_cont : ContinuousOn (F' 0) (Set.Icc 0 (2 * Real.pi)) := by
          have hcomp : ContinuousOn ((fun p : ℝ × ℝ => F' p.1 p.2) ∘ fun θ : ℝ => ((0 : ℝ), θ))
              (Set.Icc 0 (2 * Real.pi)) :=
            hF'_contOn.comp h0_cont.continuousOn fun θ hθ =>
              ⟨⟨by linarith, by linarith⟩, hθ⟩
          exact hcomp.congr fun _ _ => rfl
        have hF'_0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
          have hsub : Set.uIoc (0 : ℝ) (2 * Real.pi) ⊆ Set.Icc 0 (2 * Real.pi) := by
            rw [Set.uIoc_of_le (by positivity)]; exact Set.Ioc_subset_Icc_self
          exact (hF'_0_cont.mono hsub).aestronglyMeasurable measurableSet_uIoc
        have hdiff : ∀ θ : ℝ, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s => F s θ) (F' t θ) t := by
          intro θ t ht
          have ht_icc : t ∈ Set.Icc (-δ) δ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht; exact ⟨ht.1.le, ht.2.le⟩
          have hU : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈
              nhds (Matrix.of.symm (blockRot n k θ * (g.val * ((1 : glR n) + t • X)))) :=
            hopen.mem_nhds (hdet_pt (t, θ) ht_icc)
          have hfd := ((f.property.1.2.1.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
          have hcur_d : HasDerivAt
              (fun s : ℝ => Matrix.of.symm (blockRot n k θ * (g.val * ((1 : glR n) + s • X))))
              (Matrix.of.symm (blockRot n k θ * (g.val * X))) t := by
            rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
            have heq : (fun s : ℝ => Matrix.of.symm (blockRot n k θ * (g.val * ((1 : glR n) + s • X))) i j) =
                fun s => (blockRot n k θ * g.val) i j + s * (blockRot n k θ * (g.val * X)) i j := by
              funext s
              have hm : blockRot n k θ * (g.val * ((1 : glR n) + s • X)) =
                  blockRot n k θ * g.val + s • (blockRot n k θ * (g.val * X)) := by
                simp [Matrix.mul_add]
              exact congrFun (congrFun hm i) j
            rw [heq]
            simpa using (hasDerivAt_const t ((blockRot n k θ * g.val) i j)).fun_add
              ((hasDerivAt_id t).mul_const ((blockRot n k θ * (g.val * X)) i j))
          have hcomp := hfd.comp_hasDerivAt t hcur_d
          exact hcomp.mul_const (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := F) (F' := F') (bound := fun _ => B) (x₀ := (0 : ℝ)) (s := Metric.ball 0 δ)
          hs_mem
          (Filter.Eventually.mono hs_mem fun t ht => (hF_cont t ht).aestronglyMeasurable)
          ((hF_cont 0 (Metric.mem_ball_self hδ)).intervalIntegrable (μ := volume) 0 (2 * Real.pi))
          hF'_0_meas
          (Filter.Eventually.of_forall fun θ hθ t ht => by
            have ht_icc : t ∈ Set.Icc (-δ) δ := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht; exact ⟨ht.1.le, ht.2.le⟩
            have hθ_icc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
              rw [Set.uIoc_of_le (by positivity)] at hθ; exact ⟨hθ.1.le, hθ.2⟩
            exact hB (t, θ) ⟨ht_icc, hθ_icc⟩)
          intervalIntegrable_const
          (Filter.Eventually.of_forall fun θ _ t ht => hdiff θ t ht)).2
        have hzero_ev : (fun t => ∫ θ in (0 : ℝ)..(2 * Real.pi), F t θ) =ᶠ[nhds (0 : ℝ)] fun _ => 0 := by
          filter_upwards [hs_mem] with t ht
          have hdist : dist t 0 < ε := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
            rw [Real.dist_eq, sub_zero]; dsimp only [δ] at ht; linarith
          let gt : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (g.val * ((1 : glR n) + t • X)) (hball hdist)
          exact f.property.2 gt k m hm
        have hd0 : HasDerivAt (fun t => ∫ θ in (0 : ℝ)..(2 * Real.pi), F t θ) 0 0 :=
          (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hzero_ev
        have heq := hderiv_int.unique hd0
        have hmatch : (fun θ : ℝ => F' 0 θ) =
            fun θ => lieDeriv X f.val (blockRot n k θ * g.val) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
          funext θ
          have hdet0 : (blockRot n k θ * g.val).det ≠ 0 := by
            rw [Matrix.det_mul]
            exact mul_ne_zero (Matrix.GeneralLinearGroup.det (blockRotGL n k θ)).ne_zero
              (Matrix.GeneralLinearGroup.det g).ne_zero
          simp only [F', lieDeriv, if_pos hdet0, zero_smul, add_zero, Matrix.mul_one, Matrix.mul_assoc]
        rw [← hmatch]; exact heq⟩
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext
        exact congrArg (Subtype.val : PrincipalSeries n → glR n → ℂ)
          ((principalLieAct n X).map_add ⟨f₁.val, f₁.property.1⟩ ⟨f₂.val, f₂.property.1⟩)
      map_smul' := fun c f => by
        apply Subtype.ext
        exact congrArg (Subtype.val : PrincipalSeries n → glR n → ℂ)
          ((principalLieAct n X).map_smul c ⟨f.val, f.property.1⟩) }
  map_add' X Y := by
    ext f x
    exact congrFun (congrArg Subtype.val (congrArg (fun L => L ⟨f.val, f.property.1⟩) ((principalLieAct n).map_add X Y))) x
  map_smul' r X := by
    ext f x
    exact congrFun (congrArg Subtype.val (congrArg (fun L => L ⟨f.val, f.property.1⟩) ((principalLieAct n).map_smul r X))) x

/-- One step of the Chevalley-Eilenberg differential via Cartan's identity
(d omega)(v_0, v_1, ..., v_q) = theta_{v_0}(omega)(v_1, ..., v_q) - (d(iota_{v_0} omega))(v_1, ..., v_q). -/
noncomputable def ceDiffStep {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (hbr : ∀ x, br x x = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V)) (m : ℕ)
    (dPrev : (AlternatingMap ℝ L V (Fin m)) →ₗ[ℂ] (AlternatingMap ℝ L V (Fin (m + 1))))
    (hdPrev_eq : ∀ (η : AlternatingMap ℝ L V (Fin (m + 1))) (X : L) (w : Fin m → L),
      dPrev (η.curryLeft X) (Fin.cons X w) =
        act X (η (Fin.cons X w)) -
        ∑ j : Fin m, η (Fin.cons X (Function.update w j (br X (w j))))) :
    (AlternatingMap ℝ L V (Fin (m + 1))) →ₗ[ℂ] (AlternatingMap ℝ L V (Fin (m + 2))) :=
  let lieDer : L → AlternatingMap ℝ L V (Fin (m + 1)) → (Fin (m + 1) → L) → V :=
    fun X ω u => act X (ω u) - ∑ k : Fin (m + 1), ω (Function.update u k (br X (u k)))
  { toFun := fun ω =>
    let f : (Fin (m + 2) → L) → V := fun v =>
      lieDer (v 0) ω (v ∘ Fin.succ) - dPrev (ω.curryLeft (v 0)) (v ∘ Fin.succ)
    have h_add : ∀ (v : Fin (m + 2) → L) (i : Fin (m + 2)) (x y : L),
        f (Function.update v i (x + y)) = f (Function.update v i x) + f (Function.update v i y) := by
      intro v i x y
      cases i using Fin.cases with
      | zero =>
        have hsucc : ∀ z : L, Function.update v 0 z ∘ Fin.succ = v ∘ Fin.succ := by
          intro z; ext k; simp [Function.update]
        simp only [f, lieDer, Function.update_self, hsucc, map_add, LinearMap.add_apply]
        have hsum : ∑ k : Fin (m + 1),
            ω (Function.update (v ∘ Fin.succ) k (br x ((v ∘ Fin.succ) k) + br y ((v ∘ Fin.succ) k))) =
            (∑ k : Fin (m + 1), ω (Function.update (v ∘ Fin.succ) k (br x ((v ∘ Fin.succ) k)))) +
            (∑ k : Fin (m + 1), ω (Function.update (v ∘ Fin.succ) k (br y ((v ∘ Fin.succ) k)))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ =>
            ω.map_update_add (v ∘ Fin.succ) k (br x ((v ∘ Fin.succ) k)) (br y ((v ∘ Fin.succ) k))
        have hd : (dPrev (ω.curryLeft x) + dPrev (ω.curryLeft y)) (v ∘ Fin.succ) =
            dPrev (ω.curryLeft x) (v ∘ Fin.succ) + dPrev (ω.curryLeft y) (v ∘ Fin.succ) := rfl
        rw [hsum, hd]; abel
      | succ j =>
        have h0 : ∀ z : L, Function.update v j.succ z 0 = v 0 := fun z =>
          Function.update_of_ne (Fin.succ_ne_zero j).symm z v
        have hsucc : ∀ z : L, Function.update v j.succ z ∘ Fin.succ = Function.update (v ∘ Fin.succ) j z := by
          intro z; ext k
          by_cases hk : k = j
          · subst hk; simp [Function.update]
          · have hks : k.succ ≠ j.succ := fun h => hk (Fin.succ_injective _ h)
            simp [Function.update, hk, hks]
        simp only [f, lieDer, h0, hsucc]
        rw [ω.map_update_add (v ∘ Fin.succ) j x y, map_add]
        rw [(dPrev (ω.curryLeft (v 0))).map_update_add (v ∘ Fin.succ) j x y]
        have hsum : ∑ k : Fin (m + 1),
            ω (Function.update (Function.update (v ∘ Fin.succ) j (x + y)) k
              (br (v 0) (Function.update (v ∘ Fin.succ) j (x + y) k))) =
            (∑ k : Fin (m + 1),
              ω (Function.update (Function.update (v ∘ Fin.succ) j x) k
                (br (v 0) (Function.update (v ∘ Fin.succ) j x k)))) +
            (∑ k : Fin (m + 1),
              ω (Function.update (Function.update (v ∘ Fin.succ) j y) k
                (br (v 0) (Function.update (v ∘ Fin.succ) j y k)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = j
          · subst hk
            simp only [Function.update_self, Function.update_idem, map_add]
            exact ω.map_update_add (v ∘ Fin.succ) k (br (v 0) x) (br (v 0) y)
          · simp only [Function.update_of_ne hk]
            rw [Function.update_comm (Ne.symm hk), Function.update_comm (Ne.symm hk), Function.update_comm (Ne.symm hk)]
            exact ω.map_update_add _ j x y
        rw [hsum]; abel
    have h_smul : ∀ (v : Fin (m + 2) → L) (i : Fin (m + 2)) (r : ℝ) (x : L),
        f (Function.update v i (r • x)) = r • f (Function.update v i x) := by
      intro v i r x
      cases i using Fin.cases with
      | zero =>
        have hsucc : ∀ z : L, Function.update v 0 z ∘ Fin.succ = v ∘ Fin.succ := by
          intro z; ext k; simp [Function.update]
        simp only [f, lieDer, Function.update_self, hsucc, map_smul, LinearMap.smul_apply,
          smul_sub, Finset.smul_sum]
        have hsum : ∑ k : Fin (m + 1),
            ω (Function.update (v ∘ Fin.succ) k (r • br x ((v ∘ Fin.succ) k))) =
            ∑ k : Fin (m + 1), r • ω (Function.update (v ∘ Fin.succ) k (br x ((v ∘ Fin.succ) k))) :=
          Finset.sum_congr rfl fun k _ => ω.map_update_smul (v ∘ Fin.succ) k r (br x ((v ∘ Fin.succ) k))
        have hd : dPrev (r • ω.curryLeft x) (v ∘ Fin.succ) = r • dPrev (ω.curryLeft x) (v ∘ Fin.succ) := by
          have hc : r • ω.curryLeft x = (r : ℂ) • ω.curryLeft x := by ext u; simp
          rw [hc, map_smul]; simp
        rw [hsum, hd]
      | succ j =>
        have h0 : ∀ z : L, Function.update v j.succ z 0 = v 0 := fun z =>
          Function.update_of_ne (Fin.succ_ne_zero j).symm z v
        have hsucc : ∀ z : L, Function.update v j.succ z ∘ Fin.succ = Function.update (v ∘ Fin.succ) j z := by
          intro z; ext k
          by_cases hk : k = j
          · subst hk; simp [Function.update]
          · have hks : k.succ ≠ j.succ := fun h => hk (Fin.succ_injective _ h)
            simp [Function.update, hk, hks]
        simp only [f, lieDer, h0, hsucc, smul_sub, Finset.smul_sum]
        rw [ω.map_update_smul (v ∘ Fin.succ) j r x, LinearMap.map_smul_of_tower]
        rw [(dPrev (ω.curryLeft (v 0))).map_update_smul (v ∘ Fin.succ) j r x]
        have hsum : ∑ k : Fin (m + 1),
            ω (Function.update (Function.update (v ∘ Fin.succ) j (r • x)) k
              (br (v 0) (Function.update (v ∘ Fin.succ) j (r • x) k))) =
            ∑ k : Fin (m + 1),
              r • ω (Function.update (Function.update (v ∘ Fin.succ) j x) k
                (br (v 0) (Function.update (v ∘ Fin.succ) j x k))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k = j
          · subst hk
            simp only [Function.update_self, Function.update_idem, map_smul]
            exact ω.map_update_smul (v ∘ Fin.succ) k r (br (v 0) x)
          · simp only [Function.update_of_ne hk]
            rw [Function.update_comm (Ne.symm hk), Function.update_comm (Ne.symm hk)]
            exact ω.map_update_smul _ j r x
        rw [hsum]
    have h_eq01 : ∀ (v : Fin (m + 2) → L), v 0 = v 1 → f v = 0 := by
      intro v hv01
      dsimp only [f, lieDer]
      let w : Fin m → L := (v ∘ Fin.succ) ∘ Fin.succ
      have hcons : v ∘ Fin.succ = Fin.cons (v 0) w := by
        ext j; cases j using Fin.cases with
        | zero => exact hv01.symm
        | succ r => rfl
      rw [hcons, hdPrev_eq ω (v 0) w]
      have hsum_split : ∑ j : Fin (m + 1),
          ω (Function.update (Fin.cons (α := fun _ => L) (v 0) w) j
            (br (v 0) (Fin.cons (α := fun _ => L) (v 0) w j))) =
          ∑ j : Fin m,
            ω (Fin.cons (α := fun _ => L) (v 0) (Function.update w j (br (v 0) (w j)))) := by
        rw [Fin.sum_univ_succ]
        have h0term : ω (Function.update (Fin.cons (α := fun _ => L) (v 0) w) 0
            (br (v 0) (Fin.cons (α := fun _ => L) (v 0) w 0))) = 0 := by
          rw [Fin.cons_zero, hbr]; exact ω.map_update_zero _ 0
        rw [h0term, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; ext r; cases r using Fin.cases with
        | zero => exact Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
        | succ s =>
          simp only [Fin.cons_succ]
          by_cases hs : s = j
          · subst hs; simp [Function.update]
          · have hss : s.succ ≠ j.succ := fun h => hs (Fin.succ_injective _ h)
            simp [Function.update, hs, hss]
      rw [hsum_split, sub_self]
    have h_eqsucc : ∀ (v : Fin (m + 2) → L) (a b : Fin (m + 1)),
        v a.succ = v b.succ → a ≠ b → f v = 0 := by
      intro v a b hvab hab
      dsimp only [f, lieDer]
      have h1 : ω (v ∘ Fin.succ) = 0 := ω.map_eq_zero_of_eq (v ∘ Fin.succ) hvab hab
      have h2 : dPrev (ω.curryLeft (v 0)) (v ∘ Fin.succ) = 0 :=
        (dPrev (ω.curryLeft (v 0))).map_eq_zero_of_eq (v ∘ Fin.succ) hvab hab
      have h3 : ∑ k : Fin (m + 1), ω (Function.update (v ∘ Fin.succ) k (br (v 0) ((v ∘ Fin.succ) k))) = 0 := by
        have hpair : ∑ k : Fin (m + 1), ω (Function.update (v ∘ Fin.succ) k (br (v 0) ((v ∘ Fin.succ) k))) =
            ω (Function.update (v ∘ Fin.succ) a (br (v 0) ((v ∘ Fin.succ) a))) +
            ω (Function.update (v ∘ Fin.succ) b (br (v 0) ((v ∘ Fin.succ) b))) := by
          rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hab]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            refine ω.map_eq_zero_of_eq _ (i := a) (j := b) ?_ hab
            simp [Function.update, Ne.symm hk.1, Ne.symm hk.2, hvab]
        rw [hpair]
        have hswap : Function.update (v ∘ Fin.succ) b (br (v 0) ((v ∘ Fin.succ) b)) =
            (Function.update (v ∘ Fin.succ) a (br (v 0) ((v ∘ Fin.succ) a))) ∘ Equiv.swap a b := by
          ext k
          by_cases hka : k = a
          · subst hka
            simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_of_ne hab,
              Function.update_of_ne hab.symm, hvab]
          · by_cases hkb : k = b
            · subst hkb
              simp only [Function.comp_apply, Equiv.swap_apply_right, Function.update_self, hvab]
            · simp [Function.update, hka, hkb, Equiv.swap_apply_of_ne_of_ne hka hkb]
        rw [hswap, ω.map_swap _ hab, add_neg_cancel]
      rw [h1, map_zero, h2, h3, sub_zero, sub_zero]
    let M : MultilinearMap ℝ (fun _ : Fin (m + 2) => L) V :=
      { toFun := f
        map_update_add' := fun v i x y => by convert h_add v i x y
        map_update_smul' := fun v i r x => by convert h_smul v i r x }
    have h_swap_succ : ∀ (v : Fin (m + 2) → L) (a b : Fin (m + 1)), a ≠ b →
        f (v ∘ Equiv.swap a.succ b.succ) = - f v := by
      intro v a b hab
      have hba : b.succ ≠ a.succ := fun h => hab (Fin.succ_injective _ h.symm)
      have hsum0 : M (Function.update (Function.update v a.succ (v a.succ + v b.succ)) b.succ
          (v a.succ + v b.succ)) = 0 :=
        h_eqsucc _ a b (by simp [Function.update, hba.symm]) hab
      have hexp : M (Function.update (Function.update v a.succ (v a.succ + v b.succ)) b.succ
          (v a.succ + v b.succ)) =
          f (Function.update (Function.update v a.succ (v a.succ)) b.succ (v a.succ)) +
          f (Function.update (Function.update v a.succ (v a.succ)) b.succ (v b.succ)) +
          f (Function.update (Function.update v a.succ (v b.succ)) b.succ (v a.succ)) +
          f (Function.update (Function.update v a.succ (v b.succ)) b.succ (v b.succ)) := by
        rw [M.map_update_add]
        rw [Function.update_comm hba.symm, M.map_update_add]
        rw [Function.update_comm hba.symm, M.map_update_add]
        simp only [Function.update_comm hba]
        change (f _ + f _) + (f _ + f _) = _; abel
      have hz1 : f (Function.update (Function.update v a.succ (v a.succ)) b.succ (v a.succ)) = 0 :=
        h_eqsucc _ a b (by simp [Function.update, hba.symm]) hab
      have hz4 : f (Function.update (Function.update v a.succ (v b.succ)) b.succ (v b.succ)) = 0 :=
        h_eqsucc _ a b (by simp [Function.update, hba.symm]) hab
      have heq2 : Function.update (Function.update v a.succ (v a.succ)) b.succ (v b.succ) = v := by
        simp [Function.update_eq_self]
      have heq3 : Function.update (Function.update v a.succ (v b.succ)) b.succ (v a.succ) =
          v ∘ Equiv.swap a.succ b.succ := by
        ext k
        by_cases hka : k = a.succ
        · subst hka; simp [Function.update, Ne.symm hba]
        · by_cases hkb : k = b.succ
          · subst hkb; simp [Function.update]
          · simp [Function.update, hka, hkb, Equiv.swap_apply_of_ne_of_ne hka hkb]
      rw [hexp, hz1, hz4, heq2, heq3, zero_add, add_zero] at hsum0
      exact eq_neg_of_add_eq_zero_right hsum0
    { toFun := f
      map_update_add' := fun v i x y => by convert h_add v i x y
      map_update_smul' := fun v i r x => by convert h_smul v i r x
      map_eq_zero_of_eq' := fun v {i j} hvij hij => by
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact (hij rfl).elim
          | succ b =>
            by_cases hb : b = 0
            · subst hb; exact h_eq01 v hvij
            · have hsw := h_swap_succ v 0 b (Ne.symm hb)
              have hz : f (v ∘ Equiv.swap (0 : Fin (m + 1)).succ b.succ) = 0 := by
                refine h_eq01 _ ?_
                have h0ne1 : (0 : Fin (m + 2)) ≠ (0 : Fin (m + 1)).succ := (Fin.succ_ne_zero _).symm
                have h0neb : (0 : Fin (m + 2)) ≠ b.succ := (Fin.succ_ne_zero _).symm
                have h1eq : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
                simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0ne1 h0neb, h1eq,
                  Equiv.swap_apply_left]
                exact hvij
              rw [hz] at hsw; exact neg_eq_zero.mp hsw.symm
        | succ a =>
          cases j using Fin.cases with
          | zero =>
            by_cases ha : a = 0
            · subst ha; exact h_eq01 v hvij.symm
            · have hsw := h_swap_succ v 0 a (Ne.symm ha)
              have hz : f (v ∘ Equiv.swap (0 : Fin (m + 1)).succ a.succ) = 0 := by
                refine h_eq01 _ ?_
                have h0ne1 : (0 : Fin (m + 2)) ≠ (0 : Fin (m + 1)).succ := (Fin.succ_ne_zero _).symm
                have h0nea : (0 : Fin (m + 2)) ≠ a.succ := (Fin.succ_ne_zero _).symm
                have h1eq : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
                simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0ne1 h0nea, h1eq,
                  Equiv.swap_apply_left]
                exact hvij.symm
              rw [hz] at hsw; exact neg_eq_zero.mp hsw.symm
          | succ b =>
            exact h_eqsucc v a b hvij (fun h => hij (congrArg Fin.succ h)) }
    map_add' := fun ω₁ ω₂ => by
      ext v
      change (act (v 0) ((ω₁ + ω₂) (v ∘ Fin.succ)) -
          ∑ k : Fin (m + 1), (ω₁ + ω₂) (Function.update (v ∘ Fin.succ) k (br (v 0) ((v ∘ Fin.succ) k)))) -
          dPrev ((ω₁ + ω₂).curryLeft (v 0)) (v ∘ Fin.succ) =
        ((act (v 0) (ω₁ (v ∘ Fin.succ)) -
          ∑ k : Fin (m + 1), ω₁ (Function.update (v ∘ Fin.succ) k (br (v 0) ((v ∘ Fin.succ) k)))) -
          dPrev (ω₁.curryLeft (v 0)) (v ∘ Fin.succ)) +
        ((act (v 0) (ω₂ (v ∘ Fin.succ)) -
          ∑ k : Fin (m + 1), ω₂ (Function.update (v ∘ Fin.succ) k (br (v 0) ((v ∘ Fin.succ) k)))) -
          dPrev (ω₂.curryLeft (v 0)) (v ∘ Fin.succ))
      simp only [AlternatingMap.add_apply, map_add, Finset.sum_add_distrib]
      have hc : (ω₁ + ω₂).curryLeft (v 0) = ω₁.curryLeft (v 0) + ω₂.curryLeft (v 0) := rfl
      rw [hc, map_add]; simp only [AlternatingMap.add_apply]; abel
    map_smul' := fun c ω => by
      ext v
      change (act (v 0) ((c • ω) (v ∘ Fin.succ)) -
          ∑ k : Fin (m + 1), (c • ω) (Function.update (v ∘ Fin.succ) k (br (v 0) ((v ∘ Fin.succ) k)))) -
          dPrev ((c • ω).curryLeft (v 0)) (v ∘ Fin.succ) =
        c • ((act (v 0) (ω (v ∘ Fin.succ)) -
          ∑ k : Fin (m + 1), ω (Function.update (v ∘ Fin.succ) k (br (v 0) ((v ∘ Fin.succ) k)))) -
          dPrev (ω.curryLeft (v 0)) (v ∘ Fin.succ))
      simp only [AlternatingMap.smul_apply, map_smul, Finset.smul_sum, smul_sub]
      have hc : (c • ω).curryLeft (v 0) = c • ω.curryLeft (v 0) := rfl
      rw [hc, map_smul]; rfl }

/-- Recursive Chevalley-Eilenberg differential packaged with its Cartan identity on repeated entry. -/
noncomputable def ceDiffPack {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (hbr : ∀ x, br x x = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V)) :
    (q : ℕ) →
      { d : (AlternatingMap ℝ L V (Fin q)) →ₗ[ℂ] (AlternatingMap ℝ L V (Fin (q + 1))) //
        ∀ (η : AlternatingMap ℝ L V (Fin (q + 1))) (X : L) (w : Fin q → L),
          d (η.curryLeft X) (Fin.cons X w) =
            act X (η (Fin.cons X w)) -
            ∑ j : Fin q, η (Fin.cons X (Function.update w j (br X (w j)))) }
  | 0 =>
    ⟨{ toFun := fun ω =>
        { toFun := fun v => act (v 0) (ω Fin.elim0)
          map_update_add' := fun v i x y => by fin_cases i; simp
          map_update_smul' := fun v i r x => by fin_cases i; simp
          map_eq_zero_of_eq' := fun v {i j} _ hij => by fin_cases i; fin_cases j; exact (hij rfl).elim }
       map_add' := fun _ _ => by ext v; simp
       map_smul' := fun _ _ => by ext v; simp },
     fun η X w => by
       have hw : w = Fin.elim0 := Subsingleton.elim _ _
       subst hw
       change act (Fin.cons (α := fun _ => L) X Fin.elim0 0) ((η.curryLeft X) Fin.elim0) = _
       simp [Fin.cons_zero, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]⟩
  | m + 1 =>
    let prev := ceDiffPack br hbr act m
    ⟨ceDiffStep br hbr act m prev.1 prev.2,
     fun η X w => by
       let cw : Fin (m + 2) → L := Fin.cons X w
       change (act (cw 0) ((η.curryLeft X) (cw ∘ Fin.succ)) -
         (∑ j : Fin (m + 1), (η.curryLeft X) (Function.update (cw ∘ Fin.succ) j
           (br (cw 0) ((cw ∘ Fin.succ) j))))) -
         prev.1 ((η.curryLeft X).curryLeft (cw 0)) (cw ∘ Fin.succ) = _
       have hcur : (η.curryLeft X).curryLeft X = 0 := by
         ext u
         exact η.map_eq_zero_of_eq (Fin.cons X (Fin.cons X u)) (i := 0) (j := 1) rfl
           (Fin.succ_ne_zero (0 : Fin (m + 1))).symm
       have hcw0 : cw 0 = X := rfl
       have hsucc : cw ∘ Fin.succ = w := by ext j; rfl
       rw [hcw0, hsucc, hcur, map_zero]
       simp only [AlternatingMap.zero_apply, sub_zero, AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]⟩

/-- The Chevalley-Eilenberg differential on alternating multilinear maps. -/
noncomputable def ceDiffGen {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (hbr : ∀ x, br x x = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V)) (q : ℕ) :
    (AlternatingMap ℝ L V (Fin q)) →ₗ[ℂ] (AlternatingMap ℝ L V (Fin (q + 1))) :=
  (ceDiffPack br hbr act q).1

/-- Relative Chevalley-Eilenberg q-cochains C^q(g, K; V) = Hom_K(⋀^q(g/k), V). -/
def RelCochain (n : ℕ) (K : Subgroup (GLR n)) (V : Submodule ℂ (glR n → ℂ)) (q : ℕ) :
    Submodule ℂ (AlternatingMap ℝ (glR n) V (Fin q)) where
  carrier :=
    { ω | (∀ (v : Fin q → glR n) (i : Fin q), v i ∈ kSubalgebra n → ω v = 0) ∧
          (∀ (k : K) (v : Fin q → glR n),
            (ω (fun i => adAction k.val (v i))).val = rightTranslate k.val (ω v).val) }
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' {ω₁ ω₂} h₁ h₂ :=
    ⟨fun v i hi => by simp [h₁.1 v i hi, h₂.1 v i hi],
     fun k v => by
       have hadd : ((ω₁ + ω₂) (fun i => adAction k.val (v i))).val =
           (ω₁ (fun i => adAction k.val (v i))).val + (ω₂ (fun i => adAction k.val (v i))).val := rfl
       rw [hadd, h₁.2 k v, h₂.2 k v]; rfl⟩
  smul_mem' c {ω} h :=
    ⟨fun v i hi => by simp [h.1 v i hi],
     fun k v => by
       have hsm : ((c • ω) (fun i => adAction k.val (v i))).val =
           c • (ω (fun i => adAction k.val (v i))).val := rfl
       rw [hsm, h.2 k v]; rfl⟩

/-- Relative Chevalley-Eilenberg differential on C^q(g, K; V) for any (g, K)-submodule V <= PrincipalSeries n. -/
noncomputable def relCeDiff (n : ℕ) (K : Subgroup (GLR n)) (hK : soRpos n ≤ K)
    (V : Submodule ℂ (glR n → ℂ)) (hV_le : V ≤ PrincipalSeries n)
    (act : glR n →ₗ[ℝ] (V →ₗ[ℂ] V))
    (hact : ∀ (X : glR n) (f : V), (act X f).val = lieDeriv X f.val)
    (q : ℕ) :
    RelCochain n K V q →ₗ[ℂ] RelCochain n K V (q + 1) where
  toFun ω :=
    ⟨ceDiffGen (lieBracketLM n) (fun X => sub_self (X * X)) act q ω.val, by
      have hbr0 : ∀ X : glR n, lieBracketLM n X X = 0 := fun X => sub_self (X * X)
      have hopen : IsOpen { A : MatR n | (Matrix.of A).det ≠ 0 } := by
        have hdet : Continuous (fun A : MatR n => (Matrix.of A).det) := by
          have h : (fun A : MatR n => (Matrix.of A).det) =
              fun A => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i := by
            funext A; rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Units.smul_def, zsmul_eq_mul]; rfl
          rw [h]
          exact continuous_finsetSum _ fun σ _ =>
            continuous_const.mul (continuous_finsetProd _ fun i _ =>
              (continuous_apply i).comp (continuous_apply (σ i)))
        exact isOpen_ne.preimage hdet
      have hrt_lie : ∀ (k : GLR n) (X : glR n) (f : glR n → ℂ),
          ContDiffOn ℝ ⊤ (fun A : MatR n => f (Matrix.of A)) { A : MatR n | (Matrix.of A).det ≠ 0 } →
          rightTranslate k (lieDeriv X f) = lieDeriv (adAction k X) (rightTranslate k f) := by
        intro k X f hf
        ext x
        by_cases hx : x.det = 0
        · have hxk : (x * k.val).det = 0 := by rw [Matrix.det_mul, hx, zero_mul]
          simp [rightTranslate, lieDeriv, hx, hxk]
        · have hxk : (x * k.val).det ≠ 0 := by
            rw [Matrix.det_mul]; exact mul_ne_zero hx (Matrix.GeneralLinearGroup.det k).ne_zero
          simp only [rightTranslate, lieDeriv, if_pos hxk, if_pos hx]
          have hUxk : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm (x * k.val)) :=
            hopen.mem_nhds hxk
          have hdiff := (hf.contDiffAt hUxk).differentiableAt (by simp)
          have hpt : matMulRightCLM k.val (Matrix.of.symm x) = Matrix.of.symm (x * k.val) := rfl
          have hcomp : HasFDerivAt (fun A : MatR n => f (Matrix.of (matMulRightCLM k.val A)))
              ((fderiv ℝ (fun A : MatR n => f (Matrix.of A)) (Matrix.of.symm (x * k.val))).comp
                (matMulRightCLM k.val)) (Matrix.of.symm x) :=
            (hpt ▸ hdiff.hasFDerivAt).comp (Matrix.of.symm x) (matMulRightCLM k.val).hasFDerivAt
          have heq := congrArg (fun L => L (Matrix.of.symm (x * adAction k X))) hcomp.fderiv
          have hfun : (fun A : MatR n => f (Matrix.of (matMulRightCLM k.val A))) =
              (fun A : MatR n => f (Matrix.of A * k.val)) := rfl
          rw [hfun] at heq; rw [heq]
          have hkk : (k⁻¹).val * k.val = 1 := by exact_mod_cast Units.inv_mul k
          have hmul : x * adAction k X * k.val = x * k.val * X := by
            dsimp only [adAction]
            calc x * (k.val * X * (k⁻¹).val) * k.val
                = x * k.val * X * ((k⁻¹).val * k.val) := by simp [Matrix.mul_assoc]
              _ = x * k.val * X := by rw [hkk, Matrix.mul_one]
          change fderiv ℝ (fun A : MatR n => f (Matrix.of A)) (Matrix.of.symm (x * k.val)) (Matrix.of.symm (x * k.val * X)) =
            fderiv ℝ (fun A : MatR n => f (Matrix.of A)) (Matrix.of.symm (x * k.val))
              (Matrix.of.symm (x * adAction k X * k.val))
          rw [hmul]
      have had_br : ∀ (k : GLR n) (X Y : glR n),
          adAction k (lieBracketLM n X Y) = lieBracketLM n (adAction k X) (adAction k Y) := by
        intro k X Y
        have hkk : (k⁻¹).val * k.val = 1 := by exact_mod_cast Units.inv_mul k
        dsimp only [adAction, lieBracketLM, LinearMap.coe_mk, AddHom.coe_mk]
        calc k.val * (X * Y - Y * X) * (k⁻¹).val
            = k.val * X * 1 * Y * (k⁻¹).val - k.val * Y * 1 * X * (k⁻¹).val := by
                simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
          _ = k.val * X * ((k⁻¹).val * k.val) * Y * (k⁻¹).val -
                k.val * Y * ((k⁻¹).val * k.val) * X * (k⁻¹).val := by rw [hkk]
          _ = (k.val * X * (k⁻¹).val) * (k.val * Y * (k⁻¹).val) -
                (k.val * Y * (k⁻¹).val) * (k.val * X * (k⁻¹).val) := by simp [Matrix.mul_assoc]
      have hK_pair : ∀ (k : K) (p : ℕ) (ω₁ ω₂ : AlternatingMap ℝ (glR n) V (Fin p)),
          (∀ u : Fin p → glR n, (ω₁ (fun i => adAction k.val (u i))).val = rightTranslate k.val (ω₂ u).val) →
          ∀ u : Fin (p + 1) → glR n,
            (ceDiffGen (lieBracketLM n) hbr0 act p ω₁ (fun i => adAction k.val (u i))).val =
              rightTranslate k.val (ceDiffGen (lieBracketLM n) hbr0 act p ω₂ u).val := by
        intro k p
        induction p with
        | zero =>
          intro ω₁ ω₂ h12 u
          change (act (adAction k.val (u 0)) (ω₁ Fin.elim0)).val =
            rightTranslate k.val (act (u 0) (ω₂ Fin.elim0)).val
          rw [hact, hact]
          have h0 : (ω₁ Fin.elim0).val = rightTranslate k.val (ω₂ Fin.elim0).val := by
            have := h12 Fin.elim0
            have he : (fun i : Fin 0 => adAction k.val (Fin.elim0 i)) = Fin.elim0 := Subsingleton.elim _ _
            rwa [he] at this
          rw [h0]
          exact (hrt_lie k.val (u 0) (ω₂ Fin.elim0).val (hV_le (ω₂ Fin.elim0).property).2.1).symm
        | succ p' ihp =>
          intro ω₁ ω₂ h12 u
          change ((act (adAction k.val (u 0)) (ω₁ (fun i => adAction k.val (u i.succ))) -
            (∑ j : Fin (p' + 1), ω₁ (Function.update (fun i => adAction k.val (u i.succ)) j
              (lieBracketLM n (adAction k.val (u 0)) (adAction k.val (u j.succ)))))) -
            ceDiffGen (lieBracketLM n) hbr0 act p' (ω₁.curryLeft (adAction k.val (u 0)))
              (fun i => adAction k.val (u i.succ))).val =
            rightTranslate k.val ((act (u 0) (ω₂ (u ∘ Fin.succ)) -
              (∑ j : Fin (p' + 1), ω₂ (Function.update (u ∘ Fin.succ) j (lieBracketLM n (u 0) (u j.succ))))) -
              ceDiffGen (lieBracketLM n) hbr0 act p' (ω₂.curryLeft (u 0)) (u ∘ Fin.succ)).val
          have ha1 : (act (adAction k.val (u 0)) (ω₁ (fun i => adAction k.val (u i.succ)))).val =
              rightTranslate k.val (act (u 0) (ω₂ (u ∘ Fin.succ))).val := by
            have h12' : (ω₁ (fun i => adAction k.val (u i.succ))).val = rightTranslate k.val (ω₂ (u ∘ Fin.succ)).val :=
              h12 (u ∘ Fin.succ)
            rw [hact, hact, h12']
            exact (hrt_lie k.val (u 0) (ω₂ (u ∘ Fin.succ)).val (hV_le (ω₂ (u ∘ Fin.succ)).property).2.1).symm
          have ha2 : (∑ j : Fin (p' + 1), ω₁ (Function.update (fun i => adAction k.val (u i.succ)) j
                (lieBracketLM n (adAction k.val (u 0)) (adAction k.val (u j.succ))))).val =
              rightTranslate k.val (∑ j : Fin (p' + 1),
                ω₂ (Function.update (u ∘ Fin.succ) j (lieBracketLM n (u 0) (u j.succ)))).val := by
            simp only [Submodule.coe_sum]
            have hrt_s : rightTranslate k.val (∑ j : Fin (p' + 1),
                (ω₂ (Function.update (u ∘ Fin.succ) j (lieBracketLM n (u 0) (u j.succ)))).val) =
                ∑ j : Fin (p' + 1), rightTranslate k.val
                  (ω₂ (Function.update (u ∘ Fin.succ) j (lieBracketLM n (u 0) (u j.succ)))).val := by
              ext x; simp [rightTranslate, Finset.sum_apply]
            rw [hrt_s]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hupd : Function.update (fun i => adAction k.val (u i.succ)) j
                  (lieBracketLM n (adAction k.val (u 0)) (adAction k.val (u j.succ))) =
                fun i => adAction k.val (Function.update (u ∘ Fin.succ) j (lieBracketLM n (u 0) (u j.succ)) i) := by
              ext i; by_cases hij : i = j
              · subst hij; simp [Function.update, had_br]
              · simp [Function.update, hij]
            rw [hupd, h12]
          have ha3 := ihp (ω₁.curryLeft (adAction k.val (u 0))) (ω₂.curryLeft (u 0)) (fun w => by
            have hcons : Fin.cons (adAction k.val (u 0)) (fun i => adAction k.val (w i)) =
                fun i => adAction k.val (Fin.cons (α := fun _ => glR n) (u 0) w i) := by
              ext i; cases i using Fin.cases with | zero => rfl | succ _ => rfl
            change (ω₁ (Fin.cons (adAction k.val (u 0)) (fun i => adAction k.val (w i)))).val = _
            rw [hcons]; exact h12 (Fin.cons (u 0) w)) (u ∘ Fin.succ)
          have ha3' : (ceDiffGen (lieBracketLM n) hbr0 act p' (ω₁.curryLeft (adAction k.val (u 0)))
                (fun i => adAction k.val (u i.succ))).val =
              rightTranslate k.val (ceDiffGen (lieBracketLM n) hbr0 act p' (ω₂.curryLeft (u 0)) (u ∘ Fin.succ)).val := ha3
          have hsub : ∀ (a b c : V), (a - b - c).val = a.val - b.val - c.val := fun _ _ _ => rfl
          rw [hsub, hsub, ha1, ha2, ha3']; rfl
      have hk_inf : ∀ (X : glR n), X ∈ kSubalgebra n →
          ∀ (u : Fin q → glR n),
            act X (ω.val u) = ∑ j : Fin q, ω.val (Function.update u j (lieBracketLM n X (u j))) := by
        intro X hX u
        rcases hX with ⟨c, hc⟩
        let a : ℝ := c / 2
        let A : glR n := X - a • (1 : glR n)
        have hXeq : X = a • (1 : glR n) + A := by simp [A]
        have hA : Aᵀ = -A := by
          have h1 : Aᵀ = Xᵀ - a • (1 : glR n) := by simp [A, Matrix.transpose_sub]
          rw [h1]
          have h2 : Xᵀ = c • (1 : glR n) - X := eq_sub_of_add_eq' hc
          rw [h2]; dsimp only [A, a]
          ext i j; simp; ring
        let M : ℝ → glR n := fun t => (1 : glR n) - (t / 2) • A
        let P : ℝ → glR n := fun t => (1 : glR n) + (t / 2) • A
        let γm : ℝ → glR n := fun t => (1 + a * t) • (P t * (M t)⁻¹)
        let γ : ℝ → MatR n := fun t => Matrix.of.symm (γm t)
        have hM0 : M 0 = 1 := by simp [M]
        have hP0 : P 0 = 1 := by simp [P]
        have hM_diff : ∀ t i j, HasDerivAt (fun s => M s i j) ((-(1 / 2 : ℝ)) * A i j) t := by
          intro t i j
          have h1 : (fun s => M s i j) = fun s => (1 : glR n) i j - (s / 2) * A i j := by
            funext s; simp [M]
          rw [h1]
          have h2 := (hasDerivAt_const t ((1 : glR n) i j)).fun_sub (((hasDerivAt_id t).div_const 2).mul_const (A i j))
          exact h2.congr_deriv (by ring)
        have hP_deriv : ∀ i j, HasDerivAt (fun t => P t i j) ((1 / 2 : ℝ) * A i j) 0 := by
          intro i j
          have h1 : (fun t => P t i j) = fun t => (1 : glR n) i j + (t / 2) * A i j := by
            funext t; simp [P]
          rw [h1]
          have h2 := (hasDerivAt_const (0 : ℝ) ((1 : glR n) i j)).fun_add (((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const (A i j))
          exact h2.congr_deriv (by ring)
        have hM_det_cont : Continuous (fun t => (M t).det) := by
          have h : (fun t => (M t).det) =
              fun t => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M t (σ i) i := by
            funext t; rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => ?_; rw [Units.smul_def, zsmul_eq_mul]
          rw [h]
          exact continuous_finsetSum _ fun σ _ =>
            continuous_const.mul (continuous_finsetProd _ fun i _ =>
              continuous_iff_continuousAt.mpr fun t => (hM_diff t (σ i) i).continuousAt)
        have hdet0 : (M 0).det = 1 := by rw [hM0, Matrix.det_one]
        have hnhds1 : ∀ᶠ t in nhds (0 : ℝ), (M t).det ≠ 0 :=
          (isOpen_ne.preimage hM_det_cont).mem_nhds (by rw [Set.mem_preimage, hdet0]; exact one_ne_zero)
        have hnhds2 : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + a * t :=
          (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds (by simp)
        rcases Metric.eventually_nhds_iff.mp (hnhds1.and hnhds2) with ⟨ε, hε, hball⟩
        have hdet_diff : DifferentiableAt ℝ (fun t => (M t).det) 0 := by
          have h : (fun t => (M t).det) =
              fun t => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M t (σ i) i := by
            funext t; rw [Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => ?_; rw [Units.smul_def, zsmul_eq_mul]
          rw [h]
          exact DifferentiableAt.fun_sum fun σ _ =>
            (DifferentiableAt.fun_finsetProd fun i _ => (hM_diff 0 (σ i) i).differentiableAt).const_mul _
        have hadj_diff : ∀ i j, DifferentiableAt ℝ (fun t => (M t).adjugate i j) 0 := by
          intro i j
          have h : (fun t => (M t).adjugate i j) =
              fun t => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                ∏ l, ((M t).updateRow j (Pi.single i 1)) (σ l) l := by
            funext t; rw [Matrix.adjugate_apply, Matrix.det_apply]
            refine Finset.sum_congr rfl fun σ _ => ?_; rw [Units.smul_def, zsmul_eq_mul]
          rw [h]
          exact DifferentiableAt.fun_sum fun σ _ =>
            (DifferentiableAt.fun_finsetProd fun l _ => by
              by_cases hl : σ l = j
              · have hc : (fun t => ((M t).updateRow j (Pi.single i (1 : ℝ))) (σ l) l) =
                    fun _ => (Pi.single i (1 : ℝ) : Fin (2 * n) → ℝ) l := by
                  funext t; simp [Matrix.updateRow_apply, hl]
                rw [hc]; exact differentiableAt_const _
              · have hc : (fun t => ((M t).updateRow j (Pi.single i (1 : ℝ))) (σ l) l) = fun t => M t (σ l) l := by
                  funext t; simp [Matrix.updateRow_apply, hl]
                rw [hc]; exact (hM_diff 0 (σ l) l).differentiableAt).const_mul _
        have hMinv_diff : ∀ i j, DifferentiableAt ℝ (fun t => (M t)⁻¹ i j) 0 := by
          intro i j
          have h : (fun t => (M t)⁻¹ i j) = fun t => ((M t).det)⁻¹ * (M t).adjugate i j := by
            funext t; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']
          rw [h]
          exact (hdet_diff.inv (by rw [hdet0]; exact one_ne_zero)).mul (hadj_diff i j)
        have hMinv_deriv : ∀ i j, HasDerivAt (fun t => (M t)⁻¹ i j) ((1 / 2 : ℝ) * A i j) 0 := by
          intro i j
          have hprod : (fun t => ∑ l, M t i l * (M t)⁻¹ l j) =ᶠ[nhds (0 : ℝ)] fun _ => (1 : glR n) i j := by
            filter_upwards [hnhds1] with t ht
            exact congrFun (congrFun (Matrix.mul_nonsing_inv (M t) (isUnit_iff_ne_zero.mpr ht)) i) j
          have hd1 : HasDerivAt (fun t => ∑ l, M t i l * (M t)⁻¹ l j)
              (∑ l, (((-(1 / 2 : ℝ)) * A i l) * (M 0)⁻¹ l j + M 0 i l * deriv (fun t => (M t)⁻¹ l j) 0)) 0 :=
            HasDerivAt.fun_sum fun l _ => (hM_diff 0 i l).fun_mul (hMinv_diff l j).hasDerivAt
          have hd0 : HasDerivAt (fun t => ∑ l, M t i l * (M t)⁻¹ l j) 0 0 :=
            (hasDerivAt_const (0 : ℝ) ((1 : glR n) i j)).congr_of_eventuallyEq hprod
          have heq := hd1.unique hd0
          rw [hM0, inv_one] at heq
          have hsim : (-(1 / 2 : ℝ)) * A i j + deriv (fun t => (M t)⁻¹ i j) 0 = 0 := by
            simpa [Matrix.one_apply, Finset.sum_add_distrib] using heq
          have hdval : deriv (fun t => (M t)⁻¹ i j) 0 = (1 / 2 : ℝ) * A i j := by linarith
          rw [← hdval]; exact (hMinv_diff i j).hasDerivAt
        have hγ_deriv : HasDerivAt γ (Matrix.of.symm X) 0 := by
          rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
          have hmul : HasDerivAt (fun t => (P t * (M t)⁻¹) i j) (A i j) 0 := by
            have hsum : HasDerivAt (fun t => ∑ l, P t i l * (M t)⁻¹ l j)
                (∑ l, (((1 / 2 : ℝ) * A i l) * (M 0)⁻¹ l j + P 0 i l * ((1 / 2 : ℝ) * A l j))) 0 :=
              HasDerivAt.fun_sum fun l _ => (hP_deriv i l).fun_mul (hMinv_deriv l j)
            rw [hM0, hP0, inv_one] at hsum
            exact hsum.congr_deriv (by simp [Matrix.one_apply, Finset.sum_add_distrib]; ring)
          have hsc : HasDerivAt (fun t : ℝ => 1 + a * t) a 0 := by
            have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul a)
            simpa using h
          have hcomb := hsc.fun_mul hmul
          have hfeq : (fun t => γ t i j) = fun t => (1 + a * t) * (P t * (M t)⁻¹) i j := by
            funext t; simp [γ, γm]
          rw [hfeq]
          exact hcomb.congr_deriv (by
            rw [hXeq, hP0, hM0, inv_one, Matrix.mul_one]
            simp [Matrix.one_apply])
        have hγ_orth : ∀ t : ℝ, |t| < ε →
            0 < (γm t).det ∧ (γm t)ᵀ * γm t = ((1 + a * t) ^ 2) • (1 : glR n) ∧ 0 < 1 + a * t := by
          intro t ht
          have hbt := hball (by simpa [Real.dist_eq] using ht)
          have hdetM : (M t).det ≠ 0 := hbt.1
          have hpos : 0 < 1 + a * t := hbt.2
          have hMT : (M t)ᵀ = P t := by simp [M, P, Matrix.transpose_sub, hA, sub_neg_eq_add]
          have hPT : (P t)ᵀ = M t := by simp [M, P, Matrix.transpose_add, hA, sub_eq_add_neg]
          have hcomm : M t * P t = P t * M t := by
            dsimp only [M, P]
            rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
            abel
          have hdetP : (P t).det = (M t).det := by rw [← hMT, Matrix.det_transpose]
          have hCorth : (P t * (M t)⁻¹)ᵀ * (P t * (M t)⁻¹) = 1 := by
            rw [Matrix.transpose_mul, hPT, Matrix.transpose_nonsing_inv, hMT]
            calc (P t)⁻¹ * M t * (P t * (M t)⁻¹)
                = (P t)⁻¹ * (M t * P t) * (M t)⁻¹ := by simp [Matrix.mul_assoc]
              _ = (P t)⁻¹ * (P t * M t) * (M t)⁻¹ := by rw [hcomm]
              _ = ((P t)⁻¹ * P t) * (M t * (M t)⁻¹) := by simp [Matrix.mul_assoc]
              _ = 1 := by
                rw [Matrix.nonsing_inv_mul (P t) (isUnit_iff_ne_zero.mpr (hdetP ▸ hdetM)),
                  Matrix.mul_nonsing_inv (M t) (isUnit_iff_ne_zero.mpr hdetM), Matrix.mul_one]
          have hCdet : (P t * (M t)⁻¹).det = 1 := by
            rw [Matrix.det_mul, Matrix.det_nonsing_inv, hdetP]
            simp [Ring.inverse_eq_inv', mul_inv_cancel₀ hdetM]
          refine ⟨?_, ?_, hpos⟩
          · simp only [γm, Matrix.det_smul, hCdet, mul_one]; exact pow_pos hpos _
          · simp only [γm, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hCorth, smul_smul, sq]
        have hγinv_deriv : ∀ i j, HasDerivAt (fun t => (γm t)⁻¹ i j) ((-X) i j) 0 := by
          intro i j
          have hinv_eq : (fun t => (γm t)⁻¹ i j) =ᶠ[nhds (0 : ℝ)] fun t => ((1 + a * t) ^ 2)⁻¹ * γ t j i := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
            have ht' : |t| < ε := by simpa [Real.dist_eq] using ht
            rcases hγ_orth t ht' with ⟨_, hgtg, hpos⟩
            have hleft : (((1 + a * t) ^ 2)⁻¹ • (γm t)ᵀ) * γm t = 1 := by
              rw [Matrix.smul_mul, hgtg, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), one_smul]
            have hinv := Matrix.inv_eq_left_inv hleft
            simp [γ, hinv]
          refine HasDerivAt.congr_of_eventuallyEq ?_ hinv_eq
          have hγji : HasDerivAt (fun t => γ t j i) (X j i) 0 :=
            (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hγ_deriv) j)) i
          have hsc : HasDerivAt (fun t : ℝ => ((1 + a * t) ^ 2)⁻¹) (-2 * a) 0 := by
            have h1 : HasDerivAt (fun t : ℝ => 1 + a * t) a 0 := by
              simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul a)
            exact ((h1.fun_pow 2).inv (by norm_num)).congr_deriv (by ring)
          have hprod := hsc.fun_mul hγji
          refine hprod.congr_deriv ?_
          have hγ0 : γ 0 j i = (1 : glR n) j i := by simp [γ, γm, hP0, hM0]
          have hXji : X j i = 2 * a * (1 : glR n) i j - X i j := by
            have h1 := congrFun (congrFun hc i) j
            simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at h1
            dsimp only [a]; linarith
          rw [hγ0, hXji]
          by_cases hij : i = j
          · subst hij; simp; ring
          · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
        apply Subtype.ext; ext x
        by_cases hx : x.det = 0
        · rw [hact, Submodule.coe_sum, Finset.sum_apply]
          have hlhs : lieDeriv X (ω.val u).val x = 0 := by simp [lieDeriv, hx]
          have hrhs : ∑ j : Fin q, (ω.val (Function.update u j (lieBracketLM n X (u j)))).val x = 0 :=
            Finset.sum_eq_zero fun j _ => (hV_le (ω.val _).property).1 x hx
          rw [hlhs, hrhs]
        · rw [hact, Submodule.coe_sum, Finset.sum_apply]
          have hγ0 : γ 0 = Matrix.of.symm (1 : glR n) := by simp [γ, γm, hP0, hM0]
          have hmulL : HasDerivAt (fun t => Matrix.of.symm (x * γm t)) (Matrix.of.symm (x * X)) 0 := by
            rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
            change HasDerivAt (fun t => ∑ l, x i l * γ t l j) (∑ l, x i l * X l j) 0
            exact HasDerivAt.fun_sum fun l _ =>
              ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hγ_deriv) l)) j).const_mul (x i l)
          have hUx : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm x) := hopen.mem_nhds hx
          have hfd := ((hV_le (ω.val u).property).2.1.contDiffAt hUx).differentiableAt (by simp) |>.hasFDerivAt
          have hR_deriv : HasDerivAt (fun t => (ω.val u).val (x * γm t)) (lieDeriv X (ω.val u).val x) 0 := by
            have hpt0 : Matrix.of.symm (x * γm 0) = Matrix.of.symm x := by
              have h1 : γm 0 = 1 := by simp [γm, hP0, hM0]
              rw [h1, Matrix.mul_one]
            have hcomp : HasDerivAt (fun t => (ω.val u).val (Matrix.of (Matrix.of.symm (x * γm t))))
                (fderiv ℝ (fun A : MatR n => (ω.val u).val (Matrix.of A)) (Matrix.of.symm x) (Matrix.of.symm (x * X))) 0 := by
              have hc := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hpt0 ▸ hfd) hmulL
              simpa [Function.comp_def, hpt0] using hc
            simpa [lieDeriv, if_pos hx] using hcomp
          have hconj_deriv : ∀ (r : Fin q) (i j : Fin (2 * n)),
              HasDerivAt (fun t => (γm t * u r * (γm t)⁻¹) i j) ((lieBracketLM n X (u r)) i j) 0 := by
            intro r i j
            have h1 : ∀ a b, HasDerivAt (fun t => (γm t * u r) a b) ((X * u r) a b) 0 := by
              intro a b
              change HasDerivAt (fun t => ∑ l, γ t a l * u r l b) (∑ l, X a l * u r l b) 0
              exact HasDerivAt.fun_sum fun l _ =>
                ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hγ_deriv) a)) l).mul_const (u r l b)
            change HasDerivAt (fun t => ∑ l, (γm t * u r) i l * (γm t)⁻¹ l j) _ 0
            have hd := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (2 * n)))) fun l _ =>
              (h1 i l).fun_mul (hγinv_deriv l j)
            refine hd.congr_deriv ?_
            have hγm0 : γm 0 = 1 := by simp [γm, hP0, hM0]
            rw [hγm0, inv_one, Matrix.one_mul]
            simp [lieBracketLM, Matrix.mul_apply, Matrix.one_apply, Finset.sum_add_distrib, sub_eq_add_neg]
          let Bidx := Fin (2 * n) × Fin (2 * n)
          have hM_expand : ∀ (w : Fin q → glR n),
              (ω.val w).val x =
                ∑ α : Fin q → Bidx, (∏ r : Fin q, ((w r (α r).1 (α r).2 : ℝ) : ℂ)) *
                  (ω.val (fun r => matBasis (α r))).val x := by
            intro w
            have hw_eq : w = fun r => ∑ p : Bidx, (w r p.1 p.2) • matBasis p := by
              ext r i j
              rw [Matrix.sum_apply, ← Finset.sum_subset (s₁ := {(i, j)}) (Finset.subset_univ _)]
              · simp [matBasis]
              · intro p _ hp
                simp only [Finset.mem_singleton] at hp
                simp only [Matrix.smul_apply, smul_eq_mul, matBasis, Matrix.of_apply]
                have hne : ¬(i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1.symm h2.symm)
                simp [hne]
            conv_lhs => rw [hw_eq]
            have hms : ω.val (fun r => ∑ p ∈ (Finset.univ : Finset Bidx), (w r p.1 p.2) • matBasis p) =
                ∑ α : Fin q → Bidx, ω.val (fun r => (w r (α r).1 (α r).2) • matBasis (α r)) := by
              simpa using ω.val.toMultilinearMap.map_sum_finset
                (fun r p => (w r p.1 p.2) • matBasis p) (fun _ : Fin q => (Finset.univ : Finset Bidx))
            rw [hms, Submodule.coe_sum, Finset.sum_apply]
            refine Finset.sum_congr rfl fun α _ => ?_
            have hsm : ω.val (fun r => (w r (α r).1 (α r).2) • matBasis (α r)) =
                (∏ r : Fin q, w r (α r).1 (α r).2) • ω.val (fun r => matBasis (α r)) :=
              ω.val.toMultilinearMap.map_smul_univ (fun r => w r (α r).1 (α r).2) (fun r => matBasis (α r))
            rw [hsm]; simp [Complex.real_smul]
          have hL_deriv : HasDerivAt (fun t => (ω.val (fun r => γm t * u r * (γm t)⁻¹)).val x)
              (∑ j : Fin q, (ω.val (Function.update u j (lieBracketLM n X (u j)))).val x) 0 := by
            have hfun : (fun t => (ω.val (fun r => γm t * u r * (γm t)⁻¹)).val x) =
                fun t => ∑ α : Fin q → Bidx,
                  (∏ r : Fin q, (((γm t * u r * (γm t)⁻¹) (α r).1 (α r).2 : ℝ) : ℂ)) *
                  (ω.val (fun r => matBasis (α r))).val x := by
              funext t; exact hM_expand _
            rw [hfun]
            have hd_each : ∀ α : Fin q → Bidx,
                HasDerivAt (fun t => (∏ r : Fin q, (((γm t * u r * (γm t)⁻¹) (α r).1 (α r).2 : ℝ) : ℂ)) *
                    (ω.val (fun r => matBasis (α r))).val x)
                  ((∑ j : Fin q,
                    (∏ r ∈ Finset.univ.erase j, ((u r (α r).1 (α r).2 : ℝ) : ℂ)) *
                    (((lieBracketLM n X (u j)) (α j).1 (α j).2 : ℝ) : ℂ)) *
                    (ω.val (fun r => matBasis (α r))).val x) 0 := by
              intro α
              have hpr := HasDerivAt.finsetProd (u := Finset.univ)
                (f := fun r t => (((γm t * u r * (γm t)⁻¹) (α r).1 (α r).2 : ℝ) : ℂ))
                (f' := fun r => (((lieBracketLM n X (u r)) (α r).1 (α r).2 : ℝ) : ℂ))
                (x := (0 : ℝ))
                fun r _ => (hconj_deriv r (α r).1 (α r).2).ofReal_comp
              have hγm0 : γm 0 = 1 := by simp [γm, hP0, hM0]
              simpa [hγm0] using hpr.mul_const ((ω.val (fun r => matBasis (α r))).val x)
            have htot := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin q → Bidx))) fun α _ => hd_each α
            refine htot.congr_deriv ?_
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hM_expand]
            refine Finset.sum_congr rfl fun α _ => ?_
            congr 1
            rw [← Finset.prod_erase_mul Finset.univ
              (fun r => ((Function.update u j (lieBracketLM n X (u j)) r (α r).1 (α r).2 : ℝ) : ℂ))
              (Finset.mem_univ j)]
            congr 1
            · refine Finset.prod_congr rfl fun r hr => ?_
              rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
            · simp [Function.update_self]
          have hev : (fun t => (ω.val (fun r => γm t * u r * (γm t)⁻¹)).val x) =ᶠ[nhds (0 : ℝ)]
              fun t => (ω.val u).val (x * γm t) := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
            have ht' : |t| < ε := by simpa [Real.dist_eq] using ht
            rcases hγ_orth t ht' with ⟨hdet_pos, hgtg, hpos⟩
            let gt : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (γm t) hdet_pos.ne'
            have hgt_mem : gt ∈ K := hK ⟨hdet_pos, 1 + a * t, hpos, hgtg⟩
            have hgt_inv : (gt⁻¹).val = (γm t)⁻¹ := by
              have h1 : gt.val * (gt⁻¹).val = 1 := by exact_mod_cast Units.mul_inv gt
              exact (Matrix.inv_eq_right_inv h1).symm
            have heq_t := ω.property.2 ⟨gt, hgt_mem⟩ u
            have harg : (fun r => adAction gt (u r)) = fun r => γm t * u r * (γm t)⁻¹ := by
              ext r i j; simp [adAction, gt, hgt_inv]
            rw [harg] at heq_t
            exact congrFun heq_t x
          exact (hL_deriv.congr_of_eventuallyEq hev.symm).unique hR_deriv |>.symm
      refine ⟨fun v i hi => ?_, fun k v => hK_pair k q ω.val ω.val (ω.property.2 k) v⟩
      have hzero0 : ∀ (w : Fin (q + 1) → glR n), w 0 ∈ kSubalgebra n →
          ceDiffGen (lieBracketLM n) hbr0 act q ω.val w = 0 := by
        intro w hw0
        cases q with
        | zero =>
          change act (w 0) (ω.val Fin.elim0) = 0
          have := hk_inf (w 0) hw0 Fin.elim0
          simpa using this
        | succ m =>
          change (act (w 0) (ω.val (w ∘ Fin.succ)) -
            (∑ j : Fin (m + 1), ω.val (Function.update (w ∘ Fin.succ) j (lieBracketLM n (w 0) ((w ∘ Fin.succ) j))))) -
            ceDiffGen (lieBracketLM n) hbr0 act m (ω.val.curryLeft (w 0)) (w ∘ Fin.succ) = 0
          have h1 := hk_inf (w 0) hw0 (w ∘ Fin.succ)
          have h2 : ω.val.curryLeft (w 0) = 0 := by
            ext u
            change (ω.val (Fin.cons (w 0) u)).val _ = 0
            rw [ω.property.1 (Fin.cons (w 0) u) 0 hw0]; rfl
          rw [h1, sub_self, h2, map_zero, AlternatingMap.zero_apply, sub_zero]
      by_cases hi0 : i = 0
      · subst hi0; exact hzero0 v hi
      · have hsw := (ceDiffGen (lieBracketLM n) hbr0 act q ω.val).map_swap v hi0
        have hz := hzero0 (v ∘ Equiv.swap i 0) (by simpa using hi)
        rw [hz] at hsw; exact neg_eq_zero.mp hsw.symm⟩
  map_add' ω₁ ω₂ := by
    apply Subtype.ext
    exact (ceDiffGen (lieBracketLM n) (fun X => sub_self (X * X)) act q).map_add ω₁.val ω₂.val
  map_smul' c ω := by
    apply Subtype.ext
    exact (ceDiffGen (lieBracketLM n) (fun X => sub_self (X * X)) act q).map_smul c ω.val

/-- Canonical injective linear embedding of relative q-cochains as alternating functions
(Fin q -> gl(2n, R)) -> (gl(2n, R) -> C). -/
noncomputable def cochainToFun {n q : ℕ} {K : Subgroup (GLR n)} {V : Submodule ℂ (glR n → ℂ)} :
    RelCochain n K V q →ₗ[ℂ] ((Fin q → glR n) → (glR n → ℂ)) where
  toFun ω v := (ω.val v).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Relative q-cocycles Z^q(g, K; V) = ker(d^q), viewed in (Fin q -> gl(2n, R)) -> (gl(2n, R) -> C). -/
noncomputable def relCocycle (n : ℕ) (K : Subgroup (GLR n)) (hK : soRpos n ≤ K)
    (V : Submodule ℂ (glR n → ℂ)) (hV_le : V ≤ PrincipalSeries n)
    (act : glR n →ₗ[ℝ] (V →ₗ[ℂ] V))
    (hact : ∀ (X : glR n) (f : V), (act X f).val = lieDeriv X f.val)
    (q : ℕ) : Submodule ℂ ((Fin q → glR n) → (glR n → ℂ)) :=
  (LinearMap.ker (relCeDiff n K hK V hV_le act hact q)).map cochainToFun

/-- Relative q-coboundaries B^q(g, K; V) inside Z^q(g, K; V). -/
noncomputable def relCoboundary (n : ℕ) (K : Subgroup (GLR n)) (hK : soRpos n ≤ K)
    (V : Submodule ℂ (glR n → ℂ)) (hV_le : V ≤ PrincipalSeries n)
    (act : glR n →ₗ[ℝ] (V →ₗ[ℂ] V))
    (hact : ∀ (X : glR n) (f : V), (act X f).val = lieDeriv X f.val) :
    (q : ℕ) → Submodule ℂ (relCocycle n K hK V hV_le act hact q)
  | 0 => ⊥
  | m + 1 =>
    ((LinearMap.range (relCeDiff n K hK V hV_le act hact m)).map cochainToFun).comap
      (relCocycle n K hK V hV_le act hact (m + 1)).subtype

/-- Relative Lie algebra cohomology H^q(g, K; V) = Z^q(g, K; V) / B^q(g, K; V). -/
noncomputable abbrev RelCohomology (n : ℕ) (K : Subgroup (GLR n)) (hK : soRpos n ≤ K)
    (V : Submodule ℂ (glR n → ℂ)) (hV_le : V ≤ PrincipalSeries n)
    (act : glR n →ₗ[ℝ] (V →ₗ[ℂ] V))
    (hact : ∀ (X : glR n) (f : V), (act X f).val = lieDeriv X f.val)
    (q : ℕ) :=
  (relCocycle n K hK V hV_le act hact q) ⧸ (relCoboundary n K hK V hV_le act hact q)

/-- The map on relative Lie algebra cohomology
  phi* : H^q(g, K; Ind_{P_{(2,...,2)}}^G(D_1 ⊗ ... ⊗ D_{2n-1}))
         -> H^q(g, K; Ind_B^G(|·|^{1/2}, ..., |·|^{-(2n-1)/2}))
induced by the inclusion phi : Ind_{P_{(2,...,2)}}^G(...) -> Ind_B^G(...). -/
noncomputable def inducedCohomologyMap (n : ℕ) (K : Subgroup (GLR n)) (hK : soRpos n ≤ K) (q : ℕ) :
    RelCohomology n K hK (ParabolicInd n) (fun _ hf => hf.1) (parabolicLieAct n) (fun _ _ => rfl) q →ₗ[ℂ]
    RelCohomology n K hK (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) q :=
  have hbr0 : ∀ X : glR n, lieBracketLM n X X = 0 := fun X => sub_self (X * X)
  let phiCochain : (r : ℕ) → RelCochain n K (ParabolicInd n) r →ₗ[ℂ] RelCochain n K (PrincipalSeries n) r :=
    fun r =>
      { toFun := fun ω =>
          ⟨(phiMap n).restrictScalars ℝ |>.compAlternatingMap ω.val,
           fun v i hi => by
             change phiMap n (ω.val v) = 0
             rw [ω.property.1 v i hi, map_zero],
           fun k v => ω.property.2 k v⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcomm : ∀ (r : ℕ) (ω : RelCochain n K (ParabolicInd n) r),
      relCeDiff n K hK (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) r (phiCochain r ω) =
        phiCochain (r + 1) (relCeDiff n K hK (ParabolicInd n) (fun _ hf => hf.1) (parabolicLieAct n) (fun _ _ => rfl) r ω) := by
    intro r ω
    have hgen : ∀ (p : ℕ) (η : AlternatingMap ℝ (glR n) (ParabolicInd n) (Fin p)),
        ceDiffGen (lieBracketLM n) hbr0 (principalLieAct n) p
          (((phiMap n).restrictScalars ℝ).compAlternatingMap η) =
        ((phiMap n).restrictScalars ℝ).compAlternatingMap
          (ceDiffGen (lieBracketLM n) hbr0 (parabolicLieAct n) p η) := by
      intro p
      induction p with
      | zero =>
        intro η; ext v x; rfl
      | succ m ih =>
        intro η; ext v x
        have hcur : (((phiMap n).restrictScalars ℝ).compAlternatingMap η).curryLeft (v 0) =
            ((phiMap n).restrictScalars ℝ).compAlternatingMap (η.curryLeft (v 0)) := rfl
        have hih := congrFun (congrArg Subtype.val (congrArg (fun f => f (v ∘ Fin.succ)) (ih (η.curryLeft (v 0))))) x
        change (((principalLieAct n (v 0) (phiMap n (η (v ∘ Fin.succ))) -
          ∑ j : Fin (m + 1), phiMap n (η (Function.update (v ∘ Fin.succ) j (lieBracketLM n (v 0) ((v ∘ Fin.succ) j))))) -
          ceDiffGen (lieBracketLM n) hbr0 (principalLieAct n) m
            ((((phiMap n).restrictScalars ℝ).compAlternatingMap η).curryLeft (v 0)) (v ∘ Fin.succ)).val x) =
          (((parabolicLieAct n (v 0) (η (v ∘ Fin.succ)) -
          ∑ j : Fin (m + 1), η (Function.update (v ∘ Fin.succ) j (lieBracketLM n (v 0) ((v ∘ Fin.succ) j)))) -
          ceDiffGen (lieBracketLM n) hbr0 (parabolicLieAct n) m (η.curryLeft (v 0)) (v ∘ Fin.succ)).val x)
        simp only [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, hcur, hih]
        rfl
    apply Subtype.ext; exact hgen r ω.val
  let phiCocycle :
      relCocycle n K hK (ParabolicInd n) (fun _ hf => hf.1) (parabolicLieAct n) (fun _ _ => rfl) q →ₗ[ℂ]
      relCocycle n K hK (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) q :=
    { toFun := fun z => ⟨z.val, by
        rcases z.property with ⟨ω, hω, hEq⟩
        refine ⟨phiCochain q ω, ?_, hEq⟩
        change relCeDiff n K hK (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) q (phiCochain q ω) = 0
        rw [hcomm q ω]
        have hz : relCeDiff n K hK (ParabolicInd n) (fun _ hf => hf.1) (parabolicLieAct n) (fun _ _ => rfl) q ω = 0 := hω
        rw [hz, map_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  Submodule.mapQ
    (relCoboundary n K hK (ParabolicInd n) (fun _ hf => hf.1) (parabolicLieAct n) (fun _ _ => rfl) q)
    (relCoboundary n K hK (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) q)
    phiCocycle
    (by
      cases q with
      | zero => exact bot_le
      | succ m =>
        rintro z ⟨ω, ⟨η, hη⟩, hEq⟩
        refine ⟨phiCochain (m + 1) ω, ⟨phiCochain m η, ?_⟩, hEq⟩
        rw [hcomm m η]
        exact congrArg (phiCochain (m + 1)) hη)

/-- For every n >= 2 (including n = 2, G = GL(4, R), degree 4), the map phi* induced on relative
Lie algebra cohomology H^{n^2}(g, K; -) by
  phi : Ind_{P_{(2,...,2)}}^G(D_1 ⊗ D_3 ⊗ ... ⊗ D_{2n-1})
        -> Ind_B^G(|·|^{1/2}, |·|^{-1/2}, ..., |·|^{(2n-1)/2}, |·|^{-(2n-1)/2})
is zero, both for K = SO(2n) R_{>0} and for K = O(2n) R_{>0}. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      inducedCohomologyMap n (soRpos n) le_rfl (n ^ 2) = 0 ∧
      inducedCohomologyMap n (oRpos n) (fun _ h => h.2) (n ^ 2) = 0 := by
  sorry

end OMA.S_mo_436220
