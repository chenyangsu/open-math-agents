import Mathlib

/-!
# Compact embedding in duals of weighted Sobolev spaces

Source: https://mathoverflow.net/questions/130198
Credit: @chenyangsu (mathematical characterization following @alecdibble)

On R^d (d >= 1) with weight omega(x) = sqrt(1 + |x|) and weighted measure nu = omega(x) dx,
we characterize for all 1 <= p, q <= infty and k : N (with r = p' the Holder conjugate of p)
exactly when the canonical embedding L^p(R^d, omega dx) -> (W^{k,q}(R^d, omega dx))' is compact,
under both standard duality pairings:
1. Weighted pairing <f, u> = integral f u omega dx:
   compact iff q < r and k > d * (1/q - 1/r).
2. Standard distribution pairing <f, u> = integral f u dx:
   compact iff k > d * max(1/q - 1/r, 0) and max(1/r - 1/q, 0) < 1 / (2d + 1).
-/

namespace OMA.S_mo_130198

open MeasureTheory ENNReal
open scoped ContDiff

/-- Euclidean space R^d with its standard Euclidean norm. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The weight function omega(x) = sqrt(1 + ||x||). -/
noncomputable def weight (d : ℕ) (x : Space d) : ℝ :=
  Real.sqrt (1 + ‖x‖)

/-- The weighted Lebesgue measure nu = omega(x) dx on R^d. -/
noncomputable def weightedMeasure (d : ℕ) : Measure (Space d) :=
  volume.withDensity (fun x => ENNReal.ofReal (weight d x))

/-- The Holder conjugate exponent r = p' of p in [1, infty]. -/
noncomputable def holderConj (p : ℝ≥0∞) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - p⁻¹.toReal))⁻¹

/-- Iterated coordinate partial derivative partial_{alpha 0} ... partial_{alpha (m-1)} phi. -/
noncomputable def partialDeriv (d : ℕ) :
    (m : ℕ) → (Fin m → Fin d) → (Space d → ℝ) → (Space d → ℝ)
  | 0, _, φ => φ
  | m + 1, α, φ => fun x =>
      fderiv ℝ (partialDeriv d m (fun j => α j.succ) φ) x (EuclideanSpace.single (α 0) 1)

/-- Finite index type for all derivative tuples of order at most k in R^d. -/
abbrev JetIdx (d k : ℕ) := Σ m : Fin (k + 1), (Fin m.1 → Fin d)

/-- Ambient Banach space of L^q(nu)-valued jets of order at most k on R^d (with sup norm). -/
abbrev WeightedJet (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :=
  WithLp ⊤ (JetIdx d k → Lp ℝ q (weightedMeasure d))

/-- Weak (distributional) derivative compatibility condition for a jet in W^{k,q}(R^d, omega dx). -/
def IsWeakJet (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : WeightedJet d k q) : Prop :=
  ∀ (m : Fin (k + 1)) (α : Fin m.1 → Fin d) (φ : Space d → ℝ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (u.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ x) * partialDeriv d m.1 α φ x =
      (-1 : ℝ) ^ m.1 * ∫ x, (u.ofLp ⟨m, α⟩ x) * φ x

/-- The weighted Sobolev space W^{k,q}(R^d, omega dx) as a normed submodule of WeightedJet. -/
noncomputable def weightedSobolevSubmodule (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Submodule ℝ (WeightedJet d k q) where
  carrier := {u | IsWeakJet d k q u}
  zero_mem' := by
    intro m α φ _ _
    have hle : (volume : Measure (Space d)) ≤ weightedMeasure d := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [weightedMeasure, withDensity_apply _ hs]
      calc volume s = ∫⁻ _ in s, 1 ∂volume := by simp
        _ ≤ ∫⁻ x in s, ENNReal.ofReal (weight d x) ∂volume := by
            refine setLIntegral_mono_ae' hs (Filter.Eventually.of_forall fun x _ => ?_)
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr (by linarith [norm_nonneg x]))
    have h0 : ∀ i : JetIdx d k,
        (((0 : WeightedJet d k q).ofLp i : Lp ℝ q (weightedMeasure d)) : Space d → ℝ) =ᵐ[volume] 0 := by
      intro i
      exact hle.absolutelyContinuous.ae_le (Lp.coeFn_zero ℝ q (weightedMeasure d))
    have hL : (fun x => ((0 : WeightedJet d k q).ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ x) *
        partialDeriv d m.1 α φ x) =ᵐ[volume] 0 := by
      filter_upwards [h0 ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩] with x hx
      simpa using Or.inl hx
    have hR : (fun x => ((0 : WeightedJet d k q).ofLp ⟨m, α⟩ x) * φ x) =ᵐ[volume] 0 := by
      filter_upwards [h0 ⟨m, α⟩] with x hx
      simpa using Or.inl hx
    rw [integral_congr_ae hL, integral_congr_ae hR]
    simp
  add_mem' := by
    intro u v hu hv m α φ hφ_cd hφ_cs
    have hle : (volume : Measure (Space d)) ≤ weightedMeasure d := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [weightedMeasure, withDensity_apply _ hs]
      calc volume s = ∫⁻ _ in s, 1 ∂volume := by simp
        _ ≤ ∫⁻ x in s, ENNReal.ofReal (weight d x) ∂volume := by
            refine setLIntegral_mono_ae' hs (Filter.Eventually.of_forall fun x _ => ?_)
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr (by linarith [norm_nonneg x]))
    have h_int : ∀ (g : Lp ℝ q (weightedMeasure d)) (ψ : Space d → ℝ),
        Continuous ψ → HasCompactSupport ψ → Integrable (fun x => g x * ψ x) volume := by
      intro g ψ hψ_c hψ_cs
      have hg_vol : MemLp (fun x => g x) q volume := (Lp.memLp g).mono_measure hle
      have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
      let s := holderConj q
      have hqs : ENNReal.HolderConjugate q s := by
        refine ⟨?_⟩
        by_cases hq_top : q = ⊤
        · subst hq_top
          simp [s, holderConj]
        · have hq_ge1 : 1 ≤ q.toReal := by
            simpa using ENNReal.toReal_mono hq_top hq1
          have hinv_le1 : q⁻¹.toReal ≤ 1 := by
            rw [ENNReal.toReal_inv]
            exact inv_le_one_of_one_le₀ hq_ge1
          have hinv_nonneg : 0 ≤ q⁻¹.toReal := ENNReal.toReal_nonneg
          have h1 : ENNReal.ofReal (q⁻¹.toReal) = q⁻¹ :=
            ENNReal.ofReal_toReal (by simp [ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq1).ne'])
          simp only [s, holderConj, inv_inv]
          rw [← h1, ENNReal.toReal_ofReal hinv_nonneg,
            ← ENNReal.ofReal_add hinv_nonneg (sub_nonneg.mpr hinv_le1), add_sub_cancel,
            ENNReal.ofReal_one, inv_one]
      have hψ_lp : MemLp ψ s volume := hψ_c.memLp_of_hasCompactSupport hψ_cs
      have hmul : MemLp (fun x => g x * ψ x) 1 volume := hψ_lp.mul' hg_vol
      exact memLp_one_iff_integrable.mp hmul
    have h_cd_cs : ∀ (n : ℕ) (β : Fin n → Fin d) (ψ : Space d → ℝ),
        ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ContDiff ℝ ∞ (partialDeriv d n β ψ) ∧ HasCompactSupport (partialDeriv d n β ψ) := by
      intro n
      induction n with
      | zero => intro β ψ h1 h2; exact ⟨h1, h2⟩
      | succ n ih =>
        intro β ψ h1 h2
        obtain ⟨h1', h2'⟩ := ih (fun j => β j.succ) ψ h1 h2
        refine ⟨?_, ?_⟩
        · exact (h1'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        · refine h2'.fderiv ℝ |>.mono ?_
          intro x hx
          contrapose! hx
          simp only [Function.mem_support, ne_eq, not_not] at hx ⊢
          simp [partialDeriv, hx]
    obtain ⟨hD_cd, hD_cs⟩ := h_cd_cs m.1 α φ hφ_cd hφ_cs
    have hL : (fun x => ((u + v).ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ x) *
        partialDeriv d m.1 α φ x) =ᵐ[volume]
        (fun x => (u.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ x) * partialDeriv d m.1 α φ x +
          (v.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ x) * partialDeriv d m.1 α φ x) := by
      have hae := hle.absolutelyContinuous.ae_le
        (Lp.coeFn_add (u.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩)
          (v.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩))
      filter_upwards [hae] with x hx
      change ((u.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ +
        v.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ : Lp ℝ q (weightedMeasure d)) x) *
        partialDeriv d m.1 α φ x = _
      rw [hx, Pi.add_apply, add_mul]
    have hR : (fun x => ((u + v).ofLp ⟨m, α⟩ x) * φ x) =ᵐ[volume]
        (fun x => (u.ofLp ⟨m, α⟩ x) * φ x + (v.ofLp ⟨m, α⟩ x) * φ x) := by
      have hae := hle.absolutelyContinuous.ae_le (Lp.coeFn_add (u.ofLp ⟨m, α⟩) (v.ofLp ⟨m, α⟩))
      filter_upwards [hae] with x hx
      change ((u.ofLp ⟨m, α⟩ + v.ofLp ⟨m, α⟩ : Lp ℝ q (weightedMeasure d)) x) * φ x = _
      rw [hx, Pi.add_apply, add_mul]
    rw [integral_congr_ae hL, integral_congr_ae hR,
      integral_add (h_int _ _ hD_cd.continuous hD_cs) (h_int _ _ hD_cd.continuous hD_cs),
      integral_add (h_int _ _ hφ_cd.continuous hφ_cs) (h_int _ _ hφ_cd.continuous hφ_cs),
      hu m α φ hφ_cd hφ_cs, hv m α φ hφ_cd hφ_cs]
    ring
  smul_mem' := by
    intro c u hu m α φ hφ_cd hφ_cs
    have hle : (volume : Measure (Space d)) ≤ weightedMeasure d := by
      refine Measure.le_iff.mpr fun s hs => ?_
      rw [weightedMeasure, withDensity_apply _ hs]
      calc volume s = ∫⁻ _ in s, 1 ∂volume := by simp
        _ ≤ ∫⁻ x in s, ENNReal.ofReal (weight d x) ∂volume := by
            refine setLIntegral_mono_ae' hs (Filter.Eventually.of_forall fun x _ => ?_)
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr (by linarith [norm_nonneg x]))
    have hL : (fun x => ((c • u).ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ x) *
        partialDeriv d m.1 α φ x) =ᵐ[volume]
        (fun x => c * ((u.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ x) *
          partialDeriv d m.1 α φ x)) := by
      have hae := hle.absolutelyContinuous.ae_le
        (Lp.coeFn_smul c (u.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩))
      filter_upwards [hae] with x hx
      change ((c • u.ofLp ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩ :
        Lp ℝ q (weightedMeasure d)) x) * partialDeriv d m.1 α φ x = _
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hR : (fun x => ((c • u).ofLp ⟨m, α⟩ x) * φ x) =ᵐ[volume]
        (fun x => c * ((u.ofLp ⟨m, α⟩ x) * φ x)) := by
      have hae := hle.absolutelyContinuous.ae_le (Lp.coeFn_smul c (u.ofLp ⟨m, α⟩))
      filter_upwards [hae] with x hx
      change ((c • u.ofLp ⟨m, α⟩ : Lp ℝ q (weightedMeasure d)) x) * φ x = _
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_congr_ae hL, integral_congr_ae hR, integral_const_mul, integral_const_mul,
      hu m α φ hφ_cd hφ_cs]
    ring

/-- The weighted Sobolev space W^{k,q}(R^d, omega dx) equipped with its Banach space structure. -/
def WeightedSobolev (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] : Type :=
  weightedSobolevSubmodule d k q

noncomputable instance (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    NormedAddCommGroup (WeightedSobolev d k q) :=
  inferInstanceAs (NormedAddCommGroup (weightedSobolevSubmodule d k q))

noncomputable instance (d k : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    NormedSpace ℝ (WeightedSobolev d k q) :=
  inferInstanceAs (NormedSpace ℝ (weightedSobolevSubmodule d k q))

/-- The weak partial derivative component D^alpha u in L^q(nu). -/
noncomputable def sobolevDeriv {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : WeightedSobolev d k q) (m : Fin (k + 1)) (α : Fin m.1 → Fin d) :
    Lp ℝ q (weightedMeasure d) :=
  u.1.ofLp ⟨m, α⟩

/-- The underlying L^q(nu) function of an element of W^{k,q}(R^d, omega dx). -/
noncomputable def sobolevVal {d k : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (u : WeightedSobolev d k q) : Lp ℝ q (weightedMeasure d) :=
  sobolevDeriv u ⟨0, Nat.zero_lt_succ k⟩ Fin.elim0

/-- Compactness of the canonical embedding L^p(R^d, omega dx) -> (W^{k,q}(R^d, omega dx))'
under the weighted pairing <f, u> = integral f u omega dx. -/
def IsCompactWeightedEmbedding (d k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Prop :=
  ∃ J : Lp ℝ p (weightedMeasure d) →L[ℝ] StrongDual ℝ (WeightedSobolev d k q),
    Function.Injective J ∧ IsCompactOperator J ∧
    ∀ (f : Lp ℝ p (weightedMeasure d)) (u : WeightedSobolev d k q),
      Integrable (fun x => f x * sobolevVal u x) (weightedMeasure d) ∧
      J f u = ∫ x, f x * sobolevVal u x ∂(weightedMeasure d)

/-- Compactness of the canonical embedding L^p(R^d, omega dx) -> (W^{k,q}(R^d, omega dx))'
under the standard distribution pairing <f, u> = integral f u dx. -/
def IsCompactDistEmbedding (d k : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] : Prop :=
  ∃ J : Lp ℝ p (weightedMeasure d) →L[ℝ] StrongDual ℝ (WeightedSobolev d k q),
    Function.Injective J ∧ IsCompactOperator J ∧
    ∀ (f : Lp ℝ p (weightedMeasure d)) (u : WeightedSobolev d k q),
      Integrable (fun x => f x * sobolevVal u x) volume ∧
      J f u = ∫ x, f x * sobolevVal u x

/-- Main theorem (MO 130198): Exact necessary and sufficient conditions on k, q (for given p, d)
for the compactness of the embedding L^p(R^d, omega dx) -> (W^{k,q}(R^d, omega dx))'
with omega(x) = sqrt(1 + ||x||), under both the weighted pairing and the distribution pairing. -/
theorem main :
    ∀ (d k : ℕ), 1 ≤ d →
    ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
      let r := holderConj p
      (IsCompactWeightedEmbedding d k p q ↔
        q < r ∧ (d : ℝ) * (q⁻¹.toReal - r⁻¹.toReal) < (k : ℝ)) ∧
      (IsCompactDistEmbedding d k p q ↔
        (d : ℝ) * max (q⁻¹.toReal - r⁻¹.toReal) 0 < (k : ℝ) ∧
        max (r⁻¹.toReal - q⁻¹.toReal) 0 < 1 / (2 * (d : ℝ) + 1)) := by
  sorry

end OMA.S_mo_130198
