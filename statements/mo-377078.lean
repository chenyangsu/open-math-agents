import Mathlib

/-!
# Traces vs. Determinants in Artin's L-functions

Source: https://mathoverflow.net/questions/377078
Credit: @chenyangsu, @ihor-sokoliuk, @samuelmichelich

Faithful formalization of MathOverflow 377078 (posed by Santiago Arango-Pineros), together with
the analytic comparison raised in the comment by GH from MO and the higher-dimensional meromorphic
continuation and natural boundary phenomenon (Estermann 1928, Moroz 1982).

Given a Galois extension L / K of algebraic number fields with Galois group Gal(L/K) and a
complex representation rho : Gal(L/K) -> GL_m(C) with character chi = tr(rho):
1. For every maximal ideal P in Spec(O_K) (modeled by HeightOneSpectrum (O_K)), there exists a
   Frobenius element at some prime Q of O_L lying over P; when P is unramified in L / K, all
   Frobenius elements above P form a single conjugacy class (L/K; P) in Gal(L/K), so chi(P) and
   the unramified Artin local factor are independent of choices.
2. In dimension m = 1, the trace Euler product M(s, rho) = prod_P (1 - chi(P) / N(P)^s)^(-1)
   agrees with the full Artin L-function L(s, rho) at every unramified prime and coincides
   identically with the incomplete (unramified) Artin L-function L^ur(s, rho).
3. In arbitrary dimension m and for every Galois extension L / K of number fields, the quotient
   M(s, rho) / L(s, rho) continues to a meromorphic, zero-free function F on {Re(s) > 1/2} whose
   meromorphic order at each s_0 with Re(s_0) > 1/2 is exactly
     -#{P in HeightOneSpectrum (O_K) | 1 - chi(P) / N(P)^(s_0) = 0}.
   In particular, F is analytic at s_0 if and only if no unramified prime satisfies
   N(P)^(s_0) = chi(P), correcting the comment asking whether M(s, rho) / L(s, rho) is
   holomorphic and nonzero on all of {Re(s) > 1/2}.
4. For every dimension m >= 2 over K = L = Q (trivial m-dimensional representation, so
   L(s, rho) = zeta(s)^m), the quotient M(s, rho) / L(s, rho) has a simple pole at
   s_0 = log(m) / log(2) >= 1 > 1/2 (and s_0 > 1 for m >= 3); moreover, M(s, rho) extends
   meromorphically to the entire half-plane {Re(s) > 0}, and the imaginary axis {Re(s) = 0} is a
   natural boundary across which no meromorphic continuation exists at any point i * t.
-/

namespace OMA.S_mo_377078

open scoped NumberField
open IsDedekindDomain

/-- A Galois automorphism `σ` in `Gal(L/K)` is a Frobenius element at the prime ideal `Q` of `O_L`
lying over the nonzero prime ideal `P` of `O_K` if `Q` is prime, lies over `P`, is stabilized by
`σ`, and `σ(x) ≡ x^(N(P)) (mod Q)` for all `x ∈ O_L`. -/
def IsFrobeniusAt (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (P : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) (σ : L ≃ₐ[K] L) : Prop :=
  Q.IsPrime ∧ Q.LiesOver P.asIdeal ∧
    Ideal.map (galRestrict (𝓞 K) K L (𝓞 L) σ) Q = Q ∧
    ∀ x : 𝓞 L, galRestrict (𝓞 K) K L (𝓞 L) σ x - x ^ Ideal.absNorm P.asIdeal ∈ Q

/-- Equation (1) of MO 377078: `χ(P) = tr(ρ((L/K; P)))` when `P` is unramified in `L/K`,
and `0` otherwise. -/
noncomputable def chiPrime (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {m : ℕ} (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (P : HeightOneSpectrum (𝓞 K)) : ℂ :=
  open Classical in
  if h : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal ∧
      ∃ Q : Ideal (𝓞 L), ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt K L P Q σ then
    Matrix.trace (ρ h.2.choose_spec.choose).1
  else 0

/-- The local Euler factor `(1 - χ(P) / N(P)^s)^(-1)` in equation (2) of MO 377078. -/
noncomputable def traceLocalFactor (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  (1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹

/-- Equation (2) of MO 377078: the trace Euler product
`M(s, ρ) = ∏_P (1 - χ(P) / N(P)^s)^(-1)` over all maximal ideals `P` of `O_K`. -/
noncomputable def traceEulerProduct (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ) (s : ℂ) : ℂ :=
  ∏' P : HeightOneSpectrum (𝓞 K), traceLocalFactor K L ρ P s

/-- The inertia-invariant subspace `V^(I_Q) ⊆ ℂ^m` for an ideal `Q` of `O_L`. -/
def inertiaFixedSubmodule (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {m : ℕ} (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (Q : Ideal (𝓞 L)) : Submodule ℂ (Fin m → ℂ) where
  carrier := {v | ∀ τ : L ≃ₐ[K] L,
    (∀ x : 𝓞 L, galRestrict (𝓞 K) K L (𝓞 L) τ x - x ∈ Q) →
      Matrix.mulVec (ρ τ).1 v = v}
  add_mem' := fun {a b} ha hb τ hτ => by rw [Matrix.mulVec_add, ha τ hτ, hb τ hτ]
  zero_mem' := fun _ _ => Matrix.mulVec_zero _
  smul_mem' := fun c {a} ha τ hτ => by rw [Matrix.mulVec_smul, ha τ hτ]

/-- The full Artin local Euler factor `det(id - N(P)^(-s) ρ(Frob_Q) |_{V^(I_Q)})^(-1)`
at a nonzero prime ideal `P` of `O_K`. -/
noncomputable def artinLocalFactor (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  open Classical in
  if h : ∃ Q : Ideal (𝓞 L), ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt K L P Q σ then
    let Q := h.choose
    let σ := h.choose_spec.choose
    let hFrob := h.choose_spec.choose_spec
    let V := inertiaFixedSubmodule K L ρ Q
    let T : V →ₗ[ℂ] V := LinearMap.restrict (Matrix.mulVecLin (ρ σ).1) (fun v hv τ hτ => by
      have hτ' : ∀ x : 𝓞 L, galRestrict (𝓞 K) K L (𝓞 L) (σ⁻¹ * τ * σ) x - x ∈ Q := by
        intro x
        have h1 : galRestrict (𝓞 K) K L (𝓞 L) σ
            (galRestrict (𝓞 K) K L (𝓞 L) (σ⁻¹ * τ * σ) x - x) =
            galRestrict (𝓞 K) K L (𝓞 L) τ (galRestrict (𝓞 K) K L (𝓞 L) σ x) -
              galRestrict (𝓞 K) K L (𝓞 L) σ x := by
          simp only [map_sub, map_mul, AlgEquiv.mul_apply, map_inv]
          change ((galRestrict (𝓞 K) K L (𝓞 L) σ)
            ((galRestrict (𝓞 K) K L (𝓞 L) σ).symm
              ((galRestrict (𝓞 K) K L (𝓞 L) τ) ((galRestrict (𝓞 K) K L (𝓞 L) σ) x)))) - _ = _
          rw [AlgEquiv.apply_symm_apply]
        have hmem : galRestrict (𝓞 K) K L (𝓞 L) σ
            (galRestrict (𝓞 K) K L (𝓞 L) (σ⁻¹ * τ * σ) x - x) ∈
            Ideal.map (galRestrict (𝓞 K) K L (𝓞 L) σ) Q := by
          rw [hFrob.2.2.1, h1]
          exact hτ _
        have hcomap : galRestrict (𝓞 K) K L (𝓞 L) (σ⁻¹ * τ * σ) x - x ∈
            Ideal.comap (galRestrict (𝓞 K) K L (𝓞 L) σ)
              (Ideal.map (galRestrict (𝓞 K) K L (𝓞 L) σ) Q) := hmem
        rwa [Ideal.comap_map_of_bijective _ (galRestrict (𝓞 K) K L (𝓞 L) σ).bijective] at hcomap
      have hcomm : τ * σ = σ * (σ⁻¹ * τ * σ) := by group
      change Matrix.mulVec (ρ τ).1 (Matrix.mulVec (ρ σ).1 v) = Matrix.mulVec (ρ σ).1 v
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, hcomm, map_mul, Units.val_mul,
        ← Matrix.mulVec_mulVec, hv (σ⁻¹ * τ * σ) hτ'])
    (LinearMap.det (LinearMap.id - ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ • T))⁻¹
  else 1

/-- The Artin L-function Euler product `L(s, ρ) = ∏_P L_P(s, ρ)`. -/
noncomputable def artinLFunction (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ) (s : ℂ) : ℂ :=
  ∏' P : HeightOneSpectrum (𝓞 K), artinLocalFactor K L ρ P s

/-- The unramified Artin local Euler factor, taking value `1` at ramified primes. -/
noncomputable def artinUnramifiedLocalFactor (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ)
    (P : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  open Classical in
  if h : Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal ∧
      ∃ Q : Ideal (𝓞 L), ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt K L P Q σ then
    (Matrix.det (1 - ((Ideal.absNorm P.asIdeal : ℂ) ^ s)⁻¹ • (ρ h.2.choose_spec.choose).1))⁻¹
  else 1

/-- The incomplete (unramified) Artin L-function `L^ur(s, ρ)`. -/
noncomputable def artinUnramifiedLFunction (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] {m : ℕ}
    (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ) (s : ℂ) : ℂ :=
  ∏' P : HeightOneSpectrum (𝓞 K), artinUnramifiedLocalFactor K L ρ P s

/-- The trivial `m`-dimensional complex representation of `Gal(ℚ/ℚ)`. -/
def trivialRep (m : ℕ) : (ℚ ≃ₐ[ℚ] ℚ) →* Matrix.GeneralLinearGroup (Fin m) ℂ :=
  1

theorem main :
    -- (1) Existence of Frobenius elements and conjugacy class well-definedness at unramified primes
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
        [IsGalois K L] (P : HeightOneSpectrum (𝓞 K)),
      (∃ Q : Ideal (𝓞 L), ∃ σ : L ≃ₐ[K] L, IsFrobeniusAt K L P Q σ) ∧
      (Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal →
        ∀ (Q₁ Q₂ : Ideal (𝓞 L)) (σ₁ σ₂ : L ≃ₐ[K] L),
          IsFrobeniusAt K L P Q₁ σ₁ → IsFrobeniusAt K L P Q₂ σ₂ → IsConj σ₁ σ₂)) ∧
    -- (2) Dimension m = 1: exact coincidence of M(s, rho) with the incomplete Artin L-function
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
        [IsGalois K L] (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin 1) ℂ),
      (∀ (P : HeightOneSpectrum (𝓞 K)) (s : ℂ),
        Algebra.IsUnramifiedIn (𝓞 L) P.asIdeal →
        traceLocalFactor K L ρ P s = artinLocalFactor K L ρ P s) ∧
      (∀ s : ℂ, traceEulerProduct K L ρ s = artinUnramifiedLFunction K L ρ s)) ∧
    -- (3) General dimension m and general Galois extension L / K: meromorphic comparison on
    --     {Re(s) > 1/2} with exact pole-order formula (correcting GH from MO's remark)
    (∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
        [IsGalois K L] (m : ℕ) (ρ : (L ≃ₐ[K] L) →* Matrix.GeneralLinearGroup (Fin m) ℂ),
      ∃ F : ℂ → ℂ,
        MeromorphicOn F {s : ℂ | (1 / 2 : ℝ) < s.re} ∧
        (∀ s : ℂ, (1 / 2 : ℝ) < s.re →
          (∀ P : HeightOneSpectrum (𝓞 K),
            1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s ≠ 0) →
          HasProd (fun P : HeightOneSpectrum (𝓞 K) =>
            traceLocalFactor K L ρ P s / artinLocalFactor K L ρ P s) (F s) ∧
          F s ≠ 0 ∧ AnalyticAt ℂ F s) ∧
        (∀ s : ℂ, 1 < s.re → (m : ℝ) < (2 : ℝ) ^ s.re →
          Multipliable (fun P : HeightOneSpectrum (𝓞 K) => traceLocalFactor K L ρ P s) ∧
          Multipliable (fun P : HeightOneSpectrum (𝓞 K) => artinLocalFactor K L ρ P s) ∧
          artinLFunction K L ρ s ≠ 0 ∧
          traceEulerProduct K L ρ s / artinLFunction K L ρ s = F s) ∧
        (∀ s₀ : ℂ, (1 / 2 : ℝ) < s₀.re →
          let S := {P : HeightOneSpectrum (𝓞 K) |
            1 - chiPrime K L ρ P / (Ideal.absNorm P.asIdeal : ℂ) ^ s₀ = 0}
          S.Finite ∧
          meromorphicOrderAt F s₀ = ((-(Nat.card S : ℤ) : ℤ) : WithTop ℤ))) ∧
    -- (4) Higher dimensions m >= 2 over Q: explicit pole in {Re(s) >= 1} (and {Re(s) > 1} for
    --     m >= 3), meromorphic continuation to {Re(s) > 0}, and natural boundary at {Re(s) = 0}
    (∀ m : ℕ, 2 ≤ m →
      let ρ := trivialRep m
      let s₀ : ℂ := ((Real.log (m : ℝ) / Real.log 2 : ℝ) : ℂ)
      (1 ≤ s₀.re ∧ (3 ≤ m → 1 < s₀.re) ∧
        ∀ F : ℂ → ℂ, MeromorphicOn F {s : ℂ | (1 / 2 : ℝ) < s.re} →
          (∀ s : ℂ, 1 < s.re → (m : ℝ) < (2 : ℝ) ^ s.re →
            F s = traceEulerProduct ℚ ℚ ρ s / artinLFunction ℚ ℚ ρ s) →
          meromorphicOrderAt F s₀ = ((-1 : ℤ) : WithTop ℤ)) ∧
      (∃ M : ℂ → ℂ,
        MeromorphicOn M {s : ℂ | 0 < s.re} ∧
        (∀ s : ℂ, 1 < s.re → (m : ℝ) < (2 : ℝ) ^ s.re →
          M s = traceEulerProduct ℚ ℚ ρ s) ∧
        (∀ t : ℝ, ∀ U : Set ℂ, IsOpen U → (t * Complex.I : ℂ) ∈ U →
          ∀ g : ℂ → ℂ, MeromorphicOn g U →
          ¬ Set.EqOn g M (U ∩ {s : ℂ | 0 < s.re})))) := by
  sorry

end OMA.S_mo_377078
