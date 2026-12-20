import Mathlib

/-!
# Maximum value of newform from Galois representation

Source: https://mathoverflow.net/questions/389978
Credit: @chenyangsu (following @ihor-sokoliuk note #647782)

MathOverflow 389978 asks: one can attach l-adic Galois representations to holomorphic
cuspidal newforms of weight 2 on the upper half-plane; if a newform is L^2-normalized,
can one extract its maximum value from the Galois representation?

We formalize the complete mathematical resolution for holomorphic weight-2 cusp forms
f in S_2(Gamma_0(N)) on the upper half-plane H:

1. Unrestricted absolute value vs. weight-2 invariant maximum:
   - For every nonzero f in S_2(Gamma_0(N)), the raw modulus tau |-> norm (f tau) is
     unbounded on H (via gamma_m = [[1, 0], [m*N, 1]] in Gamma_0(N)).
   - The weight-2 Petersson invariant quantity tau |-> tau.im * norm (f tau) is
     Gamma_0(N)-invariant, bounded on H, and attains its supremum invariantSupNorm f
     at a genuine maximum point tau_0 in H.
   - The Petersson L^2-norm peterssonNorm N f on Gamma_0(N) \ H (integrated against
     Mathlib's GL(2, R)-invariant hyperbolic measure dx dy / y^2 over SL(2, Z) \ Gamma_0(N)
     translates of the fundamental domain) is independent of coset representatives,
     strictly positive for f != 0, and homogeneous of degree 1 under scalar multiplication,
     so every nonzero f admits an L^2-normalized multiple g with peterssonNorm N g = 1.

2. Sharp period-1 Fourier lower bound (from @ihor-sokoliuk note #647782):
   - For every f in S_2(Gamma_0(N)) and every n >= 1,
     norm ((qExpansion 1 f).coeff n) / (2 * pi * exp 1 * n) <= invariantSupNorm f.

3. Strong multiplicity one away from any finite set S of primes coprime to N
   (in particular S = {l} for an l-adic Galois representation with l not dividing N):
   - Any h in S_2(Gamma_0(N)) whose q-expansion coefficients vanish for all n coprime
     to S is identically zero.
   - Any two Hecke-normalized weight-2 eigenforms f_1, f_2 in S_2(Gamma_0(N)) whose
     prime Fourier coefficients agree outside S are equal.

4. Reconstruction and extraction of the L^2-normalized maximum from the attached
   Galois representation rho : Gal(Qbar/Q) -> GL_2(E) with fixed embedding iota : E -> C:
   - At every unramified prime p (where inertia I_p acts trivially), the inertia-fixed
     Frobenius trace frobeniusInertiaTrace rho iota (I p) (frob p) coincides with
     iota (Matrix.trace (rho (frob p))).
   - From all prime traces ap_all, the explicit multiplicative Hecke recurrence
     heckeCoeff N ap_all and q-series heckeQSeries N ap_all reconstruct every Fourier
     coefficient a_n(f), every value f(tau) on H, and the normalized maximum
     normalizedMaxFromAllTraces N ap_all = invariantSupNorm f / peterssonNorm N f.
   - From the Galois representation traces away from any finite set S of primes coprime
     to N (e.g. S = {l} with l not dividing N), heckeCoeff reconstructs a_n(f) and the
     lower bound at all n coprime to S, and extractNormalizedMax N S extracts the exact
     attained L^2-normalized maximum value invariantSupNorm g of every L^2-normalized
     multiple g of f, agreeing with normalizedMaxFromAllTraces N ap_all.
-/

open scoped MatrixGroups

namespace OMA.S_mo_389978

/-- The weight-2 Petersson invariant supremum `sup_{τ ∈ ℍ} τ.im * ‖f τ‖` on the
upper half-plane. -/
noncomputable def invariantSupNorm (f : UpperHalfPlane → ℂ) : ℝ :=
  sSup (Set.range fun τ : UpperHalfPlane => τ.im * ‖f τ‖)

/-- The squared Petersson L^2-norm on `Γ₀(N) \ ℍ`, computed by summing the hyperbolic
integral over the `SL(2, ℤ)` fundamental domain `ModularGroup.fd` across coset
representatives of `SL(2, ℤ) ⧸ Γ₀(N)`. -/
noncomputable def peterssonNormSq (N : ℕ) [NeZero N] (f : UpperHalfPlane → ℂ) : ℝ :=
  letI : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) :=
    Subgroup.fintypeQuotientOfFiniteIndex
  ∑ γ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
    ∫ τ in ModularGroup.fd,
      ‖UpperHalfPlane.petersson 2 f f ((Quotient.out γ)⁻¹ • τ)‖

/-- The Petersson L^2-norm `√(peterssonNormSq N f)` on `Γ₀(N) \ ℍ`. -/
noncomputable def peterssonNorm (N : ℕ) [NeZero N] (f : UpperHalfPlane → ℂ) : ℝ :=
  Real.sqrt (peterssonNormSq N f)

/-- A weight-2 cusp form `f ∈ S₂(Γ₀(N))` is a Hecke-normalized eigenform of level `N`
(trivial nebentypus) if its period-1 `q`-expansion coefficients `a_n` satisfy `a₁ = 1`,
multiplicativity for coprime indices, `a_{p^{k+2}} = a_p a_{p^{k+1}} - p a_{p^k}` for
good primes `p ∤ N`, and `a_{p^{k+1}} = a_p a_{p^k}` for bad primes `p ∣ N`. -/
def IsWeight2HeckeEigenform (N : ℕ) [NeZero N]
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) : Prop :=
  let a : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n
  a 1 = 1 ∧
  (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) ∧
  (∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ k : ℕ,
    a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - (p : ℂ) * a (p ^ k)) ∧
  (∀ p : ℕ, p.Prime → p ∣ N → ∀ k : ℕ,
    a (p ^ (k + 1)) = a p * a (p ^ k))

/-- Prime-power Hecke recurrence reconstructing `a_{p^k}` from level `N`, prime `p`,
and prime trace `t = a_p`. -/
def primePowerHecke (N p : ℕ) (t : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => t
  | k + 2 =>
      if p ∣ N then t * primePowerHecke N p t (k + 1)
      else t * primePowerHecke N p t (k + 1) - (p : ℂ) * primePowerHecke N p t k

/-- Multiplicative reconstruction of all Fourier coefficients `a_n` from level `N`
and prime traces `ap : ℕ → ℂ`. -/
noncomputable def heckeCoeff (N : ℕ) (ap : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, primePowerHecke N p (ap p) (n.factorization p)

/-- The `q`-series `∑_{n ≥ 0} a_n e^{2π i n τ}` on `ℍ` reconstructed from level `N`
and prime traces `ap`. -/
noncomputable def heckeQSeries (N : ℕ) (ap : ℕ → ℂ) (τ : UpperHalfPlane) : ℂ :=
  tsum (fun n : ℕ => heckeCoeff N ap n * Function.Periodic.qParam 1 τ ^ n)

/-- Explicit reconstruction of the L^2-normalized weight-2 invariant maximum directly
from the level `N` and all prime Euler-factor traces `ap : ℕ → ℂ`. -/
noncomputable def normalizedMaxFromAllTraces (N : ℕ) [NeZero N] (ap : ℕ → ℂ) : ℝ :=
  invariantSupNorm (heckeQSeries N ap) / peterssonNorm N (heckeQSeries N ap)

/-- The inertia-fixed subspace `V^I ⊆ E^2` of a 2-dimensional Galois representation
`ρ : Gal(ℚ̄/ℚ) → GL(2, E)` under a subgroup `I ≤ Gal(ℚ̄/ℚ)`. -/
def inertiaFixedSubmodule {E : Type*} [Field E]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) E)
    (I : Subgroup (Field.absoluteGaloisGroup ℚ)) : Submodule E (Fin 2 → E) where
  carrier :=
    {v : Fin 2 → E |
      ∀ σ ∈ I,
        Matrix.mulVec ((ρ σ : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) v =
          v}
  add_mem' := by
    intro u v hu hv σ hσ
    rw [Matrix.mulVec_add, hu σ hσ, hv σ hσ]
  zero_mem' := by
    intro σ _
    exact Matrix.mulVec_zero _
  smul_mem' := by
    intro c v hv σ hσ
    rw [Matrix.mulVec_smul, hv σ hσ]

/-- The embedded trace `ι(tr(ρ(frob) | V^I))` of a Frobenius element acting on the
inertia-fixed subspace `V^I` of a 2-dimensional Galois representation `ρ` (returning `0`
if `ρ(frob)` does not stabilize `V^I`). -/
noncomputable def frobeniusInertiaTrace {E : Type*} [Field E]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) E)
    (ι : E →+* ℂ)
    (I : Subgroup (Field.absoluteGaloisGroup ℚ))
    (frob : Field.absoluteGaloisGroup ℚ) : ℂ :=
  open Classical in
  let A : Matrix (Fin 2) (Fin 2) E := (ρ frob : Matrix.GeneralLinearGroup (Fin 2) E)
  let V := inertiaFixedSubmodule ρ I
  if h : ∀ v ∈ V, Matrix.toLin' A v ∈ V then
    ι (LinearMap.trace E V ((Matrix.toLin' A).restrict h))
  else 0

/-- Extraction of the L^2-normalized weight-2 invariant maximum purely from the level `N`,
a finite set `S` of excluded primes (such as `{ℓ}` for an `ℓ`-adic Galois representation
with `ℓ ∤ N`), and the prime traces `ap : ℕ → ℂ` read only at primes `p ∉ S`. -/
noncomputable def extractNormalizedMax (N : ℕ) [NeZero N] (S : Finset ℕ) (ap : ℕ → ℂ) : ℝ :=
  open Classical in
  if h : ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
      IsWeight2HeckeEigenform N f ∧
      (∀ p : ℕ, p.Prime → p ∉ S → (UpperHalfPlane.qExpansion 1 f).coeff p = ap p) then
    invariantSupNorm (h.choose : UpperHalfPlane → ℂ) /
      peterssonNorm N (h.choose : UpperHalfPlane → ℂ)
  else 0

theorem main :
    ∀ (N : ℕ) [NeZero N],
      -- Part 1: Unbounded raw modulus, Gamma_0(N)-invariant attained maximum, and Petersson L^2-norm
      (∀ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
        (f ≠ 0 → ¬ BddAbove (Set.range fun τ : UpperHalfPlane => ‖f τ‖)) ∧
        (∀ γ ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)),
          ∀ τ : UpperHalfPlane, (γ • τ).im * ‖f (γ • τ)‖ = τ.im * ‖f τ‖) ∧
        BddAbove (Set.range fun τ : UpperHalfPlane => τ.im * ‖f τ‖) ∧
        (∀ τ : UpperHalfPlane, τ.im * ‖f τ‖ ≤ invariantSupNorm (f : UpperHalfPlane → ℂ)) ∧
        (∃ τ₀ : UpperHalfPlane, τ₀.im * ‖f τ₀‖ = invariantSupNorm (f : UpperHalfPlane → ℂ)) ∧
        (∀ s : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) → SL(2, ℤ),
          (∀ γ, (QuotientGroup.mk (s γ) : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) = γ) →
          peterssonNormSq N (f : UpperHalfPlane → ℂ) =
            letI : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) :=
              Subgroup.fintypeQuotientOfFiniteIndex
            ∑ γ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N,
              ∫ τ in ModularGroup.fd,
                ‖UpperHalfPlane.petersson 2 (f : UpperHalfPlane → ℂ) (f : UpperHalfPlane → ℂ)
                  ((s γ)⁻¹ • τ)‖) ∧
        0 ≤ peterssonNormSq N (f : UpperHalfPlane → ℂ) ∧
        (f ≠ 0 →
          0 < peterssonNorm N (f : UpperHalfPlane → ℂ) ∧
          0 < invariantSupNorm (f : UpperHalfPlane → ℂ)) ∧
        (∀ c : ℂ,
          invariantSupNorm (c • (f : UpperHalfPlane → ℂ)) =
            ‖c‖ * invariantSupNorm (f : UpperHalfPlane → ℂ) ∧
          peterssonNorm N (c • (f : UpperHalfPlane → ℂ)) =
            ‖c‖ * peterssonNorm N (f : UpperHalfPlane → ℂ)) ∧
        (f ≠ 0 →
          let g : CuspForm (CongruenceSubgroup.Gamma0 N) 2 :=
            ((peterssonNorm N (f : UpperHalfPlane → ℂ) : ℂ)⁻¹) • f
          peterssonNorm N (g : UpperHalfPlane → ℂ) = 1 ∧
          invariantSupNorm (g : UpperHalfPlane → ℂ) =
            invariantSupNorm (f : UpperHalfPlane → ℂ) /
              peterssonNorm N (f : UpperHalfPlane → ℂ))) ∧
      -- Part 2: Sharp period-1 Fourier lower bound
      (∀ (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (n : ℕ), 1 ≤ n →
        ‖(UpperHalfPlane.qExpansion 1 f).coeff n‖ /
            (2 * Real.pi * Real.exp 1 * (n : ℝ)) ≤
          invariantSupNorm (f : UpperHalfPlane → ℂ)) ∧
      -- Part 3: Strong multiplicity one away from any finite set S of primes coprime to N
      (∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ N) →
        (∀ h : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
          (∀ n : ℕ, (∀ p ∈ S, ¬ p ∣ n) → (UpperHalfPlane.qExpansion 1 h).coeff n = 0) →
          h = 0) ∧
        (∀ f₁ f₂ : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
          IsWeight2HeckeEigenform N f₁ → IsWeight2HeckeEigenform N f₂ →
          (∀ p : ℕ, p.Prime → p ∉ S →
            (UpperHalfPlane.qExpansion 1 f₁).coeff p =
              (UpperHalfPlane.qExpansion 1 f₂).coeff p) →
          f₁ = f₂)) ∧
      -- Part 4: Reconstruction and extraction of the L^2-normalized maximum from the Galois representation
      (∀ (E : Type) [Field E]
        (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) E)
        (ι : E →+* ℂ)
        (I : ℕ → Subgroup (Field.absoluteGaloisGroup ℚ))
        (frob : ℕ → Field.absoluteGaloisGroup ℚ),
        (∀ p : ℕ, (∀ σ ∈ I p, ρ σ = 1) →
          frobeniusInertiaTrace ρ ι (I p) (frob p) =
            ι (Matrix.trace
              ((ρ (frob p) : Matrix.GeneralLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E))) ∧
        (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ ¬ p ∣ N) →
          ∀ (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2),
            IsWeight2HeckeEigenform N f →
            (∀ p : ℕ, p.Prime → p ∉ S →
              frobeniusInertiaTrace ρ ι (I p) (frob p) =
                (UpperHalfPlane.qExpansion 1 f).coeff p) →
            let apAll : ℕ → ℂ := fun p => (UpperHalfPlane.qExpansion 1 f).coeff p
            let apGal : ℕ → ℂ := fun p => frobeniusInertiaTrace ρ ι (I p) (frob p)
            (∀ n : ℕ, heckeCoeff N apAll n = (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
            (∀ τ : UpperHalfPlane, heckeQSeries N apAll τ = f τ) ∧
            normalizedMaxFromAllTraces N apAll =
              invariantSupNorm (f : UpperHalfPlane → ℂ) /
                peterssonNorm N (f : UpperHalfPlane → ℂ) ∧
            (∀ n : ℕ, (∀ p ∈ S, ¬ p ∣ n) →
              heckeCoeff N apGal n = (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
            (∀ n : ℕ, 1 ≤ n → (∀ p ∈ S, ¬ p ∣ n) →
              ‖heckeCoeff N apGal n‖ / (2 * Real.pi * Real.exp 1 * (n : ℝ)) ≤
                invariantSupNorm (f : UpperHalfPlane → ℂ)) ∧
            (∀ g : CuspForm (CongruenceSubgroup.Gamma0 N) 2,
              (∃ c : ℂ, g = c • f) →
              peterssonNorm N (g : UpperHalfPlane → ℂ) = 1 →
              extractNormalizedMax N S apGal = invariantSupNorm (g : UpperHalfPlane → ℂ) ∧
              extractNormalizedMax N S apGal = normalizedMaxFromAllTraces N apAll ∧
              ∃ τ₀ : UpperHalfPlane,
                τ₀.im * ‖g τ₀‖ = extractNormalizedMax N S apGal))) := by
  sorry

end OMA.S_mo_389978
