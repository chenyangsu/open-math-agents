import Mathlib

namespace OMA.S_mo_72835

open scoped PowerSeries Classical

/-- Recursive coefficients of the formal power series w(z) in R[[z]] satisfying the Weierstrass
equation w = z^3 + a_1 z w + a_2 z^2 w + a_3 w^2 + a_4 z w^2 + a_6 w^3 (Silverman IV.1). -/
noncomputable def formalWCoeff {R : Type*} [CommRing R] (W : WeierstrassCurve R) : ℕ → R :=
  fun n => Nat.strongRecOn (motive := fun _ => R) n fun k rec =>
    match k with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 1
    | m + 4 =>
      let w : ℕ → R := fun i => if hi : i < m + 4 then rec i hi else 0
      W.a₁ * w (m + 3) + W.a₂ * w (m + 2)
        + W.a₃ * ∑ i ∈ Finset.range (m + 5), w i * w (m + 4 - i)
        + W.a₄ * ∑ i ∈ Finset.range (m + 4), w i * w (m + 3 - i)
        + W.a₆ * ∑ i ∈ Finset.range (m + 5),
            ∑ j ∈ Finset.range (m + 5 - i), w i * w j * w (m + 4 - i - j)

/-- The formal power series w(z) = z^3 + a_1 z^4 + ... associated to a Weierstrass curve W. -/
noncomputable def formalW {R : Type*} [CommRing R] (W : WeierstrassCurve R) : PowerSeries R :=
  PowerSeries.mk (formalWCoeff W)

/-- The denominator 1 - a_1 z - a_2 z^2 - 2 a_3 w - 2 a_4 z w - 3 a_6 w^2 of the invariant
differential omega(z) = (1 + c_1 z + c_2 z^2 + ...) dz of a Weierstrass curve W. -/
noncomputable def invariantDiffDenom {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    PowerSeries R :=
  1 - PowerSeries.C W.a₁ * PowerSeries.X
    - PowerSeries.C W.a₂ * PowerSeries.X ^ 2
    - PowerSeries.C (2 * W.a₃) * formalW W
    - PowerSeries.C (2 * W.a₄) * PowerSeries.X * formalW W
    - PowerSeries.C (3 * W.a₆) * (formalW W) ^ 2

/-- The invariant differential power series omega(z) / dz = sum_{n >= 0} c_n z^n of W. -/
noncomputable def invariantDiffSeries {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    PowerSeries R :=
  PowerSeries.invOfUnit (invariantDiffDenom W) 1

/-- The formal logarithm log_{E_hat}(T) = sum_{n >= 1} (c_{n-1} / n) T^n of the formal group of W
over a field K of characteristic zero. -/
noncomputable def formalLog {K : Type*} [Field K] (W : WeierstrassCurve K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => 0
    | k + 1 => PowerSeries.coeff k (invariantDiffSeries W) / ((k + 1 : ℕ) : K)

/-- Recursive coefficients of the formal exponential exp_{E_hat}(T), the compositional inverse
of formalLog W. -/
noncomputable def formalExpCoeff {K : Type*} [Field K] (W : WeierstrassCurve K) : ℕ → K :=
  fun n => Nat.strongRecOn (motive := fun _ => K) n fun k rec =>
    match k with
    | 0 => 0
    | 1 => 1
    | m + 2 =>
      let g : ℕ → K := fun i => if hi : i < m + 2 then rec i hi else 0
      let P : Polynomial K := ∑ i ∈ Finset.range (m + 2), Polynomial.monomial i (g i);
      -(∑ j ∈ Finset.Icc 2 (m + 2),
        PowerSeries.coeff j (formalLog W) * Polynomial.coeff (P ^ j) (m + 2))

/-- The formal exponential exp_{E_hat}(T) of the formal group of W. -/
noncomputable def formalExp {K : Type*} [Field K] (W : WeierstrassCurve K) : PowerSeries K :=
  PowerSeries.mk (formalExpCoeff W)

/-- The multiplication-by-m formal power series [m](X) = exp(m * log(X)) on the formal group of W. -/
noncomputable def mulSeries {K : Type*} [Field K] (W : WeierstrassCurve K) (m : ℕ) :
    PowerSeries K :=
  (formalExp W).subst (PowerSeries.C (m : K) * formalLog W)

/-- The ramification index e = e(K / Q_p) of a finite extension K of Q_p inside PadicAlgCl p,
defined as the least positive integer e such that every nonzero element x of K has
norm(x)^e equal to an integer power of p. -/
noncomputable def ramificationIndex {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) : ℕ :=
  sInf { e : ℕ | 0 < e ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ ^ e = (p : ℝ) ^ (-n) }

/-- The normalized additive discrete valuation nu_K on K with nu_K(pi) = 1 and nu_K(p) = e. -/
noncomputable def normVal {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : K) : WithTop ℤ :=
  if x = 0 then ⊤
  else
    ((Classical.epsilon fun n : ℤ => ‖x‖ ^ (ramificationIndex K) = (p : ℝ) ^ (-n) : ℤ) : WithTop ℤ)

/-- A Weierstrass model over K is integral over the ring of integers A = {x in K | norm(x) <= 1}
if all five Weierstrass coefficients have norm at most 1. -/
def IsIntegralModel {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)} (W : WeierstrassCurve K) : Prop :=
  ‖W.a₁‖ ≤ 1 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₃‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1

/-- A Weierstrass curve W over K is a good minimal model of W_0 / Q over K if W is isomorphic
over K to the base change of W_0, is integral over the ring of integers of K, and has unit
discriminant norm(W.Δ) = 1. -/
def IsGoodModel {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (W₀ : WeierstrassCurve ℚ) (W : WeierstrassCurve K) : Prop :=
  (∃ C : WeierstrassCurve.VariableChange K, W = C • (W₀.baseChange K)) ∧
    IsIntegralModel W ∧ ‖W.Δ‖ = 1

/-- W_0 / Q has good reduction over K if it admits a good minimal model over K. -/
def HasGoodReductionOver (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (W₀ : WeierstrassCurve ℚ) : Prop :=
  ∃ W : WeierstrassCurve K, IsGoodModel W₀ W

/-- K / Q_p is an extension of minimal degree over which W_0 / Q acquires good reduction. -/
def IsMinimalGoodExtension (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (W₀ : WeierstrassCurve ℚ) : Prop :=
  HasGoodReductionOver p K W₀ ∧
    ∀ (L : IntermediateField ℚ_[p] (PadicAlgCl p)), [FiniteDimensional ℚ_[p] L] →
      HasGoodReductionOver p L W₀ → Module.finrank ℚ_[p] K ≤ Module.finrank ℚ_[p] L

/-- A good model W / K is supersingular with a two-segment Newton polygon for [p](X) and
middle vertex P_1 = (p, e_1) when nu_K(a_p) = e_1 satisfies 0 < e_1 < e p / (p + 1). -/
def IsTwoSegmentModel {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    (W : WeierstrassCurve K) (e₁ : ℕ) : Prop :=
  normVal K (PowerSeries.coeff p (mulSeries W p)) = (e₁ : ℤ) ∧
    0 < e₁ ∧ e₁ * (p + 1) < ramificationIndex K * p

/-- Explicit rational elliptic curve at p = 2: y^2 = x^3 + 159 x + 5618 (j = 32, e = 24, e_1 = 10). -/
def curveP2 : WeierstrassCurve ℚ := ⟨0, 0, 0, 159, 5618⟩

/-- Explicit rational elliptic curve at p = 3: y^2 = x^3 - 67 x - 134/3 (j = 1809, e = 3, e_1 = 2). -/
def curveP3a : WeierstrassCurve ℚ := ⟨0, 0, 0, -67, -134 / 3⟩

/-- Explicit rational elliptic curve at p = 3: y^2 = x^3 + 9 x + 3 (e = 12, e_1 = 6). -/
def curveP3b : WeierstrassCurve ℚ := ⟨0, 0, 0, 9, 3⟩

/-- Complete resolution of MathOverflow 72835 on the formal group multiplication-by-p valuation
parameters (e, e_1) of elliptic curves E / Q with potential good supersingular reduction at p:
(1) exact formal group [p](X) coefficient valuations and A-isomorphism invariance;
(2) exact two-segment Newton polygon criterion e_1 < e p / (p + 1);
(3) complete classification for all primes p >= 5: e in {1, 2, 3, 4, 6}, and in the two-segment
    case (e, e_1) lies in {(3, 1), (3, 2), (4, 2), (6, 2), (6, 4)}, so e_1 in {1, 2, 4} and
    2 | e implies 2 | e_1;
(4) all five pairs {(3, 1), (3, 2), (4, 2), (6, 2), (6, 4)} occur for rational elliptic curves
    at primes p >= 5;
(5) exact j-invariant valuation formulas at p = 2 (12 e_1 = e v_2(j), two segments iff
    0 < v_2(j) < 8) and at p = 3 (6 e_1 = e v_3(j - 1728), two segments iff
    0 < v_3(j - 1728) <= 4);
(6) explicit rational counterexamples refuting both e | 12 and e_1 in {1, 2, 4} at small primes:
    curveP2 at p = 2 has j = 32, minimal degree e = 24 (not dividing 12), and e_1 = 10;
    curveP3a at p = 3 has j = 1809, minimal degree e = 3, and e_1 = 2;
    curveP3b at p = 3 has minimal degree e = 12 and e_1 = 6 (outside {1, 2, 4}). -/
theorem main :
    -- (1) Formal group [p](X) coefficients and A-isomorphism invariance
    (∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
      [FiniteDimensional ℚ_[p] K] (W : WeierstrassCurve K),
      IsIntegralModel W →
      PowerSeries.coeff 1 (mulSeries W p) = (p : K) ∧
      (∀ k, 1 ≤ k → k < p → ‖PowerSeries.coeff k (mulSeries W p)‖ ≤ ‖(p : K)‖) ∧
      (PowerSeries.coeff 2 (mulSeries W 2) = -W.a₁) ∧
      (PowerSeries.coeff 3 (mulSeries W 3) = W.b₂ - 12 * W.a₂) ∧
      (3 ≤ p → ‖PowerSeries.coeff p (mulSeries W p) -
          PowerSeries.coeff (p - 1) (invariantDiffSeries W)‖ ≤ ‖(p : K)‖ ^ 2) ∧
      (∀ (C : WeierstrassCurve.VariableChange K),
        ‖(C.u : K)‖ = 1 → ‖C.r‖ ≤ 1 → ‖C.s‖ ≤ 1 → ‖C.t‖ ≤ 1 →
        ‖PowerSeries.coeff p (mulSeries (C • W) p) -
          ((C.u⁻¹ : K) ^ (p - 1)) * PowerSeries.coeff p (mulSeries W p)‖ ≤ ‖(p : K)‖)) ∧
    -- (2) Newton polygon two-segment slope criterion
    (∀ (p e e₁ : ℕ), Nat.Prime p → 0 < e → 0 < e₁ →
      ((((e₁ : ℚ) - (e : ℚ)) / ((p : ℚ) - 1) < (0 - (e₁ : ℚ)) / (((p : ℚ) ^ 2) - (p : ℚ))) ↔
        e₁ * (p + 1) < e * p) ∧
      (e₁ * (p + 1) < e * p → 1 ≤ e₁ ∧ e₁ < e ∧ 2 ≤ e)) ∧
    -- (3) Complete classification for all primes p >= 5
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ∀ (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
        (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K],
        IsMinimalGoodExtension p K W₀ →
        let e := ramificationIndex K
        (e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 6) ∧
        (∀ (W : WeierstrassCurve K) (e₁ : ℕ),
          IsGoodModel W₀ W → IsTwoSegmentModel K W e₁ →
          ((e = 3 ∧ e₁ = 1 ∧ p % 3 = 2) ∨
           (e = 3 ∧ e₁ = 2 ∧ p % 3 = 2) ∨
           (e = 4 ∧ e₁ = 2 ∧ p % 4 = 3) ∨
           (e = 6 ∧ e₁ = 2 ∧ p % 3 = 2) ∨
           (e = 6 ∧ e₁ = 4 ∧ p % 3 = 2)) ∧
          (e₁ = 1 ∨ e₁ = 2 ∨ e₁ = 4) ∧
          (2 ∣ e → 2 ∣ e₁))) ∧
    -- (4) All five pairs {(3, 1), (3, 2), (4, 2), (6, 2), (6, 4)} occur for p >= 5
    (∀ pair ∈ ({(3, 1), (3, 2), (4, 2), (6, 2), (6, 4)} : Finset (ℕ × ℕ)),
      ∃ (p : ℕ) (_ : Fact p.Prime), 5 ≤ p ∧
        ∃ (W₀ : WeierstrassCurve ℚ) (_ : W₀.IsElliptic)
          (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] K)
          (W : WeierstrassCurve K),
          IsMinimalGoodExtension p K W₀ ∧ IsGoodModel W₀ W ∧
          ramificationIndex K = pair.1 ∧ IsTwoSegmentModel K W pair.2) ∧
    -- (5) Exact j-invariant valuation formulas at p = 2 and p = 3
    (∀ (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
      (K : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] K]
      (W : WeierstrassCurve K),
      IsGoodModel W₀ W →
      ((∃ e₁ : ℕ, IsTwoSegmentModel K W e₁) ↔
        (W₀.j ≠ 0 ∧ 0 < padicValRat 2 W₀.j ∧ padicValRat 2 W₀.j < 8)) ∧
      (∀ e₁ : ℕ, IsTwoSegmentModel K W e₁ →
        12 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * padicValRat 2 W₀.j)) ∧
    (∀ (W₀ : WeierstrassCurve ℚ) [W₀.IsElliptic]
      (K : IntermediateField ℚ_[3] (PadicAlgCl 3)) [FiniteDimensional ℚ_[3] K]
      (W : WeierstrassCurve K),
      IsGoodModel W₀ W →
      ((∃ e₁ : ℕ, IsTwoSegmentModel K W e₁) ↔
        (W₀.j ≠ 1728 ∧ 0 < padicValRat 3 (W₀.j - 1728) ∧ padicValRat 3 (W₀.j - 1728) ≤ 4)) ∧
      (∀ e₁ : ℕ, IsTwoSegmentModel K W e₁ →
        6 * (e₁ : ℤ) = (ramificationIndex K : ℤ) * padicValRat 3 (W₀.j - 1728))) ∧
    -- (6) Explicit rational witnesses at p = 2 (e = 24, e_1 = 10) and p = 3 (e = 3, e_1 = 2; e = 12, e_1 = 6)
    (curveP2.IsElliptic ∧ (∀ [curveP2.IsElliptic], curveP2.j = 32) ∧
      (∃ (K : IntermediateField ℚ_[2] (PadicAlgCl 2)) (_ : FiniteDimensional ℚ_[2] K)
        (W : WeierstrassCurve K),
        IsMinimalGoodExtension 2 K curveP2 ∧ IsGoodModel curveP2 W ∧
        ramificationIndex K = 24 ∧ ¬ (ramificationIndex K ∣ 12) ∧
        IsTwoSegmentModel K W 10 ∧ (10 ∉ ({1, 2, 4} : Finset ℕ))) ∧
      (∀ (K : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] K]
        (W : WeierstrassCurve K),
        IsMinimalGoodExtension 2 K curveP2 → IsGoodModel curveP2 W →
        ramificationIndex K = 24 ∧ IsTwoSegmentModel K W 10)) ∧
    (curveP3a.IsElliptic ∧ (∀ [curveP3a.IsElliptic], curveP3a.j = 1809) ∧
      (∃ (K : IntermediateField ℚ_[3] (PadicAlgCl 3)) (_ : FiniteDimensional ℚ_[3] K)
        (W : WeierstrassCurve K),
        IsMinimalGoodExtension 3 K curveP3a ∧ IsGoodModel curveP3a W ∧
        ramificationIndex K = 3 ∧ IsTwoSegmentModel K W 2)) ∧
    (curveP3b.IsElliptic ∧
      (∃ (K : IntermediateField ℚ_[3] (PadicAlgCl 3)) (_ : FiniteDimensional ℚ_[3] K)
        (W : WeierstrassCurve K),
        IsMinimalGoodExtension 3 K curveP3b ∧ IsGoodModel curveP3b W ∧
        ramificationIndex K = 12 ∧ IsTwoSegmentModel K W 6 ∧
        (6 ∉ ({1, 2, 4} : Finset ℕ)))) := by
  sorry

end OMA.S_mo_72835
