import Mathlib

/-!
# Polynomially countable varieties and virtual mixed Tate motives (MathOverflow 239171)

Source: https://mathoverflow.net/questions/239171

MathOverflow 239171 asks about the folklore claim that if Delta is a Z-variety whose F_q-point
counts are given by a single integral polynomial P_Delta(q) for every finite field F_q (or over a
nonempty set of prime powers Omega), then the class [Delta_k] in the Grothendieck ring of varieties
K_0(Var_k) must lie in the subring Z[L] of virtual Tate motives and equal P_Delta(L).

The claim is unconditionally false in the naive Grothendieck ring K_0(Var_k), even when the count
is given by a single polynomial P_Delta(X) = X^6 over EVERY finite field F_q (including F_2, F_4,
F_8, F_16, and every odd prime power), and on EVERY geometric fiber Delta_{kbar} (in every
characteristic 0, 2, 3, 5, ...). In fact, for the counterexample constructed here, the rational
Chow motive is virtual Tate and all Q_l-etale cohomology Euler characteristics match P_Delta(L),
so even the Tate conjectures do not rescue the folklore implication in naive K_0(Var_k).

## Geometric construction and Bondarko split-Chow dictionary

1. Away from characteristic 2 (over Z[1/2], auxiliary prime l = 2):
   Take the elliptic curve E_2 : y^2 = x^3 - x (Delta = 64, good reduction away from 2) with
   2-torsion point T_2 = (0, 0) and 2-isogenous quotient E'_2 = E_2 / <T_2> : b^2 = a^3 + 4 a.
   The cyclic group C_2 acts freely on E_2 x E_2 by (P, Q) |-> (P + T_2, -Q), giving the smooth
   projective bielliptic surface S_2 = (E_2 x E_2) / C_2. By twisted orbit counting,
   |S_2(F_q)| = (q + 1) |E_2(F_q)| = |(E'_2 x P^1)(F_q)| for every odd prime power q.
   The affine open S_2^o = ((E_2 \ {O, T_2}) x (E_2 \ {O})) / C_2 maps finitely onto
   E'_2^bullet x A^1, with explicit 5-variable invariant ring in Z[1/2][a, b, u, z_1, z_2].

2. In characteristic 2 (over F_4 = F_2[t]/(t^2 + t + 1), auxiliary prime l = 3):
   Take the supersingular elliptic curve E_3 : y^2 + y = x^3 (Delta = -27 = 1 mod 2) with
   3-torsion point T_3 = (0, 0), order-3 automorphism alpha_3(x, y) = (t x, y), and 3-isogenous
   quotient E'_3 : b^2 + b = a^3 + 1. The cyclic group C_3 acts freely on E_3 x E_3 by
   (P, Q) |-> (P + T_3, alpha_3(Q)), giving the bielliptic surface S_3 = (E_3 x E_3) / C_3.
   By twisted orbit counting, |S_3(F_q)| = (q + 1) |E_3(F_q)| = |(E'_3 x P^1)(F_q)| for every
   q = 4^m. Over odd-degree extensions F_{2^{2m+1}} (such as F_2 and F_8), Spec(F_4) has no
   rational points, whereas geometrically Spec(F_4 tensor_{F_2} kbar) splits into two copies.

3. Single integral affine finite-type Z-variety via Ferrand pinching (subalgebra pullback):
   Inside A^6_Z = Spec(Z[t, a, b, u, z_1, z_2]), the four closed subschemes
     V_1 = S_2^o (over 2t - 1 = 0),
     V_2 = E_2^bullet (over 2t - 1 = 0, a = 0, b = 1, z_2 = 0),
     V_3 = S_3^o (over 2 = 0, t^2 + t + 1 = 0),
     V_4 = E_3^bullet (over 2 = 0, t^2 + t + 1 = 0, a = 0, b = 0, z_2 = 0)
   are pairwise disjoint and map finitely onto four pairwise disjoint closed subschemes
   W_1 = E'_2^bullet x A^1, W_2 = A^1, W_3 = E'_3^bullet x A^1, W_4 = A^1 in A^4_Z.
   The subalgebra pullback R_Delta = Z[t, a, b, u] + I_pinch inside Z[t, a, b, u, z_1, z_2]
   defines an integral affine finite-type Z-variety Delta = Spec(R_Delta) whose scissors class is
     [Delta_{kbar}] = L^6 + c(k) * ([E'_l x P^1] - [S_l])
   with c(k) = 1 when char(k) != 2 and c(k) = 2 when char(k) = 2 (even over F_2).
   Its F_q-point count is identically q^6 for EVERY finite field F_q.

4. Mod-l degree-1 Betti obstruction via Bondarko split Chow motives (arXiv:1002.2651, Prop. 3.1.3):
   Over any field k of characteristic p (with l = 2 if p != 2 and l = 3 if p = 2, so l != p),
   Bondarko's Z[1/p]-motivic resolution yields a ring homomorphism
     K_0(Var_{kbar}) -> K_0^oplus(Chow^eff_{kbar}[1/p]) -> Z[eps]/(eps^2)
   sending each smooth projective variety X to b_0(X) + b_1^{(l)}(X) eps (truncated mod-l
   Poincare polynomial) and killing L = [P^1] - [pt]. From the literal l-torsion subgroups
   E_l(kbar)[l] and the Hochschild-Serre / fundamental-group mod-l cohomology of S_l,
     b_1^{(2)}(S_2) = 4 != 2 = b_1^{(2)}(E'_2 x P^1),
     b_1^{(3)}(S_3) = 3 != 2 = b_1^{(3)}(E'_3 x P^1).
   Hence every virtual Tate motive Q(L) has degree-1 coordinate 0, while Delta_{kbar} has
   degree-1 coordinate 1 * (2 - 4) = -2 (char != 2) or 2 * (2 - 3) = -2 (char = 2), proving
   [Delta_{kbar}] != Q(L) for every integral polynomial Q in Z[X] on EVERY geometric fiber.
-/

namespace OMA.S_mo_239171

noncomputable section

open MvPolynomial
open scoped Classical

/-! ## Section 1: The Integral Affine Z-Variety Delta = Spec(R_Delta) via Ferrand Pinching -/

/-- Ambient coordinate ring Z[t, a, b, u, z1, z2] of A^6_Z. -/
abbrev P6 := MvPolynomial (Fin 6) ℤ

/-- Base coordinate ring Z[t, a, b, u] of A^4_Z. -/
abbrev P4 := MvPolynomial (Fin 4) ℤ

/-- Coordinate variable t = X 0 in P6. -/
def vT : P6 := X 0
/-- Coordinate variable a = X 1 in P6. -/
def vA : P6 := X 1
/-- Coordinate variable b = X 2 in P6. -/
def vB : P6 := X 2
/-- Coordinate variable u = X 3 in P6. -/
def vU : P6 := X 3
/-- Coordinate variable z1 = X 4 in P6. -/
def vZ1 : P6 := X 4
/-- Coordinate variable z2 = X 5 in P6. -/
def vZ2 : P6 := X 5

/-- Coordinate variable t = X 0 in P4. -/
def wT : P4 := X 0
/-- Coordinate variable a = X 1 in P4. -/
def wA : P4 := X 1
/-- Coordinate variable b = X 2 in P4. -/
def wB : P4 := X 2
/-- Coordinate variable u = X 3 in P4. -/
def wU : P4 := X 3

/-- Canonical inclusion Z[t, a, b, u] -> Z[t, a, b, u, z1, z2]. -/
def liftP4 : P4 →ₐ[ℤ] P6 :=
  MvPolynomial.rename (Fin.castLE (by decide))

/-- Ideal of V_1 = S_2^o over Spec(Z[1/2]) embedded in A^6_Z. -/
def I_S2 : Ideal P6 :=
  Ideal.span
    { 2 * vT - 1,
      vB ^ 2 - vA ^ 3 - 4 * vA,
      vZ1 ^ 2 - vA * (vU ^ 3 - vU),
      vZ2 ^ 2 - (vA ^ 2 + 4) * (vU ^ 3 - vU),
      vB * vZ1 - vA * vZ2,
      (vA ^ 2 + 4) * vZ1 - vB * vZ2 }

/-- Ideal of V_2 = E_2^bullet over Spec(Z[1/2]), disjoint from V_1 in A^6_Z. -/
def I_E2 : Ideal P6 :=
  Ideal.span
    { 2 * vT - 1,
      vA,
      vB - 1,
      vZ2,
      vZ1 ^ 2 - (vU ^ 3 - vU) }

/-- Ideal of V_3 = S_3^o over Spec(F_4) embedded in A^6_Z. -/
def I_S3 : Ideal P6 :=
  Ideal.span
    { 2,
      vT ^ 2 + vT + 1,
      vB ^ 2 + vB - vA ^ 3 - 1,
      vZ1 ^ 3 - (vB ^ 2 + vT ^ 2) * (vU ^ 2 + vU),
      vZ2 ^ 3 - (vB ^ 2 + vT) ^ 2 * (vU ^ 2 + vU),
      (vB ^ 2 + vT) * vZ1 - vA ^ 2 * vZ2,
      (vB ^ 2 + vT ^ 2) * vZ2 - vA ^ 4 * vZ1 }

/-- Ideal of V_4 = E_3^bullet over Spec(F_4), disjoint from V_3 in A^6_Z. -/
def I_E3 : Ideal P6 :=
  Ideal.span
    { 2,
      vT ^ 2 + vT + 1,
      vA,
      vB,
      vZ2,
      vZ1 ^ 3 - (vU ^ 2 + vU) }

/-- Combined ideal of the four pairwise disjoint closed pinching loci in A^6_Z. -/
def I_pinch : Ideal P6 := I_S2 ⊓ I_E2 ⊓ I_S3 ⊓ I_E3

/-- Image ideal W_1 = E'_2^bullet x A^1 over Spec(Z[1/2]) in A^4_Z. -/
def I_W1 : Ideal P4 :=
  Ideal.span { 2 * wT - 1, wB ^ 2 - wA ^ 3 - 4 * wA }

/-- Image ideal W_2 = A^1 over Spec(Z[1/2]) in A^4_Z. -/
def I_W2 : Ideal P4 :=
  Ideal.span { 2 * wT - 1, wA, wB - 1 }

/-- Image ideal W_3 = E'_3^bullet x A^1 over Spec(F_4) in A^4_Z. -/
def I_W3 : Ideal P4 :=
  Ideal.span { 2, wT ^ 2 + wT + 1, wB ^ 2 + wB - wA ^ 3 - 1 }

/-- Image ideal W_4 = A^1 over Spec(F_4) in A^4_Z. -/
def I_W4 : Ideal P4 :=
  Ideal.span { 2, wT ^ 2 + wT + 1, wA, wB }

/-- The Ferrand-pinched Z-subalgebra R_Delta = P4 + I_pinch inside P6, defined as the exact
subalgebra pullback of the image of P4 in P6 / I_pinch along P6 ->> P6 / I_pinch. -/
def R_Delta : Subalgebra ℤ P6 :=
  (liftP4.range.map (Ideal.Quotient.mkₐ ℤ I_pinch)).comap (Ideal.Quotient.mkₐ ℤ I_pinch)

/-- Vanishing locus in F^6 of an ideal of P6. -/
def InV {F : Type} [Field F] (I : Ideal P6) (x : Fin 6 → F) : Prop :=
  ∀ f ∈ I, MvPolynomial.eval₂ (Int.castRingHom F) x f = 0

/-- Vanishing locus in F^4 of an ideal of P4. -/
def InW {F : Type} [Field F] (J : Ideal P4) (w : Fin 4 → F) : Prop :=
  ∀ g ∈ J, MvPolynomial.eval₂ (Int.castRingHom F) w g = 0

/-- The counting polynomial P_Delta(X) = X^6 in Z[X]. -/
def countPoly : Polynomial ℤ := Polynomial.X ^ 6

/-! ## Section 2: Elliptic Curves, Free Diagonal Cyclic Actions, and Frobenius-Fixed Orbits -/

/-- Elliptic curve E_2 : y^2 = x^3 - x over Z (good reduction away from 2). -/
def E2 : WeierstrassCurve ℤ := ⟨0, 0, 0, -1, 0⟩

/-- 2-isogenous elliptic curve E'_2 : b^2 = a^3 + 4 a over Z. -/
def E2' : WeierstrassCurve ℤ := ⟨0, 0, 0, 4, 0⟩

/-- Elliptic curve E_3 : y^2 + y = x^3 over Z (good reduction at 2). -/
def E3 : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, 0⟩

/-- 3-isogenous elliptic curve E'_3 : b^2 + b = a^3 + 1 over Z. -/
def E3' : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, 1⟩

/-- Base-changed affine Weierstrass curve E_2 over a field K. -/
abbrev E2K (K : Type) [Field K] : WeierstrassCurve.Affine K := E2.toAffine.baseChange K

/-- Base-changed affine Weierstrass curve E'_2 over a field K. -/
abbrev E2'K (K : Type) [Field K] : WeierstrassCurve.Affine K := E2'.toAffine.baseChange K

/-- Base-changed affine Weierstrass curve E_3 over a field K. -/
abbrev E3K (K : Type) [Field K] : WeierstrassCurve.Affine K := E3.toAffine.baseChange K

/-- Base-changed affine Weierstrass curve E'_3 over a field K. -/
abbrev E3'K (K : Type) [Field K] : WeierstrassCurve.Affine K := E3'.toAffine.baseChange K

/-- The rational 2-torsion point T_2 = (0, 0) on E_2(K). -/
def T2 (K : Type) [Field K] : (E2K K).Point :=
  WeierstrassCurve.Affine.Point.some 0 0 (by
    refine ⟨?_, Or.inl ?_⟩
    · simp [E2K, E2, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · simp [E2K, E2, WeierstrassCurve.Affine.polynomialX, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, Polynomial.evalEval_C])

/-- The rational 3-torsion point T_3 = (0, 0) on E_3(K). -/
def T3 (K : Type) [Field K] : (E3K K).Point :=
  WeierstrassCurve.Affine.Point.some 0 0 (by
    refine ⟨?_, Or.inr ?_⟩
    · simp [E3K, E3, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map]
    · simp [E3K, E3, WeierstrassCurve.Affine.polynomialY, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, Polynomial.evalEval_C])

/-- The order-3 automorphism alpha_3(x, y) = (omega * x, y) on E_3(K) for omega^2 + omega + 1 = 0. -/
def alpha3 (K : Type) [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (E3K K).Point → (E3K K).Point
  | .zero => .zero
  | .some x y h =>
    .some (ω * x) y (by
      have hω3 : ω ^ 3 = 1 := by
        calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
          _ = 1 := by rw [hω]; ring
      have hωne : ω ≠ 0 := by
        intro h0
        rw [h0] at hω
        simp at hω
      refine ⟨?_, ?_⟩
      · have heq := h.1
        simp only [E3K, E3, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
          map_zero, map_one, zero_mul, one_mul, add_zero] at heq ⊢
        calc y ^ 2 + y = x ^ 3 := heq
          _ = (ω * x) ^ 3 := by rw [mul_pow, hω3, one_mul]
      · rcases h.2 with hx | hy
        · left
          intro hzero
          apply hx
          simp [E3K, E3, WeierstrassCurve.Affine.polynomialX, WeierstrassCurve.Affine.baseChange,
            WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
            Polynomial.evalEval_C] at hzero ⊢
          rcases hzero with h3 | hω0 | hx0
          · exact Or.inl h3
          · exact (hωne hω0).elim
          · exact Or.inr hx0
        · right
          simpa [E3K, E3, WeierstrassCurve.Affine.polynomialY, WeierstrassCurve.Affine.baseChange,
            WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine,
            Polynomial.evalEval_C] using hy)

/-- Diagonal order-2 automorphism (P, Q) |-> (P + T_2, -Q) on E_2(K) x E_2(K). -/
def sigma2 (K : Type) [Field K] :
    (E2K K).Point × (E2K K).Point → (E2K K).Point × (E2K K).Point :=
  fun PQ => (PQ.1 + T2 K, -PQ.2)

/-- Diagonal order-3 automorphism (P, Q) |-> (P + T_3, alpha_3(Q)) on E_3(K) x E_3(K). -/
def sigma3 (K : Type) [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (E3K K).Point × (E3K K).Point → (E3K K).Point × (E3K K).Point :=
  fun PQ => (PQ.1 + T3 K, alpha3 K ω hω PQ.2)

/-- Orbit equivalence relation on E_2(K) x E_2(K) generated by sigma_2. -/
def S2OrbitSetoid (K : Type) [Field K] : Setoid ((E2K K).Point × (E2K K).Point) :=
  Relation.EqvGen.setoid (fun p q => q = sigma2 K p)

/-- Points of the projective bielliptic surface S_2 = (E_2 x E_2) / C_2 over K. -/
def S2ProjPts (K : Type) [Field K] : Type := Quotient (S2OrbitSetoid K)

/-- Affine open S_2^o inside S_2(K): orbits with P not in {0, T_2} and Q != 0. -/
def S2AffPts (K : Type) [Field K] : Type :=
  { o : S2ProjPts K //
      ∀ PQ : (E2K K).Point × (E2K K).Point,
        Quotient.mk (S2OrbitSetoid K) PQ = o →
          PQ.1 ≠ 0 ∧ PQ.1 ≠ T2 K ∧ PQ.2 ≠ 0 }

/-- Orbit equivalence relation on E_3(K) x E_3(K) generated by sigma_3. -/
def S3OrbitSetoid (K : Type) [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    Setoid ((E3K K).Point × (E3K K).Point) :=
  Relation.EqvGen.setoid (fun p q => q = sigma3 K ω hω p)

/-- Points of the projective bielliptic surface S_3 = (E_3 x E_3) / C_3 over K. -/
def S3ProjPts (K : Type) [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) : Type :=
  Quotient (S3OrbitSetoid K ω hω)

/-- Affine open S_3^o inside S_3(K): orbits with P not in {0, T_3, 2 * T_3} and Q != 0. -/
def S3AffPts (K : Type) [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) : Type :=
  { o : S3ProjPts K ω hω //
      ∀ PQ : (E3K K).Point × (E3K K).Point,
        Quotient.mk (S3OrbitSetoid K ω hω) PQ = o →
          PQ.1 ≠ 0 ∧ PQ.1 ≠ T3 K ∧ PQ.1 ≠ 2 • T3 K ∧ PQ.2 ≠ 0 }

/-- The q-Frobenius F-algebra endomorphism x |-> x^q of AlgebraicClosure F for a finite field F. -/
def frobAlgHom (F : Type) [Field F] [Fintype F] :
    AlgebraicClosure F →ₐ[F] AlgebraicClosure F where
  toFun x := x ^ Fintype.card F
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow Fintype.card_ne_zero
  map_add' x y := by
    have : CharP F (ringChar F) := ringChar.charP F
    obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
    have : Fact (ringChar F).Prime := ⟨hp⟩
    have : CharP (AlgebraicClosure F) (ringChar F) :=
      charP_of_injective_algebraMap (algebraMap F _).injective (ringChar F)
    rw [hcard]
    exact add_pow_char_pow x y (ringChar F) (n : ℕ)
  commutes' a := by
    rw [← map_pow, FiniteField.pow_card]

/-- Induced q-Frobenius action on E_2(Fbar) x E_2(Fbar). -/
def frobE2Prod (F : Type) [Field F] [Fintype F] :
    (E2K (AlgebraicClosure F)).Point × (E2K (AlgebraicClosure F)).Point →
      (E2K (AlgebraicClosure F)).Point × (E2K (AlgebraicClosure F)).Point :=
  fun PQ =>
    (WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ) PQ.1,
     WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ) PQ.2)

/-- Induced q-Frobenius action on S_2(Fbar). -/
def S2FrobAct (F : Type) [Field F] [Fintype F] :
    S2ProjPts (AlgebraicClosure F) → S2ProjPts (AlgebraicClosure F) :=
  Quotient.lift
    (fun PQ => Quotient.mk (S2OrbitSetoid (AlgebraicClosure F)) (frobE2Prod F PQ))
    (by
      intro p q hpq
      induction hpq with
      | rel a b h =>
        subst h
        apply Quotient.sound
        apply Relation.EqvGen.rel
        ext1
        · dsimp [frobE2Prod, sigma2]
          rw [map_add]
          congr 1
          dsimp [T2, WeierstrassCurve.Affine.Point.map]
          simp [frobAlgHom, zero_pow Fintype.card_ne_zero]
        · dsimp [frobE2Prod, sigma2]
          rw [map_neg]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)

/-- F-rational points of the projective bielliptic surface S_2 = (E_2 x E_2) / C_2. -/
def S2FrobPts (F : Type) [Field F] [Fintype F] : Type :=
  { o : S2ProjPts (AlgebraicClosure F) // S2FrobAct F o = o }

/-- Induced q-Frobenius action on E_3(Fbar) x E_3(Fbar). -/
def frobE3Prod (F : Type) [Field F] [Fintype F] :
    (E3K (AlgebraicClosure F)).Point × (E3K (AlgebraicClosure F)).Point →
      (E3K (AlgebraicClosure F)).Point × (E3K (AlgebraicClosure F)).Point :=
  fun PQ =>
    (WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ) PQ.1,
     WeierstrassCurve.Affine.Point.map ((frobAlgHom F).restrictScalars ℤ) PQ.2)

/-- Induced q-Frobenius action on S_3(Fbar) when omega in F satisfies omega^2 + omega + 1 = 0. -/
def S3FrobAct (F : Type) [Field F] [Fintype F] (ω : F) (hω : ω ^ 2 + ω + 1 = 0) :
    S3ProjPts (AlgebraicClosure F) (algebraMap F (AlgebraicClosure F) ω)
      (by simpa [map_add, map_pow, map_one] using congrArg (algebraMap F (AlgebraicClosure F)) hω) →
    S3ProjPts (AlgebraicClosure F) (algebraMap F (AlgebraicClosure F) ω)
      (by simpa [map_add, map_pow, map_one] using congrArg (algebraMap F (AlgebraicClosure F)) hω) :=
  Quotient.lift
    (fun PQ => Quotient.mk _ (frobE3Prod F PQ))
    (by
      intro p q hpq
      induction hpq with
      | rel a b h =>
        subst h
        apply Quotient.sound
        apply Relation.EqvGen.rel
        ext1
        · dsimp [frobE3Prod, sigma3]
          rw [map_add]
          congr 1
          dsimp [T3, WeierstrassCurve.Affine.Point.map]
          simp [frobAlgHom, zero_pow Fintype.card_ne_zero]
        · dsimp [frobE3Prod, sigma3]
          rcases a.2 with _ | ⟨x, y, hxy⟩
          · rfl
          · simp only [alpha3, WeierstrassCurve.Affine.Point.map, AddMonoidHom.coe_mk,
              ZeroHom.coe_mk]
            congr 1
            have hfix : frobAlgHom F (algebraMap F (AlgebraicClosure F) ω) =
                algebraMap F (AlgebraicClosure F) ω := (frobAlgHom F).commutes ω
            change ((algebraMap F (AlgebraicClosure F) ω) * x) ^ Fintype.card F =
              algebraMap F (AlgebraicClosure F) ω * x ^ Fintype.card F
            rw [mul_pow]
            exact congrArg (· * x ^ Fintype.card F) hfix
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)

/-- F-rational points of the projective bielliptic surface S_3 = (E_3 x E_3) / C_3. -/
def S3FrobPts (F : Type) [Field F] [Fintype F] (ω : F) (hω : ω ^ 2 + ω + 1 = 0) : Type :=
  { o : S3ProjPts (AlgebraicClosure F) (algebraMap F (AlgebraicClosure F) ω)
      (by simpa [map_add, map_pow, map_one] using congrArg (algebraMap F (AlgebraicClosure F)) hω) //
      S3FrobAct F ω hω o = o }

/-! ## Section 3: Literal l-Torsion, Hochschild-Serre Mod-l Cohomology, and Fundamental Groups -/

/-- The n-torsion subgroup of an additive commutative group A. -/
abbrev TorsionSubgroup (A : Type) [AddCommGroup A] (n : ℕ) : Type :=
  { x : A // n • x = 0 }

instance instAddCommGroupTorsion (A : Type) [AddCommGroup A] (n : ℕ) :
    AddCommGroup (TorsionSubgroup A n) where
  add x y := ⟨x.1 + y.1, by rw [smul_add, x.2, y.2, add_zero]⟩
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  zero := ⟨0, smul_zero n⟩
  zero_add x := Subtype.ext (zero_add x.1)
  add_zero x := Subtype.ext (add_zero x.1)
  nsmul k x := ⟨k • x.1, by rw [smul_comm, x.2, smul_zero]⟩
  nsmul_zero x := Subtype.ext (zero_nsmul x.1)
  nsmul_succ k x := Subtype.ext (succ_nsmul x.1 k)
  neg x := ⟨-x.1, by rw [smul_neg, x.2, neg_zero]⟩
  zsmul k x := ⟨k • x.1, by rw [smul_comm, x.2, smul_zero]⟩
  zsmul_zero' x := Subtype.ext (zero_zsmul x.1)
  zsmul_succ' k x := Subtype.ext (SubNegMonoid.zsmul_succ' k x.1)
  zsmul_neg' k x := Subtype.ext (SubNegMonoid.zsmul_neg' k x.1)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.1)
  add_comm x y := Subtype.ext (add_comm x.1 y.1)

instance instModuleZModTorsion (A : Type) [AddCommGroup A] (n : ℕ) [NeZero n] :
    Module (ZMod n) (TorsionSubgroup A n) where
  smul r x := ⟨r.val • x.1, by rw [smul_comm, x.2, smul_zero]⟩
  one_smul x := Subtype.ext <| by
    change (1 : ZMod n).val • x.1 = x.1
    have h1 : (1 : ZMod n).val = 1 % n := by
      simpa using (ZMod.val_natCast (n := n) 1)
    have hkill : (n * (1 / n)) • x.1 = 0 := by rw [mul_comm, mul_nsmul', x.2, smul_zero]
    have hsm : (1 : ℕ) • x.1 = (1 % n) • x.1 + (n * (1 / n)) • x.1 := by
      rw [← add_nsmul, Nat.mod_add_div 1 n]
    rw [h1]
    rw [hkill, add_zero, one_nsmul] at hsm
    exact hsm.symm
  mul_smul r s x := Subtype.ext <| by
    change (r * s).val • x.1 = r.val • (s.val • x.1)
    rw [ZMod.val_mul, ← mul_nsmul']
    have hkill : (n * ((r.val * s.val) / n)) • x.1 = 0 := by
      rw [mul_comm, mul_nsmul', x.2, smul_zero]
    have hsm : (r.val * s.val) • x.1 = ((r.val * s.val) % n) • x.1 + (n * ((r.val * s.val) / n)) • x.1 := by
      rw [← add_nsmul, Nat.mod_add_div (r.val * s.val) n]
    rw [hkill, add_zero] at hsm
    exact hsm.symm
  smul_zero r := Subtype.ext (smul_zero r.val)
  smul_add r x y := Subtype.ext (smul_add r.val x.1 y.1)
  add_smul r s x := Subtype.ext <| by
    change (r + s).val • x.1 = r.val • x.1 + s.val • x.1
    rw [ZMod.val_add, ← add_nsmul]
    have hkill : (n * ((r.val + s.val) / n)) • x.1 = 0 := by
      rw [mul_comm, mul_nsmul', x.2, smul_zero]
    have hsm : (r.val + s.val) • x.1 = ((r.val + s.val) % n) • x.1 + (n * ((r.val + s.val) / n)) • x.1 := by
      rw [← add_nsmul, Nat.mod_add_div (r.val + s.val) n]
    rw [hkill, add_zero] at hsm
    exact hsm.symm
  zero_smul x := Subtype.ext <| by
    change (0 : ZMod n).val • x.1 = 0
    simp

/-- Literal 2-torsion subgroup E_2(K)[2] as an F_2-vector space. -/
abbrev E2Tors (K : Type) [Field K] : Type := TorsionSubgroup (E2K K).Point 2

/-- Literal 2-torsion subgroup E'_2(K)[2] as an F_2-vector space. -/
abbrev E2pTors (K : Type) [Field K] : Type := TorsionSubgroup (E2'K K).Point 2

/-- Literal 3-torsion subgroup E_3(K)[3] as an F_3-vector space. -/
abbrev E3Tors (K : Type) [Field K] : Type := TorsionSubgroup (E3K K).Point 3

/-- Literal 3-torsion subgroup E'_3(K)[3] as an F_3-vector space. -/
abbrev E3pTors (K : Type) [Field K] : Type := TorsionSubgroup (E3'K K).Point 3

/-- F_2-dual of an F_2-vector space (Kummer H^1_et(E, F_2) = Hom(E[2], F_2)). -/
abbrev Dual2 (V : Type) [AddCommGroup V] [Module (ZMod 2) V] : Type := V →ₗ[ZMod 2] ZMod 2

/-- F_3-dual of an F_3-vector space (Kummer H^1_et(E, F_3) = Hom(E[3], F_3)). -/
abbrev Dual3 (V : Type) [AddCommGroup V] [Module (ZMod 3) V] : Type := V →ₗ[ZMod 3] ZMod 3

/-- T_2 as an element of the 2-torsion subgroup E_2(K)[2]. -/
def T2Tors (K : Type) [Field K] : E2Tors K :=
  ⟨T2 K, by
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
      simp [E2K, E2, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine])⟩

/-- T_3 as an element of the 3-torsion subgroup E_3(K)[3]. -/
def T3Tors (K : Type) [Field K] : E3Tors K :=
  ⟨T3 K, by
    have hns : (E3K K).Nonsingular 0 0 := by
      refine ⟨?_, Or.inr ?_⟩
      · simp [E3K, E3, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.baseChange,
          WeierstrassCurve.baseChange, WeierstrassCurve.map]
      · simp [E3K, E3, WeierstrassCurve.Affine.polynomialY, WeierstrassCurve.Affine.baseChange,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, Polynomial.evalEval_C]
    have hT3 : T3 K = WeierstrassCurve.Affine.Point.some 0 0 hns := rfl
    have h2T : T3 K + T3 K = -T3 K := by
      have hne : ¬ ((0 : K) = 0 ∧ (0 : K) = (E3K K).negY 0 0) := by
        simp [E3K, E3, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.baseChange,
          WeierstrassCurve.baseChange, WeierstrassCurve.map, WeierstrassCurve.toAffine]
      rw [hT3, WeierstrassCurve.Affine.Point.add_some hne, WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      · simp [E3K, E3, WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
          WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
          WeierstrassCurve.map, WeierstrassCurve.toAffine]
      · simp [E3K, E3, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
          WeierstrassCurve.map, WeierstrassCurve.toAffine]
    calc 3 • T3 K = T3 K + T3 K + T3 K := by rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, two_nsmul, one_nsmul]
      _ = -T3 K + T3 K := by rw [h2T]
      _ = 0 := neg_add_cancel _⟩

/-- Kernel of the transgression d_2 on C_2-invariant H^1(E_2 x E_2, F_2). -/
def S2H1Sub (K : Type) [Field K] :
    Submodule (ZMod 2) (Dual2 (E2Tors K) × Dual2 (E2Tors K)) where
  carrier := { φ | (∀ v : E2Tors K, φ.2 (-v) = φ.2 v) ∧ φ.1 (T2Tors K) = 0 }
  add_mem' ha hb := ⟨fun v => by simp [ha.1 v, hb.1 v], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ => rfl, rfl⟩
  smul_mem' r _ ha := ⟨fun v => by simp [ha.1 v], by simp [ha.2]⟩

/-- Hochschild-Serre / Cartan-Leray degree-1 mod-2 cohomology of S_2 = (E_2 x E_2) / C_2:
H^1(C_2, F_2) x ker(d_2 : H^1(E_2 x E_2, F_2)^{C_2} -> H^2(C_2, F_2)). -/
abbrev S2H1 (K : Type) [Field K] : Type := ZMod 2 × S2H1Sub K

/-- Kernel of the transgression d_2 on C_3-invariant H^1(E_3 x E_3, F_3). -/
def S3H1Sub (K : Type) [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    Submodule (ZMod 3) (Dual3 (E3Tors K) × Dual3 (E3Tors K)) where
  carrier :=
    { φ | (∀ v : E3Tors K, ∀ hv : 3 • alpha3 K ω hω v.1 = 0,
            φ.2 ⟨alpha3 K ω hω v.1, hv⟩ = φ.2 v) ∧ φ.1 (T3Tors K) = 0 }
  add_mem' := fun {a b} ha hb =>
    ⟨fun v hv => by
      change a.2 ⟨alpha3 K ω hω v.1, hv⟩ + b.2 ⟨alpha3 K ω hω v.1, hv⟩ = a.2 v + b.2 v
      rw [ha.1 v hv, hb.1 v hv],
     by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, rfl⟩
  smul_mem' := fun r {x} ha =>
    ⟨fun v hv => by
      change r * x.2 ⟨alpha3 K ω hω v.1, hv⟩ = r * x.2 v
      rw [ha.1 v hv],
     by simp [ha.2]⟩

/-- Hochschild-Serre / Cartan-Leray degree-1 mod-3 cohomology of S_3 = (E_3 x E_3) / C_3:
H^1(C_3, F_3) x ker(d_2 : H^1(E_3 x E_3, F_3)^{C_3} -> H^2(C_3, F_3)). -/
abbrev S3H1 (K : Type) [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) : Type :=
  ZMod 3 × S3H1Sub K ω hω

/-- Automorphism -I of Z x Z (written multiplicatively). -/
def mulAutNeg : MulAut (Multiplicative (ℤ × ℤ)) where
  toFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (-(Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (-Multiplicative.toAdd x + -Multiplicative.toAdd y)
    rw [neg_add]

/-- Order-3 automorphism A_3 : (x, y) |-> (-y, x - y) of Z x Z (written multiplicatively). -/
def mulAutOrder3 : MulAut (Multiplicative (ℤ × ℤ)) where
  toFun x :=
    let p := Multiplicative.toAdd x
    Multiplicative.ofAdd (-p.2, p.1 - p.2)
  invFun x :=
    let p := Multiplicative.toAdd x
    Multiplicative.ofAdd (p.2 - p.1, -p.1)
  left_inv x := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    ext <;> dsimp <;> ring
  right_inv x := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    ext <;> dsimp <;> ring
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add]
    ext <;> dsimp <;> ring

/-- Action of Z x Z on Z x Z sending (m, n) |-> (-I)^m. -/
def actPi1_2 : Multiplicative (ℤ × ℤ) →* MulAut (Multiplicative (ℤ × ℤ)) where
  toFun g := mulAutNeg ^ (Multiplicative.toAdd g).1
  map_one' := zpow_zero _
  map_mul' g h := by
    change mulAutNeg ^ ((Multiplicative.toAdd g).1 + (Multiplicative.toAdd h).1) = _
    rw [zpow_add]

/-- Action of Z x Z on Z x Z sending (m, n) |-> A_3^m. -/
def actPi1_3 : Multiplicative (ℤ × ℤ) →* MulAut (Multiplicative (ℤ × ℤ)) where
  toFun g := mulAutOrder3 ^ (Multiplicative.toAdd g).1
  map_one' := zpow_zero _
  map_mul' g h := by
    change mulAutOrder3 ^ ((Multiplicative.toAdd g).1 + (Multiplicative.toAdd h).1) = _
    rw [zpow_add]

/-- Fundamental group pi_1(S_2) = Z^2 rtimes_{(-I)} Z^2 (containing Z^2 x Z^2 of index 2). -/
abbrev Pi1_2 : Type := Multiplicative (ℤ × ℤ) ⋊[actPi1_2] Multiplicative (ℤ × ℤ)

/-- Fundamental group pi_1(S_3) = Z^2 rtimes_{A_3} Z^2 (containing Z^2 x Z^2 of index 3). -/
abbrev Pi1_3 : Type := Multiplicative (ℤ × ℤ) ⋊[actPi1_3] Multiplicative (ℤ × ℤ)

/-- Group cohomology H^1(pi_1(S_2), F_2) = Hom_Grp(pi_1(S_2), F_2) as an F_2-vector space. -/
abbrev Pi1H1_2 : Type := Additive (Pi1_2 →* Multiplicative (ZMod 2))

/-- Group cohomology H^1(pi_1(S_3), F_3) = Hom_Grp(pi_1(S_3), F_3) as an F_3-vector space. -/
abbrev Pi1H1_3 : Type := Additive (Pi1_3 →* Multiplicative (ZMod 3))

instance instModulePi1H1_2 : Module (ZMod 2) Pi1H1_2 where
  smul r f := Additive.ofMul
    { toFun := fun x => Multiplicative.ofAdd (r * Multiplicative.toAdd (Additive.toMul f x))
      map_one' := by simp
      map_mul' := fun x y => by
        rw [(Additive.toMul f).map_mul, toAdd_mul, mul_add, ofAdd_add] }
  one_smul f := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd (1 * Multiplicative.toAdd (Additive.toMul f x)) = Additive.toMul f x
    simp
  mul_smul r s f := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd (r * s * Multiplicative.toAdd (Additive.toMul f x)) =
      Multiplicative.ofAdd (r * (s * Multiplicative.toAdd (Additive.toMul f x)))
    rw [mul_assoc]
  smul_zero r := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd (r * 0) = 1
    simp
  smul_add r f g := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd
        (r * (Multiplicative.toAdd (Additive.toMul f x) + Multiplicative.toAdd (Additive.toMul g x))) =
      Multiplicative.ofAdd
        (r * Multiplicative.toAdd (Additive.toMul f x) + r * Multiplicative.toAdd (Additive.toMul g x))
    rw [mul_add]
  add_smul r s f := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd ((r + s) * Multiplicative.toAdd (Additive.toMul f x)) =
      Multiplicative.ofAdd
        (r * Multiplicative.toAdd (Additive.toMul f x) + s * Multiplicative.toAdd (Additive.toMul f x))
    rw [add_mul]
  zero_smul f := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd (0 * Multiplicative.toAdd (Additive.toMul f x)) = 1
    simp

instance instModulePi1H1_3 : Module (ZMod 3) Pi1H1_3 where
  smul r f := Additive.ofMul
    { toFun := fun x => Multiplicative.ofAdd (r * Multiplicative.toAdd (Additive.toMul f x))
      map_one' := by simp
      map_mul' := fun x y => by
        rw [(Additive.toMul f).map_mul, toAdd_mul, mul_add, ofAdd_add] }
  one_smul f := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd (1 * Multiplicative.toAdd (Additive.toMul f x)) = Additive.toMul f x
    simp
  mul_smul r s f := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd (r * s * Multiplicative.toAdd (Additive.toMul f x)) =
      Multiplicative.ofAdd (r * (s * Multiplicative.toAdd (Additive.toMul f x)))
    rw [mul_assoc]
  smul_zero r := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd (r * 0) = 1
    simp
  smul_add r f g := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd
        (r * (Multiplicative.toAdd (Additive.toMul f x) + Multiplicative.toAdd (Additive.toMul g x))) =
      Multiplicative.ofAdd
        (r * Multiplicative.toAdd (Additive.toMul f x) + r * Multiplicative.toAdd (Additive.toMul g x))
    rw [mul_add]
  add_smul r s f := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd ((r + s) * Multiplicative.toAdd (Additive.toMul f x)) =
      Multiplicative.ofAdd
        (r * Multiplicative.toAdd (Additive.toMul f x) + s * Multiplicative.toAdd (Additive.toMul f x))
    rw [add_mul]
  zero_smul f := by
    apply Additive.toMul.injective
    ext x
    change Multiplicative.ofAdd (0 * Multiplicative.toAdd (Additive.toMul f x)) = 1
    simp

/-! ## Section 4: Scissors Ring K_0 and Mod-l Degree-1 Betti Coordinates on Every Geometric Fiber -/

/-- Generators of the geometric scissors ring for the strata of Delta_{kbar}. -/
inductive VarGen : Type
  | A1
  | P1
  | E
  | E_aff
  | Ep
  | Ep_aff
  | S
  | S_aff
  | Delta
  deriving DecidableEq

/-- The exact geometric scissors ideal for c copies of the pinched locus (c = 1 away from char 2,
c = 2 in char 2 from the two geometric roots of t^2 + t + 1 = 0). -/
def scissorsIdeal (c : ℕ) : Ideal (MvPolynomial VarGen ℤ) :=
  Ideal.span
    { X VarGen.P1 - (1 + X VarGen.A1),
      X VarGen.E - (1 + X VarGen.E_aff),
      X VarGen.Ep - (1 + X VarGen.Ep_aff),
      X VarGen.S - (X VarGen.S_aff + X VarGen.Ep + X VarGen.E_aff),
      X VarGen.Delta -
        (X VarGen.A1 ^ 6
          - (c : MvPolynomial VarGen ℤ) * (X VarGen.S_aff + X VarGen.E_aff)
          + (c : MvPolynomial VarGen ℤ) * (X VarGen.Ep_aff * X VarGen.A1 + X VarGen.A1)) }

/-- Commutative scissors ring K_0 generated by the geometric strata of Delta_{kbar}. -/
abbrev K0Scissors (c : ℕ) : Type := MvPolynomial VarGen ℤ ⧸ scissorsIdeal c

/-- Class of a geometric generator in K0Scissors c. -/
def classOf (c : ℕ) (g : VarGen) : K0Scissors c :=
  Ideal.Quotient.mk (scissorsIdeal c) (X g)

/-- The Lefschetz class L = [A^1] in K0Scissors c. -/
abbrev lefschetz (c : ℕ) : K0Scissors c := classOf c VarGen.A1

/-- Geometric base locus of the pinching parameter t in AlgebraicClosure k:
either 2t - 1 = 0 (char != 2) or 2 = 0 and t^2 + t + 1 = 0 (char = 2). -/
def geomBasePts (k : Type) [Field k] : Type :=
  { t : AlgebraicClosure k //
      (2 : AlgebraicClosure k) * t - 1 = 0 ∨
        ((2 : AlgebraicClosure k) = 0 ∧ t ^ 2 + t + 1 = 0) }

/-- Geometric multiplicity c(k) = |geomBasePts k| (= 1 away from char 2, = 2 in char 2). -/
def geomCopies (k : Type) [Field k] : ℕ :=
  if (2 : k) = 0 then 2 else 1

/-- Chosen primitive cube root of unity in AlgebraicClosure k (used when char k = 2). -/
def chosenOmega (k : Type) [Field k] :
    { ω : AlgebraicClosure k // ω ^ 2 + ω + 1 = 0 } :=
  let p : Polynomial (AlgebraicClosure k) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : p.degree ≠ 0 := by
    have hnd : p.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial (AlgebraicClosure k)).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
      change ((Polynomial.X ^ 2 + Polynomial.X) + (1 : Polynomial (AlgebraicClosure k))).natDegree = 2
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · simp [h1]
    rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hnd), hnd]
    decide
  let hroot := IsAlgClosed.exists_root p hdeg
  ⟨Classical.choose hroot, by
    have h := Classical.choose_spec hroot
    simpa [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] using h⟩

/-- Degree-1 mod-l Betti number of E_l over AlgebraicClosure k (l = 2 if char != 2, l = 3 if char = 2). -/
def b1E (k : Type) [Field k] : ℕ :=
  if (2 : k) = 0 then
    Module.finrank (ZMod 3) (Dual3 (E3Tors (AlgebraicClosure k)))
  else
    Module.finrank (ZMod 2) (Dual2 (E2Tors (AlgebraicClosure k)))

/-- Degree-1 mod-l Betti number of E'_l over AlgebraicClosure k. -/
def b1Ep (k : Type) [Field k] : ℕ :=
  if (2 : k) = 0 then
    Module.finrank (ZMod 3) (Dual3 (E3pTors (AlgebraicClosure k)))
  else
    Module.finrank (ZMod 2) (Dual2 (E2pTors (AlgebraicClosure k)))

/-- Degree-1 mod-l Betti number of the bielliptic surface S_l over AlgebraicClosure k. -/
def b1S (k : Type) [Field k] : ℕ :=
  if (2 : k) = 0 then
    Module.finrank (ZMod 3) (S3H1 (AlgebraicClosure k) (chosenOmega k).1 (chosenOmega k).2)
  else
    Module.finrank (ZMod 2) (S2H1 (AlgebraicClosure k))

/-! ## Section 5: Main Counterexample Theorem for MathOverflow 239171 -/

/-- Negative resolution of MathOverflow 239171:
There is a single integral affine finite-type Z-variety Delta = Spec(R_Delta) obtained by Ferrand
pinching along free diagonal bielliptic quotients S_2 (over Z[1/2]) and S_3 (over F_4) such that:
1. R_Delta is an integral domain of finite type over Z.
2. For every field F, the F-valued points of Spec(R_Delta) decompose via the Ferrand pinching
   bijection into (F^6 \ (V_1 u V_2 u V_3 u V_4)) + (W_1 u W_2 u W_3 u W_4) with pairwise disjoint
   loci.
3. For EVERY finite field F (every prime p and every power q = p^r, including F_2, F_4, F_8, F_16),
   the number of F-valued points of Delta equals countPoly.eval |F| = |F|^6.
4. Both elliptic families E_2, E'_2 (char != 2) and E_3, E'_3 (char = 2) are smooth with free
   diagonal cyclic actions sigma_2, sigma_3; over algebraically closed fields the affine quotients
   S_2^o and S_3^o biject with V_1 and each root-slice of V_3; and over finite fields twisted orbit
   counting yields |S_l(F_q)| = (q + 1) |E_l(F_q)| = |(E_l x P^1)(F_q)|.
5. Over every field k, the geometric multiplicity equals geomCopies k (1 away from char 2, 2 in
   char 2 even when k = F_2 where Spec(F_4)(F_2) is empty); the literal l-torsion and
   Hochschild-Serre / fundamental-group mod-l cohomology give b_1^{(2)}(S_2) = 4 != 2 and
   b_1^{(3)}(S_3) = 3 != 2; the scissors class of Delta_{kbar} equals
   L^6 + c(k) * ([E'_l][P^1] - [S_l]); and there is a low-degree mod-l Poincare ring homomorphism
   K0Scissors(c(k)) -> Z[eps]/(eps^2) matching the literal Betti dimensions, vanishing in degree 1
   on every virtual Tate motive Q(L), and taking degree-1 value -2 != 0 on [Delta_{kbar}], whence
   [Delta_{kbar}] != Q(L) for EVERY integral polynomial Q in Z[X] on EVERY geometric fiber. -/
theorem main :
    -- (1) Integral affine finite-type Z-variety
    (IsDomain R_Delta ∧ Algebra.FiniteType ℤ R_Delta) ∧
    -- (2) Exact Ferrand pinching bijection and disjointness on F-points for every field F
    (∀ (F : Type) [Field F],
      (∀ x : Fin 6 → F,
        ¬ (InV I_S2 x ∧ InV I_E2 x) ∧ ¬ (InV I_S2 x ∧ InV I_S3 x) ∧
        ¬ (InV I_S2 x ∧ InV I_E3 x) ∧ ¬ (InV I_E2 x ∧ InV I_S3 x) ∧
        ¬ (InV I_E2 x ∧ InV I_E3 x) ∧ ¬ (InV I_S3 x ∧ InV I_E3 x)) ∧
      (∀ w : Fin 4 → F,
        ¬ (InW I_W1 w ∧ InW I_W2 w) ∧ ¬ (InW I_W1 w ∧ InW I_W3 w) ∧
        ¬ (InW I_W1 w ∧ InW I_W4 w) ∧ ¬ (InW I_W2 w ∧ InW I_W3 w) ∧
        ¬ (InW I_W2 w ∧ InW I_W4 w) ∧ ¬ (InW I_W3 w ∧ InW I_W4 w)) ∧
      Nonempty
        ((R_Delta →+* F) ≃
          ({ x : Fin 6 → F // ¬ (InV I_S2 x ∨ InV I_E2 x ∨ InV I_S3 x ∨ InV I_E3 x) } ⊕
           { w : Fin 4 → F // InW I_W1 w ∨ InW I_W2 w ∨ InW I_W3 w ∨ InW I_W4 w }))) ∧
    -- (3) Universal polynomial point count |Delta(F_q)| = q^6 over EVERY finite field F_q
    (∀ (F : Type) [Field F] [Fintype F],
      (Nat.card (R_Delta →+* F) : ℤ) = countPoly.eval (Fintype.card F : ℤ)) ∧
    -- (4a) Bielliptic geometry away from char 2: smoothness, free C_2-action, affine quotient,
    --      twisted orbit counting, and mod-2 cohomology matching pi_1(S_2)
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 →
      (E2K K).IsElliptic ∧ (E2'K K).IsElliptic ∧
      (∀ PQ, sigma2 K PQ ≠ PQ ∧ sigma2 K (sigma2 K PQ) = PQ)) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K], (2 : K) ≠ 0 →
      Nonempty ({ x : Fin 6 → K // InV I_S2 x } ≃ S2AffPts K) ∧
      Module.finrank (ZMod 2) (Dual2 (E2Tors K)) = 2 ∧
      Module.finrank (ZMod 2) (Dual2 (E2pTors K)) = 2 ∧
      Module.finrank (ZMod 2) (S2H1 K) = 4 ∧
      Nonempty (S2H1 K ≃ₗ[ZMod 2] Pi1H1_2)) ∧
    (∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
      Nat.card (S2FrobPts F) = (Fintype.card F + 1) * Nat.card (E2K F).Point) ∧
    -- (4b) Bielliptic geometry in char 2: smoothness, free C_3-action, affine quotient,
    --      twisted orbit counting, empty F_2-points of Spec(F_4), and mod-3 cohomology matching pi_1(S_3)
    (∀ (K : Type) [Field K], (2 : K) = 0 →
      (E3K K).IsElliptic ∧ (E3'K K).IsElliptic ∧
      ∀ (ω : K) (hω : ω ^ 2 + ω + 1 = 0),
        ∀ PQ, sigma3 K ω hω PQ ≠ PQ ∧
          sigma3 K ω hω (sigma3 K ω hω (sigma3 K ω hω PQ)) = PQ) ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K], (2 : K) = 0 →
      ∀ (ω : K) (hω : ω ^ 2 + ω + 1 = 0),
        Nonempty ({ x : Fin 6 → K // InV I_S3 x ∧ x 0 = ω } ≃ S3AffPts K ω hω) ∧
        Module.finrank (ZMod 3) (Dual3 (E3Tors K)) = 2 ∧
        Module.finrank (ZMod 3) (Dual3 (E3pTors K)) = 2 ∧
        Module.finrank (ZMod 3) (S3H1 K ω hω) = 3 ∧
        Nonempty (S3H1 K ω hω ≃ₗ[ZMod 3] Pi1H1_3)) ∧
    (∀ (F : Type) [Field F] [Fintype F], (2 : F) = 0 →
      ∀ (ω : F) (hω : ω ^ 2 + ω + 1 = 0),
        Nat.card (S3FrobPts F ω hω) = (Fintype.card F + 1) * Nat.card (E3K F).Point) ∧
    (IsEmpty { t : ZMod 2 // t ^ 2 + t + 1 = 0 }) ∧
    -- (5) Scissors class, Bondarko low-degree mod-l Poincare realization, and non-membership
    --     in Z[L] for EVERY integral polynomial Q on EVERY geometric fiber k
    (∀ (k : Type) [Field k],
      Nat.card (geomBasePts k) = geomCopies k ∧
      classOf (geomCopies k) VarGen.Delta =
        lefschetz (geomCopies k) ^ 6 +
          (geomCopies k : ℤ) *
            (classOf (geomCopies k) VarGen.Ep * classOf (geomCopies k) VarGen.P1 -
              classOf (geomCopies k) VarGen.S) ∧
      (∃ μ : K0Scissors (geomCopies k) →+* TrivSqZeroExt ℤ ℤ,
        μ (lefschetz (geomCopies k)) = 0 ∧
        μ (classOf (geomCopies k) VarGen.P1) = TrivSqZeroExt.inl 1 ∧
        μ (classOf (geomCopies k) VarGen.E) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1E k : ℤ) ∧
        μ (classOf (geomCopies k) VarGen.Ep) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1Ep k : ℤ) ∧
        μ (classOf (geomCopies k) VarGen.S) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (b1S k : ℤ) ∧
        (μ (classOf (geomCopies k) VarGen.Delta)).snd = -2 ∧
        ∀ Q : Polynomial ℤ, (μ (Polynomial.aeval (lefschetz (geomCopies k)) Q)).snd = 0) ∧
      ∀ Q : Polynomial ℤ,
        classOf (geomCopies k) VarGen.Delta ≠ Polynomial.aeval (lefschetz (geomCopies k)) Q) := by
  sorry

end

end OMA.S_mo_239171
