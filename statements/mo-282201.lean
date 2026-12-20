import Mathlib

/-!
# Positivity of the ramification divisor

Source: https://mathoverflow.net/questions/282201
Credit: @chenyangsu

MathOverflow 282201 (Joaquin Moraga) asks whether, for a non-normal projective
surface X whose canonical divisor K_X is pseudo-effective and whose diminished
base locus Bs_-(K_X) equals the non-normal locus of X set-theoretically, the
normalization Y -> X must satisfy that Bs_-(K_Y) equals the ramification
divisor set-theoretically.

The answer is negative. On the Hirzebruch surface F_4 with negative section S
(S^2 = -4) and fiber F (F^2 = 0, S.F = 1), let B in |3S + 12F| be the smooth
curve V(t^3 - s^3 (u_0^12 + u_1^12)), which is disjoint from S = V(s). Take X
to be the non-normal double cover of F_4 branched along 3S + B (w^2 = s^3 B)
and Y to be the smooth K3 double cover branched along S + B (y^2 = s B), with
normalization morphism nu : Y -> X given by w = s y.

Then:
1. Both X and Y are integral projective surfaces (every affine chart ring is a
   domain of Krull dimension 2), Y is smooth and normal on all four affine
   charts, and nu : Y -> X is the normalization of X.
2. The non-normal locus of X (points whose local ring is not integrally closed)
   equals the nonempty curve S_X = V(s, w).
3. On Y, the conductor ideal of nu, the annihilator of the relative Kaehler
   differentials Omega^1_{Y/X}, and the preimage nu^{-1}(NonNorm(X)) all cut
   out the same nonempty smooth curve R_Y = V(s, y).
4. From the Jacobian determinants of the transition maps of F_4 and the
   Poincare residue generators of the dualizing sheaves, K_{F_4} = -2S - 6F,
   K_X = pi_X^*(S) (effective and pseudo-effective), K_Y = 0, and
   nu^*(K_X) = K_Y + C_Y where C_Y is the Cartier conductor divisor.
5. For the polarization H = S + 5F, the multiples 3 pi_X^* H and 2 pi_Y^* H
   are basepoint-free and generate all four affine coordinate rings via global
   section ratios (certifying ampleness).
6. Complete classification of all graded global section spaces H^0(X, pi_X^* O(p, q))
   and H^0(Y, pi_Y^* O(p, q)) yields, for every ample class A = a S + b F
   (a > 0, b > 4 a) and every positive rational twist n / m:
   - on X, B(m K_X + n pi_X^* A) = NonNorm(X) when n (b - 4 a) < 4 m and
     empty when n (b - 4 a) >= 4 m (giving the sharp cutoff n / m = 4 for H = S + 5F),
     so Bs_-(K_X) = NonNorm(X);
   - on Y, Bs(m K_Y + n pi_Y^* A) = empty for all m, n > 0, so Bs_-(K_Y) = empty,
     which does not equal the nonempty ramification and conductor locus R_Y.
-/

namespace OMA.S_mo_282201

open MvPolynomial

/-- Polynomial ring in 2 affine variables over C. -/
abbrev P2 := MvPolynomial (Fin 2) ℂ

/-- Polynomial ring in 3 affine variables over C. -/
abbrev P3 := MvPolynomial (Fin 3) ℂ

/-- Cox ring C[u0, u1, s, t] of the Hirzebruch surface F_4, with variables
0 = u0, 1 = u1, 2 = s, 3 = t. -/
abbrev CoxRing := MvPolynomial (Fin 4) ℂ

/-- Pic(F_4) = Z x Z bidegree of a Cox monomial u0^i u1^j s^k t^l:
(a, b) corresponds to a S + b F, with deg(u0) = deg(u1) = (0, 1),
deg(s) = (1, 0), deg(t) = (1, 4). -/
def coxMonomialDeg (e : Fin 4 →₀ ℕ) : ℤ × ℤ :=
  ((e 2 : ℤ) + (e 3 : ℤ), (e 0 : ℤ) + (e 1 : ℤ) + 4 * (e 3 : ℤ))

/-- A polynomial in the Cox ring is homogeneous of bidegree (p, q). -/
def IsCoxHomog (p q : ℤ) (F : CoxRing) : Prop :=
  ∀ e ∈ F.support, coxMonomialDeg e = (p, q)

/-- Smooth branch curve B in |3S + 12F| disjoint from S = V(s). -/
noncomputable def B_cox : CoxRing :=
  X 3 ^ 3 - X 2 ^ 3 * (X 0 ^ 12 + X 1 ^ 12)

/-- The four standard toric affine charts of the Hirzebruch surface F_4. -/
inductive Chart where
  | c0t
  | c1t
  | c0s
  | c1s
  deriving DecidableEq

/-- Nonvanishing condition defining each affine chart in Cox coordinates (u0, u1, s, t). -/
def inChartCoords (c : Chart) (u0 u1 s t : ℂ) : Prop :=
  match c with
  | .c0t => u0 ≠ 0 ∧ t ≠ 0
  | .c1t => u1 ≠ 0 ∧ t ≠ 0
  | .c0s => u0 ≠ 0 ∧ s ≠ 0
  | .c1s => u1 ≠ 0 ∧ s ≠ 0

/-- Dehomogenization of the branch curve B on each affine chart of F_4. -/
noncomputable def branchPoly (c : Chart) : P2 :=
  match c with
  | .c0t | .c1t => 1 - X 1 ^ 3 * (1 + X 0 ^ 12)
  | .c0s | .c1s => X 1 ^ 3 - (1 + X 0 ^ 12)

/-- Defining equation of the non-normal double cover X on each affine chart. -/
noncomputable def eqX (c : Chart) : P3 :=
  match c with
  | .c0t | .c1t => X 2 ^ 2 - X 1 ^ 3 * (1 - X 1 ^ 3 * (1 + X 0 ^ 12))
  | .c0s | .c1s => X 2 ^ 2 - (X 1 ^ 3 - (1 + X 0 ^ 12))

/-- Defining equation of the smooth double cover Y on each affine chart. -/
noncomputable def eqY (c : Chart) : P3 :=
  match c with
  | .c0t | .c1t => X 2 ^ 2 - X 1 * (1 - X 1 ^ 3 * (1 + X 0 ^ 12))
  | .c0s | .c1s => X 2 ^ 2 - (X 1 ^ 3 - (1 + X 0 ^ 12))

/-- Affine coordinate ring of X on chart c. -/
abbrev RingX (c : Chart) := P3 ⧸ Ideal.span ({eqX c} : Set P3)

/-- Affine coordinate ring of Y on chart c. -/
abbrev RingY (c : Chart) := P3 ⧸ Ideal.span ({eqY c} : Set P3)

/-- Pullback homomorphism on the two t != 0 charts sending (x, z, w) |-> (x, z, z y). -/
noncomputable def normPullbackT :
    (P3 ⧸ Ideal.span ({eqX .c0t} : Set P3)) →ₐ[ℂ] (P3 ⧸ Ideal.span ({eqY .c0t} : Set P3)) :=
  Ideal.Quotient.liftₐ (Ideal.span ({eqX .c0t} : Set P3))
    ((Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqY .c0t} : Set P3))).comp
      (aeval ![X (0 : Fin 3), X 1, X 1 * X 2]))
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      rw [map_mul]
      suffices h0 : (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqY .c0t} : Set P3)))
          (aeval ![X (0 : Fin 3), X 1, X 1 * X 2] (eqX .c0t)) = 0 by
        change _ * _ = 0
        rw [AlgHom.comp_apply, h0, zero_mul]
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨X 1 ^ 2, ?_⟩
      simp only [eqX, eqY, map_sub, map_pow, map_mul, map_add, map_one, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring)

/-- Pullback C-algebra homomorphism nu_c^* : RingX c -> RingY c of the
normalization morphism nu : Y -> X, sending w |-> z y on charts c0t, c1t
and the identity on charts c0s, c1s. -/
noncomputable def normPullback (c : Chart) : RingX c →ₐ[ℂ] RingY c :=
  match c with
  | .c0t => normPullbackT
  | .c1t => normPullbackT
  | .c0s => AlgHom.id ℂ (RingY .c0s)
  | .c1s => AlgHom.id ℂ (RingY .c1s)

/-- Local Cartier generator of the conductor ideal on chart c of Y. -/
noncomputable def condGen (c : Chart) : RingY c :=
  match c with
  | .c0t => Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 1)
  | .c1t => Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 1)
  | .c0s => 1
  | .c1s => 1

/-- Conductor ideal of the normalization RingX c -> RingY c as an ideal of RingY c. -/
def conductorIdeal (c : Chart) : Ideal (RingY c) where
  carrier := { r | ∀ a : RingY c, r * a ∈ Set.range (normPullback c) }
  add_mem' := by
    intro r₁ r₂ h₁ h₂ a
    rcases h₁ a with ⟨x₁, hx₁⟩
    rcases h₂ a with ⟨x₂, hx₂⟩
    exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂, add_mul]⟩
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := by
    intro b r hr a
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hr (b * a)

/-- Annihilator ideal in RingY c of the relative Kaehler differential module
Omega^1_{RingY c / RingX c}. -/
noncomputable def kaehlerAnnihilator (c : Chart) : Ideal (RingY c) :=
  letI : Algebra (RingX c) (RingY c) := (normPullback c).toRingHom.toAlgebra
  Module.annihilator (RingY c) (KaehlerDifferential (RingX c) (RingY c))

/-- Multiplicative inverse of a nonzero complex number via Units.mk0. -/
noncomputable def invNZ (z : ℂ) (hz : z ≠ 0) : ℂ :=
  (Units.mk0 z hz).inv

/-- Admissible Cox coordinates for points of the non-normal double cover X. -/
structure AdmissibleX where
  u0 : ℂ
  u1 : ℂ
  s : ℂ
  t : ℂ
  w : ℂ
  hu : u0 ≠ 0 ∨ u1 ≠ 0
  hst : s ≠ 0 ∨ t ≠ 0
  heq : w ^ 2 = s ^ 3 * (t ^ 3 - s ^ 3 * (u0 ^ 12 + u1 ^ 12))

/-- Admissible Cox coordinates for points of the smooth double cover Y. -/
structure AdmissibleY where
  u0 : ℂ
  u1 : ℂ
  s : ℂ
  t : ℂ
  y : ℂ
  hu : u0 ≠ 0 ∨ u1 ≠ 0
  hst : s ≠ 0 ∨ t ≠ 0
  heq : y ^ 2 = s * (t ^ 3 - s ^ 3 * (u0 ^ 12 + u1 ^ 12))

/-- Equivalence relation on AdmissibleX given by the (C^x)^2 torus action
with weights deg(u0, u1) = (0, 1), deg(s) = (1, 0), deg(t) = (1, 4), deg(w) = (3, 6). -/
def TorusRelX (x₁ x₂ : AdmissibleX) : Prop :=
  ∃ lam mu : ℂˣ,
    x₂.u0 = (mu : ℂ) * x₁.u0 ∧
    x₂.u1 = (mu : ℂ) * x₁.u1 ∧
    x₂.s = (lam : ℂ) * x₁.s ∧
    x₂.t = (lam : ℂ) * (mu : ℂ) ^ 4 * x₁.t ∧
    x₂.w = (lam : ℂ) ^ 3 * (mu : ℂ) ^ 6 * x₁.w

/-- Equivalence relation on AdmissibleY given by the (C^x)^2 torus action
with weight deg(y) = (2, 6). -/
def TorusRelY (y₁ y₂ : AdmissibleY) : Prop :=
  ∃ lam mu : ℂˣ,
    y₂.u0 = (mu : ℂ) * y₁.u0 ∧
    y₂.u1 = (mu : ℂ) * y₁.u1 ∧
    y₂.s = (lam : ℂ) * y₁.s ∧
    y₂.t = (lam : ℂ) * (mu : ℂ) ^ 4 * y₁.t ∧
    y₂.y = (lam : ℂ) ^ 2 * (mu : ℂ) ^ 6 * y₁.y

/-- Setoid of torus orbits on AdmissibleX. -/
def setoidX : Setoid AdmissibleX where
  r := TorusRelX
  iseqv :=
    { refl := fun _ => ⟨1, 1, by simp⟩
      symm := fun {x₁ x₂} ⟨lam, mu, h0, h1, hs, ht, hw⟩ =>
        ⟨lam⁻¹, mu⁻¹,
          by rw [h0]; push_cast; field_simp [mu.ne_zero],
          by rw [h1]; push_cast; field_simp [mu.ne_zero],
          by rw [hs]; push_cast; field_simp [lam.ne_zero],
          by rw [ht]; push_cast; field_simp [lam.ne_zero, mu.ne_zero],
          by rw [hw]; push_cast; field_simp [lam.ne_zero, mu.ne_zero]⟩
      trans := fun {x₁ x₂ x₃} ⟨lam₁, mu₁, h0, h1, hs, ht, hw⟩ ⟨lam₂, mu₂, h0', h1', hs', ht', hw'⟩ =>
        ⟨lam₂ * lam₁, mu₂ * mu₁,
          by rw [h0', h0]; push_cast; ring,
          by rw [h1', h1]; push_cast; ring,
          by rw [hs', hs]; push_cast; ring,
          by rw [ht', ht]; push_cast; ring,
          by rw [hw', hw]; push_cast; ring⟩ }

/-- Setoid of torus orbits on AdmissibleY. -/
def setoidY : Setoid AdmissibleY where
  r := TorusRelY
  iseqv :=
    { refl := fun _ => ⟨1, 1, by simp⟩
      symm := fun {y₁ y₂} ⟨lam, mu, h0, h1, hs, ht, hy⟩ =>
        ⟨lam⁻¹, mu⁻¹,
          by rw [h0]; push_cast; field_simp [mu.ne_zero],
          by rw [h1]; push_cast; field_simp [mu.ne_zero],
          by rw [hs]; push_cast; field_simp [lam.ne_zero],
          by rw [ht]; push_cast; field_simp [lam.ne_zero, mu.ne_zero],
          by rw [hy]; push_cast; field_simp [lam.ne_zero, mu.ne_zero]⟩
      trans := fun {y₁ y₂ y₃} ⟨lam₁, mu₁, h0, h1, hs, ht, hy⟩ ⟨lam₂, mu₂, h0', h1', hs', ht', hy'⟩ =>
        ⟨lam₂ * lam₁, mu₂ * mu₁,
          by rw [h0', h0]; push_cast; ring,
          by rw [h1', h1]; push_cast; ring,
          by rw [hs', hs]; push_cast; ring,
          by rw [ht', ht]; push_cast; ring,
          by rw [hy', hy]; push_cast; ring⟩ }

/-- Projective complex points of the non-normal surface X. -/
def PointX : Type := Quotient setoidX

/-- Projective complex points of the smooth normalization Y. -/
def PointY : Type := Quotient setoidY

/-- Normalization morphism on Cox coordinates: (u0, u1, s, t, y) |-> (u0, u1, s, t, s y). -/
def normCoords (y : AdmissibleY) : AdmissibleX where
  u0 := y.u0
  u1 := y.u1
  s := y.s
  t := y.t
  w := y.s * y.y
  hu := y.hu
  hst := y.hst
  heq := by linear_combination y.s ^ 2 * y.heq

/-- Normalization morphism nu : Y -> X on projective points. -/
def normMap : PointY → PointX :=
  Quotient.map normCoords (by
    intro y₁ y₂ ⟨lam, mu, h0, h1, hs, ht, hy⟩
    exact ⟨lam, mu, h0, h1, hs, ht, by dsimp [normCoords]; rw [hs, hy]; ring⟩)

/-- Membership of a point of X in the affine open chart c. -/
def inChartX (c : Chart) : PointX → Prop :=
  Quotient.lift (fun x => inChartCoords c x.u0 x.u1 x.s x.t) (by
    intro x₁ x₂ ⟨lam, mu, h0, h1, hs, ht, _⟩
    cases c <;> simp [inChartCoords, h0, h1, hs, ht, lam.ne_zero, mu.ne_zero])

/-- Membership of a point of Y in the affine open chart c. -/
def inChartY (c : Chart) : PointY → Prop :=
  Quotient.lift (fun y => inChartCoords c y.u0 y.u1 y.s y.t) (by
    intro y₁ y₂ ⟨lam, mu, h0, h1, hs, ht, _⟩
    cases c <;> simp [inChartCoords, h0, h1, hs, ht, lam.ne_zero, mu.ne_zero])

/-- Affine coordinates of a point of F_4 on chart c. -/
noncomputable def chartCoordsF4 (c : Chart) (u0 u1 s t : ℂ)
    (h : inChartCoords c u0 u1 s t) : ℂ × ℂ :=
  match c with
  | .c0t => (u1 * invNZ u0 h.1, u0 ^ 4 * s * invNZ t h.2)
  | .c1t => (u0 * invNZ u1 h.1, u1 ^ 4 * s * invNZ t h.2)
  | .c0s => (u1 * invNZ u0 h.1, t * invNZ u0 h.1 ^ 4 * invNZ s h.2)
  | .c1s => (u0 * invNZ u1 h.1, t * invNZ u1 h.1 ^ 4 * invNZ s h.2)

/-- Local double-cover coordinate w_c of a point of X on chart c. -/
noncomputable def chartCoordW (c : Chart) (x : AdmissibleX)
    (h : inChartCoords c x.u0 x.u1 x.s x.t) : ℂ :=
  match c with
  | .c0t => x.u0 ^ 6 * x.w * invNZ x.t h.2 ^ 3
  | .c1t => x.u1 ^ 6 * x.w * invNZ x.t h.2 ^ 3
  | .c0s => x.w * invNZ x.u0 h.1 ^ 6 * invNZ x.s h.2 ^ 3
  | .c1s => x.w * invNZ x.u1 h.1 ^ 6 * invNZ x.s h.2 ^ 3

/-- Local double-cover coordinate y_c of a point of Y on chart c. -/
noncomputable def chartCoordY (c : Chart) (y : AdmissibleY)
    (h : inChartCoords c y.u0 y.u1 y.s y.t) : ℂ :=
  match c with
  | .c0t => y.u0 ^ 2 * y.y * invNZ y.t h.2 ^ 2
  | .c1t => y.u1 ^ 2 * y.y * invNZ y.t h.2 ^ 2
  | .c0s => y.y * invNZ y.u0 h.1 ^ 6 * invNZ y.s h.2 ^ 2
  | .c1s => y.y * invNZ y.u1 h.1 ^ 6 * invNZ y.s h.2 ^ 2

/-- Evaluation C-algebra homomorphism RingX c -> C at an admissible Cox point in chart c. -/
noncomputable def evalCoordsX (c : Chart) (x : AdmissibleX)
    (h : inChartCoords c x.u0 x.u1 x.s x.t) : RingX c →ₐ[ℂ] ℂ :=
  let ab := chartCoordsF4 c x.u0 x.u1 x.s x.t h
  let wc := chartCoordW c x h
  Ideal.Quotient.liftₐ (Ideal.span ({eqX c} : Set P3)) (aeval ![ab.1, ab.2, wc]) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    suffices h0 : aeval ![ab.1, ab.2, wc] (eqX c) = 0 by rw [h0, zero_mul]
    cases c <;>
      (simp only [ab, wc, chartCoordsF4, chartCoordW, eqX, invNZ, Units.mk0,
        map_sub, map_pow, map_mul, map_add, map_one, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons];
       field_simp [h.1, h.2];
       rw [x.heq]; ring))

/-- Evaluation C-algebra homomorphism RingY c -> C at an admissible Cox point in chart c. -/
noncomputable def evalCoordsY (c : Chart) (y : AdmissibleY)
    (h : inChartCoords c y.u0 y.u1 y.s y.t) : RingY c →ₐ[ℂ] ℂ :=
  let ab := chartCoordsF4 c y.u0 y.u1 y.s y.t h
  let yc := chartCoordY c y h
  Ideal.Quotient.liftₐ (Ideal.span ({eqY c} : Set P3)) (aeval ![ab.1, ab.2, yc]) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    suffices h0 : aeval ![ab.1, ab.2, yc] (eqY c) = 0 by rw [h0, zero_mul]
    cases c <;>
      (simp only [ab, yc, chartCoordsF4, chartCoordY, eqY, invNZ, Units.mk0,
        map_sub, map_pow, map_mul, map_add, map_one, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons];
       field_simp [h.1, h.2];
       rw [y.heq]; ring))

/-- Well-defined evaluation C-algebra homomorphism RingX c -> C at a projective point of X in chart c. -/
noncomputable def evalAtX (c : Chart) (pt : PointX) (h : inChartX c pt) : RingX c →ₐ[ℂ] ℂ :=
  Quotient.hrecOn (motive := fun q => inChartX c q → RingX c →ₐ[ℂ] ℂ) pt
    (fun x hx => evalCoordsX c x hx)
    (fun x₁ x₂ hrel => by
      refine Function.hfunext (congrArg (inChartX c) (Quotient.sound hrel)) (fun h₁ h₂ _ => ?_)
      refine heq_of_eq ?_
      rcases hrel with ⟨lam, mu, hu0, hu1, hs, ht, hw⟩
      have hlam : (lam : ℂ) ≠ 0 := lam.ne_zero
      have hmu : (mu : ℂ) ≠ 0 := mu.ne_zero
      have hcoord : chartCoordsF4 c x₁.u0 x₁.u1 x₁.s x₁.t h₁ =
          chartCoordsF4 c x₂.u0 x₂.u1 x₂.s x₂.t h₂ ∧
          chartCoordW c x₁ h₁ = chartCoordW c x₂ h₂ := by
        cases c <;>
          (simp only [chartCoordsF4, chartCoordW, invNZ, Units.mk0, Prod.mk.injEq,
            hu0, hu1, hs, ht, hw];
           refine ⟨⟨?_, ?_⟩, ?_⟩ <;> field_simp [h₁.1, h₁.2, hlam, hmu])
      ext r
      refine Quotient.inductionOn' r fun p => ?_
      change evalCoordsX c x₁ h₁ (Ideal.Quotient.mk _ p) =
        evalCoordsX c x₂ h₂ (Ideal.Quotient.mk _ p)
      simp only [evalCoordsX, Ideal.Quotient.liftₐ_apply, hcoord.1, hcoord.2])
    h

/-- Well-defined evaluation C-algebra homomorphism RingY c -> C at a projective point of Y in chart c. -/
noncomputable def evalAtY (c : Chart) (pt : PointY) (h : inChartY c pt) : RingY c →ₐ[ℂ] ℂ :=
  Quotient.hrecOn (motive := fun q => inChartY c q → RingY c →ₐ[ℂ] ℂ) pt
    (fun y hy => evalCoordsY c y hy)
    (fun y₁ y₂ hrel => by
      refine Function.hfunext (congrArg (inChartY c) (Quotient.sound hrel)) (fun h₁ h₂ _ => ?_)
      refine heq_of_eq ?_
      rcases hrel with ⟨lam, mu, hu0, hu1, hs, ht, hy⟩
      have hlam : (lam : ℂ) ≠ 0 := lam.ne_zero
      have hmu : (mu : ℂ) ≠ 0 := mu.ne_zero
      have hcoord : chartCoordsF4 c y₁.u0 y₁.u1 y₁.s y₁.t h₁ =
          chartCoordsF4 c y₂.u0 y₂.u1 y₂.s y₂.t h₂ ∧
          chartCoordY c y₁ h₁ = chartCoordY c y₂ h₂ := by
        cases c <;>
          (simp only [chartCoordsF4, chartCoordY, invNZ, Units.mk0, Prod.mk.injEq,
            hu0, hu1, hs, ht, hy];
           refine ⟨⟨?_, ?_⟩, ?_⟩ <;> field_simp [h₁.1, h₁.2, hlam, hmu])
      ext r
      refine Quotient.inductionOn' r fun p => ?_
      change evalCoordsY c y₁ h₁ (Ideal.Quotient.mk _ p) =
        evalCoordsY c y₂ h₂ (Ideal.Quotient.mk _ p)
      simp only [evalCoordsY, Ideal.Quotient.liftₐ_apply, hcoord.1, hcoord.2])
    h

/-- Maximal ideal of RingX c corresponding to a point pt of X in chart c. -/
noncomputable def maxIdealX (c : Chart) (pt : PointX) (h : inChartX c pt) : Ideal (RingX c) :=
  RingHom.ker (evalAtX c pt h).toRingHom

/-- Maximal ideal of RingY c corresponding to a point pt of Y in chart c. -/
noncomputable def maxIdealY (c : Chart) (pt : PointY) (h : inChartY c pt) : Ideal (RingY c) :=
  RingHom.ker (evalAtY c pt h).toRingHom

instance maxIdealX_isPrime (c : Chart) (pt : PointX) (h : inChartX c pt) :
    (maxIdealX c pt h).IsPrime :=
  RingHom.ker_isPrime (evalAtX c pt h).toRingHom

instance maxIdealY_isPrime (c : Chart) (pt : PointY) (h : inChartY c pt) :
    (maxIdealY c pt h).IsPrime :=
  RingHom.ker_isPrime (evalAtY c pt h).toRingHom

/-- A point of X is normal iff its local ring (RingX c)_{m_pt} is integrally closed. -/
def IsNormalPointX (pt : PointX) : Prop :=
  ∀ (c : Chart) (h : inChartX c pt),
    IsIntegrallyClosed (Localization.AtPrime (maxIdealX c pt h))

/-- The non-normal locus of X. -/
def nonNormalLocusX : Set PointX :=
  { pt | ¬ IsNormalPointX pt }

/-- The curve S_X = V(s, w) on X lying over the negative section S of F_4. -/
def singularCurveX : Set PointX :=
  Quotient.lift (fun x => x.s = 0 ∧ x.w = 0) (by
    intro x₁ x₂ ⟨lam, mu, _, _, hs, _, hw⟩
    simp [hs, hw, lam.ne_zero, mu.ne_zero])

/-- The smooth curve R_Y = V(s, y) on Y lying over the negative section S of F_4. -/
def ramificationCurveY : Set PointY :=
  Quotient.lift (fun y => y.s = 0 ∧ y.y = 0) (by
    intro y₁ y₂ ⟨lam, mu, _, _, hs, _, hy⟩
    simp [hs, hy, lam.ne_zero, mu.ne_zero])

/-- Set-theoretic support of the conductor ideal of nu : Y -> X on Y. -/
def conductorLocusY : Set PointY :=
  { q | ∀ (c : Chart) (h : inChartY c q), conductorIdeal c ≤ maxIdealY c q h }

/-- Set-theoretic support of the relative Kaehler differentials Omega^1_{Y/X} on Y. -/
def kaehlerRamificationLocusY : Set PointY :=
  { q | ∀ (c : Chart) (h : inChartY c q), kaehlerAnnihilator c ≤ maxIdealY c q h }

/-- Trivializing Cox monomial e_c of O_{F_4}(p, q) on chart c:
e_{0t} = u0^{q - 4 p} t^p, e_{1t} = u1^{q - 4 p} t^p,
e_{0s} = u0^q s^p, e_{1s} = u1^q s^p. -/
noncomputable def lineBundleTriv (p q : ℤ) (c : Chart) (u0 u1 s t : ℂ) : ℂ :=
  match c with
  | .c0t => u0 ^ (q - 4 * p) * t ^ p
  | .c1t => u1 ^ (q - 4 * p) * t ^ p
  | .c0s => u0 ^ q * s ^ p
  | .c1s => u1 ^ q * s ^ p

/-- Chart orientation sign matching the Poincare residue trivializations of omega_{F_4}. -/
def chartSign (c : Chart) : ℂ :=
  match c with
  | .c0t => 1
  | .c1t => -1
  | .c0s => -1
  | .c1s => 1

/-- Coordinate transition map from chart c0t to chart c on the dense torus of F_4. -/
noncomputable def f4ChartMapFrom0t (c : Chart) (xz : ℂ × ℂ) : ℂ × ℂ :=
  match c with
  | .c0t => (xz.1, xz.2)
  | .c1t => (xz.1 ^ (-1 : ℤ), xz.1 ^ 4 * xz.2)
  | .c0s => (xz.1, xz.2 ^ (-1 : ℤ))
  | .c1s => (xz.1 ^ (-1 : ℤ), xz.1 ^ (-4 : ℤ) * xz.2 ^ (-1 : ℤ))

/-- Jacobian determinant of the transition map f4ChartMapFrom0t c at (x, z),
computed directly via Mathlib's Frechet derivative fderiv and LinearMap.det. -/
noncomputable def f4JacDetFrom0t (c : Chart) (xz : ℂ × ℂ) : ℂ :=
  LinearMap.det (fderiv ℂ (f4ChartMapFrom0t c) xz).toLinearMap

/-- Global section of pi_X^* O_{F_4}(p, q) on X, defined as a 4-tuple of regular
functions on the four affine charts compatible with the transition cocycle of
O_{F_4}(p, q) on all chart overlaps. -/
structure GlobalSectionX (p q : ℤ) where
  sec : (c : Chart) → RingX c
  gluing : ∀ (c₁ c₂ : Chart) (x : AdmissibleX)
    (h₁ : inChartCoords c₁ x.u0 x.u1 x.s x.t)
    (h₂ : inChartCoords c₂ x.u0 x.u1 x.s x.t),
    evalCoordsX c₁ x h₁ (sec c₁) * lineBundleTriv p q c₁ x.u0 x.u1 x.s x.t =
    evalCoordsX c₂ x h₂ (sec c₂) * lineBundleTriv p q c₂ x.u0 x.u1 x.s x.t

/-- Global section of pi_Y^* O_{F_4}(p, q) on Y, defined as a 4-tuple of regular
functions on the four affine charts compatible with the transition cocycle of
O_{F_4}(p, q) on all chart overlaps. -/
structure GlobalSectionY (p q : ℤ) where
  sec : (c : Chart) → RingY c
  gluing : ∀ (c₁ c₂ : Chart) (y : AdmissibleY)
    (h₁ : inChartCoords c₁ y.u0 y.u1 y.s y.t)
    (h₂ : inChartCoords c₂ y.u0 y.u1 y.s y.t),
    evalCoordsY c₁ y h₁ (sec c₁) * lineBundleTriv p q c₁ y.u0 y.u1 y.s y.t =
    evalCoordsY c₂ y h₂ (sec c₂) * lineBundleTriv p q c₂ y.u0 y.u1 y.s y.t

/-- Vanishing of a global section on X at a projective point pt. -/
def VanishesAtX {p q : ℤ} (σ : GlobalSectionX p q) (pt : PointX) : Prop :=
  ∀ (c : Chart) (h : inChartX c pt), evalAtX c pt h (σ.sec c) = 0

/-- Vanishing of a global section on Y at a projective point pt. -/
def VanishesAtY {p q : ℤ} (σ : GlobalSectionY p q) (pt : PointY) : Prop :=
  ∀ (c : Chart) (h : inChartY c pt), evalAtY c pt h (σ.sec c) = 0

/-- Base locus Bs(pi_X^* O_{F_4}(p, q)) on X. -/
def baseLocusX (p q : ℤ) : Set PointX :=
  { pt | ∀ σ : GlobalSectionX p q, VanishesAtX σ pt }

/-- Base locus Bs(pi_Y^* O_{F_4}(p, q)) on Y. -/
def baseLocusY (p q : ℤ) : Set PointY :=
  { pt | ∀ σ : GlobalSectionY p q, VanishesAtY σ pt }

/-- Stable base locus B(pi_X^* O_{F_4}(p, q)) = intersection over k >= 1 of Bs(k (p, q)). -/
def stableBaseLocusX (p q : ℤ) : Set PointX :=
  ⋂ k : ℕ+, baseLocusX ((k : ℤ) * p) ((k : ℤ) * q)

/-- Stable base locus B(pi_Y^* O_{F_4}(p, q)) = intersection over k >= 1 of Bs(k (p, q)). -/
def stableBaseLocusY (p q : ℤ) : Set PointY :=
  ⋂ k : ℕ+, baseLocusY ((k : ℤ) * p) ((k : ℤ) * q)

/-- Ample cone of F_4: A = a S + b F is ample iff a > 0 and b > 4 a. -/
def IsAmpleF4 (a b : ℤ) : Prop :=
  0 < a ∧ 4 * a < b

/-- Diminished base locus Bs_-(K_X) with respect to the ample class A = (a, b),
where K_X = pi_X^* (1, 0). -/
def diminishedBaseLocusX (a b : ℤ) : Set PointX :=
  ⋃ (m : ℕ+) (n : ℕ+), stableBaseLocusX ((m : ℤ) * 1 + (n : ℤ) * a) ((m : ℤ) * 0 + (n : ℤ) * b)

/-- Diminished base locus Bs_-(K_Y) with respect to the ample class A = (a, b),
where K_Y = pi_Y^* (0, 0) = 0. -/
def diminishedBaseLocusY (a b : ℤ) : Set PointY :=
  ⋃ (m : ℕ+) (n : ℕ+), stableBaseLocusY ((m : ℤ) * 0 + (n : ℤ) * a) ((m : ℤ) * 0 + (n : ℤ) * b)

/-- Diminished base locus Bs_-(K_X) taken over all ample classes on F_4. -/
def fullDiminishedBaseLocusX : Set PointX :=
  ⋃ (a : ℤ) (b : ℤ) (_ : IsAmpleF4 a b), diminishedBaseLocusX a b

/-- Diminished base locus Bs_-(K_Y) taken over all ample classes on F_4. -/
def fullDiminishedBaseLocusY : Set PointY :=
  ⋃ (a : ℤ) (b : ℤ) (_ : IsAmpleF4 a b), diminishedBaseLocusY a b

/-- A global section on X is represented by a Cox pair (F, G) in R_{(p,q)} x R_{(p-3,q-6)}. -/
def RepresentsSectionX (p q : ℤ) (σ : GlobalSectionX p q) (F G : CoxRing) : Prop :=
  IsCoxHomog p q F ∧ IsCoxHomog (p - 3) (q - 6) G ∧
  ∀ (c : Chart) (x : AdmissibleX) (h : inChartCoords c x.u0 x.u1 x.s x.t),
    evalCoordsX c x h (σ.sec c) * lineBundleTriv p q c x.u0 x.u1 x.s x.t =
      aeval ![x.u0, x.u1, x.s, x.t] F + aeval ![x.u0, x.u1, x.s, x.t] G * x.w

/-- A global section on Y is represented by a Cox pair (F, G) in R_{(p,q)} x R_{(p-2,q-6)}. -/
def RepresentsSectionY (p q : ℤ) (σ : GlobalSectionY p q) (F G : CoxRing) : Prop :=
  IsCoxHomog p q F ∧ IsCoxHomog (p - 2) (q - 6) G ∧
  ∀ (c : Chart) (y : AdmissibleY) (h : inChartCoords c y.u0 y.u1 y.s y.t),
    evalCoordsY c y h (σ.sec c) * lineBundleTriv p q c y.u0 y.u1 y.s y.t =
      aeval ![y.u0, y.u1, y.s, y.t] F + aeval ![y.u0, y.u1, y.s, y.t] G * y.y

theorem main :
    -- 1. Integral surfaces of Krull dimension 2 on all four affine charts
    (∀ c : Chart, IsDomain (RingX c) ∧ ringKrullDim (RingX c) = 2) ∧
    (∀ c : Chart, IsDomain (RingY c) ∧ ringKrullDim (RingY c) = 2) ∧
    -- 2. Smoothness of branch curve B and of Y, and normality of Y on all four charts
    (∀ c : Chart,
      Ideal.span ({branchPoly c, pderiv 0 (branchPoly c), pderiv 1 (branchPoly c)} : Set P2) = ⊤) ∧
    (∀ c : Chart,
      Ideal.span ({eqY c, pderiv 0 (eqY c), pderiv 1 (eqY c), pderiv 2 (eqY c)} : Set P3) = ⊤) ∧
    (∀ c : Chart, IsIntegrallyClosed (RingY c)) ∧
    -- 3. nu : Y -> X is the normalization of X (injective, integral, birational into normal Y)
    (∀ c : Chart,
      Function.Injective (normPullback c) ∧
      (normPullback c).toRingHom.IsIntegral ∧
      (∀ r : RingY c, ∃ a b : RingX c, b ≠ 0 ∧ normPullback c b * r = normPullback c a)) ∧
    (∀ (c : Chart) (q : PointY),
      (inChartY c q ↔ inChartX c (normMap q)) ∧
      ∀ (hq : inChartY c q) (hx : inChartX c (normMap q)) (a : RingX c),
        evalAtY c q hq (normPullback c a) = evalAtX c (normMap q) hx a) ∧
    -- 4. Non-normality of X and exact identification of its non-normal locus
    (¬ IsIntegrallyClosed (RingX .c0t) ∧ ¬ IsIntegrallyClosed (RingX .c1t)) ∧
    nonNormalLocusX = singularCurveX ∧
    nonNormalLocusX.Nonempty ∧
    -- 5. Conductor ideal, relative Kaehler differentials, and coinciding nonempty ramification locus
    (∀ c : Chart, conductorIdeal c = Ideal.span ({condGen c} : Set (RingY c))) ∧
    kaehlerAnnihilator .c0t =
      Ideal.span ({Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 1),
                   Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 2)} : Set (RingY .c0t)) ∧
    kaehlerAnnihilator .c1t =
      Ideal.span ({Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 1),
                   Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 2)} : Set (RingY .c1t)) ∧
    kaehlerAnnihilator .c0s = ⊤ ∧
    kaehlerAnnihilator .c1s = ⊤ ∧
    conductorLocusY = ramificationCurveY ∧
    kaehlerRamificationLocusY = ramificationCurveY ∧
    normMap ⁻¹' nonNormalLocusX = ramificationCurveY ∧
    ramificationCurveY.Nonempty ∧
    -- 6. Dualizing / canonical classes: K_{F_4} = (-2,-6), K_X = (1,0), K_Y = (0,0),
    --    and adjunction nu^* K_X = K_Y + C_Y
    (∀ (c : Chart) (x : AdmissibleX)
      (h0 : inChartCoords .c0t x.u0 x.u1 x.s x.t)
      (hc : inChartCoords c x.u0 x.u1 x.s x.t),
      x.u1 ≠ 0 → x.s ≠ 0 →
      let ab0 := chartCoordsF4 .c0t x.u0 x.u1 x.s x.t h0
      chartSign c * f4JacDetFrom0t c ab0 * lineBundleTriv (-2) (-6) .c0t x.u0 x.u1 x.s x.t =
        lineBundleTriv (-2) (-6) c x.u0 x.u1 x.s x.t ∧
      chartSign c * f4JacDetFrom0t c ab0 * chartCoordW .c0t x h0 *
          lineBundleTriv 1 0 .c0t x.u0 x.u1 x.s x.t =
        chartCoordW c x hc * lineBundleTriv 1 0 c x.u0 x.u1 x.s x.t) ∧
    (∀ (c : Chart) (y : AdmissibleY)
      (h0 : inChartCoords .c0t y.u0 y.u1 y.s y.t)
      (hc : inChartCoords c y.u0 y.u1 y.s y.t),
      y.u1 ≠ 0 → y.s ≠ 0 →
      chartSign c * f4JacDetFrom0t c (chartCoordsF4 .c0t y.u0 y.u1 y.s y.t h0) *
          chartCoordY .c0t y h0 =
        chartCoordY c y hc) ∧
    (∃ σC : GlobalSectionY 1 0,
      (∀ c : Chart, σC.sec c = condGen c) ∧
      ∀ (c : Chart) (y : AdmissibleY) (h : inChartCoords c y.u0 y.u1 y.s y.t),
        chartCoordW c (normCoords y) h =
          evalCoordsY c y h (σC.sec c) * chartCoordY c y h) ∧
    -- 7. Ampleness of H = S + 5F = (1, 5): 3 pi_X^* H and 2 pi_Y^* H are basepoint-free
    --    and generate every affine coordinate ring via global section ratios
    (baseLocusX 3 15 = ∅ ∧
      ∀ c : Chart, ∃ σ0 σx σz σw : GlobalSectionX 3 15,
        σ0.sec c = 1 ∧
        σx.sec c = Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 0) ∧
        σz.sec c = Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 1) ∧
        σw.sec c = Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 2)) ∧
    (baseLocusY 2 10 = ∅ ∧
      ∀ c : Chart, ∃ σ0 σx σz σy : GlobalSectionY 2 10,
        σ0.sec c = 1 ∧
        σx.sec c = Ideal.Quotient.mk (Ideal.span ({eqY c} : Set P3)) (X 0) ∧
        σz.sec c = Ideal.Quotient.mk (Ideal.span ({eqY c} : Set P3)) (X 1) ∧
        σy.sec c = Ideal.Quotient.mk (Ideal.span ({eqY c} : Set P3)) (X 2)) ∧
    -- 8. Complete classification of all graded section spaces on X and Y,
    --    and effectiveness / pseudo-effectiveness of K_X
    (∀ (p q : ℤ),
      (∀ σ : GlobalSectionX p q, ∃! FG : CoxRing × CoxRing, RepresentsSectionX p q σ FG.1 FG.2) ∧
      (∀ F G : CoxRing, IsCoxHomog p q F → IsCoxHomog (p - 3) (q - 6) G →
        ∃! σ : GlobalSectionX p q, RepresentsSectionX p q σ F G)) ∧
    (∀ (p q : ℤ),
      (∀ σ : GlobalSectionY p q, ∃! FG : CoxRing × CoxRing, RepresentsSectionY p q σ FG.1 FG.2) ∧
      (∀ F G : CoxRing, IsCoxHomog p q F → IsCoxHomog (p - 2) (q - 6) G →
        ∃! σ : GlobalSectionY p q, RepresentsSectionY p q σ F G)) ∧
    (∃ σK : GlobalSectionX 1 0, ∃ pt : PointX, ¬ VanishesAtX σK pt) ∧
    (∀ (a b : ℤ), IsAmpleF4 a b → ∀ (m n : ℕ+),
      ∃ σ : GlobalSectionX ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b),
        ∃ pt : PointX, ¬ VanishesAtX σ pt) ∧
    -- 9. Exact stable base loci for all rational ample twists, sharp cutoff 4 for H = (1, 5),
    --    diminished base loci, and negative resolution of MathOverflow 282201
    (∀ (a b : ℤ), IsAmpleF4 a b → ∀ (m n : ℕ+),
      (((n : ℤ) * (b - 4 * a) < 4 * (m : ℤ) →
          stableBaseLocusX ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b) = nonNormalLocusX) ∧
       (4 * (m : ℤ) ≤ (n : ℤ) * (b - 4 * a) →
          baseLocusX ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b) = ∅ ∧
          stableBaseLocusX ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b) = ∅)) ∧
      (baseLocusY ((n : ℤ) * a) ((n : ℤ) * b) = ∅ ∧
       stableBaseLocusY ((n : ℤ) * a) ((n : ℤ) * b) = ∅)) ∧
    (∀ (m n : ℕ+),
      ((n : ℤ) < 4 * (m : ℤ) →
        stableBaseLocusX ((m : ℤ) + (n : ℤ)) (5 * (n : ℤ)) = nonNormalLocusX) ∧
      (4 * (m : ℤ) ≤ (n : ℤ) →
        baseLocusX ((m : ℤ) + (n : ℤ)) (5 * (n : ℤ)) = ∅ ∧
        stableBaseLocusX ((m : ℤ) + (n : ℤ)) (5 * (n : ℤ)) = ∅)) ∧
    (∀ (a b : ℤ), IsAmpleF4 a b →
      diminishedBaseLocusX a b = nonNormalLocusX ∧
      diminishedBaseLocusY a b = ∅) ∧
    fullDiminishedBaseLocusX = nonNormalLocusX ∧
    fullDiminishedBaseLocusY = ∅ ∧
    fullDiminishedBaseLocusY ≠ ramificationCurveY ∧
    fullDiminishedBaseLocusY ≠ conductorLocusY ∧
    fullDiminishedBaseLocusY ≠ kaehlerRamificationLocusY := by
  sorry

end OMA.S_mo_282201
