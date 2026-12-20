import Mathlib

/-!
# Negative even coefficients of virtual Poincare polynomials, with odd coefficients vanishing

Source: https://mathoverflow.net/questions/82594 (posed by Kyungyong Lee, CC BY-SA)
Credit: @chenyangsu (following the algebraic-geometric classification blueprint of @Cameron-Lyons,
note #2675304)

For a complex projective (possibly singular, possibly reducible) variety X, Deligne's mixed Hodge
theory defines the virtual Poincare polynomial
  P(X) = sum_{i,j} (-1)^{i+j} dim_Q(gr^j_W H^i_cpt(X; Q)) t^j in Z[t],
the unique motivic invariant satisfying cut-and-paste additivity, multiplicativity on products,
and P(Y) = sum_{j=0}^{2d} b_j(Y) t^j on smooth projective varieties Y of complex dimension d.

We classify all polynomials (equivalently, all coefficient sequences) arising from complex
projective varieties allowing reduced unions via two explicit presentations:

1. Resolution-theoretic presentation (`ResolutionProjVPP`): generated inductively from `0` (empty
   variety) by Hironaka resolution `P(X) = P(Xtilde) - P(E) + P(Z)`, where `Xtilde` is a pure
   `d`-dimensional smooth projective variety (satisfying nonnegativity, even degree `2d`,
   hyperplane-class positivity in even degrees, Poincare duality, Hodge symmetry on odd degrees,
   and Hard Lefschetz monotonicity) and `E, Z` are projective of dimension strictly less than `d`.
2. Constructive geometric presentation (`ConstructedProjVPP`): generated from the empty variety,
   a point, smooth projective curves `C_g` of genus `g`, and the ruled-surface Ferrand pushouts
   `S_{h,m,k}` obtained by mapping the union of a smooth bisection of genus `4h + m` (from a
   very ample degree `2h + 1 + m` divisor on `C_h`) and `k` unramified fibers in `C_h x P^1`
   finitely onto `P^1` via a general pencil in a very ample linear system, closed under disjoint
   unions, products, projective cones `1 + t^2 P(Y)`, and pinching two distinct points on a
   positive-dimensional projective variety `P(X) - 1`.

Both presentations agree with the exact arithmetic characterization (`AdmissibleProjVPP`):
either `0`, or even degree `2d` with `c_{2d} > 0`, `c_{2d-1} >= 0` when `d >= 1`, and every
odd-degree coefficient even. For question (2), smooth projective varieties always satisfy
`P(Y)(1) > 0`, whereas the integral 3-nodal rational curve has `P = -2 + t^2` with all odd
coefficients vanishing and `P(1) = -1 < 0`, and in fact every positive dimension `d >= 1` and
every integer value at `t = 1` is realized with `c_{2d} = 1` and all odd coefficients vanishing.
-/

namespace OMA.S_mo_82594

/-- Poincare polynomial `1 + 2g t + t^2` of a smooth complex projective curve `C_g` of genus `g`
(with `g = 0` giving the projective line `P^1`). -/
noncomputable def curvePoly (g : ℕ) : Polynomial ℤ :=
  1 + Polynomial.C (2 * (g : ℤ)) * Polynomial.X + Polynomial.X ^ 2

/-- Virtual Poincare polynomial of the union `B u F_1 u ... u F_k` inside the ruled surface
`C_h x P^1`, where `B` is a smooth bisection of genus `4h + m` (associated to a very ample
divisor of degree `2h + 1 + m` on `C_h`) and `F_1, ..., F_k` are `k` distinct unramified fibers,
each meeting `B` transversely in two points. -/
noncomputable def bisectionFibersPoly (h m k : ℕ) : Polynomial ℤ :=
  curvePoly (4 * h + m) + Polynomial.C (k : ℤ) * (Polynomial.X ^ 2 - 1)

/-- Virtual Poincare polynomial of the projective surface obtained as the Ferrand pushout of
`C_h x P^1` along a finite morphism `B u F_1 u ... u F_k -> P^1` given by a general pencil in
a very ample linear system. -/
noncomputable def ruledSurfacePinchPoly (h m k : ℕ) : Polynomial ℤ :=
  curvePoly h * curvePoly 0 - bisectionFibersPoly h m k + curvePoly 0

/-- Poincare polynomial properties of a nonempty pure `d`-dimensional smooth complex projective
variety: even degree `2d`, nonnegative Betti numbers, positive even Betti numbers from powers
of the hyperplane class, Poincare duality, Hodge symmetry (even odd Betti numbers), and Hard
Lefschetz monotonicity. -/
def IsSmoothProjPoincare (d : ℕ) (p : Polynomial ℤ) : Prop :=
  p ≠ 0 ∧
  p.natDegree = 2 * d ∧
  (∀ j : ℕ, 0 ≤ p.coeff j) ∧
  (∀ i : ℕ, i ≤ d → 0 < p.coeff (2 * i)) ∧
  (∀ j : ℕ, j ≤ 2 * d → p.coeff j = p.coeff (2 * d - j)) ∧
  (∀ j : ℕ, Odd j → 2 ∣ p.coeff j) ∧
  (∀ j : ℕ, j + 2 ≤ d → p.coeff j ≤ p.coeff (j + 2))

/-- Resolution-theoretic presentation of virtual Poincare polynomials of complex projective
varieties: generated inductively from `0` (empty variety) by Hironaka resolution
`P(X) = P(Xtilde) - P(E) + P(Z)` with `Xtilde` pure `d`-dimensional smooth projective and
`E, Z` projective of dimension strictly less than `d`. -/
inductive ResolutionProjVPP : Polynomial ℤ → Prop
  | zero : ResolutionProjVPP 0
  | resolve {d : ℕ} {s e z : Polynomial ℤ}
      (hs : IsSmoothProjPoincare d s)
      (he : ResolutionProjVPP e)
      (hz : ResolutionProjVPP z)
      (hde : e = 0 ∨ e.natDegree < 2 * d)
      (hdz : z = 0 ∨ z.natDegree < 2 * d) :
      ResolutionProjVPP (s - e + z)

/-- Constructive geometric presentation of virtual Poincare polynomials of complex projective
varieties (allowing reduced unions): generated from the empty variety, a point, smooth
projective curves `C_g`, and the ruled-surface Ferrand pushouts `S_{h,m,k}`, closed under
disjoint unions, products, projective cones `1 + t^2 P(Y)`, and pinching two distinct points
on a positive-dimensional projective variety `P(X) - 1`. -/
inductive ConstructedProjVPP : Polynomial ℤ → Prop
  | empty : ConstructedProjVPP 0
  | point : ConstructedProjVPP 1
  | smoothCurve (g : ℕ) : ConstructedProjVPP (curvePoly g)
  | ruledSurfacePinch (h m k : ℕ) : ConstructedProjVPP (ruledSurfacePinchPoly h m k)
  | disjointUnion {p q : Polynomial ℤ}
      (hp : ConstructedProjVPP p) (hq : ConstructedProjVPP q) :
      ConstructedProjVPP (p + q)
  | prod {p q : Polynomial ℤ}
      (hp : ConstructedProjVPP p) (hq : ConstructedProjVPP q) :
      ConstructedProjVPP (p * q)
  | cone {p : Polynomial ℤ}
      (hp : ConstructedProjVPP p) :
      ConstructedProjVPP (1 + Polynomial.X ^ 2 * p)
  | pinchTwoPoints {p : Polynomial ℤ}
      (hp : ConstructedProjVPP p) (hdim : 2 ≤ p.natDegree) :
      ConstructedProjVPP (p - 1)

/-- Arithmetic characterization of virtual Poincare polynomials of complex projective varieties
(allowing reduced unions): either `0`, or even degree `2d` with `c_{2d} > 0`, `c_{2d-1} >= 0`
when `d >= 1`, and every odd-degree coefficient even. -/
def AdmissibleProjVPP (p : Polynomial ℤ) : Prop :=
  p = 0 ∨
    (Even p.natDegree ∧
      0 < p.leadingCoeff ∧
      (2 ≤ p.natDegree → 0 ≤ p.coeff (p.natDegree - 1)) ∧
      ∀ k : ℕ, Odd k → 2 ∣ p.coeff k)

theorem main :
    (∀ p : Polynomial ℤ, ConstructedProjVPP p ↔ AdmissibleProjVPP p) ∧
    (∀ p : Polynomial ℤ, ResolutionProjVPP p ↔ AdmissibleProjVPP p) ∧
    (∀ (d : ℕ) (p : Polynomial ℤ), IsSmoothProjPoincare d p → 0 < p.eval 1) ∧
    (ConstructedProjVPP (Polynomial.X ^ 2 - 2) ∧
      (∀ k : ℕ, Odd k → (Polynomial.X ^ 2 - 2 : Polynomial ℤ).coeff k = 0) ∧
      (Polynomial.X ^ 2 - 2 : Polynomial ℤ).eval 1 = -1) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (m : ℤ),
      ∃ p : Polynomial ℤ, ConstructedProjVPP p ∧ p.natDegree = 2 * d ∧ p.leadingCoeff = 1 ∧
        (∀ k : ℕ, Odd k → p.coeff k = 0) ∧ p.eval 1 = m) := by
  sorry

end OMA.S_mo_82594
