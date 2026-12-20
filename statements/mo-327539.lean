import Mathlib

/-!
# Singularity of complete intersection irreducible curves in P^3

Source: https://mathoverflow.net/questions/327539
Credit: @chenyangsu (sharp bound blueprint via derivations by @Cameron-Lyons)

For every degree d >= 5, there is a countable family Q_n of nonzero homogeneous polynomials
on the space of homogeneous degree-d forms in C[x_0, x_1, x_2, x_3] (defining a countable
union of proper projective hypersurfaces whose complement is nonempty, i.e., a very general
locus in P(H^0(P^3, O(d)))) such that every homogeneous degree-d form F outside all V(Q_n)
defines a smooth hypersurface X = V(F) in P^3 with the following property: for every integer m
with 3 <= m <= d - 1 and every smooth hypersurface Y = V(G) of degree m in P^3 (without even
requiring an irreducibility hypothesis on X cap Y), every finite set S of nodes (and indeed
every finite set of singular / contact points) of X cap Y in P^3 satisfies

  |S| <= choose (m + 3) 3 - 1,

which is strictly better than the arithmetic genus bound
p_a(X cap Y) = 1 + d * m * (d + m - 4) / 2 of a smooth complete intersection curve of
bidegree (d, m) in P^3.
-/

namespace OMA.S_mo_327539

/-- The type of monomial exponent vectors of total degree d in 4 variables. -/
abbrev degreeMonomials (d : ℕ) : Type :=
  { α : Fin 4 →₀ ℕ // α.degree = d }

/-- The degree-d coefficient vector of a polynomial in C[x_0, x_1, x_2, x_3]. -/
noncomputable def coeffVec (d : ℕ) (F : MvPolynomial (Fin 4) ℂ) : degreeMonomials d → ℂ :=
  fun α => MvPolynomial.coeff α.1 F

/-- A homogeneous polynomial F of degree d in 4 variables defines a smooth hypersurface
V(F) in P^3 over C when F is nonzero, homogeneous of degree d, and its gradient does not
vanish at any nonzero zero of F. -/
def IsSmoothHypersurface (d : ℕ) (F : MvPolynomial (Fin 4) ℂ) : Prop :=
  F ≠ 0 ∧ F.IsHomogeneous d ∧
    ∀ v : Fin 4 → ℂ, v ≠ 0 → MvPolynomial.eval v F = 0 →
      ∃ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i F) ≠ 0

/-- A projective point p in P^3 is a singular (contact) point of the intersection V(F) cap V(G)
when F and G both vanish at p and their gradients at p are linearly dependent (all 2 x 2 minors
of the Jacobian matrix vanish). -/
def IsSingularPoint (F G : MvPolynomial (Fin 4) ℂ) (p : Projectivization ℂ (Fin 4 → ℂ)) : Prop :=
  MvPolynomial.eval p.rep F = 0 ∧
  MvPolynomial.eval p.rep G = 0 ∧
  ∀ i j : Fin 4,
    MvPolynomial.eval p.rep (MvPolynomial.pderiv i F) *
      MvPolynomial.eval p.rep (MvPolynomial.pderiv j G) =
    MvPolynomial.eval p.rep (MvPolynomial.pderiv j F) *
      MvPolynomial.eval p.rep (MvPolynomial.pderiv i G)

/-- A projective point p in P^3 is a node (ordinary double point) of the complete intersection
V(F) cap V(G) when it is a singular contact point with nabla F(p) = lam * nabla G(p) (lam != 0)
and the induced quadratic form H_F(p) - lam * H_G(p) on the 2-dimensional projective tangent
space (nabla G(p))^perp / C * p is non-degenerate. -/
def IsNode (F G : MvPolynomial (Fin 4) ℂ) (p : Projectivization ℂ (Fin 4 → ℂ)) : Prop :=
  IsSingularPoint F G p ∧
    ∃ lam : ℂ, lam ≠ 0 ∧
      (∀ i : Fin 4,
        MvPolynomial.eval p.rep (MvPolynomial.pderiv i F) =
          lam * MvPolynomial.eval p.rep (MvPolynomial.pderiv i G)) ∧
      ∀ u : Fin 4 → ℂ,
        (∑ i : Fin 4, MvPolynomial.eval p.rep (MvPolynomial.pderiv i G) * u i = 0) →
        (∀ w : Fin 4 → ℂ,
          (∑ i : Fin 4, MvPolynomial.eval p.rep (MvPolynomial.pderiv i G) * w i = 0) →
          ∑ i : Fin 4, ∑ j : Fin 4,
            (MvPolynomial.eval p.rep (MvPolynomial.pderiv i (MvPolynomial.pderiv j F)) -
              lam * MvPolynomial.eval p.rep (MvPolynomial.pderiv i (MvPolynomial.pderiv j G))) *
              u i * w j = 0) →
        ∃ c : ℂ, u = c • p.rep

/-- The arithmetic genus p_a(X cap Y) = 1 + d * m * (d + m - 4) / 2 of a smooth complete
intersection curve of bidegree (d, m) in P^3. -/
def completeIntersectionGenus (d m : ℕ) : ℕ :=
  1 + d * m * (d + m - 4) / 2

/-- Sharp effective bound on the number of nodes (and all singular points) of the complete
intersection X cap Y of a very general smooth hypersurface X of degree d >= 5 in P^3 and any
smooth hypersurface Y of degree m with 3 <= m <= d - 1: every finite set of nodes (or singular
points) has cardinality at most choose (m + 3) 3 - 1, which is strictly smaller than the
arithmetic genus bound 1 + d * m * (d + m - 4) / 2. -/
theorem main :
    ∀ d : ℕ, 5 ≤ d →
      ∃ Q : ℕ → MvPolynomial (degreeMonomials d) ℂ,
        (∀ n : ℕ, Q n ≠ 0 ∧ ∃ k : ℕ, (Q n).IsHomogeneous k) ∧
        (∃ F : MvPolynomial (Fin 4) ℂ,
          F.IsHomogeneous d ∧ ∀ n : ℕ, MvPolynomial.eval (coeffVec d F) (Q n) ≠ 0) ∧
        ∀ F : MvPolynomial (Fin 4) ℂ,
          F.IsHomogeneous d →
          (∀ n : ℕ, MvPolynomial.eval (coeffVec d F) (Q n) ≠ 0) →
          IsSmoothHypersurface d F ∧
          ∀ m : ℕ, 3 ≤ m → m ≤ d - 1 →
            Nat.choose (m + 3) 3 - 1 < completeIntersectionGenus d m ∧
            ∀ G : MvPolynomial (Fin 4) ℂ,
              IsSmoothHypersurface m G →
              (∀ S : Finset (Projectivization ℂ (Fin 4 → ℂ)),
                (∀ p ∈ S, IsNode F G p) → S.card ≤ Nat.choose (m + 3) 3 - 1) ∧
              (∀ S : Finset (Projectivization ℂ (Fin 4 → ℂ)),
                (∀ p ∈ S, IsSingularPoint F G p) → S.card ≤ Nat.choose (m + 3) 3 - 1) := by
  sorry

end OMA.S_mo_327539
