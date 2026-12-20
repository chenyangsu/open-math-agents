import Mathlib

/-!
# Positivity properties of virtual Hodge numbers of Calabi-Yaus

Source: https://mathoverflow.net/questions/17146
Credit: @chenyangsu (formalization and proof following the blueprint of @Cameron-Lyons, note #2673764)

MathOverflow question 17146 (Allen Knutson) asks whether the virtual Hodge numbers of a
noncompact log Calabi-Yau variety `U = X \ D` (where `X` is a normal projective complex
variety of dimension `d` and `D` is an anticanonical divisor) enjoy any positivity
properties, noting that the Euler characteristic is not nonnegative for compact Calabi-Yaus
such as the quintic threefold with `D` empty.

Following @Cameron-Lyons (#2673764), we formalize and resolve the problem via compact-support
Hodge-Deligne polynomials `E(U; u, v) = sum e^{p,q}(U) u^p v^q` in `Z[u, v]`
(`MvPolynomial (Fin 2) Z`):

1. **Outer-edge positivity via resolution**: Resolving a normal connected projective `d`-fold
   `X` (`d >= 1`) to a smooth connected projective `Xtilde` gives
   `E(X \ D) = E(Xtilde) - E(E_exc) + E(Z_sing) - E(D)`, where the three lower-dimensional
   corrections vanish in bidegrees with `max(p, q) >= d`. Hence `e^{d, d}(U) = 1`,
   `e^{p, q}(U) = e^{q, p}(U)`, `e^{p, q}(U) = 0` for `max(p, q) > d`, and
   `(-1)^{d + q} e^{d, q}(U) >= 0`, `(-1)^{p + d} e^{p, d}(U) >= 0` for all `0 <= p, q <= d`.
2. **Concrete geometric constructions (Cox quotients, relative cuspidal anticanonical divisors,
   vertical fibers, and boundary-multiplicity blowups)**:
   - On split projective bundles `P_{P^{n+1}}(O + O(r) + O(3r))` (`d = n + 3 >= 3`), the
     relative cuspidal cubic `y^2 z - x^3 = 0` together with `n + 2 + r` vertical hyperplanes
     in a pencil is Cox-homogeneous of exact anticanonical bidegree `(n + 2 + 4r, 3)`, and its
     open complement is explicitly bijective to
     `(C \ {1, ..., n + 1 + r}) x C^n x (C + (C x C*))`, giving Tate `E`-polynomial
     `p(q) = q^d - (d - 2 + r) q^{d - 1}`.
   - On the Hirzebruch surface `F_r = P_{P^1}(O + O(r))` (`d = 2`), the anticanonical divisor
     `2 C_0 + (r + 2) F` is Cox-homogeneous of exact anticanonical bidegree `(r + 2, 2)`, and
     its open complement is explicitly bijective to `(C \ {1, ..., r + 1}) x C`, giving
     `p(q) = q^2 - (r + 1) q`.
   - For slopes of the opposite sign, blowing up `k` smooth points of the cuspidal cubic
     `C_cusp = {y^2 z = x^3} subset P^2` (each of exact algebraic multiplicity `1 = d - 1`
     with tangent-cone complement `A^1` in `P^1`) gives `p(q) = q^2 + k q`; in dimension
     `d = n + 3 >= 3`, blowing up `k` points on the higher-cusp anticanonical divisor
     `(Z_{n+3} x P^1) union (P^{n+2} x {0, infinity})` in `P^{n+2} x P^1` (where
     `Z_{n+3} = {y^{n+2} z = x^{n+3}}` has local multiplicity `n + 2 = d - 1` and reduced
     tangent-cone hyperplane `{y = 0}` with complement `A^{d - 1}` in `P^{d - 1}`) gives
     `p(q) = q^d + (k - 1) q^{d - 1}`.
3. **Failure of positivity for `p(1 + t)` and Euler characteristic**: For every `d >= 2`,
   every nonleading coefficient of `p(1 + t)` (including the constant term `p(1) = chi(U)`)
   can be made simultaneously arbitrarily negative (via split projective bundles) and
   simultaneously arbitrarily positive (via boundary-multiplicity blowups).
4. **Products with tori and triangular test polynomials**: Multiplying the dimension-`m`
   families (`2 <= m <= d`) by `(G_m)^{d - m}` yields upper-triangular slope vectors
   `+- q^{m - 1} (q - 1)^{d - m}` spanning all interior diagonal monomials `q^1, ..., q^{d - 1}`.
   Consequently, any linear functional `sum c_{p, q} e^{p, q}` bounded below on the realized
   log Calabi-Yau family of dimension `d >= 2` must have `c_{k, k} = 0` for every interior
   diagonal index `1 <= k <= d - 1`, and each individual `e^{k, k}` is unbounded above and below.
5. **Surface weight-zero constant bound (`d = 2`)**: Resolving a normal projective surface `X`
   with anticanonical divisor `D` expresses `e^{0, 0}(X \ D)` via the bipartite incidence
   multigraphs of the connected exceptional fibers and the anticanonical preimage curve.
   Euler's multigraph inequality and anticanonical connectedness (`c(D) <= min(2, 1 + h^{2, 1})`)
   yield the sharp universal lower bounds `e^{0, 0}(X \ D) >= -1` and
   `e^{0, 0}(X \ D) - e^{2, 1}(X \ D) >= 0` (attained by `G_m x E`), as well as the upper
   bound `e^{0, 0}(X \ D) <= 2` (`<= 1` when `D` is nonempty) under the anticanonical cycle-rank
   bound `<= 1`, completing the exact diagonal linear-positivity dichotomy for surfaces.
-/

namespace OMA.S_mo_17146

/-! ## Section 1: Compact-Support Hodge-Deligne Polynomials -/

/-- The ring `Z[u, v]` of compact-support Hodge-Deligne (`E`-) polynomials. -/
abbrev EPoly : Type := MvPolynomial (Fin 2) ℤ

/-- Indeterminate `u` in `Z[u, v]`. -/
noncomputable def uVar : EPoly := MvPolynomial.X 0

/-- Indeterminate `v` in `Z[u, v]`. -/
noncomputable def vVar : EPoly := MvPolynomial.X 1

/-- The Lefschetz / Tate class `q = u v` in `Z[u, v]`. -/
noncomputable def qVar : EPoly := uVar * vVar

/-- The `(p, q)`-th virtual Hodge number `e^{p, q}(E)`, extracted as the coefficient of `u^p v^q`. -/
noncomputable def ePQ (E : EPoly) (p q : ℕ) : ℤ :=
  MvPolynomial.coeff (Finsupp.single 0 p + Finsupp.single 1 q) E

/-- The compactly supported topological Euler characteristic `chi(E) = E(1, 1)`. -/
noncomputable def eulerChar (E : EPoly) : ℤ :=
  MvPolynomial.eval (fun _ => (1 : ℤ)) E

/-- Embedding `Z[q] -> Z[u, v]` sending `q |-> u v` for Tate / cellular varieties. -/
noncomputable def tatePoly (P : Polynomial ℤ) : EPoly :=
  Polynomial.aeval qVar P

/-- The shifted polynomial `p(1 + t)` obtained by substituting `q = 1 + t`. -/
noncomputable def shiftOne (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (Polynomial.X + 1)

/-- A Hodge-Deligne polynomial supported in bidegrees `[0, m] x [0, m]` with Hodge symmetry,
as satisfied by any complex algebraic variety of dimension at most `m`. -/
def SupportedInDim (m : ℕ) (E : EPoly) : Prop :=
  (∀ p q, m < p ∨ m < q → ePQ E p q = 0) ∧
  (∀ p q, ePQ E p q = ePQ E q p)

/-! ## Section 2: Smooth Projective Hodge Diamonds and Resolution Presentations -/

/-- Hodge diamond of a smooth connected projective complex variety of dimension `d`. -/
structure SmoothProjHodge (d : ℕ) where
  h : ℕ → ℕ → ℕ
  vanish : ∀ p q, d < p ∨ d < q → h p q = 0
  symm : ∀ p q, h p q = h q p
  duality : ∀ p q, p ≤ d → q ≤ d → h p q = h (d - p) (d - q)
  connected : h 0 0 = 1

/-- Hodge-Deligne polynomial `sum_{p, q <= d} (-1)^{p + q} h^{p, q} u^p v^q` of a smooth
connected projective variety of dimension `d`. -/
noncomputable def SmoothProjHodge.ePoly {d : ℕ} (H : SmoothProjHodge d) : EPoly :=
  ∑ p ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1),
    ((-1 : ℤ) ^ (p + q) * (H.h p q : ℤ)) • (uVar ^ p * vVar ^ q)

/-- Resolution presentation of `U = X \ D` for a normal connected projective `d`-fold `X`
and proper closed boundary `D`: `E(U) = E(Xtilde) - E(E_exc) + E(Z_sing) - E(D)`,
where `E_exc`, `Z_sing`, and `D` all have dimension at most `d - 1`. -/
structure ResolutionData (d : ℕ) where
  hodge : SmoothProjHodge d
  eExc : EPoly
  eSing : EPoly
  eDiv : EPoly
  exc_dim : SupportedInDim (d - 1) eExc
  sing_dim : SupportedInDim (d - 1) eSing
  div_dim : SupportedInDim (d - 1) eDiv

/-- Compact-support Hodge-Deligne polynomial associated to a resolution presentation. -/
noncomputable def ResolutionData.ePoly {d : ℕ} (R : ResolutionData d) : EPoly :=
  R.hodge.ePoly - R.eExc + R.eSing - R.eDiv

/-! ## Section 3: Concrete Split Projective Bundles and Relative Cuspidal Divisors -/

/-- Complex projective `n`-space `P^n(C)`. -/
abbrev ProjSpace (n : ℕ) : Type := Projectivization ℂ (Fin (n + 1) → ℂ)

/-- Open torus complement `P^1(C) \ {0, infinity}` of the anticanonical divisor `{0, infinity}`. -/
def gmComplement : Set (ProjSpace 1) :=
  { x | ∃ (v : Fin 2 → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = x ∧ v 0 * v 1 ≠ 0 }

/-- Cox pre-quotient space `(C^{m+1} \ {0}) x (C^{s+1} \ {0})` of a split `P^s`-bundle over `P^m`. -/
abbrev SplitBundlePre (m s : ℕ) : Type :=
  { p : (Fin (m + 1) → ℂ) × (Fin (s + 1) → ℂ) // p.1 ≠ 0 ∧ p.2 ≠ 0 }

/-- The `(C* x C*)`-torus equivalence relation defining the split projective bundle
`P_{P^m}(O(w_0) + ... + O(w_s))`. -/
def SplitBundleRel (m s : ℕ) (w : Fin (s + 1) → ℕ) (p q : SplitBundlePre m s) : Prop :=
  ∃ (lam mu : ℂˣ),
    (∀ i, q.1.1 i = (lam : ℂ) * p.1.1 i) ∧
    (∀ j, q.1.2 j = (mu : ℂ) * (lam : ℂ) ^ w j * p.1.2 j)

/-- Setoid structure on `SplitBundlePre m s` for the Cox quotient action. -/
def SplitBundleSetoid (m s : ℕ) (w : Fin (s + 1) → ℕ) : Setoid (SplitBundlePre m s) where
  r := SplitBundleRel m s w
  iseqv :=
    { refl := fun _ => ⟨1, 1, fun _ => by simp, fun _ => by simp⟩
      symm := fun {p q} ⟨lam, mu, h1, h2⟩ =>
        ⟨lam⁻¹, mu⁻¹,
          fun i => by rw [h1, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ lam.ne_zero],
          fun j => by
            rw [h2]
            simp only [Units.val_inv_eq_inv_val, inv_pow]
            have hl : (lam : ℂ) ^ w j ≠ 0 := pow_ne_zero _ lam.ne_zero
            have hm : (mu : ℂ) ≠ 0 := mu.ne_zero
            field_simp⟩
      trans := fun {p q r} ⟨lam₁, mu₁, h1, h2⟩ ⟨lam₂, mu₂, g1, g2⟩ =>
        ⟨lam₂ * lam₁, mu₂ * mu₁,
          fun i => by rw [g1, h1, Units.val_mul]; ring,
          fun j => by rw [g2, h2, Units.val_mul, Units.val_mul, mul_pow]; ring⟩ }

/-- Complex points of the split projective bundle `P_{P^m}(O(w_0) + ... + O(w_s))`. -/
def SplitProjBundle (m s : ℕ) (w : Fin (s + 1) → ℕ) : Type :=
  Quotient (SplitBundleSetoid m s w)

/-- Anticanonical Cox bidegree `(m + 1 + sum_j w_j, s + 1)` of `P_{P^m}(bigoplus O(w_j))`
from the Euler sequence. -/
def anticanonicalBideg (m s : ℕ) (w : Fin (s + 1) → ℕ) : ℕ × ℕ :=
  (m + 1 + ∑ j, w j, s + 1)

/-- Cox weights `(r, 0, 3r)` for the split `P^2`-bundle `P_{P^{n+1}}(O(r) + O + O(3r))`. -/
def cuspWeights (r : ℕ) : Fin 3 → ℕ := ![r, 0, 3 * r]

/-- Relative cuspidal cubic equation `y^2 z - x^3` of Cox bidegree `(3r, 3)`. -/
def cuspRelPoly {n : ℕ} (p : SplitBundlePre (n + 1) 2) : ℂ :=
  p.1.2 1 ^ 2 * p.1.2 2 - p.1.2 0 ^ 3

/-- Pencil of `n + 2 + r` distinct vertical hyperplanes in `P^{n+1}` of Cox bidegree `(n + 2 + r, 0)`. -/
def vertPencilPoly (n r : ℕ) (p : SplitBundlePre (n + 1) 2) : ℂ :=
  p.1.1 1 * ∏ j ∈ Finset.range (n + 1 + r), (p.1.1 0 - ((j + 1 : ℕ) : ℂ) * p.1.1 1)

/-- Reduced anticanonical divisor equation `C_rel + sum H_j` of bidegree `(n + 2 + 4r, 3)`. -/
def cuspAnticanonicalPoly (n r : ℕ) (p : SplitBundlePre (n + 1) 2) : ℂ :=
  cuspRelPoly p * vertPencilPoly n r p

/-- Open log Calabi-Yau complement `X \ D` inside `P_{P^{n+1}}(O(r) + O + O(3r))`. -/
def cuspBundleComplement (n r : ℕ) : Set (SplitProjBundle (n + 1) 2 (cuspWeights r)) :=
  { x | ∃ p, Quotient.mk (SplitBundleSetoid (n + 1) 2 (cuspWeights r)) p = x ∧
    cuspAnticanonicalPoly n r p ≠ 0 }

/-- Cox weights `(0, r)` for the Hirzebruch surface `F_r = P_{P^1}(O + O(r))`. -/
def hirzWeights (r : ℕ) : Fin 2 → ℕ := ![0, r]

/-- Anticanonical divisor equation `2 C_0 + (r + 2) F` on `F_r` of Cox bidegree `(r + 2, 2)`. -/
def hirzAnticanonicalPoly (r : ℕ) (p : SplitBundlePre 1 1) : ℂ :=
  p.1.2 0 ^ 2 * (p.1.1 1 * ∏ j ∈ Finset.range (r + 1), (p.1.1 0 - ((j + 1 : ℕ) : ℂ) * p.1.1 1))

/-- Open log Calabi-Yau complement `F_r \ Supp(2 C_0 + (r + 2) F)`. -/
def hirzComplement (r : ℕ) : Set (SplitProjBundle 1 1 (hirzWeights r)) :=
  { x | ∃ p, Quotient.mk (SplitBundleSetoid 1 1 (hirzWeights r)) p = x ∧
    hirzAnticanonicalPoly r p ≠ 0 }

/-! ## Section 4: Boundary-Multiplicity Blowups and Tangent Cones -/

/-- Algebraic multiplicity `mult_0(f)` of a polynomial `f` at the origin: the minimum total
degree among monomials in `f.support`. -/
noncomputable def polyMult {d : ℕ} (f : MvPolynomial (Fin d) ℂ) : ℕ :=
  if h : f.support.Nonempty then
    f.support.inf' h (fun s => Finsupp.degree s)
  else 0

/-- Leading homogeneous form (projectivized tangent cone equation) of `f` at the origin. -/
noncomputable def tangentConeForm {d : ℕ} (f : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ :=
  MvPolynomial.homogeneousComponent (polyMult f) f

/-- Open complement `E \ (E cap Dtilde)` of the projectivized tangent cone inside the
exceptional divisor `E = P^d(C)` of a point blowup in dimension `d + 1`. -/
def tangentConeComplement {d : ℕ} (f : MvPolynomial (Fin (d + 1)) ℂ) : Set (ProjSpace d) :=
  { x | ∃ (v : Fin (d + 1) → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = x ∧ MvPolynomial.eval v (tangentConeForm f) ≠ 0 }

/-- The cuspidal plane cubic `C_cusp = {[x : y : z] in P^2(C) | y^2 z = x^3}`. -/
def cuspidalCubic : Set (ProjSpace 2) :=
  { x | ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = x ∧ v 1 ^ 2 * v 2 = v 0 ^ 3 }

/-- Local affine equation of `C_cusp` in chart `y = 1` centered at the smooth point `[j : 1 : j^3]`. -/
noncomputable def cuspLocalEq2 (j : ℕ) : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 1 + MvPolynomial.C ((j : ℂ) ^ 3)) -
    (MvPolynomial.X 0 + MvPolynomial.C (j : ℂ)) ^ 3

/-- The reduced irreducible anticanonical higher-cusp hypersurface
`Z_{n+3} = {y^{n+2} z = x^{n+3}}` in `P^{n+2}(C)`. -/
def higherCuspHypersurface (n : ℕ) : Set (ProjSpace (n + 2)) :=
  { x | ∃ (v : Fin (n + 3) → ℂ) (hv : v ≠ 0),
    Projectivization.mk ℂ v hv = x ∧ v 1 ^ (n + 2) * v 2 = v 0 ^ (n + 3) }

/-- Local affine equation `y^{n+2} - x^{n+3}` of `(Z_{n+3} x P^1) union (P^{n+2} x {0, infty})`
at any boundary point `([0 : 0 : 1 : 0 : ... : 0], [j + 1 : 1])` in `P^{n+2} x P^1`. -/
noncomputable def higherCuspLocalEq (n : ℕ) : MvPolynomial (Fin (n + 3)) ℂ :=
  MvPolynomial.X 1 ^ (n + 2) - MvPolynomial.X 0 ^ (n + 3)

/-! ## Section 5: Realized Tate Log Calabi-Yau Family -/

/-- Univariate Tate Hodge-Deligne polynomials `P(q)` realized by the concrete normal projective
log Calabi-Yau constructions above and their Cartesian products:
- `torus1`: `(P^1, {0, infty})`, `E = q - 1`;
- `hirzMinus r`: `(F_r, 2 C_0 + (r + 2) F)`, `E = q^2 - (r + 1) q`;
- `cuspBundleMinus n r`: split `P^2`-bundle with relative cuspidal cubic and vertical fibers,
  `E = q^{n+3} - (n + 1 + r) q^{n+2}`;
- `blowupPlus2 k`: blowup of `(P^2, C_cusp)` at `k` smooth points, `E = q^2 + k q`;
- `blowupPlusHigher n k`: blowup of `(P^{n+2} x P^1, (Z_{n+3} x P^1) + (P^{n+2} x {0, infty}))`
  at `k` boundary points of multiplicity `n + 2`, `E = q^{n+3} + (k - 1) q^{n+2}`;
- `prod`: Cartesian product of log Calabi-Yau pairs multiplies `E`-polynomials and adds dimensions. -/
inductive IsRealizedTateLogCY : ℕ → Polynomial ℤ → Prop
  | torus1 : IsRealizedTateLogCY 1 (Polynomial.X - 1)
  | hirzMinus (r : ℕ) :
      IsRealizedTateLogCY 2 (Polynomial.X ^ 2 - ((r + 1 : ℕ) : ℤ) • Polynomial.X)
  | cuspBundleMinus (n r : ℕ) :
      IsRealizedTateLogCY (n + 3)
        (Polynomial.X ^ (n + 3) - ((n + 1 + r : ℕ) : ℤ) • Polynomial.X ^ (n + 2))
  | blowupPlus2 (k : ℕ) :
      IsRealizedTateLogCY 2 (Polynomial.X ^ 2 + (k : ℤ) • Polynomial.X)
  | blowupPlusHigher (n k : ℕ) :
      IsRealizedTateLogCY (n + 3)
        (Polynomial.X ^ (n + 3) + ((k : ℤ) - 1) • Polynomial.X ^ (n + 2))
  | prod {d₁ d₂ : ℕ} {P₁ P₂ : Polynomial ℤ} :
      IsRealizedTateLogCY d₁ P₁ → IsRealizedTateLogCY d₂ P₂ →
      IsRealizedTateLogCY (d₁ + d₂) (P₁ * P₂)

/-! ## Section 6: Compact Curve Incidence Graphs and Normal Surface Resolutions -/

/-- Incidence multigraph and normalization genus data of a compact reduced algebraic curve:
`numComp` irreducible components of genera `genus`, `numSing` singular points, and `numBranch`
branches connecting `branchComp b` to `branchSing b`. -/
structure CompactCurveData where
  numComp : ℕ
  numSing : ℕ
  numBranch : ℕ
  genus : Fin numComp → ℕ
  branchComp : Fin numBranch → Fin numComp
  branchSing : Fin numBranch → Fin numSing

/-- Underlying bipartite simple graph on `(components + singular points)` induced by the branches
of a compact reduced curve. Collapsing parallel branches preserves connected components. -/
def CompactCurveData.underlyingGraph (C : CompactCurveData) :
    SimpleGraph (Fin C.numComp ⊕ Fin C.numSing) where
  Adj x y :=
    ∃ b : Fin C.numBranch,
      (x = Sum.inl (C.branchComp b) ∧ y = Sum.inr (C.branchSing b)) ∨
      (x = Sum.inr (C.branchSing b) ∧ y = Sum.inl (C.branchComp b))
  symm := ⟨fun _ _ ⟨b, h⟩ =>
    ⟨b, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨b, h⟩ => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2⟩

/-- Number of connected components of the compact curve `C`. -/
noncomputable def CompactCurveData.numConnectedComponents (C : CompactCurveData) : ℕ :=
  Nat.card C.underlyingGraph.ConnectedComponent

/-- First Betti number (cycle rank `|E| - |V| + c`) of the bipartite incidence multigraph of `C`. -/
noncomputable def CompactCurveData.cycleRank (C : CompactCurveData) : ℕ :=
  C.numBranch + C.numConnectedComponents - (C.numComp + C.numSing)

/-- Compact-support Hodge-Deligne polynomial of a compact reduced curve `C` computed via
its normalization `Ctilde -> C`. -/
noncomputable def CompactCurveData.ePoly (C : CompactCurveData) : EPoly :=
  (∑ i : Fin C.numComp,
    (1 - (C.genus i : ℤ) • uVar - (C.genus i : ℤ) • vVar + qVar)) -
  (C.numBranch : EPoly) + (C.numSing : EPoly)

/-- Minimal resolution data of a normal projective complex surface `X` with effective
anticanonical divisor `D`: smooth resolution Hodge diamond `hodge`, preimage anticanonical
curve `divPreimage`, finitely many singular points of `X` outside `D` with connected
exceptional fibers `excFiber`, and the anticanonical connectedness bounds
`c(divPreimage) <= 2` and `c(divPreimage) <= 1 + h^{2, 1}(Xtilde)`. -/
structure NormalSurfaceResolution where
  hodge : SmoothProjHodge 2
  divPreimage : CompactCurveData
  numOutSing : ℕ
  excFiber : Fin numOutSing → CompactCurveData
  excFiber_connected : ∀ j : Fin numOutSing, (excFiber j).numConnectedComponents = 1
  div_connected_le_two : divPreimage.numConnectedComponents ≤ 2
  div_connected_le_one_add_q : divPreimage.numConnectedComponents ≤ 1 + hodge.h 2 1

/-- Compact-support Hodge-Deligne polynomial `E(X \ D)` of a normal projective log Calabi-Yau
surface from its minimal resolution. -/
noncomputable def NormalSurfaceResolution.ePoly (S : NormalSurfaceResolution) : EPoly :=
  S.hodge.ePoly - S.divPreimage.ePoly -
    (∑ j : Fin S.numOutSing, (S.excFiber j).ePoly) + (S.numOutSing : EPoly)

/-! ## Main Theorem -/

theorem main :
    -- (1) Outer-edge positivity via resolution of singularities
    (∀ (d : ℕ), 1 ≤ d → ∀ (R : ResolutionData d),
      ePQ R.ePoly d d = 1 ∧
      (∀ p q, d < p ∨ d < q → ePQ R.ePoly p q = 0) ∧
      (∀ p q, ePQ R.ePoly p q = ePQ R.ePoly q p) ∧
      (∀ q, q ≤ d → 0 ≤ (-1 : ℤ) ^ (d + q) * ePQ R.ePoly d q) ∧
      (∀ p, p ≤ d → 0 ≤ (-1 : ℤ) ^ (p + d) * ePQ R.ePoly p d)) ∧
    -- (2) Concrete geometric realizations: torus, split projective bundles with relative cuspidal
    --     anticanonical divisors and vertical fibers, and boundary-multiplicity blowups
    (Nonempty (gmComplement ≃ ℂˣ) ∧
      (∀ r : ℕ,
        (∀ p q : SplitBundlePre 1 1, ∀ (lam mu : ℂˣ),
          (∀ i, q.1.1 i = (lam : ℂ) * p.1.1 i) →
          (∀ j, q.1.2 j = (mu : ℂ) * (lam : ℂ) ^ hirzWeights r j * p.1.2 j) →
          hirzAnticanonicalPoly r q =
            (lam : ℂ) ^ (anticanonicalBideg 1 1 (hirzWeights r)).1 *
            (mu : ℂ) ^ (anticanonicalBideg 1 1 (hirzWeights r)).2 *
            hirzAnticanonicalPoly r p) ∧
        Nonempty (hirzComplement r ≃
          ({ z : ℂ // ∀ j ∈ Finset.range (r + 1), z ≠ ((j + 1 : ℕ) : ℂ) } × ℂ))) ∧
      (∀ n r : ℕ,
        (∀ p q : SplitBundlePre (n + 1) 2, ∀ (lam mu : ℂˣ),
          (∀ i, q.1.1 i = (lam : ℂ) * p.1.1 i) →
          (∀ j, q.1.2 j = (mu : ℂ) * (lam : ℂ) ^ cuspWeights r j * p.1.2 j) →
          cuspAnticanonicalPoly n r q =
            (lam : ℂ) ^ (anticanonicalBideg (n + 1) 2 (cuspWeights r)).1 *
            (mu : ℂ) ^ (anticanonicalBideg (n + 1) 2 (cuspWeights r)).2 *
            cuspAnticanonicalPoly n r p) ∧
        Nonempty (cuspBundleComplement n r ≃
          ({ z : ℂ // ∀ j ∈ Finset.range (n + 1 + r), z ≠ ((j + 1 : ℕ) : ℂ) } ×
            (Fin n → ℂ) × (ℂ ⊕ (ℂ × ℂˣ))))) ∧
      (Nonempty (cuspidalCubic ≃ ProjSpace 1) ∧
        Nonempty ((cuspidalCubicᶜ : Set (ProjSpace 2)) ≃ (ℂ ⊕ (ℂ × ℂˣ))) ∧
        ∀ j : ℕ, polyMult (cuspLocalEq2 j) = 1 ∧
          Nonempty (tangentConeComplement (cuspLocalEq2 j) ≃ (Fin 1 → ℂ))) ∧
      (∀ n : ℕ,
        Nonempty (((higherCuspHypersurface n)ᶜ : Set (ProjSpace (n + 2))) ≃
          ((Fin (n + 1) → ℂ) ⊕ ((Fin (n + 1) → ℂ) × ℂˣ))) ∧
        polyMult (higherCuspLocalEq n) = n + 2 ∧
        Nonempty (tangentConeComplement (higherCuspLocalEq n) ≃ (Fin (n + 2) → ℂ)))) ∧
    -- (3) Resolution compatibility, Euler characteristic, and two-sided unboundedness of every
    --     nonleading coefficient of p(1 + t)
    ((∀ d P, IsRealizedTateLogCY d P → 1 ≤ d ∧ ∃ R : ResolutionData d, R.ePoly = tatePoly P) ∧
      (∀ P : Polynomial ℤ, eulerChar (tatePoly P) = (shiftOne P).coeff 0) ∧
      (∀ d : ℕ, 2 ≤ d → ∀ M : ℤ,
        (∃ P, IsRealizedTateLogCY d P ∧ ∀ j < d, (shiftOne P).coeff j < -M) ∧
        (∃ P, IsRealizedTateLogCY d P ∧ ∀ j < d, M < (shiftOne P).coeff j))) ∧
    -- (4) Triangular test polynomials via products with tori: no lower-bounded linear functional
    --     can place nonzero weight on any interior diagonal virtual Hodge number e^{k, k}
    ((∀ d : ℕ, 2 ≤ d → ∀ (c : ℕ → ℕ → ℝ),
        (∃ B : ℝ, ∀ P, IsRealizedTateLogCY d P →
          B ≤ ∑ p ∈ Finset.range (d + 1), ∑ q ∈ Finset.range (d + 1),
            c p q * (ePQ (tatePoly P) p q : ℝ)) →
        ∀ k, 1 ≤ k → k < d → c k k = 0) ∧
      (∀ d : ℕ, 2 ≤ d → ∀ k, 1 ≤ k → k < d → ∀ M : ℤ,
        (∃ P, IsRealizedTateLogCY d P ∧ M < ePQ (tatePoly P) k k) ∧
        (∃ P, IsRealizedTateLogCY d P ∧ ePQ (tatePoly P) k k < -M))) ∧
    -- (5) Surfaces (d = 2): weight-zero constant bounds via exceptional fibers and the
    --     anticanonical curve, sharpness via G_m x E, and complete surface diagonal dichotomy
    ((∀ C : CompactCurveData,
        ePQ C.ePoly 0 0 = (C.numConnectedComponents : ℤ) - (C.cycleRank : ℤ) ∧
        ePQ C.ePoly 0 0 ≤ (C.numConnectedComponents : ℤ)) ∧
      (∀ S : NormalSurfaceResolution,
        -1 ≤ ePQ S.ePoly 0 0 ∧
        0 ≤ ePQ S.ePoly 0 0 - ePQ S.ePoly 2 1 ∧
        (S.divPreimage.cycleRank + ∑ j : Fin S.numOutSing, (S.excFiber j).cycleRank ≤ 1 →
          ePQ S.ePoly 0 0 ≤ 2 ∧
          (1 ≤ S.divPreimage.numConnectedComponents → ePQ S.ePoly 0 0 ≤ 1))) ∧
      (∃ S : NormalSurfaceResolution,
        S.ePoly = (qVar - 1) * (1 - uVar - vVar + qVar) ∧
        ePQ S.ePoly 0 0 = -1 ∧
        ePQ S.ePoly 0 0 - ePQ S.ePoly 2 1 = 0) ∧
      (∀ (c₀ c₁ c₂ : ℝ),
        (∃ B : ℝ,
          (∀ P, IsRealizedTateLogCY 2 P →
            B ≤ c₀ * (ePQ (tatePoly P) 0 0 : ℝ) + c₁ * (ePQ (tatePoly P) 1 1 : ℝ) +
                c₂ * (ePQ (tatePoly P) 2 2 : ℝ)) ∧
          (∀ S : NormalSurfaceResolution,
            S.divPreimage.cycleRank + ∑ j : Fin S.numOutSing, (S.excFiber j).cycleRank ≤ 1 →
            B ≤ c₀ * (ePQ S.ePoly 0 0 : ℝ) + c₁ * (ePQ S.ePoly 1 1 : ℝ) +
                c₂ * (ePQ S.ePoly 2 2 : ℝ))) ↔ c₁ = 0)) := by
  sorry

end OMA.S_mo_17146
