import Mathlib

/-!
# Big and small resolutions of singularities of a 4-fold

Source: https://mathoverflow.net/questions/155482
Credit: @chenyangsu

Original question (IMeasy, MathOverflow 155482):
Suppose we have a projective 4-fold hypersurface X in P^n with ordinary singularities along a
smooth curve C, and suppose that there exists a projective small resolution s : Y -> X. Let
b : Z -> X denote the big resolution obtained by blowing up C. Is it true that b factors
through s?

Mathematical setup and globalization:
Under the transverse ordinary double point convention along the smooth curve C, at every point
of C the completed local ring of X is
  R = k[[x, y, z, w, t]] / (x w - y z),
with singular locus C = V(x, y, z, w) of codimension 3.
Globally, letting Gamma in Z x_X Y be the closure of the graph of the birational map
s^{-1} o b : Z -->> Y (an isomorphism over X \ C), the big resolution b factors through s if
and only if the projection p_Z : Gamma -> Z is an isomorphism. By faithfully flat descent to
the completed local rings at closed points of C (and automatic isomorphism away from C),
global factorization reduces to the completed local chart factorization over Spec R.

Over the completed local ring R:
1. Substituting x |-> a c, y |-> a d, z |-> b c, w |-> b d, t |-> t embeds R into
   k[[a, b, c, d, t]] with exact kernel (x w - y z) and exact image the balanced subring B
   of power series whose nonzero monomials satisfy deg_a + deg_b = deg_c + deg_d.
2. The big resolution Z = Bl_{(x, y, z, w)}(Spec R) is covered by the four standard affine
   blowup chart subrings R_x, R_y, R_z, R_w inside Frac(B).
3. Any projective small modification s : Y -> Spec R is the blowup Bl_f(Spec B) of a nonzero
   finitely generated ideal (f_0, ..., f_r) in B with no exceptional divisors: every rational
   section in the reflexive hull I** has no poles on any affine chart C_i = B[f_j / f_i].
   Without any flatness hypothesis on the small exceptional locus, homogeneous GCD in the UFD
   k[[a, b, c, d, t]] classifies I** as a weight-homogeneous factor times a weight module A_w,
   identifying Y canonically with one of the three two-chart covers (Spec B, Spec B),
   (B[y/x], B[x/y]), or (B[z/x], B[x/z]). Every one of the four big-blowup charts contains a
   target small-blowup chart with exact compatibility on all pairwise overlaps, yielding a
   unique Zariski-local factorization of b through s over Spec B.
4. On the exceptional quadric Q = P^1 x P^1 = {x w = y z} in P^3, normalizing bidegrees by
   dividing out the bihomogeneous GCD shows that any coprime family of bidegree (m, 0) or
   (0, m) forms is base-point-free on all four standard affine charts of Q.
-/

namespace OMA.S_mo_155482

open scoped Classical

section CompletedLocalModel

/-- Ambient 5-variable formal power series ring `k[[x, y, z, w, t]]`. -/
abbrev AmbientSeries (k : Type*) [CommRing k] := MvPowerSeries (Fin 5) k

/-- Auxiliary 5-variable formal power series ring `k[[a, b, c, d, t]]`. -/
abbrev AuxSeries (k : Type*) [CommRing k] := MvPowerSeries (Fin 5) k

/-- Defining equation `x w - y z` of the transverse ordinary double point along the curve `t`. -/
noncomputable def odpEquation (k : Type*) [CommRing k] : AmbientSeries k :=
  MvPowerSeries.X 0 * MvPowerSeries.X 3 - MvPowerSeries.X 1 * MvPowerSeries.X 2

/-- Principal ideal `(x w - y z)` in `k[[x, y, z, w, t]]`. -/
noncomputable def odpIdeal (k : Type*) [CommRing k] : Ideal (AmbientSeries k) :=
  Ideal.span {odpEquation k}

/-- Completed local ring `R = k[[x, y, z, w, t]] / (x w - y z)` at a point of the singular
curve `C = V(x, y, z, w)`. -/
abbrev CompletedODPRing (k : Type*) [CommRing k] :=
  AmbientSeries k ⧸ odpIdeal k

/-- The `G_m`-weight `(e_a + e_b) - (e_c + e_d)` of an exponent vector in `k[[a, b, c, d, t]]`. -/
def monomialWeight (e : Fin 5 →₀ ℕ) : ℤ :=
  ((e 0 + e 1 : ℕ) : ℤ) - ((e 2 + e 3 : ℕ) : ℤ)

/-- Weight-`m` homogeneous formal power series in `k[[a, b, c, d, t]]`. -/
def IsWeightHomogeneous {k : Type*} [CommRing k] (m : ℤ) (f : AuxSeries k) : Prop :=
  ∀ e : Fin 5 →₀ ℕ, MvPowerSeries.coeff e f ≠ 0 → monomialWeight e = m

/-- A formal power series in `k[[a, b, c, d, t]]` is balanced if it has pure weight `0`,
i.e. every nonzero monomial satisfies `e_a + e_b = e_c + e_d`. -/
def IsBalanced {k : Type*} [CommRing k] (f : AuxSeries k) : Prop :=
  IsWeightHomogeneous 0 f

/-- The balanced subring `B` of `k[[a, b, c, d, t]]` consisting of weight-`0` power series. -/
def balancedSubring (k : Type*) [CommRing k] : Subring (AuxSeries k) where
  carrier := {f | IsBalanced f}
  one_mem' e he := by
    rw [MvPowerSeries.coeff_one] at he
    split_ifs at he with h
    · subst h
      simp [monomialWeight]
    · exact absurd rfl he
  zero_mem' e he := absurd (by simp) he
  add_mem' {f g} hf hg e he := by
    rw [map_add] at he
    by_cases h1 : MvPowerSeries.coeff e f = 0
    · exact hg e (by simpa [h1] using he)
    · exact hf e h1
  neg_mem' hf e he := by
    rw [map_neg] at he
    exact hf e (neg_ne_zero.mp he)
  mul_mem' {f g} hf hg e he := by
    rw [MvPowerSeries.coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hp1 : MvPowerSeries.coeff p.1 f ≠ 0 := left_ne_zero_of_mul hne
    have hp2 : MvPowerSeries.coeff p.2 g ≠ 0 := right_ne_zero_of_mul hne
    have hsum : p.1 + p.2 = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hw1 := hf p.1 hp1
    have hw2 := hg p.2 hp2
    rw [← hsum]
    unfold monomialWeight at hw1 hw2 ⊢
    simp only [Finsupp.add_apply, Nat.cast_add]
    omega

/-- Substitution tuple `(a c, a d, b c, b d, t)` in `k[[a, b, c, d, t]]`. -/
noncomputable def substTuple (k : Type*) [CommRing k] : Fin 5 → AuxSeries k
  | 0 => MvPowerSeries.X 0 * MvPowerSeries.X 2
  | 1 => MvPowerSeries.X 0 * MvPowerSeries.X 3
  | 2 => MvPowerSeries.X 1 * MvPowerSeries.X 2
  | 3 => MvPowerSeries.X 1 * MvPowerSeries.X 3
  | 4 => MvPowerSeries.X 4

/-- Formal power series substitution `k[[x, y, z, w, t]] ->+* k[[a, b, c, d, t]]`
sending `x |-> a c`, `y |-> a d`, `z |-> b c`, `w |-> b d`, `t |-> t`. -/
noncomputable def substHom (k : Type*) [CommRing k] : AmbientSeries k →+* AuxSeries k :=
  (MvPowerSeries.substAlgHom (a := substTuple k) (MvPowerSeries.hasSubst_of_constantCoeff_zero
    fun i => by
      fin_cases i <;> simp [substTuple, map_mul, MvPowerSeries.constantCoeff_X])).toRingHom

/-- The five coordinate generators `x = a c`, `y = a d`, `z = b c`, `w = b d`, `t` inside
the balanced subring `B`. -/
noncomputable def balancedCoord (k : Type*) [CommRing k] (i : Fin 5) : balancedSubring k :=
  ⟨substTuple k i, by
    fin_cases i
    · intro e he
      change MvPowerSeries.coeff e (MvPowerSeries.X 0 * MvPowerSeries.X 2 : AuxSeries k) ≠ 0 at he
      rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.coeff_monomial] at he
      split_ifs at he with h
      · subst h; simp [monomialWeight]
      · exact absurd rfl he
    · intro e he
      change MvPowerSeries.coeff e (MvPowerSeries.X 0 * MvPowerSeries.X 3 : AuxSeries k) ≠ 0 at he
      rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.coeff_monomial] at he
      split_ifs at he with h
      · subst h; simp [monomialWeight]
      · exact absurd rfl he
    · intro e he
      change MvPowerSeries.coeff e (MvPowerSeries.X 1 * MvPowerSeries.X 2 : AuxSeries k) ≠ 0 at he
      rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.coeff_monomial] at he
      split_ifs at he with h
      · subst h; simp [monomialWeight]
      · exact absurd rfl he
    · intro e he
      change MvPowerSeries.coeff e (MvPowerSeries.X 1 * MvPowerSeries.X 3 : AuxSeries k) ≠ 0 at he
      rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.coeff_monomial] at he
      split_ifs at he with h
      · subst h; simp [monomialWeight]
      · exact absurd rfl he
    · intro e he
      change MvPowerSeries.coeff e (MvPowerSeries.X 4 : AuxSeries k) ≠ 0 at he
      rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial] at he
      split_ifs at he with h
      · subst h; simp [monomialWeight]
      · exact absurd rfl he⟩

/-- The four generators `x, y, z, w` of the singular locus ideal `I_C = (x, y, z, w)` in `B`. -/
noncomputable def singGen (k : Type*) [CommRing k] (α : Fin 4) : balancedSubring k :=
  balancedCoord k α.castSucc

end CompletedLocalModel

section BlowupCharts

/-- Common fraction field `Frac(B)` of the balanced subring `B`. -/
abbrev FracB (k : Type*) [Field k] := FractionRing (balancedSubring k)

/-- Canonical embedding `B ->+* Frac(B)`. -/
noncomputable abbrev toFracB (k : Type*) [Field k] : balancedSubring k →+* FracB k :=
  algebraMap (balancedSubring k) (FracB k)

/-- The `i`-th affine blowup chart subring `B[f_j / f_i : j in ι] <= Frac(B)`
for a generating family `f : ι -> B`. -/
noncomputable def blowupChart {k : Type*} [Field k] {ι : Type*}
    (f : ι → balancedSubring k) (i : ι) : Subring (FracB k) :=
  (Algebra.adjoin (balancedSubring k)
    (Set.range fun j : ι => toFracB k (f j) / toFracB k (f i))).toSubring

/-- The four standard affine blowup chart subrings `R_x, R_y, R_z, R_w <= Frac(B)` of the
big resolution `Z = Bl_{(x, y, z, w)}(Spec B)`. -/
noncomputable def bigBlowupChart (k : Type*) [Field k] (α : Fin 4) : Subring (FracB k) :=
  blowupChart (singGen k) α

/-- Trivial modification chart pair `(B, B)` inside `Frac(B)`. -/
noncomputable def trivialCharts (k : Type*) [Field k] : Fin 2 → Subring (FracB k) :=
  fun _ => (toFracB k).range

/-- The two affine charts `(B[y/x], B[x/y]) = (B[d/c], B[c/d])` of the small resolution
`Y_+ = Bl_{(x, y)}(Spec B)` inside `Frac(B)`. -/
noncomputable def smallPlusCharts (k : Type*) [Field k] : Fin 2 → Subring (FracB k) :=
  fun a => blowupChart ![singGen k 0, singGen k 1] a

/-- The two affine charts `(B[z/x], B[x/z]) = (B[b/a], B[a/b])` of the small resolution
`Y_- = Bl_{(x, z)}(Spec B)` inside `Frac(B)`. -/
noncomputable def smallMinusCharts (k : Type*) [Field k] : Fin 2 → Subring (FracB k) :=
  fun a => blowupChart ![singGen k 0, singGen k 2] a

/-- Principal localization subring `S[1/g] <= Frac(B)` of a subring `S <= Frac(B)`. -/
noncomputable def localizeSubring {k : Type*} [Field k]
    (S : Subring (FracB k)) (g : FracB k) : Subring (FracB k) :=
  Subring.closure ((S : Set (FracB k)) ∪ {g⁻¹})

/-- Dual fractional ideal `(B :_{Frac B} I)`: elements `q in Frac(B)` with `q * f_i in B`
for every generator `f_i`. -/
def MemDual {k : Type*} [Field k] {ι : Type*}
    (f : ι → balancedSubring k) (q : FracB k) : Prop :=
  ∀ i : ι, q * toFracB k (f i) ∈ (toFracB k).range

/-- Reflexive hull `I** = (B :_{Frac B} (B :_{Frac B} I))`: elements `y in B` having no
codimension-one poles relative to the ideal generated by `f`. -/
def MemReflexiveHull {k : Type*} [Field k] {ι : Type*}
    (f : ι → balancedSubring k) (y : balancedSubring k) : Prop :=
  ∀ q : FracB k, MemDual f q → q * toFracB k y ∈ (toFracB k).range

/-- Absence of exceptional divisors (`no_poles`) for the projective modification `Bl_f(Spec B)`:
every rational section `y` in the reflexive hull `I**` is regular on every affine blowup chart
`C_i = B[f_j / f_i]`, i.e. `y / f_i in C_i`. -/
def HasNoExceptionalDivisors {k : Type*} [Field k] {ι : Type*}
    (f : ι → balancedSubring k) : Prop :=
  ∀ y : balancedSubring k, MemReflexiveHull f y →
    ∀ i : ι, toFracB k y / toFracB k (f i) ∈ blowupChart f i

/-- Two affine chart covers inside `Frac(B)` (namely `{blowupChart f i}` and `{W 0, W 1}`)
glue to the exact same birational scheme over `Spec B`: they admit a common principal Zariski
refinement with identical localized subrings in `Frac(B)`. -/
def SameBirationalCover {k : Type*} [Field k] {r : ℕ}
    (f : Fin (r + 1) → balancedSubring k) (W : Fin 2 → Subring (FracB k)) : Prop :=
  ∃ (h : ∀ a : Fin 2, Fin (r + 1) → W a)
    (u : ∀ i : Fin (r + 1), Fin 2 → blowupChart f i),
    (∀ a, Ideal.span (Set.range (h a)) = ⊤) ∧
    (∀ i, Ideal.span (Set.range (u i)) = ⊤) ∧
    (∀ a i, (h a i).1 ≠ 0) ∧
    (∀ i a, (u i a).1 ≠ 0) ∧
    (∀ a i, localizeSubring (blowupChart f i) (u i a).1 = localizeSubring (W a) (h a i).1)

/-- A ring homomorphism `psi : S ->+* T` between subrings of `Frac(B)` containing `B` fixes `B`
if it acts as the identity on `toFracB k b` for every `b : B`. -/
def FixesBase {k : Type*} [Field k] {S T : Subring (FracB k)}
    (hS : (toFracB k).range ≤ S) (hT : (toFracB k).range ≤ T) (psi : S →+* T) : Prop :=
  ∀ b : balancedSubring k,
    psi ⟨toFracB k b, hS ⟨b, rfl⟩⟩ = ⟨toFracB k b, hT ⟨b, rfl⟩⟩

end BlowupCharts

section ExceptionalQuadric

/-- A polynomial in `k[a, b, c, d]` is bihomogeneous of bidegree `(d1, d2)` on
`Q = P^1_{[a:b]} x P^1_{[c:d]}` if every nonzero monomial satisfies `e_a + e_b = d1` and
`e_c + e_d = d2`. -/
def IsBihomogeneous {k : Type*} [CommRing k] (d1 d2 : ℕ) (p : MvPolynomial (Fin 4) k) : Prop :=
  ∀ e : Fin 4 →₀ ℕ, MvPolynomial.coeff e p ≠ 0 → e 0 + e 1 = d1 ∧ e 2 + e 3 = d2

/-- Dehomogenization of a polynomial in `k[a, b, c, d]` onto each of the four standard affine
charts of `Q = P^1_{[a:b]} x P^1_{[c:d]}`:
`0`: `(a=1, c=1)`, `1`: `(a=1, d=1)`, `2`: `(b=1, c=1)`, `3`: `(b=1, d=1)`. -/
noncomputable def quadricChartDehomog (k : Type*) [CommRing k] (α : Fin 4) :
    MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 2) k :=
  match α with
  | 0 => MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 0, 1, MvPolynomial.X 1]
  | 1 => MvPolynomial.eval₂Hom MvPolynomial.C ![1, MvPolynomial.X 0, MvPolynomial.X 1, 1]
  | 2 => MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 1, 1, MvPolynomial.X 1]
  | 3 => MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 1, MvPolynomial.X 1, 1]

end ExceptionalQuadric

/-- Main theorem (MathOverflow 155482): Over any field `k`, the completed local ring
`R = k[[x, y, z, w, t]] / (x w - y z)` of a 4-fold with transverse ordinary double points along
a smooth curve `C = V(x, y, z, w)` identifies with the balanced subring `B <= k[[a, b, c, d, t]]`,
and the big resolution `Z = Bl_C(Spec R)` uniquely factors through every projective small
modification `s : Y -> Spec R` (with no exceptional divisors and no flatness hypothesis).
Moreover, on the exceptional quadric `Q = P^1 x P^1`, normalizing bidegrees to `(m, 0)` or
`(0, m)` yields a base-point-free morphism on all four affine charts of `Q`. -/
theorem main :
    ∀ (k : Type) [Field k],
      -- (1) Exact kernel and image of the balanced substitution `k[[x, y, z, w, t]] -> k[[a, b, c, d, t]]`
      --     inducing `k[[x, y, z, w, t]] / (x w - y z) ≃+* B`.
      (RingHom.ker (substHom k) = odpIdeal k ∧
        RingHom.range (substHom k) = balancedSubring k ∧
        ∃ e : CompletedODPRing k ≃+* balancedSubring k,
          ∀ i : Fin 5, e (Ideal.Quotient.mk (odpIdeal k) (MvPowerSeries.X i)) = balancedCoord k i) ∧
      -- (2) Projective factorization: for every projective small modification `Bl_f(Spec B)`
      --     having no exceptional divisors (`HasNoExceptionalDivisors f`), `Y` is canonically
      --     isomorphic over `Spec B` to one of the three two-chart covers `(B, B)`,
      --     `(B[y/x], B[x/y])`, or `(B[z/x], B[x/z])`, and the big blowup `Z = Bl_{(x,y,z,w)}`
      --     factors uniquely through `Y` on all four standard charts and all pairwise overlaps.
      (∀ (r : ℕ) (f : Fin (r + 1) → balancedSubring k),
        (∀ i, f i ≠ 0) →
        HasNoExceptionalDivisors f →
        ∃ (W : Fin 2 → Subring (FracB k)) (τ : Fin 4 → Fin 2),
          (W = trivialCharts k ∨ W = smallPlusCharts k ∨ W = smallMinusCharts k) ∧
          SameBirationalCover f W ∧
          (∀ α : Fin 4, W (τ α) ≤ bigBlowupChart k α) ∧
          (∀ α β : Fin 4,
            W (τ α) ⊔ W (τ β) ≤ bigBlowupChart k α ⊔ bigBlowupChart k β) ∧
          (∀ α : Fin 4,
            ∃ g : Fin (r + 1) → bigBlowupChart k α,
              Ideal.span (Set.range g) = ⊤ ∧
              (∀ i, (g i).1 ≠ 0) ∧
              (∀ i, blowupChart f i ≤ localizeSubring (bigBlowupChart k α) (g i).1) ∧
              (∀ (i : Fin (r + 1))
                (hS : (toFracB k).range ≤ blowupChart f i)
                (hT : (toFracB k).range ≤ localizeSubring (bigBlowupChart k α) (g i).1)
                (psi : blowupChart f i →+* localizeSubring (bigBlowupChart k α) (g i).1),
                FixesBase hS hT psi →
                ∀ x : blowupChart f i, (psi x : FracB k) = x.1))) ∧
      -- (3) Direct geometric bidegree normalization on the exceptional quadric `Q = P^1 x P^1`:
      --     any coprime family of bihomogeneous forms of bidegree `(m, 0)` or `(0, m)` is
      --     base-point-free on all four standard affine charts of `Q`.
      (∀ (r m : ℕ) (q : Fin (r + 1) → MvPolynomial (Fin 4) k),
        (∃ i, q i ≠ 0) →
        (∀ p : MvPolynomial (Fin 4) k, Prime p → ∃ i, ¬ p ∣ q i) →
        ((∀ i, IsBihomogeneous m 0 (q i)) ∨ (∀ i, IsBihomogeneous 0 m (q i))) →
        ∀ α : Fin 4, Ideal.span (Set.range fun i => quadricChartDehomog k α (q i)) = ⊤) := by
  sorry

end OMA.S_mo_155482
