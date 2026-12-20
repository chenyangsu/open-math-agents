import Mathlib

/-!
# A question on surfaces in $\mathbb{P}^4$

Source: https://mathoverflow.net/questions/300116
Credit: @chenyangsu (formalization), following the blueprint of @samuelmichelich.

The question recalls the theorem of Ellingsrud and Peskine (there is an integer `d₀` such that
every smooth surface in `ℙ⁴` of degree `d > d₀` is of general type), the explicit bound
`d₀ = 52` of Decker and Schreyer, the existence of smooth non-general-type surfaces in `ℙ⁴` of
degree 15, and asks about the belief that the optimal bound is `d₀ = 15`.  The precise
mathematical claim behind the question is therefore the conjecture

  *every smooth complex projective surface in `ℙ⁴` of degree `d > 15` is of general type.*

This conjecture is open: the 2026 survey of Abo, Ranestad and Schreyer,
*Non-general type surfaces in P4, an update* (arXiv:2607.16753), Problem 9.4, still asks to
find a smooth non-general-type surface in `ℙ⁴` of degree bigger than 15.

## Conventions

We work over `ℂ`, with homogeneous coordinates `x₀, …, x₄`, i.e. in the polynomial ring
`R = ℂ[x₀, …, x₄] = MvPolynomial (Fin 5) ℂ`.

* **Surface.**  A smooth surface `S ⊆ ℙ⁴` is irreducible (two surfaces in `ℙ⁴` always meet,
  and a point on two components is singular), so it is encoded by its homogeneous vanishing
  ideal `P = I(S)`: a homogeneous prime ideal of `R` with `dim R/P = 3` (Krull dimension of
  the homogeneous coordinate ring of a surface).  The points of `S` are the lines through the
  nonzero vectors `v ∈ ℂ⁵` with `f v = 0` for every `f ∈ P` (all our conditions at `v` are
  invariant under scaling `v`, so we quantify over such vectors).  By the projective
  Nullstellensatz `I(V(P)) = P`, so `P` determines `S` and conversely.
* **Smooth.**  Jacobian criterion on the affine cone (a 3-fold in `ℂ⁵`, codimension 2, smooth
  away from the vertex exactly when `S` is smooth): at every point `v` of the cone with `v ≠ 0`,
  the gradients `(∂f/∂xᵢ (v))ᵢ` of the `f ∈ P` span a 2-dimensional subspace of `ℂ⁵`.
* **Degree.**  Via the Hilbert function `h(n) = dim_ℂ (R/P)ₙ`, computed as the dimension of the
  image of the degree-`n` homogeneous polynomials in `R/P`.  For a projective surface of degree
  `d`, the Hilbert polynomial is `(d/2) n² + O(n)`, so `S` has degree `d` iff
  `h(n) / n² → d / 2`.
* **Function field.**  `K = ℂ(S)` is the subfield of `Frac(R/P)` generated over `ℂ` by the
  ratios `xᵢ / xⱼ` (a ratio with `xⱼ ∈ P` is `0` in the field, which is harmless).
* **Local rings.**  For a point `v` of `S`, `𝒪_{S,v} ⊆ K` is the set of ratios `f / g` with
  `f, g` homogeneous of the same degree and `g v ≠ 0` (Hartshorne, I.3).
* **Pluricanonical forms.**  `Der_ℂ(K, K)` is a 2-dimensional `K`-vector space, dual to
  `Ω_{K/ℂ}`.  A rational `m`-canonical form (a rational section of `K_S^{⊗m}`) is the same as a
  map `ω` from pairs `D = (D₀, D₁)` of derivations to `K` with
  `ω (A • D) = (det A)^m * ω D` for all `2 × 2` matrices `A` over `K`.  Such a form is regular at
  a smooth point `v` iff `ω D ∈ 𝒪_{S,v}` for all pairs of derivations of `K` preserving
  `𝒪_{S,v}` (these are the derivations of `𝒪_{S,v}`, a free module with basis `∂/∂s, ∂/∂t` for a
  regular system of parameters `s, t`, and `ω = ω(∂/∂s, ∂/∂t) (ds ∧ dt)^{⊗m}`).  Hence the
  forms regular at every point of `S` form the space `H⁰(S, K_S^{⊗m})`, whose dimension is the
  plurigenus `P_m(S)`.
* **General type.**  Kodaira dimension 2, i.e. `limsup P_m / m² > 0`: there is `c > 0` such
  that `P_m ≥ c m²` for infinitely many `m`.  We phrase `P_m ≥ n` as the existence of `n`
  `ℂ`-linearly independent regular `m`-canonical forms.
-/

namespace OMA.S_mo_300116

open MvPolynomial Filter Topology

/-- Homogeneous coordinate ring of `ℙ⁴` over `ℂ`. -/
abbrev PolyRing := MvPolynomial (Fin 5) ℂ

/-- The field of fractions of the homogeneous coordinate ring `R/P`. -/
abbrev FracField (P : Ideal PolyRing) [P.IsPrime] := FractionRing (PolyRing ⧸ P)

/-- The class of `f / g` in `Frac(R/P)`. -/
noncomputable def ratio (P : Ideal PolyRing) [P.IsPrime] (f g : PolyRing) : FracField P :=
  algebraMap (PolyRing ⧸ P) (FracField P) (Ideal.Quotient.mk P f) /
    algebraMap (PolyRing ⧸ P) (FracField P) (Ideal.Quotient.mk P g)

/-- The function field `ℂ(S)`: generated over `ℂ` by the ratios `xᵢ / xⱼ`. -/
noncomputable def RatFnField (P : Ideal PolyRing) [P.IsPrime] : IntermediateField ℂ (FracField P) :=
  IntermediateField.adjoin ℂ (Set.range fun ij : Fin 5 × Fin 5 => ratio P (X ij.1) (X ij.2))

/-- `v ∈ ℂ⁵` is a nonzero vector on the affine cone over `S = V(P)`, i.e. `[v] ∈ S`. -/
def IsPointOf (P : Ideal PolyRing) (v : Fin 5 → ℂ) : Prop :=
  v ≠ 0 ∧ ∀ f ∈ P, eval v f = 0

/-- `S = V(P)` is a smooth surface in `ℙ⁴` with homogeneous ideal `P`. -/
def IsSmoothSurface (P : Ideal PolyRing) [P.IsPrime] : Prop :=
  (∀ f ∈ P, ∀ n : ℕ, homogeneousComponent n f ∈ P) ∧
  ringKrullDim (PolyRing ⧸ P) = 3 ∧
  ∀ v : Fin 5 → ℂ, IsPointOf P v →
    Module.finrank ℂ
      (Submodule.span ℂ {w : Fin 5 → ℂ | ∃ f ∈ P, w = fun i => eval v (pderiv i f)}) = 2

/-- Hilbert function `h(n) = dim_ℂ (R/P)ₙ`. -/
noncomputable def hilbertFunction (P : Ideal PolyRing) (n : ℕ) : ℕ :=
  Module.finrank ℂ
    (Submodule.map (Ideal.Quotient.mkₐ ℂ P).toLinearMap (homogeneousSubmodule (Fin 5) ℂ n))

/-- `S = V(P)` has degree `d`: its Hilbert function is `(d/2) n² + o(n²)`. -/
def HasDegree (P : Ideal PolyRing) (d : ℕ) : Prop :=
  Tendsto (fun n : ℕ => (hilbertFunction P n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 ((d : ℝ) / 2))

/-- The local ring `𝒪_{S,v} ⊆ ℂ(S)`: ratios `f / g` of homogeneous polynomials of the same
degree with `g v ≠ 0`. -/
def localRingAt (P : Ideal PolyRing) [P.IsPrime] (v : Fin 5 → ℂ) : Set (RatFnField P) :=
  {z | ∃ (n : ℕ) (f g : PolyRing), f.IsHomogeneous n ∧ g.IsHomogeneous n ∧ eval v g ≠ 0 ∧
    (z : FracField P) = ratio P f g}

/-- Pairs of `ℂ`-derivations of the function field. -/
abbrev DerPair (P : Ideal PolyRing) [P.IsPrime] :=
  Fin 2 → Derivation ℂ (RatFnField P) (RatFnField P)

set_option synthInstance.maxHeartbeats 400000 in
/-- `ω` is a rational `m`-canonical form: `ω (A • D) = (det A)^m * ω D`. -/
def IsPluricanonical (P : Ideal PolyRing) [P.IsPrime] (m : ℕ)
    (ω : DerPair P → RatFnField P) : Prop :=
  ∀ (D : DerPair P) (A : Matrix (Fin 2) (Fin 2) (RatFnField P)),
    ω (fun i => ∑ j, A i j • D j) = A.det ^ m * ω D

/-- `ω` is regular at the point `[v]`: it takes values in `𝒪_{S,v}` on pairs of derivations
preserving `𝒪_{S,v}`. -/
def IsRegularAt (P : Ideal PolyRing) [P.IsPrime] (v : Fin 5 → ℂ)
    (ω : DerPair P → RatFnField P) : Prop :=
  ∀ D : DerPair P, (∀ i, ∀ z ∈ localRingAt P v, D i z ∈ localRingAt P v) → ω D ∈ localRingAt P v

/-- `ω ∈ H⁰(S, K_S^{⊗m})`. -/
def IsRegularPluricanonical (P : Ideal PolyRing) [P.IsPrime] (m : ℕ)
    (ω : DerPair P → RatFnField P) : Prop :=
  IsPluricanonical P m ω ∧ ∀ v : Fin 5 → ℂ, IsPointOf P v → IsRegularAt P v ω

/-- `S` is of general type: `P_m(S) ≥ c m²` for some `c > 0` and infinitely many `m`. -/
def IsGeneralType (P : Ideal PolyRing) [P.IsPrime] : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ (n : ℕ) (ω : Fin n → DerPair P → RatFnField P),
    LinearIndependent ℂ ω ∧ (∀ i, IsRegularPluricanonical P m (ω i)) ∧ c * (m : ℝ) ^ 2 ≤ n

/-- Conjectured optimal Ellingsrud-Peskine bound `d₀ = 15`: every smooth surface in `ℙ⁴` of
degree `d > 15` is of general type. -/
theorem main : ∀ (P : Ideal PolyRing) [P.IsPrime] (d : ℕ),
    IsSmoothSurface P → HasDegree P d → 15 < d → IsGeneralType P := by
  sorry

end OMA.S_mo_300116
