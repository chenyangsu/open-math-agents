import Mathlib

/-!
# Level p characteristic 2 modular forms and thetas

Source: https://mathoverflow.net/questions/121506, asked by Paul Monsky.
Credit: @chenyangsu

Fix an odd prime `p`. Monsky shows for `p = 3, 5, 7, 11` that an element `f` of `ℤ/2[[x]]`
lies in the ring `A` of level `p` characteristic 2 modular power series if and only if
`f(x^p)` lies in the ring `B'` built from characteristic 2 theta series, and asks to what
extent this generalizes. His first edit states the expected answer: always yes. That is
the statement below, for every odd prime `p`.

Conventions, following the definitions in the edits of the question.

* `A` (section THE RING A): the mod 2 reductions of all elements of `ℤ[[x]]` that are Fourier
  expansions of modular forms, of arbitrary weight, for `Γ₀(p)`. The cusp at infinity of
  `Γ₀(p)` has width one, so the Fourier expansion is `UpperHalfPlane.qExpansion 1` and
  `x = q = exp(2πiτ)`. The weight ranges over `ℤ`; odd and negative weights only add the
  zero form, which weight `0` already gives. `A` is taken literally as this set of
  reductions (Monsky shows it is already closed under sums and products).
* `[i]` for `i` prime to `p`: the sum of `x^(n^2)` over all integers `n ≡ i (mod p)`,
  reduced mod 2. Coefficient `e` is the number of such `n` with `n^2 = e`, cast to `ZMod 2`.
* `B'` (section THE RING B'): `L` is the quotient of `(ℤ/p)ˣ` by `{1, -1}`, and `P` is the
  polynomial ring over `ℤ/2` in variables `x_i`, `i ∈ L`. `P` is graded by `ℤ/p` with
  `deg x_i = i^2`, and `m ∈ L` acts by `x_i ↦ x_(m i)`. `P'` is the set of `L`-stable
  elements of degree `0` (all monomials have weighted degree `0` in `ℤ/p`), and `B'` is the
  image of `P'` under the homomorphism `P → ℤ/2[[x]]` sending `x_i` to `[i]`. The square of
  a class in `L` and the theta series of a class are computed from a representative
  (`Quotient.out`); both do not depend on the choice since `(-u)^2 = u^2` and `[-i] = [i]`.
* `f(x^p)` is `PowerSeries.expand p`.
-/

namespace OMA.S_mo_121506

open MvPolynomial

/-- Monsky's `L`: the quotient of `(ℤ/p)ˣ` by `{1, -1}`. -/
abbrev L (p : ℕ) : Type := (ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)

/-- The `ℤ/p`-degree `i^2` of the variable `x_i`, computed from a representative of `i`. -/
noncomputable def sqClass (p : ℕ) (i : L p) : ZMod p :=
  ((Quotient.out i : (ZMod p)ˣ) : ZMod p) ^ 2

/-- The characteristic 2 theta series `[i]`: the mod 2 reduction of the sum of `x^(n^2)`
over all integers `n` congruent to `i` mod `p`. -/
noncomputable def theta (p : ℕ) (i : ZMod p) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun e => ((Set.ncard {n : ℤ | (n : ZMod p) = i ∧ n ^ 2 = (e : ℤ)} : ℕ) : ZMod 2)

/-- The theta series `[i]` attached to a class `i ∈ L`, computed from a representative. -/
noncomputable def thetaL (p : ℕ) (i : L p) : PowerSeries (ZMod 2) :=
  theta p ((Quotient.out i : (ZMod p)ˣ) : ZMod p)

/-- Monsky's ring `A` of level `p` characteristic 2 modular power series: mod 2 reductions
of integral Fourier expansions at infinity of modular forms of any weight for `Γ₀(p)`. -/
def ringA (p : ℕ) : Set (PowerSeries (ZMod 2)) :=
  {f | ∃ (k : ℤ) (F : ModularForm (↑(CongruenceSubgroup.Gamma0 p)) k) (g : PowerSeries ℤ),
    PowerSeries.map (Int.castRingHom ℂ) g = UpperHalfPlane.qExpansion 1 F ∧
    PowerSeries.map (Int.castRingHom (ZMod 2)) g = f}

/-- Monsky's ring `B'`: the image under `x_i ↦ [i]` of the `L`-stable elements of `ℤ/p`-degree
`0` in the polynomial ring over `ℤ/2` in variables indexed by `L`. -/
def ringB' (p : ℕ) : Set (PowerSeries (ZMod 2)) :=
  {h | ∃ P : MvPolynomial (L p) (ZMod 2),
    IsWeightedHomogeneous (sqClass p) P 0 ∧
    (∀ m : L p, rename (fun i => m * i) P = P) ∧
    aeval (thetaL p) P = h}

/-- Monsky's conjecture: for every odd prime `p`, `f ∈ A` if and only if `f(x^p) ∈ B'`. -/
theorem main :
    ∀ (p : ℕ) (hp : p.Prime), p ≠ 2 →
      ∀ f : PowerSeries (ZMod 2), f ∈ ringA p ↔ PowerSeries.expand p hp.ne_zero f ∈ ringB' p := by
  sorry

end OMA.S_mo_121506
