import Mathlib

/-!
# Automorphisms of a neighborhood of a negative curve

Source: https://mathoverflow.net/questions/335828
Credit: @chenyangsu (two-chart model and dimension count; blueprint discussion with @Cameron-Lyons)

The question (Alan Muniz): let `X` be a smooth complex surface and `C ⊂ X` a smooth rational
curve with negative self-intersection. Is there a known description of the automorphisms of an
infinitesimal neighbourhood of `C` in `X`? As the question notes, by Grauert's theorem such a
neighbourhood is the same as the infinitesimal neighbourhood of the zero section of the normal
bundle of `C`. The question has no answers on MathOverflow and asks for a description, so this
file states one precise answer: the dimension of the Lie algebra of infinitesimal automorphisms.

## Model

Write `C² = -n` with `n ≥ 1`, so the normal bundle is `O(-n)` on `ℙ¹` and the conormal sheaf
`I/I²` is `O(n)`. The `k`-th infinitesimal neighbourhood `C_k` is the closed subscheme of the
total space of `O(-n)` cut out by `I^(k+1)` (`k = 0` gives `C ≅ ℙ¹` itself). It is covered by two
affine charts, both with coordinate ring `Chart k = ℂ[x, y]/(y^(k+1))`:

* on `U₀` the coordinates are `x = z` (base) and `y = u` (fibre);
* on `U∞` the coordinates are `x = w` (base) and `y = v` (fibre).

They are glued over `U₀ ∩ U∞`, with ring `Overlap k = ℂ[z, u, z']/(z z' - 1, u^(k+1))`
(so `z' = z⁻¹`), by `w = z⁻¹` and `v = zⁿ u`. With this gluing the functions on `C_1` that are
linear in the fibre coordinate are the `c(z) u` with `deg c ≤ n`, so they form an
`(n+1)`-dimensional space `H⁰(O(n))`, as they should for the conormal sheaf of a `(-n)`-curve.

* `restrict0 k : Chart k → Overlap k` is `x ↦ z`, `y ↦ u` (restriction from `U₀`).
* `restrictInf n k : Chart k → Overlap k` is `x ↦ z'`, `y ↦ zⁿ u` (restriction from `U∞`).

## Infinitesimal automorphisms

A global vector field on `C_k` (a global derivation of its structure sheaf, i.e. an element of
`H⁰(C_k, T_{C_k})`, the Lie algebra of the algebraic group `Aut(C_k)`) is a triple
`(D₀, D∞, E)` of `ℂ`-derivations of the coordinate rings of `U₀`, `U∞` and `U₀ ∩ U∞` that agree
under restriction: `E ∘ restrict0 = restrict0 ∘ D₀` and `E ∘ restrictInf = restrictInf ∘ D∞`.
This is the sheaf condition for the cover `{U₀, U∞}`; `E` is determined by `D₀` because the
overlap ring is the localisation of `Chart k` at `z`. These triples form the `ℂ`-subspace
`globalVectorFields n k`.

## Statement

For every `n ≥ 1` and every `k ≥ 0`, the space of global vector fields on the `k`-th
infinitesimal neighbourhood of a smooth rational curve of self-intersection `-n` has dimension
`n k² + 4 k + 3`. (Since `Aut(C_k)` is an algebraic group over a field of characteristic zero,
this is also the dimension of the automorphism group. For `k = 0` it is `3 = dim PGL₂(ℂ)`;
for `k = 1` it is `n + 7`.) The statement uses `Module.rank`, so it also asserts that the space
is finite-dimensional.
-/

namespace OMA.S_mo_335828

open MvPolynomial

/-- Coordinate ring `ℂ[x, y]/(y^(k+1))` of either affine chart of the `k`-th infinitesimal
neighbourhood; `x = X 0` is the base coordinate and `y = X 1` the fibre coordinate. -/
abbrev Chart (k : ℕ) : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {(X 1 : MvPolynomial (Fin 2) ℂ) ^ (k + 1)}

/-- Coordinate ring `ℂ[z, u, z']/(z z' - 1, u^(k+1))` of the overlap `U₀ ∩ U∞`, with
`z = X 0`, `u = X 1`, `z' = X 2 = z⁻¹`. -/
abbrev Overlap (k : ℕ) : Type :=
  MvPolynomial (Fin 3) ℂ ⧸
    Ideal.span {(X 0 * X 2 - 1 : MvPolynomial (Fin 3) ℂ), X 1 ^ (k + 1)}

/-- Restriction from the chart `U₀` (coordinates `z, u`) to the overlap: `x ↦ z`, `y ↦ u`. -/
noncomputable def restrict0 (k : ℕ) : Chart k →ₐ[ℂ] Overlap k :=
  Ideal.Quotient.liftₐ _
    (aeval ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)])
    (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      have h : (Ideal.Quotient.mk (Ideal.span {(X 0 * X 2 - 1 : MvPolynomial (Fin 3) ℂ),
          X 1 ^ (k + 1)})) (X 1 ^ (k + 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← map_pow, h, mul_zero])

/-- Restriction from the chart `U∞` (coordinates `w, v`) to the overlap:
`x ↦ z' = z⁻¹`, `y ↦ zⁿ u`. This gluing makes the normal bundle `O(-n)`. -/
noncomputable def restrictInf (n k : ℕ) : Chart k →ₐ[ℂ] Overlap k :=
  Ideal.Quotient.liftₐ _
    (aeval ![Ideal.Quotient.mk _ (X 2), Ideal.Quotient.mk _ (X 0) ^ n * Ideal.Quotient.mk _ (X 1)])
    (by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      have h : (Ideal.Quotient.mk (Ideal.span {(X 0 * X 2 - 1 : MvPolynomial (Fin 3) ℂ),
          X 1 ^ (k + 1)})) (X 1 ^ (k + 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      rw [map_mul, map_pow, aeval_X]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [mul_pow, ← map_pow _ (X 1), h, mul_zero, mul_zero])

/-- Global vector fields on the `k`-th infinitesimal neighbourhood: triples `(D₀, D∞, E)` of
derivations on `U₀`, `U∞` and `U₀ ∩ U∞` compatible with both restriction maps. -/
def globalVectorFields (n k : ℕ) :
    Submodule ℂ (Derivation ℂ (Chart k) (Chart k) × Derivation ℂ (Chart k) (Chart k) ×
      Derivation ℂ (Overlap k) (Overlap k)) where
  carrier := {t | ∀ a : Chart k, t.2.2 (restrict0 k a) = restrict0 k (t.1 a) ∧
      t.2.2 (restrictInf n k a) = restrictInf n k (t.2.1 a)}
  add_mem' := by
    intro s t hs ht a
    simp [(hs a).1, (ht a).1, (hs a).2, (ht a).2]
  zero_mem' := by
    intro a
    simp
  smul_mem' := by
    intro c t ht a
    simp [(ht a).1, (ht a).2]

/-- For a smooth rational curve with self-intersection `-n` (`n ≥ 1`), the Lie algebra of
infinitesimal automorphisms of its `k`-th infinitesimal neighbourhood has dimension
`n k² + 4 k + 3`. -/
theorem main : ∀ n k : ℕ, 1 ≤ n →
    Module.rank ℂ (globalVectorFields n k) = ((n * k ^ 2 + 4 * k + 3 : ℕ) : Cardinal) := by
  sorry

end OMA.S_mo_335828
