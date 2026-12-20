import Mathlib

/-!
# Log Kodaira dimension of Brieskorn varieties

Source: https://mathoverflow.net/questions/342471
Credit: @chenyangsu

Question (ZZY).  Is there a formula or estimate for the log Kodaira dimension of the Brieskorn
variety `V_{a_0,...,a_n} := {x_0^{a_0} + ... + x_n^{a_n} = 1} ⊂ ℂ^{n+1}`, `2 ≤ a_0 ≤ ... ≤ a_n`?
In particular, if `a_i ≤ b_i` for all `i`, is the log Kodaira dimension of `V_a` at most the log
Kodaira dimension of `V_b`?

The first part asks for a formula without proposing one; we formalize the precise claim of the
second part (monotonicity), for every `n`, with `2 ≤ a_0 ≤ ... ≤ a_n`, `b_0 ≤ ... ≤ b_n` and
`a_i ≤ b_i`.

## Conventions

* `V_a = Spec A_a`, `A_a = ℂ[x_0,...,x_n] / (f_a)`, `f_a = x_0^{a_0} + ... + x_n^{a_n} - 1`.
  `V_a` is a smooth affine hypersurface of dimension `n`, and its canonical bundle is trivialized
  by the Poincaré residue form `η = dx_1 ∧ ... ∧ dx_n / (∂f_a/∂x_0)`.  So the regular
  `m`-canonical forms on `V_a` are exactly `g · η^{⊗m}` with `g ∈ A_a`.
* Pole order along a valuation.  Let `R` be a discrete valuation ring containing `ℂ`, with
  fraction field `L`, let `ι : A_a → L` be a `ℂ`-algebra map (an `L`-point of `V_a`), and let
  `D_1, ..., D_n` be `ℂ`-derivations of `L` mapping `R` into `R`.  The value of `ι^* η` on
  `(D_1, ..., D_n)` is `η(D) = det (D_i (ι x_j))_{1 ≤ i, j ≤ n} / (a_0 · ι(x_0)^{a_0 - 1})`
  (`residueEval`).  For a divisorial valuation the derivations preserving `R` form a free
  `R`-module of rank `n`, and `g η^m` has a pole of order at most `m` along `R` iff
  `ι(g) · (t · η(D))^m ∈ R` for every `t` in the maximal ideal and every such `D`.
* Log plurigenera.  If `X ⊇ V_a` is a smooth compactification with simple normal crossing
  boundary `Δ`, then `H^0(X, m (K_X + Δ))` consists of the forms `g η^m` with pole order at most
  `m` along every component of `Δ`.  This is the same as asking pole order at most `m` along
  every discrete valuation ring `R` as above whose centre is at infinity (`ι(A_a) ⊄ R`).  The
  local rings of the components of `Δ` are among these `R`.  Conversely, at the centre of
  `R` on `X` take local coordinates with `Δ = {z_1 ⋯ z_k = 0}` and write the form as
  `h (dz_1/z_1 ∧ ... ∧ dz_k/z_k ∧ dz_{k+1} ∧ ... ∧ dz_n)^m` with `h` regular there.  The
  logarithmic derivative `D(y)/y` of a nonzero `y ∈ L` lies in `t^{-1} R` for a uniformizer
  `t`, so the evaluation has pole order at most `m`.  For a non-dominant `ι` the vectors
  `D_i ∘ ι` are tangent to a proper subvariety and `η(D) = 0`, so these impose nothing.
  `IsLogPluricanonical` encodes this, `logForms n a m` is the space of log `m`-canonical forms,
  and `logPlurigenus n a m = dim_ℂ` of it, valued in `ℕ∞`.
* The log Kodaira dimension is `-∞` (here `⊥`) if all log plurigenera `P_m`, `m ≥ 1`, vanish.
  Otherwise it is the least `k` with `P_m = O(m^k)` (Iitaka; this equals the growth order of
  `P_m`).  The value `⊤` would mean no polynomial bound.
-/

namespace OMA.S_mo_342471

open MvPolynomial

/-- The Brieskorn polynomial `x_0^{a_0} + ... + x_n^{a_n} - 1`. -/
noncomputable def brieskornPoly (n : ℕ) (a : Fin (n + 1) → ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
  (∑ i, X i ^ a i) - 1

/-- The coordinate ring `ℂ[V_a] = ℂ[x_0, ..., x_n] / (x_0^{a_0} + ... + x_n^{a_n} - 1)`. -/
abbrev CoordRing (n : ℕ) (a : Fin (n + 1) → ℕ) : Type :=
  MvPolynomial (Fin (n + 1)) ℂ ⧸ Ideal.span {brieskornPoly n a}

/-- The coordinate function `x_i` on `V_a`. -/
noncomputable def coord (n : ℕ) (a : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : CoordRing n a :=
  Ideal.Quotient.mk _ (X i)

/-- The value of the pulled-back residue form `ι^* η`, `η = dx_1 ∧ ... ∧ dx_n / (∂f/∂x_0)`, on the
`n` derivations `D_1, ..., D_n` of `L`. -/
noncomputable def residueEval (n : ℕ) (a : Fin (n + 1) → ℕ) {L : Type} [Field L] [Algebra ℂ L]
    (ι : CoordRing n a →ₐ[ℂ] L) (D : Fin n → Derivation ℂ L L) : L :=
  (Matrix.of fun i j : Fin n => D i (ι (coord n a j.succ))).det /
    ((a 0 : L) * ι (coord n a 0) ^ (a 0 - 1))

/-- `g · η^{⊗m}` has a pole of order at most `m` along every discrete valuation ring at infinity,
i.e. it is a log `m`-canonical form on `V_a`. -/
def IsLogPluricanonical (n : ℕ) (a : Fin (n + 1) → ℕ) (m : ℕ) (g : CoordRing n a) : Prop :=
  ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L] [Algebra R L]
    [IsFractionRing R L] [Algebra ℂ R] [Algebra ℂ L] [IsScalarTower ℂ R L]
    (ι : CoordRing n a →ₐ[ℂ] L),
    (∃ y : CoordRing n a, ι y ∉ (algebraMap R L).range) →
    ∀ D : Fin n → Derivation ℂ L L, (∀ i (r : R), D i (algebraMap R L r) ∈ (algebraMap R L).range) →
    ∀ t ∈ IsLocalRing.maximalIdeal R,
      ι g * (algebraMap R L t * residueEval n a ι D) ^ m ∈ (algebraMap R L).range

/-- The space of log `m`-canonical forms `H^0(X, m (K_X + Δ))`, identified with a subspace of
`ℂ[V_a]` via `g ↦ g η^{⊗m}`. -/
def logForms (n : ℕ) (a : Fin (n + 1) → ℕ) (m : ℕ) : Submodule ℂ (CoordRing n a) where
  carrier := {g | IsLogPluricanonical n a m g}
  add_mem' := by
    intro g h hg hh R L _ _ _ _ _ _ _ _ _ ι hι D hD t ht
    rw [map_add, add_mul]
    exact add_mem (hg R L ι hι D hD t ht) (hh R L ι hι D hD t ht)
  zero_mem' := by
    intro R L _ _ _ _ _ _ _ _ _ ι _ D _ t _
    rw [map_zero, zero_mul]
    exact zero_mem _
  smul_mem' := by
    intro c g hg R L _ _ _ _ _ _ _ _ _ ι hι D hD t ht
    rw [map_smul, Algebra.smul_def, mul_assoc, IsScalarTower.algebraMap_apply ℂ R L]
    exact mul_mem ⟨_, rfl⟩ (hg R L ι hι D hD t ht)

/-- The log plurigenus `P̄_m(V_a) = dim_ℂ H^0(X, m (K_X + Δ))`, as an element of `ℕ∞`. -/
noncomputable def logPlurigenus (n : ℕ) (a : Fin (n + 1) → ℕ) (m : ℕ) : ℕ∞ :=
  Cardinal.toENat (Module.rank ℂ (logForms n a m))

open Classical in
/-- The log Kodaira dimension `κ̄(V_a)`: `⊥ = -∞` if every log plurigenus vanishes, otherwise the
least `k` such that `P̄_m(V_a) = O(m^k)`. -/
noncomputable def logKodairaDim (n : ℕ) (a : Fin (n + 1) → ℕ) : WithBot ℕ∞ :=
  if ∀ m : ℕ, 1 ≤ m → logPlurigenus n a m = 0 then ⊥
  else ((sInf ((fun k : ℕ => (k : ℕ∞)) ''
    {k : ℕ | ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m → logPlurigenus n a m ≤ (C : ℕ∞) * (m : ℕ∞) ^ k}) : ℕ∞) :
      WithBot ℕ∞)

/-- MathOverflow 342471: if `2 ≤ a_0 ≤ ... ≤ a_n`, `b_0 ≤ ... ≤ b_n` and `a_i ≤ b_i` for all
`i`, then `κ̄(V_{a_0,...,a_n}) ≤ κ̄(V_{b_0,...,b_n})`. -/
theorem main : ∀ (n : ℕ) (a b : Fin (n + 1) → ℕ), 2 ≤ a 0 → Monotone a → Monotone b →
    (∀ i, a i ≤ b i) → logKodairaDim n a ≤ logKodairaDim n b := by
  sorry

end OMA.S_mo_342471
