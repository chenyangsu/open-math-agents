import Mathlib

/-!
# Transferring addition and multiplication over finite fields to Z

Source: https://mathoverflow.net/questions/132059
Credit: @chenyangsu (building on the blueprint of @PianothShaveck, note #2442808)

The question asks to what extent representing addition and multiplication via matrices and
representation theory over finite fields, combined with a finite-field-to-Z transfer or
limiting principle, can inform the interplay between addition and multiplication over Z.

We formalize both the exact positive scope and the sharp global obstruction of this paradigm:
1. Uniform 3-register SL_3 shear compilation (Ben-Or-Cleve / Steinberg relations):
   Every multivariate integer polynomial P in Z[x_0, ..., x_{k-1}] compiles uniformly into a
   single word w of elementary 3x3 transvections (each parametrized only by an integer scalar
   or a single signed variable ± x_m) whose matrix product over every commutative ring R at
   every point x : Fin k -> R equals Matrix.transvection 0 2 (MvPolynomial.aeval x P) and has
   determinant 1. Thus arbitrary combinations of addition and multiplication reduce uniformly
   to pure matrix multiplication in SL_3.
2. Exact finite-field permutation character:
   Over every finite field F, the permutation character of the defining action of SL_3(F) on
   F^3 (the fixed-point count |{v : Fin 3 -> F | M *ᵥ v = v}|) evaluated at evalWord F w x
   equals |F|^3 when P(x) = 0 in F and |F|^2 when P(x) != 0 in F.
3. Quantitative finite-domain transfer and limiting universal-identity transfer:
   (a) For every finite test set S of integer points and every prime p strictly exceeding
       sup_{x in S} |P(x)|, an element x in S is an integer zero of P if and only if the
       mod-p permutation character equals p^3.
   (b) Globally, P = 0 as a polynomial in Z[x_0, ..., x_{k-1}] if and only if for infinitely
       many primes p the mod-p permutation character equals p^3 at every x in (ZMod p)^k.
4. Sharp obstruction to existential (local-to-global) transfer:
   In contrast, existential zero detection fails to transfer from finite fields to Z even
   across all finite fields simultaneously: there exists P in Z[x_0] with no integer root
   such that for every shear word w uniformly representing P and every finite field F, there
   is a point x in F where the permutation character attains |F|^3.
-/

namespace OMA.S_mo_132059

/-- An atomic parameter for an elementary shear: either an integer scalar or a single
signed variable. -/
inductive ShearAtom (k : ℕ) where
  | const (c : ℤ)
  | posVar (m : Fin k)
  | negVar (m : Fin k)

/-- Evaluation of an atomic shear parameter at `x : Fin k → R` in any commutative ring `R`. -/
def evalAtom {R : Type} [CommRing R] {k : ℕ} (x : Fin k → R) : ShearAtom k → R
  | .const c => (c : R)
  | .posVar m => x m
  | .negVar m => -(x m)

/-- An elementary 3-register shear `I + a * e_{src, dst}` with distinct registers `src ≠ dst`
and an atomic parameter `param`. -/
structure ElemShear (k : ℕ) where
  src : Fin 3
  dst : Fin 3
  ne : src ≠ dst
  param : ShearAtom k

/-- A finite word of elementary 3-register shears. -/
abbrev ShearWord (k : ℕ) := List (ElemShear k)

/-- Matrix evaluation of a shear word over a commutative ring `R` via pure matrix
multiplication of elementary transvections. -/
def evalWord (R : Type) [CommRing R] {k : ℕ} (w : ShearWord k) (x : Fin k → R) :
    Matrix (Fin 3) (Fin 3) R :=
  (w.map fun s => Matrix.transvection s.src s.dst (evalAtom x s.param)).prod

/-- The permutation character value of `M : Matrix (Fin 3) (Fin 3) R` acting on `Fin 3 → R`:
the cardinality of its fixed-point set `{v : Fin 3 → R | M *ᵥ v = v}`. -/
noncomputable def fixedPointCount (R : Type) [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : ℕ :=
  Nat.card {v : Fin 3 → R // M.mulVec v = v}

/-- Quantitative finite-field-to-Z transfer via SL_3 shear compilation and permutation
characters, together with the sharp global local-to-global obstruction across all finite
fields. -/
theorem main :
    (∀ (k : ℕ) (P : MvPolynomial (Fin k) ℤ),
      ∃ w : ShearWord k,
        (∀ (R : Type) [CommRing R] (x : Fin k → R),
          evalWord R w x = Matrix.transvection (0 : Fin 3) (2 : Fin 3) (MvPolynomial.aeval x P) ∧
          (evalWord R w x).det = 1) ∧
        (∀ (F : Type) [Field F] [Finite F] (x : Fin k → F),
          (MvPolynomial.aeval x P = 0 →
            fixedPointCount F (evalWord F w x) = Nat.card F ^ 3) ∧
          (MvPolynomial.aeval x P ≠ 0 →
            fixedPointCount F (evalWord F w x) = Nat.card F ^ 2)) ∧
        (∀ (S : Finset (Fin k → ℤ)) (p : ℕ), p.Prime →
          S.sup (fun x => (MvPolynomial.eval x P).natAbs) < p →
          ∀ x ∈ S,
            MvPolynomial.eval x P = 0 ↔
              fixedPointCount (ZMod p)
                (evalWord (ZMod p) w (fun i => (x i : ZMod p))) = p ^ 3) ∧
        (P = 0 ↔
          ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
            ∀ x : Fin k → ZMod p,
              fixedPointCount (ZMod p) (evalWord (ZMod p) w x) = p ^ 3)) ∧
    (∃ P : MvPolynomial (Fin 1) ℤ,
      (∀ x : Fin 1 → ℤ, MvPolynomial.eval x P ≠ 0) ∧
      ∀ w : ShearWord 1,
        (∀ (R : Type) [CommRing R] (x : Fin 1 → R),
          evalWord R w x = Matrix.transvection (0 : Fin 3) (2 : Fin 3) (MvPolynomial.aeval x P)) →
        ∀ (F : Type) [Field F] [Finite F],
          ∃ x : Fin 1 → F,
            fixedPointCount F (evalWord F w x) = Nat.card F ^ 3) := by
  sorry

end OMA.S_mo_132059
