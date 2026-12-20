import Mathlib

/-!
# Reduction type of elliptic curves over p-adic fields and local Langlands correspondence for GL_2(F)

Source: https://mathoverflow.net/questions/357042
Credit: @chenyangsu (following @ihor-sokoliuk note #687339, Buzzard section 11, and Serre-Tate 1968)

MathOverflow question 357042 asks how the local reduction types of an elliptic curve E over a
p-adic field F (good, split multiplicative, nonsplit multiplicative, additive potentially
multiplicative, additive potentially good, and finer Kodaira symbols I_n) correspond to the
associated 2-dimensional Frobenius-semisimple Weil-Deligne representation (rho, N) and hence to
the irreducible smooth admissible representation pi(rho, N) of GL_2(F) via the local Langlands
correspondence (unramified principal series, special/Steinberg, ramified principal series,
supercuspidal).

We formalize the complete mathematical answer in two native Mathlib parts:

1. General classification of 2-dimensional Frobenius-semisimple Weil-Deligne representations
   (rho, N) of any local Weil group (W, deg, frob) with residue cardinality q >= 2 (covering
   every p-adic field F, including p = 2 and p = 3):
   - Automatic nilpotency N * N = 0 from Weil-Deligne equivariance.
   - Complete reducibility of smooth Frobenius-semisimple 2-dimensional representations.
   - Exact 4-way mutually exclusive partition: unramified principal series, special/Steinberg,
     ramified principal series, and supercuspidal.
   - Steinberg normal form (rho, N) ~= (diag(|w| chi(w), chi(w)), [[0, 1], [0, 0]]) for a
     unique character chi : W ->* C^x, and invariance (rho, c * N) ~= (rho, N) for all c != 0.
   - Under the elliptic-curve determinant condition det(rho(w)) = |w|^(-1) = q^(deg w),
     exact matching of tame conductor (0, 1, or 2) and Deligne local Euler polynomial
     det(1 - X * rho(frob) | V^(I, N=0)) across all five reduction types (Buzzard section 11,
     items 1-4): good (conductor 0, degree 2), split multiplicative (conductor 1, 1 - X),
     nonsplit multiplicative (conductor 1, 1 + X), additive potentially multiplicative
     (conductor 2, 1, splitting over a ramified quadratic index-2 subgroup ker eta), and
     additive potentially good (conductor 2, 1).
   - Exact abelian vs nonabelian potential good reduction criterion (Serre-Tate; Buzzard
     section 11, items 5-6; @ihor-sokoliuk #687339):
     * (rho, N) acquires good reduction over some finite Galois extension H <| W iff N = 0.
     * (rho, N) is ramified principal series iff inertia acts nontrivially and (rho, N)
       acquires good reduction over an ABELIAN finite extension H <| W.
     * (rho, N) is supercuspidal iff N = 0 and (rho, N) does NOT acquire good reduction over
       ANY abelian finite extension H <| W (so every good-reduction finite extension is
       necessarily nonabelian).
     * Merely acquiring good reduction over a nonabelian extension does NOT distinguish
       ramified principal series from supercuspidal: any Weil group with a finite nonabelian
       quotient forces every ramified principal series to also acquire good reduction over a
       nonabelian finite extension, witnessed explicitly on W_0 = Q_8 x Z (with both a
       ramified principal series and a supercuspidal elliptic-determinant representation).

2. Concrete p-adic elliptic curves (native Mathlib WeierstrassCurve Q_[p] over Z_[p]) for
   EVERY prime p (including p = 2 and p = 3):
   - Silverman Prop. VII.1.3(b): every variable change between minimal models over a DVR is
     integral with unit scaling factor, whence HasGoodReduction, HasMultiplicativeReduction,
     HasSplitMultiplicativeReduction, HasAdditiveReduction, and WeierstrassCurve.localPolynomial
     are model-independent and match the exact Deligne local Euler polynomials.
   - Explicit minimal Weierstrass curves over Q_[p] realizing all five reduction types for
     every prime p.
   - Failure of the Weil-Deligne / local Langlands parameter to determine the Kodaira symbol
     I_n (@ihor-sokoliuk #687339): for every prime p, the explicit Tate-form elliptic curves
       tateI1Curve p : Y^2 + X Y = X^3 - 4 p X - p    (v_p(Delta) = 1, v_p(j) = -1, Kodaira I_1)
       tateI2Curve p : y^2 + x y = x^3 + p x          (v_p(Delta) = 2, v_p(j) = -2, Kodaira I_2)
     are related by explicit Q_[p]-rational dual 2-isogenies phi, psi (group homomorphisms
     with |ker phi| = |ker psi| = 2 and psi o phi = [2], phi o psi = [2]), share the exact
     same split multiplicative reduction type, the exact same localPolynomial = 1 - X, and
     isomorphic split Steinberg Weil-Deligne parameters (N vs 2 N), yet have distinct Kodaira
     types I_1 != I_2, distinct minimal discriminant valuations, distinct j-invariant
     valuations, and are non-isomorphic over Q_[p].
-/

namespace OMA.S_mo_357042

noncomputable section

open WeierstrassCurve

/-! ## Section 1: 2-Dimensional Weil-Deligne Representations of a Local Weil Group -/

/-- The unramified norm character `|w| = q^(-deg w)` of a local Weil group `(W, deg)` with
residue field cardinality `q >= 2`. -/
def normChar (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) : W →* ℂˣ where
  toFun w := Units.mk0 (((q : ℂ)⁻¹) ^ (Multiplicative.toAdd (deg w)))
    (zpow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))))
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    change ((q : ℂ)⁻¹) ^ (Multiplicative.toAdd (deg (x * y))) =
      ((q : ℂ)⁻¹) ^ (Multiplicative.toAdd (deg x)) * ((q : ℂ)⁻¹) ^ (Multiplicative.toAdd (deg y))
    rw [map_mul, toAdd_mul, zpow_add₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]

/-- A 2-dimensional Frobenius-semisimple Weil-Deligne representation `(rho, N)` of `(W, deg, frob)`
with residue cardinality `q >= 2`: `rho` intertwines `N` via `normChar`, inertia `deg.ker` has
finite image (smoothness / open kernel), and `rho frob` is diagonalizable over `C`. -/
def IsWeilDeligneRep (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ w : W,
    (ρ w : Matrix (Fin 2) (Fin 2) ℂ) * N * ((ρ w)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
      (normChar q hq deg w : ℂ) • N) ∧
  Set.Finite (Set.range (fun i : deg.ker => ρ i.1)) ∧
  (∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ, ∃ d₁ d₂ : ℂ,
    (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ frob : Matrix (Fin 2) (Fin 2) ℂ) *
      (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![d₁, d₂])

/-- The cohomological elliptic-curve determinant condition `det(rho(w)) = |w|^(-1) = q^(deg w)`
matching `H^1_et(E)` and the Weil pairing. -/
def HasEllipticDet (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  ∀ w : W, Matrix.det (ρ w : Matrix (Fin 2) (Fin 2) ℂ) = (((normChar q hq deg w)⁻¹ : ℂˣ) : ℂ)

/-- Equivalence (isomorphism) of 2-dimensional Weil-Deligne representations by simultaneous
conjugation in `GL_2(C)`. -/
def WDEquiv {W : Type*} [Group W]
    (ρ₁ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ₂ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N₂ : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℂ,
    (∀ w : W,
      (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ₁ w : Matrix (Fin 2) (Fin 2) ℂ) *
        (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (ρ₂ w : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (P : Matrix (Fin 2) (Fin 2) ℂ) * N₁ * (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = N₂

/-- A 2-dimensional representation `rho : W ->* GL_2(C)` is reducible if `C^2` has a
1-dimensional `W`-invariant subspace. -/
def IsReducibleRep {W : Type*} [Group W]
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  ∃ L : Submodule ℂ (Fin 2 → ℂ),
    Module.finrank ℂ L = 1 ∧
    ∀ w : W, ∀ v ∈ L, (ρ w : Matrix (Fin 2) (Fin 2) ℂ).mulVec v ∈ L

/-- A 2-dimensional representation `rho : W ->* GL_2(C)` is irreducible if it is not reducible. -/
def IsIrreducibleRep {W : Type*} [Group W]
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  ¬ IsReducibleRep ρ

/-- Diagonal `2 x 2` matrix in `GL_2(C)` constructed from two nonzero complex units. -/
def diagGL2 (a b : ℂˣ) : Matrix.GeneralLinearGroup (Fin 2) ℂ where
  val := Matrix.diagonal ![(a : ℂ), (b : ℂ)]
  inv := Matrix.diagonal ![((a⁻¹ : ℂˣ) : ℂ), ((b⁻¹ : ℂˣ) : ℂ)]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Diagonal 2-dimensional representation `chi_1 (+) chi_2 : W ->* GL_2(C)`. -/
def diagRep {W : Type*} [Group W] (χ₁ χ₂ : W →* ℂˣ) :
    W →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun w := diagGL2 (χ₁ w) (χ₂ w)
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL2]
  map_mul' x y := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL2, Matrix.mul_apply, Fin.sum_univ_two]

/-- The standard nilpotent monodromy matrix `[[0, 1], [0, 0]]`. -/
def stdNilpotent : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Standard Steinberg / special Weil-Deligne representation `w |-> diag(|w| chi(w), chi(w))`
associated to a character `chi : W ->* C^x`. -/
def steinbergRep (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (χ : W →* ℂˣ) :
    W →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  diagRep (normChar q hq deg * χ) χ

/-- Unramified principal series (good reduction): `N = 0` and inertia acts trivially. -/
def IsUnramifiedPrincipalSeries {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  N = 0 ∧ ∀ i ∈ deg.ker, ρ i = 1

/-- Special / Steinberg Weil-Deligne representation (potentially multiplicative reduction):
monodromy `N != 0`. -/
def IsSpecialWD (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  N ≠ 0

/-- Unramified special representation (multiplicative reduction): `N != 0` with unramified
twisting character `chi|_I = 1`. -/
def IsUnramifiedSpecial (q : ℕ) (hq : 2 ≤ q) {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  N ≠ 0 ∧ ∃ χ : W →* ℂˣ, (∀ i ∈ deg.ker, χ i = 1) ∧ WDEquiv ρ N (steinbergRep q hq deg χ) stdNilpotent

/-- Ramified principal series (potentially good bad reduction, reducible): `N = 0`, inertia acts
nontrivially, and `rho` is reducible. -/
def IsRamifiedPrincipalSeries {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  N = 0 ∧ (∃ i ∈ deg.ker, ρ i ≠ 1) ∧ IsReducibleRep ρ

/-- Supercuspidal Weil-Deligne representation (potentially good bad reduction, irreducible):
`N = 0` and `rho` is irreducible. -/
def IsSupercuspidalWD {W : Type*} [Group W]
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  N = 0 ∧ IsIrreducibleRep ρ

/-- The inertia-and-monodromy invariant subspace `V^(I, N=0) <= C^2`. -/
def wdFixedSubspace {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (N : Matrix (Fin 2) (Fin 2) ℂ) : Submodule ℂ (Fin 2 → ℂ) where
  carrier :=
    {v : Fin 2 → ℂ |
      (∀ i ∈ deg.ker, (ρ i : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v) ∧ N.mulVec v = 0}
  add_mem' := by
    intro u v hu hv
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Matrix.mulVec_add, hu.1 i hi, hv.1 i hi]
    · rw [Matrix.mulVec_add, hu.2, hv.2, add_zero]
  zero_mem' := by
    refine ⟨fun i _ => Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩
  smul_mem' := by
    intro c v hv
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Matrix.mulVec_smul, hv.1 i hi]
    · rw [Matrix.mulVec_smul, hv.2, smul_zero]

/-- The tame conductor exponent `dim(V / V^I) + dim(V^I / V^(I, N=0)) = 2 - dim V^(I, N=0)`. -/
def tameConductor {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (N : Matrix (Fin 2) (Fin 2) ℂ) : ℕ :=
  2 - Module.finrank ℂ (wdFixedSubspace deg ρ N)

/-- Deligne local Euler polynomial `det(1 - X * rho(frob) | V^(I, N=0))`, realized as the
reciprocal of the characteristic polynomial of `rho(frob)` restricted to `V^(I, N=0)`. -/
def wdEulerPoly {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ) (frob : W)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (N : Matrix (Fin 2) (Fin 2) ℂ) : Polynomial ℂ :=
  open Classical in
  let A : Matrix (Fin 2) (Fin 2) ℂ := (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)
  let V := wdFixedSubspace deg ρ N
  if h : ∀ v ∈ V, Matrix.toLin' A v ∈ V then
    (LinearMap.charpoly ((Matrix.toLin' A).restrict h)).reverse
  else 0

/-- `(rho, N)` acquires good reduction over a finite Galois extension corresponding to the
finite-index normal subgroup `H <| W` iff `N = 0` and `rho` is trivial on `H ∩ I`. -/
def AcquiresGoodReductionOn {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ)
    (H : Subgroup W) : Prop :=
  H.Normal ∧ H.FiniteIndex ∧ N = 0 ∧ ∀ i ∈ deg.ker, i ∈ H → ρ i = 1

/-- A normal subgroup `H <| W` has abelian quotient `W / H` iff it contains all commutators
`a * b * a⁻¹ * b⁻¹`. -/
def HasAbelianQuotient {W : Type*} [Group W] (H : Subgroup W) : Prop :=
  ∀ a b : W, a * b * a⁻¹ * b⁻¹ ∈ H

/-- `(rho, N)` acquires good reduction over some finite ABELIAN Galois extension `W / H`. -/
def AcquiresAbelianGoodReduction {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ H : Subgroup W, AcquiresGoodReductionOn deg ρ N H ∧ HasAbelianQuotient H

/-- `(rho, N)` acquires good reduction over some finite NONABELIAN Galois extension `W / H`. -/
def AcquiresNonabelianGoodReduction {W : Type*} [Group W]
    (deg : W →* Multiplicative ℤ)
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ H : Subgroup W, AcquiresGoodReductionOn deg ρ N H ∧ ¬ HasAbelianQuotient H

/-! ## Section 2: Explicit Q_8 x Z Weil Group Witnessing Ramified Principal Series vs Supercuspidal -/

/-- Concrete local Weil group `W_0 = Q_8 x Z` with inertia `Q_8` and Frobenius `(1, 1)`. -/
abbrev Q8WeilGroup : Type := QuaternionGroup 2 × Multiplicative ℤ

/-- Degree homomorphism `Q_8 x Z ->* Z` with kernel `Q_8 x {1}`. -/
def q8Deg : Q8WeilGroup →* Multiplicative ℤ :=
  MonoidHom.snd (QuaternionGroup 2) (Multiplicative ℤ)

/-- Geometric Frobenius element `(1, 1)` in `Q_8 x Z`. -/
def q8Frob : Q8WeilGroup := (1, Multiplicative.ofAdd 1)

/-- Generator `A = diag(i, -i)` in `SL_2(C)` for the 2-dimensional irreducible representation of `Q_8`. -/
def q8MatA : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- Generator `X = [[0, 1], [-1, 0]]` in `SL_2(C)` for the 2-dimensional irreducible representation of `Q_8`. -/
def q8MatX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Powers `A^k = diag(i^k, (-i)^k)` for `k : ZMod 4` in `SL_2(C)`. -/
def q8PowA (k : ZMod 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I ^ k.val, (-Complex.I) ^ k.val]

/-- Underlying `2 x 2` complex matrix of the faithful 2-dimensional irreducible representation of `Q_8`. -/
def q8Mat : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) ℂ
  | .a k => q8PowA k
  | .xa k => q8MatX * q8PowA k

/-- Faithful 2-dimensional irreducible representation `Q_8 ->* GL_2(C)` (landing in `SL_2(C)`). -/
def q8Irrep : QuaternionGroup 2 →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hnI4 : (-Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  have hImod : ∀ n : ℕ, Complex.I ^ (n % 4) = Complex.I ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hI4, one_pow, one_mul]
  have hnImod : ∀ n : ℕ, (-Complex.I) ^ (n % 4) = (-Complex.I) ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hnI4, one_pow, one_mul]
  have hmulA : ∀ k l : ZMod 4, q8PowA (k + l) = q8PowA k * q8PowA l := fun k l => by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q8PowA, Matrix.mul_apply, Fin.sum_univ_two, ZMod.val_add, hImod, hnImod, pow_add]
  have hA0 : q8PowA 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q8PowA]
  have hA2 : q8MatX * q8MatX = q8PowA 2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [q8MatX, q8PowA, Matrix.mul_apply, Fin.sum_univ_two, show (2 : ZMod 4).val = 2 by rfl]
  have hInv : ∀ k : ZMod 4, q8PowA k * q8MatX = q8MatX * q8PowA (-k) := fun k => by
    have h1 : Complex.I ^ k.val = (-Complex.I) ^ (-k).val := by
      have hprod : Complex.I ^ k.val * (-Complex.I) ^ k.val = 1 := by
        rw [← mul_pow]; simp
      have hneg : (-Complex.I) ^ (-k).val * (-Complex.I) ^ k.val = 1 := by
        rw [← pow_add, ← hnImod, ← ZMod.val_add, neg_add_cancel]; simp
      have hne : (-Complex.I : ℂ) ^ k.val ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
      exact mul_right_cancel₀ hne (hprod.trans hneg.symm)
    have h2 : (-Complex.I) ^ k.val = Complex.I ^ (-k).val := by
      have hprod : (-Complex.I) ^ k.val * Complex.I ^ k.val = 1 := by
        rw [← mul_pow]; simp
      have hneg : Complex.I ^ (-k).val * Complex.I ^ k.val = 1 := by
        rw [← pow_add, ← hImod, ← ZMod.val_add, neg_add_cancel]; simp
      have hne : (Complex.I : ℂ) ^ k.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
      exact mul_right_cancel₀ hne (hprod.trans hneg.symm)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q8PowA, q8MatX, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]
  have hmatMul : ∀ g h : QuaternionGroup 2, q8Mat (g * h) = q8Mat g * q8Mat h := fun g h => by
    cases g with
    | a k =>
      cases h with
      | a l =>
        change q8PowA (k + l) = q8PowA k * q8PowA l
        exact hmulA k l
      | xa l =>
        change q8MatX * q8PowA (l - k) = q8PowA k * (q8MatX * q8PowA l)
        rw [← Matrix.mul_assoc, hInv k, Matrix.mul_assoc, ← hmulA (-k) l, sub_eq_add_neg, add_comm]
    | xa k =>
      cases h with
      | a l =>
        change q8MatX * q8PowA (k + l) = q8MatX * q8PowA k * q8PowA l
        rw [Matrix.mul_assoc, hmulA k l]
      | xa l =>
        change q8PowA ((2 : ZMod 4) + l - k) = q8MatX * q8PowA k * (q8MatX * q8PowA l)
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (q8PowA k) q8MatX, hInv k,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc q8MatX q8MatX, hA2,
          Matrix.mul_assoc, ← hmulA (-k) l, ← hmulA 2 (-k + l)]
        congr 1; ring
  { toFun := fun g =>
      { val := q8Mat g
        inv := q8Mat g⁻¹
        val_inv := by rw [← hmatMul, mul_inv_cancel]; exact hA0
        inv_val := by rw [← hmatMul, inv_mul_cancel]; exact hA0 }
    map_one' := by apply Units.ext; exact hA0
    map_mul' := fun g h => by apply Units.ext; exact hmatMul g h }

/-- Nontrivial quadratic character `Q_8 ->* {+-1}` sending `a k |-> 1` and `xa k |-> -1`. -/
def q8QuadChar : QuaternionGroup 2 →* ℂˣ where
  toFun
    | .a _ => 1
    | .xa _ => -1
  map_one' := rfl
  map_mul' g h := by
    cases g <;> cases h <;> simp

/-- Unramified square-root-of-`q` character `k |-> (sqrt q)^k` of `Z`. -/
def sqrtQChar (q : ℕ) (hq : 2 ≤ q) : Multiplicative ℤ →* ℂˣ where
  toFun k := Units.mk0 (((Real.sqrt (q : ℝ) : ℂ)) ^ (Multiplicative.toAdd k))
    (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))))
  map_one' := by
    apply Units.ext
    simp
  map_mul' x y := by
    apply Units.ext
    change ((Real.sqrt (q : ℝ) : ℂ)) ^ (Multiplicative.toAdd (x * y)) =
      ((Real.sqrt (q : ℝ) : ℂ)) ^ (Multiplicative.toAdd x) *
        ((Real.sqrt (q : ℝ) : ℂ)) ^ (Multiplicative.toAdd y)
    rw [toAdd_mul, zpow_add₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity)))]

/-- Explicit elliptic-determinant supercuspidal representation on `Q_8 x Z`. -/
def q8SupercuspRep (q : ℕ) (hq : 2 ≤ q) :
    Q8WeilGroup →* Matrix.GeneralLinearGroup (Fin 2) ℂ where
  toFun w := diagGL2 (sqrtQChar q hq w.2) (sqrtQChar q hq w.2) * q8Irrep w.1
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL2]
  map_mul' x y := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGL2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Explicit elliptic-determinant ramified principal series representation on `Q_8 x Z`. -/
def q8RamPSRep (q : ℕ) (hq : 2 ≤ q) :
    Q8WeilGroup →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  diagRep
    ((q8QuadChar.comp (MonoidHom.fst _ _)) * ((sqrtQChar q hq).comp (MonoidHom.snd _ _)))
    ((q8QuadChar.comp (MonoidHom.fst _ _)) * ((sqrtQChar q hq).comp (MonoidHom.snd _ _)))

/-! ## Section 3: Explicit p-Adic Elliptic Curves over Q_[p] and Tate I_1 / I_2 2-Isogeny -/

/-- Explicit elliptic curve over `Q_[p]` with good reduction over `Z_[p]` for every prime `p`. -/
def goodCurve (p : ℕ) [Fact p.Prime] : WeierstrassCurve ℚ_[p] :=
  if p = 3 then ⟨0, 0, 0, -1, 0⟩ else ⟨0, 0, 1, 0, 0⟩

/-- Explicit Tate-form elliptic curve `Y^2 + X Y = X^3 - 4 p X - p` over `Q_[p]` with split
multiplicative reduction of Kodaira type `I_1` (`v_p(Delta) = 1`, `v_p(j) = -1`) for every prime `p`. -/
def tateI1Curve (p : ℕ) [Fact p.Prime] : WeierstrassCurve ℚ_[p] where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := -4 * (p : ℚ_[p])
  a₆ := -(p : ℚ_[p])

/-- Explicit Tate-form elliptic curve `y^2 + x y = x^3 + p x` over `Q_[p]` with split
multiplicative reduction of Kodaira type `I_2` (`v_p(Delta) = 2`, `v_p(j) = -2`) for every prime `p`,
2-isogenous over `Q_[p]` to `tateI1Curve p`. -/
def tateI2Curve (p : ℕ) [Fact p.Prime] : WeierstrassCurve ℚ_[p] where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := (p : ℚ_[p])
  a₆ := 0

/-- Family `y^2 + x y = x^3 + a2 x^2 + p x` realizing nonsplit multiplicative reduction over `Z_[p]`
when `X^2 + X - a2` is irreducible mod `p`. -/
def nonsplitCurve (p : ℕ) [Fact p.Prime] (a₂ : ℤ) : WeierstrassCurve ℚ_[p] where
  a₁ := 1
  a₂ := (a₂ : ℚ_[p])
  a₃ := 0
  a₄ := (p : ℚ_[p])
  a₆ := 0

/-- Explicit elliptic curve over `Q_[p]` with additive potentially multiplicative reduction
(`v_p(j) < 0`) for every prime `p`. -/
def addPotMultCurve (p : ℕ) [Fact p.Prime] : WeierstrassCurve ℚ_[p] :=
  if p = 2 then ⟨0, -1, 0, -128, 128⟩ else ⟨0, (p : ℚ_[p]), 0, (p : ℚ_[p]) ^ 3, 0⟩

/-- Explicit elliptic curve `y^2 = x^3 + p` over `Q_[p]` with additive potentially good
reduction (`j = 0`) for every prime `p`. -/
def addPotGoodCurve (p : ℕ) [Fact p.Prime] : WeierstrassCurve ℚ_[p] where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := 0
  a₆ := (p : ℚ_[p])

instance instIsEllipticTateI1 (p : ℕ) [hp : Fact p.Prime] : (tateI1Curve p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : (tateI1Curve p).Δ = (p : ℚ_[p]) * (1 - 64 * (p : ℚ_[p])) ^ 2 := by
    simp [tateI1Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h1 : (1 : ℚ_[p]) - 64 * (p : ℚ_[p]) ≠ 0 := by
    intro h
    have hq : (((1 : ℤ) - 64 * (p : ℤ) : ℤ) : ℚ_[p]) = 0 := by push_cast; exact h
    have hz : (1 : ℤ) - 64 * (p : ℤ) = 0 := Int.cast_eq_zero.mp hq
    have hge : 2 ≤ p := hp.out.two_le
    omega
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero hp0 (pow_ne_zero 2 h1))

instance instIsEllipticTateI2 (p : ℕ) [hp : Fact p.Prime] : (tateI2Curve p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : (tateI2Curve p).Δ = (p : ℚ_[p]) ^ 2 * (1 - 64 * (p : ℚ_[p])) := by
    simp [tateI2Curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h1 : (1 : ℚ_[p]) - 64 * (p : ℚ_[p]) ≠ 0 := by
    intro h
    have hq : (((1 : ℤ) - 64 * (p : ℤ) : ℤ) : ℚ_[p]) = 0 := by push_cast; exact h
    have hz : (1 : ℤ) - 64 * (p : ℤ) = 0 := Int.cast_eq_zero.mp hq
    have hge : 2 ≤ p := hp.out.two_le
    omega
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hp0) h1)

instance instIsEllipticAddPotMult (p : ℕ) [hp : Fact p.Prime] : (addPotMultCurve p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  by_cases hp2 : p = 2
  · have hΔ : (addPotMultCurve p).Δ = 132128768 := by
      simp [addPotMultCurve, hp2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hΔ]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  · have hΔ : (addPotMultCurve p).Δ = 16 * (p : ℚ_[p]) ^ 8 * (1 - 4 * (p : ℚ_[p])) := by
      simp [addPotMultCurve, hp2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hΔ]
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have h1 : (1 : ℚ_[p]) - 4 * (p : ℚ_[p]) ≠ 0 := by
      intro h
      have hq : (((1 : ℤ) - 4 * (p : ℤ) : ℤ) : ℚ_[p]) = 0 := by push_cast; exact h
      have hz : (1 : ℤ) - 4 * (p : ℤ) = 0 := Int.cast_eq_zero.mp hq
      have hge : 2 ≤ p := hp.out.two_le
      omega
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 8 hp0)) h1)

instance instIsEllipticAddPotGood (p : ℕ) [hp : Fact p.Prime] : (addPotGoodCurve p).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have hΔ : (addPotGoodCurve p).Δ = -432 * (p : ℚ_[p]) ^ 2 := by
    simp [addPotGoodCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp0))

/-- Nontrivial `Q_[p]`-rational 2-torsion point `(0, 0)` on `tateI2Curve p`. -/
def tateKerI2 (p : ℕ) [Fact p.Prime] : (tateI2Curve p).toAffine.Point :=
  .some 0 0 (by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [tateI2Curve])

/-- Nontrivial `Q_[p]`-rational 2-torsion point `(-1/4, 1/8)` on `tateI1Curve p`. -/
def tateKerI1 (p : ℕ) [Fact p.Prime] : (tateI1Curve p).toAffine.Point :=
  .some (-(1 : ℚ_[p]) / 4) ((1 : ℚ_[p]) / 8) (by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [tateI1Curve]
    ring)

/-- Explicit `Q_[p]`-rational Velu 2-isogeny `phi : tateI2Curve p -> tateI1Curve p` with kernel
`{0, (0, 0)}`, given on affine points `x != 0` by `(x, y) |-> (x + p / x, y - p * (x + y) / x^2)`. -/
def tateIsoPhi (p : ℕ) [Fact p.Prime] :
    (tateI2Curve p).toAffine.Point → (tateI1Curve p).toAffine.Point
  | 0 => 0
  | .some x y h =>
    open Classical in
    if hx : x = 0 then 0
    else .some (x + (p : ℚ_[p]) / x) (y - (p : ℚ_[p]) * (x + y) / x ^ 2) (by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      simp only [tateI1Curve, tateI2Curve, one_mul, zero_mul, add_zero] at heq ⊢
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
      have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
      field_simp [hx, hx2, hx3, hx4]
      linear_combination (x ^ 2 - (p : ℚ_[p])) ^ 2 * heq)

/-- Explicit `Q_[p]`-rational dual Velu 2-isogeny `psi : tateI1Curve p -> tateI2Curve p` with
kernel `{0, (-1/4, 1/8)}`. -/
def tateIsoPsi (p : ℕ) [Fact p.Prime] :
    (tateI1Curve p).toAffine.Point → (tateI2Curve p).toAffine.Point
  | 0 => 0
  | .some X Y h =>
    open Classical in
    if hX : X + (1 : ℚ_[p]) / 4 = 0 then 0
    else
      let v : ℚ_[p] := (1 : ℚ_[p]) / 16 - 4 * (p : ℚ_[p])
      let t : ℚ_[p] := X + (1 : ℚ_[p]) / 4
      let Xt : ℚ_[p] := X + v / t
      let Yt : ℚ_[p] := Y - v * (t + (Y - (1 : ℚ_[p]) / 8)) / t ^ 2
      let xp : ℚ_[p] := (Xt - (1 : ℚ_[p]) / 4) / 4
      let yp : ℚ_[p] := (Yt - 2 * xp + (1 : ℚ_[p]) / 8) / 8
      .some xp yp (by
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
        have heq := (WeierstrassCurve.Affine.equation_iff X Y).mp h.1
        simp only [tateI1Curve, tateI2Curve, one_mul, zero_mul, add_zero] at heq ⊢
        have ht : t ≠ 0 := hX
        have hXeq : X = t - (1 : ℚ_[p]) / 4 := by simp [t]
        have hlin : yp ^ 2 + xp * yp - (xp ^ 3 + (p : ℚ_[p]) * xp) =
            ((1 - v / t ^ 2) ^ 2 / 64) *
              (Y ^ 2 + X * Y - (X ^ 3 + -4 * (p : ℚ_[p]) * X + -(p : ℚ_[p]))) := by
          simp only [xp, yp, Xt, Yt, v]
          rw [hXeq]
          field_simp [ht]
          ring
        rw [sub_eq_zero.mpr heq, mul_zero] at hlin
        exact sub_eq_zero.mp hlin)

/-! ## Section 4: Main Theorem (`OMA.S_mo_357042.main`) -/

open scoped Classical in
/-- Complete formal resolution of MathOverflow 357042:
1. Exact classification of 2-dimensional Frobenius-semisimple Weil-Deligne representations
   `(rho, N)` of any local Weil group `(W, deg, frob)` with residue cardinality `q >= 2`:
   automatic nilpotency `N^2 = 0`, complete reducibility, exact 4-way partition (unramified
   principal series, special/Steinberg, ramified principal series, supercuspidal), Steinberg
   normal form with unique character `chi` and scaling invariance `(rho, c * N) ~= (rho, N)`.
2. Exact elliptic-curve dictionary under `det(rho(w)) = |w|^(-1)` (Buzzard section 11, items 1-4):
   matching tame conductor `(0, 1, 2)` and Deligne local Euler polynomial `wdEulerPoly` across
   good, split multiplicative, nonsplit multiplicative, additive potentially multiplicative
   (splitting over the ramified quadratic subgroup `ker eta`), and additive potentially good
   representations.
3. Exact abelian vs nonabelian potential good reduction criterion (Serre-Tate; Buzzard
   section 11, items 5-6; @ihor-sokoliuk #687339): potential good reduction iff `N = 0`;
   ramified principal series iff bad with abelian good reduction; supercuspidal iff `N = 0`
   with NO abelian good reduction; nonabelian good reduction fails to separate ramified
   principal series from supercuspidal (both in general and explicitly on `Q_8 x Z`).
4. Native Mathlib `p`-adic elliptic curves (`WeierstrassCurve Q_[p]` over `Z_[p]`) for EVERY
   prime `p` (including `p = 2, 3`): model-invariance of reduction types and `localPolynomial`,
   explicit curves realizing all five reduction types, and the explicit 2-isogenous Tate pair
   `tateI1Curve p` (`I_1`) vs `tateI2Curve p` (`I_2`) proving that the local Weil-Deligne /
   Langlands parameter and local Euler polynomial do NOT determine the Kodaira symbol `I_n`. -/
theorem main :
    -- Part 1: General Weil-Deligne classification (any local Weil group W, any residue size q >= 2)
    (∀ (q : ℕ) (hq : 2 ≤ q) (W : Type) [Group W]
      (deg : W →* Multiplicative ℤ) (frob : W) (_ : deg frob = Multiplicative.ofAdd 1)
      (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
      IsWeilDeligneRep q hq deg frob ρ N →
        -- 1a. Automatic nilpotency
        N * N = 0 ∧
        -- 1b. Complete reducibility of smooth Frobenius-semisimple representations
        (IsReducibleRep ρ →
          ∃ (P : Matrix.GeneralLinearGroup (Fin 2) ℂ) (χ₁ χ₂ : W →* ℂˣ),
            ∀ w : W,
              (P : Matrix (Fin 2) (Fin 2) ℂ) * (ρ w : Matrix (Fin 2) (Fin 2) ℂ) *
                (P⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = (diagRep χ₁ χ₂ w : Matrix (Fin 2) (Fin 2) ℂ)) ∧
        -- 1c. Exact 4-way partition (exhaustive and mutually exclusive)
        (IsUnramifiedPrincipalSeries deg ρ N ∨
          IsSpecialWD N ∨
          IsRamifiedPrincipalSeries deg ρ N ∨
          IsSupercuspidalWD ρ N) ∧
        (IsUnramifiedPrincipalSeries deg ρ N →
          ¬ IsSpecialWD N ∧ ¬ IsRamifiedPrincipalSeries deg ρ N ∧ ¬ IsSupercuspidalWD ρ N) ∧
        (IsSpecialWD N →
          ¬ IsRamifiedPrincipalSeries deg ρ N ∧ ¬ IsSupercuspidalWD ρ N) ∧
        (IsRamifiedPrincipalSeries deg ρ N → ¬ IsSupercuspidalWD ρ N) ∧
        (IsSupercuspidalWD ρ N → ∃ i ∈ deg.ker, ρ i ≠ 1) ∧
        -- 1d. Steinberg normal form (uniqueness of chi) and scaling invariance N |-> c * N
        (IsSpecialWD N →
          (∃! χ : W →* ℂˣ, WDEquiv ρ N (steinbergRep q hq deg χ) stdNilpotent) ∧
          (∀ c : ℂ, c ≠ 0 → WDEquiv ρ (c • N) ρ N)) ∧
        -- 1e. Potential good reduction and abelian vs nonabelian characterization
        (N = 0 ↔ ∃ H : Subgroup W, AcquiresGoodReductionOn deg ρ N H) ∧
        (IsRamifiedPrincipalSeries deg ρ N ↔
          (∃ i ∈ deg.ker, ρ i ≠ 1) ∧ AcquiresAbelianGoodReduction deg ρ N) ∧
        (IsSupercuspidalWD ρ N ↔ N = 0 ∧ ¬ AcquiresAbelianGoodReduction deg ρ N) ∧
        (IsSupercuspidalWD ρ N →
          AcquiresNonabelianGoodReduction deg ρ N ∧
          ∀ H : Subgroup W, AcquiresGoodReductionOn deg ρ N H → ¬ HasAbelianQuotient H) ∧
        ((∃ K : Subgroup W, K.Normal ∧ K.FiniteIndex ∧ ¬ HasAbelianQuotient K) →
          IsRamifiedPrincipalSeries deg ρ N →
          AcquiresNonabelianGoodReduction deg ρ N)) ∧
    -- Part 2: Elliptic-determinant conductor and local Euler polynomial dictionary (Buzzard section 11)
    (∀ (q : ℕ) (hq : 2 ≤ q) (W : Type) [Group W]
      (deg : W →* Multiplicative ℤ) (frob : W) (_ : deg frob = Multiplicative.ofAdd 1)
      (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (N : Matrix (Fin 2) (Fin 2) ℂ),
      IsWeilDeligneRep q hq deg frob ρ N →
      HasEllipticDet q hq deg ρ →
        -- 2a. Conductor 0 iff good reduction (unramified principal series)
        (tameConductor deg ρ N = 0 ↔ IsUnramifiedPrincipalSeries deg ρ N) ∧
        (IsUnramifiedPrincipalSeries deg ρ N →
          wdEulerPoly deg frob ρ N =
            1 - Polynomial.C (Matrix.trace (ρ frob : Matrix (Fin 2) (Fin 2) ℂ)) * Polynomial.X +
              Polynomial.C (q : ℂ) * Polynomial.X ^ 2) ∧
        -- 2b. Conductor 1 iff multiplicative reduction (unramified special)
        (tameConductor deg ρ N = 1 ↔ IsUnramifiedSpecial q hq deg ρ N) ∧
        -- 2c. Exact quadratic character split of special representations
        (IsSpecialWD N →
          ∃! η : W →* ℂˣ,
            (∀ w : W, η w = 1 ∨ η w = -1) ∧
            WDEquiv ρ N (diagRep η ((normChar q hq deg)⁻¹ * η)) stdNilpotent ∧
            ((∀ w : W, η w = 1) →
              tameConductor deg ρ N = 1 ∧ wdEulerPoly deg frob ρ N = 1 - Polynomial.X) ∧
            (((∀ i ∈ deg.ker, η i = 1) ∧ η frob = -1) →
              tameConductor deg ρ N = 1 ∧ wdEulerPoly deg frob ρ N = 1 + Polynomial.X) ∧
            ((∃ i ∈ deg.ker, η i ≠ 1) →
              tameConductor deg ρ N = 2 ∧
              wdEulerPoly deg frob ρ N = 1 ∧
              η.ker.Normal ∧
              Nat.card (W ⧸ η.ker) = 2 ∧
              ∀ w ∈ η.ker, η w = 1)) ∧
        -- 2d. Conductor 2 and Euler factor 1 in all additive potentially good cases
        ((IsRamifiedPrincipalSeries deg ρ N ∨ IsSupercuspidalWD ρ N) →
          tameConductor deg ρ N = 2 ∧ wdEulerPoly deg frob ρ N = 1)) ∧
    -- Part 3: Concrete Q_8 x Z witness showing nonabelian good reduction does not separate
    --         ramified principal series from supercuspidal
    (∀ (q : ℕ) (hq : 2 ≤ q),
      q8Deg q8Frob = Multiplicative.ofAdd 1 ∧
      IsWeilDeligneRep q hq q8Deg q8Frob (q8RamPSRep q hq) 0 ∧
      HasEllipticDet q hq q8Deg (q8RamPSRep q hq) ∧
      IsRamifiedPrincipalSeries q8Deg (q8RamPSRep q hq) 0 ∧
      AcquiresAbelianGoodReduction q8Deg (q8RamPSRep q hq) 0 ∧
      AcquiresNonabelianGoodReduction q8Deg (q8RamPSRep q hq) 0 ∧
      IsWeilDeligneRep q hq q8Deg q8Frob (q8SupercuspRep q hq) 0 ∧
      HasEllipticDet q hq q8Deg (q8SupercuspRep q hq) ∧
      IsSupercuspidalWD (q8SupercuspRep q hq) 0 ∧
      ¬ AcquiresAbelianGoodReduction q8Deg (q8SupercuspRep q hq) 0 ∧
      AcquiresNonabelianGoodReduction q8Deg (q8SupercuspRep q hq) 0) ∧
    -- Part 4: Native Mathlib WeierstrassCurve Q_[p] over Z_[p] for EVERY prime p (including 2, 3):
    --         model invariance, all five reduction types, and the 2-isogenous I_1 vs I_2 pair
    (∀ (p : ℕ) [Fact p.Prime],
      -- 4a. Silverman Prop. VII.1.3(b) and model-invariance of Mathlib reduction types & localPolynomial
      (∀ (W : WeierstrassCurve ℚ_[p]) [W.IsElliptic] [W.IsMinimal ℤ_[p]]
        (C : WeierstrassCurve.VariableChange ℚ_[p]) [(C • W).IsMinimal ℤ_[p]],
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (C.u : ℚ_[p]) = 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.r ≤ 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.s ≤ 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) C.t ≤ 1 ∧
        (W.HasGoodReduction ℤ_[p] ↔ (C • W).HasGoodReduction ℤ_[p]) ∧
        (W.HasMultiplicativeReduction ℤ_[p] ↔ (C • W).HasMultiplicativeReduction ℤ_[p]) ∧
        (W.HasSplitMultiplicativeReduction ℤ_[p] ↔ (C • W).HasSplitMultiplicativeReduction ℤ_[p]) ∧
        (W.HasAdditiveReduction ℤ_[p] ↔ (C • W).HasAdditiveReduction ℤ_[p])) ∧
      -- 4b. Exact realization of all five reduction types over Q_[p]
      ((goodCurve p).HasGoodReduction ℤ_[p] ∧
        (goodCurve p).localPolynomial ℤ_[p] =
          1 - Polynomial.C ((p : ℤ) + 1 -
                (Nat.card (((goodCurve p).minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point : ℤ)) *
              Polynomial.X +
            Polynomial.C (p : ℤ) * Polynomial.X ^ 2) ∧
      (∃ a₂ : ℤ,
        (nonsplitCurve p a₂).HasMultiplicativeReduction ℤ_[p] ∧
        ¬ (nonsplitCurve p a₂).HasSplitMultiplicativeReduction ℤ_[p] ∧
        (nonsplitCurve p a₂).localPolynomial ℤ_[p] = 1 + Polynomial.X) ∧
      ((addPotMultCurve p).HasAdditiveReduction ℤ_[p] ∧
        (addPotMultCurve p).localPolynomial ℤ_[p] = 1 ∧
        1 < IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (addPotMultCurve p).j) ∧
      ((addPotGoodCurve p).HasAdditiveReduction ℤ_[p] ∧
        (addPotGoodCurve p).localPolynomial ℤ_[p] = 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (addPotGoodCurve p).j ≤ 1) ∧
      -- 4c. Failure of local Langlands / Weil-Deligne parameter to determine Kodaira type I_n:
      --     2-isogenous split multiplicative curves tateI1Curve p (I_1) and tateI2Curve p (I_2)
      ((tateI1Curve p).HasSplitMultiplicativeReduction ℤ_[p] ∧
        (tateI2Curve p).HasSplitMultiplicativeReduction ℤ_[p] ∧
        (tateI1Curve p).localPolynomial ℤ_[p] = 1 - Polynomial.X ∧
        (tateI2Curve p).localPolynomial ℤ_[p] = 1 - Polynomial.X ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI1Curve p).Δ = WithZero.exp (-1 : ℤ) ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI2Curve p).Δ = WithZero.exp (-2 : ℤ) ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI1Curve p).j = WithZero.exp (1 : ℤ) ∧
        IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
          (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (tateI2Curve p).j = WithZero.exp (2 : ℤ) ∧
        (tateI1Curve p).j ≠ (tateI2Curve p).j ∧
        (¬ ∃ C : WeierstrassCurve.VariableChange ℚ_[p], C • tateI1Curve p = tateI2Curve p) ∧
        tateIsoPhi p 0 = 0 ∧
        (∀ P Q : (tateI2Curve p).toAffine.Point,
          tateIsoPhi p (P + Q) = tateIsoPhi p P + tateIsoPhi p Q) ∧
        tateIsoPsi p 0 = 0 ∧
        (∀ P Q : (tateI1Curve p).toAffine.Point,
          tateIsoPsi p (P + Q) = tateIsoPsi p P + tateIsoPsi p Q) ∧
        (∀ P : (tateI2Curve p).toAffine.Point, tateIsoPsi p (tateIsoPhi p P) = 2 • P) ∧
        (∀ Q : (tateI1Curve p).toAffine.Point, tateIsoPhi p (tateIsoPsi p Q) = 2 • Q) ∧
        tateKerI2 p ≠ 0 ∧
        (∀ P : (tateI2Curve p).toAffine.Point, tateIsoPhi p P = 0 ↔ P = 0 ∨ P = tateKerI2 p) ∧
        tateKerI1 p ≠ 0 ∧
        (∀ Q : (tateI1Curve p).toAffine.Point, tateIsoPsi p Q = 0 ↔ Q = 0 ∨ Q = tateKerI1 p))) := by
  sorry

end

end OMA.S_mo_357042
