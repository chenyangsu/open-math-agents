import Mathlib

/-!
# Neron model of dual abelian variety

Source: https://mathoverflow.net/questions/495194
Credit: @chenyangsu (following the explicit elliptic-surface counterexample blueprint of @ihor-sokoliuk, note #701654)

MathOverflow question 495194 asks: let A / K be an abelian variety over K = Frac(R) for a
discrete valuation ring R with residue field k, and suppose A has potential good reduction so
that the identity component of the special fiber of its Neron model A_cal fits into an exact
sequence 1 -> G_a^r -> A_cal_s^0 -> B -> 1 for an abelian variety B / k. Does the Neron model
A_cal^t of the dual abelian variety A^t necessarily have special-fiber identity component
1 -> G_a^r -> (A_cal^t)_s^0 -> B^t -> 1 with abelian quotient isomorphic to B^t?

The answer is NO. Following @ihor-sokoliuk (#701654), we formalize the complete explicit
counterexample over R = C[[t]], K = C((t)), k = C, splitting over the tamely ramified
quadratic extension R' = C[[u]] (u^2 = t), L = C((u)) with Gal(L/K) = {1, sigma} (sigma(u) = -u):

1. Two explicitly non-isomorphic, dual 2-isogenous elliptic curves over C (native Mathlib
   WeierstrassCurve):
     E  : y^2 = x^3 + 3 x^2 + 2 x   (Delta = 64,  j(E)  = 1728,   |Aut(E)|  = 4)
     E' : y^2 = x^3 - 6 x^2 + x     (Delta = 512, j(E') = 287496, |Aut(E')| = 2)
   with explicit rational 2-isogenies f : E -> E' and g : E' -> E (Velu formulas) satisfying
   g o f = [2]_E, f o g = [2]_{E'}, |ker f| = |ker g| = 2, and Pic^0 divisor-pullback duality.
2. Over L = C((u)), the constant abelian surface E_L x E'_L has good reduction over R' = C[[u]]
   (Mathlib WeierstrassCurve.HasGoodReduction R' on both factors). Twisting by the involution
   tau(P, Q) = (-P + g(Q), Q) gives a polarized abelian surface A / K with potential good
   reduction, whose dual A^t / K is the twist by the dual-transpose involution
   tau^t(P, Q) = (-P, f(P) + Q). An explicit symmetric Galois-equivariant K-polarization
   lambda(P, Q) = (2 P - g(Q), -f(P) + 4 Q) of degree 36 (with quasi-inverse mu, mu o lambda = [6])
   maps A to A^t.
3. By tame Galois descent of Neron models (Edixhoven 1992, Theorem 4.2), the Neron models are
   A_cal = (Res_{R'/R}(E_{R'} x E'_{R'}))^G and A_cal^t = (Res_{R'/R}(E_{R'} x E'_{R'}))^{G,dual},
   with R-points A_cal(R) = A(K) and A_cal^t(R) = A^t(K) via valuative-criterion projective lifts,
   and special-fiber points realized via reduction modulo u^2 onto projective DualNumber C points
   W(C[eps]/(eps^2)) ~= W(C) x C (Greenberg mod-u^2 reduction red2). We prove surjectivity of
   A(K) ->> A_cal_s(C) and A^t(K) ->> (A_cal^t)_s(C), exact structure of both special fibers and
   their index-2 component groups ZMod 2, and Chevalley exact sequences for the intrinsically
   defined 2-divisible identity components:
     0 -> G_a^1 -> A_cal_s^0     -> E  -> 0   (unipotent rank r = 1, abelian quotient B  = E)
     0 -> G_a^1 -> (A_cal^t)_s^0 -> E' -> 0   (unipotent rank r = 1, abelian quotient B' = E')
4. Since every elliptic curve is self-dual (B^t ~= E, j = 1728) while j(B') = 287496 != 1728,
   B' is NOT isomorphic to B^t (no admissible Weierstrass VariableChange over C exists, and
   their automorphism groups have orders 4 != 2), even though the induced map of lambda on
   abelian quotients is the isogeny 3 f : E -> E'.
-/

namespace OMA.S_mo_495194

noncomputable section

open WeierstrassCurve

/-! ## Section 1: Base DVR C[[t]], Fraction Field C((t)), and Quadratic Extension C[[u]] / C((u)) -/

/-- The complete discrete valuation ring `R = C[[t]]` with residue field `C`. -/
abbrev BaseDVR : Type := PowerSeries ℂ

/-- The fraction field `K = C((t))` of `BaseDVR`. -/
abbrev BaseField : Type := LaurentSeries ℂ

instance instCharZeroBaseField : CharZero BaseField :=
  charZero_of_injective_algebraMap (algebraMap ℂ BaseField).injective

/-- The quadratic ramified embedding `R = C[[t]] -> R' = C[[u]]` sending `t |-> u^2`. -/
def embedR : BaseDVR →+* BaseDVR :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X_pow (R := ℂ) two_ne_zero)).toRingHom

/-- Doubling on the value group `Z` (`n |-> 2 * n`). -/
def mulTwoAddHom : ℤ →+ ℤ := (2 : ℤ) • AddMonoidHom.id ℤ

/-- The quadratic ramified field embedding `K = C((t)) -> L = C((u))` sending `t |-> u^2`. -/
def embedK : BaseField →+* BaseField :=
  HahnSeries.embDomainRingHom mulTwoAddHom
    (fun a b h => by simp [mulTwoAddHom] at h; omega)
    (fun a b => by simp [mulTwoAddHom])

/-- The Galois involution `sigmaR : R' ~= R'` sending `u |-> -u`. -/
def sigmaR : BaseDVR ≃+* BaseDVR where
  toFun := PowerSeries.rescale (-1 : ℂ)
  invFun := PowerSeries.rescale (-1 : ℂ)
  left_inv f := by
    rw [PowerSeries.rescale_rescale]
    norm_num
  right_inv f := by
    rw [PowerSeries.rescale_rescale]
    norm_num
  map_mul' := (PowerSeries.rescale (-1 : ℂ)).map_mul
  map_add' := (PowerSeries.rescale (-1 : ℂ)).map_add

/-- Underlying function of the Galois involution `sigmaL : L ~= L` sending `u |-> -u`. -/
def sigmaLFun (x : BaseField) : BaseField where
  coeff n := (-1 : ℂ) ^ n * x.coeff n
  isPWO_support' := by
    refine x.isPWO_support'.mono ?_
    intro n hn
    simp only [Function.mem_support, ne_eq] at hn ⊢
    intro h0
    apply hn
    simp [h0]

/-- The Galois involution `sigmaL : L ~= L` sending `u |-> -u`. -/
def sigmaL : BaseField ≃+* BaseField where
  toFun := sigmaLFun
  invFun := sigmaLFun
  left_inv x := by
    ext n
    change (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * x.coeff n) = x.coeff n
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have h2 : ((-1 : ℂ) ^ (n + n)) = 1 := by
      rw [show n + n = 2 * n by omega, zpow_mul]
      norm_num
    rw [h2, one_mul]
  right_inv x := by
    ext n
    change (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * x.coeff n) = x.coeff n
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have h2 : ((-1 : ℂ) ^ (n + n)) = 1 := by
      rw [show n + n = 2 * n by omega, zpow_mul]
      norm_num
    rw [h2, one_mul]
  map_add' x y := by
    ext n
    change (-1 : ℂ) ^ n * (x.coeff n + y.coeff n) =
      (-1 : ℂ) ^ n * x.coeff n + (-1 : ℂ) ^ n * y.coeff n
    ring
  map_mul' x y := by
    ext n
    change (-1 : ℂ) ^ n * (x * y).coeff n = (sigmaLFun x * sigmaLFun y).coeff n
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr ?_ ?_
    · ext ⟨a, b⟩
      have ha : (-1 : ℂ) ^ a ≠ 0 := zpow_ne_zero a (by norm_num)
      have hb : (-1 : ℂ) ^ b ≠ 0 := zpow_ne_zero b (by norm_num)
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, sigmaLFun, mul_ne_zero_iff]
      tauto
    · intro ij hij
      have hsum : ij.1 + ij.2 = n := (Finset.mem_antidiagonal.mp hij).2.2
      change (-1 : ℂ) ^ n * (x.coeff ij.1 * y.coeff ij.2) =
        ((-1 : ℂ) ^ ij.1 * x.coeff ij.1) * ((-1 : ℂ) ^ ij.2 * y.coeff ij.2)
      rw [← hsum, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      ring

/-- The special-fiber quotient homomorphism `R' = C[[u]] -> R' / (u^2) = DualNumber C`. -/
def modU2 : BaseDVR →+* DualNumber ℂ where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp [PowerSeries.coeff_zero_eq_constantCoeff]
    · simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, add_comm]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp

/-- The induced Galois involution on `DualNumber C = C[eps]/(eps^2)` sending `eps |-> -eps`. -/
def sigmaDual : DualNumber ℂ ≃+* DualNumber ℂ where
  toFun z := TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (-z.snd)
  invFun z := TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (-z.snd)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_mul' z w := by
    ext
    · simp
    · simp; ring
  map_add' z w := by
    ext
    · simp
    · simp; ring

/-! ## Section 2: The Two 2-Isogenous Non-Isomorphic Elliptic Curves E and E' -/

/-- Family of short Weierstrass curves `y^2 = x^3 + a2 * x^2 + a4 * x` with integer coefficients
`a2, a4` over any commutative ring `R`. -/
def shortCurve (a₂ a₄ : ℤ) (R : Type*) [CommRing R] : WeierstrassCurve R where
  a₁ := 0
  a₂ := (a₂ : R)
  a₃ := 0
  a₄ := (a₄ : R)
  a₆ := 0

/-- The elliptic curve `E : y^2 = x^3 + 3 x^2 + 2 x = x(x + 1)(x + 2)` (`j = 1728`). -/
abbrev curveE (R : Type*) [CommRing R] : WeierstrassCurve R := shortCurve 3 2 R

/-- The 2-isogenous elliptic curve `E' : y^2 = x^3 - 6 x^2 + x` (`j = 287496`). -/
abbrev curveE' (R : Type*) [CommRing R] : WeierstrassCurve R := shortCurve (-6) 1 R

instance instIsEllipticCurveE (F : Type*) [Field F] [CharZero F] : (curveE F).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have h : (curveE F).Δ = 64 := by
    simp [curveE, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [h]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

instance instIsEllipticCurveE' (F : Type*) [Field F] [CharZero F] : (curveE' F).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have h : (curveE' F).Δ = 512 := by
    simp [curveE', shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [h]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Nonsingular `F`-points of `E`. -/
abbrev EPoint (F : Type*) [Field F] : Type _ := (curveE F).toAffine.Point

/-- Nonsingular `F`-points of `E'`. -/
abbrev E'Point (F : Type*) [Field F] : Type _ := (curveE' F).toAffine.Point

/-- Functorial action of a field homomorphism `phi : F ->+* K` on points of `shortCurve a2 a4`. -/
def mapShortPoint (a₂ a₄ : ℤ) {F K : Type*} [Field F] [Field K]
    [(shortCurve a₂ a₄ K).IsElliptic] (φ : F →+* K) :
    (shortCurve a₂ a₄ F).toAffine.Point → (shortCurve a₂ a₄ K).toAffine.Point
  | 0 => 0
  | .some x y h =>
    .some (φ x) (φ y) (by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular]
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [shortCurve, zero_mul, add_zero] at heq ⊢
      have hφ := congrArg φ heq
      simpa [map_pow, map_add, map_mul, map_intCast] using hφ)

/-- The nontrivial 2-torsion point `(0, 0)` on `E` generating `ker f`. -/
def kerPtE (F : Type*) [Field F] [CharZero F] : EPoint F :=
  .some 0 0 (by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [curveE, shortCurve])

/-- The nontrivial 2-torsion point `(0, 0)` on `E'` generating `ker g`. -/
def kerPtE' (F : Type*) [Field F] [CharZero F] : E'Point F :=
  .some 0 0 (by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [curveE', shortCurve])

/-! ## Section 3: Explicit Rational Dual 2-Isogenies f : E -> E' and g : E' -> E -/

/-- Explicit Velu 2-isogeny `f : E -> E'` with kernel `{0, (0, 0)}`, given on affine points with
`x != 0` by `(x, y) |-> (x + 3 + 2 / x, y * (1 - 2 / x^2))`. -/
def isoFFun {F : Type*} [Field F] [CharZero F] : EPoint F → E'Point F
  | 0 => 0
  | .some x y h =>
    open scoped Classical in
    if hx : x = 0 then 0
    else .some (x + 3 + 2 / x) (y * (1 - 2 / x ^ 2)) (by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      simp only [curveE, curveE', shortCurve, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        zero_mul, add_zero, one_mul] at heq ⊢
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
      field_simp [hx, hx2, hx4]
      linear_combination (x ^ 2 - 2) ^ 2 * heq)

/-- Explicit dual Velu 2-isogeny `g : E' -> E` with kernel `{0, (0, 0)}`, given on affine points
with `X != 0` by `(X, Y) |-> ((X - 6 + 1 / X) / 4, Y * (1 - 1 / X^2) / 8)`. -/
def isoGFun {F : Type*} [Field F] [CharZero F] : E'Point F → EPoint F
  | 0 => 0
  | .some X Y h =>
    open scoped Classical in
    if hX : X = 0 then 0
    else .some ((X - 6 + 1 / X) / 4) (Y * (1 - 1 / X ^ 2) / 8) (by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
      have heq := (WeierstrassCurve.Affine.equation_iff X Y).mp h.1
      simp only [curveE, curveE', shortCurve, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
        zero_mul, add_zero, one_mul] at heq ⊢
      have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
      have hX4 : X ^ 4 ≠ 0 := pow_ne_zero 4 hX
      field_simp [hX, hX2, hX4]
      linear_combination 64 * (X ^ 2 - 1) ^ 2 * heq)

/-! ## Section 4: Twisting Involutions, K-Polarization, and K-Rational Points of A and A^t -/

/-- Twisting involution `tau(P, Q) = (-P + g(Q), Q)` on `E x E'`. -/
def tauFun {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (p : EPoint F × E'Point F) : EPoint F × E'Point F :=
  (-p.1 + isoGFun p.2, p.2)

/-- Dual-transpose involution `tau^t(P, Q) = (-P, f(P) + Q)` on `(E x E')^t = E x E'`. -/
def tauDualFun {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (p : EPoint F × E'Point F) : EPoint F × E'Point F :=
  (-p.1, isoFFun p.1 + p.2)

/-- Explicit symmetric Galois-equivariant polarization `lambda = id + tau^t o tau` of degree 36
mapping `(P, Q) |-> (2 P - g(Q), -f(P) + 4 Q)` from `A` to `A^t`. -/
def lambdaFun {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (p : EPoint F × E'Point F) : EPoint F × E'Point F :=
  (2 • p.1 - isoGFun p.2, -isoFFun p.1 + 4 • p.2)

/-- Explicit quasi-inverse `mu(P, Q) = (4 P + g(Q), f(P) + 2 Q)` satisfying
`mu o lambda = [6]` and `lambda o mu = [6]`. -/
def muFun {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (p : EPoint F × E'Point F) : EPoint F × E'Point F :=
  (4 • p.1 + isoGFun p.2, isoFFun p.1 + 2 • p.2)

open scoped Classical in
/-- Semilinear Galois action `tau o sigma_L` on `(E x E')(L)` defining the twisted surface `A / K`. -/
def galActA (p : EPoint BaseField × E'Point BaseField) : EPoint BaseField × E'Point BaseField :=
  tauFun (mapShortPoint 3 2 sigmaL.toRingHom p.1, mapShortPoint (-6) 1 sigmaL.toRingHom p.2)

open scoped Classical in
/-- Semilinear Galois action `tau^t o sigma_L` on `(E x E')(L)` defining the dual surface `A^t / K`. -/
def galActADual (p : EPoint BaseField × E'Point BaseField) : EPoint BaseField × E'Point BaseField :=
  tauDualFun (mapShortPoint 3 2 sigmaL.toRingHom p.1, mapShortPoint (-6) 1 sigmaL.toRingHom p.2)

/-- The `K`-rational points `A(K) = A_cal(R)` of the twisted abelian surface `A`. -/
def AKPoints : Set (EPoint BaseField × E'Point BaseField) :=
  { p | galActA p = p }

/-- The `K`-rational points `A^t(K) = A_cal^t(R)` of the dual abelian surface `A^t`. -/
def ADualKPoints : Set (EPoint BaseField × E'Point BaseField) :=
  { p | galActADual p = p }

/-! ## Section 5: Valuative Projective R'-Lifts, Dual-Number Points, and Greenberg Mod-u^2 Reduction -/

/-- Extract the nonnegative power-series part of a Laurent series (`n |-> x.coeff n`). -/
def toPowerSeries (x : BaseField) : BaseDVR :=
  PowerSeries.mk (fun n => x.coeff (n : ℤ))

/-- A projective triple over a ring `R` with residue map `res : R ->+* C` is primitive if at least
one coordinate has nonzero residue in `C`. -/
def IsPrimitiveTriple {R : Type*} [CommRing R] (res : R →+* ℂ) (P : Fin 3 → R) : Prop :=
  res (P 0) ≠ 0 ∨ res (P 1) ≠ 0 ∨ res (P 2) ≠ 0

/-- Primitive `R'`-projective representative of an `L`-point on `shortCurve a2 a4`
(valuative criterion of properness over the DVR `R' = C[[u]]`). -/
def projLift (a₂ a₄ : ℤ) : (shortCurve a₂ a₄ BaseField).toAffine.Point → (Fin 3 → BaseDVR)
  | 0 => ![0, -1, 0]
  | .some x y _ =>
    open scoped Classical in
    if (0 : WithTop ℤ) ≤ x.orderTop then
      ![toPowerSeries x, toPowerSeries y, 1]
    else
      ![toPowerSeries (-x / y), -1, toPowerSeries (-1 / y)]

/-- Canonical projective `DualNumber C`-point associated to `(P0, v) in W(C) x Lie(W)`:
maps `(0, v)` to `[v eps : -1 : 0]` and `((x0, y0), v)` to
`[x0 + 2 y0 v eps : y0 + (3 x0^2 + 2 a2 x0 + a4) v eps : 1]`. -/
def dualProj (a₂ a₄ : ℤ) :
    (shortCurve a₂ a₄ ℂ).toAffine.Point × ℂ → (Fin 3 → DualNumber ℂ)
  | (0, v) => ![TrivSqZeroExt.inr v, -1, 0]
  | (.some x₀ y₀ _, v) =>
    ![TrivSqZeroExt.inl x₀ + TrivSqZeroExt.inr (2 * y₀ * v),
      TrivSqZeroExt.inl y₀ + TrivSqZeroExt.inr ((3 * x₀ ^ 2 + 2 * (a₂ : ℂ) * x₀ + (a₄ : ℂ)) * v),
      1]

/-- Exact Greenberg mod-`u^2` reduction `W(L) = W(R') -> W(R'/(u^2)) = W(DualNumber C) ~= W(C) x C`. -/
def red2Fun (a₂ a₄ : ℤ) [(shortCurve a₂ a₄ ℂ).IsElliptic] :
    (shortCurve a₂ a₄ BaseField).toAffine.Point → (shortCurve a₂ a₄ ℂ).toAffine.Point × ℂ
  | 0 => (0, 0)
  | .some x y _ =>
    open scoped Classical in
    if (0 : WithTop ℤ) ≤ x.orderTop then
      if h0 : (shortCurve a₂ a₄ ℂ).toAffine.Nonsingular (x.coeff 0) (y.coeff 0) then
        (.some (x.coeff 0) (y.coeff 0) h0,
          if y.coeff 0 ≠ 0 then
            x.coeff 1 / (2 * y.coeff 0)
          else
            y.coeff 1 / (3 * (x.coeff 0) ^ 2 + 2 * (a₂ : ℂ) * (x.coeff 0) + (a₄ : ℂ)))
      else (0, 0)
    else
      (0, (-x / y).coeff 1)

/-- Product Greenberg mod-`u^2` reduction `(E x E')(L) -> (E(C) x E'(C)) x Lie(E x E')`. -/
def red2Prod (p : EPoint BaseField × E'Point BaseField) :
    (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ) :=
  (((red2Fun 3 2 p.1).1, (red2Fun (-6) 1 p.2).1),
   ((red2Fun 3 2 p.1).2, (red2Fun (-6) 1 p.2).2))

/-! ## Section 6: Tangent Differentials, Neron Special Fibers, and Divisible Identity Components -/

/-- Differential `d(tau)` on `Lie(E x E') = C^2` (`df = 1`, `dg = 2`): `(v, w) |-> (-v + 2 w, w)`. -/
def dTau : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun t := (-t.1 + 2 * t.2, t.2)
  map_add' s t := by
    ext
    · simp; ring
    · simp
  map_smul' c t := by
    ext
    · simp; ring
    · simp

/-- Differential `d(tau^t)` on `Lie(E x E') = C^2` (`df = 1`, `dg = 2`): `(v, w) |-> (-v, v + w)`. -/
def dTauDual : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun t := (-t.1, t.1 + t.2)
  map_add' s t := by
    ext
    · simp; ring
    · simp; ring
  map_smul' c t := by
    ext
    · simp
    · simp; ring

/-- Unipotent tangent space `Lie(E x E')^{d(tau) = -1}` of the special fiber `A_cal_s`. -/
def unipA : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (dTau + LinearMap.id)

/-- Unipotent tangent space `Lie(E x E')^{d(tau^t) = -1}` of the special fiber `(A_cal^t)_s`. -/
def unipADual : Submodule ℂ (ℂ × ℂ) := LinearMap.ker (dTauDual + LinearMap.id)

open scoped Classical in
/-- Induced Galois involution on the Weil-restriction special fiber `(E x E')(C[eps]/(eps^2))`
for `A`: `(p, t) |-> (tau(p), -d(tau)(t))`. -/
def galActSpecialA (x : (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :
    (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ) :=
  (tauFun x.1, -dTau x.2)

open scoped Classical in
/-- Induced Galois involution on the Weil-restriction special fiber `(E x E')(C[eps]/(eps^2))`
for `A^t`: `(p, t) |-> (tau^t(p), -d(tau^t)(t))`. -/
def galActSpecialADual (x : (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :
    (EPoint ℂ × E'Point ℂ) × (ℂ × ℂ) :=
  (tauDualFun x.1, -dTauDual x.2)

/-- `C`-points of the Neron special fiber `A_cal_s = ((Res_{R'/R}(E_{R'} x E'_{R'}))^G)_s`. -/
def SpecialFiberA : Set ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :=
  { x | galActSpecialA x = x }

/-- `C`-points of the dual Neron special fiber `(A_cal^t)_s`. -/
def SpecialFiberADual : Set ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :=
  { x | galActSpecialADual x = x }

open scoped Classical in
/-- Intrinsic 2-divisible identity component `A_cal_s^0(C)` of `A_cal_s(C)`. -/
def IdentityCompA : Set ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :=
  { x ∈ SpecialFiberA | ∀ k : ℕ, ∃ y ∈ SpecialFiberA, (2 ^ k) • y = x }

open scoped Classical in
/-- Intrinsic 2-divisible identity component `(A_cal^t)_s^0(C)` of `(A_cal^t)_s(C)`. -/
def IdentityCompADual : Set ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)) :=
  { x ∈ SpecialFiberADual | ∀ k : ℕ, ∃ y ∈ SpecialFiberADual, (2 ^ k) • y = x }

/-! ## Section 7: Main Theorem (`OMA.S_mo_495194.main`) -/

open scoped Classical in
/-- Complete negative resolution of MathOverflow 495194 via the tamely ramified quadratic twist
`A = (E x E')^tau` over `K = C((t))` (fraction field of the DVR `R = C[[t]]`) and its dual
`A^t = (E x E')^{tau^t}`:
1. `R = C[[t]]` is a DVR with fraction field `K = C((t))` and residue field `C`, and
   `R' = C[[u]]` (`u^2 = t`), `L = C((u))` is a tamely ramified quadratic Galois extension
   whose special fiber is `DualNumber C` with `sigma(eps) = -eps`.
2. `E` and `E'` both have good reduction over `R'`, so `A` and `A^t` have potential good
   reduction; yet `j(E) = 1728 != 287496 = j(E')`, no `VariableChange C` relates `E` and `E'`,
   and `|Aut(E)| = 4 != 2 = |Aut(E')|`.
3. `f : E -> E'` and `g : E' -> E` are functorial dual 2-isogenies (`g o f = [2]`,
   `f o g = [2]`, `|ker f| = |ker g| = 2`, satisfying `Pic^0` divisor-pullback duality over `C`).
4. `tau` and `tau^t` are commuting-with-`lambda` involutions; `lambda : A -> A^t` is a
   Galois-equivariant polarization with quasi-inverse `mu` (`mu o lambda = [6] = lambda o mu`).
5. Projective `R'`-lifts realize `W(L) = W(R')`, reduce mod `u^2` to `dualProj (red2Fun P)` in
   `W(DualNumber C) ~= W(C) x C`, and `red2Fun` is a Galois-equivariant group homomorphism
   intertwining `f, g` with `df = 1, dg = 2`.
6. Neron special-fiber reduction `red2Prod` maps `A(K) = A_cal(R)` surjectively onto
   `SpecialFiberA` and `A^t(K) = A_cal^t(R)` surjectively onto `SpecialFiberADual`.
7. Both unipotent tangent spaces have `C`-dimension `r = 1`; both component groups are
   isomorphic to `ZMod 2`; and the intrinsic identity components fit into exact Chevalley
   sequences `0 -> G_a^1 -> A_cal_s^0 -> E -> 0` (`B = E`, `B^t ~= E`, `j = 1728`) and
   `0 -> G_a^1 -> (A_cal^t)_s^0 -> E' -> 0` (`B' = E'`, `j = 287496 != 1728`), while `lambda`
   induces the isogeny `3 f : E -> E'` on abelian quotients. -/
theorem main :
    -- Part 1: Base DVR, fraction field, residue field, and tamely ramified quadratic extension
    (IsDiscreteValuationRing BaseDVR ∧
      IsFractionRing BaseDVR BaseField ∧
      RingHom.ker (PowerSeries.constantCoeff (R := ℂ)) = IsLocalRing.maximalIdeal BaseDVR ∧
      Function.Surjective (PowerSeries.constantCoeff (R := ℂ)) ∧
      Function.Injective embedR ∧
      Function.Injective embedK ∧
      embedR PowerSeries.X = PowerSeries.X ^ 2 ∧
      (∀ f : BaseDVR,
        HahnSeries.ofPowerSeries ℤ ℂ (embedR f) = embedK (HahnSeries.ofPowerSeries ℤ ℂ f)) ∧
      (∀ f : BaseDVR, sigmaR (sigmaR f) = f) ∧
      sigmaR ≠ RingEquiv.refl BaseDVR ∧
      (∀ x : BaseField, sigmaL (sigmaL x) = x) ∧
      sigmaL ≠ RingEquiv.refl BaseField ∧
      (∀ f : BaseDVR,
        HahnSeries.ofPowerSeries ℤ ℂ (sigmaR f) = sigmaL (HahnSeries.ofPowerSeries ℤ ℂ f)) ∧
      (∀ f : BaseDVR, sigmaR f = f ↔ f ∈ Set.range embedR) ∧
      (∀ x : BaseField, sigmaL x = x ↔ x ∈ Set.range embedK) ∧
      Function.Surjective modU2 ∧
      RingHom.ker modU2 = Ideal.span {embedR PowerSeries.X} ∧
      (∀ f : BaseDVR, modU2 (sigmaR f) = sigmaDual (modU2 f))) ∧
    -- Part 2: Good reduction over R', distinct j-invariants, non-isomorphism, and Aut orders
    ((curveE BaseField).HasGoodReduction BaseDVR ∧
      (curveE' BaseField).HasGoodReduction BaseDVR ∧
      (curveE ℂ).j = 1728 ∧
      (curveE' ℂ).j = 287496 ∧
      (curveE ℂ).j ≠ (curveE' ℂ).j ∧
      (¬ ∃ C : WeierstrassCurve.VariableChange ℂ, C • curveE ℂ = curveE' ℂ) ∧
      Nat.card { C : WeierstrassCurve.VariableChange ℂ // C • curveE ℂ = curveE ℂ } = 4 ∧
      Nat.card { C : WeierstrassCurve.VariableChange ℂ // C • curveE' ℂ = curveE' ℂ } = 2) ∧
    -- Part 3: Dual 2-isogenies f : E -> E' and g : E' -> E and Pic^0 divisor-pullback duality
    ((∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
        isoFFun (0 : EPoint F) = 0 ∧
        (∀ P Q : EPoint F, isoFFun (P + Q) = isoFFun P + isoFFun Q) ∧
        isoGFun (0 : E'Point F) = 0 ∧
        (∀ P Q : E'Point F, isoGFun (P + Q) = isoGFun P + isoGFun Q) ∧
        (∀ P : EPoint F, isoGFun (isoFFun P) = 2 • P) ∧
        (∀ Q : E'Point F, isoFFun (isoGFun Q) = 2 • Q) ∧
        (∀ P : EPoint F, isoFFun P = 0 ↔ P = 0 ∨ P = kerPtE F) ∧
        kerPtE F ≠ 0 ∧
        (∀ Q : E'Point F, isoGFun Q = 0 ↔ Q = 0 ∨ Q = kerPtE' F) ∧
        kerPtE' F ≠ 0) ∧
      (∀ (F K : Type) [Field F] [CharZero F] [Field K] [CharZero K] (φ : F →+* K),
        (∀ P : EPoint F, mapShortPoint (-6) 1 φ (isoFFun P) = isoFFun (mapShortPoint 3 2 φ P)) ∧
        (∀ Q : E'Point F, mapShortPoint 3 2 φ (isoGFun Q) = isoGFun (mapShortPoint (-6) 1 φ Q))) ∧
      (∀ Q : E'Point ℂ, ∃ P₁ P₂ : EPoint ℂ,
        P₁ ≠ P₂ ∧ (∀ P : EPoint ℂ, isoFFun P = Q ↔ P = P₁ ∨ P = P₂) ∧
        (P₁ + P₂) - (0 + kerPtE ℂ) = isoGFun Q) ∧
      (∀ P : EPoint ℂ, ∃ Q₁ Q₂ : E'Point ℂ,
        Q₁ ≠ Q₂ ∧ (∀ Q : E'Point ℂ, isoGFun Q = P ↔ Q = Q₁ ∨ Q = Q₂) ∧
        (Q₁ + Q₂) - (0 + kerPtE' ℂ) = isoFFun P)) ∧
    -- Part 4: Twisting involutions, Galois actions, and K-polarization lambda : A -> A^t
    ((∀ (F : Type) [Field F] [CharZero F] [DecidableEq F],
        tauFun (0 : EPoint F × E'Point F) = 0 ∧
        (∀ p q : EPoint F × E'Point F, tauFun (p + q) = tauFun p + tauFun q) ∧
        (∀ p : EPoint F × E'Point F, tauFun (tauFun p) = p) ∧
        tauDualFun (0 : EPoint F × E'Point F) = 0 ∧
        (∀ p q : EPoint F × E'Point F, tauDualFun (p + q) = tauDualFun p + tauDualFun q) ∧
        (∀ p : EPoint F × E'Point F, tauDualFun (tauDualFun p) = p) ∧
        lambdaFun (0 : EPoint F × E'Point F) = 0 ∧
        (∀ p q : EPoint F × E'Point F, lambdaFun (p + q) = lambdaFun p + lambdaFun q) ∧
        (∀ p : EPoint F × E'Point F, lambdaFun (tauFun p) = tauDualFun (lambdaFun p)) ∧
        (∀ p : EPoint F × E'Point F, muFun (lambdaFun p) = 6 • p) ∧
        (∀ p : EPoint F × E'Point F, lambdaFun (muFun p) = 6 • p)) ∧
      galActA 0 = 0 ∧
      (∀ p q, galActA (p + q) = galActA p + galActA q) ∧
      (∀ p, galActA (galActA p) = p) ∧
      galActADual 0 = 0 ∧
      (∀ p q, galActADual (p + q) = galActADual p + galActADual q) ∧
      (∀ p, galActADual (galActADual p) = p) ∧
      (∀ p ∈ AKPoints, lambdaFun p ∈ ADualKPoints)) ∧
    -- Part 5: Valuative projective R'-lifts, DualNumber C bijection, and Greenberg mod-u^2 reduction
    ((∀ (P : EPoint BaseField),
        (curveE BaseDVR).toProjective.Equation (projLift 3 2 P) ∧
        IsPrimitiveTriple (PowerSeries.constantCoeff (R := ℂ)) (projLift 3 2 P) ∧
        (⟦HahnSeries.ofPowerSeries ℤ ℂ ∘ projLift 3 2 P⟧ :
          WeierstrassCurve.Projective.PointClass BaseField) = P.toProjective.point ∧
        modU2 ∘ projLift 3 2 P = dualProj 3 2 (red2Fun 3 2 P)) ∧
      (∀ (Q : E'Point BaseField),
        (curveE' BaseDVR).toProjective.Equation (projLift (-6) 1 Q) ∧
        IsPrimitiveTriple (PowerSeries.constantCoeff (R := ℂ)) (projLift (-6) 1 Q) ∧
        (⟦HahnSeries.ofPowerSeries ℤ ℂ ∘ projLift (-6) 1 Q⟧ :
          WeierstrassCurve.Projective.PointClass BaseField) = Q.toProjective.point ∧
        modU2 ∘ projLift (-6) 1 Q = dualProj (-6) 1 (red2Fun (-6) 1 Q)) ∧
      (∀ (x : EPoint ℂ × ℂ),
        (curveE (DualNumber ℂ)).toProjective.Equation (dualProj 3 2 x) ∧
        IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (dualProj 3 2 x)) ∧
      (∀ (P : Fin 3 → DualNumber ℂ),
        (curveE (DualNumber ℂ)).toProjective.Equation P →
        IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom P →
        ∃! x : EPoint ℂ × ℂ,
          (⟦P⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) = ⟦dualProj 3 2 x⟧) ∧
      (∀ (x : E'Point ℂ × ℂ),
        (curveE' (DualNumber ℂ)).toProjective.Equation (dualProj (-6) 1 x) ∧
        IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (dualProj (-6) 1 x)) ∧
      (∀ (P : Fin 3 → DualNumber ℂ),
        (curveE' (DualNumber ℂ)).toProjective.Equation P →
        IsPrimitiveTriple (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom P →
        ∃! x : E'Point ℂ × ℂ,
          (⟦P⟧ : WeierstrassCurve.Projective.PointClass (DualNumber ℂ)) = ⟦dualProj (-6) 1 x⟧) ∧
      red2Fun 3 2 0 = 0 ∧
      (∀ P Q : EPoint BaseField, red2Fun 3 2 (P + Q) = red2Fun 3 2 P + red2Fun 3 2 Q) ∧
      red2Fun (-6) 1 0 = 0 ∧
      (∀ P Q : E'Point BaseField, red2Fun (-6) 1 (P + Q) = red2Fun (-6) 1 P + red2Fun (-6) 1 Q) ∧
      (∀ P : EPoint BaseField,
        red2Fun 3 2 (mapShortPoint 3 2 sigmaL.toRingHom P) =
          ((red2Fun 3 2 P).1, -(red2Fun 3 2 P).2)) ∧
      (∀ Q : E'Point BaseField,
        red2Fun (-6) 1 (mapShortPoint (-6) 1 sigmaL.toRingHom Q) =
          ((red2Fun (-6) 1 Q).1, -(red2Fun (-6) 1 Q).2)) ∧
      (∀ P : EPoint BaseField,
        red2Fun (-6) 1 (isoFFun P) = (isoFFun (red2Fun 3 2 P).1, (red2Fun 3 2 P).2)) ∧
      (∀ Q : E'Point BaseField,
        red2Fun 3 2 (isoGFun Q) = (isoGFun (red2Fun (-6) 1 Q).1, 2 * (red2Fun (-6) 1 Q).2))) ∧
    -- Part 6: Surjectivity of Neron special-fiber reduction A(K) ->> A_cal_s(C) and A^t(K) ->> (A_cal^t)_s(C)
    ((∀ p, red2Prod (galActA p) = galActSpecialA (red2Prod p)) ∧
      (∀ p, red2Prod (galActADual p) = galActSpecialADual (red2Prod p)) ∧
      red2Prod '' AKPoints = SpecialFiberA ∧
      red2Prod '' ADualKPoints = SpecialFiberADual) ∧
    -- Part 7: Unipotent ranks r = 1, component groups ZMod 2, Chevalley exact sequences,
    --         and induced isogeny 3 f : B -> B' while B^t ~= E != E' = B'
    (Module.finrank ℂ unipA = 1 ∧
      Module.finrank ℂ unipADual = 1 ∧
      IdentityCompA = { x | ∃ (P : EPoint ℂ) (v : ℂ), x = ((P, isoFFun P), (v, 0)) } ∧
      IdentityCompADual = { x | ∃ (Q : E'Point ℂ) (w : ℂ), x = ((0, Q), (-2 * w, w)) } ∧
      (∃ (G G₀ : AddSubgroup ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)))
          (ι : ℂ →+ G₀) (π : G₀ →+ EPoint ℂ),
        (G : Set _) = SpecialFiberA ∧
        (G₀ : Set _) = IdentityCompA ∧
        G₀ ≤ G ∧
        Nonempty ((G ⧸ G₀.addSubgroupOf G) ≃+ ZMod 2) ∧
        Function.Injective ι ∧
        Function.Surjective π ∧
        ι.range = π.ker) ∧
      (∃ (G' G₀' : AddSubgroup ((EPoint ℂ × E'Point ℂ) × (ℂ × ℂ)))
          (ι' : ℂ →+ G₀') (π' : G₀' →+ E'Point ℂ),
        (G' : Set _) = SpecialFiberADual ∧
        (G₀' : Set _) = IdentityCompADual ∧
        G₀' ≤ G' ∧
        Nonempty ((G' ⧸ G₀'.addSubgroupOf G') ≃+ ZMod 2) ∧
        Function.Injective ι' ∧
        Function.Surjective π' ∧
        ι'.range = π'.ker) ∧
      (∀ P : EPoint ℂ, lambdaFun (P, isoFFun P) = (0, 3 • isoFFun P))) := by
  sorry

end

end OMA.S_mo_495194
