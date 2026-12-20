import Mathlib

/-!
# Algebraic Obstruction to Gluing the Betti and de Rham Stacks

Source: https://mathoverflow.net/questions/476738
Credit: @chenyangsu (formalization and proof following the algebraic obstruction of @alecdibble, note #1694933)

MathOverflow question 476738 asks whether, for a complex algebraic variety X, one can glue
its de Rham stack X_dR and Betti stack X_B into a family over a base such as A^1_C / G_m
(with fiber X_dR over the origin and X_B elsewhere) so that parallel transport induces
Riemann-Hilbert.

Following @alecdibble (#1694933), for a smooth projective elliptic curve E over a field k of
characteristic 0 (in particular k = C), the rank-1 de Rham moduli space Pic^natural(E) is
isomorphic to the universal vector extension E^natural of E (a non-trivial G_a-torsor over E
whose only global algebraic functions are constants k), whereas the rank-1 Betti moduli space
is the 2-dimensional algebraic torus (G_m)^2 (which is affine of dimension 2 and carries
nonconstant global algebraic functions).

This statement formalizes:
1. The general complete-DVR global-section rigidity obstruction: for any flat, finite-type
   scheme f : X -> Spec R over a complete discrete valuation ring R with residue field k
   and any field L extending R (such as FractionRing R or its algebraic closure), if the
   special fiber X_k is smooth over k, has a k-point, and satisfies Gamma(X_k, O) = k,
   and the fiber X_L is integral, then Gamma(X_L, O) = L.
2. Concrete construction in Mathlib Scheme of the universal vector extension E^natural of
   the elliptic curve E : Y^2 Z = X^3 - X Z^2 (by gluing the two affine charts (E \ {infty}) x A^1
   and (E \ {Y = 0}) x A^1 along the canonical non-trivial additive cocycle z_1 = z_0 + (x^2 - 1)/y
   representing a nonzero class in H^1(E, O_E)) and the 2-dimensional torus (G_m)^2, establishing
   that E^natural is smooth with Gamma(E^natural, O) = k while Gamma((G_m)^2, O) != k.
3. Non-existence of any flat finite-type scheme over a complete DVR R with characteristic-0
   residue field k interpolating between E^natural (special fiber) and (G_m)^2 (generic or
   geometric generic fiber).
4. Non-existence of any flat finite-type scheme over A^1_k = Spec k[t] (in particular A^1_C)
   whose fiber at the origin is E^natural and whose generic or geometric generic fiber is (G_m)^2.

Scope note (following @alecdibble #1694933): this rules out an algebraic finite-type scheme
interpolation at the level of Picard moduli over a complete DVR or A^1_C (and hence over
A^1_C / G_m by pullback along the smooth cover A^1_C -> A^1_C / G_m); it leaves open
non-algebraic, analytic, or condensed constructions such as Scholze's analytic Riemann-Hilbert
identification.
-/

universe u

namespace OMA.S_mo_476738

open AlgebraicGeometry CategoryTheory Limits

/-- Coordinate ring `k[x, y, z_0] / (y^2 - x^3 + x)` of the affine chart `(E \ {infty}) x A^1`
of the universal vector extension `E^natural` of `E : Y^2 Z = X^3 - X Z^2`. -/
abbrev UveChart0Ring (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 3) k ⧸
    Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 + MvPolynomial.X 0} :
      Set (MvPolynomial (Fin 3) k))

/-- Coordinate ring `k[u, w, z_1] / (u^3 - u w^2 - w)` of the affine chart `{Y != 0} x A^1`
around infinity of the universal vector extension `E^natural` of `E : Y^2 Z = X^3 - X Z^2`. -/
abbrev UveChart1Ring (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 3) k ⧸
    Ideal.span ({MvPolynomial.X 0 ^ 3 - MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1} :
      Set (MvPolynomial (Fin 3) k))

/-- Coordinate `x` on the chart `U_0 = (E \ {infty}) x A^1`. -/
noncomputable def uveX (k : Type u) [CommRing k] : UveChart0Ring k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- Coordinate `y` on the chart `U_0 = (E \ {infty}) x A^1`. -/
noncomputable def uveY (k : Type u) [CommRing k] : UveChart0Ring k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- Fiber coordinate `z_0` on the chart `U_0 = (E \ {infty}) x A^1`. -/
noncomputable def uveZ0 (k : Type u) [CommRing k] : UveChart0Ring k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 2)

/-- Coordinate `u = X / Y` on the chart `U_1 = {Y != 0} x A^1`. -/
noncomputable def uveU (k : Type u) [CommRing k] : UveChart1Ring k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- Coordinate `w = Z / Y` on the chart `U_1 = {Y != 0} x A^1`. -/
noncomputable def uveW (k : Type u) [CommRing k] : UveChart1Ring k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- Fiber coordinate `z_1` on the chart `U_1 = {Y != 0} x A^1`. -/
noncomputable def uveZ1 (k : Type u) [CommRing k] : UveChart1Ring k :=
  Ideal.Quotient.mk _ (MvPolynomial.X 2)

/-- Overlap ring `k[x, y, z_0]/(y^2 - x^3 + x)[1/y]` on `(U_0 cap U_1)`. -/
abbrev UveOverlap0Ring (k : Type u) [CommRing k] : Type u :=
  Localization.Away (uveY k)

/-- Overlap ring `k[u, w, z_1]/(u^3 - u w^2 - w)[1/w]` on `(U_0 cap U_1)`. -/
abbrev UveOverlap1Ring (k : Type u) [CommRing k] : Type u :=
  Localization.Away (uveW k)

/-- Transition map on chart 1 into the overlap ring of chart 0:
`u |-> x / y`, `w |-> 1 / y`, `z_1 |-> z_0 + (x^2 - 1) / y`. -/
noncomputable def uveFwdBase (k : Type u) [CommRing k] :
    UveChart1Ring k →+* UveOverlap0Ring k :=
  let i0 : UveChart0Ring k →+* UveOverlap0Ring k :=
    algebraMap (UveChart0Ring k) (UveOverlap0Ring k)
  let x : UveOverlap0Ring k := i0 (uveX k)
  let z0 : UveOverlap0Ring k := i0 (uveZ0 k)
  let yinv : UveOverlap0Ring k := IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)
  let base : k →+* UveOverlap0Ring k := i0.comp (algebraMap k (UveChart0Ring k))
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom base ![x * yinv, yinv, z0 + (x ^ 2 - 1) * yinv])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_sub, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hyrel : i0 (uveY k) ^ 2 - x ^ 3 + x = 0 := by
        have hrel : uveY k ^ 2 - uveX k ^ 3 + uveX k = 0 := by
          change Ideal.Quotient.mk _ _ = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
        have hmap := congrArg i0 hrel
        simp only [map_add, map_sub, map_pow, map_zero] at hmap
        exact hmap
      have hyinv : i0 (uveY k) * yinv = 1 :=
        IsLocalization.Away.mul_invSelf (S := UveOverlap0Ring k) (uveY k)
      have hcalc : (x * yinv) ^ 3 - (x * yinv) * yinv ^ 2 - yinv =
          -(i0 (uveY k) ^ 2 - x ^ 3 + x) * yinv ^ 3 +
          (i0 (uveY k) * yinv - 1) * (i0 (uveY k) * yinv + 1) * yinv := by
        ring
      rw [hcalc, hyrel, hyinv]
      ring)

/-- Forward transition ring homomorphism `UveOverlap1Ring k -> UveOverlap0Ring k`. -/
noncomputable def uveFwd (k : Type u) [CommRing k] :
    UveOverlap1Ring k →+* UveOverlap0Ring k :=
  IsLocalization.Away.lift (uveW k) (S := UveOverlap1Ring k) (g := uveFwdBase k) (by
    have hval : uveFwdBase k (uveW k) =
        IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
      simp [uveFwdBase, uveW]
    rw [hval, isUnit_iff_exists_inv]
    exact ⟨algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k), by
      rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (S := UveOverlap0Ring k) (uveY k)⟩)

/-- Inverse transition map on chart 0 into the overlap ring of chart 1:
`x |-> u / w`, `y |-> 1 / w`, `z_0 |-> z_1 - (u^2 - w^2) / w`. -/
noncomputable def uveBwdBase (k : Type u) [CommRing k] :
    UveChart0Ring k →+* UveOverlap1Ring k :=
  let i1 : UveChart1Ring k →+* UveOverlap1Ring k :=
    algebraMap (UveChart1Ring k) (UveOverlap1Ring k)
  let u : UveOverlap1Ring k := i1 (uveU k)
  let w : UveOverlap1Ring k := i1 (uveW k)
  let z1 : UveOverlap1Ring k := i1 (uveZ1 k)
  let winv : UveOverlap1Ring k := IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k)
  let base : k →+* UveOverlap1Ring k := i1.comp (algebraMap k (UveChart1Ring k))
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom base ![u * winv, winv, z1 - (u ^ 2 - w ^ 2) * winv])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_sub, map_add, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hwrel : u ^ 3 - u * w ^ 2 - w = 0 := by
        have hrel : uveU k ^ 3 - uveU k * uveW k ^ 2 - uveW k = 0 := by
          change Ideal.Quotient.mk _ _ = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
        have hmap := congrArg i1 hrel
        simp only [map_sub, map_mul, map_pow, map_zero] at hmap
        exact hmap
      have hwinv : w * winv = 1 :=
        IsLocalization.Away.mul_invSelf (S := UveOverlap1Ring k) (uveW k)
      have hcalc : winv ^ 2 - (u * winv) ^ 3 + u * winv =
          -(u ^ 3 - u * w ^ 2 - w) * winv ^ 3 +
          u * (1 - w * winv) * (1 + w * winv) * winv +
          (1 - w * winv) * winv ^ 2 := by
        ring
      rw [hcalc, hwrel, hwinv]
      ring)

/-- Backward transition ring homomorphism `UveOverlap0Ring k -> UveOverlap1Ring k`. -/
noncomputable def uveBwd (k : Type u) [CommRing k] :
    UveOverlap0Ring k →+* UveOverlap1Ring k :=
  IsLocalization.Away.lift (uveY k) (S := UveOverlap0Ring k) (g := uveBwdBase k) (by
    have hval : uveBwdBase k (uveY k) =
        IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) := by
      simp [uveBwdBase, uveY]
    rw [hval, isUnit_iff_exists_inv]
    exact ⟨algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k), by
      rw [mul_comm]; exact IsLocalization.Away.mul_invSelf (S := UveOverlap1Ring k) (uveW k)⟩)

set_option maxHeartbeats 400000 in
/-- Explicit gluing ring isomorphism `UveOverlap1Ring k ≃+* UveOverlap0Ring k`. -/
noncomputable def uveTransitionEquiv (k : Type u) [CommRing k] :
    UveOverlap1Ring k ≃+* UveOverlap0Ring k :=
  RingEquiv.ofRingHom (uveFwd k) (uveBwd k)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (uveY k))
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply]
        have h1 : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k)
            (Ideal.Quotient.mk _ (MvPolynomial.C c))) =
            algebraMap (UveChart1Ring k) (UveOverlap1Ring k)
              (Ideal.Quotient.mk _ (MvPolynomial.C c)) := by
          rw [uveBwd, IsLocalization.Away.lift_eq]
          simp only [uveBwdBase, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
          rfl
        rw [h1, uveFwd, IsLocalization.Away.lift_eq]
        simp only [uveFwdBase, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        rfl
      · intro i
        have hwinv : uveFwd k (IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k)) =
            algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k) := by
          have hmul : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k)) *
              uveFwd k (IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k)) = 1 := by
            rw [← map_mul, IsLocalization.Away.mul_invSelf (S := UveOverlap1Ring k), map_one]
          have hw : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k)) =
              IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
            rw [uveFwd, IsLocalization.Away.lift_eq]
            simp [uveFwdBase, uveW]
          rw [hw] at hmul
          have hy := IsLocalization.Away.mul_invSelf (S := UveOverlap0Ring k) (uveY k)
          calc uveFwd k (IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k))
              = (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k) *
                  IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)) *
                  uveFwd k (IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k)) := by
                    rw [hy, one_mul]
            _ = algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k) *
                  (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) *
                  uveFwd k (IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k))) := by
                    rw [mul_assoc]
            _ = algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k) := by rw [hmul, mul_one]
        fin_cases i
        · simp only [RingHom.comp_apply, RingHom.id_apply]
          have h1 : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k)) =
              algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k) *
              IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) := by
            rw [uveBwd, IsLocalization.Away.lift_eq]
            simp [uveBwdBase, uveX]
          have h2 : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k)) =
              algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k) *
              IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
            rw [uveFwd, IsLocalization.Away.lift_eq]
            simp [uveFwdBase, uveU]
          change uveFwd k (uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k))) =
            algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k)
          rw [h1, map_mul, h2, hwinv, mul_assoc,
            mul_comm (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)),
            IsLocalization.Away.mul_invSelf (S := UveOverlap0Ring k), mul_one]
        · simp only [RingHom.comp_apply, RingHom.id_apply]
          change uveFwd k (uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k))) =
            algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k)
          have h1 : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k)) =
              IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) := by
            rw [uveBwd, IsLocalization.Away.lift_eq]
            simp [uveBwdBase, uveY]
          rw [h1, hwinv]
        · simp only [RingHom.comp_apply, RingHom.id_apply]
          change uveFwd k (uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveZ0 k))) =
            algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveZ0 k)
          have h1 : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveZ0 k)) =
              algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveZ1 k) -
              (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k) ^ 2 -
                algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k) ^ 2) *
                IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) := by
            rw [uveBwd, IsLocalization.Away.lift_eq]
            simp [uveBwdBase, uveZ0]
          have hz : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveZ1 k)) =
              algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveZ0 k) +
              (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k) ^ 2 - 1) *
                IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
            rw [uveFwd, IsLocalization.Away.lift_eq]
            simp [uveFwdBase, uveZ1]
          have hu : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k)) =
              algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k) *
              IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
            rw [uveFwd, IsLocalization.Away.lift_eq]
            simp [uveFwdBase, uveU]
          have hw : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k)) =
              IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
            rw [uveFwd, IsLocalization.Away.lift_eq]
            simp [uveFwdBase, uveW]
          rw [h1, map_sub, map_mul, map_sub, map_pow, map_pow, hz, hu, hw, hwinv]
          have hy := IsLocalization.Away.mul_invSelf (S := UveOverlap0Ring k) (uveY k)
          have hstep : ∀ (x y yinv z0 : UveOverlap0Ring k), y * yinv = 1 →
              z0 + (x ^ 2 - 1) * yinv - ((x * yinv) ^ 2 - yinv ^ 2) * y = z0 :=
            fun x y yinv z0 h => by linear_combination -(x ^ 2 - 1) * yinv * h
          exact hstep _ _ _ _ hy)
    (by
      apply IsLocalization.ringHom_ext (Submonoid.powers (uveW k))
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply]
        have h1 : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k)
            (Ideal.Quotient.mk _ (MvPolynomial.C c))) =
            algebraMap (UveChart0Ring k) (UveOverlap0Ring k)
              (Ideal.Quotient.mk _ (MvPolynomial.C c)) := by
          rw [uveFwd, IsLocalization.Away.lift_eq]
          simp only [uveFwdBase, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
          rfl
        rw [h1, uveBwd, IsLocalization.Away.lift_eq]
        simp only [uveBwdBase, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        rfl
      · intro i
        have hyinv : uveBwd k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)) =
            algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k) := by
          have hmul : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k)) *
              uveBwd k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)) = 1 := by
            rw [← map_mul, IsLocalization.Away.mul_invSelf (S := UveOverlap0Ring k), map_one]
          have hy : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k)) =
              IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) := by
            rw [uveBwd, IsLocalization.Away.lift_eq]
            simp [uveBwdBase, uveY]
          rw [hy] at hmul
          have hw := IsLocalization.Away.mul_invSelf (S := UveOverlap1Ring k) (uveW k)
          calc uveBwd k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k))
              = (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k) *
                  IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k)) *
                  uveBwd k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)) := by
                    rw [hw, one_mul]
            _ = algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k) *
                  (IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) *
                  uveBwd k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k))) := by
                    rw [mul_assoc]
            _ = algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k) := by rw [hmul, mul_one]
        fin_cases i
        · simp only [RingHom.comp_apply, RingHom.id_apply]
          change uveBwd k (uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k))) =
            algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k)
          have h1 : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k)) =
              algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k) *
              IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
            rw [uveFwd, IsLocalization.Away.lift_eq]
            simp [uveFwdBase, uveU]
          have h2 : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k)) =
              algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k) *
              IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) := by
            rw [uveBwd, IsLocalization.Away.lift_eq]
            simp [uveBwdBase, uveX]
          rw [h1, map_mul, h2, hyinv, mul_assoc,
            mul_comm (IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k)),
            IsLocalization.Away.mul_invSelf (S := UveOverlap1Ring k), mul_one]
        · simp only [RingHom.comp_apply, RingHom.id_apply]
          change uveBwd k (uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k))) =
            algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k)
          have h1 : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k)) =
              IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
            rw [uveFwd, IsLocalization.Away.lift_eq]
            simp [uveFwdBase, uveW]
          rw [h1, hyinv]
        · simp only [RingHom.comp_apply, RingHom.id_apply]
          change uveBwd k (uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveZ1 k))) =
            algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveZ1 k)
          have h1 : uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveZ1 k)) =
              algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveZ0 k) +
              (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k) ^ 2 - 1) *
                IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
            rw [uveFwd, IsLocalization.Away.lift_eq]
            simp [uveFwdBase, uveZ1]
          have hz : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveZ0 k)) =
              algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveZ1 k) -
              (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k) ^ 2 -
                algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k) ^ 2) *
                IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) := by
            rw [uveBwd, IsLocalization.Away.lift_eq]
            simp [uveBwdBase, uveZ0]
          have hx : uveBwd k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k)) =
              algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k) *
              IsLocalization.Away.invSelf (S := UveOverlap1Ring k) (uveW k) := by
            rw [uveBwd, IsLocalization.Away.lift_eq]
            simp [uveBwdBase, uveX]
          rw [h1, map_add, map_mul, map_sub, map_pow, map_one, hz, hx, hyinv]
          have hw := IsLocalization.Away.mul_invSelf (S := UveOverlap1Ring k) (uveW k)
          have hstep : ∀ (u w winv z1 : UveOverlap1Ring k), w * winv = 1 →
              z1 - (u ^ 2 - w ^ 2) * winv + ((u * winv) ^ 2 - 1) * w = z1 :=
            fun u w winv z1 h => by linear_combination (u ^ 2 * winv + w) * h
          exact hstep _ _ _ _ hw)

/-- Open immersion of the overlap `D(y)` into the first chart `U_0 = Spec (UveChart0Ring k)`. -/
noncomputable def uveGlueLeft (k : Type u) [CommRing k] :
    Spec (.of (UveOverlap0Ring k)) ⟶ Spec (.of (UveChart0Ring k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (UveChart0Ring k) (UveOverlap0Ring k)))

/-- Open immersion of the overlap into the second chart `U_1 = Spec (UveChart1Ring k)` via the
canonical additive cocycle `z_1 = z_0 + (x^2 - 1) / y`. -/
noncomputable def uveGlueRight (k : Type u) [CommRing k] :
    Spec (.of (UveOverlap0Ring k)) ⟶ Spec (.of (UveChart1Ring k)) :=
  Spec.map (CommRingCat.ofHom (uveTransitionEquiv k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (UveChart1Ring k) (UveOverlap1Ring k)))

instance instIsOpenImmersionUveGlueLeft (k : Type u) [CommRing k] :
    IsOpenImmersion (uveGlueLeft k) :=
  IsOpenImmersion.of_isLocalization (uveY k)

instance instIsOpenImmersionUveGlueRight (k : Type u) [CommRing k] :
    IsOpenImmersion (uveGlueRight k) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (uveTransitionEquiv k).toRingHom)) :=
    (Scheme.Spec.mapIso (uveTransitionEquiv k).toCommRingCatIso.op).isIso_hom
  have : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (UveChart1Ring k) (UveOverlap1Ring k)))) :=
    IsOpenImmersion.of_isLocalization (uveW k)
  exact inferInstanceAs (IsOpenImmersion (_ ≫ _))

/-- The universal vector extension `E^natural` of the elliptic curve `E : Y^2 Z = X^3 - X Z^2`
over `k`, constructed by gluing the two affine charts `(E \ {infty}) x A^1` and
`{Y != 0} x A^1` along `z_1 = z_0 + (x^2 - 1) / y`. -/
noncomputable def universalVectorExtension (k : Type u) [CommRing k] : Scheme.{u} :=
  Limits.pushout (uveGlueLeft k) (uveGlueRight k)

/-- Structure morphism `E^natural -> Spec k`. -/
noncomputable def universalVectorExtensionHom (k : Type u) [CommRing k] :
    universalVectorExtension k ⟶ Spec (.of k) :=
  Limits.pushout.desc
    (Spec.map (CommRingCat.ofHom (algebraMap k (UveChart0Ring k))))
    (Spec.map (CommRingCat.ofHom (algebraMap k (UveChart1Ring k))))
    (by
      rw [uveGlueLeft, uveGlueRight, ← Spec.map_comp, Category.assoc, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext c
      change (algebraMap (UveChart0Ring k) (UveOverlap0Ring k)) (algebraMap k (UveChart0Ring k) c) =
        uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (algebraMap k (UveChart1Ring k) c))
      rw [uveFwd, IsLocalization.Away.lift_eq,
        IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 3) k) (UveChart1Ring k)]
      change (algebraMap (UveChart0Ring k) (UveOverlap0Ring k)) (algebraMap k (UveChart0Ring k) c) =
        uveFwdBase k (Ideal.Quotient.mk _ (MvPolynomial.C c))
      simp only [uveFwdBase, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply])

/-- Coordinate ring `L[x, x^{-1}, y, y^{-1}]` of the 2-dimensional algebraic torus `(G_m)^2_L`. -/
abbrev Torus2Ring (L : Type u) [CommRing L] : Type u :=
  Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L)

/-- The 2-dimensional algebraic torus `(G_m)^2_L = Spec L[x, x^{-1}, y, y^{-1}]`. -/
noncomputable def torus2 (L : Type u) [CommRing L] : Scheme.{u} :=
  Spec (.of (Torus2Ring L))

/-- Structure morphism `(G_m)^2_L -> Spec L`. -/
noncomputable def torus2Hom (L : Type u) [CommRing L] : torus2 L ⟶ Spec (.of L) :=
  Spec.map (CommRingCat.ofHom (algebraMap L (Torus2Ring L)))

/-- Algebraic finite-type Picard-moduli obstruction to gluing the Betti and de Rham stacks:
1. General complete-DVR global-section rigidity: for a flat finite-type scheme `f : X -> Spec R`
   over a complete DVR `R` and any field `L` extending `R` (e.g. `FractionRing R` or its
   algebraic closure), if the special fiber `X_k` is smooth with a `k`-point and only constant
   global sections, and `X_L` is integral, then `X_L` has only constant global sections.
2. Concrete global-section properties of `E^natural` and `(G_m)^2` over any char-0 field `k`.
3. No flat finite-type scheme over a complete DVR `R` with char-0 residue field `k` has special
   fiber isomorphic to `E^natural` and generic (or geometric generic) fiber isomorphic to `(G_m)^2`.
4. No flat finite-type scheme over `A^1_k = Spec k[t]` (in particular `A^1_C`) has fiber over
   `0` isomorphic to `E^natural` and generic (or geometric generic) fiber isomorphic to `(G_m)^2`. -/
theorem main :
    (∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
       [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
       (L : Type u) [Field L] [Algebra R L],
       Function.Injective (algebraMap R L) →
       ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of R))
         [Flat f] [LocallyOfFiniteType f] [QuasiCompact f],
         let k := IsLocalRing.ResidueField R
         let f_k := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
         let f_L := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R L)))
         Smooth f_k →
         (∃ x₀ : Spec (.of k) ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))),
           x₀ ≫ f_k = 𝟙 (Spec (.of k))) →
         IsIntegral (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))) →
         Function.Surjective f_k.appTop →
         Function.Bijective f_L.appTop) ∧
    (∀ (k : Type u) [Field k] [CharZero k],
       Smooth (universalVectorExtensionHom k) ∧
       Function.Bijective (universalVectorExtensionHom k).appTop ∧
       ¬ Function.Surjective (torus2Hom k).appTop) ∧
    (∀ (k : Type u) [Field k] [CharZero k]
       (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
       [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
       (ek : IsLocalRing.ResidueField R ≃+* k)
       (L : Type u) [Field L] [Algebra R L],
       Function.Injective (algebraMap R L) →
       ¬ ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of R))
           (_ : Flat f) (_ : LocallyOfFiniteType f) (_ : QuasiCompact f),
           (∃ e₀ : Limits.pullback f (Spec.map (CommRingCat.ofHom (ek.toRingHom.comp (IsLocalRing.residue R)))) ≅
               universalVectorExtension k,
             e₀.hom ≫ universalVectorExtensionHom k =
               Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ek.toRingHom.comp (IsLocalRing.residue R))))) ∧
           (∃ e₁ : Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L))) ≅ torus2 L,
             e₁.hom ≫ torus2Hom L =
               Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R L))))) ∧
    (∀ (k : Type u) [Field k] [CharZero k]
       (L : Type u) [Field L] [Algebra (Polynomial k) L],
       Function.Injective (algebraMap (Polynomial k) L) →
       ¬ ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of (Polynomial k)))
           (_ : Flat f) (_ : LocallyOfFiniteType f) (_ : QuasiCompact f),
           (∃ e₀ : Limits.pullback f (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))) ≅
               universalVectorExtension k,
             e₀.hom ≫ universalVectorExtensionHom k =
               Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))))) ∧
           (∃ e₁ : Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) L))) ≅ torus2 L,
             e₁.hom ≫ torus2Hom L =
               Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) L))))) := by
  sorry

end OMA.S_mo_476738
