import OMAStatements.S_mo_282201

/-!
# Proof of the counterexample to MathOverflow 282201

Complete Lean 4 proof of `OMA.S_mo_282201.main`, establishing all nine parts of
the Hirzebruch surface F_4 double-cover counterexample (branch 3S + B vs S + B).
-/

namespace Mo282201Proof

noncomputable section

open MvPolynomial
open OMA.S_mo_282201 hiding main

@[simp] lemma liftₐ_mk {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (I : Ideal A) (f : A →ₐ[ℂ] B) (hI : ∀ a ∈ I, f a = 0) (a : A) :
    Ideal.Quotient.liftₐ I f hI (Ideal.Quotient.mk I a) = f a :=
  Ideal.Quotient.lift_mk I f.toRingHom hI

/-! ## Part 1: Quadratic extension model `QuadExt f` and chart algebra isomorphisms -/

/-- Embedding of 2-variable polynomials into 3-variable polynomials as the first two variables. -/
noncomputable def liftP2 : P2 →ₐ[ℂ] P3 :=
  MvPolynomial.rename ![0, 1]

lemma liftP2_X0 : liftP2 (X 0) = X 0 := by simp [liftP2]
lemma liftP2_X1 : liftP2 (X 1) = X 1 := by simp [liftP2]

/-- Polynomials defining the double covers on the T-charts (c0t, c1t) and S-charts (c0s, c1s). -/
noncomputable def bT : P2 := 1 - X 1 ^ 3 * (1 + X 0 ^ 12)
noncomputable def fXT : P2 := X 1 ^ 3 * bT
noncomputable def fYT : P2 := X 1 * bT
noncomputable def fS : P2 := X 1 ^ 3 - (1 + X 0 ^ 12)

lemma eqX_c0t_eq : eqX .c0t = X 2 ^ 2 - liftP2 fXT := by
  simp [eqX, fXT, bT, liftP2]

lemma eqX_c1t_eq : eqX .c1t = X 2 ^ 2 - liftP2 fXT := eqX_c0t_eq

lemma eqY_c0t_eq : eqY .c0t = X 2 ^ 2 - liftP2 fYT := by
  simp [eqY, fYT, bT, liftP2]

lemma eqY_c1t_eq : eqY .c1t = X 2 ^ 2 - liftP2 fYT := eqY_c0t_eq

lemma eqX_c0s_eq : eqX .c0s = X 2 ^ 2 - liftP2 fS := by
  simp [eqX, fS, liftP2]

lemma eqY_c0s_eq : eqY .c0s = X 2 ^ 2 - liftP2 fS := eqX_c0s_eq

/-- Explicit quadratic extension P2[u] / (u^2 - f) realized as pairs (re, im) in P2 x P2. -/
structure QuadExt (f : P2) where
  re : P2
  im : P2

lemma QuadExt.ext {f : P2} {a b : QuadExt f} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; congr

instance (f : P2) : Zero (QuadExt f) := ⟨⟨0, 0⟩⟩
instance (f : P2) : One (QuadExt f) := ⟨⟨1, 0⟩⟩
instance (f : P2) : Add (QuadExt f) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance (f : P2) : Neg (QuadExt f) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance (f : P2) : Sub (QuadExt f) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance (f : P2) : Mul (QuadExt f) :=
  ⟨fun a b => ⟨a.re * b.re + f * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance (f : P2) : SMul ℕ (QuadExt f) := ⟨fun n a => ⟨n • a.re, n • a.im⟩⟩
instance (f : P2) : SMul ℤ (QuadExt f) := ⟨fun n a => ⟨n • a.re, n • a.im⟩⟩

instance (f : P2) : CommRing (QuadExt f) where
  add_assoc a b c := QuadExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := QuadExt.ext (zero_add _) (zero_add _)
  add_zero a := QuadExt.ext (add_zero _) (add_zero _)
  add_comm a b := QuadExt.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := QuadExt.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := QuadExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := QuadExt.ext
    (by change (a.re * b.re + f * a.im * b.im) * c.re + f * (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re + f * b.im * c.im) + f * a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re + f * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + f * b.im * c.im); ring)
  one_mul a := QuadExt.ext
    (by change 1 * a.re + f * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := QuadExt.ext
    (by change a.re * 1 + f * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  left_distrib a b c := QuadExt.ext
    (by change a.re * (b.re + c.re) + f * a.im * (b.im + c.im) =
          (a.re * b.re + f * a.im * b.im) + (a.re * c.re + f * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := QuadExt.ext
    (by change (a.re + b.re) * c.re + f * (a.im + b.im) * c.im =
          (a.re * c.re + f * a.im * c.im) + (b.re * c.re + f * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := QuadExt.ext
    (by change 0 * a.re + f * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := QuadExt.ext
    (by change a.re * 0 + f * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  mul_comm a b := QuadExt.ext
    (by change a.re * b.re + f * a.im * b.im = b.re * a.re + f * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)

@[simp] lemma QuadExt.zero_re (f : P2) : (0 : QuadExt f).re = 0 := rfl
@[simp] lemma QuadExt.zero_im (f : P2) : (0 : QuadExt f).im = 0 := rfl
@[simp] lemma QuadExt.one_re (f : P2) : (1 : QuadExt f).re = 1 := rfl
@[simp] lemma QuadExt.one_im (f : P2) : (1 : QuadExt f).im = 0 := rfl
@[simp] lemma QuadExt.add_re {f : P2} (a b : QuadExt f) : (a + b).re = a.re + b.re := rfl
@[simp] lemma QuadExt.add_im {f : P2} (a b : QuadExt f) : (a + b).im = a.im + b.im := rfl
@[simp] lemma QuadExt.sub_re {f : P2} (a b : QuadExt f) : (a - b).re = a.re - b.re := rfl
@[simp] lemma QuadExt.sub_im {f : P2} (a b : QuadExt f) : (a - b).im = a.im - b.im := rfl
@[simp] lemma QuadExt.neg_re {f : P2} (a : QuadExt f) : (-a).re = -a.re := rfl
@[simp] lemma QuadExt.neg_im {f : P2} (a : QuadExt f) : (-a).im = -a.im := rfl
@[simp] lemma QuadExt.mul_re {f : P2} (a b : QuadExt f) :
    (a * b).re = a.re * b.re + f * a.im * b.im := rfl
@[simp] lemma QuadExt.mul_im {f : P2} (a b : QuadExt f) :
    (a * b).im = a.re * b.im + a.im * b.re := rfl

/-- Canonical embedding P2 ->+* QuadExt f. -/
def quadOfP2 (f : P2) : P2 →+* QuadExt f where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' a b := QuadExt.ext (by simp) (by simp)
  map_zero' := rfl
  map_add' a b := QuadExt.ext (by simp) (by simp)

instance (f : P2) : Algebra P2 (QuadExt f) := (quadOfP2 f).toAlgebra

noncomputable instance (f : P2) : Algebra ℂ (QuadExt f) :=
  ((quadOfP2 f).comp MvPolynomial.C).toAlgebra

instance (f : P2) : IsScalarTower ℂ P2 (QuadExt f) :=
  IsScalarTower.of_algebraMap_eq' rfl

@[simp] lemma algebraMap_P2_quadExt (f : P2) (p : P2) :
    algebraMap P2 (QuadExt f) p = ⟨p, 0⟩ := rfl

@[simp] lemma algebraMap_C_quadExt (f : P2) (c : ℂ) :
    algebraMap ℂ (QuadExt f) c = ⟨C c, 0⟩ := rfl

lemma quadOfP2_injective (f : P2) : Function.Injective (algebraMap P2 (QuadExt f)) := by
  intro a b h
  exact congrArg QuadExt.re h

instance (f : P2) : FaithfulSMul P2 (QuadExt f) :=
  (faithfulSMul_iff_algebraMap_injective P2 (QuadExt f)).mpr (quadOfP2_injective f)

/-- Galois conjugation (a, b) |-> (a, -b) on QuadExt f. -/
def quadConj (f : P2) : QuadExt f ≃ₐ[P2] QuadExt f where
  toFun q := ⟨q.re, -q.im⟩
  invFun q := ⟨q.re, -q.im⟩
  left_inv q := QuadExt.ext rfl (neg_neg _)
  right_inv q := QuadExt.ext rfl (neg_neg _)
  map_mul' a b := QuadExt.ext (by simp) (by simp; ring)
  map_add' a b := QuadExt.ext (by simp) (by simp; ring)
  commutes' p := QuadExt.ext rfl (by simp)

/-- Norm map N(a, b) = a^2 - f b^2 on QuadExt f. -/
def quadNorm {f : P2} (q : QuadExt f) : P2 := q.re ^ 2 - f * q.im ^ 2

lemma quadNorm_mul {f : P2} (a b : QuadExt f) :
    quadNorm (a * b) = quadNorm a * quadNorm b := by
  simp only [quadNorm, QuadExt.mul_re, QuadExt.mul_im]
  ring

lemma mul_quadConj {f : P2} (q : QuadExt f) :
    q * quadConj f q = algebraMap P2 (QuadExt f) (quadNorm q) := by
  apply QuadExt.ext <;> simp [quadConj, quadNorm] <;> ring

lemma add_quadConj {f : P2} (q : QuadExt f) :
    q + quadConj f q = algebraMap P2 (QuadExt f) (2 * q.re) := by
  apply QuadExt.ext <;> (simp [quadConj]; try ring)

/-- Every element of QuadExt f is integral over P2 (root of X^2 - 2 a X + N(a,b)). -/
instance quadExt_isIntegral (f : P2) : Algebra.IsIntegral P2 (QuadExt f) := by
  refine ⟨fun q => ?_⟩
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * q.re) * Polynomial.X + Polynomial.C (quadNorm q),
    ?_, ?_⟩
  · have hdeg1 : (Polynomial.C (2 * q.re) * Polynomial.X - Polynomial.C (quadNorm q)).degree <
        (Polynomial.X ^ 2 : Polynomial P2).degree := by
      have h2 : (Polynomial.X ^ 2 : Polynomial P2).degree = 2 := by simp
      rw [h2]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have hC : (Polynomial.C (2 * q.re)).degree ≤ 0 := Polynomial.degree_C_le
        have hX : (Polynomial.X : Polynomial P2).degree = 1 := Polynomial.degree_X
        rw [hX]
        exact lt_of_le_of_lt (add_le_add_left hC 1) (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have heq : Polynomial.X ^ 2 - Polynomial.C (2 * q.re) * Polynomial.X + Polynomial.C (quadNorm q) =
        Polynomial.X ^ 2 - (Polynomial.C (2 * q.re) * Polynomial.X - Polynomial.C (quadNorm q)) := by
      ring
    rw [heq]
    exact (Polynomial.monic_X_pow 2).sub_of_left hdeg1
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    apply QuadExt.ext <;> simp [quadNorm, pow_two] <;> ring

/-- C-algebra isomorphism P3 / (X 2 ^ 2 - liftP2 f) ~= QuadExt f. -/
noncomputable def quadEquiv (f : P2) :
    (P3 ⧸ Ideal.span ({X 2 ^ 2 - liftP2 f} : Set P3)) ≃ₐ[ℂ] QuadExt f := by
  let toQ : (P3 ⧸ Ideal.span ({X 2 ^ 2 - liftP2 f} : Set P3)) →ₐ[ℂ] QuadExt f :=
    Ideal.Quotient.liftₐ (Ideal.span ({X 2 ^ 2 - liftP2 f} : Set P3))
      (aeval ![⟨X 0, 0⟩, ⟨X 1, 0⟩, ⟨0, 1⟩])
      (fun p hp => by
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        rw [map_mul]
        suffices h0 : aeval (R := ℂ) (S₁ := QuadExt f)
            ![⟨X 0, 0⟩, ⟨X 1, 0⟩, ⟨0, 1⟩] (X 2 ^ 2 - liftP2 f) = 0 by
          rw [h0, zero_mul]
        have hlift : ∀ g : P2,
            aeval (R := ℂ) (S₁ := QuadExt f) ![⟨X 0, 0⟩, ⟨X 1, 0⟩, ⟨0, 1⟩] (liftP2 g) = ⟨g, 0⟩ := by
          intro g
          have hcomp :
              (aeval (R := ℂ) (S₁ := QuadExt f) ![⟨X 0, 0⟩, ⟨X 1, 0⟩, ⟨0, 1⟩]).comp liftP2 =
              (IsScalarTower.toAlgHom ℂ P2 (QuadExt f)) := by
            ext i
            fin_cases i <;> simp [liftP2]
          exact AlgHom.congr_fun hcomp g
        rw [map_sub, map_pow, aeval_X, hlift]
        apply QuadExt.ext <;> simp [pow_two])
  let mkQ : P3 →ₐ[ℂ] (P3 ⧸ Ideal.span ({X 2 ^ 2 - liftP2 f} : Set P3)) :=
    Ideal.Quotient.mkₐ ℂ (Ideal.span ({X 2 ^ 2 - liftP2 f} : Set P3))
  have hX2_sq : mkQ (X 2) ^ 2 = mkQ (liftP2 f) := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub]
    simp only [mkQ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let fromQ : QuadExt f →ₐ[ℂ] (P3 ⧸ Ideal.span ({X 2 ^ 2 - liftP2 f} : Set P3)) :=
    { toFun := fun q => mkQ (liftP2 q.re + liftP2 q.im * X 2)
      map_one' := by simp [mkQ]
      map_mul' := fun a b => by
        simp only [QuadExt.mul_re, QuadExt.mul_im, map_add, map_mul]
        calc
          mkQ (liftP2 a.re) * mkQ (liftP2 b.re) +
              mkQ (liftP2 f) * mkQ (liftP2 a.im) * mkQ (liftP2 b.im) +
              (mkQ (liftP2 a.re) * mkQ (liftP2 b.im) +
                mkQ (liftP2 a.im) * mkQ (liftP2 b.re)) * mkQ (X 2)
              = mkQ (liftP2 a.re) * mkQ (liftP2 b.re) +
                mkQ (X 2) ^ 2 * mkQ (liftP2 a.im) * mkQ (liftP2 b.im) +
                (mkQ (liftP2 a.re) * mkQ (liftP2 b.im) +
                  mkQ (liftP2 a.im) * mkQ (liftP2 b.re)) * mkQ (X 2) := by rw [hX2_sq]
          _ = (mkQ (liftP2 a.re) + mkQ (liftP2 a.im) * mkQ (X 2)) *
              (mkQ (liftP2 b.re) + mkQ (liftP2 b.im) * mkQ (X 2)) := by ring
      map_zero' := by simp [mkQ]
      map_add' := fun a b => by simp only [QuadExt.add_re, QuadExt.add_im, map_add, add_mul]; ring
      commutes' := fun c => by
        show mkQ (liftP2 (C c) + liftP2 0 * X 2) = algebraMap ℂ _ c
        rw [map_zero, zero_mul, add_zero]
        have hc : liftP2 (C c) = C c := AlgHom.commutes liftP2 c
        rw [hc]
        rfl }
  refine AlgEquiv.ofAlgHom toQ fromQ ?_ ?_
  · ext q
    have hlift : ∀ g : P2,
        toQ (mkQ (liftP2 g)) = (⟨g, 0⟩ : QuadExt f) := by
      intro g
      have hcomp :
          (aeval (R := ℂ) (S₁ := QuadExt f) ![⟨X 0, 0⟩, ⟨X 1, 0⟩, ⟨0, 1⟩]).comp liftP2 =
          (IsScalarTower.toAlgHom ℂ P2 (QuadExt f)) := by
        ext i
        fin_cases i <;> simp [liftP2]
      exact AlgHom.congr_fun hcomp g
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fromQ, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, map_add, map_mul, hlift]
    have hX2 : toQ (mkQ (X 2)) = (⟨0, 1⟩ : QuadExt f) := by
      simp only [toQ, mkQ, Ideal.Quotient.mkₐ_eq_mk, liftₐ_mk, aeval_X,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hX2]
    apply QuadExt.ext <;> simp
  · apply AlgHom.ext
    intro r
    refine Quotient.inductionOn' r fun p => ?_
    change fromQ (toQ (mkQ p)) = mkQ p
    have hcomp : (fromQ.comp toQ).comp mkQ = mkQ := by
      ext i
      fin_cases i
      · change fromQ (toQ (mkQ (X 0))) = mkQ (X 0)
        dsimp only [mkQ, toQ]; rw [Ideal.Quotient.mkₐ_eq_mk, liftₐ_mk]
        simp only [aeval_X, Matrix.cons_val_zero, fromQ, AlgHom.coe_mk, RingHom.coe_mk,
          MonoidHom.coe_mk, OneHom.coe_mk, map_zero, zero_mul, add_zero, liftP2_X0]
        rfl
      · change fromQ (toQ (mkQ (X 1))) = mkQ (X 1)
        dsimp only [mkQ, toQ]; rw [Ideal.Quotient.mkₐ_eq_mk, liftₐ_mk]
        simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, fromQ, AlgHom.coe_mk,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_zero, zero_mul, add_zero,
          liftP2_X1]
        rfl
      · change fromQ (toQ (mkQ (X 2))) = mkQ (X 2)
        dsimp only [mkQ, toQ]; rw [Ideal.Quotient.mkₐ_eq_mk, liftₐ_mk]
        simp only [aeval_X, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, fromQ,
          AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_zero, map_one,
          zero_add, one_mul]
        rfl
    exact AlgHom.congr_fun hcomp p

lemma quadEquiv_mk_X0 (f : P2) :
    quadEquiv f (Ideal.Quotient.mk _ (X 0)) = (⟨X 0, 0⟩ : QuadExt f) := by
  change aeval (R := ℂ) (S₁ := QuadExt f) ![⟨X 0, 0⟩, ⟨X 1, 0⟩, ⟨0, 1⟩] (X 0) = ⟨X 0, 0⟩
  simp

lemma quadEquiv_mk_X1 (f : P2) :
    quadEquiv f (Ideal.Quotient.mk _ (X 1)) = (⟨X 1, 0⟩ : QuadExt f) := by
  change aeval (R := ℂ) (S₁ := QuadExt f) ![⟨X 0, 0⟩, ⟨X 1, 0⟩, ⟨0, 1⟩] (X 1) = ⟨X 1, 0⟩
  simp

lemma quadEquiv_mk_X2 (f : P2) :
    quadEquiv f (Ideal.Quotient.mk _ (X 2)) = (⟨0, 1⟩ : QuadExt f) := by
  change aeval (R := ℂ) (S₁ := QuadExt f) ![⟨X 0, 0⟩, ⟨X 1, 0⟩, ⟨0, 1⟩] (X 2) = ⟨0, 1⟩
  simp

lemma quadEquiv_symm_apply (f : P2) (q : QuadExt f) :
    (quadEquiv f).symm q = Ideal.Quotient.mk _ (liftP2 q.re + liftP2 q.im * X 2) := rfl

/-- Chart-specific C-algebra isomorphisms RingX c0t ~= QuadExt fXT, RingY c0t ~= QuadExt fYT,
and RingY c0s ~= QuadExt fS. -/
noncomputable def equivXT : RingX .c0t ≃ₐ[ℂ] QuadExt fXT :=
  (Ideal.quotientEquivAlgOfEq ℂ
    (congrArg (fun p => Ideal.span ({p} : Set P3)) eqX_c0t_eq)).trans (quadEquiv fXT)

noncomputable def equivYT : RingY .c0t ≃ₐ[ℂ] QuadExt fYT :=
  (Ideal.quotientEquivAlgOfEq ℂ
    (congrArg (fun p => Ideal.span ({p} : Set P3)) eqY_c0t_eq)).trans (quadEquiv fYT)

noncomputable def equivS : RingY .c0s ≃ₐ[ℂ] QuadExt fS :=
  (Ideal.quotientEquivAlgOfEq ℂ
    (congrArg (fun p => Ideal.span ({p} : Set P3)) eqY_c0s_eq)).trans (quadEquiv fS)

lemma equivXT_mk_X0 : equivXT (Ideal.Quotient.mk _ (X 0)) = ⟨X 0, 0⟩ := by
  simp [equivXT, quadEquiv_mk_X0]

lemma equivXT_mk_X1 : equivXT (Ideal.Quotient.mk _ (X 1)) = ⟨X 1, 0⟩ := by
  simp [equivXT, quadEquiv_mk_X1]

lemma equivXT_mk_X2 : equivXT (Ideal.Quotient.mk _ (X 2)) = ⟨0, 1⟩ := by
  simp [equivXT, quadEquiv_mk_X2]

lemma equivXT_symm_apply (q : QuadExt fXT) :
    equivXT.symm q = Ideal.Quotient.mk _ (liftP2 q.re + liftP2 q.im * X 2) := rfl

lemma equivYT_mk_X0 : equivYT (Ideal.Quotient.mk _ (X 0)) = ⟨X 0, 0⟩ := by
  simp [equivYT, quadEquiv_mk_X0]

lemma equivYT_mk_X1 : equivYT (Ideal.Quotient.mk _ (X 1)) = ⟨X 1, 0⟩ := by
  simp [equivYT, quadEquiv_mk_X1]

lemma equivYT_mk_X2 : equivYT (Ideal.Quotient.mk _ (X 2)) = ⟨0, 1⟩ := by
  simp [equivYT, quadEquiv_mk_X2]

lemma equivYT_symm_apply (q : QuadExt fYT) :
    equivYT.symm q = Ideal.Quotient.mk _ (liftP2 q.re + liftP2 q.im * X 2) := rfl

lemma equivS_mk_X0 : equivS (Ideal.Quotient.mk _ (X 0)) = ⟨X 0, 0⟩ := by
  simp [equivS, quadEquiv_mk_X0]

lemma equivS_mk_X1 : equivS (Ideal.Quotient.mk _ (X 1)) = ⟨X 1, 0⟩ := by
  simp [equivS, quadEquiv_mk_X1]

lemma equivS_mk_X2 : equivS (Ideal.Quotient.mk _ (X 2)) = ⟨0, 1⟩ := by
  simp [equivS, quadEquiv_mk_X2]

lemma equivS_symm_apply (q : QuadExt fS) :
    equivS.symm q = Ideal.Quotient.mk _ (liftP2 q.re + liftP2 q.im * X 2) := rfl

/-! ## Part 2: Domains, Krull dimension 2, smoothness, and normality of Y -/

/-- Univariate polynomial view of P2 = C[x][z], with outer variable z = X 1 and inner x = X 0. -/
noncomputable def toPolyZ : P2 ≃ₐ[ℂ] Polynomial (Polynomial ℂ) := by
  let fwd : P2 →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    aeval ![Polynomial.C Polynomial.X, Polynomial.X]
  let bwd : Polynomial (Polynomial ℂ) →ₐ[ℂ] P2 :=
    { toRingHom := Polynomial.eval₂RingHom (Polynomial.aeval (X (0 : Fin 2) : P2)).toRingHom (X 1)
      commutes' := fun c => by simp }
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · have hC : ∀ a : Polynomial ℂ, fwd (Polynomial.aeval (X (0 : Fin 2) : P2) a) = Polynomial.C a := by
      intro a
      refine Polynomial.induction_on' a
        (fun u v hu hv => by simp only [map_add]; rw [hu, hv])
        (fun m c => ?_)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      simp only [fwd, AlgHom.commutes, aeval_X, Matrix.cons_val_zero, map_mul, map_pow]
      rfl
    apply AlgHom.ext
    intro P
    refine Polynomial.induction_on' P
      (fun p q hp hq => by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hp hq ⊢
        rw [hp, hq])
      (fun n a => ?_)
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul, map_pow]
    have hbC : bwd (Polynomial.C a) = Polynomial.aeval (X (0 : Fin 2) : P2) a := by
      simp [bwd]
    have hbX : bwd Polynomial.X = X 1 := by simp [bwd]
    rw [hbC, hbX, hC a]
    simp [fwd]
  · ext i
    fin_cases i <;> simp [fwd, bwd]

lemma toPolyZ_X0 : toPolyZ (X 0) = Polynomial.C Polynomial.X := by simp [toPolyZ]
lemma toPolyZ_X1 : toPolyZ (X 1) = Polynomial.X := by simp [toPolyZ]

/-- Evaluation at z = X 1 = 0 sending P2 -> C[x]. -/
noncomputable def evalZ0 : P2 →ₐ[ℂ] Polynomial ℂ :=
  aeval ![Polynomial.X, 0]

lemma evalZ0_eq_eval_zero (p : P2) : evalZ0 p = Polynomial.eval 0 (toPolyZ p) := by
  have h : evalZ0 =
      ({ toRingHom := Polynomial.evalRingHom (0 : Polynomial ℂ)
         commutes' := fun c => by simp } : Polynomial (Polynomial ℂ) →ₐ[ℂ] Polynomial ℂ).comp
        toPolyZ.toAlgHom := by
    ext i
    fin_cases i <;> simp [evalZ0, toPolyZ]
  exact AlgHom.congr_fun h p

lemma X1_dvd_iff_evalZ0 (p : P2) : X 1 ∣ p ↔ evalZ0 p = 0 := by
  rw [evalZ0_eq_eval_zero]
  change X 1 ∣ p ↔ Polynomial.IsRoot (toPolyZ p) 0
  rw [← Polynomial.dvd_iff_isRoot, map_zero, sub_zero]
  constructor
  · rintro ⟨q, rfl⟩
    rw [map_mul, toPolyZ_X1]
    exact dvd_mul_right _ _
  · rintro ⟨q, hq⟩
    refine ⟨toPolyZ.symm q, ?_⟩
    apply toPolyZ.injective
    rw [map_mul, toPolyZ_X1, AlgEquiv.apply_symm_apply, hq]

lemma evalZ0_bT : evalZ0 bT = 1 := by
  simp [evalZ0, bT]

lemma prime_X1 : Prime (X (1 : Fin 2) : P2) := by
  have hP : Prime (Polynomial.X : Polynomial (Polynomial ℂ)) := Polynomial.prime_X
  refine ⟨X_ne_zero 1, fun hu => hP.not_isUnit (by simpa [toPolyZ_X1] using hu.map toPolyZ.toRingHom),
    fun a b hab => ?_⟩
  have h1 : Polynomial.X ∣ toPolyZ a * toPolyZ b := by
    rw [← map_mul, ← toPolyZ_X1]
    exact map_dvd toPolyZ.toRingHom hab
  rcases hP.dvd_or_dvd h1 with ha | hb
  · left
    rcases ha with ⟨q, hq⟩
    refine ⟨toPolyZ.symm q, toPolyZ.injective ?_⟩
    rw [map_mul, toPolyZ_X1, AlgEquiv.apply_symm_apply, hq]
  · right
    rcases hb with ⟨q, hq⟩
    refine ⟨toPolyZ.symm q, toPolyZ.injective ?_⟩
    rw [map_mul, toPolyZ_X1, AlgEquiv.apply_symm_apply, hq]

lemma no_sq_fYT : ∀ a b : P2, a ^ 2 = fYT * b ^ 2 → a = 0 ∧ b = 0 := by
  have hmain : ∀ n : ℕ, ∀ a b : P2, (toPolyZ b).natDegree ≤ n →
      a ^ 2 = fYT * b ^ 2 → a = 0 ∧ b = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a b hdeg heq
      by_cases hb : b = 0
      · subst hb
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sq_eq_zero_iff] at heq
        exact ⟨heq, rfl⟩
      · have ha0 : evalZ0 a = 0 := by
          have h := congrArg evalZ0 heq
          have hX1 : evalZ0 (X 1) = 0 := by simp [evalZ0]
          rw [map_pow, map_mul, fYT, map_mul, hX1, zero_mul, zero_mul] at h
          exact sq_eq_zero_iff.mp h
        rcases (X1_dvd_iff_evalZ0 a).mpr ha0 with ⟨a', rfl⟩
        have h1 : X 1 * a' ^ 2 = bT * b ^ 2 := by
          apply mul_left_cancel₀ (show (X (1 : Fin 2) : P2) ≠ 0 from X_ne_zero 1)
          calc
            X 1 * (X 1 * a' ^ 2) = (X 1 * a') ^ 2 := by ring
            _ = fYT * b ^ 2 := heq
            _ = X 1 * (bT * b ^ 2) := by simp [fYT, mul_assoc]
        have hb0 : evalZ0 b = 0 := by
          have h := congrArg evalZ0 h1
          have hX1 : evalZ0 (X 1) = 0 := by simp [evalZ0]
          rw [map_mul, map_mul, map_pow, map_pow, hX1, zero_mul, evalZ0_bT, one_mul] at h
          exact sq_eq_zero_iff.mp h.symm
        rcases (X1_dvd_iff_evalZ0 b).mpr hb0 with ⟨b', rfl⟩
        have hb'_ne : b' ≠ 0 := fun h0 => hb (by simp [h0])
        have h2 : a' ^ 2 = fYT * b' ^ 2 := by
          apply mul_left_cancel₀ (show (X (1 : Fin 2) : P2) ≠ 0 from X_ne_zero 1)
          calc
            X 1 * a' ^ 2 = bT * (X 1 * b') ^ 2 := h1
            _ = X 1 * (fYT * b' ^ 2) := by simp [fYT]; ring
        have hdeg_lt : (toPolyZ b').natDegree < (toPolyZ (X 1 * b')).natDegree := by
          rw [map_mul, toPolyZ_X1, Polynomial.natDegree_X_mul (by
            intro h0
            exact hb'_ne (toPolyZ.injective (by simpa using h0)))]
          exact Nat.lt_succ_self _
        have hres := ih (toPolyZ b').natDegree (lt_of_lt_of_le hdeg_lt hdeg) a' b' le_rfl h2
        exact absurd hres.2 hb'_ne
  intro a b heq
  exact hmain (toPolyZ b).natDegree a b le_rfl heq

lemma no_sq_fXT : ∀ a b : P2, a ^ 2 = fXT * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a b heq
  have h : a ^ 2 = fYT * (X 1 * b) ^ 2 := by
    calc
      a ^ 2 = fXT * b ^ 2 := heq
      _ = fYT * (X 1 * b) ^ 2 := by simp [fXT, fYT]; ring
  rcases no_sq_fYT a (X 1 * b) h with ⟨ha, hXb⟩
  exact ⟨ha, (mul_eq_zero.mp hXb).resolve_left (X_ne_zero 1)⟩

lemma no_sq_fS : ∀ a b : P2, a ^ 2 = fS * b ^ 2 → a = 0 ∧ b = 0 := by
  intro a b heq
  by_cases hb : b = 0
  · subst hb
    simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sq_eq_zero_iff] at heq
    exact ⟨heq, rfl⟩
  · exfalso
    have hZ := congrArg toPolyZ heq
    have hS : toPolyZ fS = Polynomial.X ^ 3 - Polynomial.C (1 + Polynomial.X ^ 12) := by
      simp [fS, toPolyZ]
    have hS_monic : (toPolyZ fS).Monic := by
      rw [hS]
      refine (Polynomial.monic_X_pow 3).sub_of_left ?_
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    have hS_deg : (toPolyZ fS).natDegree = 3 := by
      rw [hS]
      have hlt : (Polynomial.C (1 + Polynomial.X ^ 12) : Polynomial (Polynomial ℂ)).natDegree <
          (Polynomial.X ^ 3 : Polynomial (Polynomial ℂ)).natDegree := by
        rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
        norm_num
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hbZ : toPolyZ b ≠ 0 := fun h0 => hb (toPolyZ.injective (by simpa using h0))
    have haZ : toPolyZ a ≠ 0 := by
      intro ha0
      have h0 : toPolyZ fS * toPolyZ b ^ 2 = 0 := by
        simpa [ha0] using hZ.symm
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hS_monic.ne_zero h1
      · exact hbZ (eq_zero_of_pow_eq_zero h2)
    have hd := congrArg Polynomial.natDegree hZ
    simp only [map_pow, map_mul] at hd
    rw [Polynomial.natDegree_pow' (by simp [haZ]),
      Polynomial.natDegree_mul hS_monic.ne_zero (pow_ne_zero 2 hbZ),
      Polynomial.natDegree_pow' (by simp [hbZ]), hS_deg] at hd
    omega

lemma quadExt_isDomain {f : P2} (hf : ∀ a b : P2, a ^ 2 = f * b ^ 2 → a = 0 ∧ b = 0) :
    IsDomain (QuadExt f) := by
  have : Nontrivial (QuadExt f) :=
    ⟨⟨1, 0, fun h => one_ne_zero (congrArg QuadExt.re h)⟩⟩
  have hnorm_ne : ∀ q : QuadExt f, q ≠ 0 → quadNorm q ≠ 0 := by
    intro q hq h0
    have hsq : q.re ^ 2 = f * q.im ^ 2 := sub_eq_zero.mp h0
    rcases hf q.re q.im hsq with ⟨h1, h2⟩
    exact hq (QuadExt.ext h1 h2)
  have : NoZeroDivisors (QuadExt f) := ⟨fun {a b} hab => by
    by_contra h
    push Not at h
    have h1 : quadNorm (a * b) = 0 := by rw [hab]; simp [quadNorm]
    rw [quadNorm_mul] at h1
    rcases mul_eq_zero.mp h1 with ha | hb
    · exact hnorm_ne a h.1 ha
    · exact hnorm_ne b h.2 hb⟩
  exact NoZeroDivisors.to_isDomain (QuadExt f)

lemma isDomain_quadExt_fXT : IsDomain (QuadExt fXT) := quadExt_isDomain no_sq_fXT
lemma isDomain_quadExt_fYT : IsDomain (QuadExt fYT) := quadExt_isDomain no_sq_fYT
lemma isDomain_quadExt_fS : IsDomain (QuadExt fS) := quadExt_isDomain no_sq_fS

lemma isDomain_RingX (c : Chart) : IsDomain (RingX c) := by
  cases c with
  | c0t => exact equivXT.toRingEquiv.isDomain_iff.mpr isDomain_quadExt_fXT
  | c1t => exact equivXT.toRingEquiv.isDomain_iff.mpr isDomain_quadExt_fXT
  | c0s => exact equivS.toRingEquiv.isDomain_iff.mpr isDomain_quadExt_fS
  | c1s => exact equivS.toRingEquiv.isDomain_iff.mpr isDomain_quadExt_fS

lemma isDomain_RingY (c : Chart) : IsDomain (RingY c) := by
  cases c with
  | c0t => exact equivYT.toRingEquiv.isDomain_iff.mpr isDomain_quadExt_fYT
  | c1t => exact equivYT.toRingEquiv.isDomain_iff.mpr isDomain_quadExt_fYT
  | c0s => exact equivS.toRingEquiv.isDomain_iff.mpr isDomain_quadExt_fS
  | c1s => exact equivS.toRingEquiv.isDomain_iff.mpr isDomain_quadExt_fS

/-- Going-up preserves Krull dimension for an injective integral extension of domains. -/
lemma ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      (fun p q hpq => Ideal.IsIntegral.comap_lt_comap hpq)
  · rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
    refine iSup_le fun l => ?_
    have hker : RingHom.ker (algebraMap R S) ≤ l.head.asIdeal := by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have hx0 : x = 0 := hinj (by simpa using hx)
      simp [hx0]
    obtain ⟨P, hP, hPover⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain l.head.asIdeal hker
    have : P.IsPrime := hP
    have : P.LiesOver l.head.asIdeal := ⟨hPover.symm⟩
    obtain ⟨L, hLlen, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    calc
      (l.length : WithBot ℕ∞) = (L.length : WithBot ℕ∞) := by rw [hLlen]
      _ ≤ ⨆ L' : LTSeries (PrimeSpectrum S), (L'.length : WithBot ℕ∞) :=
        le_iSup (fun L' : LTSeries (PrimeSpectrum S) => (L'.length : WithBot ℕ∞)) L

lemma ringKrullDim_P2 : ringKrullDim P2 = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℂ]
  simp

lemma ringKrullDim_quadExt {f : P2} [IsDomain (QuadExt f)] : ringKrullDim (QuadExt f) = 2 := by
  rw [ringKrullDim_eq_of_isIntegral_of_injective (R := P2) (S := QuadExt f) (quadOfP2_injective f),
    ringKrullDim_P2]

lemma ringKrullDim_RingX (c : Chart) : ringKrullDim (RingX c) = 2 := by
  cases c with
  | c0t =>
    have := isDomain_quadExt_fXT
    rw [ringKrullDim_eq_of_ringEquiv equivXT.toRingEquiv, ringKrullDim_quadExt]
  | c1t =>
    have := isDomain_quadExt_fXT
    change ringKrullDim (RingX .c0t) = 2
    rw [ringKrullDim_eq_of_ringEquiv equivXT.toRingEquiv, ringKrullDim_quadExt]
  | c0s =>
    have := isDomain_quadExt_fS
    change ringKrullDim (RingY .c0s) = 2
    rw [ringKrullDim_eq_of_ringEquiv equivS.toRingEquiv, ringKrullDim_quadExt]
  | c1s =>
    have := isDomain_quadExt_fS
    change ringKrullDim (RingY .c0s) = 2
    rw [ringKrullDim_eq_of_ringEquiv equivS.toRingEquiv, ringKrullDim_quadExt]

lemma ringKrullDim_RingY (c : Chart) : ringKrullDim (RingY c) = 2 := by
  cases c with
  | c0t =>
    have := isDomain_quadExt_fYT
    rw [ringKrullDim_eq_of_ringEquiv equivYT.toRingEquiv, ringKrullDim_quadExt]
  | c1t =>
    have := isDomain_quadExt_fYT
    change ringKrullDim (RingY .c0t) = 2
    rw [ringKrullDim_eq_of_ringEquiv equivYT.toRingEquiv, ringKrullDim_quadExt]
  | c0s =>
    have := isDomain_quadExt_fS
    rw [ringKrullDim_eq_of_ringEquiv equivS.toRingEquiv, ringKrullDim_quadExt]
  | c1s =>
    have := isDomain_quadExt_fS
    change ringKrullDim (RingY .c0s) = 2
    rw [ringKrullDim_eq_of_ringEquiv equivS.toRingEquiv, ringKrullDim_quadExt]

/-- Smoothness identities for branchPoly and eqY on all four affine charts. -/
lemma pderiv_bT_1 : pderiv 1 bT = -3 * X 1 ^ 2 * (1 + X 0 ^ 12) := by
  simp only [bT, map_sub, pderiv_one, pderiv_mul, pderiv_pow, pderiv_X_self, map_add,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

lemma bT_smooth_id : 3 * bT - X 1 * pderiv 1 bT = C (3 : ℂ) := by
  rw [pderiv_bT_1]
  simp only [bT, map_ofNat]
  ring

lemma pderiv_fS_0 : pderiv 0 fS = -12 * X 0 ^ 11 := by
  simp only [fS, map_sub, map_add, pderiv_pow, pderiv_X_self, pderiv_one,
    pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

lemma pderiv_fS_1 : pderiv 1 fS = 3 * X 1 ^ 2 := by
  simp only [fS, map_sub, map_add, pderiv_pow, pderiv_X_self, pderiv_one,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

lemma fS_smooth_id : -12 * fS + 4 * X 1 * pderiv 1 fS + X 0 * pderiv 0 fS = C (12 : ℂ) := by
  rw [pderiv_fS_0, pderiv_fS_1]
  simp only [fS, map_ofNat]
  ring

lemma branchPoly_smooth (c : Chart) :
    Ideal.span ({branchPoly c, pderiv 0 (branchPoly c), pderiv 1 (branchPoly c)} : Set P2) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  cases c with
  | c0t | c1t =>
    have h0 : branchPoly .c0t = bT := rfl
    have hmem : C (3 : ℂ) ∈ Ideal.span ({bT, pderiv 0 bT, pderiv 1 bT} : Set P2) := by
      rw [← bT_smooth_id]
      refine Ideal.sub_mem _ (Ideal.mul_mem_left _ 3 (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ (X 1) (Ideal.subset_span (by simp)))
    have h1 : (1 : P2) = C (3⁻¹ : ℂ) * C (3 : ℂ) := by
      rw [← map_mul]; norm_num
    change (1 : P2) ∈ Ideal.span ({bT, pderiv 0 bT, pderiv 1 bT} : Set P2)
    rw [h1]
    exact Ideal.mul_mem_left _ _ hmem
  | c0s | c1s =>
    have hmem : C (12 : ℂ) ∈ Ideal.span ({fS, pderiv 0 fS, pderiv 1 fS} : Set P2) := by
      rw [← fS_smooth_id]
      refine Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_left _ (-12) (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ (4 * X 1) (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ (X 0) (Ideal.subset_span (by simp)))
    have h1 : (1 : P2) = C ((12 : ℂ)⁻¹) * C (12 : ℂ) := by
      rw [← map_mul]; norm_num
    change (1 : P2) ∈ Ideal.span ({fS, pderiv 0 fS, pderiv 1 fS} : Set P2)
    rw [h1]
    exact Ideal.mul_mem_left _ _ hmem

lemma eqY_smooth (c : Chart) :
    Ideal.span ({eqY c, pderiv 0 (eqY c), pderiv 1 (eqY c), pderiv 2 (eqY c)} : Set P3) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  cases c with
  | c0t | c1t =>
    set g := eqY .c0t
    have hg1 : pderiv 1 g = -1 + 4 * X 1 ^ 3 * (1 + X 0 ^ 12) := by
      simp only [g, eqY, map_sub, pderiv_pow, pderiv_mul, pderiv_one, map_add,
        pderiv_X_self, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      ring
    have hg2 : pderiv 2 g = 2 * X 2 := by
      simp only [g, eqY, map_sub, pderiv_pow, pderiv_mul, pderiv_one, map_add,
        pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      ring
    have hid : -3 * pderiv 1 g + 4 * X 1 ^ 2 * (1 + X 0 ^ 12) *
        (X 1 * pderiv 1 g - 4 * g + 2 * X 2 * pderiv 2 g) = C (3 : ℂ) := by
      rw [hg1, hg2]
      simp only [g, eqY, map_ofNat]
      ring
    have hmem : C (3 : ℂ) ∈ Ideal.span ({g, pderiv 0 g, pderiv 1 g, pderiv 2 g} : Set P3) := by
      rw [← hid]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ (-3) (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.sub_mem _
          (Ideal.mul_mem_left _ (X 1) (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ 4 (Ideal.subset_span (by simp))))
          (Ideal.mul_mem_left _ (2 * X 2) (Ideal.subset_span (by simp)))))
    have h1 : (1 : P3) = C (3⁻¹ : ℂ) * C (3 : ℂ) := by rw [← map_mul]; norm_num
    change (1 : P3) ∈ Ideal.span ({g, pderiv 0 g, pderiv 1 g, pderiv 2 g} : Set P3)
    rw [h1]
    exact Ideal.mul_mem_left _ _ hmem
  | c0s | c1s =>
    set g := eqY .c0s
    have hg0 : pderiv 0 g = 12 * X 0 ^ 11 := by
      simp only [g, eqY, map_sub, map_add, pderiv_pow, pderiv_one, pderiv_X_self,
        pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
        pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      ring
    have hg1 : pderiv 1 g = -3 * X 1 ^ 2 := by
      simp only [g, eqY, map_sub, map_add, pderiv_pow, pderiv_one, pderiv_X_self,
        pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      ring
    have hg2 : pderiv 2 g = 2 * X 2 := by
      simp only [g, eqY, map_sub, map_add, pderiv_pow, pderiv_one, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]
      ring
    have hid : 12 * g - 6 * X 2 * pderiv 2 g - 4 * X 1 * pderiv 1 g - X 0 * pderiv 0 g =
        C (12 : ℂ) := by
      rw [hg0, hg1, hg2]
      simp only [g, eqY, map_ofNat]
      ring
    have hmem : C (12 : ℂ) ∈ Ideal.span ({g, pderiv 0 g, pderiv 1 g, pderiv 2 g} : Set P3) := by
      rw [← hid]
      refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _
        (Ideal.mul_mem_left _ 12 (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ (6 * X 2) (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ (4 * X 1) (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ (X 0) (Ideal.subset_span (by simp)))
    have h1 : (1 : P3) = C ((12 : ℂ)⁻¹) * C (12 : ℂ) := by rw [← map_mul]; norm_num
    change (1 : P3) ∈ Ideal.span ({g, pderiv 0 g, pderiv 1 g, pderiv 2 g} : Set P3)
    rw [h1]
    exact Ideal.mul_mem_left _ _ hmem

/-- Squarefreeness of bT, fYT = X 1 * bT, and fS in the UFD P2. -/
lemma dvd_pderiv_of_sq_dvd {p f : P2} (i : Fin 2) (h : p * p ∣ f) : p ∣ pderiv i f := by
  rcases h with ⟨q, rfl⟩
  rw [pderiv_mul, pderiv_mul]
  refine ⟨pderiv i p * q + pderiv i p * q + p * pderiv i q, ?_⟩
  ring

lemma squarefree_bT : Squarefree bT := by
  intro p hp
  have hd0 : p ∣ bT := dvd_trans (dvd_mul_right p p) hp
  have hd1 : p ∣ pderiv 1 bT := dvd_pderiv_of_sq_dvd 1 hp
  have hd3 : p ∣ C (3 : ℂ) := by
    rw [← bT_smooth_id]
    exact dvd_sub (dvd_mul_of_dvd_right hd0 3) (dvd_mul_of_dvd_right hd1 (X 1))
  have hu3 : IsUnit (C (3 : ℂ) : P2) := (Ne.isUnit (by norm_num : (3 : ℂ) ≠ 0)).map C
  exact isUnit_of_dvd_unit hd3 hu3

lemma squarefree_fYT : Squarefree fYT := by
  intro p hp
  by_contra hnu
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_dvd_iff] at hp
    have h1 := congrArg (aeval (R := ℂ) (![0, 2] : Fin 2 → ℂ)) hp
    have h2 : aeval (R := ℂ) (![0, 2] : Fin 2 → ℂ) fYT = (-14 : ℂ) := by
      simp only [fYT, bT, map_mul, map_sub, map_one, map_pow, map_add, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [h2, map_zero] at h1
    norm_num at h1
  obtain ⟨π, hπ_irr, hπ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hp0
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irr
  have hπ2 : π * π ∣ X 1 * bT := dvd_trans (mul_dvd_mul hπ_dvd hπ_dvd) hp
  by_cases h1 : π ∣ X 1
  · have hass : Associated π (X 1) := by
      rcases h1 with ⟨u, hu⟩
      have hu_unit : IsUnit u := (prime_X1.irreducible.isUnit_or_isUnit hu).resolve_left hπ_prime.not_isUnit
      exact ⟨hu_unit.unit, hu.symm⟩
    have hX2 : X 1 * X 1 ∣ X 1 * bT :=
      (mul_dvd_mul hass.symm.dvd hass.symm.dvd).trans hπ2
    have hXb : X 1 ∣ bT := (mul_dvd_mul_iff_left (X_ne_zero 1)).mp hX2
    have hev := (X1_dvd_iff_evalZ0 bT).mp hXb
    rw [evalZ0_bT] at hev
    exact one_ne_zero hev
  · have hπb : π ∣ bT := (hπ_prime.dvd_or_dvd (dvd_trans (dvd_mul_right π π) hπ2)).resolve_left h1
    rcases hπb with ⟨q, hq⟩
    have hπ2q : π * π ∣ π * (X 1 * q) := by
      simpa [hq, mul_left_comm, mul_assoc] using hπ2
    have hπXq : π ∣ X 1 * q := (mul_dvd_mul_iff_left hπ_prime.ne_zero).mp hπ2q
    have hπq : π ∣ q := (hπ_prime.dvd_or_dvd hπXq).resolve_left h1
    have hπ2b : π * π ∣ bT := by
      rw [hq]
      exact mul_dvd_mul_left π hπq
    exact hπ_prime.not_isUnit (squarefree_bT π hπ2b)

lemma squarefree_fS : Squarefree fS := by
  intro p hp
  have hd : p ∣ fS := dvd_trans (dvd_mul_right p p) hp
  have hd0 : p ∣ pderiv 0 fS := dvd_pderiv_of_sq_dvd 0 hp
  have hd1 : p ∣ pderiv 1 fS := dvd_pderiv_of_sq_dvd 1 hp
  have hd12 : p ∣ C (12 : ℂ) := by
    rw [← fS_smooth_id]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd (-12))
      (dvd_mul_of_dvd_right hd1 (4 * X 1))) (dvd_mul_of_dvd_right hd0 (X 0))
  have hu12 : IsUnit (C (12 : ℂ) : P2) := (Ne.isUnit (by norm_num : (12 : ℂ) ≠ 0)).map C
  exact isUnit_of_dvd_unit hd12 hu12

/-- Key UFD lemma: if f is squarefree in P2 and d^2 | f * b^2, then d | b. -/
lemma ufd_dvd_of_sq_dvd_sqfree {f : P2} (hf : Squarefree f) :
    ∀ d b : P2, d * d ∣ f * (b * b) → d ∣ b := by
  intro d
  refine UniqueFactorizationMonoid.induction_on_prime d ?_ ?_ ?_
  · intro b h
    simp only [zero_mul, zero_dvd_iff] at h
    rcases mul_eq_zero.mp h with hf0 | hb0
    · exfalso; exact (prime_X1.not_isUnit (hf (X 1) (by simp [hf0])))
    · exact ⟨0, by simpa using mul_self_eq_zero.mp hb0⟩
  · intro u hu b _
    exact hu.dvd
  · intro d' π _ hπ ih b h
    have hπ2 : π * π ∣ f * (b * b) :=
      dvd_trans (mul_dvd_mul (dvd_mul_right π d') (dvd_mul_right π d')) h
    have hπb : π ∣ b := by
      by_contra hnb
      have hπf : π ∣ f :=
        (hπ.dvd_or_dvd (dvd_trans (dvd_mul_right π π) hπ2)).resolve_right
          (fun hbb => hnb (hπ.dvd_or_dvd hbb |>.elim id id))
      rcases hπf with ⟨q, rfl⟩
      have hπqb : π ∣ q * (b * b) := by
        have h1 : π * π ∣ π * (q * (b * b)) := by simpa [mul_assoc] using hπ2
        exact (mul_dvd_mul_iff_left hπ.ne_zero).mp h1
      have hπq : π ∣ q :=
        (hπ.dvd_or_dvd hπqb).resolve_right
          (fun hbb => hnb (hπ.dvd_or_dvd hbb |>.elim id id))
      exact hπ.not_isUnit (hf π (mul_dvd_mul_left π hπq))
    rcases hπb with ⟨b', rfl⟩
    have hcancel : d' * d' ∣ f * (b' * b') := by
      have h1 : (π * π) * (d' * d') ∣ (π * π) * (f * (b' * b')) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using h
      exact (mul_dvd_mul_iff_left (mul_ne_zero hπ.ne_zero hπ.ne_zero)).mp h1
    exact mul_dvd_mul_left π (ih b' hcancel)

/-- Any quadratic extension QuadExt f with squarefree f is integrally closed. -/
lemma isIntegrallyClosed_quadExt {f : P2} [IsDomain (QuadExt f)] (hf : Squarefree f) :
    IsIntegrallyClosed (QuadExt f) := by
  let K := FractionRing (QuadExt f)
  let σ : K ≃+* K :=
    IsLocalization.ringEquivOfRingEquiv K K (quadConj f).toRingEquiv
      (M := nonZeroDivisors (QuadExt f)) (T := nonZeroDivisors (QuadExt f)) (by
        ext q
        simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
        constructor
        · rintro ⟨a, ha, rfl⟩ h0
          exact ha ((quadConj f).injective (by simpa using h0))
        · intro hq
          exact ⟨(quadConj f).symm q,
            fun h0 => hq (by rw [← (quadConj f).apply_symm_apply q, h0, map_zero]),
            (quadConj f).apply_symm_apply q⟩)
  have hσ_map : ∀ q : QuadExt f, σ (algebraMap (QuadExt f) K q) =
      algebraMap (QuadExt f) K (quadConj f q) := fun q => by
    simp [σ]
  have hσ_P2 : ∀ p : P2, σ (algebraMap P2 K p) = algebraMap P2 K p := fun p => by
    rw [IsScalarTower.algebraMap_apply P2 (QuadExt f) K, hσ_map, AlgEquiv.commutes]
  have hP2_inj : Function.Injective (algebraMap P2 K) := by
    rw [IsScalarTower.algebraMap_eq P2 (QuadExt f) K]
    exact (IsFractionRing.injective (QuadExt f) K).comp (quadOfP2_injective f)
  refine (isIntegrallyClosed_iff K).mpr fun {x} hx => ?_
  have hxP2 : IsIntegral P2 x := isIntegral_trans (R := P2) (A := QuadExt f) x hx
  have hσxP2 : IsIntegral P2 (σ x) := by
    rcases hxP2 with ⟨P, hPmon, hPeval⟩
    refine ⟨P, hPmon, ?_⟩
    have h := congrArg σ.toRingHom hPeval
    rw [map_zero, Polynomial.hom_eval₂] at h
    have hcomp : σ.toRingHom.comp (algebraMap P2 K) = algebraMap P2 K :=
      RingHom.ext fun p => hσ_P2 p
    rw [hcomp] at h
    exact h
  -- Write x = algebraMap (a, b) / algebraMap (d, 0) using norm rationalization
  obtain ⟨⟨num, ⟨den, hden⟩⟩, hx_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (QuadExt f)) x
  have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
  let q := num * quadConj f den
  let d : P2 := quadNorm den
  have hd0 : d ≠ 0 := by
    intro h0
    have h1 : den * quadConj f den = 0 := by
      rw [mul_quadConj, show quadNorm den = 0 from h0, map_zero]
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hden0 h2
    · exact hden0 ((quadConj f).injective (by simpa using h2))
  have hdx : algebraMap P2 K d * x = algebraMap (QuadExt f) K q := by
    have hmk : algebraMap (QuadExt f) K den * x = algebraMap (QuadExt f) K num := by
      rw [← hx_eq]
      exact IsLocalization.mk'_spec' K num ⟨den, hden⟩
    calc
      algebraMap P2 K d * x = algebraMap (QuadExt f) K (den * quadConj f den) * x := by
        rw [mul_quadConj, IsScalarTower.algebraMap_apply P2 (QuadExt f) K]
      _ = algebraMap (QuadExt f) K (quadConj f den) * (algebraMap (QuadExt f) K den * x) := by
        rw [map_mul]; ring
      _ = algebraMap (QuadExt f) K (quadConj f den) * algebraMap (QuadExt f) K num := by rw [hmk]
      _ = algebraMap (QuadExt f) K q := by
        dsimp only [q]; rw [← map_mul, mul_comm]
  have hdx_ne : algebraMap P2 K d ≠ 0 := fun h0 => hd0 (hP2_inj (by simpa using h0))
  -- Trace x + σ x = 2 q.re / d and norm x * σ x = (q.re^2 - f q.im^2) / d^2 are integral over P2
  have htr_int : IsIntegral P2 (x + σ x) := hxP2.add hσxP2
  have hnm_int : IsIntegral P2 (x * σ x) := hxP2.mul hσxP2
  have htr_eq : algebraMap P2 K d * (x + σ x) = algebraMap P2 K (2 * q.re) := by
    calc
      algebraMap P2 K d * (x + σ x) = algebraMap P2 K d * x + σ (algebraMap P2 K d * x) := by
        rw [map_mul, hσ_P2]; ring
      _ = algebraMap (QuadExt f) K q + algebraMap (QuadExt f) K (quadConj f q) := by
        rw [hdx, hσ_map]
      _ = algebraMap (QuadExt f) K (q + quadConj f q) := (map_add _ _ _).symm
      _ = algebraMap P2 K (2 * q.re) := by
        rw [add_quadConj, IsScalarTower.algebraMap_apply P2 (QuadExt f) K]
  have hnm_eq : algebraMap P2 K (d * d) * (x * σ x) = algebraMap P2 K (quadNorm q) := by
    calc
      algebraMap P2 K (d * d) * (x * σ x) =
          (algebraMap P2 K d * x) * σ (algebraMap P2 K d * x) := by
        rw [map_mul, map_mul, hσ_P2]; ring
      _ = algebraMap (QuadExt f) K q * algebraMap (QuadExt f) K (quadConj f q) := by
        rw [hdx, hσ_map]
      _ = algebraMap (QuadExt f) K (q * quadConj f q) := (map_mul _ _ _).symm
      _ = algebraMap P2 K (quadNorm q) := by
        rw [mul_quadConj, IsScalarTower.algebraMap_apply P2 (QuadExt f) K]
  -- Embed FractionRing P2 into K and apply IsIntegrallyClosed P2
  let ι : FractionRing P2 →+* K :=
    IsFractionRing.lift hP2_inj
  have hι_inj : Function.Injective ι := ι.injective
  have hι_comp : ∀ p : P2, ι (algebraMap P2 (FractionRing P2) p) = algebraMap P2 K p :=
    fun p => IsFractionRing.lift_algebraMap hP2_inj p
  -- Pull trace into FractionRing P2
  let trF : FractionRing P2 :=
    IsLocalization.mk' (FractionRing P2) (2 * q.re) ⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩
  have hι_tr : ι trF = x + σ x := by
    apply mul_left_cancel₀ hdx_ne
    have hspec := IsLocalization.mk'_spec' (FractionRing P2) (2 * q.re)
      ⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩
    change algebraMap P2 (FractionRing P2) d * trF = algebraMap P2 (FractionRing P2) (2 * q.re) at hspec
    rw [htr_eq, ← hι_comp d, ← map_mul, hspec, hι_comp]
  have htrF_int : IsIntegral P2 trF := by
    rcases htr_int with ⟨P, hPmon, hPeval⟩
    refine ⟨P, hPmon, hι_inj ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    have hc : ι.comp (algebraMap P2 (FractionRing P2)) = algebraMap P2 K :=
      RingHom.ext hι_comp
    rw [hc, hι_tr]
    exact hPeval
  obtain ⟨t0, ht0⟩ := (isIntegrallyClosed_iff (FractionRing P2)).mp inferInstance htrF_int
  have hd_dvd_2a : d ∣ 2 * q.re := by
    refine ⟨t0, ?_⟩
    have hspec := IsLocalization.mk'_spec' (FractionRing P2) (2 * q.re)
      ⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩
    change algebraMap P2 (FractionRing P2) d * trF = algebraMap P2 (FractionRing P2) (2 * q.re) at hspec
    rw [← ht0, ← map_mul] at hspec
    exact (IsFractionRing.injective P2 (FractionRing P2) hspec).symm
  have hd_dvd_a : d ∣ q.re := by
    rcases hd_dvd_2a with ⟨k, hk⟩
    refine ⟨C (2⁻¹ : ℂ) * k, ?_⟩
    calc
      q.re = C (2⁻¹ : ℂ) * (C (2 : ℂ) * q.re) := by
        rw [← mul_assoc, ← map_mul]; norm_num
      _ = C (2⁻¹ : ℂ) * (2 * q.re) := by simp only [map_ofNat]
      _ = C (2⁻¹ : ℂ) * (d * k) := by rw [hk]
      _ = d * (C (2⁻¹ : ℂ) * k) := by ring
  rcases hd_dvd_a with ⟨a0, ha0⟩
  -- Pull norm into FractionRing P2
  have hd2_ne : d * d ≠ 0 := mul_ne_zero hd0 hd0
  let nmF : FractionRing P2 :=
    IsLocalization.mk' (FractionRing P2) (quadNorm q) ⟨d * d, mem_nonZeroDivisors_of_ne_zero hd2_ne⟩
  have hι_nm : ι nmF = x * σ x := by
    have hdd_ne : algebraMap P2 K (d * d) ≠ 0 := fun h0 => hd2_ne (hP2_inj (by simpa using h0))
    apply mul_left_cancel₀ hdd_ne
    have hspec := IsLocalization.mk'_spec' (FractionRing P2) (quadNorm q)
      ⟨d * d, mem_nonZeroDivisors_of_ne_zero hd2_ne⟩
    change algebraMap P2 (FractionRing P2) (d * d) * nmF = algebraMap P2 (FractionRing P2) (quadNorm q) at hspec
    rw [hnm_eq, ← hι_comp (d * d), ← map_mul, hspec, hι_comp]
  have hnmF_int : IsIntegral P2 nmF := by
    rcases hnm_int with ⟨P, hPmon, hPeval⟩
    refine ⟨P, hPmon, hι_inj ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    have hc : ι.comp (algebraMap P2 (FractionRing P2)) = algebraMap P2 K :=
      RingHom.ext hι_comp
    rw [hc, hι_nm]
    exact hPeval
  obtain ⟨n0, hn0⟩ := (isIntegrallyClosed_iff (FractionRing P2)).mp inferInstance hnmF_int
  have hd2_dvd_nm : d * d ∣ quadNorm q := by
    refine ⟨n0, ?_⟩
    have hspec := IsLocalization.mk'_spec' (FractionRing P2) (quadNorm q)
      ⟨d * d, mem_nonZeroDivisors_of_ne_zero hd2_ne⟩
    change algebraMap P2 (FractionRing P2) (d * d) * nmF = algebraMap P2 (FractionRing P2) (quadNorm q) at hspec
    rw [← hn0, ← map_mul] at hspec
    exact (IsFractionRing.injective P2 (FractionRing P2) hspec).symm
  have hd2_dvd_fb2 : d * d ∣ f * (q.im * q.im) := by
    have hsub : f * (q.im * q.im) = d * d * (a0 * a0) - quadNorm q := by
      simp only [quadNorm, ha0]; ring
    rw [hsub]
    exact dvd_sub (dvd_mul_right _ _) hd2_dvd_nm
  rcases ufd_dvd_of_sq_dvd_sqfree hf d q.im hd2_dvd_fb2 with ⟨b0, hb0⟩
  refine ⟨⟨a0, b0⟩, ?_⟩
  apply mul_left_cancel₀ hdx_ne
  rw [hdx, IsScalarTower.algebraMap_apply P2 (QuadExt f) K, ← map_mul]
  congr 1
  apply QuadExt.ext <;> simp [ha0, hb0]

lemma isIntegrallyClosed_RingY (c : Chart) : IsIntegrallyClosed (RingY c) := by
  cases c with
  | c0t =>
    have := isDomain_quadExt_fYT
    have := isIntegrallyClosed_quadExt squarefree_fYT
    exact IsIntegrallyClosed.of_equiv equivYT.symm.toRingEquiv
  | c1t =>
    have := isDomain_quadExt_fYT
    have := isIntegrallyClosed_quadExt squarefree_fYT
    exact IsIntegrallyClosed.of_equiv equivYT.symm.toRingEquiv
  | c0s =>
    have := isDomain_quadExt_fS
    have := isIntegrallyClosed_quadExt squarefree_fS
    exact IsIntegrallyClosed.of_equiv equivS.symm.toRingEquiv
  | c1s =>
    have := isDomain_quadExt_fS
    have := isIntegrallyClosed_quadExt squarefree_fS
    exact IsIntegrallyClosed.of_equiv equivS.symm.toRingEquiv

/-! ## Part 3: Normalization nu : Y -> X, non-normality of X, and exact non-normal locus -/

/-- The T-chart normalization pullback in QuadExt coordinates: (a, b) |-> (a, X 1 * b). -/
noncomputable def quadNormMap : QuadExt fXT →ₐ[ℂ] QuadExt fYT where
  toFun q := ⟨q.re, X 1 * q.im⟩
  map_one' := QuadExt.ext rfl (by simp)
  map_mul' a b := QuadExt.ext
    (by
      change a.re * b.re + fXT * a.im * b.im = a.re * b.re + fYT * (X 1 * a.im) * (X 1 * b.im)
      simp only [fXT, fYT]; ring)
    (by
      change X 1 * (a.re * b.im + a.im * b.re) = a.re * (X 1 * b.im) + (X 1 * a.im) * b.re
      ring)
  map_zero' := QuadExt.ext rfl (by simp)
  map_add' a b := QuadExt.ext rfl (by change X 1 * (a.im + b.im) = X 1 * a.im + X 1 * b.im; ring)
  commutes' c := QuadExt.ext rfl (by simp)

lemma equivYT_normPullbackT (r : RingX .c0t) :
    equivYT (normPullbackT r) = quadNormMap (equivXT r) := by
  refine Quotient.inductionOn' r fun p => ?_
  have hcomp :
      (equivYT.toAlgHom.comp normPullbackT).comp
        (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX .c0t} : Set P3))) =
      (quadNormMap.comp equivXT.toAlgHom).comp
        (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX .c0t} : Set P3))) := by
    ext i
    fin_cases i
    · dsimp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, normPullbackT]
      rw [liftₐ_mk]
      simp [equivXT_mk_X0, equivYT_mk_X0, quadNormMap]
    · dsimp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, normPullbackT]
      rw [liftₐ_mk]
      simp [equivXT_mk_X1, equivYT_mk_X1, quadNormMap]
    · dsimp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, normPullbackT]
      rw [liftₐ_mk]
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X]
      change equivYT (Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 1 * X 2)) =
        quadNormMap (equivXT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 2)))
      rw [map_mul, map_mul, equivYT_mk_X1, equivYT_mk_X2, equivXT_mk_X2]
      apply QuadExt.ext
      · simp [quadNormMap]
      · simp [quadNormMap]
  exact AlgHom.congr_fun hcomp p

lemma quadNormMap_injective : Function.Injective quadNormMap := by
  intro a b h
  have hre : a.re = b.re := by simpa [quadNormMap] using congrArg QuadExt.re h
  have him : X 1 * a.im = X 1 * b.im := by simpa [quadNormMap] using congrArg QuadExt.im h
  exact QuadExt.ext hre (mul_left_cancel₀ (X_ne_zero 1) him)

lemma normPullback_props (c : Chart) :
    Function.Injective (normPullback c) ∧
    (normPullback c).toRingHom.IsIntegral ∧
    (∀ r : RingY c, ∃ a b : RingX c, b ≠ 0 ∧ normPullback c b * r = normPullback c a) := by
  cases c with
  | c0s =>
    have : IsDomain (RingX .c0s) := isDomain_RingX .c0s
    refine ⟨Function.injective_id, fun r => ⟨Polynomial.X - Polynomial.C r,
      Polynomial.monic_X_sub_C r, by
        show Polynomial.eval₂ (RingHom.id _) r (Polynomial.X - Polynomial.C r) = 0
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]⟩,
      fun r => ⟨r, 1, one_ne_zero, by dsimp only [normPullback, AlgHom.id_apply]; exact one_mul r⟩⟩
  | c1s =>
    have : IsDomain (RingX .c1s) := isDomain_RingX .c1s
    refine ⟨Function.injective_id, fun r => ⟨Polynomial.X - Polynomial.C r,
      Polynomial.monic_X_sub_C r, by
        show Polynomial.eval₂ (RingHom.id _) r (Polynomial.X - Polynomial.C r) = 0
        simp [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]⟩,
      fun r => ⟨r, 1, one_ne_zero, by dsimp only [normPullback, AlgHom.id_apply]; exact one_mul r⟩⟩
  | c0t | c1t =>
    have hinj : Function.Injective normPullbackT := by
      intro x y h
      apply equivXT.injective
      apply quadNormMap_injective
      rw [← equivYT_normPullbackT, ← equivYT_normPullbackT, h]
    have hint : normPullbackT.toRingHom.IsIntegral := by
      intro r
      let q := equivYT r
      let aX : RingX .c0t := equivXT.symm ⟨2 * q.re, 0⟩
      let cX : RingX .c0t := equivXT.symm ⟨quadNorm q, 0⟩
      refine ⟨Polynomial.X ^ 2 - Polynomial.C aX * Polynomial.X + Polynomial.C cX, ?_, ?_⟩
      · have hdeg : (Polynomial.C aX * Polynomial.X - Polynomial.C cX).degree <
            (Polynomial.X ^ 2 : Polynomial (RingX .c0t)).degree := by
          have := isDomain_RingX .c0t
          have h2 : (Polynomial.X ^ 2 : Polynomial (RingX .c0t)).degree = 2 := by simp
          rw [h2]
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
          · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
            have hC : (Polynomial.C aX).degree ≤ 0 := Polynomial.degree_C_le
            have hX : (Polynomial.X : Polynomial (RingX .c0t)).degree = 1 := Polynomial.degree_X
            rw [hX]
            exact lt_of_le_of_lt (add_le_add_left hC 1) (by decide)
          · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
        have heq : Polynomial.X ^ 2 - Polynomial.C aX * Polynomial.X + Polynomial.C cX =
            Polynomial.X ^ 2 - (Polynomial.C aX * Polynomial.X - Polynomial.C cX) := by ring
        rw [heq]
        exact (Polynomial.monic_X_pow 2).sub_of_left hdeg
      · apply equivYT.injective
        simp only [map_zero, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, map_add, map_sub,
          map_pow, map_mul]
        change q ^ 2 - equivYT (normPullbackT aX) * q + equivYT (normPullbackT cX) = 0
        rw [equivYT_normPullbackT, equivYT_normPullbackT]
        simp only [aX, cX, AlgEquiv.apply_symm_apply]
        apply QuadExt.ext <;> simp [quadNormMap, quadNorm, pow_two] <;> ring
    have hbir : ∀ r : RingY .c0t, ∃ a b : RingX .c0t, b ≠ 0 ∧ normPullbackT b * r = normPullbackT a := by
      intro r
      let q := equivYT r
      refine ⟨equivXT.symm ⟨X 1 * q.re, q.im⟩, equivXT.symm ⟨X 1, 0⟩, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun z => (equivXT z).re) h0
        simp at h1
      · apply equivYT.injective
        rw [map_mul, equivYT_normPullbackT, equivYT_normPullbackT]
        simp only [AlgEquiv.apply_symm_apply]
        apply QuadExt.ext
        · simp only [quadNormMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, QuadExt.mul_re, q]
          ring
        · simp only [quadNormMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
            OneHom.coe_mk, QuadExt.mul_im, q]
          ring
    exact ⟨hinj, hint, hbir⟩

lemma evalCoordsX_quad (c : Chart) (x : AdmissibleX) (h : inChartCoords c x.u0 x.u1 x.s x.t)
    (a b : P2) :
    evalCoordsX c x h (Ideal.Quotient.mk _ (liftP2 a + liftP2 b * X 2)) =
      aeval ![(chartCoordsF4 c x.u0 x.u1 x.s x.t h).1, (chartCoordsF4 c x.u0 x.u1 x.s x.t h).2] a +
      aeval ![(chartCoordsF4 c x.u0 x.u1 x.s x.t h).1, (chartCoordsF4 c x.u0 x.u1 x.s x.t h).2] b *
        chartCoordW c x h := by
  dsimp only [evalCoordsX]
  rw [liftₐ_mk]
  simp only [map_add, map_mul, aeval_X, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hlift : ∀ g : P2,
      aeval ![(chartCoordsF4 c x.u0 x.u1 x.s x.t h).1,
              (chartCoordsF4 c x.u0 x.u1 x.s x.t h).2,
              chartCoordW c x h] (liftP2 g) =
      aeval ![(chartCoordsF4 c x.u0 x.u1 x.s x.t h).1,
              (chartCoordsF4 c x.u0 x.u1 x.s x.t h).2] g := by
    intro g
    have hcomp :
        (aeval ![(chartCoordsF4 c x.u0 x.u1 x.s x.t h).1,
                 (chartCoordsF4 c x.u0 x.u1 x.s x.t h).2,
                 chartCoordW c x h]).comp liftP2 =
        aeval ![(chartCoordsF4 c x.u0 x.u1 x.s x.t h).1,
                (chartCoordsF4 c x.u0 x.u1 x.s x.t h).2] := by
      ext i; fin_cases i <;> simp [liftP2]
    exact AlgHom.congr_fun hcomp g
  rw [hlift, hlift]

lemma evalCoordsY_quad (c : Chart) (y : AdmissibleY) (h : inChartCoords c y.u0 y.u1 y.s y.t)
    (a b : P2) :
    evalCoordsY c y h (Ideal.Quotient.mk _ (liftP2 a + liftP2 b * X 2)) =
      aeval ![(chartCoordsF4 c y.u0 y.u1 y.s y.t h).1, (chartCoordsF4 c y.u0 y.u1 y.s y.t h).2] a +
      aeval ![(chartCoordsF4 c y.u0 y.u1 y.s y.t h).1, (chartCoordsF4 c y.u0 y.u1 y.s y.t h).2] b *
        chartCoordY c y h := by
  dsimp only [evalCoordsY]
  rw [liftₐ_mk]
  simp only [map_add, map_mul, aeval_X, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hlift : ∀ g : P2,
      aeval ![(chartCoordsF4 c y.u0 y.u1 y.s y.t h).1,
              (chartCoordsF4 c y.u0 y.u1 y.s y.t h).2,
              chartCoordY c y h] (liftP2 g) =
      aeval ![(chartCoordsF4 c y.u0 y.u1 y.s y.t h).1,
              (chartCoordsF4 c y.u0 y.u1 y.s y.t h).2] g := by
    intro g
    have hcomp :
        (aeval ![(chartCoordsF4 c y.u0 y.u1 y.s y.t h).1,
                 (chartCoordsF4 c y.u0 y.u1 y.s y.t h).2,
                 chartCoordY c y h]).comp liftP2 =
        aeval ![(chartCoordsF4 c y.u0 y.u1 y.s y.t h).1,
                (chartCoordsF4 c y.u0 y.u1 y.s y.t h).2] := by
      ext i; fin_cases i <;> simp [liftP2]
    exact AlgHom.congr_fun hcomp g
  rw [hlift, hlift]

lemma chartCoordW_normCoords (c : Chart) (y : AdmissibleY)
    (h : inChartCoords c y.u0 y.u1 y.s y.t) :
    chartCoordW c (normCoords y) h =
      evalCoordsY c y h (condGen c) * chartCoordY c y h := by
  cases c with
  | c0t =>
    dsimp only [condGen, evalCoordsY]
    rw [liftₐ_mk]
    simp only [chartCoordW, normCoords, chartCoordsF4, chartCoordY, aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  | c1t =>
    dsimp only [condGen, evalCoordsY]
    rw [liftₐ_mk]
    simp only [chartCoordW, normCoords, chartCoordsF4, chartCoordY, aeval_X,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  | c0s =>
    simp only [chartCoordW, normCoords, condGen, map_one, one_mul, chartCoordY, invNZ, Units.mk0]
    field_simp [h.1, h.2]
  | c1s =>
    simp only [chartCoordW, normCoords, condGen, map_one, one_mul, chartCoordY, invNZ, Units.mk0]
    field_simp [h.1, h.2]

lemma normPullbackT_mk_X0 :
    normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 0)) =
      Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 0) := by
  dsimp only [normPullbackT]; rw [liftₐ_mk]; simp

lemma normPullbackT_mk_X1 :
    normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 1)) =
      Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 1) := by
  dsimp only [normPullbackT]; rw [liftₐ_mk]; simp

lemma normPullbackT_mk_X2 :
    normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 2)) =
      Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 1 * X 2) := by
  dsimp only [normPullbackT]; rw [liftₐ_mk]
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, aeval_X,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

lemma normMap_compat (c : Chart) (q : PointY) :
    (inChartY c q ↔ inChartX c (normMap q)) ∧
    ∀ (hq : inChartY c q) (hx : inChartX c (normMap q)) (a : RingX c),
      evalAtY c q hq (normPullback c a) = evalAtX c (normMap q) hx a := by
  refine Quotient.inductionOn q fun y => ?_
  refine ⟨Iff.rfl, fun hq hx a => ?_⟩
  have hq' : inChartCoords c y.u0 y.u1 y.s y.t := hq
  have hx' : inChartCoords c (normCoords y).u0 (normCoords y).u1 (normCoords y).s (normCoords y).t := hx
  change evalCoordsY c y hq' (normPullback c a) = evalCoordsX c (normCoords y) hx' a
  have hcomp : (evalCoordsY c y hq').comp (normPullback c) = evalCoordsX c (normCoords y) hx' := by
    cases c with
    | c0t =>
      apply AlgHom.ext; intro r; refine Quotient.inductionOn' r fun p => ?_
      have h1 : ((evalCoordsY .c0t y hq').comp normPullbackT).comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX .c0t} : Set P3))) =
          (evalCoordsX .c0t (normCoords y) hx').comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX .c0t} : Set P3))) := by
        ext i; fin_cases i
        · change evalCoordsY .c0t y hq' (normPullbackT (Ideal.Quotient.mk _ (X 0))) =
              evalCoordsX .c0t (normCoords y) hx' (Ideal.Quotient.mk _ (X 0))
          rw [normPullbackT_mk_X0]
          dsimp only [evalCoordsY, evalCoordsX]; rw [liftₐ_mk, liftₐ_mk]
          simp [normCoords, chartCoordsF4]
        · change evalCoordsY .c0t y hq' (normPullbackT (Ideal.Quotient.mk _ (X 1))) =
              evalCoordsX .c0t (normCoords y) hx' (Ideal.Quotient.mk _ (X 1))
          rw [normPullbackT_mk_X1]
          dsimp only [evalCoordsY, evalCoordsX]; rw [liftₐ_mk, liftₐ_mk]
          simp [normCoords, chartCoordsF4]
        · change evalCoordsY .c0t y hq' (normPullbackT (Ideal.Quotient.mk _ (X 2))) =
              evalCoordsX .c0t (normCoords y) hx' (Ideal.Quotient.mk _ (X 2))
          rw [normPullbackT_mk_X2]
          have hw : chartCoordW .c0t (normCoords y) hx' =
              evalCoordsY .c0t y hq' (condGen .c0t) * chartCoordY .c0t y hq' :=
            chartCoordW_normCoords .c0t y hq'
          dsimp only [condGen, evalCoordsY, evalCoordsX] at hw ⊢
          rw [liftₐ_mk] at hw
          rw [liftₐ_mk, liftₐ_mk]
          simpa using hw.symm
      exact AlgHom.congr_fun h1 p
    | c1t =>
      apply AlgHom.ext; intro r; refine Quotient.inductionOn' r fun p => ?_
      have h1 : ((evalCoordsY .c1t y hq').comp normPullbackT).comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX .c1t} : Set P3))) =
          (evalCoordsX .c1t (normCoords y) hx').comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX .c1t} : Set P3))) := by
        ext i; fin_cases i
        · change evalCoordsY .c1t y hq' (normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 0))) =
              evalCoordsX .c1t (normCoords y) hx' (Ideal.Quotient.mk (Ideal.span ({eqX .c1t} : Set P3)) (X 0))
          rw [normPullbackT_mk_X0]
          change evalCoordsY .c1t y hq' (Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 0)) = _
          dsimp only [evalCoordsY, evalCoordsX]; rw [liftₐ_mk, liftₐ_mk]
          simp [normCoords, chartCoordsF4]
        · change evalCoordsY .c1t y hq' (normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 1))) =
              evalCoordsX .c1t (normCoords y) hx' (Ideal.Quotient.mk (Ideal.span ({eqX .c1t} : Set P3)) (X 1))
          rw [normPullbackT_mk_X1]
          change evalCoordsY .c1t y hq' (Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 1)) = _
          dsimp only [evalCoordsY, evalCoordsX]; rw [liftₐ_mk, liftₐ_mk]
          simp [normCoords, chartCoordsF4]
        · change evalCoordsY .c1t y hq' (normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 2))) =
              evalCoordsX .c1t (normCoords y) hx' (Ideal.Quotient.mk (Ideal.span ({eqX .c1t} : Set P3)) (X 2))
          rw [normPullbackT_mk_X2]
          change evalCoordsY .c1t y hq' (Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 1 * X 2)) = _
          have hw : chartCoordW .c1t (normCoords y) hx' =
              evalCoordsY .c1t y hq' (condGen .c1t) * chartCoordY .c1t y hq' :=
            chartCoordW_normCoords .c1t y hq'
          dsimp only [condGen, evalCoordsY, evalCoordsX] at hw ⊢
          rw [liftₐ_mk] at hw
          rw [liftₐ_mk, liftₐ_mk]
          simpa using hw.symm
      exact AlgHom.congr_fun h1 p
    | c0s =>
      apply AlgHom.ext; intro r; refine Quotient.inductionOn' r fun p => ?_
      have hw := chartCoordW_normCoords .c0s y hq'
      simp only [condGen, map_one, one_mul] at hw
      have h1 : (evalCoordsY .c0s y hq').comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqY .c0s} : Set P3))) =
          (evalCoordsX .c0s (normCoords y) hx').comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX .c0s} : Set P3))) := by
        ext i; fin_cases i
        · simp [evalCoordsY, evalCoordsX, normCoords, chartCoordsF4]
        · simp [evalCoordsY, evalCoordsX, normCoords, chartCoordsF4]
        · simp [evalCoordsY, evalCoordsX, hw]
      exact AlgHom.congr_fun h1 p
    | c1s =>
      apply AlgHom.ext; intro r; refine Quotient.inductionOn' r fun p => ?_
      have hw := chartCoordW_normCoords .c1s y hq'
      simp only [condGen, map_one, one_mul] at hw
      have h1 : (evalCoordsY .c1s y hq').comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqY .c1s} : Set P3))) =
          (evalCoordsX .c1s (normCoords y) hx').comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX .c1s} : Set P3))) := by
        ext i; fin_cases i
        · simp [evalCoordsY, evalCoordsX, normCoords, chartCoordsF4]
        · simp [evalCoordsY, evalCoordsX, normCoords, chartCoordsF4]
        · simp [evalCoordsY, evalCoordsX, hw]
      exact AlgHom.congr_fun h1 p
  exact AlgHom.congr_fun hcomp a

/-- RingX .c0t (and RingX .c1t) is not integrally closed: w / z is integral yet outside RingX. -/
lemma not_isIntegrallyClosed_quadExt_fXT : ¬ IsIntegrallyClosed (QuadExt fXT) := by
  have := isDomain_quadExt_fXT
  intro hic
  let K := FractionRing (QuadExt fXT)
  let z : QuadExt fXT := ⟨X 1, 0⟩
  let w : QuadExt fXT := ⟨0, 1⟩
  have hz : z ≠ 0 := fun h => X_ne_zero 1 (congrArg QuadExt.re h)
  let α : K := IsLocalization.mk' K w ⟨z, mem_nonZeroDivisors_of_ne_zero hz⟩
  have hα_sq : α ^ 2 = algebraMap (QuadExt fXT) K ⟨fYT, 0⟩ := by
    have hzK : algebraMap (QuadExt fXT) K z ≠ 0 :=
      fun h => hz (IsFractionRing.injective (QuadExt fXT) K (by simpa using h))
    apply mul_left_cancel₀ (pow_ne_zero 2 hzK)
    have hspec : algebraMap (QuadExt fXT) K z * α = algebraMap (QuadExt fXT) K w :=
      IsLocalization.mk'_spec' K w ⟨z, mem_nonZeroDivisors_of_ne_zero hz⟩
    have hw_sq : w ^ 2 = z ^ 2 * ⟨fYT, 0⟩ := by
      rw [pow_two, pow_two]
      apply QuadExt.ext
      · simp only [w, z, QuadExt.mul_re, QuadExt.mul_im, mul_zero, zero_mul, add_zero, zero_add,
          mul_one]
        dsimp only [fXT, fYT]
        generalize bT = B
        ring
      · simp only [w, z, QuadExt.mul_re, QuadExt.mul_im, mul_zero, zero_mul, add_zero,
          mul_one]
    calc
      algebraMap (QuadExt fXT) K z ^ 2 * α ^ 2 =
          (algebraMap (QuadExt fXT) K z * α) ^ 2 := by ring
      _ = algebraMap (QuadExt fXT) K (w ^ 2) := by rw [hspec, map_pow]
      _ = algebraMap (QuadExt fXT) K (z ^ 2 * ⟨fYT, 0⟩) := by rw [hw_sq]
      _ = algebraMap (QuadExt fXT) K z ^ 2 * algebraMap (QuadExt fXT) K ⟨fYT, 0⟩ := by
        rw [map_mul, map_pow]
  have hα_int : IsIntegral (QuadExt fXT) α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨fYT, 0⟩, ?_, ?_⟩
    · refine (Polynomial.monic_X_pow 2).sub_of_left ?_
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by norm_num)
    · simp [hα_sq]
  obtain ⟨q, hq⟩ := (isIntegrallyClosed_iff K).mp hic hα_int
  have hzw : z * q = w := by
    apply IsFractionRing.injective (QuadExt fXT) K
    rw [map_mul, hq]
    exact IsLocalization.mk'_spec' K w ⟨z, mem_nonZeroDivisors_of_ne_zero hz⟩
  have him : X 1 * q.im = 1 := by
    simpa [z, w] using congrArg QuadExt.im hzw
  have hev := congrArg evalZ0 him
  simp [evalZ0] at hev

lemma not_isIntegrallyClosed_RingX_c0t : ¬ IsIntegrallyClosed (RingX .c0t) := by
  have := isDomain_quadExt_fXT
  intro h
  exact not_isIntegrallyClosed_quadExt_fXT (IsIntegrallyClosed.of_equiv equivXT.toRingEquiv)

/-- Typed quotient constructor for PointX so typeclass synthesis matches maxIdealX_isPrime. -/
def mkX (x : AdmissibleX) : PointX := Quotient.mk setoidX x

/-- Local normality on the T-charts: at a point with z != 0, (RingX c)_m is a localization of RingY c. -/
lemma isIntegrallyClosed_locX_T (c : Chart) (hc : c = .c0t ∨ c = .c1t) (x : AdmissibleX)
    (hx : inChartX c (mkX x)) (hs : x.s ≠ 0) :
    IsIntegrallyClosed (Localization.AtPrime (maxIdealX c (mkX x) hx)) := by
  let pt : PointX := mkX x
  change IsIntegrallyClosed (Localization.AtPrime (maxIdealX c pt hx))
  have hx' : inChartCoords c x.u0 x.u1 x.s x.t := hx
  have := isDomain_RingX c
  have := isDomain_RingY c
  have := isIntegrallyClosed_RingY c
  let L := Localization.AtPrime (maxIdealX c pt hx)
  have hS : (maxIdealX c pt hx).primeCompl ≤ nonZeroDivisors (RingX c) :=
    (maxIdealX c pt hx).primeCompl_le_nonZeroDivisors
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hS
  let zX : RingX c := Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 1)
  let wX : RingX c := Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 2)
  have hzX_mem : zX ∈ (maxIdealX c pt hx).primeCompl := by
    intro hmem
    change evalCoordsX c x hx' zX = 0 at hmem
    dsimp only [zX, evalCoordsX] at hmem
    rw [liftₐ_mk] at hmem
    rcases hc with rfl | rfl <;>
      (simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, chartCoordsF4, invNZ,
        Units.mk0] at hmem;
       exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hx'.1) hs) (inv_ne_zero hx'.2) hmem)
  let zL_unit : Lˣ := (IsLocalization.map_units L ⟨zX, hzX_mem⟩).unit
  have hzL_val : (zL_unit : L) = algebraMap (RingX c) L zX := IsUnit.unit_spec _
  let yL : L := algebraMap (RingX c) L wX * (zL_unit⁻¹ : Lˣ)
  have hzw : (zL_unit : L) * yL = algebraMap (RingX c) L wX := by
    dsimp only [yL]
    rw [mul_comm (algebraMap (RingX c) L wX), ← mul_assoc, Units.mul_inv, one_mul]
  have hyL_sq : yL ^ 2 = algebraMap (RingX c) L
      (Ideal.Quotient.mk _ (X 1 * (1 - X 1 ^ 3 * (1 + X 0 ^ 12)))) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 zL_unit.ne_zero)
    have hsq : wX ^ 2 = zX ^ 2 * Ideal.Quotient.mk _ (X 1 * (1 - X 1 ^ 3 * (1 + X 0 ^ 12))) := by
      rw [← sub_eq_zero]
      change Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨1, ?_⟩
      rcases hc with rfl | rfl <;> simp [eqX] <;> ring
    calc
      (zL_unit : L) ^ 2 * yL ^ 2 = ((zL_unit : L) * yL) ^ 2 := by ring
      _ = algebraMap (RingX c) L (wX ^ 2) := by rw [hzw, map_pow]
      _ = algebraMap (RingX c) L zX ^ 2 *
          algebraMap (RingX c) L (Ideal.Quotient.mk _ (X 1 * (1 - X 1 ^ 3 * (1 + X 0 ^ 12)))) := by
        rw [hsq, map_mul, map_pow]
      _ = (zL_unit : L) ^ 2 * _ := by rw [hzL_val]
  have hψ_ker : ∀ p ∈ Ideal.span ({eqY c} : Set P3),
      aeval ![algebraMap (RingX c) L (Ideal.Quotient.mk _ (X 0)),
              algebraMap (RingX c) L zX, yL] p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul]
    suffices h0 : aeval ![algebraMap (RingX c) L (Ideal.Quotient.mk _ (X 0)),
        algebraMap (RingX c) L zX, yL] (eqY c) = 0 by rw [h0, zero_mul]
    rcases hc with rfl | rfl <;>
      (simp only [eqY, map_sub, map_pow, map_mul, map_add, map_one, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hyL_sq, zX];
       ring)
  let ψ : RingY c →ₐ[ℂ] L :=
    Ideal.Quotient.liftₐ (Ideal.span ({eqY c} : Set P3))
      (aeval ![algebraMap (RingX c) L (Ideal.Quotient.mk _ (X 0)),
               algebraMap (RingX c) L zX, yL])
      hψ_ker
  have hψ_mk : ∀ p : P3, ψ (Ideal.Quotient.mk (Ideal.span ({eqY c} : Set P3)) p) =
      aeval ![algebraMap (RingX c) L (Ideal.Quotient.mk _ (X 0)),
              algebraMap (RingX c) L zX, yL] p := fun _ => rfl
  have hψ_comp : ∀ a : RingX c, ψ (normPullback c a) = algebraMap (RingX c) L a := by
    intro a
    refine Quotient.inductionOn' a fun p => ?_
    have h1 : (ψ.comp (normPullback c)).comp (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX c} : Set P3))) =
        (IsScalarTower.toAlgHom ℂ (RingX c) L).comp
          (Ideal.Quotient.mkₐ ℂ (Ideal.span ({eqX c} : Set P3))) := by
      ext i; fin_cases i
      · change ψ (normPullback c (Ideal.Quotient.mk _ (X 0))) =
            algebraMap (RingX c) L (Ideal.Quotient.mk _ (X 0))
        rcases hc with rfl | rfl
        · dsimp only [normPullback]; rw [normPullbackT_mk_X0, hψ_mk]; simp
        · change ψ (normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 0))) = _
          rw [normPullbackT_mk_X0]
          change ψ (Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 0)) = _
          rw [hψ_mk]; simp
      · change ψ (normPullback c (Ideal.Quotient.mk _ (X 1))) =
            algebraMap (RingX c) L (Ideal.Quotient.mk _ (X 1))
        rcases hc with rfl | rfl
        · dsimp only [normPullback]; rw [normPullbackT_mk_X1, hψ_mk]; simp [zX]
        · change ψ (normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 1))) = _
          rw [normPullbackT_mk_X1]
          change ψ (Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 1)) = _
          rw [hψ_mk]; simp [zX]
      · change ψ (normPullback c (Ideal.Quotient.mk _ (X 2))) =
            algebraMap (RingX c) L (Ideal.Quotient.mk _ (X 2))
        rcases hc with rfl | rfl
        · dsimp only [normPullback]; rw [normPullbackT_mk_X2, hψ_mk]
          simp only [map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
          rw [← hzL_val]; exact hzw
        · change ψ (normPullbackT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 2))) = _
          rw [normPullbackT_mk_X2]
          change ψ (Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 1 * X 2)) = _
          rw [hψ_mk]
          simp only [map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
          rw [← hzL_val]; exact hzw
    exact AlgHom.congr_fun h1 p
  let M : Submonoid (RingY c) :=
    (maxIdealX c pt hx).primeCompl.map (normPullback c).toRingHom.toMonoidHom
  have hM_nz : M ≤ nonZeroDivisors (RingY c) := by
    refine le_nonZeroDivisors_of_noZeroDivisors ?_
    rintro ⟨u, hu, hu0⟩
    have hu' : u = 0 := (normPullback_props c).1 (by simpa using hu0)
    exact hu (hu' ▸ Ideal.zero_mem _)
  let : Algebra (RingY c) L := ψ.toRingHom.toAlgebra
  have : IsLocalization M L := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, u, hu, rfl⟩
      change IsUnit (ψ (normPullback c u))
      rw [hψ_comp]
      exact IsLocalization.map_units L ⟨u, hu⟩
    · intro l
      obtain ⟨⟨a, ⟨u, hu⟩⟩, hl⟩ := IsLocalization.surj (maxIdealX c pt hx).primeCompl l
      refine ⟨⟨normPullback c a, ⟨normPullback c u, ⟨u, hu, rfl⟩⟩⟩, ?_⟩
      change l * ψ (normPullback c u) = ψ (normPullback c a)
      rw [hψ_comp, hψ_comp]
      exact hl
    · intro r₁ r₂ h
      obtain ⟨a, b, hb0, hab⟩ := (normPullback_props c).2.2 (r₁ - r₂)
      have hψ0 : ψ (r₁ - r₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
      have ha0 : algebraMap (RingX c) L a = 0 := by
        rw [← hψ_comp a, ← hab, map_mul, hψ0, mul_zero]
      have ha_eq : a = 0 :=
        IsLocalization.injective L hS (by simpa using ha0)
      have hbr : normPullback c b * (r₁ - r₂) = 0 := by rw [hab, ha_eq, map_zero]
      have hbY : normPullback c b ≠ 0 := fun h0 => hb0 ((normPullback_props c).1 (by simpa using h0))
      have hr_eq : r₁ = r₂ := sub_eq_zero.mp ((mul_eq_zero.mp hbr).resolve_left hbY)
      exact ⟨1, by simp [hr_eq]⟩
  exact isIntegrallyClosed_of_isLocalization L M hM_nz

lemma isIntegrallyClosed_locX_of_s_ne_zero (c : Chart) (x : AdmissibleX)
    (hx : inChartX c (mkX x)) (hs : x.s ≠ 0) :
    IsIntegrallyClosed (Localization.AtPrime (maxIdealX c (mkX x) hx)) := by
  let pt : PointX := mkX x
  cases c with
  | c0s =>
    have : IsDomain (RingX .c0s) := isDomain_RingX .c0s
    have : IsIntegrallyClosed (RingX .c0s) := isIntegrallyClosed_RingY .c0s
    exact isIntegrallyClosed_of_isLocalization
      (Localization.AtPrime (maxIdealX .c0s pt hx))
      (maxIdealX .c0s pt hx).primeCompl
      (maxIdealX .c0s pt hx).primeCompl_le_nonZeroDivisors
  | c1s =>
    have : IsDomain (RingX .c1s) := isDomain_RingX .c1s
    have : IsIntegrallyClosed (RingX .c1s) := isIntegrallyClosed_RingY .c1s
    exact isIntegrallyClosed_of_isLocalization
      (Localization.AtPrime (maxIdealX .c1s pt hx))
      (maxIdealX .c1s pt hx).primeCompl
      (maxIdealX .c1s pt hx).primeCompl_le_nonZeroDivisors
  | c0t => exact isIntegrallyClosed_locX_T .c0t (Or.inl rfl) x hx hs
  | c1t => exact isIntegrallyClosed_locX_T .c1t (Or.inr rfl) x hx hs

/-- Non-normality of any localization at a point of S_X = V(s, w). -/
lemma not_isIntegrallyClosed_of_isLocalization_X (c : Chart) (hc : c = .c0t ∨ c = .c1t)
    (x : AdmissibleX) (hx : inChartX c (mkX x)) (hs : x.s = 0) (hw : x.w = 0)
    (L : Type*) [CommRing L] [Algebra (RingX c) L]
    [IsLocalization (maxIdealX c (mkX x) hx).primeCompl L] :
    ¬ IsIntegrallyClosed L := by
  let pt : PointX := mkX x
  have hx' : inChartCoords c x.u0 x.u1 x.s x.t := hx
  have := isDomain_RingX c
  have hS : (maxIdealX c pt hx).primeCompl ≤ nonZeroDivisors (RingX c) :=
    (maxIdealX c pt hx).primeCompl_le_nonZeroDivisors
  have : IsDomain L := IsLocalization.isDomain_of_le_nonZeroDivisors L hS
  intro hic
  let zX : RingX c := Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 1)
  let wX : RingX c := Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 2)
  have hzX0 : zX ≠ 0 := by
    intro h0
    rcases hc with rfl | rfl <;>
      · have h1 := congrArg (fun r : RingX .c0t => (equivXT r).re) h0
        change (equivXT (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 1))).re = 0 at h1
        rw [equivXT_mk_X1] at h1
        exact X_ne_zero 1 h1
  have hzL0 : algebraMap (RingX c) L zX ≠ 0 :=
    fun h0 => hzX0 (IsLocalization.injective L hS (by simpa using h0))
  let α : FractionRing L := IsLocalization.mk' (FractionRing L) (algebraMap (RingX c) L wX)
    ⟨algebraMap (RingX c) L zX, mem_nonZeroDivisors_of_ne_zero hzL0⟩
  have hα_sq : α ^ 2 = algebraMap L (FractionRing L) (algebraMap (RingX c) L
      (Ideal.Quotient.mk _ (X 1 * (1 - X 1 ^ 3 * (1 + X 0 ^ 12))))) := by
    have hzK0 : algebraMap L (FractionRing L) (algebraMap (RingX c) L zX) ≠ 0 :=
      fun h0 => hzL0 (IsFractionRing.injective L (FractionRing L) (by simpa using h0))
    apply mul_left_cancel₀ (pow_ne_zero 2 hzK0)
    have hspec : algebraMap L (FractionRing L) (algebraMap (RingX c) L zX) * α =
        algebraMap L (FractionRing L) (algebraMap (RingX c) L wX) :=
      IsLocalization.mk'_spec' (FractionRing L) _ ⟨_, mem_nonZeroDivisors_of_ne_zero hzL0⟩
    have hsq : wX ^ 2 = zX ^ 2 * Ideal.Quotient.mk _ (X 1 * (1 - X 1 ^ 3 * (1 + X 0 ^ 12))) := by
      rw [← sub_eq_zero]
      change Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨1, ?_⟩
      rcases hc with rfl | rfl <;> simp [eqX] <;> ring
    calc
      algebraMap L (FractionRing L) (algebraMap (RingX c) L zX) ^ 2 * α ^ 2 =
          (algebraMap L (FractionRing L) (algebraMap (RingX c) L zX) * α) ^ 2 := by ring
      _ = algebraMap L (FractionRing L) (algebraMap (RingX c) L (wX ^ 2)) := by rw [hspec, map_pow, map_pow]
      _ = algebraMap L (FractionRing L) (algebraMap (RingX c) L zX) ^ 2 * _ := by
        rw [hsq, map_mul, map_pow, map_mul, map_pow]
  have hα_int : IsIntegral L α := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (algebraMap (RingX c) L
      (Ideal.Quotient.mk _ (X 1 * (1 - X 1 ^ 3 * (1 + X 0 ^ 12))))), ?_, ?_⟩
    · refine (Polynomial.monic_X_pow 2).sub_of_left ?_
      exact lt_of_le_of_lt Polynomial.degree_C_le (by simp)
    · simp [hα_sq]
  obtain ⟨l, hl⟩ := (isIntegrallyClosed_iff (FractionRing L)).mp hic hα_int
  obtain ⟨⟨v, ⟨u, hu⟩⟩, hlu⟩ := IsLocalization.surj (maxIdealX c pt hx).primeCompl l
  have hzw : u * wX = zX * v := by
    apply IsLocalization.injective L hS
    apply IsFractionRing.injective L (FractionRing L)
    have hspec : algebraMap L (FractionRing L) (algebraMap (RingX c) L zX) * α =
        algebraMap L (FractionRing L) (algebraMap (RingX c) L wX) :=
      IsLocalization.mk'_spec' (FractionRing L) _ ⟨_, mem_nonZeroDivisors_of_ne_zero hzL0⟩
    have hluK := congrArg (algebraMap L (FractionRing L)) hlu
    simp only [map_mul, hl] at hluK
    calc
      algebraMap L (FractionRing L) (algebraMap (RingX c) L (u * wX)) =
          algebraMap L (FractionRing L) (algebraMap (RingX c) L u) *
            (algebraMap L (FractionRing L) (algebraMap (RingX c) L zX) * α) := by rw [map_mul, map_mul, hspec]
      _ = algebraMap L (FractionRing L) (algebraMap (RingX c) L zX) *
            (α * algebraMap L (FractionRing L) (algebraMap (RingX c) L u)) := by ring
      _ = algebraMap L (FractionRing L) (algebraMap (RingX c) L (zX * v)) := by rw [hluK, map_mul, map_mul]
  -- Extract contradiction in QuadExt fXT
  have hu_mem : u ∈ maxIdealX c pt hx := by
    rcases hc with rfl | rfl <;>
      · let u0 : RingX .c0t := u
        let v0 : RingX .c0t := v
        let qu := equivXT u0
        let qv := equivXT v0
        have hzw0 : u0 * Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 2) =
            Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 1) * v0 := hzw
        have hq := congrArg (fun r => (equivXT r).im) hzw0
        simp only [map_mul, equivXT_mk_X1, equivXT_mk_X2, QuadExt.mul_im] at hq
        have hqu_re : qu.re = X 1 * qv.im := by
          have : qu.re * 1 + qu.im * 0 = X 1 * qv.im + 0 * qv.re := hq
          simpa using this
        have hu_eq : u0 = Ideal.Quotient.mk _ (liftP2 qu.re + liftP2 qu.im * X 2) := by
          rw [← equivXT_symm_apply qu, AlgEquiv.symm_apply_apply]
        change evalCoordsX _ x hx' u = 0
        have hu_eq' : u = Ideal.Quotient.mk _ (liftP2 qu.re + liftP2 qu.im * X 2) := hu_eq
        rw [hu_eq', evalCoordsX_quad, hqu_re]
        simp [chartCoordsF4, chartCoordW, hs, hw]
  exact hu hu_mem

lemma not_isIntegrallyClosed_locX_of_s_zero (c : Chart) (hc : c = .c0t ∨ c = .c1t)
    (x : AdmissibleX) (hx : inChartX c (mkX x)) (hs : x.s = 0) (hw : x.w = 0) :
    ¬ IsIntegrallyClosed (Localization.AtPrime (maxIdealX c (mkX x) hx)) :=
  not_isIntegrallyClosed_of_isLocalization_X c hc x hx hs hw _

lemma nonNormalLocusX_eq_singularCurveX : nonNormalLocusX = singularCurveX := by
  ext pt
  refine Quotient.inductionOn pt fun x => ?_
  simp only [nonNormalLocusX, IsNormalPointX, singularCurveX]
  constructor
  · intro hnn
    by_contra hns
    have hs0 : x.s ≠ 0 := by
      intro hs
      have hw0 : x.w = 0 := by
        have h := x.heq
        rw [hs] at h
        simpa using h
      exact hns ⟨hs, hw0⟩
    exact hnn fun c hc => isIntegrallyClosed_locX_of_s_ne_zero c x hc hs0
  · rintro ⟨hs, hw⟩ hnorm
    have ht : x.t ≠ 0 := x.hst.resolve_left (not_not.mpr hs)
    rcases x.hu with hu0 | hu1
    · exact not_isIntegrallyClosed_locX_of_s_zero .c0t (Or.inl rfl) x ⟨hu0, ht⟩ hs hw
        (hnorm .c0t ⟨hu0, ht⟩)
    · exact not_isIntegrallyClosed_locX_of_s_zero .c1t (Or.inr rfl) x ⟨hu1, ht⟩ hs hw
        (hnorm .c1t ⟨hu1, ht⟩)

/-- Explicit point [1 : 0 : 0 : 1 : 0] in S_X (and R_Y). -/
def basePointX : AdmissibleX where
  u0 := 1; u1 := 0; s := 0; t := 1; w := 0
  hu := Or.inl one_ne_zero
  hst := Or.inr one_ne_zero
  heq := by norm_num

def basePointY : AdmissibleY where
  u0 := 1; u1 := 0; s := 0; t := 1; y := 0
  hu := Or.inl one_ne_zero
  hst := Or.inr one_ne_zero
  heq := by norm_num

lemma nonNormalLocusX_nonempty : nonNormalLocusX.Nonempty := by
  rw [nonNormalLocusX_eq_singularCurveX]
  exact ⟨Quotient.mk setoidX basePointX, ⟨rfl, rfl⟩⟩

lemma ramificationCurveY_nonempty : ramificationCurveY.Nonempty :=
  ⟨Quotient.mk setoidY basePointY, ⟨rfl, rfl⟩⟩

/-! ## Part 4: Conductor ideal and relative Kaehler differentials -/

lemma conductorIdeal_c0t :
    conductorIdeal .c0t = Ideal.span ({condGen .c0t} : Set (RingY .c0t)) := by
  ext r
  simp only [conductorIdeal, Submodule.mem_mk, Ideal.mem_span_singleton]
  let q := equivYT r
  constructor
  · intro hr
    have h1 := hr 1
    rcases h1 with ⟨x1, hx1⟩
    have him : X 1 ∣ q.im := by
      have hq := congrArg (fun z => (equivYT z).im) hx1
      dsimp only [normPullback] at hq
      rw [equivYT_normPullbackT, mul_one] at hq
      exact ⟨(equivXT x1).im, hq.symm⟩
    have hy := hr (Ideal.Quotient.mk _ (X 2))
    rcases hy with ⟨x2, hx2⟩
    have hre : X 1 ∣ q.re := by
      have hq := congrArg (fun z => (equivYT z).im) hx2
      dsimp only [normPullback] at hq
      rw [equivYT_normPullbackT, map_mul, equivYT_mk_X2] at hq
      simp only [quadNormMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadExt.mul_im, mul_one, mul_zero, add_zero] at hq
      exact ⟨(equivXT x2).im, hq.symm⟩
    rcases hre with ⟨p', hp'⟩
    rcases him with ⟨q', hq'⟩
    refine ⟨equivYT.symm ⟨p', q'⟩, ?_⟩
    apply equivYT.injective
    rw [map_mul, AlgEquiv.apply_symm_apply]
    change q = equivYT (Ideal.Quotient.mk _ (X 1)) * ⟨p', q'⟩
    rw [equivYT_mk_X1]
    apply QuadExt.ext <;> simp [hp', hq']
  · rintro ⟨s, rfl⟩ a
    let qa := equivYT (s * a)
    refine ⟨equivXT.symm ⟨X 1 * qa.re, qa.im⟩, ?_⟩
    apply equivYT.injective
    dsimp only [normPullback]
    rw [equivYT_normPullbackT, AlgEquiv.apply_symm_apply, mul_assoc, map_mul]
    change quadNormMap ⟨X 1 * qa.re, qa.im⟩ = equivYT (Ideal.Quotient.mk _ (X 1)) * qa
    rw [equivYT_mk_X1]
    apply QuadExt.ext
    · simp only [quadNormMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadExt.mul_re]; ring
    · simp only [quadNormMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        QuadExt.mul_im]; ring

lemma conductorIdeal_eq (c : Chart) :
    conductorIdeal c = Ideal.span ({condGen c} : Set (RingY c)) := by
  cases c with
  | c0s | c1s =>
    ext r
    simp only [conductorIdeal, Submodule.mem_mk, condGen, Ideal.span_singleton_one,
      Submodule.mem_top, iff_true]
    intro a
    exact ⟨r * a, rfl⟩
  | c0t => exact conductorIdeal_c0t
  | c1t => exact conductorIdeal_c0t

/-- Abstract Kaehler annihilator computation for a quadratic subextension S / R avoiding
quotient-algebra typeclass loops. -/
lemma kaehlerAnnihilator_eq_of_alg {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    (zY yY half : S) (zX wX fX : R)
    (hz_eq : zY = algebraMap R S zX)
    (hzy : zY * yY = algebraMap R S wX)
    (hy2 : yY * yY = algebraMap R S fX)
    (hhalf : half * (2 : S) = 1)
    (hgen : ∀ r : S, ∃ a b : R, r = algebraMap R S a + algebraMap R S b * yY)
    (δ : Derivation R S M)
    (hδ : ∀ r : S, r • δ yY = 0 → r ∈ Ideal.span ({zY, yY} : Set S)) :
    Module.annihilator S (KaehlerDifferential R S) = Ideal.span ({zY, yY} : Set S) := by
  let D := KaehlerDifferential.D R S
  have hD_gen : ∀ r : S, ∃ c : S, D r = c • D yY := by
    intro r
    rcases hgen r with ⟨a, b, rfl⟩
    refine ⟨algebraMap R S b, ?_⟩
    rw [map_add, Derivation.map_algebraMap, zero_add, Derivation.leibniz,
      Derivation.map_algebraMap, smul_zero, add_zero]
  have hz_ann_Dy : zY • D yY = 0 := by
    have h0 : D (zY * yY) = 0 := by rw [hzy, Derivation.map_algebraMap]
    rw [Derivation.leibniz, hz_eq, Derivation.map_algebraMap, smul_zero, add_zero] at h0
    simpa [hz_eq] using h0
  have hy_ann_Dy : yY • D yY = 0 := by
    have h0 : D (yY * yY) = 0 := by rw [hy2, Derivation.map_algebraMap]
    rw [Derivation.leibniz] at h0
    have h2 : (2 : S) • (yY • D yY) = 0 := by
      rw [two_smul, ← h0]
    have h1 : half • ((2 : S) • (yY • D yY)) = 0 := by rw [h2, smul_zero]
    rw [smul_smul, hhalf, one_smul] at h1
    exact h1
  apply le_antisymm
  · intro r hr
    have hkill := (Module.mem_annihilator.mp hr) (D yY)
    have hlift := congrArg δ.liftKaehlerDifferential hkill
    rw [map_zero, LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D] at hlift
    exact hδ r hlift
  · rw [Ideal.span_le]
    intro g hg
    change g ∈ Module.annihilator S (KaehlerDifferential R S)
    rw [Module.mem_annihilator]
    intro ω
    have hspan : ω ∈ Submodule.span S (Set.range D) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction (p := fun v _ => g • v = 0) ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨r, rfl⟩
      rcases hD_gen r with ⟨c, hc⟩
      rw [hc, smul_comm]
      rcases hg with rfl | rfl
      · rw [hz_ann_Dy, smul_zero]
      · rw [hy_ann_Dy, smul_zero]
    · simp
    · intro u v _ _ hu hv; rw [smul_add, hu, hv, add_zero]
    · intro a u _ hu; rw [smul_comm, hu, smul_zero]

/-- Relative Kaehler differentials annihilator on charts c0t and c1t equals (z, y). -/
lemma kaehlerAnnihilator_T :
    kaehlerAnnihilator .c0t =
      Ideal.span ({Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 1),
                   Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 2)} : Set (RingY .c0t)) := by
  let : Algebra (RingX .c0t) (RingY .c0t) := (normPullback .c0t).toRingHom.toAlgebra
  let zY : RingY .c0t := Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 1)
  let yY : RingY .c0t := Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (X 2)
  let half : RingY .c0t := algebraMap ℂ (RingY .c0t) (2⁻¹ : ℂ)
  let φ : RingY .c0t →+* Polynomial ℂ :=
    { toFun := fun a => evalZ0 (equivYT a).re
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [map_mul, QuadExt.mul_re, map_add]
        have hf0 : evalZ0 fYT = 0 := by simp [fYT, evalZ0]
        rw [hf0, zero_mul, zero_mul, add_zero]
      map_zero' := by simp
      map_add' := fun a b => by simp }
  let : Module (RingY .c0t) (Polynomial ℂ) := Module.compHom (Polynomial ℂ) φ
  let : Module (RingX .c0t) (Polynomial ℂ) :=
    Module.compHom (Polynomial ℂ) (φ.comp (normPullback .c0t).toRingHom)
  have : IsScalarTower (RingX .c0t) (RingY .c0t) (Polynomial ℂ) :=
    ⟨fun a b m => by
      show φ (normPullback .c0t a * b) * m = φ (normPullback .c0t a) * (φ b * m)
      rw [map_mul, mul_assoc]⟩
  let δ : Derivation (RingX .c0t) (RingY .c0t) (Polynomial ℂ) :=
    { toFun := fun a => evalZ0 (equivYT a).im
      map_add' := fun a b => by simp
      map_smul' := fun a b => by
        show evalZ0 (equivYT (normPullback .c0t a * b)).im =
          evalZ0 (equivYT (normPullback .c0t a)).re * evalZ0 (equivYT b).im
        rw [map_mul]
        change evalZ0 (equivYT (normPullbackT a) * equivYT b).im =
          evalZ0 (equivYT (normPullbackT a)).re * evalZ0 (equivYT b).im
        rw [equivYT_normPullbackT]
        simp only [quadNormMap, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          QuadExt.mul_im, map_add, map_mul]
        have hX1 : evalZ0 (X 1) = 0 := by simp [evalZ0]
        rw [hX1, zero_mul, zero_mul, add_zero]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        show evalZ0 (equivYT (a * b)).im =
          evalZ0 (equivYT a).re * evalZ0 (equivYT b).im +
          evalZ0 (equivYT b).re * evalZ0 (equivYT a).im
        simp only [map_mul, QuadExt.mul_im, map_add]
        ring }
  refine kaehlerAnnihilator_eq_of_alg zY yY half
    (equivXT.symm ⟨X 1, 0⟩) (Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (X 2))
    (equivXT.symm ⟨fYT, 0⟩) ?_ ?_ ?_ ?_ ?_ δ ?_
  · apply equivYT.injective
    change equivYT (Ideal.Quotient.mk _ (X 1)) = equivYT (normPullbackT (equivXT.symm ⟨X 1, 0⟩))
    rw [equivYT_mk_X1, equivYT_normPullbackT, AlgEquiv.apply_symm_apply]
    apply QuadExt.ext <;> simp [quadNormMap]
  · apply equivYT.injective
    rw [map_mul, equivYT_mk_X1, equivYT_mk_X2]
    change ⟨X 1, 0⟩ * ⟨0, 1⟩ = equivYT (normPullbackT (Ideal.Quotient.mk _ (X 2)))
    rw [equivYT_normPullbackT, equivXT_mk_X2]
    apply QuadExt.ext <;> simp [quadNormMap]
  · apply equivYT.injective
    rw [map_mul, equivYT_mk_X2]
    change ⟨0, 1⟩ * ⟨0, 1⟩ = equivYT (normPullbackT (equivXT.symm ⟨fYT, 0⟩))
    rw [equivYT_normPullbackT, AlgEquiv.apply_symm_apply]
    apply QuadExt.ext <;> simp [quadNormMap]
  · dsimp only [half]
    rw [← map_ofNat (algebraMap ℂ (RingY .c0t)) 2, ← map_mul]
    norm_num
  · intro r
    refine ⟨equivXT.symm ⟨(equivYT r).re, 0⟩, equivXT.symm ⟨(equivYT r).im, 0⟩, ?_⟩
    apply equivYT.injective
    rw [map_add, map_mul, equivYT_mk_X2]
    change equivYT r = equivYT (normPullbackT (equivXT.symm ⟨(equivYT r).re, 0⟩)) +
      equivYT (normPullbackT (equivXT.symm ⟨(equivYT r).im, 0⟩)) * ⟨0, 1⟩
    rw [equivYT_normPullbackT, equivYT_normPullbackT, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
    apply QuadExt.ext <;> simp [quadNormMap]
  · intro r hkill
    have hδy : δ yY = 1 := by simp [δ, yY, equivYT_mk_X2]
    have hre0 : evalZ0 (equivYT r).re = 0 := by
      change φ r * δ yY = 0 at hkill
      simpa [φ, hδy] using hkill
    rcases (X1_dvd_iff_evalZ0 (equivYT r).re).mpr hre0 with ⟨p', hp'⟩
    have hr_decomp : r = zY * equivYT.symm ⟨p', 0⟩ + yY * equivYT.symm ⟨(equivYT r).im, 0⟩ := by
      apply equivYT.injective
      rw [map_add, map_mul, map_mul, equivYT_mk_X1, equivYT_mk_X2,
        AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
      apply QuadExt.ext <;> simp [hp']
    rw [hr_decomp]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [zY])))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [yY])))

lemma kaehlerAnnihilator_S (c : Chart) (hc : c = .c0s ∨ c = .c1s) :
    kaehlerAnnihilator c = ⊤ := by
  rcases hc with rfl | rfl
  · let : Algebra (RingX .c0s) (RingY .c0s) := (normPullback .c0s).toRingHom.toAlgebra
    have : Subsingleton (KaehlerDifferential (RingX .c0s) (RingY .c0s)) :=
      KaehlerDifferential.subsingleton_of_surjective (RingX .c0s) (RingY .c0s) Function.surjective_id
    dsimp only [kaehlerAnnihilator]
    rw [Ideal.eq_top_iff_one, Module.mem_annihilator]
    intro ω
    exact Subsingleton.elim _ _
  · let : Algebra (RingX .c1s) (RingY .c1s) := (normPullback .c1s).toRingHom.toAlgebra
    have : Subsingleton (KaehlerDifferential (RingX .c1s) (RingY .c1s)) :=
      KaehlerDifferential.subsingleton_of_surjective (RingX .c1s) (RingY .c1s) Function.surjective_id
    dsimp only [kaehlerAnnihilator]
    rw [Ideal.eq_top_iff_one, Module.mem_annihilator]
    intro ω
    exact Subsingleton.elim _ _

lemma conductorLocusY_eq : conductorLocusY = ramificationCurveY := by
  ext q
  refine Quotient.inductionOn q fun y => ?_
  simp only [conductorLocusY, ramificationCurveY]
  constructor
  · intro h
    by_contra hns
    have hs : y.s ≠ 0 := by
      intro hs0
      have hy0 : y.y = 0 := by
        have h1 := y.heq; rw [hs0] at h1; simpa using h1
      exact hns ⟨hs0, hy0⟩
    rcases y.hu with hu0 | hu1
    · have hle := h .c0s ⟨hu0, hs⟩
      rw [conductorIdeal_eq, condGen, Ideal.span_singleton_one] at hle
      have h1 : (1 : RingY .c0s) ∈ maxIdealY .c0s (Quotient.mk setoidY y) ⟨hu0, hs⟩ := hle trivial
      change evalCoordsY .c0s y ⟨hu0, hs⟩ 1 = 0 at h1
      simp at h1
    · have hle := h .c1s ⟨hu1, hs⟩
      rw [conductorIdeal_eq, condGen, Ideal.span_singleton_one] at hle
      have h1 : (1 : RingY .c1s) ∈ maxIdealY .c1s (Quotient.mk setoidY y) ⟨hu1, hs⟩ := hle trivial
      change evalCoordsY .c1s y ⟨hu1, hs⟩ 1 = 0 at h1
      simp at h1
  · rintro ⟨hs, _⟩ c hc
    rw [conductorIdeal_eq, Ideal.span_singleton_le_iff_mem]
    have hc' : inChartCoords c y.u0 y.u1 y.s y.t := hc
    cases c with
    | c0t =>
      change evalCoordsY .c0t y hc' (condGen .c0t) = 0
      dsimp only [condGen, evalCoordsY]; rw [liftₐ_mk]
      simp [chartCoordsF4, hs]
    | c1t =>
      change evalCoordsY .c1t y hc' (condGen .c1t) = 0
      dsimp only [condGen, evalCoordsY]; rw [liftₐ_mk]
      simp [chartCoordsF4, hs]
    | c0s => exact absurd hs hc'.2
    | c1s => exact absurd hs hc'.2

lemma kaehlerRamificationLocusY_eq : kaehlerRamificationLocusY = ramificationCurveY := by
  ext q
  refine Quotient.inductionOn q fun y => ?_
  simp only [kaehlerRamificationLocusY, ramificationCurveY]
  constructor
  · intro h
    by_contra hns
    have hs : y.s ≠ 0 := by
      intro hs0
      have hy0 : y.y = 0 := by
        have h1 := y.heq; rw [hs0] at h1; simpa using h1
      exact hns ⟨hs0, hy0⟩
    rcases y.hu with hu0 | hu1
    · have hle := h .c0s ⟨hu0, hs⟩
      rw [kaehlerAnnihilator_S .c0s (Or.inl rfl)] at hle
      have h1 : (1 : RingY .c0s) ∈ maxIdealY .c0s (Quotient.mk setoidY y) ⟨hu0, hs⟩ := hle trivial
      change evalCoordsY .c0s y ⟨hu0, hs⟩ 1 = 0 at h1
      simp at h1
    · have hle := h .c1s ⟨hu1, hs⟩
      rw [kaehlerAnnihilator_S .c1s (Or.inr rfl)] at hle
      have h1 : (1 : RingY .c1s) ∈ maxIdealY .c1s (Quotient.mk setoidY y) ⟨hu1, hs⟩ := hle trivial
      change evalCoordsY .c1s y ⟨hu1, hs⟩ 1 = 0 at h1
      simp at h1
  · rintro ⟨hs, hy⟩ c hc
    have hc' : inChartCoords c y.u0 y.u1 y.s y.t := hc
    cases c with
    | c0t =>
      rw [kaehlerAnnihilator_T, Ideal.span_le]
      rintro r (rfl | rfl)
      · change evalCoordsY .c0t y hc' (Ideal.Quotient.mk _ (X 1)) = 0
        dsimp only [evalCoordsY]; rw [liftₐ_mk]; simp [chartCoordsF4, hs]
      · change evalCoordsY .c0t y hc' (Ideal.Quotient.mk _ (X 2)) = 0
        dsimp only [evalCoordsY]; rw [liftₐ_mk]; simp [chartCoordY, hy]
    | c1t =>
      have hk : kaehlerAnnihilator .c1t =
          Ideal.span ({Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 1),
                       Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (X 2)} : Set (RingY .c1t)) :=
        kaehlerAnnihilator_T
      rw [hk, Ideal.span_le]
      rintro r (rfl | rfl)
      · change evalCoordsY .c1t y hc' (Ideal.Quotient.mk _ (X 1)) = 0
        dsimp only [evalCoordsY]; rw [liftₐ_mk]; simp [chartCoordsF4, hs]
      · change evalCoordsY .c1t y hc' (Ideal.Quotient.mk _ (X 2)) = 0
        dsimp only [evalCoordsY]; rw [liftₐ_mk]; simp [chartCoordY, hy]
    | c0s => exact absurd hs hc'.2
    | c1s => exact absurd hs hc'.2

lemma normMap_preimage_nonNormalLocusX : normMap ⁻¹' nonNormalLocusX = ramificationCurveY := by
  rw [nonNormalLocusX_eq_singularCurveX]
  ext q
  refine Quotient.inductionOn q fun y => ?_
  change ((normCoords y).s = 0 ∧ (normCoords y).w = 0) ↔ (y.s = 0 ∧ y.y = 0)
  simp only [normCoords]
  constructor
  · rintro ⟨hs, _⟩
    refine ⟨hs, ?_⟩
    have h := y.heq
    rw [hs] at h
    simpa using h
  · rintro ⟨hs, _⟩
    exact ⟨hs, by simp [hs]⟩

/-! ## Part 5: Jacobian determinants and canonical / dualizing cocycles -/

/-- Standard basis of C x C indexed by Fin 2. -/
noncomputable def prodBasisC : Module.Basis (Fin 2) ℂ (ℂ × ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun p => ![p.1, p.2]
      invFun := fun v => (v 0, v 1)
      left_inv := fun _ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl }

lemma det_linearMap_prod (L : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix prodBasisC L, Matrix.det_fin_two]
  have hb0 : prodBasisC 0 = (1, 0) := by
    apply prodBasisC.repr.injective
    ext i; fin_cases i <;> (simp [prodBasisC]; rfl)
  have hb1 : prodBasisC 1 = (0, 1) := by
    apply prodBasisC.repr.injective
    ext i; fin_cases i <;> (simp [prodBasisC]; rfl)
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hb0, hb1]
  rfl

lemma hasFDerivAt_comp_zpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] ℂ) {f : E → ℂ} {p : E} (hf : HasFDerivAt f L p) (n : ℤ) (hfp : f p ≠ 0) :
    HasFDerivAt (fun q => (f q) ^ n) (((n : ℂ) * (f p) ^ (n - 1)) • L) p := by
  have h1 : HasFDerivAt (fun q => (f q) ^ n)
      ((ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * (f p) ^ (n - 1))).comp L) p :=
    (hasDerivAt_zpow n (f p) (Or.inl hfp)).hasFDerivAt.comp p hf
  have h2 : (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * (f p) ^ (n - 1))).comp L =
      ((n : ℂ) * (f p) ^ (n - 1)) • L := by
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul, mul_comm]
  rwa [h2] at h1

lemma hasFDerivAt_comp_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℂ] ℂ) {f : E → ℂ} {p : E} (hf : HasFDerivAt f L p) (n : ℕ) :
    HasFDerivAt (fun q => (f q) ^ n) (((n : ℂ) * (f p) ^ (n - 1)) • L) p := by
  have h1 : HasFDerivAt (fun q => (f q) ^ n)
      ((ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * (f p) ^ (n - 1))).comp L) p :=
    (hasDerivAt_pow n (f p)).hasFDerivAt.comp p hf
  have h2 : (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * (f p) ^ (n - 1))).comp L =
      ((n : ℂ) * (f p) ^ (n - 1)) • L := by
    apply ContinuousLinearMap.ext; intro v
    simp [smul_eq_mul, mul_comm]
  rwa [h2] at h1

lemma f4JacDetFrom0t_eval (c : Chart) {x z : ℂ} (hx : x ≠ 0) (hz : z ≠ 0) :
    f4JacDetFrom0t c (x, z) =
      match c with
      | .c0t => 1
      | .c1t => -x ^ 2
      | .c0s => -z ^ (-2 : ℤ)
      | .c1s => x ^ (-6 : ℤ) * z ^ (-2 : ℤ) := by
  cases c with
  | c0t =>
    have hfd : HasFDerivAt (f4ChartMapFrom0t .c0t) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (x, z) :=
      hasFDerivAt_id (x, z)
    rw [f4JacDetFrom0t, hfd.fderiv]
    exact LinearMap.det_id
  | c1t =>
    have hf1 := hasFDerivAt_comp_zpow (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (x, z))) (-1) hx
    have hf2a := hasFDerivAt_comp_pow (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (x, z))) 4
    have hf2 := hf2a.mul (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (x, z)))
    have hfd : HasFDerivAt (f4ChartMapFrom0t .c1t) _ (x, z) := hf1.prodMk hf2
    rw [f4JacDetFrom0t, hfd.fderiv, det_linearMap_prod]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    norm_num
    field_simp [hx]
  | c0s =>
    have hf2 := hasFDerivAt_comp_zpow (ContinuousLinearMap.snd ℂ ℂ ℂ)
      (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (x, z))) (-1) hz
    have hfd : HasFDerivAt (f4ChartMapFrom0t .c0s) _ (x, z) :=
      (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).prodMk hf2
    rw [f4JacDetFrom0t, hfd.fderiv, det_linearMap_prod]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    norm_num
  | c1s =>
    have hf1 := hasFDerivAt_comp_zpow (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (x, z))) (-1) hx
    have hf2a := hasFDerivAt_comp_zpow (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (x, z))) (-4) hx
    have hf2b := hasFDerivAt_comp_zpow (ContinuousLinearMap.snd ℂ ℂ ℂ)
      (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := (x, z))) (-1) hz
    have hf2 := hf2a.mul hf2b
    have hfd : HasFDerivAt (f4ChartMapFrom0t .c1s) _ (x, z) := hf1.prodMk hf2
    rw [f4JacDetFrom0t, hfd.fderiv, det_linearMap_prod]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    norm_num
    field_simp [hx, hz]

lemma canonical_cocycles_X (c : Chart) (x : AdmissibleX)
    (h0 : inChartCoords .c0t x.u0 x.u1 x.s x.t)
    (hc : inChartCoords c x.u0 x.u1 x.s x.t) (hu1 : x.u1 ≠ 0) (hs : x.s ≠ 0) :
    let ab0 := chartCoordsF4 .c0t x.u0 x.u1 x.s x.t h0
    chartSign c * f4JacDetFrom0t c ab0 * lineBundleTriv (-2) (-6) .c0t x.u0 x.u1 x.s x.t =
      lineBundleTriv (-2) (-6) c x.u0 x.u1 x.s x.t ∧
    chartSign c * f4JacDetFrom0t c ab0 * chartCoordW .c0t x h0 *
        lineBundleTriv 1 0 .c0t x.u0 x.u1 x.s x.t =
      chartCoordW c x hc * lineBundleTriv 1 0 c x.u0 x.u1 x.s x.t := by
  have hu0 : x.u0 ≠ 0 := h0.1
  have ht : x.t ≠ 0 := h0.2
  have hx0 : (chartCoordsF4 .c0t x.u0 x.u1 x.s x.t h0).1 ≠ 0 := by
    simp only [chartCoordsF4, invNZ, Units.mk0]; exact mul_ne_zero hu1 (inv_ne_zero hu0)
  have hz0 : (chartCoordsF4 .c0t x.u0 x.u1 x.s x.t h0).2 ≠ 0 := by
    simp only [chartCoordsF4, invNZ, Units.mk0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hu0) hs) (inv_ne_zero ht)
  dsimp only
  rw [f4JacDetFrom0t_eval c hx0 hz0]
  cases c <;>
    (simp only [chartSign, chartCoordsF4, chartCoordW, lineBundleTriv, invNZ, Units.mk0,
      zpow_neg, zpow_one, zpow_zero];
     try norm_num;
     try (constructor <;> (try field_simp [hu0, hu1, hs, ht]; try ring)))

lemma canonical_cocycle_Y (c : Chart) (y : AdmissibleY)
    (h0 : inChartCoords .c0t y.u0 y.u1 y.s y.t)
    (hc : inChartCoords c y.u0 y.u1 y.s y.t) (hu1 : y.u1 ≠ 0) (hs : y.s ≠ 0) :
    chartSign c * f4JacDetFrom0t c (chartCoordsF4 .c0t y.u0 y.u1 y.s y.t h0) *
        chartCoordY .c0t y h0 =
      chartCoordY c y hc := by
  have hu0 : y.u0 ≠ 0 := h0.1
  have ht : y.t ≠ 0 := h0.2
  have hx0 : (chartCoordsF4 .c0t y.u0 y.u1 y.s y.t h0).1 ≠ 0 := by
    simp only [chartCoordsF4, invNZ, Units.mk0]; exact mul_ne_zero hu1 (inv_ne_zero hu0)
  have hz0 : (chartCoordsF4 .c0t y.u0 y.u1 y.s y.t h0).2 ≠ 0 := by
    simp only [chartCoordsF4, invNZ, Units.mk0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hu0) hs) (inv_ne_zero ht)
  rw [f4JacDetFrom0t_eval c hx0 hz0]
  cases c <;>
    (simp only [chartSign, chartCoordsF4, chartCoordY, invNZ, Units.mk0, zpow_neg];
     field_simp [hu0, hu1, hs, ht]; try ring)

lemma conductor_globalSectionY :
    ∃ σC : GlobalSectionY 1 0,
      (∀ c : Chart, σC.sec c = condGen c) ∧
      ∀ (c : Chart) (y : AdmissibleY) (h : inChartCoords c y.u0 y.u1 y.s y.t),
        chartCoordW c (normCoords y) h =
          evalCoordsY c y h (σC.sec c) * chartCoordY c y h := by
  have hval : ∀ (c : Chart) (y : AdmissibleY) (h : inChartCoords c y.u0 y.u1 y.s y.t),
      evalCoordsY c y h (condGen c) * lineBundleTriv 1 0 c y.u0 y.u1 y.s y.t = y.s := by
    intro c y h
    cases c with
    | c0t | c1t =>
      dsimp only [condGen, evalCoordsY]; rw [liftₐ_mk]
      simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, chartCoordsF4,
        lineBundleTriv, invNZ, Units.mk0, zpow_one]
      norm_num
      field_simp [h.1, h.2]
    | c0s | c1s =>
      simp only [condGen, map_one, one_mul, lineBundleTriv, zpow_zero, zpow_one]
  refine ⟨⟨condGen, fun c₁ c₂ y h₁ h₂ => by rw [hval c₁ y h₁, hval c₂ y h₂]⟩,
    fun _ => rfl, fun c y h => chartCoordW_normCoords c y h⟩

/-! ## Part 6: Complete Cox classification of global sections, ampleness, and base loci -/

/-- A multivariate polynomial over C that vanishes at every point of C^n is zero. -/
lemma mvPoly_eq_zero_of_eval_zero : ∀ {n : ℕ} (P : MvPolynomial (Fin n) ℂ),
    (∀ v : Fin n → ℂ, aeval v P = 0) → P = 0
  | 0, P, h => by
    have h0 := h Fin.elim0
    have hP : P = C (aeval Fin.elim0 P) := by
      clear h h0
      induction P using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]
      | mul_X _ i _ => exact Fin.elim0 i
    rw [hP, h0, map_zero]
  | n + 1, P, h => by
    let e := MvPolynomial.finSuccEquiv ℂ n
    suffices he : e P = 0 by exact e.injective (by simpa using he)
    refine Polynomial.ext fun k => ?_
    simp only [Polynomial.coeff_zero]
    apply mvPoly_eq_zero_of_eval_zero (n := n)
    intro v
    let Q : Polynomial ℂ := (e P).map (aeval v).toRingHom
    have hQ0 : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot Q
      have huniv : {c : ℂ | Q.IsRoot c} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot]
        have hcomp : Polynomial.eval c Q = aeval (Fin.cons c v) P := by
          have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := v) (y := c) (f := P)
          simpa [Q, e, MvPolynomial.aeval_def] using h1.symm
        rw [hcomp]
        exact h (Fin.cons c v)
      rw [huniv]
      exact Set.infinite_univ
    have hc := congrArg (fun q => Polynomial.coeff q k) hQ0
    simpa [Q] using hc

/-- Dehomogenization of a Cox polynomial on each of the four affine charts of F_4. -/
noncomputable def dehomogCox (c : Chart) (F : CoxRing) : P2 :=
  match c with
  | .c0t => aeval ![1, X 0, X 1, 1] F
  | .c1t => aeval ![X 0, 1, X 1, 1] F
  | .c0s => aeval ![1, X 0, 1, X 1] F
  | .c1s => aeval ![X 0, 1, 1, X 1] F

lemma inv_pow_eq_zpow_neg (a : ℂ) (n : ℕ) : (a⁻¹) ^ n = a ^ (-(n : ℤ)) := by
  rw [inv_pow, ← zpow_natCast, ← zpow_neg]

lemma eval_dehomogCox_homog {p q : ℤ} {F : CoxRing} (hF : IsCoxHomog p q F)
    (c : Chart) (u0 u1 s t : ℂ) (h : inChartCoords c u0 u1 s t) :
    aeval ![(chartCoordsF4 c u0 u1 s t h).1, (chartCoordsF4 c u0 u1 s t h).2] (dehomogCox c F) *
        lineBundleTriv p q c u0 u1 s t =
      aeval ![u0, u1, s, t] F := by
  have hdehom_sum : dehomogCox c (∑ v ∈ F.support, monomial v (coeff v F)) =
      ∑ v ∈ F.support, dehomogCox c (monomial v (coeff v F)) := by
    cases c <;> simp only [dehomogCox, map_sum]
  rw [MvPolynomial.as_sum F, hdehom_sum, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdeg := hF e he
  simp only [coxMonomialDeg, Prod.mk.injEq] at hdeg
  rcases hdeg with ⟨hp, hq⟩
  have hmon : ∀ (a : Fin 4 → ℂ),
      aeval a (monomial e (coeff e F)) =
      coeff e F * (a 0 ^ e 0 * a 1 ^ e 1 * a 2 ^ e 2 * a 3 ^ e 3) := by
    intro a
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
    simp
  have hcomp : ∀ (v : Fin 4 → P2) (w : Fin 2 → ℂ),
      aeval w (aeval v (monomial e (coeff e F))) =
      aeval (fun i => aeval w (v i)) (monomial e (coeff e F)) := by
    intro v w
    rw [← AlgHom.comp_apply]
    congr 1
    ext i
    simp
  cases c with
  | c0t =>
    simp only [dehomogCox, hcomp, hmon, aeval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, chartCoordsF4, lineBundleTriv, invNZ, Units.mk0]
    have hu0 : u0 ≠ 0 := h.1
    have ht : t ≠ 0 := h.2
    have hpow_u0 : u0 ^ (q - 4 * p) * (u0⁻¹) ^ e 1 * (u0 ^ 4) ^ e 2 = u0 ^ e 0 := by
      have hexp : (q - 4 * p) + (-(e 1 : ℤ)) + 4 * (e 2 : ℤ) = (e 0 : ℤ) := by omega
      calc
        u0 ^ (q - 4 * p) * (u0⁻¹) ^ e 1 * (u0 ^ 4) ^ e 2
            = u0 ^ (q - 4 * p) * u0 ^ (-(e 1 : ℤ)) * u0 ^ (4 * (e 2 : ℤ)) := by
              rw [inv_pow_eq_zpow_neg, ← pow_mul, ← zpow_natCast]; push_cast; rfl
        _ = u0 ^ ((q - 4 * p) + (-(e 1 : ℤ)) + 4 * (e 2 : ℤ)) := by
              rw [← zpow_add₀ hu0, ← zpow_add₀ hu0]
        _ = u0 ^ e 0 := by rw [hexp, zpow_natCast]
    have hpow_t : t ^ p * (t⁻¹) ^ e 2 = t ^ e 3 := by
      have hexp : p + (-(e 2 : ℤ)) = (e 3 : ℤ) := by omega
      calc
        t ^ p * (t⁻¹) ^ e 2 = t ^ p * t ^ (-(e 2 : ℤ)) := by rw [inv_pow_eq_zpow_neg]
        _ = t ^ (p + (-(e 2 : ℤ))) := (zpow_add₀ ht _ _).symm
        _ = t ^ e 3 := by rw [hexp, zpow_natCast]
    calc
      coeff e F * (1 ^ e 0 * (u1 * u0⁻¹) ^ e 1 * (u0 ^ 4 * s * t⁻¹) ^ e 2 * 1 ^ e 3) *
          (u0 ^ (q - 4 * p) * t ^ p)
          = coeff e F * (u0 ^ (q - 4 * p) * (u0⁻¹) ^ e 1 * (u0 ^ 4) ^ e 2) *
            u1 ^ e 1 * s ^ e 2 * (t ^ p * (t⁻¹) ^ e 2) := by ring
      _ = coeff e F * (u0 ^ e 0 * u1 ^ e 1 * s ^ e 2 * t ^ e 3) := by rw [hpow_u0, hpow_t]; ring
  | c1t =>
    simp only [dehomogCox, hcomp, hmon, aeval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, chartCoordsF4, lineBundleTriv, invNZ, Units.mk0]
    have hu1 : u1 ≠ 0 := h.1
    have ht : t ≠ 0 := h.2
    have hpow_u1 : u1 ^ (q - 4 * p) * (u1⁻¹) ^ e 0 * (u1 ^ 4) ^ e 2 = u1 ^ e 1 := by
      have hexp : (q - 4 * p) + (-(e 0 : ℤ)) + 4 * (e 2 : ℤ) = (e 1 : ℤ) := by omega
      calc
        u1 ^ (q - 4 * p) * (u1⁻¹) ^ e 0 * (u1 ^ 4) ^ e 2
            = u1 ^ (q - 4 * p) * u1 ^ (-(e 0 : ℤ)) * u1 ^ (4 * (e 2 : ℤ)) := by
              rw [inv_pow_eq_zpow_neg, ← pow_mul, ← zpow_natCast]; push_cast; rfl
        _ = u1 ^ ((q - 4 * p) + (-(e 0 : ℤ)) + 4 * (e 2 : ℤ)) := by
              rw [← zpow_add₀ hu1, ← zpow_add₀ hu1]
        _ = u1 ^ e 1 := by rw [hexp, zpow_natCast]
    have hpow_t : t ^ p * (t⁻¹) ^ e 2 = t ^ e 3 := by
      have hexp : p + (-(e 2 : ℤ)) = (e 3 : ℤ) := by omega
      calc
        t ^ p * (t⁻¹) ^ e 2 = t ^ p * t ^ (-(e 2 : ℤ)) := by rw [inv_pow_eq_zpow_neg]
        _ = t ^ (p + (-(e 2 : ℤ))) := (zpow_add₀ ht _ _).symm
        _ = t ^ e 3 := by rw [hexp, zpow_natCast]
    calc
      coeff e F * ((u0 * u1⁻¹) ^ e 0 * 1 ^ e 1 * (u1 ^ 4 * s * t⁻¹) ^ e 2 * 1 ^ e 3) *
          (u1 ^ (q - 4 * p) * t ^ p)
          = coeff e F * u0 ^ e 0 * (u1 ^ (q - 4 * p) * (u1⁻¹) ^ e 0 * (u1 ^ 4) ^ e 2) *
            s ^ e 2 * (t ^ p * (t⁻¹) ^ e 2) := by ring
      _ = coeff e F * (u0 ^ e 0 * u1 ^ e 1 * s ^ e 2 * t ^ e 3) := by rw [hpow_u1, hpow_t]; ring
  | c0s =>
    simp only [dehomogCox, hcomp, hmon, aeval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, chartCoordsF4, lineBundleTriv, invNZ, Units.mk0]
    have hu0 : u0 ≠ 0 := h.1
    have hs : s ≠ 0 := h.2
    have hpow_u0 : u0 ^ q * (u0⁻¹) ^ e 1 * ((u0⁻¹) ^ 4) ^ e 3 = u0 ^ e 0 := by
      have hexp : q + (-(e 1 : ℤ)) + (-(4 * (e 3 : ℤ))) = (e 0 : ℤ) := by omega
      calc
        u0 ^ q * (u0⁻¹) ^ e 1 * ((u0⁻¹) ^ 4) ^ e 3
            = u0 ^ q * u0 ^ (-(e 1 : ℤ)) * u0 ^ (-(4 * (e 3 : ℤ))) := by
              rw [inv_pow_eq_zpow_neg, ← pow_mul, inv_pow_eq_zpow_neg]; push_cast; rfl
        _ = u0 ^ (q + (-(e 1 : ℤ)) + (-(4 * (e 3 : ℤ)))) := by
              rw [← zpow_add₀ hu0, ← zpow_add₀ hu0]
        _ = u0 ^ e 0 := by rw [hexp, zpow_natCast]
    have hpow_s : s ^ p * (s⁻¹) ^ e 3 = s ^ e 2 := by
      have hexp : p + (-(e 3 : ℤ)) = (e 2 : ℤ) := by omega
      calc
        s ^ p * (s⁻¹) ^ e 3 = s ^ p * s ^ (-(e 3 : ℤ)) := by rw [inv_pow_eq_zpow_neg]
        _ = s ^ (p + (-(e 3 : ℤ))) := (zpow_add₀ hs _ _).symm
        _ = s ^ e 2 := by rw [hexp, zpow_natCast]
    calc
      coeff e F * (1 ^ e 0 * (u1 * u0⁻¹) ^ e 1 * 1 ^ e 2 * (t * (u0⁻¹) ^ 4 * s⁻¹) ^ e 3) *
          (u0 ^ q * s ^ p)
          = coeff e F * (u0 ^ q * (u0⁻¹) ^ e 1 * ((u0⁻¹) ^ 4) ^ e 3) *
            u1 ^ e 1 * (s ^ p * (s⁻¹) ^ e 3) * t ^ e 3 := by ring
      _ = coeff e F * (u0 ^ e 0 * u1 ^ e 1 * s ^ e 2 * t ^ e 3) := by rw [hpow_u0, hpow_s]; ring
  | c1s =>
    simp only [dehomogCox, hcomp, hmon, aeval_X, map_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, chartCoordsF4, lineBundleTriv, invNZ, Units.mk0]
    have hu1 : u1 ≠ 0 := h.1
    have hs : s ≠ 0 := h.2
    have hpow_u1 : u1 ^ q * (u1⁻¹) ^ e 0 * ((u1⁻¹) ^ 4) ^ e 3 = u1 ^ e 1 := by
      have hexp : q + (-(e 0 : ℤ)) + (-(4 * (e 3 : ℤ))) = (e 1 : ℤ) := by omega
      calc
        u1 ^ q * (u1⁻¹) ^ e 0 * ((u1⁻¹) ^ 4) ^ e 3
            = u1 ^ q * u1 ^ (-(e 0 : ℤ)) * u1 ^ (-(4 * (e 3 : ℤ))) := by
              rw [inv_pow_eq_zpow_neg, ← pow_mul, inv_pow_eq_zpow_neg]; push_cast; rfl
        _ = u1 ^ (q + (-(e 0 : ℤ)) + (-(4 * (e 3 : ℤ)))) := by
              rw [← zpow_add₀ hu1, ← zpow_add₀ hu1]
        _ = u1 ^ e 1 := by rw [hexp, zpow_natCast]
    have hpow_s : s ^ p * (s⁻¹) ^ e 3 = s ^ e 2 := by
      have hexp : p + (-(e 3 : ℤ)) = (e 2 : ℤ) := by omega
      calc
        s ^ p * (s⁻¹) ^ e 3 = s ^ p * s ^ (-(e 3 : ℤ)) := by rw [inv_pow_eq_zpow_neg]
        _ = s ^ (p + (-(e 3 : ℤ))) := (zpow_add₀ hs _ _).symm
        _ = s ^ e 2 := by rw [hexp, zpow_natCast]
    calc
      coeff e F * ((u0 * u1⁻¹) ^ e 0 * 1 ^ e 1 * 1 ^ e 2 * (t * (u1⁻¹) ^ 4 * s⁻¹) ^ e 3) *
          (u1 ^ q * s ^ p)
          = coeff e F * u0 ^ e 0 * (u1 ^ q * (u1⁻¹) ^ e 0 * ((u1⁻¹) ^ 4) ^ e 3) *
            (s ^ p * (s⁻¹) ^ e 3) * t ^ e 3 := by ring
      _ = coeff e F * (u0 ^ e 0 * u1 ^ e 1 * s ^ e 2 * t ^ e 3) := by rw [hpow_u1, hpow_s]; ring

lemma lineBundleTriv_ne_zero (p q : ℤ) (c : Chart) {u0 u1 s t : ℂ}
    (h : inChartCoords c u0 u1 s t) : lineBundleTriv p q c u0 u1 s t ≠ 0 := by
  cases c <;> simp [lineBundleTriv, zpow_ne_zero, h.1, h.2]

lemma chartCoordW_mul_triv (p q : ℤ) (c : Chart) (x : AdmissibleX)
    (h : inChartCoords c x.u0 x.u1 x.s x.t) :
    chartCoordW c x h * lineBundleTriv p q c x.u0 x.u1 x.s x.t =
      lineBundleTriv (p - 3) (q - 6) c x.u0 x.u1 x.s x.t * x.w := by
  cases c with
  | c0t =>
    have hu0 := h.1; have ht := h.2
    simp only [chartCoordW, lineBundleTriv, invNZ, Units.mk0]
    have h1 : x.u0 ^ 6 * x.u0 ^ (q - 4 * p) = x.u0 ^ (q - 6 - 4 * (p - 3)) := by
      have : ((6 : ℕ) : ℤ) + (q - 4 * p) = q - 6 - 4 * (p - 3) := by omega
      rw [← zpow_natCast x.u0 6, ← zpow_add₀ hu0, this]
    have h2 : (x.t⁻¹) ^ 3 * x.t ^ p = x.t ^ (p - 3) := by
      have : -((3 : ℕ) : ℤ) + p = p - 3 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ ht, this]
    calc
      x.u0 ^ 6 * x.w * (x.t⁻¹) ^ 3 * (x.u0 ^ (q - 4 * p) * x.t ^ p)
          = (x.u0 ^ 6 * x.u0 ^ (q - 4 * p)) * ((x.t⁻¹) ^ 3 * x.t ^ p) * x.w := by ring
      _ = x.u0 ^ (q - 6 - 4 * (p - 3)) * x.t ^ (p - 3) * x.w := by rw [h1, h2]
  | c1t =>
    have hu1 := h.1; have ht := h.2
    simp only [chartCoordW, lineBundleTriv, invNZ, Units.mk0]
    have h1 : x.u1 ^ 6 * x.u1 ^ (q - 4 * p) = x.u1 ^ (q - 6 - 4 * (p - 3)) := by
      have : ((6 : ℕ) : ℤ) + (q - 4 * p) = q - 6 - 4 * (p - 3) := by omega
      rw [← zpow_natCast x.u1 6, ← zpow_add₀ hu1, this]
    have h2 : (x.t⁻¹) ^ 3 * x.t ^ p = x.t ^ (p - 3) := by
      have : -((3 : ℕ) : ℤ) + p = p - 3 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ ht, this]
    calc
      x.u1 ^ 6 * x.w * (x.t⁻¹) ^ 3 * (x.u1 ^ (q - 4 * p) * x.t ^ p)
          = (x.u1 ^ 6 * x.u1 ^ (q - 4 * p)) * ((x.t⁻¹) ^ 3 * x.t ^ p) * x.w := by ring
      _ = x.u1 ^ (q - 6 - 4 * (p - 3)) * x.t ^ (p - 3) * x.w := by rw [h1, h2]
  | c0s =>
    have hu0 := h.1; have hs := h.2
    simp only [chartCoordW, lineBundleTriv, invNZ, Units.mk0]
    have h1 : (x.u0⁻¹) ^ 6 * x.u0 ^ q = x.u0 ^ (q - 6) := by
      have : -((6 : ℕ) : ℤ) + q = q - 6 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hu0, this]
    have h2 : (x.s⁻¹) ^ 3 * x.s ^ p = x.s ^ (p - 3) := by
      have : -((3 : ℕ) : ℤ) + p = p - 3 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hs, this]
    calc
      x.w * (x.u0⁻¹) ^ 6 * (x.s⁻¹) ^ 3 * (x.u0 ^ q * x.s ^ p)
          = ((x.u0⁻¹) ^ 6 * x.u0 ^ q) * ((x.s⁻¹) ^ 3 * x.s ^ p) * x.w := by ring
      _ = x.u0 ^ (q - 6) * x.s ^ (p - 3) * x.w := by rw [h1, h2]
  | c1s =>
    have hu1 := h.1; have hs := h.2
    simp only [chartCoordW, lineBundleTriv, invNZ, Units.mk0]
    have h1 : (x.u1⁻¹) ^ 6 * x.u1 ^ q = x.u1 ^ (q - 6) := by
      have : -((6 : ℕ) : ℤ) + q = q - 6 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hu1, this]
    have h2 : (x.s⁻¹) ^ 3 * x.s ^ p = x.s ^ (p - 3) := by
      have : -((3 : ℕ) : ℤ) + p = p - 3 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hs, this]
    calc
      x.w * (x.u1⁻¹) ^ 6 * (x.s⁻¹) ^ 3 * (x.u1 ^ q * x.s ^ p)
          = ((x.u1⁻¹) ^ 6 * x.u1 ^ q) * ((x.s⁻¹) ^ 3 * x.s ^ p) * x.w := by ring
      _ = x.u1 ^ (q - 6) * x.s ^ (p - 3) * x.w := by rw [h1, h2]

lemma chartCoordY_mul_triv (p q : ℤ) (c : Chart) (y : AdmissibleY)
    (h : inChartCoords c y.u0 y.u1 y.s y.t) :
    chartCoordY c y h * lineBundleTriv p q c y.u0 y.u1 y.s y.t =
      lineBundleTriv (p - 2) (q - 6) c y.u0 y.u1 y.s y.t * y.y := by
  cases c with
  | c0t =>
    have hu0 := h.1; have ht := h.2
    simp only [chartCoordY, lineBundleTriv, invNZ, Units.mk0]
    have h1 : y.u0 ^ 2 * y.u0 ^ (q - 4 * p) = y.u0 ^ (q - 6 - 4 * (p - 2)) := by
      have : ((2 : ℕ) : ℤ) + (q - 4 * p) = q - 6 - 4 * (p - 2) := by omega
      rw [← zpow_natCast y.u0 2, ← zpow_add₀ hu0, this]
    have h2 : (y.t⁻¹) ^ 2 * y.t ^ p = y.t ^ (p - 2) := by
      have : -((2 : ℕ) : ℤ) + p = p - 2 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ ht, this]
    calc
      y.u0 ^ 2 * y.y * (y.t⁻¹) ^ 2 * (y.u0 ^ (q - 4 * p) * y.t ^ p)
          = (y.u0 ^ 2 * y.u0 ^ (q - 4 * p)) * ((y.t⁻¹) ^ 2 * y.t ^ p) * y.y := by ring
      _ = y.u0 ^ (q - 6 - 4 * (p - 2)) * y.t ^ (p - 2) * y.y := by rw [h1, h2]
  | c1t =>
    have hu1 := h.1; have ht := h.2
    simp only [chartCoordY, lineBundleTriv, invNZ, Units.mk0]
    have h1 : y.u1 ^ 2 * y.u1 ^ (q - 4 * p) = y.u1 ^ (q - 6 - 4 * (p - 2)) := by
      have : ((2 : ℕ) : ℤ) + (q - 4 * p) = q - 6 - 4 * (p - 2) := by omega
      rw [← zpow_natCast y.u1 2, ← zpow_add₀ hu1, this]
    have h2 : (y.t⁻¹) ^ 2 * y.t ^ p = y.t ^ (p - 2) := by
      have : -((2 : ℕ) : ℤ) + p = p - 2 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ ht, this]
    calc
      y.u1 ^ 2 * y.y * (y.t⁻¹) ^ 2 * (y.u1 ^ (q - 4 * p) * y.t ^ p)
          = (y.u1 ^ 2 * y.u1 ^ (q - 4 * p)) * ((y.t⁻¹) ^ 2 * y.t ^ p) * y.y := by ring
      _ = y.u1 ^ (q - 6 - 4 * (p - 2)) * y.t ^ (p - 2) * y.y := by rw [h1, h2]
  | c0s =>
    have hu0 := h.1; have hs := h.2
    simp only [chartCoordY, lineBundleTriv, invNZ, Units.mk0]
    have h1 : (y.u0⁻¹) ^ 6 * y.u0 ^ q = y.u0 ^ (q - 6) := by
      have : -((6 : ℕ) : ℤ) + q = q - 6 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hu0, this]
    have h2 : (y.s⁻¹) ^ 2 * y.s ^ p = y.s ^ (p - 2) := by
      have : -((2 : ℕ) : ℤ) + p = p - 2 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hs, this]
    calc
      y.y * (y.u0⁻¹) ^ 6 * (y.s⁻¹) ^ 2 * (y.u0 ^ q * y.s ^ p)
          = ((y.u0⁻¹) ^ 6 * y.u0 ^ q) * ((y.s⁻¹) ^ 2 * y.s ^ p) * y.y := by ring
      _ = y.u0 ^ (q - 6) * y.s ^ (p - 2) * y.y := by rw [h1, h2]
  | c1s =>
    have hu1 := h.1; have hs := h.2
    simp only [chartCoordY, lineBundleTriv, invNZ, Units.mk0]
    have h1 : (y.u1⁻¹) ^ 6 * y.u1 ^ q = y.u1 ^ (q - 6) := by
      have : -((6 : ℕ) : ℤ) + q = q - 6 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hu1, this]
    have h2 : (y.s⁻¹) ^ 2 * y.s ^ p = y.s ^ (p - 2) := by
      have : -((2 : ℕ) : ℤ) + p = p - 2 := by omega
      rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hs, this]
    calc
      y.y * (y.u1⁻¹) ^ 6 * (y.s⁻¹) ^ 2 * (y.u1 ^ q * y.s ^ p)
          = ((y.u1⁻¹) ^ 6 * y.u1 ^ q) * ((y.s⁻¹) ^ 2 * y.s ^ p) * y.y := by ring
      _ = y.u1 ^ (q - 6) * y.s ^ (p - 2) * y.y := by rw [h1, h2]

/-- Build a global section of pi_X^* O(p, q) from a homogeneous Cox pair (F, G). -/
noncomputable def sectionOfCoxX {p q : ℤ} (F G : CoxRing)
    (hF : IsCoxHomog p q F) (hG : IsCoxHomog (p - 3) (q - 6) G) : GlobalSectionX p q where
  sec c := Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3))
    (liftP2 (dehomogCox c F) + liftP2 (dehomogCox c G) * X 2)
  gluing c₁ c₂ x h₁ h₂ := by
    have hev : ∀ (c : Chart) (hc : inChartCoords c x.u0 x.u1 x.s x.t),
        evalCoordsX c x hc (Ideal.Quotient.mk _ (liftP2 (dehomogCox c F) + liftP2 (dehomogCox c G) * X 2)) *
          lineBundleTriv p q c x.u0 x.u1 x.s x.t =
        aeval ![x.u0, x.u1, x.s, x.t] F + aeval ![x.u0, x.u1, x.s, x.t] G * x.w := by
      intro c hc
      rw [evalCoordsX_quad, add_mul, eval_dehomogCox_homog hF c x.u0 x.u1 x.s x.t hc,
        mul_assoc, chartCoordW_mul_triv p q c x hc, ← mul_assoc,
        eval_dehomogCox_homog hG c x.u0 x.u1 x.s x.t hc]
    rw [hev c₁ h₁, hev c₂ h₂]

lemma represents_sectionOfCoxX {p q : ℤ} (F G : CoxRing)
    (hF : IsCoxHomog p q F) (hG : IsCoxHomog (p - 3) (q - 6) G) :
    RepresentsSectionX p q (sectionOfCoxX F G hF hG) F G := by
  refine ⟨hF, hG, fun c x hc => ?_⟩
  simp only [sectionOfCoxX]
  rw [evalCoordsX_quad, add_mul, eval_dehomogCox_homog hF c x.u0 x.u1 x.s x.t hc,
    mul_assoc, chartCoordW_mul_triv p q c x hc, ← mul_assoc,
    eval_dehomogCox_homog hG c x.u0 x.u1 x.s x.t hc]

/-- Build a global section of pi_Y^* O(p, q) from a homogeneous Cox pair (F, G). -/
noncomputable def sectionOfCoxY {p q : ℤ} (F G : CoxRing)
    (hF : IsCoxHomog p q F) (hG : IsCoxHomog (p - 2) (q - 6) G) : GlobalSectionY p q where
  sec c := Ideal.Quotient.mk (Ideal.span ({eqY c} : Set P3))
    (liftP2 (dehomogCox c F) + liftP2 (dehomogCox c G) * X 2)
  gluing c₁ c₂ y h₁ h₂ := by
    have hev : ∀ (c : Chart) (hc : inChartCoords c y.u0 y.u1 y.s y.t),
        evalCoordsY c y hc (Ideal.Quotient.mk _ (liftP2 (dehomogCox c F) + liftP2 (dehomogCox c G) * X 2)) *
          lineBundleTriv p q c y.u0 y.u1 y.s y.t =
        aeval ![y.u0, y.u1, y.s, y.t] F + aeval ![y.u0, y.u1, y.s, y.t] G * y.y := by
      intro c hc
      rw [evalCoordsY_quad, add_mul, eval_dehomogCox_homog hF c y.u0 y.u1 y.s y.t hc,
        mul_assoc, chartCoordY_mul_triv p q c y hc, ← mul_assoc,
        eval_dehomogCox_homog hG c y.u0 y.u1 y.s y.t hc]
    rw [hev c₁ h₁, hev c₂ h₂]

lemma represents_sectionOfCoxY {p q : ℤ} (F G : CoxRing)
    (hF : IsCoxHomog p q F) (hG : IsCoxHomog (p - 2) (q - 6) G) :
    RepresentsSectionY p q (sectionOfCoxY F G hF hG) F G := by
  refine ⟨hF, hG, fun c y hc => ?_⟩
  simp only [sectionOfCoxY]
  rw [evalCoordsY_quad, add_mul, eval_dehomogCox_homog hF c y.u0 y.u1 y.s y.t hc,
    mul_assoc, chartCoordY_mul_triv p q c y hc, ← mul_assoc,
    eval_dehomogCox_homog hG c y.u0 y.u1 y.s y.t hc]

lemma fin2_coord_le_totalDegree {f : P2} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) (i : Fin 2) :
    m i ≤ f.totalDegree := by
  have h1 : m i ≤ m.sum fun _ k => k := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    fin_cases i
    · change m 0 ≤ m 0 + m 1; omega
    · change m 1 ≤ m 0 + m 1; omega
  exact h1.trans (MvPolynomial.le_totalDegree hm)

/-- Key lifting lemma: if f0t, f1t, f0s in P2 satisfy the F_4 transition relations of O(P, Q)
on the dense torus, then f0t is the dehomogenization of a homogeneous Cox polynomial F in R_{(P, Q)}. -/
lemma cox_lift_of_torus_relations (P Q : ℤ) (f0t f1t f0s : P2)
    (h0s : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 →
      aeval ![x, z⁻¹] f0s = z ^ (-P) * aeval ![x, z] f0t)
    (h1t : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 →
      aeval ![x⁻¹, x ^ 4 * z] f1t = x ^ (4 * P - Q) * aeval ![x, z] f0t) :
    ∃ F : CoxRing, IsCoxHomog P Q F ∧ dehomogCox .c0t F = f0t := by
  -- Step 1: Bound e 1 <= P for every e in f0t.support using h0s
  have hleP : ∀ e ∈ f0t.support, (e 1 : ℤ) ≤ P := by
    let D := f0s.totalDegree + f0t.totalDegree + P.natAbs + 1
    let lhs : P2 := ∑ m ∈ f0s.support,
      monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 1)) (coeff m f0s)
    let rhs : P2 := ∑ e ∈ f0t.support,
      monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 ((D : ℤ) - P + e 1).toNat) (coeff e f0t)
    have hD_ge_s : ∀ m ∈ f0s.support, m 1 ≤ D := fun m hm => by
      have htd := fin2_coord_le_totalDegree hm 1; omega
    have hD_ge_t : ∀ e ∈ f0t.support, 0 ≤ (D : ℤ) - P + e 1 := fun _ _ => by omega
    have hpoly : lhs = rhs := by
      have hmul : X 0 * X 1 * (lhs - rhs) = 0 := by
        apply mvPoly_eq_zero_of_eval_zero
        intro v
        by_cases h0 : v 0 = 0
        · simp [h0]
        · by_cases h1 : v 1 = 0
          · simp [h1]
          · simp only [map_mul, map_sub, aeval_X]
            suffices heq : aeval v lhs = aeval v rhs by rw [heq, sub_self, mul_zero]
            have hlhs : aeval v lhs = v 1 ^ D * aeval ![v 0, (v 1)⁻¹] f0s := by
              conv_rhs => rw [MvPolynomial.as_sum f0s, map_sum, Finset.mul_sum]
              simp only [lhs, map_sum]
              refine Finset.sum_congr rfl fun m hm => ?_
              have hmD := hD_ge_s m hm
              rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
              have hv : v 1 ^ D * ((v 1)⁻¹) ^ m 1 = v 1 ^ (D - m 1) := by
                rw [inv_pow, ← pow_sub₀ _ h1 hmD]
              rw [← hv]; ring
            have hrhs : aeval v rhs = v 1 ^ D * ((v 1) ^ (-P) * aeval ![v 0, v 1] f0t) := by
              conv_rhs => rw [MvPolynomial.as_sum f0t, map_sum, Finset.mul_sum, Finset.mul_sum]
              simp only [rhs, map_sum]
              refine Finset.sum_congr rfl fun e he => ?_
              have heD := hD_ge_t e he
              rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
              have hv : v 1 ^ D * (v 1 ^ (-P) * v 1 ^ e 1) = v 1 ^ ((D : ℤ) - P + e 1).toNat := by
                rw [← zpow_natCast (v 1) D, ← zpow_natCast (v 1) (e 1),
                  ← zpow_add₀ h1, ← zpow_add₀ h1, ← zpow_natCast (v 1)]
                congr 1; omega
              rw [← hv]; ring
            rw [hlhs, hrhs, h0s (v 0) (v 1) h0 h1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)))
    intro e he
    let tExp : Fin 2 →₀ ℕ := Finsupp.single 0 (e 0) + Finsupp.single 1 ((D : ℤ) - P + e 1).toNat
    have hcoeff_rhs : coeff tExp rhs = coeff e f0t := by
      simp only [rhs, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single e]
      · simp [tExp]
      · intro e' he' hne
        rw [if_neg]
        intro heq
        apply hne
        ext i
        fin_cases i
        · have h0 := Finsupp.ext_iff.mp heq 0
          change e' 0 = e 0
          simpa [tExp] using h0
        · have h1 := Finsupp.ext_iff.mp heq 1
          change e' 1 = e 1
          simp only [tExp, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
          have hge1 := hD_ge_t e he
          have hge2 := hD_ge_t e' he'
          omega
      · intro hnot; exact absurd he hnot
    have hcoeff_ne : coeff tExp lhs ≠ 0 := by
      rw [hpoly, hcoeff_rhs]
      exact MvPolynomial.mem_support_iff.mp he
    simp only [lhs, coeff_sum, coeff_monomial] at hcoeff_ne
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    have hm_exp : Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 1) = tExp := by
      by_contra hne; rw [if_neg hne] at hm_eq; exact hm_eq rfl
    have h1 := Finsupp.ext_iff.mp hm_exp 1
    simp only [tExp, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at h1
    have hge := hD_ge_t e he
    have hmD := hD_ge_s m hm
    omega
  -- Step 2: Bound e 0 + 4 * (P - e 1) <= Q for every e in f0t.support using h1t
  have hleQ : ∀ e ∈ f0t.support, (e 0 : ℤ) + 4 * (P - e 1) ≤ Q := by
    let D := f1t.totalDegree + 4 * f0t.totalDegree + (4 * P - Q).natAbs + 1
    let lhs : P2 := ∑ m ∈ f1t.support,
      monomial (Finsupp.single 0 (D - m 0 + 4 * m 1) + Finsupp.single 1 (m 1)) (coeff m f1t)
    let rhs : P2 := ∑ e ∈ f0t.support,
      monomial (Finsupp.single 0 ((D : ℤ) + (4 * P - Q) + e 0).toNat + Finsupp.single 1 (e 1))
        (coeff e f0t)
    have hD_ge_1 : ∀ m ∈ f1t.support, m 0 ≤ D := fun m hm => by
      have htd := fin2_coord_le_totalDegree hm 0; omega
    have hD_ge_t : ∀ e ∈ f0t.support, 0 ≤ (D : ℤ) + (4 * P - Q) + e 0 := fun _ _ => by omega
    have hpoly : lhs = rhs := by
      have hmul : X 0 * X 1 * (lhs - rhs) = 0 := by
        apply mvPoly_eq_zero_of_eval_zero
        intro v
        by_cases h0 : v 0 = 0
        · simp [h0]
        · by_cases h1 : v 1 = 0
          · simp [h1]
          · simp only [map_mul, map_sub, aeval_X]
            suffices heq : aeval v lhs = aeval v rhs by rw [heq, sub_self, mul_zero]
            have hlhs : aeval v lhs = v 0 ^ D * aeval ![(v 0)⁻¹, v 0 ^ 4 * v 1] f1t := by
              conv_rhs => rw [MvPolynomial.as_sum f1t, map_sum, Finset.mul_sum]
              simp only [lhs, map_sum]
              refine Finset.sum_congr rfl fun m hm => ?_
              have hmD := hD_ge_1 m hm
              rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
              have hv : v 0 ^ D * ((v 0)⁻¹) ^ m 0 * (v 0 ^ 4) ^ m 1 = v 0 ^ (D - m 0 + 4 * m 1) := by
                rw [inv_pow, ← pow_sub₀ _ h0 hmD, ← pow_mul, ← pow_add]
              rw [← hv, mul_pow]; ring
            have hrhs : aeval v rhs = v 0 ^ D * (v 0 ^ (4 * P - Q) * aeval ![v 0, v 1] f0t) := by
              conv_rhs => rw [MvPolynomial.as_sum f0t, map_sum, Finset.mul_sum, Finset.mul_sum]
              simp only [rhs, map_sum]
              refine Finset.sum_congr rfl fun e he => ?_
              have heD := hD_ge_t e he
              rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
              simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
              have hv : v 0 ^ D * (v 0 ^ (4 * P - Q) * v 0 ^ e 0) =
                  v 0 ^ ((D : ℤ) + (4 * P - Q) + e 0).toNat := by
                rw [← zpow_natCast (v 0) D, ← zpow_natCast (v 0) (e 0),
                  ← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_natCast (v 0)]
                congr 1; omega
              rw [← hv]; ring
            rw [hlhs, hrhs, h1t (v 0) (v 1) h0 h1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)))
    intro e he
    let tExp : Fin 2 →₀ ℕ :=
      Finsupp.single 0 ((D : ℤ) + (4 * P - Q) + e 0).toNat + Finsupp.single 1 (e 1)
    have hcoeff_rhs : coeff tExp rhs = coeff e f0t := by
      simp only [rhs, coeff_sum, coeff_monomial]
      rw [Finset.sum_eq_single e]
      · simp [tExp]
      · intro e' he' hne
        rw [if_neg]
        intro heq
        apply hne
        ext i
        fin_cases i
        · have h0 := Finsupp.ext_iff.mp heq 0
          change e' 0 = e 0
          simp only [tExp, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at h0
          have hge1 := hD_ge_t e he
          have hge2 := hD_ge_t e' he'
          omega
        · have h1 := Finsupp.ext_iff.mp heq 1
          change e' 1 = e 1
          simpa [tExp] using h1
      · intro hnot; exact absurd he hnot
    have hcoeff_ne : coeff tExp lhs ≠ 0 := by
      rw [hpoly, hcoeff_rhs]
      exact MvPolynomial.mem_support_iff.mp he
    simp only [lhs, coeff_sum, coeff_monomial] at hcoeff_ne
    obtain ⟨m, hm, hm_eq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
    have hm_exp : Finsupp.single 0 (D - m 0 + 4 * m 1) + Finsupp.single 1 (m 1) = tExp := by
      by_contra hne; rw [if_neg hne] at hm_eq; exact hm_eq rfl
    have h0 := Finsupp.ext_iff.mp hm_exp 0
    have h1 := Finsupp.ext_iff.mp hm_exp 1
    simp only [tExp, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    have hge := hD_ge_t e he
    have hmD := hD_ge_1 m hm
    omega
  -- Step 3: Build the explicit homogeneous Cox polynomial F
  let mkExp : (Fin 2 →₀ ℕ) → (Fin 4 →₀ ℕ) := fun e =>
    Finsupp.single 0 (Q - (e 0 : ℤ) - 4 * (P - (e 1 : ℤ))).toNat +
    Finsupp.single 1 (e 0) +
    Finsupp.single 2 (e 1) +
    Finsupp.single 3 (P - (e 1 : ℤ)).toNat
  let F : CoxRing := ∑ e ∈ f0t.support, monomial (mkExp e) (coeff e f0t)
  refine ⟨F, ?_, ?_⟩
  · intro m hm
    have hcoeff : coeff m F ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    simp only [F, coeff_sum, coeff_monomial] at hcoeff
    obtain ⟨e, he, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    have hme : mkExp e = m := by by_contra hne; simp [hne] at he_ne
    subst hme
    have hP := hleP e he
    have hQ := hleQ e he
    simp only [coxMonomialDeg, mkExp, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      add_zero, zero_add, Prod.mk.injEq]
    omega
  · rw [MvPolynomial.as_sum f0t]
    simp only [dehomogCox, F, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
    simp only [mkExp, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, one_mul, mul_one]
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    rfl

/-- Density on the double cover X: a polynomial in P2 vanishing whenever x*z*bT(x,z) != 0 is 0. -/
lemma p2_eq_zero_of_torus_bT (p : P2)
    (h : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 → aeval ![x, z] p = 0) :
    p = 0 := by
  have hmul : X 0 * X 1 * bT * p = 0 := by
    apply mvPoly_eq_zero_of_eval_zero
    intro v
    by_cases h0 : v 0 = 0
    · simp [h0]
    · by_cases h1 : v 1 = 0
      · simp [h1]
      · by_cases hb : 1 - v 1 ^ 3 * (1 + v 0 ^ 12) = 0
        · simp [bT, hb]
        · have hv : aeval v p = 0 := by
            have := h (v 0) (v 1) h0 h1 hb
            simpa [show ![v 0, v 1] = v by ext i; fin_cases i <;> rfl] using this
          simp only [map_mul, hv, mul_zero]
  have hbT_ne : bT ≠ 0 := by
    intro h0
    have := congrArg evalZ0 h0
    rw [evalZ0_bT, map_zero] at this
    exact one_ne_zero this
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) hbT_ne)

lemma p2_eq_zero_of_bS (p : P2)
    (h : ∀ x z : ℂ, z ^ 3 - (1 + x ^ 12) ≠ 0 → aeval ![x, z] p = 0) :
    p = 0 := by
  have hmul : fS * p = 0 := by
    apply mvPoly_eq_zero_of_eval_zero
    intro v
    by_cases hb : v 1 ^ 3 - (1 + v 0 ^ 12) = 0
    · simp [fS, hb]
    · have hv : aeval v p = 0 := by
        have := h (v 0) (v 1) hb
        simpa [show ![v 0, v 1] = v by ext i; fin_cases i <;> rfl] using this
      simp only [map_mul, hv, mul_zero]
  have hfS_ne : fS ≠ 0 := by
    intro h0
    have := congrArg (aeval (R := ℂ) (![0, 0] : Fin 2 → ℂ)) h0
    simp [fS] at this
  exact (mul_eq_zero.mp hmul).resolve_left hfS_ne

lemma cox_eq_zero_of_open (H : CoxRing)
    (hH : ∀ v : Fin 4 → ℂ, v 0 ≠ 0 → v 2 ≠ 0 → v 3 ≠ 0 →
      v 3 ^ 3 - v 2 ^ 3 * (v 0 ^ 12 + v 1 ^ 12) ≠ 0 → aeval v H = 0) : H = 0 := by
  have hmul : X 0 * X 2 * X 3 * B_cox * H = 0 := by
    apply mvPoly_eq_zero_of_eval_zero
    intro v
    by_cases h0 : v 0 = 0
    · simp [h0]
    · by_cases h2' : v 2 = 0
      · simp [h2']
      · by_cases h3 : v 3 = 0
        · simp [h3]
        · by_cases hb : v 3 ^ 3 - v 2 ^ 3 * (v 0 ^ 12 + v 1 ^ 12) = 0
          · simp [B_cox, hb]
          · simp only [map_mul, hH v h0 h2' h3 hb, mul_zero]
  have hBne : B_cox ≠ 0 := by
    intro h0
    have := congrArg (aeval (R := ℂ) (![0, 0, 0, 1] : Fin 4 → ℂ)) h0
    simp [B_cox] at this
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 2)) (X_ne_zero 3)) hBne)

lemma torus_ext_0s (A B : P2) (E : ℤ)
    (h : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
      aeval ![x, z⁻¹] B = z ^ E * aeval ![x, z] A) :
    ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → aeval ![x, z⁻¹] B = z ^ E * aeval ![x, z] A := by
  intro x z hx hz
  let D := B.totalDegree + E.natAbs + 1
  let Pdiff : P2 :=
    (∑ m ∈ B.support, monomial (Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 1)) (coeff m B)) -
    (∑ e ∈ A.support, monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 ((D : ℤ) + E + e 1).toNat) (coeff e A))
  have hD_B : ∀ m ∈ B.support, m 1 ≤ D := fun m hm => by
    have htd := fin2_coord_le_totalDegree hm 1; omega
  have hD_A : ∀ e ∈ A.support, 0 ≤ (D : ℤ) + E + e 1 := fun _ _ => by omega
  have hev_P : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 →
      aeval ![u, v] Pdiff = v ^ D * (aeval ![u, v⁻¹] B - v ^ E * aeval ![u, v] A) := by
    intro u v hu hv
    dsimp only [Pdiff]
    rw [map_sub, mul_sub]
    congr 1
    · conv_rhs => rw [MvPolynomial.as_sum B, map_sum, Finset.mul_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpow : v ^ D * (v⁻¹) ^ m 1 = v ^ (D - m 1) := by
        rw [inv_pow, ← pow_sub₀ _ hv (hD_B m hm)]
      rw [← hpow]; ring
    · conv_rhs => rw [MvPolynomial.as_sum A, map_sum, Finset.mul_sum, Finset.mul_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpow : v ^ D * (v ^ E * v ^ e 1) = v ^ ((D : ℤ) + E + e 1).toNat := by
        rw [← zpow_natCast v D, ← zpow_natCast v (e 1), ← zpow_add₀ hv, ← zpow_add₀ hv,
          ← zpow_natCast v]
        congr 1; have := hD_A e he; omega
      rw [← hpow]; ring
  have hP0 : Pdiff = 0 := p2_eq_zero_of_torus_bT Pdiff fun u v hu hv hb => by
    rw [hev_P u v hu hv, h u v hu hv hb, sub_self, mul_zero]
  have h0 : z ^ D * (aeval ![x, z⁻¹] B - z ^ E * aeval ![x, z] A) = 0 := by
    rw [← hev_P x z hx hz, hP0, map_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero D hz))

lemma torus_ext_1t (A B : P2) (E : ℤ)
    (h : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
      aeval ![x⁻¹, x ^ 4 * z] B = x ^ E * aeval ![x, z] A) :
    ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → aeval ![x⁻¹, x ^ 4 * z] B = x ^ E * aeval ![x, z] A := by
  intro x z hx hz
  let D := B.totalDegree + E.natAbs + 1
  let Pdiff : P2 :=
    (∑ m ∈ B.support, monomial (Finsupp.single 0 (D - m 0 + 4 * m 1) + Finsupp.single 1 (m 1)) (coeff m B)) -
    (∑ e ∈ A.support, monomial (Finsupp.single 0 ((D : ℤ) + E + e 0).toNat + Finsupp.single 1 (e 1)) (coeff e A))
  have hD_B : ∀ m ∈ B.support, m 0 ≤ D := fun m hm => by
    have htd := fin2_coord_le_totalDegree hm 0; omega
  have hD_A : ∀ e ∈ A.support, 0 ≤ (D : ℤ) + E + e 0 := fun _ _ => by omega
  have hev_P : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 →
      aeval ![u, v] Pdiff = u ^ D * (aeval ![u⁻¹, u ^ 4 * v] B - u ^ E * aeval ![u, v] A) := by
    intro u v hu hv
    dsimp only [Pdiff]
    rw [map_sub, mul_sub]
    congr 1
    · conv_rhs => rw [MvPolynomial.as_sum B, map_sum, Finset.mul_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpow : u ^ D * (u⁻¹) ^ m 0 * (u ^ 4) ^ m 1 = u ^ (D - m 0 + 4 * m 1) := by
        rw [inv_pow, ← pow_sub₀ _ hu (hD_B m hm), ← pow_mul, ← pow_add]
      rw [← hpow, mul_pow]; ring
    · conv_rhs => rw [MvPolynomial.as_sum A, map_sum, Finset.mul_sum, Finset.mul_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpow : u ^ D * (u ^ E * u ^ e 0) = u ^ ((D : ℤ) + E + e 0).toNat := by
        rw [← zpow_natCast u D, ← zpow_natCast u (e 0), ← zpow_add₀ hu, ← zpow_add₀ hu,
          ← zpow_natCast u]
        congr 1; have := hD_A e he; omega
      rw [← hpow]; ring
  have hP0 : Pdiff = 0 := p2_eq_zero_of_torus_bT Pdiff fun u v hu hv hb => by
    rw [hev_P u v hu hv, h u v hu hv hb, sub_self, mul_zero]
  have h0 : x ^ D * (aeval ![x⁻¹, x ^ 4 * z] B - x ^ E * aeval ![x, z] A) = 0 := by
    rw [← hev_P x z hx hz, hP0, map_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero D hx))

/-- Any element of RingX c vanishing on the dense overlap c cap c0t is zero. -/
lemma ringX_eq_zero_of_overlap_zero (c : Chart) (r : RingX c)
    (hvan : ∀ (x : AdmissibleX) (hc : inChartCoords c x.u0 x.u1 x.s x.t),
      inChartCoords .c0t x.u0 x.u1 x.s x.t → evalCoordsX c x hc r = 0) : r = 0 := by
  cases c with
  | c0t =>
    let qd := equivXT r
    have hsub : r = Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (liftP2 qd.re + liftP2 qd.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivXT r).symm.trans (equivXT_symm_apply qd)
    have hboth : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
        aeval ![x, z] qd.re = 0 ∧ aeval ![x, z] qd.im = 0 := by
      intro x z hx hz hb
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 * (1 - z ^ 3 * (1 + x ^ 12))) zero_lt_two
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hw
        exact mul_ne_zero (pow_ne_zero 3 hz) hb hw.symm
      let xP : AdmissibleX := ⟨1, x, z, 1, w, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hw⟩
      let xM : AdmissibleX := ⟨1, x, z, 1, -w, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hw⟩
      have hPc : inChartCoords .c0t xP.u0 xP.u1 xP.s xP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hMc : inChartCoords .c0t xM.u0 xM.u1 xM.s xM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP := hvan xP hPc hPc
      have hM := hvan xM hMc hMc
      rw [hsub, evalCoordsX_quad] at hP hM
      simp only [xP, xM, chartCoordsF4, chartCoordW, invNZ, Units.mk0, inv_one, one_pow,
        mul_one, one_mul] at hP hM
      have hre : aeval ![x, z] qd.re = 0 := by
        have h2 : (2 : ℂ) * aeval ![x, z] qd.re = 0 := by linear_combination hP + hM
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hre, zero_add] at hP
      exact ⟨hre, (mul_eq_zero.mp hP).resolve_right hw0⟩
    rw [hsub, p2_eq_zero_of_torus_bT qd.re fun x z hx hz hb => (hboth x z hx hz hb).1,
      p2_eq_zero_of_torus_bT qd.im fun x z hx hz hb => (hboth x z hx hz hb).2]; simp
  | c1t =>
    let qd := equivXT r
    have hsub : r = Ideal.Quotient.mk (Ideal.span ({eqX .c1t} : Set P3)) (liftP2 qd.re + liftP2 qd.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivXT r).symm.trans (equivXT_symm_apply qd)
    have hboth : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
        aeval ![x, z] qd.re = 0 ∧ aeval ![x, z] qd.im = 0 := by
      intro x z hx hz hb
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 * (1 - z ^ 3 * (1 + x ^ 12))) zero_lt_two
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hw
        exact mul_ne_zero (pow_ne_zero 3 hz) hb hw.symm
      let xP : AdmissibleX := ⟨x, 1, z, 1, w, Or.inl hx, Or.inr one_ne_zero, by
        have : z ^ 3 * (1 ^ 3 - z ^ 3 * (x ^ 12 + 1 ^ 12)) = z ^ 3 * (1 - z ^ 3 * (1 + x ^ 12)) := by ring
        rw [this]; exact hw⟩
      let xM : AdmissibleX := ⟨x, 1, z, 1, -w, Or.inl hx, Or.inr one_ne_zero, by
        have : z ^ 3 * (1 ^ 3 - z ^ 3 * (x ^ 12 + 1 ^ 12)) = z ^ 3 * (1 - z ^ 3 * (1 + x ^ 12)) := by ring
        rw [this]; simpa using hw⟩
      have hPc : inChartCoords .c1t xP.u0 xP.u1 xP.s xP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hMc : inChartCoords .c1t xM.u0 xM.u1 xM.s xM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP := hvan xP hPc ⟨hx, one_ne_zero⟩
      have hM := hvan xM hMc ⟨hx, one_ne_zero⟩
      rw [hsub, evalCoordsX_quad] at hP hM
      simp only [xP, xM, chartCoordsF4, chartCoordW, invNZ, Units.mk0, inv_one, one_pow,
        mul_one, one_mul] at hP hM
      have hre : aeval ![x, z] qd.re = 0 := by
        have h2 : (2 : ℂ) * aeval ![x, z] qd.re = 0 := by linear_combination hP + hM
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hre, zero_add] at hP
      exact ⟨hre, (mul_eq_zero.mp hP).resolve_right hw0⟩
    rw [hsub, p2_eq_zero_of_torus_bT qd.re fun x z hx hz hb => (hboth x z hx hz hb).1,
      p2_eq_zero_of_torus_bT qd.im fun x z hx hz hb => (hboth x z hx hz hb).2]; simp
  | c0s =>
    let qd := equivS r
    have hsub : r = Ideal.Quotient.mk (Ideal.span ({eqX .c0s} : Set P3)) (liftP2 qd.re + liftP2 qd.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivS r).symm.trans (equivS_symm_apply qd)
    have hboth : ∀ x z : ℂ, z ≠ 0 → z ^ 3 - (1 + x ^ 12) ≠ 0 →
        aeval ![x, z] qd.re = 0 ∧ aeval ![x, z] qd.im = 0 := by
      intro x z hz hb
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 - (1 + x ^ 12)) zero_lt_two
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hw; exact hb hw.symm
      let xP : AdmissibleX := ⟨1, x, 1, z, w, Or.inl one_ne_zero, Or.inl one_ne_zero, by simpa using hw⟩
      let xM : AdmissibleX := ⟨1, x, 1, z, -w, Or.inl one_ne_zero, Or.inl one_ne_zero, by simpa using hw⟩
      have hPc : inChartCoords .c0s xP.u0 xP.u1 xP.s xP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hMc : inChartCoords .c0s xM.u0 xM.u1 xM.s xM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP := hvan xP hPc ⟨one_ne_zero, hz⟩
      have hM := hvan xM hMc ⟨one_ne_zero, hz⟩
      rw [hsub, evalCoordsX_quad] at hP hM
      simp only [xP, xM, chartCoordsF4, chartCoordW, invNZ, Units.mk0, inv_one, one_pow,
        mul_one] at hP hM
      have hre : aeval ![x, z] qd.re = 0 := by
        have h2 : (2 : ℂ) * aeval ![x, z] qd.re = 0 := by linear_combination hP + hM
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hre, zero_add] at hP
      exact ⟨hre, (mul_eq_zero.mp hP).resolve_right hw0⟩
    have hkillS : ∀ p : P2, (∀ x z : ℂ, z ≠ 0 → z ^ 3 - (1 + x ^ 12) ≠ 0 → aeval ![x, z] p = 0) → p = 0 := by
      intro p hp
      have hmul : X 1 * p = 0 := p2_eq_zero_of_bS (X 1 * p) fun x z hb => by
        by_cases hz : z = 0
        · simp [hz]
        · simp only [map_mul, hp x z hz hb, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (X_ne_zero 1)
    rw [hsub, hkillS qd.re fun x z hz hb => (hboth x z hz hb).1,
      hkillS qd.im fun x z hz hb => (hboth x z hz hb).2]; simp
  | c1s =>
    let qd := equivS r
    have hsub : r = Ideal.Quotient.mk (Ideal.span ({eqX .c1s} : Set P3)) (liftP2 qd.re + liftP2 qd.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivS r).symm.trans (equivS_symm_apply qd)
    have hboth : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → z ^ 3 - (1 + x ^ 12) ≠ 0 →
        aeval ![x, z] qd.re = 0 ∧ aeval ![x, z] qd.im = 0 := by
      intro x z hx hz hb
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 - (1 + x ^ 12)) zero_lt_two
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hw; exact hb hw.symm
      let xP : AdmissibleX := ⟨x, 1, 1, z, w, Or.inl hx, Or.inl one_ne_zero, by
        have : 1 ^ 3 * (z ^ 3 - 1 ^ 3 * (x ^ 12 + 1 ^ 12)) = z ^ 3 - (1 + x ^ 12) := by ring
        rw [this]; exact hw⟩
      let xM : AdmissibleX := ⟨x, 1, 1, z, -w, Or.inl hx, Or.inl one_ne_zero, by
        have : 1 ^ 3 * (z ^ 3 - 1 ^ 3 * (x ^ 12 + 1 ^ 12)) = z ^ 3 - (1 + x ^ 12) := by ring
        rw [this]; simpa using hw⟩
      have hPc : inChartCoords .c1s xP.u0 xP.u1 xP.s xP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hMc : inChartCoords .c1s xM.u0 xM.u1 xM.s xM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP := hvan xP hPc ⟨hx, hz⟩
      have hM := hvan xM hMc ⟨hx, hz⟩
      rw [hsub, evalCoordsX_quad] at hP hM
      simp only [xP, xM, chartCoordsF4, chartCoordW, invNZ, Units.mk0, inv_one, one_pow,
        mul_one] at hP hM
      have hre : aeval ![x, z] qd.re = 0 := by
        have h2 : (2 : ℂ) * aeval ![x, z] qd.re = 0 := by linear_combination hP + hM
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hre, zero_add] at hP
      exact ⟨hre, (mul_eq_zero.mp hP).resolve_right hw0⟩
    have hkillS : ∀ p : P2, (∀ x z : ℂ, x ≠ 0 → z ≠ 0 → z ^ 3 - (1 + x ^ 12) ≠ 0 → aeval ![x, z] p = 0) → p = 0 := by
      intro p hp
      have hmul : X 0 * X 1 * p = 0 := p2_eq_zero_of_bS (X 0 * X 1 * p) fun x z hb => by
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hz : z = 0
          · simp [hz]
          · simp only [map_mul, hp x z hx hz hb, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    rw [hsub, hkillS qd.re fun x z hx hz hb => (hboth x z hx hz hb).1,
      hkillS qd.im fun x z hx hz hb => (hboth x z hx hz hb).2]; simp

/-- Any element of RingY c vanishing on the dense overlap c cap c0t is zero. -/
lemma ringY_eq_zero_of_overlap_zero (c : Chart) (r : RingY c)
    (hvan : ∀ (y : AdmissibleY) (hc : inChartCoords c y.u0 y.u1 y.s y.t),
      inChartCoords .c0t y.u0 y.u1 y.s y.t → evalCoordsY c y hc r = 0) : r = 0 := by
  cases c with
  | c0t =>
    let qd := equivYT r
    have hsub : r = Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (liftP2 qd.re + liftP2 qd.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivYT r).symm.trans (equivYT_symm_apply qd)
    have hboth : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
        aeval ![x, z] qd.re = 0 ∧ aeval ![x, z] qd.im = 0 := by
      intro x z hx hz hb
      obtain ⟨yv, hyv⟩ := IsAlgClosed.exists_pow_nat_eq (z * (1 - z ^ 3 * (1 + x ^ 12))) zero_lt_two
      have hy0 : yv ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hyv
        exact mul_ne_zero hz hb hyv.symm
      let yP : AdmissibleY := ⟨1, x, z, 1, yv, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hyv⟩
      let yM : AdmissibleY := ⟨1, x, z, 1, -yv, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hyv⟩
      have hPc : inChartCoords .c0t yP.u0 yP.u1 yP.s yP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hMc : inChartCoords .c0t yM.u0 yM.u1 yM.s yM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP := hvan yP hPc hPc
      have hM := hvan yM hMc hMc
      rw [hsub, evalCoordsY_quad] at hP hM
      simp only [yP, yM, chartCoordsF4, chartCoordY, invNZ, Units.mk0, inv_one, one_pow,
        mul_one, one_mul] at hP hM
      have hre : aeval ![x, z] qd.re = 0 := by
        have h2 : (2 : ℂ) * aeval ![x, z] qd.re = 0 := by linear_combination hP + hM
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hre, zero_add] at hP
      exact ⟨hre, (mul_eq_zero.mp hP).resolve_right hy0⟩
    rw [hsub, p2_eq_zero_of_torus_bT qd.re fun x z hx hz hb => (hboth x z hx hz hb).1,
      p2_eq_zero_of_torus_bT qd.im fun x z hx hz hb => (hboth x z hx hz hb).2]; simp
  | c1t =>
    let qd := equivYT r
    have hsub : r = Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (liftP2 qd.re + liftP2 qd.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivYT r).symm.trans (equivYT_symm_apply qd)
    have hboth : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
        aeval ![x, z] qd.re = 0 ∧ aeval ![x, z] qd.im = 0 := by
      intro x z hx hz hb
      obtain ⟨yv, hyv⟩ := IsAlgClosed.exists_pow_nat_eq (z * (1 - z ^ 3 * (1 + x ^ 12))) zero_lt_two
      have hy0 : yv ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hyv
        exact mul_ne_zero hz hb hyv.symm
      let yP : AdmissibleY := ⟨x, 1, z, 1, yv, Or.inl hx, Or.inr one_ne_zero, by
        have : z * (1 ^ 3 - z ^ 3 * (x ^ 12 + 1 ^ 12)) = z * (1 - z ^ 3 * (1 + x ^ 12)) := by ring
        rw [this]; exact hyv⟩
      let yM : AdmissibleY := ⟨x, 1, z, 1, -yv, Or.inl hx, Or.inr one_ne_zero, by
        have : z * (1 ^ 3 - z ^ 3 * (x ^ 12 + 1 ^ 12)) = z * (1 - z ^ 3 * (1 + x ^ 12)) := by ring
        rw [this]; simpa using hyv⟩
      have hPc : inChartCoords .c1t yP.u0 yP.u1 yP.s yP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hMc : inChartCoords .c1t yM.u0 yM.u1 yM.s yM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP := hvan yP hPc ⟨hx, one_ne_zero⟩
      have hM := hvan yM hMc ⟨hx, one_ne_zero⟩
      rw [hsub, evalCoordsY_quad] at hP hM
      simp only [yP, yM, chartCoordsF4, chartCoordY, invNZ, Units.mk0, inv_one, one_pow,
        mul_one, one_mul] at hP hM
      have hre : aeval ![x, z] qd.re = 0 := by
        have h2 : (2 : ℂ) * aeval ![x, z] qd.re = 0 := by linear_combination hP + hM
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hre, zero_add] at hP
      exact ⟨hre, (mul_eq_zero.mp hP).resolve_right hy0⟩
    rw [hsub, p2_eq_zero_of_torus_bT qd.re fun x z hx hz hb => (hboth x z hx hz hb).1,
      p2_eq_zero_of_torus_bT qd.im fun x z hx hz hb => (hboth x z hx hz hb).2]; simp
  | c0s =>
    let qd := equivS r
    have hsub : r = Ideal.Quotient.mk (Ideal.span ({eqY .c0s} : Set P3)) (liftP2 qd.re + liftP2 qd.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivS r).symm.trans (equivS_symm_apply qd)
    have hboth : ∀ x z : ℂ, z ≠ 0 → z ^ 3 - (1 + x ^ 12) ≠ 0 →
        aeval ![x, z] qd.re = 0 ∧ aeval ![x, z] qd.im = 0 := by
      intro x z hz hb
      obtain ⟨yv, hyv⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 - (1 + x ^ 12)) zero_lt_two
      have hy0 : yv ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hyv; exact hb hyv.symm
      let yP : AdmissibleY := ⟨1, x, 1, z, yv, Or.inl one_ne_zero, Or.inl one_ne_zero, by simpa using hyv⟩
      let yM : AdmissibleY := ⟨1, x, 1, z, -yv, Or.inl one_ne_zero, Or.inl one_ne_zero, by simpa using hyv⟩
      have hPc : inChartCoords .c0s yP.u0 yP.u1 yP.s yP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hMc : inChartCoords .c0s yM.u0 yM.u1 yM.s yM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP := hvan yP hPc ⟨one_ne_zero, hz⟩
      have hM := hvan yM hMc ⟨one_ne_zero, hz⟩
      rw [hsub, evalCoordsY_quad] at hP hM
      simp only [yP, yM, chartCoordsF4, chartCoordY, invNZ, Units.mk0, inv_one, one_pow,
        mul_one] at hP hM
      have hre : aeval ![x, z] qd.re = 0 := by
        have h2 : (2 : ℂ) * aeval ![x, z] qd.re = 0 := by linear_combination hP + hM
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hre, zero_add] at hP
      exact ⟨hre, (mul_eq_zero.mp hP).resolve_right hy0⟩
    have hkillS : ∀ p : P2, (∀ x z : ℂ, z ≠ 0 → z ^ 3 - (1 + x ^ 12) ≠ 0 → aeval ![x, z] p = 0) → p = 0 := by
      intro p hp
      have hmul : X 1 * p = 0 := p2_eq_zero_of_bS (X 1 * p) fun x z hb => by
        by_cases hz : z = 0
        · simp [hz]
        · simp only [map_mul, hp x z hz hb, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (X_ne_zero 1)
    rw [hsub, hkillS qd.re fun x z hz hb => (hboth x z hz hb).1,
      hkillS qd.im fun x z hz hb => (hboth x z hz hb).2]; simp
  | c1s =>
    let qd := equivS r
    have hsub : r = Ideal.Quotient.mk (Ideal.span ({eqY .c1s} : Set P3)) (liftP2 qd.re + liftP2 qd.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivS r).symm.trans (equivS_symm_apply qd)
    have hboth : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → z ^ 3 - (1 + x ^ 12) ≠ 0 →
        aeval ![x, z] qd.re = 0 ∧ aeval ![x, z] qd.im = 0 := by
      intro x z hx hz hb
      obtain ⟨yv, hyv⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 - (1 + x ^ 12)) zero_lt_two
      have hy0 : yv ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hyv; exact hb hyv.symm
      let yP : AdmissibleY := ⟨x, 1, 1, z, yv, Or.inl hx, Or.inl one_ne_zero, by
        have : 1 * (z ^ 3 - 1 ^ 3 * (x ^ 12 + 1 ^ 12)) = z ^ 3 - (1 + x ^ 12) := by ring
        rw [this]; exact hyv⟩
      let yM : AdmissibleY := ⟨x, 1, 1, z, -yv, Or.inl hx, Or.inl one_ne_zero, by
        have : 1 * (z ^ 3 - 1 ^ 3 * (x ^ 12 + 1 ^ 12)) = z ^ 3 - (1 + x ^ 12) := by ring
        rw [this]; simpa using hyv⟩
      have hPc : inChartCoords .c1s yP.u0 yP.u1 yP.s yP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hMc : inChartCoords .c1s yM.u0 yM.u1 yM.s yM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP := hvan yP hPc ⟨hx, hz⟩
      have hM := hvan yM hMc ⟨hx, hz⟩
      rw [hsub, evalCoordsY_quad] at hP hM
      simp only [yP, yM, chartCoordsF4, chartCoordY, invNZ, Units.mk0, inv_one, one_pow,
        mul_one] at hP hM
      have hre : aeval ![x, z] qd.re = 0 := by
        have h2 : (2 : ℂ) * aeval ![x, z] qd.re = 0 := by linear_combination hP + hM
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hre, zero_add] at hP
      exact ⟨hre, (mul_eq_zero.mp hP).resolve_right hy0⟩
    have hkillS : ∀ p : P2, (∀ x z : ℂ, x ≠ 0 → z ≠ 0 → z ^ 3 - (1 + x ^ 12) ≠ 0 → aeval ![x, z] p = 0) → p = 0 := by
      intro p hp
      have hmul : X 0 * X 1 * p = 0 := p2_eq_zero_of_bS (X 0 * X 1 * p) fun x z hb => by
        by_cases hx : x = 0
        · simp [hx]
        · by_cases hz : z = 0
          · simp [hz]
          · simp only [map_mul, hp x z hx hz hb, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
    rw [hsub, hkillS qd.re fun x z hx hz hb => (hboth x z hx hz hb).1,
      hkillS qd.im fun x z hx hz hb => (hboth x z hx hz hb).2]; simp

/-- Complete classification of GlobalSectionX p q by Cox pairs (F, G). -/
lemma classify_GlobalSectionX (p q : ℤ) :
    (∀ σ : GlobalSectionX p q, ∃! FG : CoxRing × CoxRing, RepresentsSectionX p q σ FG.1 FG.2) ∧
    (∀ F G : CoxRing, IsCoxHomog p q F → IsCoxHomog (p - 3) (q - 6) G →
      ∃! σ : GlobalSectionX p q, RepresentsSectionX p q σ F G) := by
  have huniq_FG : ∀ {σ : GlobalSectionX p q} {F₁ G₁ F₂ G₂ : CoxRing},
      RepresentsSectionX p q σ F₁ G₁ → RepresentsSectionX p q σ F₂ G₂ → F₁ = F₂ ∧ G₁ = G₂ := by
    intro σ F₁ G₁ F₂ G₂ h1 h2
    have hvan : ∀ v : Fin 4 → ℂ, v 0 ≠ 0 → v 2 ≠ 0 → v 3 ≠ 0 →
        v 3 ^ 3 - v 2 ^ 3 * (v 0 ^ 12 + v 1 ^ 12) ≠ 0 →
        aeval v (F₁ - F₂) = 0 ∧ aeval v (G₁ - G₂) = 0 := by
      intro v h0 h2' h3 hb
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
        (v 2 ^ 3 * (v 3 ^ 3 - v 2 ^ 3 * (v 0 ^ 12 + v 1 ^ 12))) zero_lt_two
      have hw0 : w ≠ 0 := by
        intro hw'; rw [hw', zero_pow two_ne_zero] at hw
        exact mul_ne_zero (pow_ne_zero 3 h2') hb hw.symm
      let xP : AdmissibleX := ⟨v 0, v 1, v 2, v 3, w, Or.inl h0, Or.inr h3, hw⟩
      let xM : AdmissibleX := ⟨v 0, v 1, v 2, v 3, -w, Or.inl h0, Or.inr h3, by simpa using hw⟩
      have eP := (h1.2.2 .c0t xP ⟨h0, h3⟩).symm.trans (h2.2.2 .c0t xP ⟨h0, h3⟩)
      have eM := (h1.2.2 .c0t xM ⟨h0, h3⟩).symm.trans (h2.2.2 .c0t xM ⟨h0, h3⟩)
      have hv_eq : ![v 0, v 1, v 2, v 3] = v := by ext i; fin_cases i <;> rfl
      simp only [xP, xM, hv_eq] at eP eM
      have hF : aeval v (F₁ - F₂) = 0 := by
        rw [map_sub]
        have h2f : (2 : ℂ) * (aeval v F₁ - aeval v F₂) = 0 := by linear_combination eP + eM
        exact (mul_eq_zero.mp h2f).resolve_left (by norm_num)
      have hG : aeval v (G₁ - G₂) = 0 := by
        rw [map_sub]
        have h2g : (2 : ℂ) * w * (aeval v G₁ - aeval v G₂) = 0 := by linear_combination eP - eM
        exact (mul_eq_zero.mp h2g).resolve_left (mul_ne_zero (by norm_num) hw0)
      exact ⟨hF, hG⟩
    exact ⟨sub_eq_zero.mp (cox_eq_zero_of_open _ fun v h0 h2' h3 hb => (hvan v h0 h2' h3 hb).1),
           sub_eq_zero.mp (cox_eq_zero_of_open _ fun v h0 h2' h3 hb => (hvan v h0 h2' h3 hb).2)⟩
  have huniq_sec : ∀ {F G : CoxRing} {σ₁ σ₂ : GlobalSectionX p q},
      RepresentsSectionX p q σ₁ F G → RepresentsSectionX p q σ₂ F G → σ₁ = σ₂ := by
    intro F G σ₁ σ₂ h1 h2
    cases σ₁ with
    | mk s₁ g₁ =>
      cases σ₂ with
      | mk s₂ g₂ =>
        congr 1
        funext c
        rw [← sub_eq_zero]
        apply ringX_eq_zero_of_overlap_zero c
        intro x hc _
        rw [map_sub, sub_eq_zero]
        exact mul_right_cancel₀ (lineBundleTriv_ne_zero p q c hc)
          ((h1.2.2 c x hc).trans (h2.2.2 c x hc).symm)
  constructor
  · intro σ
    let q0t := equivXT (σ.sec .c0t)
    let q1t := equivXT (σ.sec .c1t)
    let q0s := equivS (σ.sec .c0s)
    have h0t_eq : σ.sec .c0t = Ideal.Quotient.mk (Ideal.span ({eqX .c0t} : Set P3)) (liftP2 q0t.re + liftP2 q0t.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivXT (σ.sec .c0t)).symm.trans (equivXT_symm_apply q0t)
    have h1t_eq : σ.sec .c1t = Ideal.Quotient.mk (Ideal.span ({eqX .c1t} : Set P3)) (liftP2 q1t.re + liftP2 q1t.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivXT (σ.sec .c1t)).symm.trans (equivXT_symm_apply q1t)
    have h0s_eq : σ.sec .c0s = Ideal.Quotient.mk (Ideal.span ({eqX .c0s} : Set P3)) (liftP2 q0s.re + liftP2 q0s.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivS (σ.sec .c0s)).symm.trans (equivS_symm_apply q0s)
    have htorus_0s : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
        aeval ![x, z⁻¹] q0s.re = z ^ (-p) * aeval ![x, z] q0t.re ∧
        aeval ![x, z⁻¹] q0s.im = z ^ (-(p - 3)) * aeval ![x, z] q0t.im := by
      intro x z hx hz hb
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 * (1 - z ^ 3 * (1 + x ^ 12))) zero_lt_two
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hw
        exact mul_ne_zero (pow_ne_zero 3 hz) hb hw.symm
      let xP : AdmissibleX := ⟨1, x, z, 1, w, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hw⟩
      let xM : AdmissibleX := ⟨1, x, z, 1, -w, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hw⟩
      have hP0 : inChartCoords .c0t xP.u0 xP.u1 xP.s xP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hM0 : inChartCoords .c0t xM.u0 xM.u1 xM.s xM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hPs : inChartCoords .c0s xP.u0 xP.u1 xP.s xP.t := ⟨one_ne_zero, hz⟩
      have hMs : inChartCoords .c0s xM.u0 xM.u1 xM.s xM.t := ⟨one_ne_zero, hz⟩
      have gP := σ.gluing .c0t .c0s xP hP0 hPs
      have gM := σ.gluing .c0t .c0s xM hM0 hMs
      rw [h0t_eq, h0s_eq, evalCoordsX_quad, evalCoordsX_quad] at gP gM
      simp only [xP, xM, chartCoordsF4, chartCoordW, lineBundleTriv, invNZ, Units.mk0, inv_one,
        one_pow, one_zpow, mul_one, one_mul] at gP gM
      have hre : aeval ![x, z⁻¹] q0s.re * z ^ p = aeval ![x, z] q0t.re := by
        have h2 : (2 : ℂ) * (aeval ![x, z⁻¹] q0s.re * z ^ p) = (2 : ℂ) * aeval ![x, z] q0t.re := by
          linear_combination -(gP + gM)
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
      have him : aeval ![x, z⁻¹] q0s.im * (z⁻¹ ^ 3 * z ^ p) = aeval ![x, z] q0t.im := by
        have h2 : (2 : ℂ) * w * (aeval ![x, z⁻¹] q0s.im * (z⁻¹ ^ 3 * z ^ p)) =
            (2 : ℂ) * w * aeval ![x, z] q0t.im := by
          linear_combination -(gP - gM)
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hw0) h2
      refine ⟨?_, ?_⟩
      · calc
          aeval ![x, z⁻¹] q0s.re = z ^ (-p) * (aeval ![x, z⁻¹] q0s.re * z ^ p) := by
            rw [← mul_assoc, mul_comm (z ^ (-p)), mul_assoc, ← zpow_add₀ hz]; simp
          _ = z ^ (-p) * aeval ![x, z] q0t.re := by rw [hre]
      · have hz3 : z⁻¹ ^ 3 * z ^ p = z ^ (p - 3) := by
          have : -((3 : ℕ) : ℤ) + p = p - 3 := by omega
          rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hz, this]
        rw [hz3] at him
        calc
          aeval ![x, z⁻¹] q0s.im = z ^ (-(p - 3)) * (aeval ![x, z⁻¹] q0s.im * z ^ (p - 3)) := by
            rw [← mul_assoc, mul_comm (z ^ (-(p - 3))), mul_assoc, ← zpow_add₀ hz]; simp
          _ = z ^ (-(p - 3)) * aeval ![x, z] q0t.im := by rw [him]
    have htorus_1t : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
        aeval ![x⁻¹, x ^ 4 * z] q1t.re = x ^ (4 * p - q) * aeval ![x, z] q0t.re ∧
        aeval ![x⁻¹, x ^ 4 * z] q1t.im = x ^ (4 * (p - 3) - (q - 6)) * aeval ![x, z] q0t.im := by
      intro x z hx hz hb
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 3 * (1 - z ^ 3 * (1 + x ^ 12))) zero_lt_two
      have hw0 : w ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hw
        exact mul_ne_zero (pow_ne_zero 3 hz) hb hw.symm
      let xP : AdmissibleX := ⟨1, x, z, 1, w, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hw⟩
      let xM : AdmissibleX := ⟨1, x, z, 1, -w, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hw⟩
      have hP0 : inChartCoords .c0t xP.u0 xP.u1 xP.s xP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hM0 : inChartCoords .c0t xM.u0 xM.u1 xM.s xM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP1 : inChartCoords .c1t xP.u0 xP.u1 xP.s xP.t := ⟨hx, one_ne_zero⟩
      have hM1 : inChartCoords .c1t xM.u0 xM.u1 xM.s xM.t := ⟨hx, one_ne_zero⟩
      have gP := σ.gluing .c0t .c1t xP hP0 hP1
      have gM := σ.gluing .c0t .c1t xM hM0 hM1
      rw [h0t_eq, h1t_eq, evalCoordsX_quad, evalCoordsX_quad] at gP gM
      simp only [xP, xM, chartCoordsF4, chartCoordW, lineBundleTriv, invNZ, Units.mk0, inv_one,
        one_pow, one_zpow, mul_one, one_mul] at gP gM
      have hre : aeval ![x⁻¹, x ^ 4 * z] q1t.re * x ^ (q - 4 * p) = aeval ![x, z] q0t.re := by
        have h2 : (2 : ℂ) * (aeval ![x⁻¹, x ^ 4 * z] q1t.re * x ^ (q - 4 * p)) =
            (2 : ℂ) * aeval ![x, z] q0t.re := by
          linear_combination -(gP + gM)
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
      have him : aeval ![x⁻¹, x ^ 4 * z] q1t.im * (x ^ 6 * x ^ (q - 4 * p)) = aeval ![x, z] q0t.im := by
        have h2 : (2 : ℂ) * w * (aeval ![x⁻¹, x ^ 4 * z] q1t.im * (x ^ 6 * x ^ (q - 4 * p))) =
            (2 : ℂ) * w * aeval ![x, z] q0t.im := by
          linear_combination -(gP - gM)
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hw0) h2
      refine ⟨?_, ?_⟩
      · have hexp : (4 * p - q) + (q - 4 * p) = 0 := by omega
        calc
          aeval ![x⁻¹, x ^ 4 * z] q1t.re =
              x ^ (4 * p - q) * (aeval ![x⁻¹, x ^ 4 * z] q1t.re * x ^ (q - 4 * p)) := by
            rw [← mul_assoc, mul_comm (x ^ (4 * p - q)), mul_assoc, ← zpow_add₀ hx, hexp, zpow_zero, mul_one]
          _ = x ^ (4 * p - q) * aeval ![x, z] q0t.re := by rw [hre]
      · have hx6 : x ^ 6 * x ^ (q - 4 * p) = x ^ ((q - 6) - 4 * (p - 3)) := by
          have : ((6 : ℕ) : ℤ) + (q - 4 * p) = (q - 6) - 4 * (p - 3) := by omega
          rw [← zpow_natCast x 6, ← zpow_add₀ hx, this]
        rw [hx6] at him
        have hexp : (4 * (p - 3) - (q - 6)) + ((q - 6) - 4 * (p - 3)) = 0 := by omega
        calc
          aeval ![x⁻¹, x ^ 4 * z] q1t.im =
              x ^ (4 * (p - 3) - (q - 6)) *
                (aeval ![x⁻¹, x ^ 4 * z] q1t.im * x ^ ((q - 6) - 4 * (p - 3))) := by
            rw [← mul_assoc, mul_comm (x ^ (4 * (p - 3) - (q - 6))), mul_assoc, ← zpow_add₀ hx,
              hexp, zpow_zero, mul_one]
          _ = x ^ (4 * (p - 3) - (q - 6)) * aeval ![x, z] q0t.im := by rw [him]
    obtain ⟨F, hFhom, hF0t⟩ := cox_lift_of_torus_relations p q q0t.re q1t.re q0s.re
      (torus_ext_0s q0t.re q0s.re (-p) fun x z hx hz hb => (htorus_0s x z hx hz hb).1)
      (torus_ext_1t q0t.re q1t.re (4 * p - q) fun x z hx hz hb => (htorus_1t x z hx hz hb).1)
    obtain ⟨G, hGhom, hG0t⟩ := cox_lift_of_torus_relations (p - 3) (q - 6) q0t.im q1t.im q0s.im
      (torus_ext_0s q0t.im q0s.im (-(p - 3)) fun x z hx hz hb => (htorus_0s x z hx hz hb).2)
      (torus_ext_1t q0t.im q1t.im (4 * (p - 3) - (q - 6)) fun x z hx hz hb => (htorus_1t x z hx hz hb).2)
    let σ' := sectionOfCoxX F G hFhom hGhom
    have hσ_eq : σ = σ' := by
      have hsec0t : σ.sec .c0t = σ'.sec .c0t := by
        simp only [σ', sectionOfCoxX, hF0t, hG0t, ← h0t_eq]
      cases σ with
      | mk s g =>
        cases hσ' : σ' with
        | mk s' g' =>
          rw [hσ'] at hsec0t
          congr 1
          funext c
          rw [← sub_eq_zero]
          apply ringX_eq_zero_of_overlap_zero c
          intro x hc h0
          rw [map_sub, sub_eq_zero]
          have e1 := g .c0t c x h0 hc
          have e2 := g' .c0t c x h0 hc
          have h0eq : evalCoordsX .c0t x h0 (s .c0t) = evalCoordsX .c0t x h0 (s' .c0t) :=
            congrArg (evalCoordsX .c0t x h0) hsec0t
          exact mul_right_cancel₀ (lineBundleTriv_ne_zero p q c hc)
            (e1.symm.trans (by rw [h0eq]; exact e2))
    refine ⟨(F, G), ?_, ?_⟩
    · rw [hσ_eq]; exact represents_sectionOfCoxX F G hFhom hGhom
    · rintro ⟨F', G'⟩ hrep
      have h1 : RepresentsSectionX p q σ F G := hσ_eq ▸ represents_sectionOfCoxX F G hFhom hGhom
      rcases huniq_FG hrep h1 with ⟨rfl, rfl⟩
      rfl
  · intro F G hF hG
    exact ⟨sectionOfCoxX F G hF hG, represents_sectionOfCoxX F G hF hG,
      fun σ' hrep => huniq_sec hrep (represents_sectionOfCoxX F G hF hG)⟩

/-- Complete classification of GlobalSectionY p q by Cox pairs (F, G). -/
lemma classify_GlobalSectionY (p q : ℤ) :
    (∀ σ : GlobalSectionY p q, ∃! FG : CoxRing × CoxRing, RepresentsSectionY p q σ FG.1 FG.2) ∧
    (∀ F G : CoxRing, IsCoxHomog p q F → IsCoxHomog (p - 2) (q - 6) G →
      ∃! σ : GlobalSectionY p q, RepresentsSectionY p q σ F G) := by
  have huniq_FG : ∀ {σ : GlobalSectionY p q} {F₁ G₁ F₂ G₂ : CoxRing},
      RepresentsSectionY p q σ F₁ G₁ → RepresentsSectionY p q σ F₂ G₂ → F₁ = F₂ ∧ G₁ = G₂ := by
    intro σ F₁ G₁ F₂ G₂ h1 h2
    have hvan : ∀ v : Fin 4 → ℂ, v 0 ≠ 0 → v 2 ≠ 0 → v 3 ≠ 0 →
        v 3 ^ 3 - v 2 ^ 3 * (v 0 ^ 12 + v 1 ^ 12) ≠ 0 →
        aeval v (F₁ - F₂) = 0 ∧ aeval v (G₁ - G₂) = 0 := by
      intro v h0 h2' h3 hb
      obtain ⟨yv, hyv⟩ := IsAlgClosed.exists_pow_nat_eq
        (v 2 * (v 3 ^ 3 - v 2 ^ 3 * (v 0 ^ 12 + v 1 ^ 12))) zero_lt_two
      have hy0 : yv ≠ 0 := by
        intro hy'; rw [hy', zero_pow two_ne_zero] at hyv
        exact mul_ne_zero h2' hb hyv.symm
      let yP : AdmissibleY := ⟨v 0, v 1, v 2, v 3, yv, Or.inl h0, Or.inr h3, hyv⟩
      let yM : AdmissibleY := ⟨v 0, v 1, v 2, v 3, -yv, Or.inl h0, Or.inr h3, by simpa using hyv⟩
      have eP := (h1.2.2 .c0t yP ⟨h0, h3⟩).symm.trans (h2.2.2 .c0t yP ⟨h0, h3⟩)
      have eM := (h1.2.2 .c0t yM ⟨h0, h3⟩).symm.trans (h2.2.2 .c0t yM ⟨h0, h3⟩)
      have hv_eq : ![v 0, v 1, v 2, v 3] = v := by ext i; fin_cases i <;> rfl
      simp only [yP, yM, hv_eq] at eP eM
      have hF : aeval v (F₁ - F₂) = 0 := by
        rw [map_sub]
        have h2f : (2 : ℂ) * (aeval v F₁ - aeval v F₂) = 0 := by linear_combination eP + eM
        exact (mul_eq_zero.mp h2f).resolve_left (by norm_num)
      have hG : aeval v (G₁ - G₂) = 0 := by
        rw [map_sub]
        have h2g : (2 : ℂ) * yv * (aeval v G₁ - aeval v G₂) = 0 := by linear_combination eP - eM
        exact (mul_eq_zero.mp h2g).resolve_left (mul_ne_zero (by norm_num) hy0)
      exact ⟨hF, hG⟩
    exact ⟨sub_eq_zero.mp (cox_eq_zero_of_open _ fun v h0 h2' h3 hb => (hvan v h0 h2' h3 hb).1),
           sub_eq_zero.mp (cox_eq_zero_of_open _ fun v h0 h2' h3 hb => (hvan v h0 h2' h3 hb).2)⟩
  have huniq_sec : ∀ {F G : CoxRing} {σ₁ σ₂ : GlobalSectionY p q},
      RepresentsSectionY p q σ₁ F G → RepresentsSectionY p q σ₂ F G → σ₁ = σ₂ := by
    intro F G σ₁ σ₂ h1 h2
    cases σ₁ with
    | mk s₁ g₁ =>
      cases σ₂ with
      | mk s₂ g₂ =>
        congr 1
        funext c
        rw [← sub_eq_zero]
        apply ringY_eq_zero_of_overlap_zero c
        intro y hc _
        rw [map_sub, sub_eq_zero]
        exact mul_right_cancel₀ (lineBundleTriv_ne_zero p q c hc)
          ((h1.2.2 c y hc).trans (h2.2.2 c y hc).symm)
  constructor
  · intro σ
    let q0t := equivYT (σ.sec .c0t)
    let q1t := equivYT (σ.sec .c1t)
    let q0s := equivS (σ.sec .c0s)
    have h0t_eq : σ.sec .c0t = Ideal.Quotient.mk (Ideal.span ({eqY .c0t} : Set P3)) (liftP2 q0t.re + liftP2 q0t.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivYT (σ.sec .c0t)).symm.trans (equivYT_symm_apply q0t)
    have h1t_eq : σ.sec .c1t = Ideal.Quotient.mk (Ideal.span ({eqY .c1t} : Set P3)) (liftP2 q1t.re + liftP2 q1t.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivYT (σ.sec .c1t)).symm.trans (equivYT_symm_apply q1t)
    have h0s_eq : σ.sec .c0s = Ideal.Quotient.mk (Ideal.span ({eqY .c0s} : Set P3)) (liftP2 q0s.re + liftP2 q0s.im * X 2) :=
      (AlgEquiv.symm_apply_apply equivS (σ.sec .c0s)).symm.trans (equivS_symm_apply q0s)
    have htorus_0s : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
        aeval ![x, z⁻¹] q0s.re = z ^ (-p) * aeval ![x, z] q0t.re ∧
        aeval ![x, z⁻¹] q0s.im = z ^ (-(p - 2)) * aeval ![x, z] q0t.im := by
      intro x z hx hz hb
      obtain ⟨yv, hyv⟩ := IsAlgClosed.exists_pow_nat_eq (z * (1 - z ^ 3 * (1 + x ^ 12))) zero_lt_two
      have hy0 : yv ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hyv
        exact mul_ne_zero hz hb hyv.symm
      let yP : AdmissibleY := ⟨1, x, z, 1, yv, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hyv⟩
      let yM : AdmissibleY := ⟨1, x, z, 1, -yv, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hyv⟩
      have hP0 : inChartCoords .c0t yP.u0 yP.u1 yP.s yP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hM0 : inChartCoords .c0t yM.u0 yM.u1 yM.s yM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hPs : inChartCoords .c0s yP.u0 yP.u1 yP.s yP.t := ⟨one_ne_zero, hz⟩
      have hMs : inChartCoords .c0s yM.u0 yM.u1 yM.s yM.t := ⟨one_ne_zero, hz⟩
      have gP := σ.gluing .c0t .c0s yP hP0 hPs
      have gM := σ.gluing .c0t .c0s yM hM0 hMs
      rw [h0t_eq, h0s_eq, evalCoordsY_quad, evalCoordsY_quad] at gP gM
      simp only [yP, yM, chartCoordsF4, chartCoordY, lineBundleTriv, invNZ, Units.mk0, inv_one,
        one_pow, one_zpow, mul_one, one_mul] at gP gM
      have hre : aeval ![x, z⁻¹] q0s.re * z ^ p = aeval ![x, z] q0t.re := by
        have h2 : (2 : ℂ) * (aeval ![x, z⁻¹] q0s.re * z ^ p) = (2 : ℂ) * aeval ![x, z] q0t.re := by
          linear_combination -(gP + gM)
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
      have him : aeval ![x, z⁻¹] q0s.im * (z⁻¹ ^ 2 * z ^ p) = aeval ![x, z] q0t.im := by
        have h2 : (2 : ℂ) * yv * (aeval ![x, z⁻¹] q0s.im * (z⁻¹ ^ 2 * z ^ p)) =
            (2 : ℂ) * yv * aeval ![x, z] q0t.im := by
          linear_combination -(gP - gM)
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hy0) h2
      refine ⟨?_, ?_⟩
      · calc
          aeval ![x, z⁻¹] q0s.re = z ^ (-p) * (aeval ![x, z⁻¹] q0s.re * z ^ p) := by
            rw [← mul_assoc, mul_comm (z ^ (-p)), mul_assoc, ← zpow_add₀ hz]; simp
          _ = z ^ (-p) * aeval ![x, z] q0t.re := by rw [hre]
      · have hz2 : z⁻¹ ^ 2 * z ^ p = z ^ (p - 2) := by
          have : -((2 : ℕ) : ℤ) + p = p - 2 := by omega
          rw [inv_pow_eq_zpow_neg, ← zpow_add₀ hz, this]
        rw [hz2] at him
        calc
          aeval ![x, z⁻¹] q0s.im = z ^ (-(p - 2)) * (aeval ![x, z⁻¹] q0s.im * z ^ (p - 2)) := by
            rw [← mul_assoc, mul_comm (z ^ (-(p - 2))), mul_assoc, ← zpow_add₀ hz]; simp
          _ = z ^ (-(p - 2)) * aeval ![x, z] q0t.im := by rw [him]
    have htorus_1t : ∀ x z : ℂ, x ≠ 0 → z ≠ 0 → 1 - z ^ 3 * (1 + x ^ 12) ≠ 0 →
        aeval ![x⁻¹, x ^ 4 * z] q1t.re = x ^ (4 * p - q) * aeval ![x, z] q0t.re ∧
        aeval ![x⁻¹, x ^ 4 * z] q1t.im = x ^ (4 * (p - 2) - (q - 6)) * aeval ![x, z] q0t.im := by
      intro x z hx hz hb
      obtain ⟨yv, hyv⟩ := IsAlgClosed.exists_pow_nat_eq (z * (1 - z ^ 3 * (1 + x ^ 12))) zero_lt_two
      have hy0 : yv ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hyv
        exact mul_ne_zero hz hb hyv.symm
      let yP : AdmissibleY := ⟨1, x, z, 1, yv, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hyv⟩
      let yM : AdmissibleY := ⟨1, x, z, 1, -yv, Or.inl one_ne_zero, Or.inr one_ne_zero, by simpa using hyv⟩
      have hP0 : inChartCoords .c0t yP.u0 yP.u1 yP.s yP.t := ⟨one_ne_zero, one_ne_zero⟩
      have hM0 : inChartCoords .c0t yM.u0 yM.u1 yM.s yM.t := ⟨one_ne_zero, one_ne_zero⟩
      have hP1 : inChartCoords .c1t yP.u0 yP.u1 yP.s yP.t := ⟨hx, one_ne_zero⟩
      have hM1 : inChartCoords .c1t yM.u0 yM.u1 yM.s yM.t := ⟨hx, one_ne_zero⟩
      have gP := σ.gluing .c0t .c1t yP hP0 hP1
      have gM := σ.gluing .c0t .c1t yM hM0 hM1
      rw [h0t_eq, h1t_eq, evalCoordsY_quad, evalCoordsY_quad] at gP gM
      simp only [yP, yM, chartCoordsF4, chartCoordY, lineBundleTriv, invNZ, Units.mk0, inv_one,
        one_pow, one_zpow, mul_one, one_mul] at gP gM
      have hre : aeval ![x⁻¹, x ^ 4 * z] q1t.re * x ^ (q - 4 * p) = aeval ![x, z] q0t.re := by
        have h2 : (2 : ℂ) * (aeval ![x⁻¹, x ^ 4 * z] q1t.re * x ^ (q - 4 * p)) =
            (2 : ℂ) * aeval ![x, z] q0t.re := by
          linear_combination -(gP + gM)
        exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
      have him : aeval ![x⁻¹, x ^ 4 * z] q1t.im * (x ^ 2 * x ^ (q - 4 * p)) = aeval ![x, z] q0t.im := by
        have h2 : (2 : ℂ) * yv * (aeval ![x⁻¹, x ^ 4 * z] q1t.im * (x ^ 2 * x ^ (q - 4 * p))) =
            (2 : ℂ) * yv * aeval ![x, z] q0t.im := by
          linear_combination -(gP - gM)
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hy0) h2
      refine ⟨?_, ?_⟩
      · have hexp : (4 * p - q) + (q - 4 * p) = 0 := by omega
        calc
          aeval ![x⁻¹, x ^ 4 * z] q1t.re =
              x ^ (4 * p - q) * (aeval ![x⁻¹, x ^ 4 * z] q1t.re * x ^ (q - 4 * p)) := by
            rw [← mul_assoc, mul_comm (x ^ (4 * p - q)), mul_assoc, ← zpow_add₀ hx, hexp, zpow_zero, mul_one]
          _ = x ^ (4 * p - q) * aeval ![x, z] q0t.re := by rw [hre]
      · have hx2 : x ^ 2 * x ^ (q - 4 * p) = x ^ ((q - 6) - 4 * (p - 2)) := by
          have : ((2 : ℕ) : ℤ) + (q - 4 * p) = (q - 6) - 4 * (p - 2) := by omega
          rw [← zpow_natCast x 2, ← zpow_add₀ hx, this]
        rw [hx2] at him
        have hexp : (4 * (p - 2) - (q - 6)) + ((q - 6) - 4 * (p - 2)) = 0 := by omega
        calc
          aeval ![x⁻¹, x ^ 4 * z] q1t.im =
              x ^ (4 * (p - 2) - (q - 6)) *
                (aeval ![x⁻¹, x ^ 4 * z] q1t.im * x ^ ((q - 6) - 4 * (p - 2))) := by
            rw [← mul_assoc, mul_comm (x ^ (4 * (p - 2) - (q - 6))), mul_assoc, ← zpow_add₀ hx,
              hexp, zpow_zero, mul_one]
          _ = x ^ (4 * (p - 2) - (q - 6)) * aeval ![x, z] q0t.im := by rw [him]
    obtain ⟨F, hFhom, hF0t⟩ := cox_lift_of_torus_relations p q q0t.re q1t.re q0s.re
      (torus_ext_0s q0t.re q0s.re (-p) fun x z hx hz hb => (htorus_0s x z hx hz hb).1)
      (torus_ext_1t q0t.re q1t.re (4 * p - q) fun x z hx hz hb => (htorus_1t x z hx hz hb).1)
    obtain ⟨G, hGhom, hG0t⟩ := cox_lift_of_torus_relations (p - 2) (q - 6) q0t.im q1t.im q0s.im
      (torus_ext_0s q0t.im q0s.im (-(p - 2)) fun x z hx hz hb => (htorus_0s x z hx hz hb).2)
      (torus_ext_1t q0t.im q1t.im (4 * (p - 2) - (q - 6)) fun x z hx hz hb => (htorus_1t x z hx hz hb).2)
    let σ' := sectionOfCoxY F G hFhom hGhom
    have hσ_eq : σ = σ' := by
      have hsec0t : σ.sec .c0t = σ'.sec .c0t := by
        simp only [σ', sectionOfCoxY, hF0t, hG0t, ← h0t_eq]
      cases σ with
      | mk s g =>
        cases hσ' : σ' with
        | mk s' g' =>
          rw [hσ'] at hsec0t
          congr 1
          funext c
          rw [← sub_eq_zero]
          apply ringY_eq_zero_of_overlap_zero c
          intro y hc h0
          rw [map_sub, sub_eq_zero]
          have e1 := g .c0t c y h0 hc
          have e2 := g' .c0t c y h0 hc
          have h0eq : evalCoordsY .c0t y h0 (s .c0t) = evalCoordsY .c0t y h0 (s' .c0t) :=
            congrArg (evalCoordsY .c0t y h0) hsec0t
          exact mul_right_cancel₀ (lineBundleTriv_ne_zero p q c hc)
            (e1.symm.trans (by rw [h0eq]; exact e2))
    refine ⟨(F, G), ?_, ?_⟩
    · rw [hσ_eq]; exact represents_sectionOfCoxY F G hFhom hGhom
    · rintro ⟨F', G'⟩ hrep
      have h1 : RepresentsSectionY p q σ F G := hσ_eq ▸ represents_sectionOfCoxY F G hFhom hGhom
      rcases huniq_FG hrep h1 with ⟨rfl, rfl⟩
      rfl
  · intro F G hF hG
    exact ⟨sectionOfCoxY F G hF hG, represents_sectionOfCoxY F G hF hG,
      fun σ' hrep => huniq_sec hrep (represents_sectionOfCoxY F G hF hG)⟩

/-- Helper: homogeneity of a single Cox monomial u0^i * u1^j * s^k * t^l. -/
lemma isCoxHomog_monomial (i j k l : ℕ) (p q : ℤ)
    (hp : (k : ℤ) + l = p) (hq : (i : ℤ) + j + 4 * l = q) :
    IsCoxHomog p q (X (0 : Fin 4) ^ i * X 1 ^ j * X 2 ^ k * X 3 ^ l) := by
  intro e he
  have hmon : X (0 : Fin 4) ^ i * X 1 ^ j * X 2 ^ k * X 3 ^ l =
      monomial (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k + Finsupp.single 3 l) (1 : ℂ) := by
    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul]
  rw [hmon, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
  subst he
  simp only [coxMonomialDeg, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
    add_zero, zero_add, Prod.mk.injEq]
  exact ⟨hp, hq⟩

lemma isCoxHomog_zero (p q : ℤ) : IsCoxHomog p q 0 := by
  intro e he; simp at he

/-- Basepoint-freeness of pi_X^* O(p, q) whenever 0 <= p and 4 p <= q. -/
lemma baseLocusX_eq_empty_of_le (p q : ℤ) (hp : 0 ≤ p) (h4 : 4 * p ≤ q) :
    baseLocusX p q = ∅ := by
  ext pt
  refine Quotient.inductionOn pt fun x => ?_
  change (∀ σ : GlobalSectionX p q, VanishesAtX σ (Quotient.mk setoidX x)) ↔ False
  rw [iff_false]
  intro hvan
  have hq : 0 ≤ q := by omega
  let P := p.toNat
  let Q := q.toNat
  let R := (q - 4 * p).toNat
  have hP : (P : ℤ) = p := Int.toNat_of_nonneg hp
  have hQ : (Q : ℤ) = q := Int.toNat_of_nonneg hq
  have hR : (R : ℤ) = q - 4 * p := Int.toNat_of_nonneg (by omega)
  have htest : ∀ (F : CoxRing) (hF : IsCoxHomog p q F) (c : Chart)
      (hc : inChartCoords c x.u0 x.u1 x.s x.t),
      aeval ![x.u0, x.u1, x.s, x.t] F = 0 := by
    intro F hF c hc
    let σ := sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)
    have h0 := hvan σ c hc
    change evalCoordsX c x hc (σ.sec c) = 0 at h0
    have hrep := (represents_sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)).2.2 c x hc
    change evalCoordsX c x hc (σ.sec c) * _ = _ at hrep
    rw [h0, zero_mul] at hrep
    simp only [map_zero, zero_mul, add_zero] at hrep
    exact hrep.symm
  rcases x.hu with hu0 | hu1 <;> rcases x.hst with hs | ht
  · have h := htest (X 0 ^ Q * X 1 ^ 0 * X 2 ^ P * X 3 ^ 0)
      (isCoxHomog_monomial Q 0 P 0 p q (by omega) (by omega)) .c0s ⟨hu0, hs⟩
    simp [hu0, hs] at h
  · have h := htest (X 0 ^ R * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ P)
      (isCoxHomog_monomial R 0 0 P p q (by omega) (by omega)) .c0t ⟨hu0, ht⟩
    simp [hu0, ht] at h
  · have h := htest (X 0 ^ 0 * X 1 ^ Q * X 2 ^ P * X 3 ^ 0)
      (isCoxHomog_monomial 0 Q P 0 p q (by omega) (by omega)) .c1s ⟨hu1, hs⟩
    simp [hu1, hs] at h
  · have h := htest (X 0 ^ 0 * X 1 ^ R * X 2 ^ 0 * X 3 ^ P)
      (isCoxHomog_monomial 0 R 0 P p q (by omega) (by omega)) .c1t ⟨hu1, ht⟩
    simp [hu1, ht] at h

/-- Basepoint-freeness of pi_Y^* O(p, q) whenever 0 <= p and 4 p <= q. -/
lemma baseLocusY_eq_empty_of_le (p q : ℤ) (hp : 0 ≤ p) (h4 : 4 * p ≤ q) :
    baseLocusY p q = ∅ := by
  ext pt
  refine Quotient.inductionOn pt fun y => ?_
  change (∀ σ : GlobalSectionY p q, VanishesAtY σ (Quotient.mk setoidY y)) ↔ False
  rw [iff_false]
  intro hvan
  have hq : 0 ≤ q := by omega
  let P := p.toNat
  let Q := q.toNat
  let R := (q - 4 * p).toNat
  have hP : (P : ℤ) = p := Int.toNat_of_nonneg hp
  have hQ : (Q : ℤ) = q := Int.toNat_of_nonneg hq
  have hR : (R : ℤ) = q - 4 * p := Int.toNat_of_nonneg (by omega)
  have htest : ∀ (F : CoxRing) (hF : IsCoxHomog p q F) (c : Chart)
      (hc : inChartCoords c y.u0 y.u1 y.s y.t),
      aeval ![y.u0, y.u1, y.s, y.t] F = 0 := by
    intro F hF c hc
    let σ := sectionOfCoxY F 0 hF (isCoxHomog_zero _ _)
    have h0 := hvan σ c hc
    change evalCoordsY c y hc (σ.sec c) = 0 at h0
    have hrep := (represents_sectionOfCoxY F 0 hF (isCoxHomog_zero _ _)).2.2 c y hc
    change evalCoordsY c y hc (σ.sec c) * _ = _ at hrep
    rw [h0, zero_mul] at hrep
    simp only [map_zero, zero_mul, add_zero] at hrep
    exact hrep.symm
  rcases y.hu with hu0 | hu1 <;> rcases y.hst with hs | ht
  · have h := htest (X 0 ^ Q * X 1 ^ 0 * X 2 ^ P * X 3 ^ 0)
      (isCoxHomog_monomial Q 0 P 0 p q (by omega) (by omega)) .c0s ⟨hu0, hs⟩
    simp [hu0, hs] at h
  · have h := htest (X 0 ^ R * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ P)
      (isCoxHomog_monomial R 0 0 P p q (by omega) (by omega)) .c0t ⟨hu0, ht⟩
    simp [hu0, ht] at h
  · have h := htest (X 0 ^ 0 * X 1 ^ Q * X 2 ^ P * X 3 ^ 0)
      (isCoxHomog_monomial 0 Q P 0 p q (by omega) (by omega)) .c1s ⟨hu1, hs⟩
    simp [hu1, hs] at h
  · have h := htest (X 0 ^ 0 * X 1 ^ R * X 2 ^ 0 * X 3 ^ P)
      (isCoxHomog_monomial 0 R 0 P p q (by omega) (by omega)) .c1t ⟨hu1, ht⟩
    simp [hu1, ht] at h

/-- Ampleness certificate for 3 pi_X^* H = pi_X^* (3, 15) on X. -/
lemma ample_X_3_15 :
    baseLocusX 3 15 = ∅ ∧
    ∀ c : Chart, ∃ σ0 σx σz σw : GlobalSectionX 3 15,
      σ0.sec c = 1 ∧
      σx.sec c = Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 0) ∧
      σz.sec c = Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 1) ∧
      σw.sec c = Ideal.Quotient.mk (Ideal.span ({eqX c} : Set P3)) (X 2) := by
  refine ⟨baseLocusX_eq_empty_of_le 3 15 (by omega) (by omega), fun c => ?_⟩
  cases c with
  | c0t =>
    refine ⟨sectionOfCoxX (X 0 ^ 3 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 3) 0
              (isCoxHomog_monomial 3 0 0 3 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX (X 0 ^ 2 * X 1 ^ 1 * X 2 ^ 0 * X 3 ^ 3) 0
              (isCoxHomog_monomial 2 1 0 3 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX (X 0 ^ 7 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 2) 0
              (isCoxHomog_monomial 7 0 1 2 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX 0 (X 0 ^ 9 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 0)
              (isCoxHomog_zero _ _) (isCoxHomog_monomial 9 0 0 0 0 9 (by omega) (by omega)),
            ?_, ?_, ?_, ?_⟩ <;>
      simp [sectionOfCoxX, dehomogCox, liftP2]
  | c1t =>
    refine ⟨sectionOfCoxX (X 0 ^ 0 * X 1 ^ 3 * X 2 ^ 0 * X 3 ^ 3) 0
              (isCoxHomog_monomial 0 3 0 3 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX (X 0 ^ 1 * X 1 ^ 2 * X 2 ^ 0 * X 3 ^ 3) 0
              (isCoxHomog_monomial 1 2 0 3 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX (X 0 ^ 0 * X 1 ^ 7 * X 2 ^ 1 * X 3 ^ 2) 0
              (isCoxHomog_monomial 0 7 1 2 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX 0 (X 0 ^ 0 * X 1 ^ 9 * X 2 ^ 0 * X 3 ^ 0)
              (isCoxHomog_zero _ _) (isCoxHomog_monomial 0 9 0 0 0 9 (by omega) (by omega)),
            ?_, ?_, ?_, ?_⟩ <;>
      simp [sectionOfCoxX, dehomogCox, liftP2]
  | c0s =>
    refine ⟨sectionOfCoxX (X 0 ^ 15 * X 1 ^ 0 * X 2 ^ 3 * X 3 ^ 0) 0
              (isCoxHomog_monomial 15 0 3 0 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX (X 0 ^ 14 * X 1 ^ 1 * X 2 ^ 3 * X 3 ^ 0) 0
              (isCoxHomog_monomial 14 1 3 0 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX (X 0 ^ 11 * X 1 ^ 0 * X 2 ^ 2 * X 3 ^ 1) 0
              (isCoxHomog_monomial 11 0 2 1 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX 0 (X 0 ^ 9 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 0)
              (isCoxHomog_zero _ _) (isCoxHomog_monomial 9 0 0 0 0 9 (by omega) (by omega)),
            ?_, ?_, ?_, ?_⟩ <;>
      simp [sectionOfCoxX, dehomogCox, liftP2]
  | c1s =>
    refine ⟨sectionOfCoxX (X 0 ^ 0 * X 1 ^ 15 * X 2 ^ 3 * X 3 ^ 0) 0
              (isCoxHomog_monomial 0 15 3 0 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX (X 0 ^ 1 * X 1 ^ 14 * X 2 ^ 3 * X 3 ^ 0) 0
              (isCoxHomog_monomial 1 14 3 0 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX (X 0 ^ 0 * X 1 ^ 11 * X 2 ^ 2 * X 3 ^ 1) 0
              (isCoxHomog_monomial 0 11 2 1 3 15 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxX 0 (X 0 ^ 0 * X 1 ^ 9 * X 2 ^ 0 * X 3 ^ 0)
              (isCoxHomog_zero _ _) (isCoxHomog_monomial 0 9 0 0 0 9 (by omega) (by omega)),
            ?_, ?_, ?_, ?_⟩ <;>
      simp [sectionOfCoxX, dehomogCox, liftP2]

/-- Ampleness certificate for 2 pi_Y^* H = pi_Y^* (2, 10) on Y. -/
lemma ample_Y_2_10 :
    baseLocusY 2 10 = ∅ ∧
    ∀ c : Chart, ∃ σ0 σx σz σy : GlobalSectionY 2 10,
      σ0.sec c = 1 ∧
      σx.sec c = Ideal.Quotient.mk (Ideal.span ({eqY c} : Set P3)) (X 0) ∧
      σz.sec c = Ideal.Quotient.mk (Ideal.span ({eqY c} : Set P3)) (X 1) ∧
      σy.sec c = Ideal.Quotient.mk (Ideal.span ({eqY c} : Set P3)) (X 2) := by
  refine ⟨baseLocusY_eq_empty_of_le 2 10 (by omega) (by omega), fun c => ?_⟩
  cases c with
  | c0t =>
    refine ⟨sectionOfCoxY (X 0 ^ 2 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 2) 0
              (isCoxHomog_monomial 2 0 0 2 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY (X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 0 * X 3 ^ 2) 0
              (isCoxHomog_monomial 1 1 0 2 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY (X 0 ^ 6 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 1) 0
              (isCoxHomog_monomial 6 0 1 1 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY 0 (X 0 ^ 4 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 0)
              (isCoxHomog_zero _ _) (isCoxHomog_monomial 4 0 0 0 0 4 (by omega) (by omega)),
            ?_, ?_, ?_, ?_⟩ <;>
      simp [sectionOfCoxY, dehomogCox, liftP2]
  | c1t =>
    refine ⟨sectionOfCoxY (X 0 ^ 0 * X 1 ^ 2 * X 2 ^ 0 * X 3 ^ 2) 0
              (isCoxHomog_monomial 0 2 0 2 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY (X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 0 * X 3 ^ 2) 0
              (isCoxHomog_monomial 1 1 0 2 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY (X 0 ^ 0 * X 1 ^ 6 * X 2 ^ 1 * X 3 ^ 1) 0
              (isCoxHomog_monomial 0 6 1 1 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY 0 (X 0 ^ 0 * X 1 ^ 4 * X 2 ^ 0 * X 3 ^ 0)
              (isCoxHomog_zero _ _) (isCoxHomog_monomial 0 4 0 0 0 4 (by omega) (by omega)),
            ?_, ?_, ?_, ?_⟩ <;>
      simp [sectionOfCoxY, dehomogCox, liftP2]
  | c0s =>
    refine ⟨sectionOfCoxY (X 0 ^ 10 * X 1 ^ 0 * X 2 ^ 2 * X 3 ^ 0) 0
              (isCoxHomog_monomial 10 0 2 0 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY (X 0 ^ 9 * X 1 ^ 1 * X 2 ^ 2 * X 3 ^ 0) 0
              (isCoxHomog_monomial 9 1 2 0 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY (X 0 ^ 6 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 1) 0
              (isCoxHomog_monomial 6 0 1 1 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY 0 (X 0 ^ 4 * X 1 ^ 0 * X 2 ^ 0 * X 3 ^ 0)
              (isCoxHomog_zero _ _) (isCoxHomog_monomial 4 0 0 0 0 4 (by omega) (by omega)),
            ?_, ?_, ?_, ?_⟩ <;>
      simp [sectionOfCoxY, dehomogCox, liftP2]
  | c1s =>
    refine ⟨sectionOfCoxY (X 0 ^ 0 * X 1 ^ 10 * X 2 ^ 2 * X 3 ^ 0) 0
              (isCoxHomog_monomial 0 10 2 0 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY (X 0 ^ 1 * X 1 ^ 9 * X 2 ^ 2 * X 3 ^ 0) 0
              (isCoxHomog_monomial 1 9 2 0 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY (X 0 ^ 0 * X 1 ^ 6 * X 2 ^ 1 * X 3 ^ 1) 0
              (isCoxHomog_monomial 0 6 1 1 2 10 (by omega) (by omega)) (isCoxHomog_zero _ _),
            sectionOfCoxY 0 (X 0 ^ 0 * X 1 ^ 4 * X 2 ^ 0 * X 3 ^ 0)
              (isCoxHomog_zero _ _) (isCoxHomog_monomial 0 4 0 0 0 4 (by omega) (by omega)),
            ?_, ?_, ?_, ?_⟩ <;>
      simp [sectionOfCoxY, dehomogCox, liftP2]

/-- Core vanishing lemma: every Cox polynomial of bidegree (P, Q) with 4 P > Q vanishes along s = 0. -/
lemma cox_vanishes_on_S_of_gt {P Q : ℤ} {F : CoxRing} (hF : IsCoxHomog P Q F) (hgt : Q < 4 * P)
    (u0 u1 t : ℂ) : aeval ![u0, u1, 0, t] F = 0 := by
  rw [MvPolynomial.as_sum F, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  have hdeg := hF e he
  simp only [coxMonomialDeg, Prod.mk.injEq] at hdeg
  have he2 : 1 ≤ e 2 := by omega
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_pow (by omega : e 2 ≠ 0), mul_zero, zero_mul]

/-- Base locus of pi_X^* O(P, Q) equals singularCurveX whenever 0 <= P, 0 <= Q, and Q < 4 P. -/
lemma baseLocusX_eq_singular_of_gt (P Q : ℤ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hgt : Q < 4 * P) :
    baseLocusX P Q = singularCurveX := by
  ext pt
  refine Quotient.inductionOn pt fun x => ?_
  simp only [baseLocusX, singularCurveX]
  constructor
  · intro hvan
    by_contra hns
    have hs : x.s ≠ 0 := by
      intro hs0
      have hw0 : x.w = 0 := by have h := x.heq; rw [hs0] at h; simpa using h
      exact hns ⟨hs0, hw0⟩
    let Pn := P.toNat; let Qn := Q.toNat
    have hPn : (Pn : ℤ) = P := Int.toNat_of_nonneg hP
    have hQn : (Qn : ℤ) = Q := Int.toNat_of_nonneg hQ
    rcases x.hu with hu0 | hu1
    · let F : CoxRing := X 0 ^ Qn * X 1 ^ 0 * X 2 ^ Pn * X 3 ^ 0
      have hF : IsCoxHomog P Q F := isCoxHomog_monomial Qn 0 Pn 0 P Q (by omega) (by omega)
      let σ := sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)
      have h0 := hvan σ .c0s ⟨hu0, hs⟩
      change evalCoordsX .c0s x ⟨hu0, hs⟩ (σ.sec .c0s) = 0 at h0
      have hrep := (represents_sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)).2.2 .c0s x ⟨hu0, hs⟩
      change evalCoordsX .c0s x ⟨hu0, hs⟩ (σ.sec .c0s) * _ = _ at hrep
      rw [h0, zero_mul] at hrep
      simp only [map_zero, zero_mul, add_zero, F, map_mul, map_pow, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, pow_zero, mul_one] at hrep
      exact mul_ne_zero (pow_ne_zero Qn hu0) (pow_ne_zero Pn hs) hrep.symm
    · let F : CoxRing := X 0 ^ 0 * X 1 ^ Qn * X 2 ^ Pn * X 3 ^ 0
      have hF : IsCoxHomog P Q F := isCoxHomog_monomial 0 Qn Pn 0 P Q (by omega) (by omega)
      let σ := sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)
      have h0 := hvan σ .c1s ⟨hu1, hs⟩
      change evalCoordsX .c1s x ⟨hu1, hs⟩ (σ.sec .c1s) = 0 at h0
      have hrep := (represents_sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)).2.2 .c1s x ⟨hu1, hs⟩
      change evalCoordsX .c1s x ⟨hu1, hs⟩ (σ.sec .c1s) * _ = _ at hrep
      rw [h0, zero_mul] at hrep
      simp only [map_zero, zero_mul, add_zero, F, map_mul, map_pow, aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, pow_zero, one_mul, mul_one] at hrep
      exact mul_ne_zero (pow_ne_zero Qn hu1) (pow_ne_zero Pn hs) hrep.symm
  · rintro ⟨hs, hw⟩ σ c hc
    obtain ⟨⟨F, G⟩, hrep, _⟩ := (classify_GlobalSectionX P Q).1 σ
    have hc' : inChartCoords c x.u0 x.u1 x.s x.t := hc
    change evalCoordsX c x hc' (σ.sec c) = 0
    have hev := hrep.2.2 c x hc'
    have htriv := lineBundleTriv_ne_zero P Q c hc'
    have h0 : aeval ![x.u0, x.u1, x.s, x.t] F + aeval ![x.u0, x.u1, x.s, x.t] G * x.w = 0 := by
      rw [hs, hw, mul_zero, add_zero, cox_vanishes_on_S_of_gt hrep.1 hgt]
    rw [h0] at hev
    exact (mul_eq_zero.mp hev).resolve_right htriv

lemma stableBaseLocusX_eq_of_gt (P Q : ℤ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hgt : Q < 4 * P) :
    stableBaseLocusX P Q = nonNormalLocusX := by
  rw [nonNormalLocusX_eq_singularCurveX]
  ext pt
  simp only [stableBaseLocusX, Set.mem_iInter]
  constructor
  · intro h
    have h1 := h 1
    simpa [baseLocusX_eq_singular_of_gt P Q hP hQ hgt] using h1
  · intro h k
    have hk : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr k.pos
    rw [baseLocusX_eq_singular_of_gt ((k : ℤ) * P) ((k : ℤ) * Q)
      (mul_nonneg hk.le hP) (mul_nonneg hk.le hQ) (by nlinarith)]
    exact h

lemma stableBaseLocusX_eq_empty_of_le (P Q : ℤ) (hP : 0 ≤ P) (h4 : 4 * P ≤ Q) :
    stableBaseLocusX P Q = ∅ := by
  ext pt
  simp only [stableBaseLocusX, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨1, ?_⟩
  simp [baseLocusX_eq_empty_of_le P Q hP h4]

lemma stableBaseLocusY_eq_empty_of_le (P Q : ℤ) (hP : 0 ≤ P) (h4 : 4 * P ≤ Q) :
    stableBaseLocusY P Q = ∅ := by
  ext pt
  simp only [stableBaseLocusY, Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨1, ?_⟩
  simp [baseLocusY_eq_empty_of_le P Q hP h4]

/-- Effectiveness and pseudo-effectiveness of K_X = pi_X^* (1, 0). -/
lemma canonical_effective_X :
    ∃ σK : GlobalSectionX 1 0, ∃ pt : PointX, ¬ VanishesAtX σK pt := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((1 : ℂ) ^ 3 * (0 ^ 3 - 1 ^ 3 * (1 ^ 12 + 0 ^ 12))) zero_lt_two
  let x1 : AdmissibleX := ⟨1, 0, 1, 0, w, Or.inl one_ne_zero, Or.inl one_ne_zero, hw⟩
  let F : CoxRing := X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 1 * X 3 ^ 0
  have hF : IsCoxHomog 1 0 F := isCoxHomog_monomial 0 0 1 0 1 0 (by omega) (by omega)
  let σK := sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)
  refine ⟨σK, Quotient.mk setoidX x1, fun hvan => ?_⟩
  have h0 := hvan .c0s ⟨one_ne_zero, one_ne_zero⟩
  change evalCoordsX .c0s x1 ⟨one_ne_zero, one_ne_zero⟩ (σK.sec .c0s) = 0 at h0
  have hrep := (represents_sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)).2.2 .c0s x1 ⟨one_ne_zero, one_ne_zero⟩
  change evalCoordsX .c0s x1 ⟨one_ne_zero, one_ne_zero⟩ (σK.sec .c0s) * _ = _ at hrep
  rw [h0, zero_mul] at hrep
  simp [F, x1] at hrep

lemma canonical_psef_X (a b : ℤ) (hA : IsAmpleF4 a b) (m n : ℕ+) :
    ∃ σ : GlobalSectionX ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b),
      ∃ pt : PointX, ¬ VanishesAtX σ pt := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((1 : ℂ) ^ 3 * (0 ^ 3 - 1 ^ 3 * (1 ^ 12 + 0 ^ 12))) zero_lt_two
  let x1 : AdmissibleX := ⟨1, 0, 1, 0, w, Or.inl one_ne_zero, Or.inl one_ne_zero, hw⟩
  have hm : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr m.pos
  have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr n.pos
  have hP : 0 ≤ (m : ℤ) + (n : ℤ) * a := by nlinarith [hA.1]
  have hQ : 0 ≤ (n : ℤ) * b := by nlinarith [hA.1, hA.2]
  let P := ((m : ℤ) + (n : ℤ) * a).toNat
  let Q := ((n : ℤ) * b).toNat
  have hP' : (P : ℤ) = (m : ℤ) + (n : ℤ) * a := Int.toNat_of_nonneg hP
  have hQ' : (Q : ℤ) = (n : ℤ) * b := Int.toNat_of_nonneg hQ
  let F : CoxRing := X 0 ^ Q * X 1 ^ 0 * X 2 ^ P * X 3 ^ 0
  have hF : IsCoxHomog ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b) F :=
    isCoxHomog_monomial Q 0 P 0 _ _ (by omega) (by omega)
  let σ := sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)
  refine ⟨σ, Quotient.mk setoidX x1, fun hvan => ?_⟩
  have h0 := hvan .c0s ⟨one_ne_zero, one_ne_zero⟩
  change evalCoordsX .c0s x1 ⟨one_ne_zero, one_ne_zero⟩ (σ.sec .c0s) = 0 at h0
  have hrep := (represents_sectionOfCoxX F 0 hF (isCoxHomog_zero _ _)).2.2 .c0s x1 ⟨one_ne_zero, one_ne_zero⟩
  change evalCoordsX .c0s x1 ⟨one_ne_zero, one_ne_zero⟩ (σ.sec .c0s) * _ = _ at hrep
  rw [h0, zero_mul] at hrep
  simp [F, x1] at hrep

/-- Exact stable base loci for every ample class A = (a, b) and every m, n > 0. -/
lemma stableBaseLocus_all_twists (a b : ℤ) (hA : IsAmpleF4 a b) (m n : ℕ+) :
    (((n : ℤ) * (b - 4 * a) < 4 * (m : ℤ) →
        stableBaseLocusX ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b) = nonNormalLocusX) ∧
     (4 * (m : ℤ) ≤ (n : ℤ) * (b - 4 * a) →
        baseLocusX ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b) = ∅ ∧
        stableBaseLocusX ((m : ℤ) + (n : ℤ) * a) ((n : ℤ) * b) = ∅)) ∧
    (baseLocusY ((n : ℤ) * a) ((n : ℤ) * b) = ∅ ∧
     stableBaseLocusY ((n : ℤ) * a) ((n : ℤ) * b) = ∅) := by
  have hm : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr m.pos
  have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr n.pos
  have hP : 0 ≤ (m : ℤ) + (n : ℤ) * a := by nlinarith [hA.1]
  have hQ : 0 ≤ (n : ℤ) * b := by nlinarith [hA.1, hA.2]
  have hPY : 0 ≤ (n : ℤ) * a := by nlinarith [hA.1]
  have h4Y : 4 * ((n : ℤ) * a) ≤ (n : ℤ) * b := by nlinarith [hA.2]
  refine ⟨⟨fun hlt => stableBaseLocusX_eq_of_gt _ _ hP hQ (by linarith),
           fun hle => ⟨baseLocusX_eq_empty_of_le _ _ hP (by linarith),
                       stableBaseLocusX_eq_empty_of_le _ _ hP (by linarith)⟩⟩,
          ⟨baseLocusY_eq_empty_of_le _ _ hPY h4Y,
           stableBaseLocusY_eq_empty_of_le _ _ hPY h4Y⟩⟩

lemma diminishedBaseLocus_eq (a b : ℤ) (hA : IsAmpleF4 a b) :
    diminishedBaseLocusX a b = nonNormalLocusX ∧ diminishedBaseLocusY a b = ∅ := by
  constructor
  · ext pt
    simp only [diminishedBaseLocusX, Set.mem_iUnion, mul_one, mul_zero, zero_add]
    constructor
    · rintro ⟨m, n, hpt⟩
      have ht := (stableBaseLocus_all_twists a b hA m n).1
      by_cases hlt : (n : ℤ) * (b - 4 * a) < 4 * (m : ℤ)
      · rwa [ht.1 hlt] at hpt
      · rw [(ht.2 (not_lt.mp hlt)).2] at hpt
        exact False.elim hpt
    · intro hpt
      have hpos : 0 < b - 4 * a := by linarith [hA.2]
      let m0 : ℕ+ := ⟨(b - 4 * a).toNat, by omega⟩
      refine ⟨m0, 1, ?_⟩
      have hm0 : (m0 : ℤ) = b - 4 * a := Int.toNat_of_nonneg hpos.le
      have hlt : ((1 : ℕ+) : ℤ) * (b - 4 * a) < 4 * (m0 : ℤ) := by
        simp only [PNat.val_ofNat, Nat.cast_one, one_mul, hm0]; linarith
      rw [(stableBaseLocus_all_twists a b hA m0 1).1.1 hlt]
      exact hpt
  · ext pt
    simp only [diminishedBaseLocusY, Set.mem_iUnion, mul_zero, zero_add,
      Set.mem_empty_iff_false, iff_false, not_exists]
    intro m n hpt
    rw [(stableBaseLocus_all_twists a b hA m n).2.2] at hpt
    exact hpt

lemma fullDiminishedBaseLocusX_eq : fullDiminishedBaseLocusX = nonNormalLocusX := by
  ext pt
  simp only [fullDiminishedBaseLocusX, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, b, hA, hpt⟩
    rwa [(diminishedBaseLocus_eq a b hA).1] at hpt
  · intro hpt
    have hH : IsAmpleF4 1 5 := ⟨by omega, by omega⟩
    refine ⟨1, 5, hH, ?_⟩
    rw [(diminishedBaseLocus_eq 1 5 hH).1]
    exact hpt

lemma fullDiminishedBaseLocusY_eq : fullDiminishedBaseLocusY = ∅ := by
  ext pt
  simp only [fullDiminishedBaseLocusY, Set.mem_iUnion, exists_prop,
    Set.mem_empty_iff_false, iff_false, not_exists]
  rintro a b ⟨hA, hpt⟩
  rw [(diminishedBaseLocus_eq a b hA).2] at hpt
  exact hpt

end

end Mo282201Proof

theorem OMA.solution : type_of% @OMA.S_mo_282201.main := by
  refine ⟨fun c => ⟨Mo282201Proof.isDomain_RingX c, Mo282201Proof.ringKrullDim_RingX c⟩,
    fun c => ⟨Mo282201Proof.isDomain_RingY c, Mo282201Proof.ringKrullDim_RingY c⟩,
    Mo282201Proof.branchPoly_smooth,
    Mo282201Proof.eqY_smooth,
    Mo282201Proof.isIntegrallyClosed_RingY,
    Mo282201Proof.normPullback_props,
    Mo282201Proof.normMap_compat,
    ⟨Mo282201Proof.not_isIntegrallyClosed_RingX_c0t, Mo282201Proof.not_isIntegrallyClosed_RingX_c0t⟩,
    Mo282201Proof.nonNormalLocusX_eq_singularCurveX,
    Mo282201Proof.nonNormalLocusX_nonempty,
    Mo282201Proof.conductorIdeal_eq,
    Mo282201Proof.kaehlerAnnihilator_T,
    Mo282201Proof.kaehlerAnnihilator_T,
    Mo282201Proof.kaehlerAnnihilator_S .c0s (Or.inl rfl),
    Mo282201Proof.kaehlerAnnihilator_S .c1s (Or.inr rfl),
    Mo282201Proof.conductorLocusY_eq,
    Mo282201Proof.kaehlerRamificationLocusY_eq,
    Mo282201Proof.normMap_preimage_nonNormalLocusX,
    Mo282201Proof.ramificationCurveY_nonempty,
    Mo282201Proof.canonical_cocycles_X,
    Mo282201Proof.canonical_cocycle_Y,
    Mo282201Proof.conductor_globalSectionY,
    Mo282201Proof.ample_X_3_15,
    Mo282201Proof.ample_Y_2_10,
    Mo282201Proof.classify_GlobalSectionX,
    Mo282201Proof.classify_GlobalSectionY,
    Mo282201Proof.canonical_effective_X,
    Mo282201Proof.canonical_psef_X,
    Mo282201Proof.stableBaseLocus_all_twists,
    fun m n => by
      have h := (Mo282201Proof.stableBaseLocus_all_twists 1 5 ⟨by omega, by omega⟩ m n).1
      simpa [mul_one, mul_comm (5 : ℤ)] using h,
    Mo282201Proof.diminishedBaseLocus_eq,
    Mo282201Proof.fullDiminishedBaseLocusX_eq,
    Mo282201Proof.fullDiminishedBaseLocusY_eq,
    by
      rw [Mo282201Proof.fullDiminishedBaseLocusY_eq]
      exact Mo282201Proof.ramificationCurveY_nonempty.ne_empty.symm,
    by
      rw [Mo282201Proof.fullDiminishedBaseLocusY_eq, Mo282201Proof.conductorLocusY_eq]
      exact Mo282201Proof.ramificationCurveY_nonempty.ne_empty.symm,
    by
      rw [Mo282201Proof.fullDiminishedBaseLocusY_eq, Mo282201Proof.kaehlerRamificationLocusY_eq]
      exact Mo282201Proof.ramificationCurveY_nonempty.ne_empty.symm⟩
