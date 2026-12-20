import OMAStatements.S_mo_132059

/-!
# Proof of mo-132059: Quantitative SL_3 shear transfer and local-global obstruction

We prove all parts of `OMA.S_mo_132059.main`:
1. Formal word inversion and the Steinberg commutator identity for elementary 3x3
   transvections give uniform compilation of every multivariate integer polynomial
   `P : MvPolynomial (Fin k) ℤ` into a `ShearWord k` evaluating to
   `Matrix.transvection 0 2 (MvPolynomial.aeval x P)` with determinant 1 in every
   commutative ring `R`.
2. Over any finite field `F`, the fixed-point set of `Matrix.transvection 0 2 a` acting
   on `Fin 3 → F` has cardinality `|F|^3` when `a = 0` and `|F|^2` when `a ≠ 0`.
3. Combining (1) and (2) with divisibility modulo `p` yields quantitative zero transfer on
   every finite set `S : Finset (Fin k → ℤ)` for all primes `p > S.sup |P(x)|`, and with
   `MvPolynomial.funext` + `Nat.exists_infinite_primes` yields the limiting universal
   identity transfer theorem.
4. For `P₀ = (X 0 ^ 2 - 2) * (X 0 ^ 2 - 3) * (X 0 ^ 2 - 6)`, `P₀` has no integer zero,
   while cyclicity of `Fˣ` shows that at least one of 2, 3, 6 is a square in every finite
   field `F`, producing a point where the permutation character equals `|F|^3`.
-/

namespace OMA.P_mo_132059

open OMA.S_mo_132059

/-- Formal negation of an atomic shear parameter. -/
private def negAtom {k : ℕ} : ShearAtom k → ShearAtom k
  | .const c => .const (-c)
  | .posVar m => .negVar m
  | .negVar m => .posVar m

private lemma evalAtom_negAtom {R : Type} [CommRing R] {k : ℕ}
    (x : Fin k → R) (a : ShearAtom k) :
    evalAtom x (negAtom a) = -evalAtom x a := by
  cases a <;> simp [negAtom, evalAtom]

/-- Formal inverse of a single elementary shear. -/
private def invShear {k : ℕ} (s : ElemShear k) : ElemShear k :=
  ⟨s.src, s.dst, s.ne, negAtom s.param⟩

/-- Formal inverse of a shear word. -/
private def invWord {k : ℕ} (w : ShearWord k) : ShearWord k :=
  w.reverse.map invShear

private lemma evalWord_nil (R : Type) [CommRing R] {k : ℕ} (x : Fin k → R) :
    evalWord R ([] : ShearWord k) x = 1 := by
  simp [evalWord]

private lemma evalWord_cons (R : Type) [CommRing R] {k : ℕ}
    (s : ElemShear k) (w : ShearWord k) (x : Fin k → R) :
    evalWord R (s :: w) x =
      Matrix.transvection s.src s.dst (evalAtom x s.param) * evalWord R w x := by
  simp [evalWord]

private lemma evalWord_append (R : Type) [CommRing R] {k : ℕ}
    (w₁ w₂ : ShearWord k) (x : Fin k → R) :
    evalWord R (w₁ ++ w₂) x = evalWord R w₁ x * evalWord R w₂ x := by
  simp [evalWord, List.map_append, List.prod_append]

private lemma evalWord_singleton (R : Type) [CommRing R] {k : ℕ}
    (s : ElemShear k) (x : Fin k → R) :
    evalWord R [s] x = Matrix.transvection s.src s.dst (evalAtom x s.param) := by
  simp [evalWord]

private lemma det_evalWord (R : Type) [CommRing R] {k : ℕ}
    (w : ShearWord k) (x : Fin k → R) :
    (evalWord R w x).det = 1 := by
  induction w with
  | nil =>
    simp [evalWord]
  | cons s w ih =>
    rw [evalWord_cons, Matrix.det_mul, Matrix.det_transvection_of_ne s.src s.dst s.ne, ih, one_mul]

private lemma evalWord_invWord_mul (R : Type) [CommRing R] {k : ℕ}
    (w : ShearWord k) (x : Fin k → R) :
    evalWord R (invWord w) x * evalWord R w x = 1 := by
  induction w with
  | nil =>
    simp [invWord, evalWord]
  | cons s w ih =>
    have hinv : invWord (s :: w) = invWord w ++ [invShear s] := by
      simp [invWord]
    rw [hinv, evalWord_append, evalWord_singleton, evalWord_cons]
    have hcancel :
        Matrix.transvection s.src s.dst (evalAtom x (invShear s).param) *
          Matrix.transvection s.src s.dst (evalAtom x s.param) = 1 := by
      change Matrix.transvection s.src s.dst (evalAtom x (negAtom s.param)) *
        Matrix.transvection s.src s.dst (evalAtom x s.param) = 1
      rw [evalAtom_negAtom, Matrix.transvection_mul_transvection_same s.src s.dst s.ne,
        neg_add_cancel, Matrix.transvection_zero]
    calc
      evalWord R (invWord w) x *
          Matrix.transvection s.src s.dst (evalAtom x (invShear s).param) *
          (Matrix.transvection s.src s.dst (evalAtom x s.param) * evalWord R w x)
          = evalWord R (invWord w) x *
              (Matrix.transvection s.src s.dst (evalAtom x (invShear s).param) *
                Matrix.transvection s.src s.dst (evalAtom x s.param)) *
              evalWord R w x := by
            simp only [mul_assoc]
      _ = evalWord R (invWord w) x * 1 * evalWord R w x := by rw [hcancel]
      _ = evalWord R (invWord w) x * evalWord R w x := by rw [mul_one]
      _ = 1 := ih

private lemma evalWord_invWord_of_eq (R : Type) [CommRing R] {k : ℕ}
    {w : ShearWord k} {x : Fin k → R} {i j : Fin 3} (hij : i ≠ j) {r : R}
    (hw : evalWord R w x = Matrix.transvection i j r) :
    evalWord R (invWord w) x = Matrix.transvection i j (-r) := by
  have h1 : evalWord R (invWord w) x * Matrix.transvection i j r = 1 := by
    rw [← hw, evalWord_invWord_mul]
  have h2 : Matrix.transvection i j r * Matrix.transvection i j (-r) = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
  calc
    evalWord R (invWord w) x
        = evalWord R (invWord w) x * 1 := (mul_one _).symm
    _ = evalWord R (invWord w) x *
          (Matrix.transvection i j r * Matrix.transvection i j (-r)) := by rw [h2]
    _ = (evalWord R (invWord w) x * Matrix.transvection i j r) *
          Matrix.transvection i j (-r) := by rw [mul_assoc]
    _ = 1 * Matrix.transvection i j (-r) := by rw [h1]
    _ = Matrix.transvection i j (-r) := one_mul _

/-- Steinberg commutator relation in SL_3(R):
`[E_{i,l}(a), E_{l,j}(b)] = E_{i,j}(a * b)` for pairwise distinct `i, j, l : Fin 3`. -/
private lemma transvection_commutator {R : Type} [CommRing R]
    {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hlj : l ≠ j) (a b : R) :
    Matrix.transvection i l a * Matrix.transvection l j b *
      Matrix.transvection i l (-a) * Matrix.transvection l j (-b) =
        Matrix.transvection i j (a * b) := by
  have h1 :
      Matrix.transvection i l a * Matrix.transvection l j b =
        1 + Matrix.single i l a + Matrix.single l j b + Matrix.single i j (a * b) := by
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one,
      Matrix.single_mul_single_same]
    abel
  have h2 :
      (1 + Matrix.single i l a + Matrix.single l j b + Matrix.single i j (a * b)) *
        Matrix.transvection i l (-a) =
        1 + Matrix.single l j b + Matrix.single i j (a * b) := by
    have hm1 : Matrix.single i l a * Matrix.single i l (-a) = 0 :=
      Matrix.single_mul_single_of_ne a i l i hil.symm (-a)
    have hm2 : Matrix.single l j b * Matrix.single i l (-a) = 0 :=
      Matrix.single_mul_single_of_ne b l j i hij.symm (-a)
    have hm3 : Matrix.single i j (a * b) * Matrix.single i l (-a) = 0 :=
      Matrix.single_mul_single_of_ne (a * b) i j i hij.symm (-a)
    have hzero : Matrix.single i l a + Matrix.single i l (-a) = (0 : Matrix (Fin 3) (Fin 3) R) := by
      rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one,
      hm1, hm2, hm3, add_zero]
    calc
      1 + Matrix.single i l a + Matrix.single l j b + Matrix.single i j (a * b) +
          Matrix.single i l (-a)
          = 1 + Matrix.single l j b + Matrix.single i j (a * b) +
              (Matrix.single i l a + Matrix.single i l (-a)) := by abel
      _ = 1 + Matrix.single l j b + Matrix.single i j (a * b) := by rw [hzero, add_zero]
  have h3 :
      (1 + Matrix.single l j b + Matrix.single i j (a * b)) *
        Matrix.transvection l j (-b) =
        Matrix.transvection i j (a * b) := by
    have hm1 : Matrix.single l j b * Matrix.single l j (-b) = 0 :=
      Matrix.single_mul_single_of_ne b l j l hlj.symm (-b)
    have hm2 : Matrix.single i j (a * b) * Matrix.single l j (-b) = 0 :=
      Matrix.single_mul_single_of_ne (a * b) i j l hlj.symm (-b)
    have hzero : Matrix.single l j b + Matrix.single l j (-b) = (0 : Matrix (Fin 3) (Fin 3) R) := by
      rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
    simp only [Matrix.transvection, Matrix.add_mul, Matrix.mul_add, one_mul, mul_one,
      hm1, hm2, add_zero]
    calc
      1 + Matrix.single l j b + Matrix.single i j (a * b) + Matrix.single l j (-b)
          = 1 + Matrix.single i j (a * b) +
              (Matrix.single l j b + Matrix.single l j (-b)) := by abel
      _ = 1 + Matrix.single i j (a * b) := by rw [hzero, add_zero]
  rw [h1, h2, h3]

private lemma exists_third_fin3 (i j : Fin 3) (hij : i ≠ j) :
    ∃ l : Fin 3, i ≠ l ∧ l ≠ j := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact absurd rfl hij
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact absurd rfl hij

/-- Uniform compilation of any multivariate integer polynomial into a 3-register shear word
targeting any off-diagonal entry `(i, j)`. -/
private lemma exists_shearWord {k : ℕ} (P : MvPolynomial (Fin k) ℤ) :
    ∀ (i j : Fin 3), i ≠ j →
      ∃ w : ShearWord k, ∀ (R : Type) [CommRing R] (x : Fin k → R),
        evalWord R w x = Matrix.transvection i j (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro i j hij
    refine ⟨[⟨i, j, hij, .const a⟩], fun R _ x => ?_⟩
    simp [evalWord, evalAtom]
  | add p q ihp ihq =>
    intro i j hij
    obtain ⟨wp, hwp⟩ := ihp i j hij
    obtain ⟨wq, hwq⟩ := ihq i j hij
    refine ⟨wp ++ wq, fun R _ x => ?_⟩
    rw [evalWord_append, hwp R x, hwq R x, Matrix.transvection_mul_transvection_same i j hij, map_add]
  | mul_X p m ihp =>
    intro i j hij
    obtain ⟨l, hil, hlj⟩ := exists_third_fin3 i j hij
    obtain ⟨wp, hwp⟩ := ihp i l hil
    let wm : ShearWord k := [⟨l, j, hlj, .posVar m⟩]
    refine ⟨wp ++ wm ++ invWord wp ++ invWord wm, fun R _ x => ?_⟩
    have hwm : evalWord R wm x = Matrix.transvection l j (x m) := by
      simp [wm, evalWord, evalAtom]
    have hwp_inv : evalWord R (invWord wp) x = Matrix.transvection i l (-MvPolynomial.aeval x p) :=
      evalWord_invWord_of_eq R hil (hwp R x)
    have hwm_inv : evalWord R (invWord wm) x = Matrix.transvection l j (-x m) :=
      evalWord_invWord_of_eq R hlj hwm
    rw [evalWord_append, evalWord_append, evalWord_append,
      hwp R x, hwm, hwp_inv, hwm_inv,
      transvection_commutator hij hil hlj, map_mul, MvPolynomial.aeval_X]

/-- Fixed-point characterization for `Matrix.transvection 0 2 a`. -/
private lemma transvection_02_mulVec_eq_iff {R : Type} [CommRing R]
    (a : R) (v : Fin 3 → R) :
    (Matrix.transvection (0 : Fin 3) (2 : Fin 3) a).mulVec v = v ↔ a * v 2 = 0 := by
  have hcomp : ∀ i : Fin 3,
      (Matrix.transvection (0 : Fin 3) (2 : Fin 3) a).mulVec v i =
        v i + if i = 0 then a * v 2 else 0 := by
    intro i
    simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec_eq, Pi.single_apply]
  constructor
  · intro h
    have h0 := congr_fun h 0
    rw [hcomp 0] at h0
    simpa using h0
  · intro ha
    ext i
    rw [hcomp i]
    split_ifs <;> simp [ha]

private lemma fixedPointCount_transvection_02_zero (F : Type) [Field F] [Finite F] :
    fixedPointCount F (Matrix.transvection (0 : Fin 3) (2 : Fin 3) (0 : F)) =
      Nat.card F ^ 3 := by
  unfold fixedPointCount
  rw [Matrix.transvection_zero]
  have e : {v : Fin 3 → F // (1 : Matrix (Fin 3) (Fin 3) F).mulVec v = v} ≃ (Fin 3 → F) :=
    Equiv.subtypeUnivEquiv (fun v => Matrix.one_mulVec v)
  have hfin3 : Nat.card (Fin 3) = 3 := by simp
  rw [Nat.card_congr e, Nat.card_fun, hfin3]

private lemma fixedPointCount_transvection_02_ne_zero (F : Type) [Field F] [Finite F]
    {a : F} (ha : a ≠ 0) :
    fixedPointCount F (Matrix.transvection (0 : Fin 3) (2 : Fin 3) a) =
      Nat.card F ^ 2 := by
  unfold fixedPointCount
  let e : {v : Fin 3 → F // (Matrix.transvection (0 : Fin 3) (2 : Fin 3) a).mulVec v = v} ≃
      (F × F) :=
    { toFun := fun v => (v.1 0, v.1 1)
      invFun := fun p =>
        ⟨![p.1, p.2, 0], by
          rw [transvection_02_mulVec_eq_iff]
          simp⟩
      left_inv := by
        intro ⟨v, hv⟩
        apply Subtype.ext
        have hv2 : v 2 = 0 := by
          have hmul : a * v 2 = 0 := (transvection_02_mulVec_eq_iff a v).mp hv
          exact (mul_eq_zero.mp hmul).resolve_left ha
        ext i
        fin_cases i
        · rfl
        · rfl
        · simpa using hv2.symm
      right_inv := by
        intro ⟨u, w⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_prod, sq]

private lemma aeval_intCast_zmod {k : ℕ} (P : MvPolynomial (Fin k) ℤ)
    (p : ℕ) (x : Fin k → ℤ) :
    MvPolynomial.aeval (fun i => (x i : ZMod p)) P =
      ((MvPolynomial.eval x P : ℤ) : ZMod p) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add q r ihq ihr =>
    simp [ihq, ihr]
  | mul_X q m ihq =>
    simp [ihq]

/-- The classic Hasse-obstruction polynomial `(x^2 - 2)(x^2 - 3)(x^2 - 6)` in `ℤ[x_0]`. -/
private noncomputable def hasseObstructionPoly : MvPolynomial (Fin 1) ℤ :=
  (MvPolynomial.X 0 ^ 2 - 2) * (MvPolynomial.X 0 ^ 2 - 3) * (MvPolynomial.X 0 ^ 2 - 6)

private lemma hasseObstructionPoly_eval_ne_zero (x : Fin 1 → ℤ) :
    MvPolynomial.eval x hasseObstructionPoly ≠ 0 := by
  intro h
  simp only [hasseObstructionPoly, map_mul, map_sub, map_pow, MvPolynomial.eval_X,
    map_ofNat] at h
  have hdisj : x 0 ^ 2 = 2 ∨ x 0 ^ 2 = 3 ∨ x 0 ^ 2 = 6 := by
    rcases mul_eq_zero.mp h with h12 | h6
    · rcases mul_eq_zero.mp h12 with h2 | h3
      · exact Or.inl (sub_eq_zero.mp h2)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h6))
  have hlt : -3 < x 0 ∧ x 0 < 3 := by
    constructor <;> by_contra hc <;> push Not at hc <;>
      rcases hdisj with h2 | h3 | h6 <;> nlinarith
  have hge : -2 ≤ x 0 := by omega
  have hle : x 0 ≤ 2 := by omega
  rcases hdisj with h0 | h0 | h0 <;> interval_cases (x 0) <;> norm_num at h0

private lemma hasseObstructionPoly_exists_root_finiteField
    (F : Type) [Field F] [Finite F] :
    ∃ x : Fin 1 → F, MvPolynomial.aeval x hasseObstructionPoly = 0 := by
  suffices h : ∃ a : F, (a ^ 2 - 2) * (a ^ 2 - 3) * (a ^ 2 - 6) = 0 by
    rcases h with ⟨a, ha⟩
    refine ⟨fun _ => a, ?_⟩
    simpa [hasseObstructionPoly] using ha
  by_cases h2 : (2 : F) = 0
  · exact ⟨0, by simp [h2]⟩
  by_cases h3 : (3 : F) = 0
  · exact ⟨0, by simp [h3]⟩
  let u2 : Fˣ := Units.mk0 (2 : F) h2
  let u3 : Fˣ := Units.mk0 (3 : F) h3
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨r, hr⟩ := hg u2
  obtain ⟨s, hs⟩ := hg u3
  dsimp only at hr hs
  rcases Int.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
  · refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    have hsq : (((g ^ m : Fˣ) : F)) ^ 2 = (2 : F) := by
      rw [sq, ← Units.val_mul, ← zpow_add, ← hm, hr]
      rfl
    rw [hsq]
    ring
  · rcases Int.even_or_odd s with ⟨n, hn⟩ | ⟨n, hn⟩
    · refine ⟨((g ^ n : Fˣ) : F), ?_⟩
      have hsq : (((g ^ n : Fˣ) : F)) ^ 2 = (3 : F) := by
        rw [sq, ← Units.val_mul, ← zpow_add, ← hn, hs]
        rfl
      rw [hsq]
      ring
    · refine ⟨((g ^ (m + n + 1) : Fˣ) : F), ?_⟩
      have hsum : (m + n + 1) + (m + n + 1) = r + s := by omega
      have hsq : (((g ^ (m + n + 1) : Fˣ) : F)) ^ 2 = (6 : F) := by
        rw [sq, ← Units.val_mul, ← zpow_add, hsum, zpow_add, Units.val_mul, hr, hs]
        norm_num [u2, u3]
      rw [hsq]
      ring

end OMA.P_mo_132059

theorem OMA.solution : type_of% @OMA.S_mo_132059.main := by
  open OMA.S_mo_132059 OMA.P_mo_132059 in
  constructor
  · intro k P
    obtain ⟨w, hw⟩ := exists_shearWord P 0 2 (by decide)
    have hpart1 : ∀ (R : Type) [CommRing R] (x : Fin k → R),
        evalWord R w x = Matrix.transvection (0 : Fin 3) (2 : Fin 3) (MvPolynomial.aeval x P) ∧
        (evalWord R w x).det = 1 := by
      intro R _ x
      exact ⟨hw R x, det_evalWord R w x⟩
    have hpart2 : ∀ (F : Type) [Field F] [Finite F] (x : Fin k → F),
        (MvPolynomial.aeval x P = 0 →
          fixedPointCount F (evalWord F w x) = Nat.card F ^ 3) ∧
        (MvPolynomial.aeval x P ≠ 0 →
          fixedPointCount F (evalWord F w x) = Nat.card F ^ 2) := by
      intro F _ _ x
      constructor
      · intro h0
        rw [hw F x, h0]
        exact fixedPointCount_transvection_02_zero F
      · intro hne
        rw [hw F x]
        exact fixedPointCount_transvection_02_ne_zero F hne
    have hpart3a : ∀ (S : Finset (Fin k → ℤ)) (p : ℕ), p.Prime →
        S.sup (fun x => (MvPolynomial.eval x P).natAbs) < p →
        ∀ x ∈ S,
          MvPolynomial.eval x P = 0 ↔
            fixedPointCount (ZMod p)
              (evalWord (ZMod p) w (fun i => (x i : ZMod p))) = p ^ 3 := by
      intro S p hp hsup x hx
      have : Fact p.Prime := ⟨hp⟩
      have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
      have hlt : (MvPolynomial.eval x P).natAbs < p :=
        lt_of_le_of_lt (Finset.le_sup (f := fun y => (MvPolynomial.eval y P).natAbs) hx) hsup
      constructor
      · intro h0
        have haeval0 : MvPolynomial.aeval (fun i => (x i : ZMod p)) P = 0 := by
          rw [aeval_intCast_zmod, h0, Int.cast_zero]
        have hfp := (hpart2 (ZMod p) (fun i => (x i : ZMod p))).1 haeval0
        simpa [hcard] using hfp
      · intro hfp
        have haeval0 : MvPolynomial.aeval (fun i => (x i : ZMod p)) P = 0 := by
          by_contra hne
          have hfp2 := (hpart2 (ZMod p) (fun i => (x i : ZMod p))).2 hne
          rw [hcard] at hfp2
          have heq : p ^ 2 = p ^ 3 := hfp2.symm.trans hfp
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        rw [aeval_intCast_zmod] at haeval0
        have hdvdZ : (p : ℤ) ∣ MvPolynomial.eval x P :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (MvPolynomial.eval x P) p).mp haeval0
        have hdvdN : p ∣ (MvPolynomial.eval x P).natAbs :=
          Int.natCast_dvd.mp hdvdZ
        have hnat0 : (MvPolynomial.eval x P).natAbs = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvdN hlt
        exact Int.natAbs_eq_zero.mp hnat0
    have hpart3b : P = 0 ↔
        ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
          ∀ x : Fin k → ZMod p,
            fixedPointCount (ZMod p) (evalWord (ZMod p) w x) = p ^ 3 := by
      constructor
      · intro hP N
        obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
        have : Fact p.Prime := ⟨hp⟩
        refine ⟨p, hNp, hp, fun x => ?_⟩
        have h0 : MvPolynomial.aeval x P = 0 := by rw [hP, map_zero]
        have hfp := (hpart2 (ZMod p) x).1 h0
        simpa [Nat.card_zmod] using hfp
      · intro hinf
        apply MvPolynomial.funext
        intro x
        rw [map_zero]
        obtain ⟨p, hNp, hp, hpx⟩ := hinf ((MvPolynomial.eval x P).natAbs + 1)
        have hsup : ({x} : Finset (Fin k → ℤ)).sup (fun y => (MvPolynomial.eval y P).natAbs) < p := by
          simp only [Finset.sup_singleton]
          omega
        exact (hpart3a {x} p hp hsup x (Finset.mem_singleton_self x)).mpr
          (hpx (fun i => (x i : ZMod p)))
    exact ⟨w, hpart1, hpart2, hpart3a, hpart3b⟩
  · refine ⟨hasseObstructionPoly, hasseObstructionPoly_eval_ne_zero, ?_⟩
    intro w hw F _ _
    obtain ⟨x, hx⟩ := hasseObstructionPoly_exists_root_finiteField F
    refine ⟨x, ?_⟩
    rw [hw F x, hx]
    exact fixedPointCount_transvection_02_zero F
