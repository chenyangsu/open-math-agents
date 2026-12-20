import OMAStatements.S_mo_338093

/-!
# Proof of mo-338093

We prove `OMA.S_mo_338093.main`: for every `n ≥ 1`, the connected compact Hausdorff space
`AddCircle (1 : ℝ)` equipped with the smooth Morse-Smale diffeomorphism `α_n` lifting
`g_n(x) = x + (1 - cos(2π n x)) / (4π n)` has:
1. An infinite orbit (starting at `1 / (2 n) mod 1`).
2. Exactly `n` minimal closed invariant subsets, namely the `n` fixed singletons
   `{j / n mod 1}` for `j : Fin n`.
3. A full crossed product C*-algebra `C*(X, α_n)` constructed as the Hausdorff completion of
   the twisted convolution *-algebra `ℤ →₀ C(X, ℂ)` under the supremum of all C*-seminorms.
4. For every realization `A` of the full crossed product `C*(X, α_n)`:
   - `A` is noncommutative (via the covariant shift-multiplication representation on `ℓ²(ℤ)`).
   - The character space `WeakDual.characterSpace ℂ A` is homeomorphic to
     `{p // α_n p = p} × Circle ≃ₜ Fin n × Circle`, so its connected components are in
     bijection with `Fin n`.

The idea of observing the `n` minimal components intrinsically via the `n` connected components
of the character space of the full crossed product using Gelfand duality and the universal
property follows note #2442028 by @PianothShaveck, here realized on the connected circle
`AddCircle (1 : ℝ)`.
-/

namespace OMA.P_mo_338093

open scoped Topology NNReal ENNReal ComplexConjugate
open Filter Set UniformSpace

/-! ## Section 1: C*-seminorms and their C*-algebra completions -/

private structure CStarSeminorm (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] where
  toFun : A → ℝ
  nonneg : ∀ a, 0 ≤ toFun a
  map_zero : toFun 0 = 0
  add_le : ∀ a b, toFun (a + b) ≤ toFun a + toFun b
  map_smul : ∀ (c : ℂ) a, toFun (c • a) = ‖c‖ * toFun a
  mul_le : ∀ a b, toFun (a * b) ≤ toFun a * toFun b
  cstar : ∀ a, toFun (star a * a) = toFun a ^ 2

namespace CStarSeminorm

variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

private lemma map_neg (p : CStarSeminorm A) (a : A) : p.toFun (-a) = p.toFun a := by
  have h : -a = (-1 : ℂ) • a := by simp
  rw [h, p.map_smul, norm_neg, norm_one, one_mul]

private lemma map_sub_comm (p : CStarSeminorm A) (a b : A) :
    p.toFun (a - b) = p.toFun (b - a) := by
  rw [← p.map_neg, neg_sub]

private lemma map_star_le (p : CStarSeminorm A) (a : A) : p.toFun a ≤ p.toFun (star a) := by
  have hsq : p.toFun a ^ 2 ≤ p.toFun (star a) * p.toFun a := by
    rw [← p.cstar]
    exact p.mul_le (star a) a
  by_cases ha : p.toFun a = 0
  · rw [ha]; exact p.nonneg (star a)
  · have hpos : 0 < p.toFun a := lt_of_le_of_ne (p.nonneg a) (Ne.symm ha)
    nlinarith

private lemma map_star (p : CStarSeminorm A) (a : A) : p.toFun (star a) = p.toFun a := by
  refine le_antisymm ?_ (p.map_star_le a)
  simpa [star_star] using p.map_star_le (star a)

private lemma map_one_le (p : CStarSeminorm A) : p.toFun 1 ≤ 1 := by
  have h := p.cstar 1
  simp only [star_one, mul_one] at h
  nlinarith [p.nonneg 1]

private lemma map_unitary_le (p : CStarSeminorm A) (u : unitary A) : p.toFun (u : A) ≤ 1 := by
  have h := p.cstar (u : A)
  rw [Unitary.star_mul_self_of_mem u.2] at h
  have h1 : p.toFun (u : A) ^ 2 ≤ 1 := by
    rw [← h]
    exact p.map_one_le
  nlinarith [p.nonneg (u : A)]

end CStarSeminorm

private structure WithCSN {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (p : CStarSeminorm A) where
  of : A

namespace WithCSN

variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {p : CStarSeminorm A}

private lemma ext {x y : WithCSN p} (h : x.of = y.of) : x = y := by
  cases x; cases y; congr

private noncomputable instance : SeminormedRing (WithCSN p) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.of + y.of⟩
  neg x := ⟨-x.of⟩
  sub x y := ⟨x.of - y.of⟩
  mul x y := ⟨x.of * y.of⟩
  add_assoc a b c := ext (add_assoc a.of b.of c.of)
  zero_add a := ext (zero_add a.of)
  add_zero a := ext (add_zero a.of)
  nsmul n x := ⟨n • x.of⟩
  nsmul_zero x := ext (zero_nsmul x.of)
  nsmul_succ n x := ext (succ_nsmul x.of n)
  zsmul n x := ⟨n • x.of⟩
  zsmul_zero' x := ext (zero_zsmul x.of)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.of)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.of)
  neg_add_cancel a := ext (neg_add_cancel a.of)
  add_comm a b := ext (add_comm a.of b.of)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.of b.of)
  left_distrib a b c := ext (left_distrib a.of b.of c.of)
  right_distrib a b c := ext (right_distrib a.of b.of c.of)
  zero_mul a := ext (zero_mul a.of)
  mul_zero a := ext (mul_zero a.of)
  mul_assoc a b c := ext (mul_assoc a.of b.of c.of)
  one_mul a := ext (one_mul a.of)
  mul_one a := ext (mul_one a.of)
  norm x := p.toFun x.of
  dist x y := p.toFun (x.of - y.of)
  dist_self x := by show p.toFun (x.of - x.of) = 0; rw [sub_self, p.map_zero]
  dist_comm x y := p.map_sub_comm x.of y.of
  dist_triangle x y z := by
    show p.toFun (x.of - z.of) ≤ p.toFun (x.of - y.of) + p.toFun (y.of - z.of)
    have h : x.of - z.of = (x.of - y.of) + (y.of - z.of) := by abel
    rw [h]
    exact p.add_le _ _
  dist_eq x y := by
    show p.toFun (x.of - y.of) = p.toFun (-x.of + y.of)
    rw [neg_add_eq_sub, p.map_sub_comm]
  norm_mul_le x y := p.mul_le x.of y.of

private instance : Star (WithCSN p) := ⟨fun x => ⟨star x.of⟩⟩

private instance : StarRing (WithCSN p) where
  star_involutive a := ext (star_star a.of)
  star_mul a b := ext (star_mul a.of b.of)
  star_add a b := ext (star_add a.of b.of)

private noncomputable instance : NormedAlgebra ℂ (WithCSN p) where
  smul c x := ⟨c • x.of⟩
  algebraMap :=
    { toFun := fun c => ⟨algebraMap ℂ A c⟩
      map_one' := ext (map_one (algebraMap ℂ A))
      map_mul' := fun c d => ext (map_mul (algebraMap ℂ A) c d)
      map_zero' := ext (map_zero (algebraMap ℂ A))
      map_add' := fun c d => ext (map_add (algebraMap ℂ A) c d) }
  smul_def' c x := ext (Algebra.smul_def c x.of)
  commutes' c x := ext (Algebra.commutes c x.of)
  norm_smul_le c x := (p.map_smul c x.of).le

private instance : StarModule ℂ (WithCSN p) where
  star_smul c x := ext (star_smul c x.of)

private lemma isometry_star : Isometry (star : WithCSN p → WithCSN p) := by
  intro x y
  rw [edist_dist, edist_dist]
  congr 1
  show p.toFun (star x.of - star y.of) = p.toFun (x.of - y.of)
  rw [← star_sub, p.map_star]

end WithCSN

private abbrev CSNCompletion {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (p : CStarSeminorm A) : Type :=
  UniformSpace.Completion (WithCSN p)

namespace CSNCompletion

variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {p : CStarSeminorm A}

private noncomputable instance : NormedAlgebra ℂ (CSNCompletion p) where
  norm_smul_le := norm_smul_le

private noncomputable instance : Star (CSNCompletion p) where
  star := UniformSpace.Completion.map (star : WithCSN p → WithCSN p)

private lemma star_coe (x : WithCSN p) :
    star (x : CSNCompletion p) = ((star x : WithCSN p) : CSNCompletion p) :=
  UniformSpace.Completion.map_coe WithCSN.isometry_star.uniformContinuous x

private lemma continuous_star : Continuous (star : CSNCompletion p → CSNCompletion p) :=
  UniformSpace.Completion.continuous_map

private noncomputable instance : StarRing (CSNCompletion p) where
  star_involutive x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_star.comp continuous_star) continuous_id) ?_
    intro a
    rw [star_coe, star_coe, star_star]
  star_mul x y := by
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq (continuous_star.comp continuous_mul)
        ((continuous_star.comp continuous_snd).mul (continuous_star.comp continuous_fst))) ?_
    intro a b
    rw [← UniformSpace.Completion.coe_mul, star_coe, star_mul,
      UniformSpace.Completion.coe_mul, star_coe, star_coe]
  star_add x y := by
    refine UniformSpace.Completion.induction_on₂ x y
      (isClosed_eq (continuous_star.comp continuous_add)
        ((continuous_star.comp continuous_fst).add (continuous_star.comp continuous_snd))) ?_
    intro a b
    rw [← UniformSpace.Completion.coe_add, star_coe, star_add,
      UniformSpace.Completion.coe_add, star_coe, star_coe]

private noncomputable instance : StarModule ℂ (CSNCompletion p) where
  star_smul c x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (continuous_star.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp continuous_star)) ?_
    intro a
    rw [← UniformSpace.Completion.coe_smul, star_coe, star_smul,
      UniformSpace.Completion.coe_smul, star_coe]

private noncomputable instance : CStarRing (CSNCompletion p) where
  norm_mul_self_le x := by
    have hc1 : Continuous (fun z : CSNCompletion p => ‖z‖ * ‖z‖) :=
      continuous_norm.mul continuous_norm
    have hc2 : Continuous (fun z : CSNCompletion p => ‖star z * z‖) :=
      continuous_norm.comp (Continuous.mul continuous_star continuous_id)
    refine UniformSpace.Completion.induction_on x (isClosed_le hc1 hc2) ?_
    intro a
    rw [star_coe, ← UniformSpace.Completion.coe_mul,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    show p.toFun a.of * p.toFun a.of ≤ p.toFun (star a.of * a.of)
    rw [p.cstar, sq]

private noncomputable instance : CStarAlgebra (CSNCompletion p) where

private noncomputable def toCompl (p : CStarSeminorm A) : A →⋆ₐ[ℂ] CSNCompletion p where
  toFun a := ((WithCSN.mk a : WithCSN p) : CSNCompletion p)
  map_one' := rfl
  map_mul' a b := UniformSpace.Completion.coe_mul (WithCSN.mk a) (WithCSN.mk b)
  map_zero' := rfl
  map_add' a b := UniformSpace.Completion.coe_add (WithCSN.mk a) (WithCSN.mk b)
  commutes' _ := rfl
  map_star' a := (star_coe (WithCSN.mk a)).symm

private lemma norm_toCompl (p : CStarSeminorm A) (a : A) :
    ‖toCompl p a‖ = p.toFun a :=
  UniformSpace.Completion.norm_coe (WithCSN.mk a)

private noncomputable def lift {B : Type} [CStarAlgebra B] (p : CStarSeminorm A)
    (Φ₀ : A →⋆ₐ[ℂ] B) (hΦ₀ : ∀ a, ‖Φ₀ a‖ ≤ p.toFun a) :
    CSNCompletion p →⋆ₐ[ℂ] B := by
  let f : WithCSN p → B := fun x => Φ₀ x.of
  have hf_lip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, f, dist_eq_norm, ← map_sub]
    exact hΦ₀ (x.of - y.of)
  have hf_uc : UniformContinuous f := hf_lip.uniformContinuous
  have hf_cont : Continuous (UniformSpace.Completion.extension f) :=
    UniformSpace.Completion.continuous_extension
  refine
    { toFun := UniformSpace.Completion.extension f
      map_one' := by
        change UniformSpace.Completion.extension f ((WithCSN.mk 1 : WithCSN p) : CSNCompletion p) = 1
        rw [UniformSpace.Completion.extension_coe hf_uc]
        exact map_one Φ₀
      map_mul' := fun x y => by
        refine UniformSpace.Completion.induction_on₂ x y
          (isClosed_eq (hf_cont.comp continuous_mul)
            ((hf_cont.comp continuous_fst).mul (hf_cont.comp continuous_snd))) ?_
        intro a b
        rw [← UniformSpace.Completion.coe_mul,
          UniformSpace.Completion.extension_coe hf_uc,
          UniformSpace.Completion.extension_coe hf_uc,
          UniformSpace.Completion.extension_coe hf_uc]
        exact map_mul Φ₀ a.of b.of
      map_zero' := by
        change UniformSpace.Completion.extension f ((WithCSN.mk 0 : WithCSN p) : CSNCompletion p) = 0
        rw [UniformSpace.Completion.extension_coe hf_uc]
        exact map_zero Φ₀
      map_add' := fun x y => by
        refine UniformSpace.Completion.induction_on₂ x y
          (isClosed_eq (hf_cont.comp continuous_add)
            ((hf_cont.comp continuous_fst).add (hf_cont.comp continuous_snd))) ?_
        intro a b
        rw [← UniformSpace.Completion.coe_add,
          UniformSpace.Completion.extension_coe hf_uc,
          UniformSpace.Completion.extension_coe hf_uc,
          UniformSpace.Completion.extension_coe hf_uc]
        exact map_add Φ₀ a.of b.of
      commutes' := fun c => by
        change UniformSpace.Completion.extension f
          ((WithCSN.mk (algebraMap ℂ A c) : WithCSN p) : CSNCompletion p) = algebraMap ℂ B c
        rw [UniformSpace.Completion.extension_coe hf_uc]
        exact Φ₀.commutes c
      map_star' := fun x => by
        refine UniformSpace.Completion.induction_on x
          (isClosed_eq (hf_cont.comp continuous_star) (Continuous.star hf_cont)) ?_
        intro a
        rw [star_coe,
          UniformSpace.Completion.extension_coe hf_uc,
          UniformSpace.Completion.extension_coe hf_uc]
        exact map_star Φ₀ a.of }

private lemma lift_comp_toCompl {B : Type} [CStarAlgebra B] (p : CStarSeminorm A)
    (Φ₀ : A →⋆ₐ[ℂ] B) (hΦ₀ : ∀ a, ‖Φ₀ a‖ ≤ p.toFun a) :
    (lift p Φ₀ hΦ₀).comp (toCompl p) = Φ₀ := by
  ext a
  have hf_uc : UniformContinuous (fun x : WithCSN p => Φ₀ x.of) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
      exact hΦ₀ (x.of - y.of)).uniformContinuous
  exact UniformSpace.Completion.extension_coe hf_uc (WithCSN.mk a)

private lemma hom_ext {B : Type} [CStarAlgebra B] (p : CStarSeminorm A)
    {Φ Ψ : CSNCompletion p →⋆ₐ[ℂ] B}
    (h : Φ.comp (toCompl p) = Ψ.comp (toCompl p)) : Φ = Ψ := by
  have hΦ : Continuous Φ :=
    AddMonoidHomClass.continuous_of_bound Φ 1 (fun x => by
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le Φ x)
  have hΨ : Continuous Ψ :=
    AddMonoidHomClass.continuous_of_bound Ψ 1 (fun x => by
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le Ψ x)
  ext x
  refine UniformSpace.Completion.induction_on x (isClosed_eq hΦ hΨ) ?_
  intro a
  exact DFunLike.congr_fun h a.of

end CSNCompletion

/-! ## Section 2: Integer powers of homeomorphisms and the twisted convolution *-algebra -/

private lemma continuous_perm_zpow {X : Type} [TopologicalSpace X] (α : X ≃ₜ X) (k : ℤ) :
    Continuous ((α.toEquiv ^ k : Equiv.Perm X) : X → X) := by
  induction k using Int.induction_on with
  | zero =>
    simpa using continuous_id
  | succ n ih =>
    rw [zpow_add, zpow_one]
    exact ih.comp α.continuous
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    exact ih.comp α.symm.continuous

private def homeoZPow {X : Type} [TopologicalSpace X] (α : X ≃ₜ X) (k : ℤ) : X ≃ₜ X where
  toEquiv := (α.toEquiv ^ k : Equiv.Perm X)
  continuous_toFun := continuous_perm_zpow α k
  continuous_invFun := by
    change Continuous ((α.toEquiv ^ k : Equiv.Perm X).symm : X → X)
    have h : ((α.toEquiv ^ k : Equiv.Perm X).symm : X → X) =
        ((α.toEquiv ^ (-k) : Equiv.Perm X) : X → X) := by
      ext x
      change (α.toEquiv ^ k)⁻¹ x = (α.toEquiv ^ (-k)) x
      rw [zpow_neg]
    rw [h]
    exact continuous_perm_zpow α (-k)

private lemma homeoZPow_zero {X : Type} [TopologicalSpace X] (α : X ≃ₜ X) (x : X) :
    homeoZPow α 0 x = x := by
  change (α.toEquiv ^ (0 : ℤ)) x = x
  simp

private lemma homeoZPow_one {X : Type} [TopologicalSpace X] (α : X ≃ₜ X) (x : X) :
    homeoZPow α 1 x = α x := by
  change (α.toEquiv ^ (1 : ℤ)) x = α x
  simp

private lemma homeoZPow_neg_one {X : Type} [TopologicalSpace X] (α : X ≃ₜ X) (x : X) :
    homeoZPow α (-1) x = α.symm x := by
  change (α.toEquiv ^ (-1 : ℤ)) x = α.symm x
  simp [Equiv.Perm.inv_def]

private lemma homeoZPow_add {X : Type} [TopologicalSpace X] (α : X ≃ₜ X) (j m : ℤ) (x : X) :
    homeoZPow α (j + m) x = homeoZPow α j (homeoZPow α m x) := by
  change (α.toEquiv ^ (j + m)) x = (α.toEquiv ^ j) ((α.toEquiv ^ m) x)
  rw [zpow_add]
  rfl

private noncomputable def shiftAut {X : Type} [TopologicalSpace X] [CompactSpace X]
    (α : X ≃ₜ X) (k : ℤ) : C(X, ℂ) →⋆ₐ[ℂ] C(X, ℂ) :=
  ContinuousMap.compStarAlgHom' ℂ ℂ (homeoZPow α (-k) : C(X, X))

private lemma shiftAut_apply {X : Type} [TopologicalSpace X] [CompactSpace X]
    (α : X ≃ₜ X) (k : ℤ) (f : C(X, ℂ)) (x : X) :
    shiftAut α k f x = f (homeoZPow α (-k) x) :=
  rfl

private lemma shiftAut_zero {X : Type} [TopologicalSpace X] [CompactSpace X]
    (α : X ≃ₜ X) (f : C(X, ℂ)) : shiftAut α 0 f = f := by
  ext x
  simp [shiftAut_apply, homeoZPow_zero]

private lemma shiftAut_one {X : Type} [TopologicalSpace X] [CompactSpace X]
    (α : X ≃ₜ X) (f : C(X, ℂ)) :
    shiftAut α 1 f = f.comp (α.symm : C(X, X)) := by
  ext x
  simp [shiftAut_apply, homeoZPow_neg_one]

private lemma shiftAut_add {X : Type} [TopologicalSpace X] [CompactSpace X]
    (α : X ≃ₜ X) (j m : ℤ) (f : C(X, ℂ)) :
    shiftAut α (j + m) f = shiftAut α j (shiftAut α m f) := by
  ext x
  simp only [shiftAut_apply]
  have h : -(j + m) = -m + -j := by omega
  rw [h, homeoZPow_add]

private structure TwistedAlg (X : Type) [TopologicalSpace X] [CompactSpace X] (α : X ≃ₜ X) where
  toFinsupp : ℤ →₀ C(X, ℂ)

namespace TwistedAlg

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {α : X ≃ₜ X}

private lemma ext {a b : TwistedAlg X α} (h : a.toFinsupp = b.toFinsupp) : a = b := by
  cases a; cases b; congr

private noncomputable def single (k : ℤ) (f : C(X, ℂ)) : TwistedAlg X α :=
  ⟨Finsupp.single k f⟩

private lemma single_zero (k : ℤ) : (single k 0 : TwistedAlg X α) = ⟨0⟩ := by
  simp [single]

private noncomputable instance : Zero (TwistedAlg X α) := ⟨⟨0⟩⟩
private noncomputable instance : One (TwistedAlg X α) := ⟨single 0 1⟩
private noncomputable instance : Add (TwistedAlg X α) := ⟨fun a b => ⟨a.toFinsupp + b.toFinsupp⟩⟩
private noncomputable instance : Neg (TwistedAlg X α) := ⟨fun a => ⟨-a.toFinsupp⟩⟩
private noncomputable instance : Sub (TwistedAlg X α) := ⟨fun a b => ⟨a.toFinsupp - b.toFinsupp⟩⟩
private noncomputable instance : SMul ℂ (TwistedAlg X α) := ⟨fun c a => ⟨c • a.toFinsupp⟩⟩

private noncomputable instance : AddCommGroup (TwistedAlg X α) where
  add_assoc a b c := ext (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_add a := ext (zero_add a.toFinsupp)
  add_zero a := ext (add_zero a.toFinsupp)
  nsmul n a := ⟨n • a.toFinsupp⟩
  nsmul_zero a := ext (zero_nsmul a.toFinsupp)
  nsmul_succ n a := ext (succ_nsmul a.toFinsupp n)
  zsmul n a := ⟨n • a.toFinsupp⟩
  zsmul_zero' a := ext (zero_zsmul a.toFinsupp)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.toFinsupp)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.toFinsupp)
  neg_add_cancel a := ext (neg_add_cancel a.toFinsupp)
  add_comm a b := ext (add_comm a.toFinsupp b.toFinsupp)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.toFinsupp b.toFinsupp)

private noncomputable instance : Module ℂ (TwistedAlg X α) where
  one_smul a := ext (one_smul ℂ a.toFinsupp)
  mul_smul c d a := ext (mul_smul c d a.toFinsupp)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.toFinsupp b.toFinsupp)
  add_smul c d a := ext (add_smul c d a.toFinsupp)
  zero_smul a := ext (zero_smul ℂ a.toFinsupp)

private lemma induction_linear {P : TwistedAlg X α → Prop}
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsingle : ∀ k f, P (single k f)) (a : TwistedAlg X α) : P a := by
  cases a with
  | mk s =>
    refine Finsupp.induction_linear s h0 (fun f g hf hg => hadd ⟨f⟩ ⟨g⟩ hf hg)
      (fun k f => hsingle k f)

private noncomputable instance : Mul (TwistedAlg X α) where
  mul a b :=
    ⟨a.toFinsupp.sum fun j f =>
      b.toFinsupp.sum fun m g =>
        Finsupp.single (j + m) (f * shiftAut α j g)⟩

private lemma mul_single_single (j m : ℤ) (f g : C(X, ℂ)) :
    (single j f : TwistedAlg X α) * single m g = single (j + m) (f * shiftAut α j g) := by
  apply ext
  change (Finsupp.single j f).sum (fun j' f' =>
    (Finsupp.single m g).sum (fun m' g' =>
      Finsupp.single (j' + m') (f' * shiftAut α j' g'))) =
    Finsupp.single (j + m) (f * shiftAut α j g)
  rw [Finsupp.sum_single_index]
  · rw [Finsupp.sum_single_index]
    simp
  · simp

private lemma left_distrib_aux (a b c : TwistedAlg X α) : a * (b + c) = a * b + a * c := by
  apply ext
  change a.toFinsupp.sum (fun j f => (b.toFinsupp + c.toFinsupp).sum (fun m g =>
      Finsupp.single (j + m) (f * shiftAut α j g))) =
    a.toFinsupp.sum (fun j f => b.toFinsupp.sum (fun m g =>
      Finsupp.single (j + m) (f * shiftAut α j g))) +
    a.toFinsupp.sum (fun j f => c.toFinsupp.sum (fun m g =>
      Finsupp.single (j + m) (f * shiftAut α j g)))
  simp only [Finsupp.sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (b.toFinsupp + c.toFinsupp).sum (fun m g => Finsupp.single (j + m) (a.toFinsupp j * shiftAut α j g)) =
    b.toFinsupp.sum (fun m g => Finsupp.single (j + m) (a.toFinsupp j * shiftAut α j g)) +
    c.toFinsupp.sum (fun m g => Finsupp.single (j + m) (a.toFinsupp j * shiftAut α j g))
  rw [Finsupp.sum_add_index]
  · intro m; simp
  · intro m g₁ g₂; simp [map_add, mul_add]

private lemma right_distrib_aux (a b c : TwistedAlg X α) : (a + b) * c = a * c + b * c := by
  apply ext
  change (a.toFinsupp + b.toFinsupp).sum (fun j f => c.toFinsupp.sum (fun m g =>
      Finsupp.single (j + m) (f * shiftAut α j g))) =
    a.toFinsupp.sum (fun j f => c.toFinsupp.sum (fun m g =>
      Finsupp.single (j + m) (f * shiftAut α j g))) +
    b.toFinsupp.sum (fun j f => c.toFinsupp.sum (fun m g =>
      Finsupp.single (j + m) (f * shiftAut α j g)))
  rw [Finsupp.sum_add_index]
  · intro j _; simp
  · intro j _ f₁ f₂
    simp only [Finsupp.sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [add_mul]

private lemma zero_mul_aux (a : TwistedAlg X α) : 0 * a = 0 := by
  apply ext
  change (0 : ℤ →₀ C(X, ℂ)).sum (fun j f =>
    a.toFinsupp.sum (fun m g => Finsupp.single (j + m) (f * shiftAut α j g))) = 0
  simp

private lemma mul_zero_aux (a : TwistedAlg X α) : a * 0 = 0 := by
  apply ext
  change a.toFinsupp.sum (fun j f =>
    (0 : ℤ →₀ C(X, ℂ)).sum (fun m g => Finsupp.single (j + m) (f * shiftAut α j g))) = 0
  simp

private lemma one_mul_aux (a : TwistedAlg X α) : 1 * a = a := by
  induction a using induction_linear with
  | h0 => exact mul_zero_aux 1
  | hadd a b ha hb => rw [left_distrib_aux, ha, hb]
  | hsingle m g =>
    change single 0 1 * single m g = single m g
    rw [mul_single_single, zero_add, one_mul, shiftAut_zero]

private lemma mul_one_aux (a : TwistedAlg X α) : a * 1 = a := by
  induction a using induction_linear with
  | h0 => exact zero_mul_aux 1
  | hadd a b ha hb => rw [right_distrib_aux, ha, hb]
  | hsingle j f =>
    change single j f * single 0 1 = single j f
    rw [mul_single_single, add_zero, map_one, mul_one]

private lemma mul_assoc_aux (a b c : TwistedAlg X α) : a * b * c = a * (b * c) := by
  induction a using induction_linear with
  | h0 => simp [zero_mul_aux]
  | hadd a₁ a₂ ha₁ ha₂ =>
    simp only [right_distrib_aux, ha₁, ha₂]
  | hsingle j f =>
    induction b using induction_linear with
    | h0 => simp [mul_zero_aux, zero_mul_aux]
    | hadd b₁ b₂ hb₁ hb₂ =>
      simp only [left_distrib_aux, right_distrib_aux, hb₁, hb₂]
    | hsingle m g =>
      induction c using induction_linear with
      | h0 => simp [mul_zero_aux]
      | hadd c₁ c₂ hc₁ hc₂ =>
        simp only [left_distrib_aux, hc₁, hc₂]
      | hsingle p h =>
        rw [mul_single_single, mul_single_single, mul_single_single, mul_single_single,
          add_assoc, map_mul, ← shiftAut_add, mul_assoc]

private noncomputable instance : Ring (TwistedAlg X α) where
  left_distrib := left_distrib_aux
  right_distrib := right_distrib_aux
  zero_mul := zero_mul_aux
  mul_zero := mul_zero_aux
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one := mul_one_aux

private lemma smul_mul_aux (c : ℂ) (a b : TwistedAlg X α) : (c • a) * b = c • (a * b) := by
  induction a using induction_linear with
  | h0 => simp
  | hadd a₁ a₂ ha₁ ha₂ =>
    simp only [smul_add, add_mul, ha₁, ha₂]
  | hsingle j f =>
    induction b using induction_linear with
    | h0 => simp
    | hadd b₁ b₂ hb₁ hb₂ =>
      simp only [mul_add, smul_add, hb₁, hb₂]
    | hsingle m g =>
      have hs : c • (single j f : TwistedAlg X α) = single j (c • f) := by
        apply ext; exact Finsupp.smul_single c j f
      have hs2 : c • (single (j + m) (f * shiftAut α j g) : TwistedAlg X α) =
          single (j + m) (c • (f * shiftAut α j g)) := by
        apply ext; exact Finsupp.smul_single c (j + m) _
      rw [hs, mul_single_single, mul_single_single, hs2, smul_mul_assoc]

private noncomputable instance : Algebra ℂ (TwistedAlg X α) where
  algebraMap :=
    { toFun := fun c => single 0 (algebraMap ℂ C(X, ℂ) c)
      map_one' := by simp [single]; rfl
      map_mul' := fun c d => by
        rw [mul_single_single, add_zero, shiftAut_zero, map_mul]
      map_zero' := by simp [single]; rfl
      map_add' := fun c d => by
        apply ext
        change Finsupp.single 0 (algebraMap ℂ C(X, ℂ) (c + d)) =
          Finsupp.single 0 (algebraMap ℂ C(X, ℂ) c) + Finsupp.single 0 (algebraMap ℂ C(X, ℂ) d)
        rw [map_add, Finsupp.single_add] }
  commutes' c a := by
    induction a using induction_linear with
    | h0 => simp
    | hadd a₁ a₂ ha₁ ha₂ =>
      simp only [mul_add, add_mul, ha₁, ha₂]
    | hsingle j f =>
      change single 0 (algebraMap ℂ C(X, ℂ) c) * single j f =
        single j f * single 0 (algebraMap ℂ C(X, ℂ) c)
      rw [mul_single_single, mul_single_single, zero_add, add_zero, shiftAut_zero]
      have hc : shiftAut α j (algebraMap ℂ C(X, ℂ) c) = algebraMap ℂ C(X, ℂ) c := by
        ext x; rfl
      rw [hc, mul_comm]
  smul_def' c a := by
    have h1 : (single 0 (algebraMap ℂ C(X, ℂ) c) : TwistedAlg X α) = c • (1 : TwistedAlg X α) := by
      apply ext
      change Finsupp.single 0 (algebraMap ℂ C(X, ℂ) c) = c • Finsupp.single 0 (1 : C(X, ℂ))
      rw [Finsupp.smul_single, Algebra.smul_def, mul_one]
    change c • a = single 0 (algebraMap ℂ C(X, ℂ) c) * a
    rw [h1, smul_mul_aux, one_mul]

private noncomputable instance : Star (TwistedAlg X α) where
  star a :=
    ⟨a.toFinsupp.sum fun j f => Finsupp.single (-j) (shiftAut α (-j) (star f))⟩

private lemma star_single (j : ℤ) (f : C(X, ℂ)) :
    star (single j f : TwistedAlg X α) = single (-j) (shiftAut α (-j) (star f)) := by
  apply ext
  change (Finsupp.single j f).sum (fun j' f' =>
      Finsupp.single (-j') (shiftAut α (-j') (star f'))) =
    Finsupp.single (-j) (shiftAut α (-j) (star f))
  rw [Finsupp.sum_single_index]
  simp

private lemma star_add_aux (a b : TwistedAlg X α) : star (a + b) = star a + star b := by
  apply ext
  change (a.toFinsupp + b.toFinsupp).sum (fun j f =>
      Finsupp.single (-j) (shiftAut α (-j) (star f))) =
    a.toFinsupp.sum (fun j f => Finsupp.single (-j) (shiftAut α (-j) (star f))) +
    b.toFinsupp.sum (fun j f => Finsupp.single (-j) (shiftAut α (-j) (star f)))
  rw [Finsupp.sum_add_index]
  · intro j; simp
  · intro j f₁ f₂; simp [star_add, map_add]

private lemma star_zero_aux : star (0 : TwistedAlg X α) = 0 := by
  apply ext
  change (0 : ℤ →₀ C(X, ℂ)).sum (fun j f => Finsupp.single (-j) (shiftAut α (-j) (star f))) = 0
  simp

private noncomputable instance : StarRing (TwistedAlg X α) where
  star_involutive a := by
    induction a using induction_linear with
    | h0 => simp [star_zero_aux]
    | hadd a₁ a₂ ha₁ ha₂ =>
      simp only [star_add_aux, ha₁, ha₂]
    | hsingle j f =>
      rw [star_single, star_single, neg_neg, map_star, ← shiftAut_add, add_neg_cancel,
        shiftAut_zero, star_star]
  star_mul a b := by
    induction a using induction_linear with
    | h0 => simp [star_zero_aux]
    | hadd a₁ a₂ ha₁ ha₂ =>
      simp only [add_mul, mul_add, star_add_aux, ha₁, ha₂]
    | hsingle j f =>
      induction b using induction_linear with
      | h0 => simp [star_zero_aux]
      | hadd b₁ b₂ hb₁ hb₂ =>
        simp only [mul_add, add_mul, star_add_aux, hb₁, hb₂]
      | hsingle m g =>
        rw [mul_single_single, star_single, star_single, star_single, mul_single_single]
        have hneg : -(j + m) = -m + -j := by omega
        rw [hneg]
        congr 1
        calc shiftAut α (-m + -j) (star (f * shiftAut α j g))
            = shiftAut α (-m) (shiftAut α (-j) (star (shiftAut α j g) * star f)) := by
                rw [star_mul, shiftAut_add]
          _ = shiftAut α (-m) (shiftAut α (-j) (shiftAut α j (star g)) * shiftAut α (-j) (star f)) := by
                rw [map_mul, ← map_star (shiftAut α j) g]
          _ = shiftAut α (-m) (star g * shiftAut α (-j) (star f)) := by
                rw [← shiftAut_add, neg_add_cancel, shiftAut_zero]
          _ = shiftAut α (-m) (star g) * shiftAut α (-m) (shiftAut α (-j) (star f)) := by
                rw [map_mul]
  star_add := star_add_aux

private noncomputable instance : StarModule ℂ (TwistedAlg X α) where
  star_smul c a := by
    induction a using induction_linear with
    | h0 => simp
    | hadd a₁ a₂ ha₁ ha₂ =>
      simp only [smul_add, star_add, ha₁, ha₂]
    | hsingle j f =>
      have hs1 : c • (single j f : TwistedAlg X α) = single j (c • f) := by
        apply ext; exact Finsupp.smul_single c j f
      have hs2 : star c • (single (-j) (shiftAut α (-j) (star f)) : TwistedAlg X α) =
          single (-j) (star c • shiftAut α (-j) (star f)) := by
        apply ext; exact Finsupp.smul_single (star c) (-j) _
      rw [hs1, star_single, star_single, hs2, star_smul, map_smul]

private noncomputable def ι₀ : C(X, ℂ) →⋆ₐ[ℂ] TwistedAlg X α where
  toFun f := single 0 f
  map_one' := rfl
  map_mul' f g := by rw [mul_single_single, add_zero, shiftAut_zero]
  map_zero' := single_zero 0
  map_add' f g := by
    apply ext
    change Finsupp.single 0 (f + g) = Finsupp.single 0 f + Finsupp.single 0 g
    exact Finsupp.single_add 0 f g
  commutes' _ := rfl
  map_star' f := by rw [star_single, neg_zero, shiftAut_zero]

private noncomputable def u₀ : unitary (TwistedAlg X α) where
  val := single 1 1
  property := by
    rw [Unitary.mem_iff]
    constructor
    · rw [star_single, mul_single_single]
      simp [map_one]
      rfl
    · rw [star_single, mul_single_single]
      simp [map_one]
      rfl

private lemma u₀_covariant (f : C(X, ℂ)) :
    ((u₀ : unitary (TwistedAlg X α)) : TwistedAlg X α) * ι₀ f *
      star ((u₀ : unitary (TwistedAlg X α)) : TwistedAlg X α) =
      ι₀ (f.comp (α.symm : C(X, X))) := by
  change single 1 1 * single 0 f * star (single 1 1) = single 0 (f.comp (α.symm : C(X, X)))
  rw [star_single, mul_single_single, mul_single_single]
  simp [shiftAut_one]

private lemma u₀_zpow (k : ℤ) : ((u₀ ^ k : unitary (TwistedAlg X α)) : TwistedAlg X α) = single k 1 := by
  induction k using Int.induction_on with
  | zero =>
    simp; rfl
  | succ n ih =>
    rw [zpow_add, zpow_one, Submonoid.coe_mul, ih]
    change single (n : ℤ) 1 * single 1 1 = single ((n : ℤ) + 1) 1
    rw [mul_single_single, map_one, one_mul]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Submonoid.coe_mul, ih]
    have hinv : ((u₀⁻¹ : unitary (TwistedAlg X α)) : TwistedAlg X α) =
        star ((u₀ : unitary (TwistedAlg X α)) : TwistedAlg X α) := rfl
    rw [hinv]
    change single (-n : ℤ) 1 * star (single 1 1) = single ((-n : ℤ) + -1) 1
    rw [star_single, mul_single_single, star_one, map_one, map_one, one_mul]

private lemma single_eq_ι₀_mul_u₀_zpow (k : ℤ) (f : C(X, ℂ)) :
    (single k f : TwistedAlg X α) = ι₀ f * ((u₀ ^ k : unitary (TwistedAlg X α)) : TwistedAlg X α) := by
  rw [u₀_zpow]
  change single k f = single 0 f * single k 1
  rw [mul_single_single, zero_add, map_one, mul_one]

private lemma eq_sum_single (a : TwistedAlg X α) :
    a = ∑ k ∈ a.toFinsupp.support, single k (a.toFinsupp k) := by
  apply ext
  have hsum : (∑ k ∈ a.toFinsupp.support, (single k (a.toFinsupp k) : TwistedAlg X α)).toFinsupp =
      ∑ k ∈ a.toFinsupp.support, Finsupp.single k (a.toFinsupp k) := by
    classical
    induction a.toFinsupp.support using Finset.induction_on with
    | empty => rfl
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact congrArg (Finsupp.single k (a.toFinsupp k) + ·) ih
  rw [hsum]
  exact (Finsupp.sum_single a.toFinsupp).symm

private lemma unitary_zpow_covariant {B : Type} [CStarAlgebra B]
    {π : C(X, ℂ) →⋆ₐ[ℂ] B} {v : unitary B} (hcov : OMA.S_mo_338093.IsCovariantPair α π v)
    (k : ℤ) (f : C(X, ℂ)) :
    ((v ^ k : unitary B) : B) * π f = π (shiftAut α k f) * ((v ^ k : unitary B) : B) := by
  have h1 : ∀ g, (v : B) * π g = π (shiftAut α 1 g) * (v : B) := fun g => by
    have h := hcov g
    rw [← shiftAut_one] at h
    calc (v : B) * π g = (v : B) * π g * (star (v : B) * (v : B)) := by
          rw [Unitary.star_mul_self_of_mem v.2, mul_one]
      _ = ((v : B) * π g * star (v : B)) * (v : B) := by simp only [mul_assoc]
      _ = π (shiftAut α 1 g) * (v : B) := by rw [h]
  have hm1 : ∀ g, star (v : B) * π g = π (shiftAut α (-1) g) * star (v : B) := fun g => by
    have h := h1 (shiftAut α (-1) g)
    rw [← shiftAut_add, add_neg_cancel, shiftAut_zero] at h
    calc star (v : B) * π g = star (v : B) * (π g * (v : B)) * star (v : B) := by
          rw [mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem v.2, mul_one]
      _ = star (v : B) * ((v : B) * π (shiftAut α (-1) g)) * star (v : B) := by rw [← h]
      _ = (star (v : B) * (v : B)) * π (shiftAut α (-1) g) * star (v : B) := by
          simp only [mul_assoc]
      _ = π (shiftAut α (-1) g) * star (v : B) := by rw [Unitary.star_mul_self_of_mem v.2, one_mul]
  induction k using Int.induction_on generalizing f with
  | zero =>
    simp [shiftAut_zero]
  | succ n ih =>
    rw [zpow_add, zpow_one, Submonoid.coe_mul, mul_assoc, h1, ← mul_assoc, ih, mul_assoc,
      ← shiftAut_add]
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Submonoid.coe_mul]
    have hinv : ((v⁻¹ : unitary B) : B) = star (v : B) := rfl
    rw [hinv, mul_assoc, hm1, ← mul_assoc, ih, mul_assoc, ← shiftAut_add]

private noncomputable def algLift {B : Type} [CStarAlgebra B]
    (π : C(X, ℂ) →⋆ₐ[ℂ] B) (v : unitary B) (hcov : OMA.S_mo_338093.IsCovariantPair α π v) :
    TwistedAlg X α →⋆ₐ[ℂ] B where
  toFun a := a.toFinsupp.sum fun k f => π f * ((v ^ k : unitary B) : B)
  map_one' := by
    change (Finsupp.single 0 (1 : C(X, ℂ))).sum (fun k f => π f * ((v ^ k : unitary B) : B)) = 1
    rw [Finsupp.sum_single_index]
    · simp
    · simp
  map_zero' := by
    change (0 : ℤ →₀ C(X, ℂ)).sum (fun k f => π f * ((v ^ k : unitary B) : B)) = 0
    simp
  map_add' a b := by
    change (a.toFinsupp + b.toFinsupp).sum (fun k f => π f * ((v ^ k : unitary B) : B)) =
      a.toFinsupp.sum (fun k f => π f * ((v ^ k : unitary B) : B)) +
      b.toFinsupp.sum (fun k f => π f * ((v ^ k : unitary B) : B))
    rw [Finsupp.sum_add_index]
    · intro k; simp
    · intro k f₁ f₂; simp [map_add, add_mul]
  commutes' c := by
    change (Finsupp.single 0 (algebraMap ℂ C(X, ℂ) c)).sum
      (fun k f => π f * ((v ^ k : unitary B) : B)) = algebraMap ℂ B c
    rw [Finsupp.sum_single_index]
    · simp only [zpow_zero, OneMemClass.coe_one, mul_one]
      exact π.commutes c
    · simp
  map_mul' a b := by
    have hsingle : ∀ k f,
        (single k f : TwistedAlg X α).toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) =
          π f * ((v ^ k : unitary B) : B) := fun k f => by
      change (Finsupp.single k f).sum (fun j g => π g * ((v ^ j : unitary B) : B)) = _
      rw [Finsupp.sum_single_index]
      simp
    have hadd : ∀ x y : TwistedAlg X α,
        (x + y).toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) =
          x.toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) +
          y.toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) := fun x y => by
      change (x.toFinsupp + y.toFinsupp).sum _ = _
      rw [Finsupp.sum_add_index]
      · intro k; simp
      · intro k f₁ f₂; simp [map_add, add_mul]
    have hzero : (0 : TwistedAlg X α).toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) = 0 := by
      change (0 : ℤ →₀ C(X, ℂ)).sum (fun j g => π g * ((v ^ j : unitary B) : B)) = 0; simp
    induction a using induction_linear with
    | h0 => simp [hzero]
    | hadd a₁ a₂ ha₁ ha₂ =>
      simp only [add_mul, hadd, ha₁, ha₂]
    | hsingle j f =>
      induction b using induction_linear with
      | h0 => simp [hzero]
      | hadd b₁ b₂ hb₁ hb₂ =>
        simp only [mul_add, hadd, hb₁, hb₂]
      | hsingle m g =>
        rw [mul_single_single, hsingle, hsingle, hsingle, map_mul, zpow_add, Submonoid.coe_mul]
        calc π f * π (shiftAut α j g) * (((v ^ j : unitary B) : B) * ((v ^ m : unitary B) : B))
            = π f * (π (shiftAut α j g) * ((v ^ j : unitary B) : B)) * ((v ^ m : unitary B) : B) := by
                simp only [mul_assoc]
          _ = π f * (((v ^ j : unitary B) : B) * π g) * ((v ^ m : unitary B) : B) := by
                rw [unitary_zpow_covariant hcov j g]
          _ = π f * ((v ^ j : unitary B) : B) * (π g * ((v ^ m : unitary B) : B)) := by
                simp only [mul_assoc]
  map_star' a := by
    have hsingle : ∀ k f,
        (single k f : TwistedAlg X α).toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) =
          π f * ((v ^ k : unitary B) : B) := fun k f => by
      change (Finsupp.single k f).sum (fun j g => π g * ((v ^ j : unitary B) : B)) = _
      rw [Finsupp.sum_single_index]
      simp
    have hadd : ∀ x y : TwistedAlg X α,
        (x + y).toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) =
          x.toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) +
          y.toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) := fun x y => by
      change (x.toFinsupp + y.toFinsupp).sum _ = _
      rw [Finsupp.sum_add_index]
      · intro k; simp
      · intro k f₁ f₂; simp [map_add, add_mul]
    have hzero : (0 : TwistedAlg X α).toFinsupp.sum (fun j g => π g * ((v ^ j : unitary B) : B)) = 0 := by
      change (0 : ℤ →₀ C(X, ℂ)).sum (fun j g => π g * ((v ^ j : unitary B) : B)) = 0; simp
    induction a using induction_linear with
    | h0 => simp [hzero]
    | hadd a₁ a₂ ha₁ ha₂ =>
      simp only [star_add, hadd, ha₁, ha₂]
    | hsingle j f =>
      rw [star_single, hsingle, hsingle, star_mul, ← map_star]
      have hstarv : star ((v ^ j : unitary B) : B) = ((v ^ (-j) : unitary B) : B) := by
        rw [zpow_neg]
        rfl
      rw [hstarv, unitary_zpow_covariant hcov (-j) (star f)]

private lemma algLift_comp_ι₀ {B : Type} [CStarAlgebra B]
    (π : C(X, ℂ) →⋆ₐ[ℂ] B) (v : unitary B) (hcov : OMA.S_mo_338093.IsCovariantPair α π v) :
    (algLift π v hcov).comp ι₀ = π := by
  ext f
  change (Finsupp.single 0 f).sum (fun k g => π g * ((v ^ k : unitary B) : B)) = π f
  rw [Finsupp.sum_single_index]
  · simp
  · simp

private lemma algLift_u₀ {B : Type} [CStarAlgebra B]
    (π : C(X, ℂ) →⋆ₐ[ℂ] B) (v : unitary B) (hcov : OMA.S_mo_338093.IsCovariantPair α π v) :
    algLift π v hcov ((u₀ : unitary (TwistedAlg X α)) : TwistedAlg X α) = (v : B) := by
  change (Finsupp.single 1 (1 : C(X, ℂ))).sum (fun k g => π g * ((v ^ k : unitary B) : B)) = (v : B)
  rw [Finsupp.sum_single_index]
  · simp
  · simp

private lemma algHom_eq_of_eq_on_gens {B : Type} [CStarAlgebra B]
    {Φ Ψ : TwistedAlg X α →⋆ₐ[ℂ] B}
    (hι : Φ.comp ι₀ = Ψ.comp ι₀)
    (hu : Φ ((u₀ : unitary (TwistedAlg X α)) : TwistedAlg X α) =
      Ψ ((u₀ : unitary (TwistedAlg X α)) : TwistedAlg X α)) :
    Φ = Ψ := by
  have hzpow : ∀ k : ℤ,
      Φ ((u₀ ^ k : unitary (TwistedAlg X α)) : TwistedAlg X α) =
      Ψ ((u₀ ^ k : unitary (TwistedAlg X α)) : TwistedAlg X α) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add, zpow_one, Submonoid.coe_mul, map_mul, map_mul, ih, hu]
    | pred n ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Submonoid.coe_mul, map_mul, map_mul, ih]
      have hinv : ((u₀⁻¹ : unitary (TwistedAlg X α)) : TwistedAlg X α) =
          star ((u₀ : unitary (TwistedAlg X α)) : TwistedAlg X α) := rfl
      rw [hinv, map_star, map_star, hu]
  ext a
  induction a using induction_linear with
  | h0 => simp
  | hadd a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]
  | hsingle k f =>
    rw [single_eq_ι₀_mul_u₀_zpow, map_mul, map_mul, hzpow k]
    have hf : Φ (ι₀ f) = Ψ (ι₀ f) := DFunLike.congr_fun hι f
    rw [hf]

/-! ## Section 3: Universal C*-seminorm and existence of the full crossed product -/

private noncomputable def l1Bound (a : TwistedAlg X α) : ℝ :=
  ∑ k ∈ a.toFinsupp.support, ‖a.toFinsupp k‖

private lemma cstarSeminorm_le_l1Bound (p : CStarSeminorm (TwistedAlg X α)) (a : TwistedAlg X α) :
    p.toFun a ≤ l1Bound a := by
  have hι : ∀ f : C(X, ℂ), p.toFun (ι₀ f) ≤ ‖f‖ := fun f => by
    have hcomp := NonUnitalStarAlgHom.norm_apply_le ((CSNCompletion.toCompl p).comp ι₀) f
    simpa [CSNCompletion.norm_toCompl] using hcomp
  have hsum : ∀ (s : Finset ℤ) (g : ℤ → TwistedAlg X α),
      p.toFun (∑ k ∈ s, g k) ≤ ∑ k ∈ s, p.toFun (g k) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [p.map_zero]
    | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (p.add_le _ _).trans (add_le_add le_rfl ih)
  calc p.toFun a
      = p.toFun (∑ k ∈ a.toFinsupp.support, single k (a.toFinsupp k)) := by
          conv_lhs => rw [eq_sum_single a]
    _ ≤ ∑ k ∈ a.toFinsupp.support, p.toFun (single k (a.toFinsupp k)) := hsum _ _
    _ ≤ ∑ k ∈ a.toFinsupp.support, ‖a.toFinsupp k‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [single_eq_ι₀_mul_u₀_zpow]
          have h1 := p.mul_le (ι₀ (a.toFinsupp k)) ((u₀ ^ k : unitary (TwistedAlg X α)) : TwistedAlg X α)
          have h2 := hι (a.toFinsupp k)
          have h3 := p.map_unitary_le (u₀ ^ k)
          calc p.toFun (ι₀ (a.toFinsupp k) * ((u₀ ^ k : unitary (TwistedAlg X α)) : TwistedAlg X α))
              ≤ p.toFun (ι₀ (a.toFinsupp k)) * p.toFun ((u₀ ^ k : unitary (TwistedAlg X α)) : TwistedAlg X α) := h1
            _ ≤ ‖a.toFinsupp k‖ * 1 := mul_le_mul h2 h3 (p.nonneg _) (norm_nonneg _)
            _ = ‖a.toFinsupp k‖ := mul_one _

private def zeroSeminorm : CStarSeminorm (TwistedAlg X α) where
  toFun _ := 0
  nonneg _ := le_rfl
  map_zero := rfl
  add_le _ _ := by norm_num
  map_smul _ _ := by simp
  mul_le _ _ := by norm_num
  cstar _ := by norm_num

private noncomputable def maxSeminormVal (a : TwistedAlg X α) : ℝ :=
  sSup { r : ℝ | ∃ p : CStarSeminorm (TwistedAlg X α), p.toFun a = r }

private lemma maxSeminorm_set_nonempty (a : TwistedAlg X α) :
    { r : ℝ | ∃ p : CStarSeminorm (TwistedAlg X α), p.toFun a = r }.Nonempty :=
  ⟨0, zeroSeminorm, rfl⟩

private lemma maxSeminorm_set_bddAbove (a : TwistedAlg X α) :
    BddAbove { r : ℝ | ∃ p : CStarSeminorm (TwistedAlg X α), p.toFun a = r } := by
  refine ⟨l1Bound a, ?_⟩
  rintro r ⟨p, rfl⟩
  exact cstarSeminorm_le_l1Bound p a

private lemma le_maxSeminormVal (p : CStarSeminorm (TwistedAlg X α)) (a : TwistedAlg X α) :
    p.toFun a ≤ maxSeminormVal a :=
  le_csSup (maxSeminorm_set_bddAbove a) ⟨p, rfl⟩

private lemma maxSeminormVal_nonneg (a : TwistedAlg X α) : 0 ≤ maxSeminormVal a :=
  (zeroSeminorm.nonneg a).trans (le_maxSeminormVal zeroSeminorm a)

private noncomputable def maxSeminorm (X : Type) [TopologicalSpace X] [CompactSpace X]
    (α : X ≃ₜ X) : CStarSeminorm (TwistedAlg X α) where
  toFun := maxSeminormVal
  nonneg := maxSeminormVal_nonneg
  map_zero := by
    refine le_antisymm ?_ (maxSeminormVal_nonneg 0)
    refine csSup_le (maxSeminorm_set_nonempty 0) ?_
    rintro r ⟨p, rfl⟩
    simp [p.map_zero]
  add_le a b := by
    refine csSup_le (maxSeminorm_set_nonempty (a + b)) ?_
    rintro r ⟨p, rfl⟩
    exact (p.add_le a b).trans (add_le_add (le_maxSeminormVal p a) (le_maxSeminormVal p b))
  map_smul c a := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (maxSeminorm_set_nonempty (c • a)) ?_
      rintro r ⟨p, rfl⟩
      rw [p.map_smul]
      exact mul_le_mul_of_nonneg_left (le_maxSeminormVal p a) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, norm_zero, zero_mul]
        exact maxSeminormVal_nonneg 0
      · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hpos]
        refine csSup_le (maxSeminorm_set_nonempty a) ?_
        rintro r ⟨p, rfl⟩
        rw [le_div_iff₀' hpos, ← p.map_smul]
        exact le_maxSeminormVal p (c • a)
  mul_le a b := by
    refine csSup_le (maxSeminorm_set_nonempty (a * b)) ?_
    rintro r ⟨p, rfl⟩
    exact (p.mul_le a b).trans
      (mul_le_mul (le_maxSeminormVal p a) (le_maxSeminormVal p b)
        (p.nonneg b) (maxSeminormVal_nonneg a))
  cstar a := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (maxSeminorm_set_nonempty (star a * a)) ?_
      rintro r ⟨p, rfl⟩
      rw [p.cstar]
      exact pow_le_pow_left₀ (p.nonneg a) (le_maxSeminormVal p a) 2
    · have hle : maxSeminormVal a ≤ Real.sqrt (maxSeminormVal (star a * a)) := by
        refine csSup_le (maxSeminorm_set_nonempty a) ?_
        rintro r ⟨p, rfl⟩
        have hsq : p.toFun a ^ 2 ≤ maxSeminormVal (star a * a) := by
          rw [← p.cstar]
          exact le_maxSeminormVal p (star a * a)
        calc p.toFun a = Real.sqrt (p.toFun a ^ 2) := (Real.sqrt_sq (p.nonneg a)).symm
          _ ≤ Real.sqrt (maxSeminormVal (star a * a)) := Real.sqrt_le_sqrt hsq
      have hsq := pow_le_pow_left₀ (maxSeminormVal_nonneg a) hle 2
      rwa [Real.sq_sqrt (maxSeminormVal_nonneg (star a * a))] at hsq

private theorem exists_fullCrossedProduct (X : Type) [TopologicalSpace X] [CompactSpace X]
    (α : X ≃ₜ X) :
    ∃ (A : Type) (_ : CStarAlgebra A) (ι : C(X, ℂ) →⋆ₐ[ℂ] A) (u : unitary A),
      OMA.S_mo_338093.IsFullCrossedProduct α A ι u := by
  let p := maxSeminorm X α
  let A := CSNCompletion p
  let q : TwistedAlg X α →⋆ₐ[ℂ] A := CSNCompletion.toCompl p
  let ι : C(X, ℂ) →⋆ₐ[ℂ] A := q.comp ι₀
  let u₀' : unitary (TwistedAlg X α) := u₀
  let u : unitary A :=
    ⟨q (u₀' : TwistedAlg X α), Unitary.mem_iff.mpr ⟨by
      rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem u₀'.2, map_one], by
      rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem u₀'.2, map_one]⟩⟩
  refine ⟨A, inferInstance, ι, u, ?_, ?_⟩
  · intro f
    change q (u₀' : TwistedAlg X α) * q (ι₀ f) * star (q (u₀' : TwistedAlg X α)) =
      q (ι₀ (f.comp (α.symm : C(X, X))))
    rw [← map_star, ← map_mul, ← map_mul, u₀_covariant]
  · intro B _ π v hcov
    let Φ₀ : TwistedAlg X α →⋆ₐ[ℂ] B := algLift π v hcov
    let pΦ : CStarSeminorm (TwistedAlg X α) :=
      { toFun := fun a => ‖Φ₀ a‖
        nonneg := fun a => norm_nonneg _
        map_zero := by simp
        add_le := fun a b => by rw [map_add]; exact norm_add_le _ _
        map_smul := fun c a => by rw [map_smul, norm_smul]
        mul_le := fun a b => by rw [map_mul]; exact norm_mul_le _ _
        cstar := fun a => by rw [map_mul, map_star, CStarRing.norm_star_mul_self, sq] }
    have hbound : ∀ a, ‖Φ₀ a‖ ≤ p.toFun a := fun a => le_maxSeminormVal pΦ a
    let Φ : A →⋆ₐ[ℂ] B := CSNCompletion.lift p Φ₀ hbound
    have hΦ_comp : Φ.comp q = Φ₀ := CSNCompletion.lift_comp_toCompl p Φ₀ hbound
    refine ⟨Φ, ⟨?_, ?_⟩, ?_⟩
    · calc Φ.comp ι = (Φ.comp q).comp ι₀ := rfl
        _ = Φ₀.comp ι₀ := by rw [hΦ_comp]
        _ = π := algLift_comp_ι₀ π v hcov
    · calc Φ (u : A) = (Φ.comp q) (u₀' : TwistedAlg X α) := rfl
        _ = Φ₀ (u₀' : TwistedAlg X α) := by rw [hΦ_comp]
        _ = (v : B) := algLift_u₀ π v hcov
    · rintro Ψ ⟨hΨι, hΨu⟩
      refine CSNCompletion.hom_ext p ?_
      rw [hΦ_comp]
      refine algHom_eq_of_eq_on_gens ?_ ?_
      · calc (Ψ.comp q).comp ι₀ = Ψ.comp ι := rfl
          _ = π := hΨι
          _ = Φ₀.comp ι₀ := (algLift_comp_ι₀ π v hcov).symm
      · calc (Ψ.comp q) (u₀' : TwistedAlg X α) = Ψ (u : A) := rfl
          _ = (v : B) := hΨu
          _ = Φ₀ (u₀' : TwistedAlg X α) := (algLift_u₀ π v hcov).symm

end TwistedAlg

/-! ## Section 4: Character space identification and noncommutativity -/

private noncomputable def evalStarAlgHom {X : Type} [TopologicalSpace X] [CompactSpace X]
    (x : X) : C(X, ℂ) →⋆ₐ[ℂ] ℂ where
  toFun f := f x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private lemma circle_mem_unitary (z : Circle) : (z : ℂ) ∈ unitary ℂ := by
  rw [Unitary.mem_iff]
  have hz : (star (z : ℂ)) * (z : ℂ) = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', Circle.norm_coe]
    norm_num
  exact ⟨hz, by rw [mul_comm, hz]⟩

private noncomputable def characterSpaceHomeo {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (α : X ≃ₜ X)
    {A : Type} [CStarAlgebra A] {ι : C(X, ℂ) →⋆ₐ[ℂ] A} {u : unitary A}
    (hcp : OMA.S_mo_338093.IsFullCrossedProduct α A ι u) :
    WeakDual.characterSpace ℂ A ≃ₜ {x : X // α x = x} × Circle := by
  let xOf : WeakDual.characterSpace ℂ A → X := fun φ =>
    (WeakDual.CharacterSpace.homeoEval X ℂ).symm
      (WeakDual.CharacterSpace.compContinuousMap ι φ)
  have hxOf_eval : ∀ (φ : WeakDual.characterSpace ℂ A) (f : C(X, ℂ)),
      φ (ι f) = f (xOf φ) := by
    intro φ f
    have h := (WeakDual.CharacterSpace.homeoEval X ℂ).apply_symm_apply
      (WeakDual.CharacterSpace.compContinuousMap ι φ)
    have h' := DFunLike.congr_fun h f
    exact h'.symm
  have hz_mem : ∀ φ : WeakDual.characterSpace ℂ A, φ (u : A) ∈ Submonoid.unitSphere ℂ := by
    intro φ
    change φ (u : A) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖φ (u : A)‖ ^ 2 = 1 := by
      have h1 : star (φ (u : A)) * φ (u : A) = 1 := by
        rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem u.2, map_one]
      have h2 := congrArg (fun w : ℂ => w.re) h1
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.one_re] at h2
      exact h2
    nlinarith [norm_nonneg (φ (u : A))]
  have hx_fix : ∀ φ : WeakDual.characterSpace ℂ A, α (xOf φ) = xOf φ := by
    intro φ
    have hsymm : α.symm (xOf φ) = xOf φ := by
      apply (WeakDual.CharacterSpace.homeoEval X ℂ).injective
      ext f
      change f (α.symm (xOf φ)) = f (xOf φ)
      calc f (α.symm (xOf φ))
          = (f.comp (α.symm : C(X, X))) (xOf φ) := rfl
        _ = φ (ι (f.comp (α.symm : C(X, X)))) := (hxOf_eval φ _).symm
        _ = φ ((u : A) * ι f * star (u : A)) := by rw [← hcp.1 f]
        _ = φ (u : A) * φ (ι f) * star (φ (u : A)) := by rw [map_mul, map_mul, map_star]
        _ = (φ (u : A) * star (φ (u : A))) * φ (ι f) := by ring
        _ = φ ((u : A) * star (u : A)) * φ (ι f) := by rw [map_mul, map_star]
        _ = f (xOf φ) := by rw [Unitary.mul_star_self_of_mem u.2, map_one, one_mul, hxOf_eval]
    calc α (xOf φ) = α (α.symm (xOf φ)) := by rw [hsymm]
      _ = xOf φ := α.apply_symm_apply _
  let fwd : WeakDual.characterSpace ℂ A → {x : X // α x = x} × Circle :=
    fun φ => (⟨xOf φ, hx_fix φ⟩, ⟨φ (u : A), hz_mem φ⟩)
  have hfwd_cont : Continuous fwd := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (WeakDual.CharacterSpace.homeoEval X ℂ).symm.continuous.comp
        (WeakDual.CharacterSpace.compContinuousMap ι).continuous
    · refine Continuous.subtype_mk ?_ _
      exact (WeakDual.eval_continuous (u : A)).comp continuous_subtype_val
  let bwd : {x : X // α x = x} × Circle → WeakDual.characterSpace ℂ A := fun p =>
    let π := evalStarAlgHom p.1.1
    let v : unitary ℂ := ⟨(p.2 : ℂ), circle_mem_unitary p.2⟩
    have hcov : OMA.S_mo_338093.IsCovariantPair α π v := by
      intro f
      change (p.2 : ℂ) * f p.1.1 * star (p.2 : ℂ) = f (α.symm p.1.1)
      have hfix' : α.symm p.1.1 = p.1.1 := by
        calc α.symm p.1.1 = α.symm (α p.1.1) := by rw [p.1.2]
          _ = p.1.1 := α.symm_apply_apply _
      have hmul : (p.2 : ℂ) * star (p.2 : ℂ) = 1 :=
        (Unitary.mem_iff.mp (circle_mem_unitary p.2)).2
      rw [hfix']
      calc (p.2 : ℂ) * f p.1.1 * star (p.2 : ℂ)
          = ((p.2 : ℂ) * star (p.2 : ℂ)) * f p.1.1 := by ring
        _ = f p.1.1 := by rw [hmul, one_mul]
    let Φ := (hcp.2 ℂ π v hcov).choose
    WeakDual.CharacterSpace.equivAlgHom.symm Φ.toAlgHom
  have hleft : Function.LeftInverse bwd fwd := by
    intro φ
    let p := fwd φ
    let π := evalStarAlgHom p.1.1
    let v : unitary ℂ := ⟨(p.2 : ℂ), circle_mem_unitary p.2⟩
    have hcov : OMA.S_mo_338093.IsCovariantPair α π v := by
      intro f
      change (p.2 : ℂ) * f p.1.1 * star (p.2 : ℂ) = f (α.symm p.1.1)
      have hfix' : α.symm p.1.1 = p.1.1 := by
        calc α.symm p.1.1 = α.symm (α p.1.1) := by rw [p.1.2]
          _ = p.1.1 := α.symm_apply_apply _
      have hmul : (p.2 : ℂ) * star (p.2 : ℂ) = 1 :=
        (Unitary.mem_iff.mp (circle_mem_unitary p.2)).2
      rw [hfix']
      calc (p.2 : ℂ) * f p.1.1 * star (p.2 : ℂ)
          = ((p.2 : ℂ) * star (p.2 : ℂ)) * f p.1.1 := by ring
        _ = f p.1.1 := by rw [hmul, one_mul]
    let φStar : A →⋆ₐ[ℂ] ℂ :=
      { WeakDual.CharacterSpace.equivAlgHom φ with map_star' := fun a => map_star φ a }
    have huniq := (hcp.2 ℂ π v hcov).choose_spec.2 φStar ⟨by
      ext f
      exact hxOf_eval φ f, rfl⟩
    apply WeakDual.CharacterSpace.equivAlgHom.injective
    have heq : (hcp.2 ℂ π v hcov).choose = φStar := huniq.symm
    ext a
    change (hcp.2 ℂ π v hcov).choose a = φ a
    rw [heq]
    rfl
  have hright : Function.RightInverse bwd fwd := by
    rintro ⟨⟨x, hx⟩, z⟩
    let π := evalStarAlgHom x
    let v : unitary ℂ := ⟨(z : ℂ), circle_mem_unitary z⟩
    have hcov : OMA.S_mo_338093.IsCovariantPair α π v := by
      intro f
      change (z : ℂ) * f x * star (z : ℂ) = f (α.symm x)
      have hfix' : α.symm x = x := by
        calc α.symm x = α.symm (α x) := by rw [hx]
          _ = x := α.symm_apply_apply _
      have hmul : (z : ℂ) * star (z : ℂ) = 1 :=
        (Unitary.mem_iff.mp (circle_mem_unitary z)).2
      rw [hfix']
      calc (z : ℂ) * f x * star (z : ℂ)
          = ((z : ℂ) * star (z : ℂ)) * f x := by ring
        _ = f x := by rw [hmul, one_mul]
    have hspec := (hcp.2 ℂ π v hcov).choose_spec.1
    apply Prod.ext
    · apply Subtype.ext
      change xOf (bwd (⟨x, hx⟩, z)) = x
      apply (WeakDual.CharacterSpace.homeoEval X ℂ).injective
      ext f
      change f (xOf (bwd (⟨x, hx⟩, z))) = f x
      rw [← hxOf_eval]
      exact DFunLike.congr_fun hspec.1 f
    · apply Subtype.ext
      exact hspec.2
  exact Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright }) hfwd_cont

private lemma connectedComponents_equiv_of_homeo {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (e : Y ≃ₜ Fin n × Circle) :
    Nonempty (ConnectedComponents Y ≃ Fin n) := by
  let f : Y → Fin n := fun y => (e y).1
  have hf : Continuous f := continuous_fst.comp e.continuous
  let toFin : ConnectedComponents Y → Fin n := hf.connectedComponentsLift
  let ofFin : Fin n → ConnectedComponents Y := fun i => ConnectedComponents.mk (e.symm (i, 1))
  refine ⟨⟨toFin, ofFin, ?_, ?_⟩⟩
  · intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    show ConnectedComponents.mk (e.symm ((e y).1, 1)) = ConnectedComponents.mk y
    rw [ConnectedComponents.coe_eq_coe']
    have hconn : IsPreconnected (Set.range fun z : Circle => e.symm ((e y).1, z)) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _
        (e.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hmem1 : e.symm ((e y).1, 1) ∈ Set.range (fun z : Circle => e.symm ((e y).1, z)) :=
      ⟨1, rfl⟩
    have hmem2 : y ∈ Set.range (fun z : Circle => e.symm ((e y).1, z)) :=
      ⟨(e y).2, by simp⟩
    exact hconn.subset_connectedComponent hmem2 hmem1
  · intro i
    change f (e.symm (i, 1)) = i
    simp [f]

private lemma noncommutative_of_exists_ne {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (α : X ≃ₜ X) (x₀ : X) (hx₀ : α x₀ ≠ x₀)
    {A : Type} [CStarAlgebra A] {ι : C(X, ℂ) →⋆ₐ[ℂ] A} {u : unitary A}
    (hcp : OMA.S_mo_338093.IsFullCrossedProduct α A ι u) :
    ¬ ∀ a b : A, a * b = b * a := by
  let H := lp (fun _ : ℤ => ℂ) 2
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let shiftFun (d : ℤ) (ξ : H) : H :=
    ⟨fun k => ξ (k - d), by
      have hmem : Memℓp (ξ : ℤ → ℂ) 2 := lp.memℓp ξ
      rw [memℓp_gen_iff h2pos] at hmem
      show Memℓp (fun k : ℤ => ξ (k - d)) 2
      rw [memℓp_gen_iff h2pos]
      have heq : (fun k : ℤ => ‖ξ (k - d)‖ ^ (2 : ℝ≥0∞).toReal) =
          (fun k : ℤ => ‖ξ k‖ ^ (2 : ℝ≥0∞).toReal) ∘ (Equiv.subRight d) := rfl
      rw [heq]
      exact (Equiv.subRight d).summable_iff.mpr hmem⟩
  let shiftOp (d : ℤ) : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := shiftFun d
        map_add' := fun ξ η => by ext k; rfl
        map_smul' := fun c ξ => by ext k; rfl }
      1
      (fun ξ => by
        change ‖shiftFun d ξ‖ ≤ 1 * ‖ξ‖
        rw [one_mul]
        have hnorm : ‖shiftFun d ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
          have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
          have hL := lp.norm_rpow_eq_tsum h2pos (shiftFun d ξ)
          have hR := lp.norm_rpow_eq_tsum h2pos ξ
          rw [h2, Real.rpow_two] at hL hR
          rw [hL, hR]
          simpa [shiftFun] using (Equiv.subRight d).tsum_eq (fun k : ℤ => ‖ξ k‖ ^ (2 : ℝ))
        nlinarith [norm_nonneg (shiftFun d ξ), norm_nonneg ξ])
  have hshift_star : star (shiftOp 1) = shiftOp (-1) := by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    have h := (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => inner ℂ (ξ k) (shiftOp 1 η k))
    rw [← h]
    refine tsum_congr fun k => ?_
    have h1 : k - (-1 : ℤ) = k + 1 := by omega
    have h2 : (k + 1) - (1 : ℤ) = k := by omega
    change inner ℂ (ξ (k - -1)) (η k) = inner ℂ (ξ (k + 1)) (η (k + 1 - 1))
    rw [h1, h2]
  have hshift_mul_l : star (shiftOp 1) * shiftOp 1 = 1 := by
    rw [hshift_star]
    ext ξ k
    change ξ ((k - (-1 : ℤ)) - 1) = ξ k
    have h : (k - (-1 : ℤ)) - 1 = k := by omega
    rw [h]
  have hshift_mul_r : shiftOp 1 * star (shiftOp 1) = 1 := by
    rw [hshift_star]
    ext ξ k
    change ξ ((k - 1) - (-1 : ℤ)) = ξ k
    have h : (k - 1) - (-1 : ℤ) = k := by omega
    rw [h]
  let U : unitary (H →L[ℂ] H) := ⟨shiftOp 1, Unitary.mem_iff.mpr ⟨hshift_mul_l, hshift_mul_r⟩⟩
  let multFun (f : C(X, ℂ)) (ξ : H) : H :=
    ⟨fun k => f (homeoZPow α k x₀) * ξ k, by
      have hmem : Memℓp (ξ : ℤ → ℂ) 2 := lp.memℓp ξ
      rw [memℓp_gen_iff h2pos] at hmem
      show Memℓp (fun k : ℤ => f (homeoZPow α k x₀) * ξ k) 2
      rw [memℓp_gen_iff h2pos]
      have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2] at hmem ⊢
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
        (hmem.mul_left (‖f‖ ^ (2 : ℝ)))
      rw [Real.rpow_two, Real.rpow_two, Real.rpow_two, norm_mul, mul_pow]
      have hf : ‖f (homeoZPow α k x₀)‖ ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hf 2) (sq_nonneg _)⟩
  let multOp (f : C(X, ℂ)) : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := multFun f
        map_add' := fun ξ η => by ext k; exact mul_add _ _ _
        map_smul' := fun c ξ => by
          ext k
          change f (homeoZPow α k x₀) * (c * ξ k) = c * (f (homeoZPow α k x₀) * ξ k)
          ring }
      ‖f‖
      (fun ξ => by
        change ‖multFun f ξ‖ ≤ ‖f‖ * ‖ξ‖
        have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
        have hL := lp.norm_rpow_eq_tsum h2pos (multFun f ξ)
        have hR := lp.norm_rpow_eq_tsum h2pos ξ
        rw [h2, Real.rpow_two] at hL hR
        have hmem_m := (lp.memℓp (multFun f ξ)).summable h2pos
        have hmem_ξ := (lp.memℓp ξ).summable h2pos
        rw [h2] at hmem_m hmem_ξ
        have hsum_le : (∑' k : ℤ, ‖multFun f ξ k‖ ^ (2 : ℝ)) ≤
            ∑' k : ℤ, ‖f‖ ^ (2 : ℝ) * ‖ξ k‖ ^ (2 : ℝ) := by
          refine Summable.tsum_le_tsum (fun k => ?_) hmem_m (hmem_ξ.mul_left _)
          rw [Real.rpow_two, Real.rpow_two, Real.rpow_two]
          change ‖f (homeoZPow α k x₀) * ξ k‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖ξ k‖ ^ 2
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm f _) 2)
            (sq_nonneg _)
        rw [tsum_mul_left, Real.rpow_two] at hsum_le
        have hsq : ‖multFun f ξ‖ ^ 2 ≤ (‖f‖ * ‖ξ‖) ^ 2 := by
          rw [hL, mul_pow, hR]
          exact hsum_le
        nlinarith [norm_nonneg (multFun f ξ), mul_nonneg (norm_nonneg f) (norm_nonneg ξ)])
  let π : C(X, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := multOp
      map_one' := by ext ξ k; change (1 : ℂ) * ξ k = ξ k; ring
      map_mul' := fun f g => by
        ext ξ k
        change (f (homeoZPow α k x₀) * g (homeoZPow α k x₀)) * ξ k =
          f (homeoZPow α k x₀) * (g (homeoZPow α k x₀) * ξ k)
        ring
      map_zero' := by ext ξ k; change (0 : ℂ) * ξ k = 0; ring
      map_add' := fun f g => by
        ext ξ k
        change (f (homeoZPow α k x₀) + g (homeoZPow α k x₀)) * ξ k =
          f (homeoZPow α k x₀) * ξ k + g (homeoZPow α k x₀) * ξ k
        ring
      commutes' := fun c => by
        ext ξ k
        change c * ξ k = c * ξ k
        rfl
      map_star' := fun f => by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
        intro ξ η
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
        refine tsum_congr fun k => ?_
        change inner ℂ ((star (f (homeoZPow α k x₀))) * ξ k) (η k) =
          inner ℂ (ξ k) (f (homeoZPow α k x₀) * η k)
        rw [RCLike.inner_apply, RCLike.inner_apply, map_mul, RCLike.star_def, starRingEnd_self_apply]
        ring }
  have hcov : OMA.S_mo_338093.IsCovariantPair α π U := by
    intro f
    ext ξ k
    change (shiftOp 1 (multOp f (star (shiftOp 1) ξ))) k =
      f (α.symm (homeoZPow α k x₀)) * ξ k
    rw [hshift_star]
    change f (homeoZPow α (k - 1) x₀) * ξ ((k - 1) - (-1 : ℤ)) =
      f (α.symm (homeoZPow α k x₀)) * ξ k
    have hk1 : (k - 1) - (-1 : ℤ) = k := by omega
    have hk2 : k - 1 = (-1 : ℤ) + k := by omega
    rw [hk1, hk2, homeoZPow_add, homeoZPow_neg_one]
  obtain ⟨Φ, ⟨hΦι, hΦu⟩, _⟩ := hcp.2 (H →L[ℂ] H) π U hcov
  obtain ⟨g₀, hg₀_zero, hg₀_one, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := α x₀)) (isClosed_singleton (x := x₀))
    (Set.disjoint_singleton.mpr hx₀)
  let f : C(X, ℂ) := ⟨fun x => (g₀ x : ℂ), Complex.continuous_ofReal.comp g₀.continuous⟩
  have hf_x₀ : f x₀ = 1 := by
    change (g₀ x₀ : ℂ) = 1
    rw [hg₀_one (Set.mem_singleton x₀)]
    norm_num
  have hf_αx₀ : f (α x₀) = 0 := by
    change (g₀ (α x₀) : ℂ) = 0
    rw [hg₀_zero (Set.mem_singleton (α x₀))]
    norm_num
  intro hcomm
  have hcomm_apply := congrArg Φ (hcomm (u : A) (ι f))
  rw [map_mul, map_mul, hΦu] at hcomm_apply
  have hΦf : Φ (ι f) = π f := DFunLike.congr_fun hΦι f
  rw [hΦf] at hcomm_apply
  let e₀ : H := lp.single 2 (0 : ℤ) (1 : ℂ)
  have hval := congrArg (fun T : H →L[ℂ] H => (T e₀) (1 : ℤ)) hcomm_apply
  change (multOp f e₀) (1 - 1 : ℤ) = f (homeoZPow α 1 x₀) * (shiftOp 1 e₀) 1 at hval
  have hL : (multOp f e₀) (1 - 1 : ℤ) = 1 := by
    change f (homeoZPow α (1 - 1) x₀) * e₀ (1 - 1) = 1
    simp only [sub_self, homeoZPow_zero, hf_x₀, e₀, lp.single_apply_self, mul_one]
  have hR : f (homeoZPow α 1 x₀) * (shiftOp 1 e₀) 1 = 0 := by
    rw [homeoZPow_one, hf_αx₀, zero_mul]
  rw [hL, hR] at hval
  exact one_ne_zero hval

/-! ## Section 5: Morse-Smale circle diffeomorphism on `AddCircle (1 : ℝ)` -/

section MorseSmale

variable (n : ℕ)

private noncomputable def liftMap (x : ℝ) : ℝ :=
  x + (1 - Real.cos (2 * Real.pi * (n : ℝ) * x)) / (4 * Real.pi * (n : ℝ))

private lemma liftMap_hasDerivAt (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (liftMap n) (1 + (1 / 2) * Real.sin (2 * Real.pi * (n : ℝ) * x)) x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (n : ℝ) * t) (2 * Real.pi * (n : ℝ)) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (n : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * (n : ℝ) * t))
      (-Real.sin (2 * Real.pi * (n : ℝ) * x) * (2 * Real.pi * (n : ℝ))) x :=
    (Real.hasDerivAt_cos _).comp x h1
  have h3 : HasDerivAt (fun t : ℝ => 1 - Real.cos (2 * Real.pi * (n : ℝ) * t))
      (0 - (-Real.sin (2 * Real.pi * (n : ℝ) * x) * (2 * Real.pi * (n : ℝ)))) x :=
    (hasDerivAt_const x (1 : ℝ)).sub h2
  have h4 : HasDerivAt (fun t : ℝ =>
      (1 - Real.cos (2 * Real.pi * (n : ℝ) * t)) / (4 * Real.pi * (n : ℝ)))
      ((0 - (-Real.sin (2 * Real.pi * (n : ℝ) * x) * (2 * Real.pi * (n : ℝ)))) /
        (4 * Real.pi * (n : ℝ))) x :=
    h3.div_const (4 * Real.pi * (n : ℝ))
  have h5 := (hasDerivAt_id x).add h4
  have hderiv : 1 + (0 - (-Real.sin (2 * Real.pi * (n : ℝ) * x) * (2 * Real.pi * (n : ℝ)))) /
      (4 * Real.pi * (n : ℝ)) = 1 + 1 / 2 * Real.sin (2 * Real.pi * (n : ℝ) * x) := by
    field_simp
    ring
  rwa [hderiv] at h5

private lemma liftMap_strictMono (hn : 1 ≤ n) : StrictMono (liftMap n) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(liftMap_hasDerivAt n hn x).deriv]
  have hsin : -1 ≤ Real.sin (2 * Real.pi * (n : ℝ) * x) := Real.neg_one_le_sin _
  linarith

private lemma liftMap_continuous : Continuous (liftMap n) := by
  unfold liftMap
  fun_prop

private lemma liftMap_ge (hn : 1 ≤ n) (x : ℝ) : x ≤ liftMap n x := by
  unfold liftMap
  have hnum : 0 ≤ 1 - Real.cos (2 * Real.pi * (n : ℝ) * x) := by
    linarith [Real.cos_le_one (2 * Real.pi * (n : ℝ) * x)]
  have hden : 0 ≤ 4 * Real.pi * (n : ℝ) := by positivity
  have hdiv : 0 ≤ (1 - Real.cos (2 * Real.pi * (n : ℝ) * x)) / (4 * Real.pi * (n : ℝ)) :=
    div_nonneg hnum hden
  linarith

private lemma liftMap_lt_add_one (hn : 1 ≤ n) (x : ℝ) : liftMap n x < x + 1 := by
  unfold liftMap
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden : 0 < 4 * Real.pi * (n : ℝ) := by positivity
  have hnum : 1 - Real.cos (2 * Real.pi * (n : ℝ) * x) ≤ 2 := by
    linarith [Real.neg_one_le_cos (2 * Real.pi * (n : ℝ) * x)]
  have hlt : 2 < 4 * Real.pi * (n : ℝ) := by nlinarith
  have hdiv : (1 - Real.cos (2 * Real.pi * (n : ℝ) * x)) / (4 * Real.pi * (n : ℝ)) < 1 := by
    rw [div_lt_one hden]
    linarith
  linarith

private lemma liftMap_surjective (hn : 1 ≤ n) : Function.Surjective (liftMap n) := by
  intro y
  have ha : liftMap n (y - 1) ≤ y := by
    have := liftMap_lt_add_one n hn (y - 1)
    linarith
  have hb : y ≤ liftMap n y := liftMap_ge n hn y
  have hmem : y ∈ Set.Icc (liftMap n (y - 1)) (liftMap n y) := ⟨ha, hb⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y - 1 ≤ y)
    (liftMap_continuous n).continuousOn hmem
  exact ⟨x, hx⟩

private noncomputable def liftHomeo (hn : 1 ≤ n) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (liftMap n) (liftMap_strictMono n hn)
    (liftMap_surjective n hn)).toHomeomorph

private lemma liftHomeo_apply (hn : 1 ≤ n) (x : ℝ) : liftHomeo n hn x = liftMap n x :=
  rfl

private lemma liftMap_add_int (x : ℝ) (m : ℤ) : liftMap n (x + m) = liftMap n x + m := by
  unfold liftMap
  have harg : 2 * Real.pi * (n : ℝ) * (x + (m : ℝ)) =
      2 * Real.pi * (n : ℝ) * x + (((n : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]
  ring

private lemma liftHomeo_symm_add_int (hn : 1 ≤ n) (y : ℝ) (m : ℤ) :
    (liftHomeo n hn).symm (y + m) = (liftHomeo n hn).symm y + m := by
  apply (liftHomeo n hn).injective
  rw [Homeomorph.apply_symm_apply, liftHomeo_apply, liftMap_add_int, ← liftHomeo_apply n hn,
    Homeomorph.apply_symm_apply]

private lemma addCircle_eq_iff (x y : ℝ) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ m : ℤ, y = x + m := by
  rw [QuotientAddGroup.eq]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

private noncomputable def circleDiff (hn : 1 ≤ n) : AddCircle (1 : ℝ) ≃ₜ AddCircle (1 : ℝ) := by
  let fwd : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    Quotient.lift (fun x : ℝ => (liftMap n x : AddCircle (1 : ℝ))) (fun x y hxy => by
      have heq : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := Quotient.sound hxy
      obtain ⟨m, rfl⟩ := (addCircle_eq_iff x y).mp heq
      rw [liftMap_add_int, addCircle_eq_iff]
      exact ⟨m, rfl⟩)
  let bwd : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    Quotient.lift (fun y : ℝ => ((liftHomeo n hn).symm y : AddCircle (1 : ℝ))) (fun x y hxy => by
      have heq : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := Quotient.sound hxy
      obtain ⟨m, rfl⟩ := (addCircle_eq_iff x y).mp heq
      rw [liftHomeo_symm_add_int n hn x m, addCircle_eq_iff]
      exact ⟨m, rfl⟩)
  have hfwd_cont : Continuous fwd := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (liftMap_continuous n)
  have hbwd_cont : Continuous bwd := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (liftHomeo n hn).symm.continuous
  refine
    { toFun := fwd
      invFun := bwd
      left_inv := fun p => Quotient.inductionOn' p fun x => by
        change ((liftHomeo n hn).symm (liftMap n x) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
        rw [← liftHomeo_apply n hn x, Homeomorph.symm_apply_apply]
      right_inv := fun p => Quotient.inductionOn' p fun y => by
        change (liftMap n ((liftHomeo n hn).symm y) : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))
        rw [← liftHomeo_apply n hn, Homeomorph.apply_symm_apply]
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }

private lemma circleDiff_coe (hn : 1 ≤ n) (x : ℝ) :
    circleDiff n hn (x : AddCircle (1 : ℝ)) = (liftMap n x : AddCircle (1 : ℝ)) :=
  rfl

private lemma circleDiff_iterate_coe (hn : 1 ≤ n) (m : ℕ) (x : ℝ) :
    (circleDiff n hn)^[m] (x : AddCircle (1 : ℝ)) = ((liftMap n)^[m] x : AddCircle (1 : ℝ)) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, circleDiff_coe, ih]

private lemma liftMap_eq_self_iff (hn : 1 ≤ n) (x : ℝ) :
    liftMap n x = x ↔ ∃ k : ℤ, x = (k : ℝ) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : 4 * Real.pi * (n : ℝ) ≠ 0 := by positivity
  unfold liftMap
  rw [add_eq_left, div_eq_zero_iff, or_iff_left hden, sub_eq_zero, eq_comm, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul : (n : ℝ) * x = (k : ℝ) := by
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      have hk' : (2 * Real.pi) * ((n : ℝ) * x) = (2 * Real.pi) * (k : ℝ) := by linarith
      exact mul_left_cancel₀ h2pi hk'
    rw [eq_div_iff hn0, mul_comm]
    exact hmul
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    field_simp

private lemma circleDiff_eq_self_iff (hn : 1 ≤ n) (x : ℝ) :
    circleDiff n hn (x : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) ↔
      ∃ k : ℤ, x = (k : ℝ) / (n : ℝ) := by
  rw [circleDiff_coe, addCircle_eq_iff, ← liftMap_eq_self_iff n hn x]
  constructor
  · rintro ⟨m, hm⟩
    have hge := liftMap_ge n hn x
    have hlt := liftMap_lt_add_one n hn x
    have hm_le : m ≤ (0 : ℤ) := by
      have : (m : ℝ) ≤ (0 : ℝ) := by linarith
      exact_mod_cast this
    have hm_gt : (-1 : ℤ) < m := by
      have : (-1 : ℝ) < (m : ℝ) := by linarith
      exact_mod_cast this
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Int.cast_zero, add_zero] at hm
    exact hm.symm
  · intro h
    exact ⟨0, by simp [h]⟩

private noncomputable def fixedPt (j : Fin n) : AddCircle (1 : ℝ) :=
  ((j : ℝ) / (n : ℝ) : AddCircle (1 : ℝ))

private lemma fixedPt_injective (hn : 1 ≤ n) : Function.Injective (fixedPt n) := by
  intro j₁ j₂ h
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (j₁ : ℝ) / (n : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_one hn_pos]
    exact_mod_cast j₁.isLt
  have h2 : (j₂ : ℝ) / (n : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_one hn_pos]
    exact_mod_cast j₂.isLt
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico h1 h2).mp h
  have hj : (j₁ : ℝ) = (j₂ : ℝ) := by
    rwa [div_left_inj' hn_pos.ne'] at heq
  exact Fin.ext (by exact_mod_cast hj)

private lemma circleDiff_fixedPt (hn : 1 ≤ n) (j : Fin n) :
    circleDiff n hn (fixedPt n j) = fixedPt n j := by
  rw [fixedPt, circleDiff_eq_self_iff n hn]
  exact ⟨(j : ℤ), by simp⟩

private lemma exists_fixedPt_of_fix (hn : 1 ≤ n) {p : AddCircle (1 : ℝ)}
    (hp : circleDiff n hn p = p) : ∃ j : Fin n, p = fixedPt n j := by
  induction p using Quotient.inductionOn' with
  | h x =>
    obtain ⟨k, rfl⟩ := (circleDiff_eq_self_iff n hn x).mp hp
    have hn_pos : 0 < (n : ℤ) := by omega
    let r : ℤ := k % (n : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (by omega)
    have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos k hn_pos
    let j : Fin n := ⟨r.toNat, by omega⟩
    refine ⟨j, ?_⟩
    rw [fixedPt, addCircle_eq_iff]
    refine ⟨-(k / (n : ℤ)), ?_⟩
    have hdiv : (n : ℤ) * (k / (n : ℤ)) + r = k := Int.mul_ediv_add_emod k n
    have hjr : ((j : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hreal : (k : ℝ) = (n : ℝ) * ((k / (n : ℤ) : ℤ) : ℝ) + (j : ℝ) := by
      have : (k : ℤ) = (n : ℤ) * (k / (n : ℤ)) + ((j : ℕ) : ℤ) := by rw [hjr]; exact hdiv.symm
      exact_mod_cast this
    rw [hreal]
    push_cast
    field_simp
    ring

private noncomputable def fixedPointsHomeo (hn : 1 ≤ n) :
    {p : AddCircle (1 : ℝ) // circleDiff n hn p = p} ≃ₜ Fin n := by
  let toFix : Fin n → {p : AddCircle (1 : ℝ) // circleDiff n hn p = p} :=
    fun j => ⟨fixedPt n j, circleDiff_fixedPt n hn j⟩
  have hbij : Function.Bijective toFix := by
    refine ⟨fun j₁ j₂ h => fixedPt_injective n hn (congrArg Subtype.val h), ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨j, rfl⟩ := exists_fixedPt_of_fix n hn hp
    exact ⟨j, rfl⟩
  let e : Fin n ≃ {p : AddCircle (1 : ℝ) // circleDiff n hn p = p} := Equiv.ofBijective toFix hbij
  have hcont : Continuous e := continuous_of_discreteTopology
  exact (Continuous.homeoOfEquivCompactToT2 (f := e) hcont).symm

private lemma liftMap_mem_Ioo_step (hn : 1 ≤ n) (k : ℕ) {y : ℝ}
    (hy1 : (k : ℝ) / (n : ℝ) < y) (hy2 : y < ((k + 1 : ℕ) : ℝ) / (n : ℝ)) :
    y < liftMap n y ∧ liftMap n y < ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  constructor
  · have hge := liftMap_ge n hn y
    refine lt_of_le_of_ne hge ?_
    intro heq
    obtain ⟨m, rfl⟩ := (liftMap_eq_self_iff n hn y).mp heq.symm
    have hm1 : (k : ℝ) < (m : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hn_pos] at hy1
      exact hy1
    have hm2 : (m : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hn_pos] at hy2
      exact hy2
    have hm1' : (k : ℤ) < m := by exact_mod_cast hm1
    have hm2' : m < (k : ℤ) + 1 := by exact_mod_cast hm2
    omega
  · have hfix : liftMap n (((k + 1 : ℕ) : ℝ) / (n : ℝ)) = ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
      (liftMap_eq_self_iff n hn _).mpr ⟨((k + 1 : ℕ) : ℤ), by simp⟩
    rw [← hfix]
    exact liftMap_strictMono n hn hy2

private lemma liftMap_iterate_Ioo (hn : 1 ≤ n) (k : ℕ) {y : ℝ}
    (hy1 : (k : ℝ) / (n : ℝ) < y) (hy2 : y < ((k + 1 : ℕ) : ℝ) / (n : ℝ)) :
    (∀ m : ℕ, (k : ℝ) / (n : ℝ) < (liftMap n)^[m] y ∧
      (liftMap n)^[m] y < ((k + 1 : ℕ) : ℝ) / (n : ℝ)) ∧
    StrictMono (fun m : ℕ => (liftMap n)^[m] y) := by
  have hmem : ∀ m : ℕ, (k : ℝ) / (n : ℝ) < (liftMap n)^[m] y ∧
      (liftMap n)^[m] y < ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
    intro m
    induction m with
    | zero => exact ⟨hy1, hy2⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hstep := liftMap_mem_Ioo_step n hn k ih.1 ih.2
      exact ⟨ih.1.trans hstep.1, hstep.2⟩
  refine ⟨hmem, strictMono_nat_of_lt_succ fun m => ?_⟩
  rw [Function.iterate_succ_apply']
  exact (liftMap_mem_Ioo_step n hn k (hmem m).1 (hmem m).2).1

private lemma liftMap_iterate_tendsto (hn : 1 ≤ n) (k : ℕ) {y : ℝ}
    (hy1 : (k : ℝ) / (n : ℝ) < y) (hy2 : y < ((k + 1 : ℕ) : ℝ) / (n : ℝ)) :
    Tendsto (fun m : ℕ => (liftMap n)^[m] y) atTop (𝓝 (((k + 1 : ℕ) : ℝ) / (n : ℝ))) := by
  have ⟨hmem, hstrict⟩ := liftMap_iterate_Ioo n hn k hy1 hy2
  have hbdd : BddAbove (Set.range (fun m : ℕ => (liftMap n)^[m] y)) := by
    refine ⟨((k + 1 : ℕ) : ℝ) / (n : ℝ), ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (hmem m).2.le
  let L : ℝ := ⨆ m : ℕ, (liftMap n)^[m] y
  have htend : Tendsto (fun m : ℕ => (liftMap n)^[m] y) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hstrict.monotone hbdd
  have hL_ge : y ≤ L := le_ciSup hbdd 0
  have hL_le : L ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := ciSup_le fun m => (hmem m).2.le
  have hL_fix : liftMap n L = L := by
    have h1 : Tendsto (fun m : ℕ => liftMap n ((liftMap n)^[m] y)) atTop (𝓝 (liftMap n L)) :=
      (liftMap_continuous n).continuousAt.tendsto.comp htend
    have h2 : Tendsto (fun m : ℕ => liftMap n ((liftMap n)^[m] y)) atTop (𝓝 L) := by
      have heq : (fun m : ℕ => liftMap n ((liftMap n)^[m] y)) =
          (fun m : ℕ => (liftMap n)^[m + 1] y) := by
        ext m
        exact (Function.iterate_succ_apply' (liftMap n) m y).symm
      rw [heq]
      exact (tendsto_add_atTop_iff_nat 1).mpr htend
    exact tendsto_nhds_unique h1 h2
  have hL_eq : L = ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
    refine le_antisymm hL_le ?_
    by_contra hlt
    push Not at hlt
    have hstep := (liftMap_mem_Ioo_step n hn k (hy1.trans_le hL_ge) hlt).1
    linarith
  rwa [← hL_eq]

private lemma circleDiff_infinite_orbit (hn : 1 ≤ n) :
    ∃ p₀ : AddCircle (1 : ℝ),
      circleDiff n hn p₀ ≠ p₀ ∧
      Set.Infinite (Set.range (fun m : ℕ => (circleDiff n hn)^[m] p₀)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let y₀ : ℝ := 1 / (2 * (n : ℝ))
  have hy1 : ((0 : ℕ) : ℝ) / (n : ℝ) < y₀ := by
    simp only [Nat.cast_zero, zero_div, y₀]
    positivity
  have hy2 : y₀ < ((0 + 1 : ℕ) : ℝ) / (n : ℝ) := by
    simp only [zero_add, Nat.cast_one, y₀]
    have h2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    rw [div_lt_div_iff₀ h2n hn_pos]
    linarith
  have ⟨hmem, hstrict⟩ := liftMap_iterate_Ioo n hn 0 hy1 hy2
  have hinj : Function.Injective (fun m : ℕ => (circleDiff n hn)^[m] (y₀ : AddCircle (1 : ℝ))) := by
    intro m₁ m₂ heq
    dsimp only at heq
    rw [circleDiff_iterate_coe, circleDiff_iterate_coe] at heq
    have hIco : ∀ m : ℕ, (liftMap n)^[m] y₀ ∈ Set.Ico (0 : ℝ) (0 + 1) := fun m => by
      refine ⟨?_, ?_⟩
      · have := (hmem m).1
        simp only [Nat.cast_zero, zero_div] at this
        exact this.le
      · have := (hmem m).2
        simp only [zero_add, Nat.cast_one] at this
        have hle1 : (1 : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          exact_mod_cast hn
        linarith
    have hreal := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hIco m₁) (hIco m₂)).mp heq
    exact hstrict.injective hreal
  refine ⟨(y₀ : AddCircle (1 : ℝ)), ?_, Set.infinite_range_of_injective hinj⟩
  intro hfix
  have h10 : (circleDiff n hn)^[1] (y₀ : AddCircle (1 : ℝ)) =
      (circleDiff n hn)^[0] (y₀ : AddCircle (1 : ℝ)) := by
    simpa using hfix
  exact Nat.one_ne_zero (hinj h10)

private lemma minimalComponent_iff (hn : 1 ≤ n) (M : Set (AddCircle (1 : ℝ))) :
    OMA.S_mo_338093.IsMinimalComponent (circleDiff n hn) M ↔
      ∃ j : Fin n, M = {fixedPt n j} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsingleton : ∀ j : Fin n,
      OMA.S_mo_338093.IsMinimalComponent (circleDiff n hn) {fixedPt n j} := by
    intro j
    refine ⟨Set.singleton_nonempty _, isClosed_singleton, ?_, ?_⟩
    · rw [Set.image_singleton, circleDiff_fixedPt n hn j]
    · intro K hKne _ _ hKsub
      exact (Set.subset_singleton_iff_eq.mp hKsub).resolve_left hKne.ne_empty
  constructor
  · rintro ⟨⟨p, hpM⟩, hMclosed, hMinv, hMmin⟩
    have hex_fixed : ∃ j : Fin n, fixedPt n j ∈ M := by
      have hiter_mem : ∀ m : ℕ, (circleDiff n hn)^[m] p ∈ M := by
        intro m
        induction m with
        | zero => exact hpM
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          rw [← hMinv]
          exact ⟨_, ih, rfl⟩
      induction p using Quotient.inductionOn' with
      | h x =>
        let y : ℝ := Int.fract x
        have hy0 : 0 ≤ y := Int.fract_nonneg x
        have hy1 : y < 1 := Int.fract_lt_one x
        have hpx : (y : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
          rw [addCircle_eq_iff]
          refine ⟨⌊x⌋, ?_⟩
          change x = Int.fract x + (⌊x⌋ : ℝ)
          rw [Int.fract]
          ring
        let k : ℕ := ⌊(n : ℝ) * y⌋₊
        have hk_lt : k < n := by
          have hny : (n : ℝ) * y < (n : ℝ) := by nlinarith
          exact (Nat.floor_lt (by positivity)).mpr hny
        have hk_le : (k : ℝ) / (n : ℝ) ≤ y := by
          rw [div_le_iff₀ hn_pos, mul_comm]
          exact Nat.floor_le (by positivity)
        have hk_lt_succ : y < ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [lt_div_iff₀ hn_pos, mul_comm]
          push_cast
          exact Nat.lt_floor_add_one ((n : ℝ) * y)
        by_cases heq : (k : ℝ) / (n : ℝ) = y
        · refine ⟨⟨k, hk_lt⟩, ?_⟩
          change ((k : ℝ) / (n : ℝ) : AddCircle (1 : ℝ)) ∈ M
          rw [heq, hpx]
          exact hpM
        · have hy_gt : (k : ℝ) / (n : ℝ) < y := lt_of_le_of_ne hk_le heq
          have htend := liftMap_iterate_tendsto n hn k hy_gt hk_lt_succ
          have htend' : Tendsto (fun m : ℕ => (circleDiff n hn)^[m] (x : AddCircle (1 : ℝ)))
              atTop (𝓝 ((((k + 1 : ℕ) : ℝ) / (n : ℝ) : AddCircle (1 : ℝ)))) := by
            have hc := (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.tendsto.comp htend
            refine hc.congr fun m => ?_
            rw [← hpx, circleDiff_iterate_coe]
            rfl
          have hlim_mem : ((((k + 1 : ℕ) : ℝ) / (n : ℝ) : AddCircle (1 : ℝ))) ∈ M :=
            hMclosed.mem_of_tendsto htend' (Eventually.of_forall hiter_mem)
          have hfix_lim : circleDiff n hn ((((k + 1 : ℕ) : ℝ) / (n : ℝ) : AddCircle (1 : ℝ))) =
              ((((k + 1 : ℕ) : ℝ) / (n : ℝ) : AddCircle (1 : ℝ))) := by
            rw [circleDiff_eq_self_iff n hn]
            exact ⟨((k + 1 : ℕ) : ℤ), by simp⟩
          obtain ⟨j, hj⟩ := exists_fixedPt_of_fix n hn hfix_lim
          exact ⟨j, hj ▸ hlim_mem⟩
    obtain ⟨j, hjM⟩ := hex_fixed
    have hK := hsingleton j
    have heq := hMmin {fixedPt n j} hK.1 hK.2.1 hK.2.2.1 (Set.singleton_subset_iff.mpr hjM)
    exact ⟨j, heq.symm⟩
  · rintro ⟨j, rfl⟩
    exact hsingleton j

private noncomputable def minimalComponentsEquiv (hn : 1 ≤ n) :
    {M : Set (AddCircle (1 : ℝ)) | OMA.S_mo_338093.IsMinimalComponent (circleDiff n hn) M} ≃ Fin n := by
  let toMin : Fin n →
      {M : Set (AddCircle (1 : ℝ)) | OMA.S_mo_338093.IsMinimalComponent (circleDiff n hn) M} :=
    fun j => ⟨{fixedPt n j}, (minimalComponent_iff n hn {fixedPt n j}).mpr ⟨j, rfl⟩⟩
  have hbij : Function.Bijective toMin := by
    refine ⟨fun j₁ j₂ h => ?_, ?_⟩
    · have hset : ({fixedPt n j₁} : Set (AddCircle (1 : ℝ))) = {fixedPt n j₂} :=
        congrArg Subtype.val h
      exact fixedPt_injective n hn (Set.singleton_eq_singleton_iff.mp hset)
    · rintro ⟨M, hM⟩
      obtain ⟨j, rfl⟩ := (minimalComponent_iff n hn M).mp hM
      exact ⟨j, rfl⟩
  exact (Equiv.ofBijective toMin hbij).symm

end MorseSmale

end OMA.P_mo_338093

/-! ## Section 6: Final assembly -/

theorem OMA.solution : type_of% @OMA.S_mo_338093.main := by
  intro n hn
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  let X := AddCircle (1 : ℝ)
  let α : X ≃ₜ X := OMA.P_mo_338093.circleDiff n hn
  obtain ⟨p₀, hp₀_ne, hp₀_inf⟩ := OMA.P_mo_338093.circleDiff_infinite_orbit n hn
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, α,
    ⟨p₀, hp₀_inf⟩, ⟨OMA.P_mo_338093.minimalComponentsEquiv n hn⟩,
    OMA.P_mo_338093.TwistedAlg.exists_fullCrossedProduct X α, ?_⟩
  intro A _ ι u hcp
  refine ⟨OMA.P_mo_338093.noncommutative_of_exists_ne α p₀ hp₀_ne hcp, ?_⟩
  let e₁ : WeakDual.characterSpace ℂ A ≃ₜ {p : X // α p = p} × Circle :=
    OMA.P_mo_338093.characterSpaceHomeo α hcp
  let e₂ : {p : X // α p = p} × Circle ≃ₜ Fin n × Circle :=
    (OMA.P_mo_338093.fixedPointsHomeo n hn).prodCongr (Homeomorph.refl Circle)
  exact OMA.P_mo_338093.connectedComponents_equiv_of_homeo (e₁.trans e₂)
