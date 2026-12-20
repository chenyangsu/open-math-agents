import OMAStatements.S_mo_284467

/-!
# Proof of MathOverflow 284467: Relative amenability via first Hochschild cohomology

Proves the equivalence `OMA.S_mo_284467.main` characterizing relative amenability of a finite
von Neumann algebra `M` relative to a von Neumann subalgebra `N ≤ M` (existence of a norm-one
projection from the basic construction `⟨M, N⟩ = (J N J)'` onto `M`) via the vanishing of the
canonical cohomology class in the first Hochschild cohomology group
`H¹(ℂ[Γ(M')], X(M, ⟨M, N⟩))`.

The equivalence is proved for any pair of concrete von Neumann algebras `M, A : VonNeumannAlgebra H`
on a nontrivial complex Hilbert space `H`, following the construction outlined in desk notes
#2550601 and #2551452 by @Cameron-Lyons:
- Forward direction (`→`): Given a norm-one projection `E : A → M`, the tensor powers `Q` of
  evaluation at `E` form a uniformly bounded central family, so `G = P - Q ∈ X(M, A)` implements
  the canonical derivation.
- Backward direction (`←`): Given an inner implementer `G ∈ X(M, A)`, `F = P - G` is a central
  uniformly bounded family agreeing with `P` on tests supported on `M`. Acting by single-slot
  contraction sequences shows `F_n` kills commutators in every slot, whence
  `‖w(ι)‖ ^ n ≤ K * ‖w + j‖ ^ n` for all `n : ℕ`. Taking `n → ∞` yields `‖w(ι)‖ ≤ ‖w + j‖`.
  Hahn-Banach produces a central norm-one functional `ψ ∈ V^*`, and evaluating `ψ` on matrix
  coefficients together with Riesz representation and the von Neumann bicommutant theorem
  recovers a norm-one projection `E : A → M`.
-/

open scoped InnerProductSpace
open OMA.S_mo_284467

namespace OMA.P_mo_284467

universe u

section Helpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma fam_ext {A : VonNeumannAlgebra H}
    {φ ψ : BoundedMultilinearFamily A} (h : φ.form = ψ.form) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

private lemma coeff_ext {M A : VonNeumannAlgebra H}
    {φ ψ : CoeffBimodule M A} (h : φ.toFamily = ψ.toFamily) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

private lemma leftAlgHom_single (M A : VonNeumannAlgebra H)
    (u : ContractionSeq M) (c : ℂ) (φ : BoundedMultilinearFamily A) :
    leftAlgHom M A (MonoidAlgebra.single u c) φ = c • leftSeqAct u φ := by
  rw [leftAlgHom, MonoidAlgebra.lift_single, LinearMap.smul_apply]
  rfl

private lemma rightAlgHom_single (M A : VonNeumannAlgebra H)
    (u : ContractionSeq M) (c : ℂ) (φ : BoundedMultilinearFamily A) :
    rightAlgHom M A (MulOpposite.op (MonoidAlgebra.single u c)) φ = c • rightSeqAct u φ := by
  change (MulOpposite.unop (MonoidAlgebra.lift ℂ
    (Module.End ℂ (BoundedMultilinearFamily A))ᵐᵒᵖ (ContractionSeq M)
    (rightSeqHom M A) (MonoidAlgebra.single u c))) φ = c • rightSeqAct u φ
  rw [MonoidAlgebra.lift_single, MulOpposite.unop_smul, LinearMap.smul_apply]
  rfl

private lemma coeff_left_toFamily {M A : VonNeumannAlgebra H}
    (a : ContractionSeqAlgebra M) (φ : CoeffBimodule M A) :
    (a • φ).toFamily = leftAlgHom M A a φ.toFamily := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp; rfl
  | add a₁ a₂ ha₁ ha₂ =>
    rw [add_smul, map_add, LinearMap.add_apply]
    change (a₁ • φ).toFamily + (a₂ • φ).toFamily = _
    rw [ha₁, ha₂]
  | single u c =>
    change (leftCoeffAlgHom M A (MonoidAlgebra.single u c) φ).toFamily =
      leftAlgHom M A (MonoidAlgebra.single u c) φ.toFamily
    rw [leftCoeffAlgHom, leftAlgHom, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
      LinearMap.smul_apply, LinearMap.smul_apply]
    rfl

private lemma coeff_right_toFamily {M A : VonNeumannAlgebra H}
    (a : ContractionSeqAlgebra M) (φ : CoeffBimodule M A) :
    (MulOpposite.op a • φ).toFamily = rightAlgHom M A (MulOpposite.op a) φ.toFamily := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp; rfl
  | add a₁ a₂ ha₁ ha₂ =>
    rw [MulOpposite.op_add, add_smul, map_add, LinearMap.add_apply]
    change (MulOpposite.op a₁ • φ).toFamily + (MulOpposite.op a₂ • φ).toFamily = _
    rw [ha₁, ha₂]
  | single u c =>
    change (rightCoeffAlgHom M A (MulOpposite.op (MonoidAlgebra.single u c)) φ).toFamily =
      rightAlgHom M A (MulOpposite.op (MonoidAlgebra.single u c)) φ.toFamily
    change (MulOpposite.unop (MonoidAlgebra.lift ℂ (Module.End ℂ (CoeffBimodule M A))ᵐᵒᵖ
      (ContractionSeq M) (rightCoeffSeqHom M A) (MonoidAlgebra.single u c)) φ).toFamily =
      MulOpposite.unop (MonoidAlgebra.lift ℂ (Module.End ℂ (BoundedMultilinearFamily A))ᵐᵒᵖ
        (ContractionSeq M) (rightSeqHom M A) (MonoidAlgebra.single u c)) φ.toFamily
    rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single,
      MulOpposite.unop_smul, MulOpposite.unop_smul,
      LinearMap.smul_apply, LinearMap.smul_apply]
    rfl

private lemma canonicalCohomologyClass_eq_zero_iff (M A : VonNeumannAlgebra H) :
    canonicalCohomologyClass M A = 0 ↔
      ∃ G : CoeffBimodule M A, ∀ a : ContractionSeqAlgebra M,
        leftAlgHom M A a (evalPowers A) - rightAlgHom M A (MulOpposite.op a) (evalPowers A) =
          leftAlgHom M A a G.toFamily - rightAlgHom M A (MulOpposite.op a) G.toFamily := by
  rw [canonicalCohomologyClass, Submodule.Quotient.mk_eq_zero]
  change canonicalDerivation M A ∈ Set.range
      (innerDerivation (ContractionSeqAlgebra M) (CoeffBimodule M A)) ↔ _
  constructor
  · rintro ⟨G, hG⟩
    refine ⟨G, fun a => ?_⟩
    have hval := congr_arg (fun d : hochschildOneCocycles (ContractionSeqAlgebra M) (CoeffBimodule M A) =>
      (d.1 a).toFamily) hG
    change (a • G - MulOpposite.op a • G).toFamily =
      leftAlgHom M A a (evalPowers A) - rightAlgHom M A (MulOpposite.op a) (evalPowers A) at hval
    change (a • G).toFamily - (MulOpposite.op a • G).toFamily = _ at hval
    rw [coeff_left_toFamily, coeff_right_toFamily] at hval
    exact hval.symm
  · rintro ⟨G, hG⟩
    refine ⟨G, ?_⟩
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    apply coeff_ext
    change (a • G).toFamily - (MulOpposite.op a • G).toFamily =
      leftAlgHom M A a (evalPowers A) - rightAlgHom M A (MulOpposite.op a) (evalPowers A)
    rw [coeff_left_toFamily, coeff_right_toFamily]
    exact (hG a).symm

/-- Tensor powers of evaluation at a contractive map `T ∈ B(A, B(H))` with `‖T‖ ≤ 1`. -/
private noncomputable def evalPowersOf {A : VonNeumannAlgebra H}
    (T : MapSpace A) (hT : ‖T‖ ≤ 1) : BoundedMultilinearFamily A where
  form n :=
    { toFun := fun v => ∏ i : Fin n, v i T
      map_update_add' := fun v i x y => by
        classical
        have hsplit : ∀ w : Fin n → TestSpace A,
            ∏ j : Fin n, w j T = w i T * ∏ j ∈ Finset.univ.erase i, w j T := fun w =>
          (Finset.mul_prod_erase Finset.univ (fun j => w j T) (Finset.mem_univ i)).symm
        rw [hsplit (Function.update v i (x + y)), hsplit (Function.update v i x),
          hsplit (Function.update v i y)]
        simp only [Function.update_self, FunLike.coe_add, Pi.add_apply]
        have hrest : ∀ z : TestSpace A,
            ∏ j ∈ Finset.univ.erase i, Function.update v i z j T =
              ∏ j ∈ Finset.univ.erase i, v j T := fun z =>
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest (x + y), hrest x, hrest y, add_mul]
      map_update_smul' := fun v i c x => by
        classical
        have hsplit : ∀ w : Fin n → TestSpace A,
            ∏ j : Fin n, w j T = w i T * ∏ j ∈ Finset.univ.erase i, w j T := fun w =>
          (Finset.mul_prod_erase Finset.univ (fun j => w j T) (Finset.mem_univ i)).symm
        rw [hsplit (Function.update v i (c • x)), hsplit (Function.update v i x)]
        simp only [Function.update_self, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hrest : ∀ z : TestSpace A,
            ∏ j ∈ Finset.univ.erase i, Function.update v i z j T =
              ∏ j ∈ Finset.univ.erase i, v j T := fun z =>
          Finset.prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hrest (c • x), hrest x, mul_assoc] }
  uniformly_bounded := by
    refine ⟨1, zero_le_one, fun n v => ?_⟩
    change ‖∏ i : Fin n, v i T‖ ≤ 1 * ∏ i : Fin n, ‖v i‖
    rw [one_mul, norm_prod]
    refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
    calc ‖v i T‖ ≤ ‖v i‖ * ‖T‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖v i‖ * 1 := mul_le_mul_of_nonneg_left hT (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖v i‖ := mul_one _

end Helpers

section ForwardDirection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma forward_dir (M A : VonNeumannAlgebra H)
    (E : A.toStarSubalgebra →L[ℂ] M.toStarSubalgebra)
    (hEnorm : ‖E‖ ≤ 1)
    (hEfix : ∀ x : A.toStarSubalgebra, (x : H →L[ℂ] H) ∈ M → (E x : H →L[ℂ] H) = x) :
    canonicalCohomologyClass M A = 0 := by
  rw [canonicalCohomologyClass_eq_zero_iff]
  let E_map : MapSpace A :=
    LinearMap.mkContinuous
      { toFun := fun a => (E a : H →L[ℂ] H)
        map_add' := fun a b => by simp [map_add]
        map_smul' := fun c a => by simp [map_smul] }
      1
      (fun a => by
        change ‖(E a : H →L[ℂ] H)‖ ≤ 1 * ‖a‖
        rw [one_mul]
        have hcoe : ‖(E a : H →L[ℂ] H)‖ = ‖E a‖ := rfl
        rw [hcoe]
        calc ‖E a‖ ≤ ‖E‖ * ‖a‖ := E.le_opNorm a
          _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hEnorm (norm_nonneg a)
          _ = ‖a‖ := one_mul _)
  have hE_map_norm : ‖E_map‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let Q : BoundedMultilinearFamily A := evalPowersOf E_map hE_map_norm
  have hQ_central : ∀ a : ContractionSeqAlgebra M,
      leftAlgHom M A a Q = rightAlgHom M A (MulOpposite.op a) Q := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [map_add, MulOpposite.op_add, LinearMap.add_apply, ha₁, ha₂]
    | single u c =>
      rw [leftAlgHom_single, rightAlgHom_single]
      apply congr_arg (c • ·)
      apply fam_ext
      funext n
      ext v
      change ∏ i : Fin n, v i (leftMulMap A (u i.1).1 E_map) =
        ∏ i : Fin n, v i (rightMulMap A (u i.1).1 E_map)
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      ext x ξ
      change ((u i.1).1 * (E x : H →L[ℂ] H)) ξ = ((E x : H →L[ℂ] H) * (u i.1).1) ξ
      have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp (u i.1).2.1)
        (E x : H →L[ℂ] H) (E x).2
      rw [hcomm]
  let G : CoeffBimodule M A :=
    ⟨evalPowers A - Q, fun n v hv => by
      change (∏ i : Fin n, v i (inclusionMap A)) - (∏ i : Fin n, v i E_map) = 0
      apply sub_eq_zero.mpr
      refine Finset.prod_congr rfl fun i _ => ?_
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply hv i
      intro x hx
      change (x : H →L[ℂ] H) - (E x : H →L[ℂ] H) = 0
      rw [hEfix x hx, sub_self]⟩
  refine ⟨G, fun a => ?_⟩
  change leftAlgHom M A a (evalPowers A) - rightAlgHom M A (MulOpposite.op a) (evalPowers A) =
    leftAlgHom M A a (evalPowers A - Q) - rightAlgHom M A (MulOpposite.op a) (evalPowers A - Q)
  simp only [map_sub, hQ_central a]
  abel

end ForwardDirection

section BackwardDirection

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The set of commutator tests `ρ_c(v) - λ_c(v)` for contractions `c ∈ M'`. -/
private def commutatorSet (M A : VonNeumannAlgebra H) : Set (TestSpace A) :=
  { y : TestSpace A | ∃ (c : CommutantContraction M) (v : TestSpace A),
    y = dualLeftMul A c.1 v - dualRightMul A c.1 v }

/-- The `ℂ`-subspace spanned by commutator tests `ρ_c(v) - λ_c(v)`. -/
private noncomputable def commSubmodule (M A : VonNeumannAlgebra H) : Submodule ℂ (TestSpace A) :=
  Submodule.span ℂ (commutatorSet M A)

/-- The `ℂ`-subspace of test functionals supported on `M`. -/
private noncomputable def supportedSubmodule (M A : VonNeumannAlgebra H) :
    Submodule ℂ (TestSpace A) where
  carrier := { w : TestSpace A | SupportedOnM M A w }
  add_mem' := fun {w₁ w₂} h₁ h₂ T hT => by
    change w₁ T + w₂ T = 0
    rw [h₁ T hT, h₂ T hT, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {w} hw T hT => by
    change c • w T = 0
    rw [hw T hT, smul_zero]

/-- Contraction sequence equal to `c` at slot `k` and `1` at all other slots. -/
private noncomputable def singleSlotSeq (M : VonNeumannAlgebra H)
    (k : ℕ) (c : CommutantContraction M) : ContractionSeq M :=
  fun j => if j = k then c else 1

private lemma dualLeftMul_one {A : VonNeumannAlgebra H} (v : TestSpace A) :
    dualLeftMul A (1 : H →L[ℂ] H) v = v := by
  ext T
  change v (leftMulMap A 1 T) = v T
  have hT : leftMulMap A (1 : H →L[ℂ] H) T = T := by
    ext a ξ
    change ((1 : H →L[ℂ] H) * T a) ξ = T a ξ
    simp
  rw [hT]

private lemma dualRightMul_one {A : VonNeumannAlgebra H} (v : TestSpace A) :
    dualRightMul A (1 : H →L[ℂ] H) v = v := by
  ext T
  change v (rightMulMap A 1 T) = v T
  have hT : rightMulMap A (1 : H →L[ℂ] H) T = T := by
    ext a ξ
    change (T a * (1 : H →L[ℂ] H)) ξ = T a ξ
    simp
  rw [hT]

private lemma central_kills_commSubmodule {M A : VonNeumannAlgebra H}
    (F : BoundedMultilinearFamily A)
    (hF : ∀ u : ContractionSeq M, leftSeqAct u F = rightSeqAct u F)
    {j : TestSpace A} (hj : j ∈ commSubmodule M A) :
    ∀ (n : ℕ) (k : Fin n) (v : Fin n → TestSpace A), F.form n (Function.update v k j) = 0 := by
  induction hj using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨c, v₀, rfl⟩
    intro n k v
    let v' : Fin n → TestSpace A := Function.update v k v₀
    have hact := congr_arg (fun φ : BoundedMultilinearFamily A => φ.form n v')
      (hF (singleSlotSeq M k.1 c))
    change F.form n (fun i : Fin n => dualLeftMul A (singleSlotSeq M k.1 c i.1).1 (v' i)) =
      F.form n (fun i : Fin n => dualRightMul A (singleSlotSeq M k.1 c i.1).1 (v' i)) at hact
    have hL : (fun i : Fin n => dualLeftMul A (singleSlotSeq M k.1 c i.1).1 (v' i)) =
        Function.update v k (dualLeftMul A c.1 v₀) := by
      funext i
      by_cases hik : i = k
      · subst hik
        simp [singleSlotSeq, v']
      · have hval : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        simp [singleSlotSeq, hval, v', hik, dualLeftMul_one]
    have hR : (fun i : Fin n => dualRightMul A (singleSlotSeq M k.1 c i.1).1 (v' i)) =
        Function.update v k (dualRightMul A c.1 v₀) := by
      funext i
      by_cases hik : i = k
      · subst hik
        simp [singleSlotSeq, v']
      · have hval : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        simp [singleSlotSeq, hval, v', hik, dualRightMul_one]
    rw [hL, hR] at hact
    have hsub := (F.form n).map_update_sub v k (dualLeftMul A c.1 v₀) (dualRightMul A c.1 v₀)
    rw [hsub, hact, sub_self]
  | zero =>
    intro n k v
    exact (F.form n).map_update_zero v k
  | add x y _ _ hx hy =>
    intro n k v
    rw [MultilinearMap.map_update_add, hx n k v, hy n k v, add_zero]
  | smul c x _ hx =>
    intro n k v
    rw [MultilinearMap.map_update_smul, hx n k v, smul_zero]

private lemma central_shift_diag {M A : VonNeumannAlgebra H}
    (F : BoundedMultilinearFamily A)
    (hF : ∀ u : ContractionSeq M, leftSeqAct u F = rightSeqAct u F)
    (n : ℕ) (w : TestSpace A) {j : TestSpace A} (hj : j ∈ commSubmodule M A) :
    F.form n (fun _ => w + j) = F.form n (fun _ => w) := by
  have hstep : ∀ m : ℕ, m ≤ n →
      F.form n (fun i : Fin n => if i.1 < m then w + j else w) = F.form n (fun _ => w) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (fun i : Fin n => if i.1 < 0 then w + j else w) = fun _ => w := by
        funext i
        simp
      rw [h0]
    | succ m ih =>
      intro hm
      let k : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      let u : Fin n → TestSpace A := fun i => if i.1 < m then w + j else w
      have hupd1 : (fun i : Fin n => if i.1 < m + 1 then w + j else w) =
          Function.update u k (w + j) := by
        funext i
        by_cases hik : i = k
        · subst hik
          simp [k]
        · have hne : i.1 ≠ m := fun h => hik (Fin.ext h)
          have hlt : (i.1 < m + 1) ↔ (i.1 < m) := by omega
          simp [u, hik, hlt]
      have hupd0 : Function.update u k w = u := by
        funext i
        by_cases hik : i = k
        · subst hik
          simp [u, k]
        · simp [u, hik]
      rw [hupd1, MultilinearMap.map_update_add, hupd0,
        central_kills_commSubmodule F hF hj n k u, add_zero]
      exact ih (Nat.le_of_succ_le hm)
  have hfull := hstep n le_rfl
  have heq : (fun i : Fin n => if i.1 < n then w + j else w) = fun _ => w + j := by
    funext i
    simp [i.2]
  rwa [heq] at hfull

private lemma le_of_pow_le_const_mul_pow {a b K : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, a ^ n ≤ K * b ^ n) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  by_cases hb0 : b = 0
  · have h1 := h 1
    simp [hb0] at h1
    linarith
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    set r : ℝ := a / b
    have hr : 1 < r := (one_lt_div hbpos).mpr hlt
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    obtain ⟨n, hn⟩ := exists_nat_gt (K / (r - 1))
    have hpow : r ^ n ≤ K := by
      rw [div_pow, div_le_iff₀ (pow_pos hbpos n)]
      exact h n
    have hbern : 1 + (n : ℝ) * (r - 1) ≤ r ^ n := by
      have h1 := one_add_mul_le_pow (a := r - 1) (by linarith) n
      simpa [add_sub_cancel] using h1
    have hbig : K < (n : ℝ) * (r - 1) := (div_lt_iff₀ hr1).mp hn
    linarith

/-- Matrix-coefficient test functional `T ↦ ⟪ξ, T a η⟫_ℂ` in `V = B(A, B(H))^*`. -/
private noncomputable def matCoeff (A : VonNeumannAlgebra H)
    (a : A.toStarSubalgebra) (ξ η : H) : TestSpace A :=
  LinearMap.mkContinuous
    { toFun := fun T => ⟪ξ, T a η⟫_ℂ
      map_add' := fun S T => by simp
      map_smul' := fun c T => by simp }
    (‖ξ‖ * ‖a‖ * ‖η‖)
    (fun T => by
      change ‖⟪ξ, T a η⟫_ℂ‖ ≤ ‖ξ‖ * ‖a‖ * ‖η‖ * ‖T‖
      calc ‖⟪ξ, T a η⟫_ℂ‖
          ≤ ‖ξ‖ * ‖T a η‖ := norm_inner_le_norm ξ (T a η)
        _ ≤ ‖ξ‖ * (‖T a‖ * ‖η‖) :=
            mul_le_mul_of_nonneg_left ((T a).le_opNorm η) (norm_nonneg ξ)
        _ ≤ ‖ξ‖ * ((‖T‖ * ‖a‖) * ‖η‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (T.le_opNorm a) (norm_nonneg η))
              (norm_nonneg ξ)
        _ = ‖ξ‖ * ‖a‖ * ‖η‖ * ‖T‖ := by ring)

private lemma matCoeff_norm_le (A : VonNeumannAlgebra H)
    (a : A.toStarSubalgebra) (ξ η : H) :
    ‖matCoeff A a ξ η‖ ≤ ‖ξ‖ * ‖a‖ * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (norm_nonneg ξ) (norm_nonneg a)) (norm_nonneg η)) _

private lemma matCoeff_add_left (A : VonNeumannAlgebra H)
    (a : A.toStarSubalgebra) (ξ₁ ξ₂ η : H) :
    matCoeff A a (ξ₁ + ξ₂) η = matCoeff A a ξ₁ η + matCoeff A a ξ₂ η := by
  ext T
  change ⟪ξ₁ + ξ₂, T a η⟫_ℂ = ⟪ξ₁, T a η⟫_ℂ + ⟪ξ₂, T a η⟫_ℂ
  exact inner_add_left ξ₁ ξ₂ (T a η)

private lemma matCoeff_smul_left (A : VonNeumannAlgebra H)
    (a : A.toStarSubalgebra) (c : ℂ) (ξ η : H) :
    matCoeff A a (c • ξ) η = star c • matCoeff A a ξ η := by
  ext T
  change ⟪c • ξ, T a η⟫_ℂ = star c * ⟪ξ, T a η⟫_ℂ
  rw [inner_smul_left]
  rfl

private lemma matCoeff_add_right (A : VonNeumannAlgebra H)
    (a : A.toStarSubalgebra) (ξ η₁ η₂ : H) :
    matCoeff A a ξ (η₁ + η₂) = matCoeff A a ξ η₁ + matCoeff A a ξ η₂ := by
  ext T
  change ⟪ξ, T a (η₁ + η₂)⟫_ℂ = ⟪ξ, T a η₁⟫_ℂ + ⟪ξ, T a η₂⟫_ℂ
  rw [map_add, inner_add_right]

private lemma matCoeff_smul_right (A : VonNeumannAlgebra H)
    (a : A.toStarSubalgebra) (c : ℂ) (ξ η : H) :
    matCoeff A a ξ (c • η) = c • matCoeff A a ξ η := by
  ext T
  change ⟪ξ, T a (c • η)⟫_ℂ = c * ⟪ξ, T a η⟫_ℂ
  rw [map_smul, inner_smul_right]

private lemma matCoeff_add_arg (A : VonNeumannAlgebra H)
    (a b : A.toStarSubalgebra) (ξ η : H) :
    matCoeff A (a + b) ξ η = matCoeff A a ξ η + matCoeff A b ξ η := by
  ext T
  change ⟪ξ, T (a + b) η⟫_ℂ = ⟪ξ, T a η⟫_ℂ + ⟪ξ, T b η⟫_ℂ
  rw [map_add, FunLike.coe_add, Pi.add_apply, inner_add_right]

private lemma matCoeff_smul_arg (A : VonNeumannAlgebra H)
    (c : ℂ) (a : A.toStarSubalgebra) (ξ η : H) :
    matCoeff A (c • a) ξ η = c • matCoeff A a ξ η := by
  ext T
  change ⟪ξ, T (c • a) η⟫_ℂ = c * ⟪ξ, T a η⟫_ℂ
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, inner_smul_right]

private lemma dualLeftMul_matCoeff (A : VonNeumannAlgebra H)
    (u : H →L[ℂ] H) (a : A.toStarSubalgebra) (ξ η : H) :
    dualLeftMul A u (matCoeff A a ξ η) = matCoeff A a ((star u) ξ) η := by
  ext T
  change ⟪ξ, (u * T a) η⟫_ℂ = ⟪(star u) ξ, T a η⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rfl

private lemma dualRightMul_matCoeff (A : VonNeumannAlgebra H)
    (u : H →L[ℂ] H) (a : A.toStarSubalgebra) (ξ η : H) :
    dualRightMul A u (matCoeff A a ξ η) = matCoeff A a ξ (u η) := by
  ext T
  rfl

private lemma matCoeff_supportedOnM (M A : VonNeumannAlgebra H)
    (a : A.toStarSubalgebra) (ha : (a : H →L[ℂ] H) ∈ M) (ξ η : H) :
    SupportedOnM M A (matCoeff A a ξ η) := by
  intro T hT
  change ⟪ξ, T a η⟫_ℂ = 0
  rw [hT a ha]
  simp

private lemma hahn_banach_extend_contractive
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Submodule ℂ E) (f : W →ₗ[ℂ] ℂ) (hf : ∀ x : W, ‖f x‖ ≤ ‖x‖) :
    ∃ ψ : StrongDual ℂ E, (∀ x : W, ψ x = f x) ∧ (∀ v : E, ‖ψ v‖ ≤ ‖v‖) := by
  let fL : StrongDual ℂ W :=
    LinearMap.mkContinuous f 1 (fun x => by simpa [one_mul] using hf x)
  have hfL : ‖fL‖ ≤ 1 := LinearMap.mkContinuous_norm_le f zero_le_one _
  obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq W fL
  refine ⟨ψ, hψ_ext, fun v => ?_⟩
  calc ‖ψ v‖ ≤ ‖ψ‖ * ‖v‖ := ψ.le_opNorm v
    _ = ‖fL‖ * ‖v‖ := by rw [hψ_norm]
    _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hfL (norm_nonneg v)
    _ = ‖v‖ := one_mul _

private lemma exists_contractive_extension_vanishing_on
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (S J : Submodule ℂ E) (f : E →ₗ[ℂ] ℂ)
    (hbound : ∀ w ∈ S, ∀ j ∈ J, ‖f w‖ ≤ ‖w + j‖) :
    ∃ ψ : StrongDual ℂ E,
      (∀ v : E, ‖ψ v‖ ≤ ‖v‖) ∧
      (∀ w ∈ S, ψ w = f w) ∧
      (∀ j ∈ J, ψ j = 0) := by
  let W : Submodule ℂ E := S ⊔ J
  have hwell : ∀ (w₁ w₂ j₁ j₂ : E),
      w₁ ∈ S → w₂ ∈ S → j₁ ∈ J → j₂ ∈ J →
      w₁ + j₁ = w₂ + j₂ → f w₁ = f w₂ := by
    intro w₁ w₂ j₁ j₂ hw₁ hw₂ hj₁ hj₂ heq
    have hdiff : (w₁ - w₂) + (j₁ - j₂) = 0 := by
      rw [sub_add_sub_comm, sub_eq_zero.mpr heq]
    have hle := hbound (w₁ - w₂) (S.sub_mem hw₁ hw₂) (j₁ - j₂) (J.sub_mem hj₁ hj₂)
    rw [hdiff, norm_zero] at hle
    have h0' : f (w₁ - w₂) = 0 := norm_le_zero_iff.mp hle
    rw [map_sub] at h0'
    exact sub_eq_zero.mp h0'
  let ψ₀_fun : W → ℂ := fun x => f (Classical.choose (Submodule.mem_sup.mp x.2))
  have hψ₀_spec : ∀ (x : W) (w j : E),
      w ∈ S → j ∈ J → w + j = x.1 → ψ₀_fun x = f w := by
    intro x w j hw hj heq
    have hspec := Classical.choose_spec (Submodule.mem_sup.mp x.2)
    rcases hspec with ⟨hw₀, j₀, hj₀, heq₀⟩
    exact hwell _ w j₀ j hw₀ hw hj₀ hj (heq₀.trans heq.symm)
  let ψ₀_lin : W →ₗ[ℂ] ℂ :=
    { toFun := ψ₀_fun
      map_add' := fun x y => by
        rcases Submodule.mem_sup.mp x.2 with ⟨w₁, hw₁, j₁, hj₁, hx⟩
        rcases Submodule.mem_sup.mp y.2 with ⟨w₂, hw₂, j₂, hj₂, hy⟩
        have hxy : (w₁ + w₂) + (j₁ + j₂) = (x + y).1 := by
          change (w₁ + w₂) + (j₁ + j₂) = x.1 + y.1
          rw [← hx, ← hy, add_add_add_comm]
        rw [hψ₀_spec (x + y) (w₁ + w₂) (j₁ + j₂)
          (S.add_mem hw₁ hw₂) (J.add_mem hj₁ hj₂) hxy,
          hψ₀_spec x w₁ j₁ hw₁ hj₁ hx,
          hψ₀_spec y w₂ j₂ hw₂ hj₂ hy, map_add]
      map_smul' := fun c x => by
        rcases Submodule.mem_sup.mp x.2 with ⟨w, hw, j, hj, hx⟩
        have hcx : (c • w) + (c • j) = (c • x).1 := by
          change c • w + c • j = c • x.1
          rw [← hx, smul_add]
        rw [hψ₀_spec (c • x) (c • w) (c • j)
          (S.smul_mem c hw) (J.smul_mem c hj) hcx,
          hψ₀_spec x w j hw hj hx, map_smul]
        rfl }
  have hψ₀_bd : ∀ x : W, ‖ψ₀_lin x‖ ≤ ‖x‖ := by
    intro x
    rcases Submodule.mem_sup.mp x.2 with ⟨w, hw, j, hj, hx⟩
    change ‖ψ₀_fun x‖ ≤ ‖x‖
    rw [hψ₀_spec x w j hw hj hx]
    have hnormx : ‖x‖ = ‖x.1‖ := rfl
    rw [hnormx, ← hx]
    exact hbound w hw j hj
  obtain ⟨ψ, hψ_ext, hψ_bd⟩ := hahn_banach_extend_contractive W ψ₀_lin hψ₀_bd
  refine ⟨ψ, hψ_bd, ?_, ?_⟩
  · intro w hw
    have hwW : w ∈ W := Submodule.mem_sup_left hw
    have h1 := hψ_ext ⟨w, hwW⟩
    change ψ w = ψ₀_fun ⟨w, hwW⟩ at h1
    rw [h1]
    exact hψ₀_spec ⟨w, hwW⟩ w 0 hw J.zero_mem (add_zero w)
  · intro j hj
    have hjW : j ∈ W := Submodule.mem_sup_right hj
    have h1 := hψ_ext ⟨j, hjW⟩
    change ψ j = ψ₀_fun ⟨j, hjW⟩ at h1
    rw [h1, hψ₀_spec ⟨j, hjW⟩ 0 j S.zero_mem hj (zero_add j), map_zero]

private lemma exists_central_norm_one_functional {M A : VonNeumannAlgebra H}
    (h0 : canonicalCohomologyClass M A = 0) :
    ∃ ψ : StrongDual ℂ (TestSpace A),
      (∀ v : TestSpace A, ‖ψ v‖ ≤ ‖v‖) ∧
      (∀ w : TestSpace A, SupportedOnM M A w → ψ w = w (inclusionMap A)) ∧
      (∀ (c : CommutantContraction M) (v : TestSpace A),
        ψ (dualLeftMul A c.1 v) = ψ (dualRightMul A c.1 v)) := by
  obtain ⟨G, hG⟩ := (canonicalCohomologyClass_eq_zero_iff M A).mp h0
  let F : BoundedMultilinearFamily A := evalPowers A - G.toFamily
  obtain ⟨K, _, hFbd⟩ := F.uniformly_bounded
  have hF_central : ∀ u : ContractionSeq M, leftSeqAct u F = rightSeqAct u F := by
    intro u
    have h1 := hG (MonoidAlgebra.single u (1 : ℂ))
    have hsub : leftAlgHom M A (MonoidAlgebra.single u (1 : ℂ)) F =
        rightAlgHom M A (MulOpposite.op (MonoidAlgebra.single u (1 : ℂ))) F := by
      change leftAlgHom M A (MonoidAlgebra.single u (1 : ℂ)) (evalPowers A - G.toFamily) =
        rightAlgHom M A (MulOpposite.op (MonoidAlgebra.single u (1 : ℂ))) (evalPowers A - G.toFamily)
      simp only [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp h1
    rw [leftAlgHom_single, rightAlgHom_single, one_smul, one_smul] at hsub
    exact hsub
  let evalInc : TestSpace A →ₗ[ℂ] ℂ :=
    { toFun := fun v => v (inclusionMap A)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnorm_bound : ∀ w ∈ supportedSubmodule M A, ∀ j ∈ commSubmodule M A,
      ‖evalInc w‖ ≤ ‖w + j‖ := by
    intro w hw j hj
    apply le_of_pow_le_const_mul_pow (ContinuousLinearMap.opNorm_nonneg _) (K := K)
    intro n
    have hFw : F.form n (fun _ => w) = (w (inclusionMap A)) ^ n := by
      change (∏ _i : Fin n, w (inclusionMap A)) - G.toFamily.form n (fun _ => w) = _
      rw [G.vanish_on_M n (fun _ => w) (fun _ => hw), sub_zero, Finset.prod_const, Finset.card_fin]
    have hshift := central_shift_diag F hF_central n w hj
    have hbd := hFbd n (fun _ => w + j)
    rw [Finset.prod_const, Finset.card_fin] at hbd
    calc ‖w (inclusionMap A)‖ ^ n
        = ‖(w (inclusionMap A)) ^ n‖ := (norm_pow _ n).symm
      _ = ‖F.form n (fun _ => w)‖ := by rw [hFw]
      _ = ‖F.form n (fun _ => w + j)‖ := by rw [hshift]
      _ ≤ K * ‖w + j‖ ^ n := hbd
  obtain ⟨ψ, hψ_bd, hψ_on_S, hψ_on_J⟩ :=
    exists_contractive_extension_vanishing_on (E := TestSpace A)
      (supportedSubmodule M A) (commSubmodule M A) evalInc hnorm_bound
  refine ⟨ψ, hψ_bd, fun w hw => hψ_on_S w hw, fun c v => ?_⟩
  have hmem : dualLeftMul A c.1 v - dualRightMul A c.1 v ∈ commSubmodule M A :=
    Submodule.subset_span ⟨c, v, rfl⟩
  have h0' : ψ (dualLeftMul A c.1 v - dualRightMul A c.1 v) = 0 := hψ_on_J _ hmem
  have hadd : (dualLeftMul A c.1 v - dualRightMul A c.1 v) + dualRightMul A c.1 v =
      dualLeftMul A c.1 v := by
    ext T
    exact sub_add_cancel _ _
  calc ψ (dualLeftMul A c.1 v)
      = ψ ((dualLeftMul A c.1 v - dualRightMul A c.1 v) + dualRightMul A c.1 v) :=
        congr_arg ψ hadd.symm
    _ = ψ (dualLeftMul A c.1 v - dualRightMul A c.1 v) + ψ (dualRightMul A c.1 v) :=
        ψ.map_add _ _
    _ = 0 + ψ (dualRightMul A c.1 v) := by rw [h0']
    _ = ψ (dualRightMul A c.1 v) := zero_add _

private lemma backward_dir [Nontrivial H] (M A : VonNeumannAlgebra H)
    (h0 : canonicalCohomologyClass M A = 0) :
    ∃ E : A.toStarSubalgebra →L[ℂ] M.toStarSubalgebra,
      ‖E‖ = 1 ∧ ∀ x : A.toStarSubalgebra, (x : H →L[ℂ] H) ∈ M → (E x : H →L[ℂ] H) = x := by
  obtain ⟨ψ, hψ_bd, hψ_on_M, hψ_central⟩ := exists_central_norm_one_functional h0
  let rieszFun (a : A.toStarSubalgebra) (η : H) : StrongDual ℂ H :=
    LinearMap.mkContinuous
      { toFun := fun ξ => star (ψ (matCoeff A a ξ η))
        map_add' := fun ξ₁ ξ₂ => by
          rw [matCoeff_add_left, map_add, star_add]
        map_smul' := fun c ξ => by
          rw [matCoeff_smul_left, map_smul, smul_eq_mul, star_mul', star_star]
          simp }
      (‖a‖ * ‖η‖)
      (fun ξ => by
        change ‖star (ψ (matCoeff A a ξ η))‖ ≤ ‖a‖ * ‖η‖ * ‖ξ‖
        rw [norm_star]
        calc ‖ψ (matCoeff A a ξ η)‖
            ≤ ‖matCoeff A a ξ η‖ := hψ_bd _
          _ ≤ ‖ξ‖ * ‖a‖ * ‖η‖ := matCoeff_norm_le A a ξ η
          _ = ‖a‖ * ‖η‖ * ‖ξ‖ := by ring)
  let E_vec (a : A.toStarSubalgebra) (η : H) : H :=
    (InnerProductSpace.toDual ℂ H).symm (rieszFun a η)
  have hinner : ∀ (a : A.toStarSubalgebra) (ξ η : H),
      ⟪ξ, E_vec a η⟫_ℂ = ψ (matCoeff A a ξ η) := by
    intro a ξ η
    have h1 : ⟪E_vec a η, ξ⟫_ℂ = star (ψ (matCoeff A a ξ η)) := by
      change (InnerProductSpace.toDual ℂ H) ((InnerProductSpace.toDual ℂ H).symm (rieszFun a η)) ξ = _
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [← inner_conj_symm ξ (E_vec a η), h1]
    exact star_star _
  have hE_vec_norm : ∀ (a : A.toStarSubalgebra) (η : H), ‖E_vec a η‖ ≤ ‖a‖ * ‖η‖ := by
    intro a η
    change ‖(InnerProductSpace.toDual ℂ H).symm (rieszFun a η)‖ ≤ ‖a‖ * ‖η‖
    rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg η)) _
  let E_op (a : A.toStarSubalgebra) : H →L[ℂ] H :=
    LinearMap.mkContinuous
      { toFun := E_vec a
        map_add' := fun η₁ η₂ => by
          apply ext_inner_left ℂ
          intro ξ
          rw [inner_add_right, hinner, hinner, hinner, matCoeff_add_right, map_add]
        map_smul' := fun c η => by
          apply ext_inner_left ℂ
          intro ξ
          rw [RingHom.id_apply, inner_smul_right, hinner, hinner, matCoeff_smul_right, map_smul,
            smul_eq_mul] }
      ‖a‖
      (hE_vec_norm a)
  have hE_op_norm : ∀ a : A.toStarSubalgebra, ‖E_op a‖ ≤ ‖a‖ := fun a =>
    LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _
  have hE_mem : ∀ a : A.toStarSubalgebra, E_op a ∈ M := by
    intro a
    rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
    intro u hu
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let c_op : H →L[ℂ] H := ((‖u‖⁻¹ : ℝ) : ℂ) • u
      have hc_mem : c_op ∈ M.commutant :=
        M.commutant.toStarSubalgebra.smul_mem hu ((‖u‖⁻¹ : ℝ) : ℂ)
      have hc_norm : ‖c_op‖ ≤ 1 := by
        change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ ≤ 1
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_cancel₀ hr.ne']
      let c : CommutantContraction M := ⟨c_op, hc_mem, hc_norm⟩
      have hcomm_c : c_op * E_op a = E_op a * c_op := by
        apply ContinuousLinearMap.ext
        intro η
        apply ext_inner_left ℂ
        intro ξ
        have hL : ⟪ξ, (c_op * E_op a) η⟫_ℂ = ψ (dualLeftMul A c.1 (matCoeff A a ξ η)) := by
          change ⟪ξ, c_op (E_op a η)⟫_ℂ = _
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            dualLeftMul_matCoeff]
          exact hinner a ((star c_op) ξ) η
        have hR : ⟪ξ, (E_op a * c_op) η⟫_ℂ = ψ (dualRightMul A c.1 (matCoeff A a ξ η)) := by
          change ⟪ξ, E_op a (c_op η)⟫_ℂ = _
          rw [dualRightMul_matCoeff]
          exact hinner a ξ (c_op η)
        rw [hL, hR, hψ_central c (matCoeff A a ξ η)]
      have hu_eq : ((‖u‖ : ℝ) : ℂ) • c_op = u := by
        change ((‖u‖ : ℝ) : ℂ) • (((‖u‖⁻¹ : ℝ) : ℂ) • u) = u
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
      calc u * E_op a = (((‖u‖ : ℝ) : ℂ) • c_op) * E_op a := by rw [hu_eq]
        _ = ((‖u‖ : ℝ) : ℂ) • (c_op * E_op a) := smul_mul_assoc _ _ _
        _ = ((‖u‖ : ℝ) : ℂ) • (E_op a * c_op) := by rw [hcomm_c]
        _ = E_op a * (((‖u‖ : ℝ) : ℂ) • c_op) := (mul_smul_comm _ _ _).symm
        _ = E_op a * u := by rw [hu_eq]
  have hE_fix : ∀ a : A.toStarSubalgebra, (a : H →L[ℂ] H) ∈ M → E_op a = (a : H →L[ℂ] H) := by
    intro a ha
    apply ContinuousLinearMap.ext
    intro η
    apply ext_inner_left ℂ
    intro ξ
    change ⟪ξ, E_vec a η⟫_ℂ = ⟪ξ, (a : H →L[ℂ] H) η⟫_ℂ
    rw [hinner a ξ η, hψ_on_M (matCoeff A a ξ η) (matCoeff_supportedOnM M A a ha ξ η)]
    rfl
  let E : A.toStarSubalgebra →L[ℂ] M.toStarSubalgebra :=
    LinearMap.mkContinuous
      { toFun := fun a => ⟨E_op a, hE_mem a⟩
        map_add' := fun a b => by
          apply Subtype.ext
          apply ContinuousLinearMap.ext
          intro η
          apply ext_inner_left ℂ
          intro ξ
          change ⟪ξ, E_vec (a + b) η⟫_ℂ = ⟪ξ, E_vec a η + E_vec b η⟫_ℂ
          rw [inner_add_right, hinner, hinner, hinner, matCoeff_add_arg, map_add]
        map_smul' := fun c a => by
          apply Subtype.ext
          apply ContinuousLinearMap.ext
          intro η
          apply ext_inner_left ℂ
          intro ξ
          change ⟪ξ, E_vec (c • a) η⟫_ℂ = ⟪ξ, c • E_vec a η⟫_ℂ
          rw [inner_smul_right, hinner, hinner, matCoeff_smul_arg, map_smul, smul_eq_mul] }
      1
      (fun a => by
        change ‖E_op a‖ ≤ 1 * ‖a‖
        rw [one_mul]
        exact hE_op_norm a)
  have hE_le : ‖E‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hE_ge : 1 ≤ ‖E‖ := by
    have h1_mem : ((1 : A.toStarSubalgebra) : H →L[ℂ] H) ∈ M := one_mem M
    have hE1 : (E 1 : H →L[ℂ] H) = (1 : H →L[ℂ] H) := hE_fix 1 h1_mem
    have hnorm1 : ‖(1 : H →L[ℂ] H)‖ = 1 := ContinuousLinearMap.norm_id
    have h1A : ‖(1 : A.toStarSubalgebra)‖ = 1 := hnorm1
    have h1E : ‖E 1‖ = 1 := by
      change ‖(E 1 : H →L[ℂ] H)‖ = 1
      rw [hE1, hnorm1]
    have hle := E.le_opNorm 1
    rw [h1E, h1A, mul_one] at hle
    exact hle
  refine ⟨E, le_antisymm hE_le hE_ge, fun x hx => hE_fix x hx⟩

end BackwardDirection

section MainEquivalence

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

private lemma hasNormOneProjection_iff_cohomology_zero (M A : VonNeumannAlgebra H) :
    (∃ E : A.toStarSubalgebra →L[ℂ] M.toStarSubalgebra,
      ‖E‖ = 1 ∧ ∀ x : A.toStarSubalgebra, (x : H →L[ℂ] H) ∈ M → (E x : H →L[ℂ] H) = x) ↔
    canonicalCohomologyClass M A = 0 := by
  constructor
  · rintro ⟨E, hEnorm, hEfix⟩
    exact forward_dir M A E hEnorm.le hEfix
  · exact backward_dir M A

end MainEquivalence

end OMA.P_mo_284467

theorem OMA.solution : type_of% @OMA.S_mo_284467.main := by
  intro H _ _ _ _ M N J hJ _ _ _
  exact OMA.P_mo_284467.hasNormOneProjection_iff_cohomology_zero M (basicConstruction J hJ N)
