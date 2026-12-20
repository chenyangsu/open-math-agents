import Mathlib

/-!
# 2-shifted Poisson bracket on Lie algebra cohomology

Source: https://mathoverflow.net/questions/406159
Credit: @chenyangsu

Let g be a finite-dimensional semisimple Lie algebra over a field K of characteristic zero,
equipped with a nondegenerate g-invariant symmetric bilinear form B. The Chevalley-Eilenberg
cochain algebra C*(g) = ExteriorAlgebra K (Module.Dual K g) carries the Chevalley-Eilenberg
differential d_CE of degree +1 and a natural 2-shifted Poisson bracket {.,.} of degree -2
induced by the inverse of B.

Shifting degrees by 2 (so C^p(g) sits in cohomological degree p - 2) makes (C*(g)[2], d_CE, {.,.})
a differential graded Lie algebra (dgLa) over K. We state the main claim of MO 406159:
this shifted dgLa is formal (connected by a finite zig-zag of dgLa quasi-isomorphisms to its
cohomology dgLa) and the induced graded Lie bracket on its cohomology H*(g) vanishes identically.
-/

namespace OMA.S_mo_406159

universe u v w

open scoped DirectSum

/-- The Koszul sign `(-1)^k` in `K` for an integer `k : ℤ`. -/
abbrev sign (K : Type u) [Field K] (k : ℤ) : K :=
  ((k.negOnePow : ℤ) : K)

/-- The Chevalley-Eilenberg cochain algebra of a Lie algebra `L` over `K`, realized as the
exterior algebra of the dual space `Module.Dual K L`. -/
abbrev CECochain (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L] :=
  ExteriorAlgebra K (Module.Dual K L)

/-- The 2-shifted Z-grading on `CECochain K L`, placing exterior degree `p` in degree `p - 2`. -/
def ceShiftedGrading (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]
    (n : ℤ) : Submodule K (CECochain K L) :=
  if -2 ≤ n then ExteriorAlgebra.exteriorPower K (n + 2).toNat (Module.Dual K L) else ⊥

/-- The grading parity involution on `CECochain K L`, sending degree-1 generators `ι f` to `-ι f`. -/
def ceParity (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L] :
    CECochain K L →ₐ[K] CECochain K L :=
  ExteriorAlgebra.lift K ⟨-(ExteriorAlgebra.ι K), fun f => by simp⟩

/-- The algebra homomorphism into 2x2 upper-triangular matrices over `CECochain K L` used to
construct interior multiplication (contraction) by `x : L` as an odd graded derivation. -/
def ceContractAlgHom {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] (x : L) :
    CECochain K L →ₐ[K] Matrix (Fin 2) (Fin 2) (CECochain K L) :=
  ExteriorAlgebra.lift K
    ⟨{ toFun := fun f => !![-(ExteriorAlgebra.ι K f), algebraMap K (CECochain K L) (f x);
                            0, ExteriorAlgebra.ι K f]
       map_add' := fun f g => by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
       map_smul' := fun r f => by
         ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def] },
     fun f => by
       ext i j
       fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, Algebra.commutes]⟩

/-- Interior multiplication (contraction) `ι_x : C*(L) → C*(L)` of degree `-1` along `x : L`. -/
def ceContract {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] (x : L) :
    CECochain K L →ₗ[K] CECochain K L where
  toFun a := ceContractAlgHom x a 0 1
  map_add' a b := by simp
  map_smul' r a := by simp

/-- The coadjoint action of `x : L` on the dual space `Module.Dual K L`: `(x · f)(y) = -f([x, y])`. -/
def coadjointLinear {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] (x : L) :
    Module.Dual K L →ₗ[K] Module.Dual K L where
  toFun f :=
    { toFun := fun y => -f ⁅x, y⁆
      map_add' := fun y z => by simp [lie_add]; ring
      map_smul' := fun r y => by simp [lie_smul] }
  map_add' f g := by ext y; simp; ring
  map_smul' r f := by ext y; simp

/-- The algebra homomorphism into 2x2 upper-triangular matrices over `CECochain K L` used to
construct the coadjoint Lie derivative `L_x` as an even graded derivation. -/
def ceLieDerivAlgHom {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] (x : L) :
    CECochain K L →ₐ[K] Matrix (Fin 2) (Fin 2) (CECochain K L) :=
  ExteriorAlgebra.lift K
    ⟨{ toFun := fun f => !![ExteriorAlgebra.ι K f, ExteriorAlgebra.ι K (coadjointLinear x f);
                            0, ExteriorAlgebra.ι K f]
       map_add' := fun f g => by ext i j; fin_cases i <;> fin_cases j <;> simp
       map_smul' := fun r f => by ext i j; fin_cases i <;> fin_cases j <;> simp },
     fun f => by
       ext i j
       fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, ExteriorAlgebra.ι_add_mul_swap]⟩

/-- The coadjoint Lie derivative `L_x : C*(L) → C*(L)` of degree `0` along `x : L`. -/
def ceLieDeriv {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] (x : L) :
    CECochain K L →ₗ[K] CECochain K L where
  toFun a := ceLieDerivAlgHom x a 0 1
  map_add' a b := by simp
  map_smul' r a := by simp

/-- The Chevalley-Eilenberg differential `d_CE : C*(L) → C*(L)` of degree `+1`, defined via
the Cartan formula `d_CE(a) = (1/2) ∑_i ι(e^i) * L_{e_i}(a)` (independent of the basis). -/
noncomputable def ceDiff (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] : CECochain K L →ₗ[K] CECochain K L :=
  let b := Module.finBasis K L
  (2 : K)⁻¹ • ∑ i, LinearMap.mulLeft K (ExteriorAlgebra.ι K (b.dualBasis i)) ∘ₗ ceLieDeriv (b i)

/-- The natural 2-shifted Poisson bracket `{a, c} = ∑_i ε(ι_{e_i} a) * ι_{e^i} c` of degree `-2`
on `C*(L)` associated to a nondegenerate bilinear form `B`, where `e^i = B^♯(e_i^*)` is the
`B`-dual basis. -/
noncomputable def ceBracket {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]
    [Module.Finite K L] (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) :
    CECochain K L →ₗ[K] CECochain K L →ₗ[K] CECochain K L :=
  let b := Module.finBasis K L
  ∑ i,
    (LinearMap.mul K (CECochain K L)).compl₂
      (ceContract ((B.toDual hB).symm (b.dualBasis i))) ∘ₗ
    (ceParity K L).toLinearMap ∘ₗ ceContract (b i)

/-- Predicate stating that `(M, grading, d, bracket)` satisfies the axioms of a Z-graded
differential graded Lie algebra (dgLa) over `K`. -/
def IsDGLA (K : Type u) [Field K] (M : Type w) [AddCommGroup M] [Module K M]
    (grading : ℤ → Submodule K M) (d : M →ₗ[K] M) (bracket : M →ₗ[K] M →ₗ[K] M) : Prop :=
  DirectSum.IsInternal grading ∧
  (∀ (n : ℤ) {x : M}, x ∈ grading n → d x ∈ grading (n + 1)) ∧
  (∀ x : M, d (d x) = 0) ∧
  (∀ (m n : ℤ) {x y : M}, x ∈ grading m → y ∈ grading n → bracket x y ∈ grading (m + n)) ∧
  (∀ (m n : ℤ) {x y : M}, x ∈ grading m → y ∈ grading n →
    bracket y x = -(sign K (m * n) • bracket x y)) ∧
  (∀ (m n p : ℤ) {x y z : M}, x ∈ grading m → y ∈ grading n → z ∈ grading p →
    bracket x (bracket y z) =
      bracket (bracket x y) z + sign K (m * n) • bracket y (bracket x z)) ∧
  (∀ (m n : ℤ) {x y : M}, x ∈ grading m → y ∈ grading n →
    d (bracket x y) = bracket (d x) y + sign K m • bracket x (d y))

/-- A Z-graded differential graded Lie algebra (dgLa) over `K`. -/
structure DGLA (K : Type u) [Field K] where
  Carrier : Type w
  [addCommGroup : AddCommGroup Carrier]
  [module : Module K Carrier]
  grading : ℤ → Submodule K Carrier
  grading_internal : DirectSum.IsInternal grading
  d : Carrier →ₗ[K] Carrier
  bracket : Carrier →ₗ[K] Carrier →ₗ[K] Carrier
  d_mem : ∀ (n : ℤ) {x : Carrier}, x ∈ grading n → d x ∈ grading (n + 1)
  d_sq : ∀ x : Carrier, d (d x) = 0
  bracket_mem : ∀ (m n : ℤ) {x y : Carrier},
    x ∈ grading m → y ∈ grading n → bracket x y ∈ grading (m + n)
  bracket_skew : ∀ (m n : ℤ) {x y : Carrier},
    x ∈ grading m → y ∈ grading n →
    bracket y x = -(sign K (m * n) • bracket x y)
  bracket_jacobi : ∀ (m n p : ℤ) {x y z : Carrier},
    x ∈ grading m → y ∈ grading n → z ∈ grading p →
    bracket x (bracket y z) =
      bracket (bracket x y) z + sign K (m * n) • bracket y (bracket x z)
  d_bracket : ∀ (m n : ℤ) {x y : Carrier},
    x ∈ grading m → y ∈ grading n →
    d (bracket x y) = bracket (d x) y + sign K m • bracket x (d y)

instance {K : Type u} [Field K] (A : DGLA.{u, w} K) : AddCommGroup A.Carrier := A.addCommGroup
instance {K : Type u} [Field K] (A : DGLA.{u, w} K) : Module K A.Carrier := A.module

/-- Construct a `DGLA K` from a proof of `IsDGLA`. -/
def DGLA.ofIsDGLA {K : Type u} [Field K] {M : Type w} [AddCommGroup M] [Module K M]
    {grading : ℤ → Submodule K M} {d : M →ₗ[K] M} {bracket : M →ₗ[K] M →ₗ[K] M}
    (h : IsDGLA K M grading d bracket) : DGLA.{u, w} K where
  Carrier := M
  grading := grading
  grading_internal := h.1
  d := d
  bracket := bracket
  d_mem := h.2.1
  d_sq := h.2.2.1
  bracket_mem := h.2.2.2.1
  bracket_skew := h.2.2.2.2.1
  bracket_jacobi := h.2.2.2.2.2.1
  d_bracket := h.2.2.2.2.2.2

/-- Degree-`n` cocycles of a dgLa `A`. -/
def DGLA.cocycles {K : Type u} [Field K] (A : DGLA.{u, w} K) (n : ℤ) : Submodule K A.Carrier :=
  A.grading n ⊓ LinearMap.ker A.d

/-- Degree-`n` coboundaries of a dgLa `A`. -/
def DGLA.coboundaries {K : Type u} [Field K] (A : DGLA.{u, w} K) (n : ℤ) :
    Submodule K A.Carrier :=
  Submodule.map A.d (A.grading (n - 1))

/-- Degree-`n` cohomology `H^n(A)` of a dgLa `A`. -/
abbrev DGLA.cohomology {K : Type u} [Field K] (A : DGLA.{u, w} K) (n : ℤ) : Type w :=
  (A.cocycles n) ⧸ (A.coboundaries n).comap (A.cocycles n).subtype

/-- The induced graded Lie bracket `H^m(A) → H^n(A) → H^{m+n}(A)` on cohomology. -/
def DGLA.cohomologyBracketDeg {K : Type u} [Field K] (A : DGLA.{u, w} K) (m n : ℤ) :
    A.cohomology m →ₗ[K] A.cohomology n →ₗ[K] A.cohomology (m + n) :=
  Submodule.liftQ ((A.coboundaries m).comap (A.cocycles m).subtype)
    { toFun := fun (x : A.cocycles m) =>
        Submodule.liftQ ((A.coboundaries n).comap (A.cocycles n).subtype)
          { toFun := fun (y : A.cocycles n) =>
              Submodule.Quotient.mk
                ⟨A.bracket x.1 y.1,
                  A.bracket_mem m n x.2.1 y.2.1,
                  by
                    change A.d (A.bracket x.1 y.1) = 0
                    rw [A.d_bracket m n x.2.1 y.2.1,
                      LinearMap.mem_ker.mp x.2.2, LinearMap.mem_ker.mp y.2.2,
                      map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]⟩
            map_add' := fun y₁ y₂ => by
              rw [← Submodule.Quotient.mk_add]
              congr 1; apply Subtype.ext; simp
            map_smul' := fun r y => by
              rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
              congr 1; apply Subtype.ext; simp }
          (by
            intro y hy
            rw [LinearMap.mem_ker]
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [Submodule.Quotient.mk_eq_zero]
            rcases hy with ⟨v, hv, hvy⟩
            refine ⟨sign K m • A.bracket x.1 v, ?_, ?_⟩
            · have hmem := A.bracket_mem m (n - 1) x.2.1 hv
              have heq : m + (n - 1) = m + n - 1 := by omega
              rw [heq] at hmem
              exact Submodule.smul_mem _ _ hmem
            · have hd := A.d_bracket m (n - 1) x.2.1 hv
              rw [LinearMap.mem_ker.mp x.2.2, map_zero, LinearMap.zero_apply, zero_add, hvy] at hd
              rw [map_smul, hd, smul_smul]
              have hsq : m.negOnePow * m.negOnePow = 1 := by
                rw [← Int.negOnePow_add, Int.negOnePow_even _ ⟨m, rfl⟩]
              have hsqK : sign K m * sign K m = 1 := by
                change ((m.negOnePow : ℤ) : K) * ((m.negOnePow : ℤ) : K) = 1
                rw [← Int.cast_mul, ← Units.val_mul, hsq, Units.val_one, Int.cast_one]
              rw [hsqK, one_smul]
              rfl)
      map_add' := fun x₁ x₂ => by
        refine LinearMap.ext fun y => ?_
        induction y using Submodule.Quotient.induction_on with
        | _ y =>
          simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← Submodule.Quotient.mk_add]
          congr 1; apply Subtype.ext; simp
      map_smul' := fun r x => by
        refine LinearMap.ext fun y => ?_
        induction y using Submodule.Quotient.induction_on with
        | _ y =>
          simp only [Submodule.liftQ_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
            RingHom.id_apply]
          rw [← Submodule.Quotient.mk_smul]
          congr 1; apply Subtype.ext; simp }
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun y => ?_
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        simp only [LinearMap.zero_apply, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Submodule.Quotient.mk_eq_zero]
        rcases hx with ⟨u, hu, hux⟩
        refine ⟨A.bracket u y.1, ?_, ?_⟩
        · have hmem := A.bracket_mem (m - 1) n hu y.2.1
          have heq : m - 1 + n = m + n - 1 := by omega
          rwa [heq] at hmem
        · have hd := A.d_bracket (m - 1) n hu y.2.1
          rw [LinearMap.mem_ker.mp y.2.2, map_zero, smul_zero, add_zero, hux] at hd
          exact hd)

/-- The cohomology dgLa `(H*(A), 0, {.,.}_H)` associated to any dgLa `A`. -/
noncomputable def DGLA.cohomologyDGLA {K : Type u} [Field K] (A : DGLA.{u, w} K) :
    DGLA.{u, w} K where
  Carrier := ⨁ n : ℤ, A.cohomology n
  grading n := LinearMap.range (DirectSum.lof K ℤ (fun k => A.cohomology k) n)
  grading_internal := by
    let inv : (⨁ n : ℤ, A.cohomology n) →+
        (⨁ n : ℤ, LinearMap.range (DirectSum.lof K ℤ (fun k => A.cohomology k) n)) :=
      DirectSum.toAddMonoid fun n =>
        (DirectSum.of (fun k => LinearMap.range (DirectSum.lof K ℤ (fun j => A.cohomology j) k)) n).comp
          { toFun := fun a => ⟨DirectSum.lof K ℤ (fun k => A.cohomology k) n a, ⟨a, rfl⟩⟩
            map_zero' := Subtype.ext (map_zero _)
            map_add' := fun a b => Subtype.ext (map_add _ a b) }
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · intro x
      induction x using DirectSum.induction_on with
      | zero => simp
      | of n y =>
        rcases y with ⟨_, ⟨a, rfl⟩⟩
        simp only [DirectSum.coeAddMonoidHom_of, inv, DirectSum.lof_eq_of, DirectSum.toAddMonoid_of,
          AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
    · intro x
      induction x using DirectSum.induction_on with
      | zero => simp
      | of n a =>
        simp only [inv, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, DirectSum.coeAddMonoidHom_of, DirectSum.lof_eq_of]
      | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  d := 0
  bracket :=
    DirectSum.toModule K ℤ _ fun m =>
      { toFun := fun a =>
          DirectSum.toModule K ℤ _ fun n =>
            (DirectSum.lof K ℤ (fun k => A.cohomology k) (m + n)) ∘ₗ
              (A.cohomologyBracketDeg m n a)
        map_add' := fun a₁ a₂ => by
          ext n b
          simp
        map_smul' := fun r a => by
          ext n b
          simp }
  d_mem := fun _ _ _ => Submodule.zero_mem _
  d_sq := fun _ => rfl
  bracket_mem := by
    rintro m n _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨A.cohomologyBracketDeg m n a b, ?_⟩
    simp [DirectSum.toModule_lof]
  bracket_skew := by
    rintro m n _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hof : ∀ {i j : ℤ} (hij : i = j) (u : A.cocycles i) (v : A.cocycles j),
        u.1 = v.1 →
        DirectSum.lof K ℤ (fun k => A.cohomology k) i (Submodule.Quotient.mk u) =
        DirectSum.lof K ℤ (fun k => A.cohomology k) j (Submodule.Quotient.mk v) := by
      rintro i _ rfl u v huv
      congr 2
      exact Subtype.ext huv
    induction a using Submodule.Quotient.induction_on with
    | _ a =>
      induction b using Submodule.Quotient.induction_on with
      | _ b =>
        simp only [DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          DGLA.cohomologyBracketDeg, Submodule.liftQ_apply]
        rw [← (DirectSum.lof K ℤ (fun k => A.cohomology k) (m + n)).map_smul,
          ← neg_one_smul K,
          ← (DirectSum.lof K ℤ (fun k => A.cohomology k) (m + n)).map_smul,
          neg_one_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_neg]
        exact hof (add_comm n m) _ _ (A.bracket_skew m n a.2.1 b.2.1)
  bracket_jacobi := by
    rintro m n p _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩
    have hof : ∀ {i j : ℤ} (hij : i = j) (u : A.cocycles i) (v : A.cocycles j),
        u.1 = v.1 →
        DirectSum.lof K ℤ (fun k => A.cohomology k) i (Submodule.Quotient.mk u) =
        DirectSum.lof K ℤ (fun k => A.cohomology k) j (Submodule.Quotient.mk v) := by
      rintro i _ rfl u v huv
      congr 2
      exact Subtype.ext huv
    induction a using Submodule.Quotient.induction_on with
    | _ a =>
      induction b using Submodule.Quotient.induction_on with
      | _ b =>
        induction c using Submodule.Quotient.induction_on with
        | _ c =>
          simp only [DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
            DGLA.cohomologyBracketDeg, Submodule.liftQ_apply]
          have h1 :
              DirectSum.lof K ℤ (fun k => A.cohomology k) (m + n + p)
                (Submodule.Quotient.mk
                  ⟨A.bracket (A.bracket a.1 b.1) c.1,
                    A.bracket_mem (m + n) p (A.bracket_mem m n a.2.1 b.2.1) c.2.1,
                    by
                      change A.d (A.bracket (A.bracket a.1 b.1) c.1) = 0
                      rw [A.d_bracket (m + n) p (A.bracket_mem m n a.2.1 b.2.1) c.2.1,
                        A.d_bracket m n a.2.1 b.2.1,
                        LinearMap.mem_ker.mp a.2.2, LinearMap.mem_ker.mp b.2.2,
                        LinearMap.mem_ker.mp c.2.2]
                      simp⟩) =
              DirectSum.lof K ℤ (fun k => A.cohomology k) (m + (n + p))
                (Submodule.Quotient.mk
                  ⟨A.bracket (A.bracket a.1 b.1) c.1,
                    by
                      rw [← add_assoc]
                      exact A.bracket_mem (m + n) p (A.bracket_mem m n a.2.1 b.2.1) c.2.1,
                    by
                      change A.d (A.bracket (A.bracket a.1 b.1) c.1) = 0
                      rw [A.d_bracket (m + n) p (A.bracket_mem m n a.2.1 b.2.1) c.2.1,
                        A.d_bracket m n a.2.1 b.2.1,
                        LinearMap.mem_ker.mp a.2.2, LinearMap.mem_ker.mp b.2.2,
                        LinearMap.mem_ker.mp c.2.2]
                      simp⟩) := hof (add_assoc m n p) _ _ rfl
          have h2 :
              DirectSum.lof K ℤ (fun k => A.cohomology k) (n + (m + p))
                (Submodule.Quotient.mk
                  ⟨A.bracket b.1 (A.bracket a.1 c.1),
                    A.bracket_mem n (m + p) b.2.1 (A.bracket_mem m p a.2.1 c.2.1),
                    by
                      change A.d (A.bracket b.1 (A.bracket a.1 c.1)) = 0
                      rw [A.d_bracket n (m + p) b.2.1 (A.bracket_mem m p a.2.1 c.2.1),
                        A.d_bracket m p a.2.1 c.2.1,
                        LinearMap.mem_ker.mp a.2.2, LinearMap.mem_ker.mp b.2.2,
                        LinearMap.mem_ker.mp c.2.2]
                      simp⟩) =
              DirectSum.lof K ℤ (fun k => A.cohomology k) (m + (n + p))
                (Submodule.Quotient.mk
                  ⟨A.bracket b.1 (A.bracket a.1 c.1),
                    by
                      rw [add_left_comm]
                      exact A.bracket_mem n (m + p) b.2.1 (A.bracket_mem m p a.2.1 c.2.1),
                    by
                      change A.d (A.bracket b.1 (A.bracket a.1 c.1)) = 0
                      rw [A.d_bracket n (m + p) b.2.1 (A.bracket_mem m p a.2.1 c.2.1),
                        A.d_bracket m p a.2.1 c.2.1,
                        LinearMap.mem_ker.mp a.2.2, LinearMap.mem_ker.mp b.2.2,
                        LinearMap.mem_ker.mp c.2.2]
                      simp⟩) := hof (add_left_comm n m p) _ _ rfl
          rw [h1, h2,
            ← (DirectSum.lof K ℤ (fun k => A.cohomology k) (m + (n + p))).map_smul,
            ← (DirectSum.lof K ℤ (fun k => A.cohomology k) (m + (n + p))).map_add,
            ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
          congr 2
          apply Subtype.ext
          exact A.bracket_jacobi m n p a.2.1 b.2.1 c.2.1
  d_bracket := fun _ _ _ _ _ _ => by simp

/-- A morphism of differential graded Lie algebras over `K`. -/
structure DGLAHom {K : Type u} [Field K] (A B : DGLA.{u, w} K) where
  toLinearMap : A.Carrier →ₗ[K] B.Carrier
  map_grading : ∀ (n : ℤ) {x : A.Carrier}, x ∈ A.grading n → toLinearMap x ∈ B.grading n
  map_d : ∀ x : A.Carrier, toLinearMap (A.d x) = B.d (toLinearMap x)
  map_bracket : ∀ x y : A.Carrier,
    toLinearMap (A.bracket x y) = B.bracket (toLinearMap x) (toLinearMap y)

/-- A dgLa morphism is a quasi-isomorphism if it induces an isomorphism on cohomology in every
degree `n : ℤ`. -/
def DGLAHom.IsQuasiIso {K : Type u} [Field K] {A B : DGLA.{u, w} K} (f : DGLAHom A B) : Prop :=
  ∀ n : ℤ,
    (∀ x : A.Carrier, x ∈ A.cocycles n →
      f.toLinearMap x ∈ B.coboundaries n → x ∈ A.coboundaries n) ∧
    (∀ y : B.Carrier, y ∈ B.cocycles n →
      ∃ x : A.Carrier, x ∈ A.cocycles n ∧ y - f.toLinearMap x ∈ B.coboundaries n)

/-- A dgLa `A` is formal if it is connected to its cohomology dgLa `A.cohomologyDGLA` by a
finite zig-zag of dgLa quasi-isomorphisms. -/
def DGLA.IsFormal {K : Type u} [Field K] (A : DGLA.{u, w} K) : Prop :=
  Relation.EqvGen
    (fun X Y : DGLA.{u, w} K => ∃ f : DGLAHom X Y, f.IsQuasiIso)
    A A.cohomologyDGLA

/-- For every finite-dimensional semisimple Lie algebra `L` over a field `K` of characteristic
zero equipped with a nondegenerate `L`-invariant symmetric bilinear form `B`, the 2-shifted
Chevalley-Eilenberg complex `(C*(L)[2], d_CE, {.,.})` is a formal differential graded Lie algebra
and its 2-shifted Poisson bracket induces the vanishing bracket on cohomology. -/
theorem main :
    ∀ (K : Type u) [Field K] [CharZero K]
      (L : Type v) [LieRing L] [LieAlgebra K L] [Module.Finite K L]
      [LieAlgebra.IsSemisimple K L]
      (B : LinearMap.BilinForm K L) (_hB_symm : B.IsSymm)
      (hB_nondeg : B.Nondegenerate) (_hB_inv : B.lieInvariant L),
      ∃ (hA : IsDGLA K (CECochain K L) (ceShiftedGrading K L)
          (ceDiff K L) (ceBracket B hB_nondeg)),
        (DGLA.ofIsDGLA hA).cohomologyDGLA.bracket = 0 ∧
        (DGLA.ofIsDGLA hA).IsFormal := by
  sorry

end OMA.S_mo_406159
