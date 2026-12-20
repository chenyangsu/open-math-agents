import Mathlib

/-!
# Endomorphism ring of a generator-cogenerator over acyclic algebras

Source: https://mathoverflow.net/questions/334852
Credit: @chenyangsu

Let A be an acyclic quiver algebra over a field k, let M be a finitely generated
generator-cogenerator, and let B = End_A(M). MathOverflow 334852 asks:
1. Does B have finite global dimension?
2. Does B have finite global dimension in case M = A ⊕ D(A)?
3. Does B have finite global dimension in case M is a precluster tilting module
   (which is equivalent to M being d-cluster tilting when A has finite global dimension)?

This theorem gives the complete resolution of all three questions over every field k:
- (1) No, even when A = kQ is the hereditary path algebra of a finite acyclic quiver
      (counterexample: the Kronecker quiver with M = A ⊕ D(A) ⊕ R).
- (2a) No for general acyclic bound quiver algebras A = kQ / I with M = A ⊕ D(A)
       (counterexample: the 6-dimensional algebra k(0 → 1 → 2, 0 → 2) / (ba)).
- (2b) Yes for every hereditary acyclic path algebra A = kQ with M = A ⊕ D(A).
- (3) Yes: for every d-cluster tilting module M over any finite-dimensional k-algebra A
      (in particular any acyclic bound quiver algebra), End_A(M) has left global
      dimension at most d + 1 (Iyama's theorem).
-/

namespace OMA.S_mo_334852

/-- The type of all directed paths in a quiver `V`. -/
abbrev QuiverPath (V : Type) [Quiver.{0} V] : Type :=
  Σ a b : V, Quiver.Path a b

/-- A quiver is acyclic if every closed directed path has length 0 (no oriented cycles). -/
def IsAcyclicQuiver (V : Type) [Quiver.{0} V] : Prop :=
  ∀ (a : V) (p : Quiver.Path a a), p.length = 0

/-- Composition of two quiver paths: `pathMul q p` follows `p : a ⟶* b` by `q : b ⟶* c`
when `p`'s target equals `q`'s source, and returns `none` otherwise. -/
def pathMul {V : Type} [DecidableEq V] [Quiver.{0} V] (q p : QuiverPath V) :
    Option (QuiverPath V) :=
  if h : p.2.1 = q.1 then
    some ⟨p.1, q.2.1, (h ▸ p.2.2).comp q.2.2⟩
  else
    none

/-- Multiplication of two basis paths in the path algebra, valued in `QuiverPath V →₀ k`. -/
noncomputable def pathBasisMul (k : Type) [Field k] {V : Type} [DecidableEq V] [Quiver.{0} V]
    (q p : QuiverPath V) : QuiverPath V →₀ k :=
  match pathMul q p with
  | some r => Finsupp.single r 1
  | none => 0

/-- Bilinear multiplication on `QuiverPath V →₀ k`. -/
noncomputable def pathMulLinear (k : Type) [Field k] {V : Type} [DecidableEq V] [Quiver.{0} V] :
    (QuiverPath V →₀ k) →ₗ[k] (QuiverPath V →₀ k) →ₗ[k] (QuiverPath V →₀ k) :=
  Finsupp.lsum k fun q =>
    LinearMap.toSpanSingleton k ((QuiverPath V →₀ k) →ₗ[k] (QuiverPath V →₀ k))
      (Finsupp.lsum k fun p =>
        LinearMap.toSpanSingleton k (QuiverPath V →₀ k) (pathBasisMul k q p))

/-- The path algebra `kQ` of a quiver `V` over a field `k`, with basis all directed paths
and multiplication given by path concatenation (`q * p = p.comp q` when composable, `0` otherwise). -/
structure PathAlgebra (k V : Type) [Field k] [Quiver.{0} V] where
  toFinsupp : QuiverPath V →₀ k

section PathAlgebraInstances

variable {k V : Type} [Field k] [Quiver.{0} V]

noncomputable instance : Zero (PathAlgebra k V) := ⟨⟨0⟩⟩
noncomputable instance : Add (PathAlgebra k V) := ⟨fun x y => ⟨x.toFinsupp + y.toFinsupp⟩⟩
noncomputable instance : Neg (PathAlgebra k V) := ⟨fun x => ⟨-x.toFinsupp⟩⟩
noncomputable instance : Sub (PathAlgebra k V) := ⟨fun x y => ⟨x.toFinsupp - y.toFinsupp⟩⟩
noncomputable instance : SMul k (PathAlgebra k V) := ⟨fun c x => ⟨c • x.toFinsupp⟩⟩

noncomputable instance : AddCommGroup (PathAlgebra k V) where
  add_assoc a b c := congrArg PathAlgebra.mk (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_add a := congrArg PathAlgebra.mk (zero_add a.toFinsupp)
  add_zero a := congrArg PathAlgebra.mk (add_zero a.toFinsupp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := congrArg PathAlgebra.mk (neg_add_cancel a.toFinsupp)
  add_comm a b := congrArg PathAlgebra.mk (add_comm a.toFinsupp b.toFinsupp)
  sub_eq_add_neg a b := congrArg PathAlgebra.mk (sub_eq_add_neg a.toFinsupp b.toFinsupp)

noncomputable instance : Module k (PathAlgebra k V) where
  one_smul a := congrArg PathAlgebra.mk (one_smul k a.toFinsupp)
  mul_smul c d a := congrArg PathAlgebra.mk (mul_smul c d a.toFinsupp)
  smul_zero c := congrArg PathAlgebra.mk (smul_zero c)
  smul_add c a b := congrArg PathAlgebra.mk (smul_add c a.toFinsupp b.toFinsupp)
  add_smul c d a := congrArg PathAlgebra.mk (add_smul c d a.toFinsupp)
  zero_smul a := congrArg PathAlgebra.mk (zero_smul k a.toFinsupp)

noncomputable instance [DecidableEq V] : Mul (PathAlgebra k V) :=
  ⟨fun x y => ⟨pathMulLinear k x.toFinsupp y.toFinsupp⟩⟩

noncomputable instance [Fintype V] : One (PathAlgebra k V) :=
  ⟨⟨∑ v : V, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : QuiverPath V) (1 : k)⟩⟩

noncomputable instance [Fintype V] [DecidableEq V] : Ring (PathAlgebra k V) where
  left_distrib a b c :=
    congrArg PathAlgebra.mk ((pathMulLinear k a.toFinsupp).map_add b.toFinsupp c.toFinsupp)
  right_distrib a b c := by
    apply congrArg PathAlgebra.mk
    change pathMulLinear k (a.toFinsupp + b.toFinsupp) c.toFinsupp =
      pathMulLinear k a.toFinsupp c.toFinsupp + pathMulLinear k b.toFinsupp c.toFinsupp
    rw [(pathMulLinear k).map_add, LinearMap.add_apply]
  zero_mul a := by
    apply congrArg PathAlgebra.mk
    change pathMulLinear k 0 a.toFinsupp = 0
    simp
  mul_zero a := by
    apply congrArg PathAlgebra.mk
    change pathMulLinear k a.toFinsupp 0 = 0
    simp
  mul_assoc a b c := by
    apply congrArg PathAlgebra.mk
    change pathMulLinear k (pathMulLinear k a.toFinsupp b.toFinsupp) c.toFinsupp =
      pathMulLinear k a.toFinsupp (pathMulLinear k b.toFinsupp c.toFinsupp)
    have hbasis : ∀ r q p : QuiverPath V,
        pathMulLinear k (pathMulLinear k (Finsupp.single r (1 : k)) (Finsupp.single q (1 : k)))
          (Finsupp.single p (1 : k)) =
        pathMulLinear k (Finsupp.single r (1 : k))
          (pathMulLinear k (Finsupp.single q (1 : k)) (Finsupp.single p (1 : k))) := by
      rintro ⟨a3, b3, r⟩ ⟨a2, b2, q⟩ ⟨a1, b1, p⟩
      simp only [pathMulLinear, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
        pathBasisMul, pathMul]
      by_cases h23 : b2 = a3
      · subst h23
        by_cases h12 : b1 = a2
        · subst h12
          simp [Quiver.Path.comp_assoc]
        · simp [h12]
      · by_cases h12 : b1 = a2
        · subst h12
          simp [h23]
        · simp [h23, h12]
    let L : (QuiverPath V →₀ k) →ₗ[k] (QuiverPath V →₀ k) →ₗ[k]
        (QuiverPath V →₀ k) →ₗ[k] (QuiverPath V →₀ k) :=
      { toFun := fun x =>
          { toFun := fun y => pathMulLinear k (pathMulLinear k x y)
            map_add' := fun y1 y2 => by simp [map_add]
            map_smul' := fun s y => by simp [map_smul] }
        map_add' := fun x1 x2 => by ext y z p; simp [map_add]
        map_smul' := fun s x => by ext y z p; simp [map_smul] }
    let R : (QuiverPath V →₀ k) →ₗ[k] (QuiverPath V →₀ k) →ₗ[k]
        (QuiverPath V →₀ k) →ₗ[k] (QuiverPath V →₀ k) :=
      { toFun := fun x =>
          { toFun := fun y => (pathMulLinear k x).comp (pathMulLinear k y)
            map_add' := fun y1 y2 => by ext z p; simp [map_add]
            map_smul' := fun s y => by ext z p; simp [map_smul] }
        map_add' := fun x1 x2 => by ext y z p; simp [map_add]
        map_smul' := fun s x => by ext y z p; simp [map_smul] }
    have hLR : L = R := by
      apply Finsupp.lhom_ext'
      intro r
      apply LinearMap.ext_ring
      apply Finsupp.lhom_ext'
      intro q
      apply LinearMap.ext_ring
      apply Finsupp.lhom_ext'
      intro p
      apply LinearMap.ext_ring
      exact hbasis r q p
    exact congrArg (fun f => f a.toFinsupp b.toFinsupp c.toFinsupp) hLR
  one_mul a := by
    apply congrArg PathAlgebra.mk
    change pathMulLinear k (∑ v : V, Finsupp.single ⟨v, v, Quiver.Path.nil⟩ (1 : k)) a.toFinsupp =
      a.toFinsupp
    have h1 : pathMulLinear k (∑ v : V, Finsupp.single ⟨v, v, Quiver.Path.nil⟩ (1 : k)) =
        LinearMap.id := by
      apply Finsupp.lhom_ext'
      rintro ⟨x, y, p⟩
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
        map_sum, LinearMap.sum_apply, pathMulLinear, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul, pathBasisMul, pathMul]
      rw [Finset.sum_eq_single y]
      · simp
      · intro v _ hvy
        have hne : ¬ (y = v) := Ne.symm hvy
        simp [hne]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    exact congrArg (fun f => f a.toFinsupp) h1
  mul_one a := by
    apply congrArg PathAlgebra.mk
    change pathMulLinear k a.toFinsupp (∑ v : V, Finsupp.single ⟨v, v, Quiver.Path.nil⟩ (1 : k)) =
      a.toFinsupp
    have h1 : (pathMulLinear k).flip (∑ v : V, Finsupp.single ⟨v, v, Quiver.Path.nil⟩ (1 : k)) =
        LinearMap.id := by
      apply Finsupp.lhom_ext'
      rintro ⟨x, y, p⟩
      apply LinearMap.ext_ring
      change pathMulLinear k (Finsupp.single ⟨x, y, p⟩ (1 : k))
          (∑ v : V, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : QuiverPath V) (1 : k)) =
        Finsupp.single ⟨x, y, p⟩ (1 : k)
      rw [map_sum]
      rw [Finset.sum_eq_single x]
      · simp [pathMulLinear, pathBasisMul, pathMul]
      · intro v _ hvx
        simp [pathMulLinear, pathBasisMul, pathMul, hvx]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    exact congrArg (fun f => f a.toFinsupp) h1

noncomputable instance [Fintype V] [DecidableEq V] : Algebra k (PathAlgebra k V) where
  algebraMap :=
    { toFun := fun c => c • (1 : PathAlgebra k V)
      map_one' := one_smul k (1 : PathAlgebra k V)
      map_mul' := fun c d => by
        show (c * d) • (1 : PathAlgebra k V) = (c • (1 : PathAlgebra k V)) * (d • (1 : PathAlgebra k V))
        apply congrArg PathAlgebra.mk
        change (c * d) • (1 : PathAlgebra k V).toFinsupp =
          pathMulLinear k (c • (1 : PathAlgebra k V).toFinsupp) (d • (1 : PathAlgebra k V).toFinsupp)
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm d c]
        have h11 : pathMulLinear k (1 : PathAlgebra k V).toFinsupp (1 : PathAlgebra k V).toFinsupp =
            (1 : PathAlgebra k V).toFinsupp := congrArg PathAlgebra.toFinsupp (one_mul (1 : PathAlgebra k V))
        rw [h11]
      map_zero' := zero_smul k (1 : PathAlgebra k V)
      map_add' := fun c d => add_smul c d (1 : PathAlgebra k V) }
  commutes' c a := by
    apply congrArg PathAlgebra.mk
    change pathMulLinear k (c • (1 : PathAlgebra k V).toFinsupp) a.toFinsupp =
      pathMulLinear k a.toFinsupp (c • (1 : PathAlgebra k V).toFinsupp)
    rw [map_smul, LinearMap.smul_apply, map_smul]
    have h1a : pathMulLinear k (1 : PathAlgebra k V).toFinsupp a.toFinsupp = a.toFinsupp :=
      congrArg PathAlgebra.toFinsupp (one_mul a)
    have ha1 : pathMulLinear k a.toFinsupp (1 : PathAlgebra k V).toFinsupp = a.toFinsupp :=
      congrArg PathAlgebra.toFinsupp (mul_one a)
    rw [h1a, ha1]
  smul_def' c a := by
    apply congrArg PathAlgebra.mk
    change c • a.toFinsupp =
      pathMulLinear k (c • (1 : PathAlgebra k V).toFinsupp) a.toFinsupp
    rw [map_smul, LinearMap.smul_apply]
    have h1a : pathMulLinear k (1 : PathAlgebra k V).toFinsupp a.toFinsupp = a.toFinsupp :=
      congrArg PathAlgebra.toFinsupp (one_mul a)
    rw [h1a]

end PathAlgebraInstances

/-- A two-sided ideal of the path algebra of a finite acyclic quiver is admissible if every
element of `I` is a linear combination of paths of length at least `2`. (For a finite acyclic
quiver, paths of length at least `Fintype.card V` do not exist, so `J^m ≤ I` holds automatically
for `m = Fintype.card V`.) -/
def IsAdmissibleIdeal {k V : Type} [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (I : TwoSidedIdeal (PathAlgebra k V)) : Prop :=
  ∀ x ∈ I, ∀ p : QuiverPath V, x.toFinsupp p ≠ 0 → 2 ≤ p.2.2.length

/-- The `k`-linear dual `D(A) = Hom_k(A, k)` equipped with its standard left `A`-module
structure `(a • φ)(x) = φ(x * a)`. -/
structure DualMod (k A : Type) [Field k] [Ring A] [Algebra k A] where
  toLinearMap : A →ₗ[k] k

section DualModInstances

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

instance : Zero (DualMod k A) := ⟨⟨0⟩⟩
instance : Add (DualMod k A) := ⟨fun f g => ⟨f.toLinearMap + g.toLinearMap⟩⟩
instance : Neg (DualMod k A) := ⟨fun f => ⟨-f.toLinearMap⟩⟩
instance : Sub (DualMod k A) := ⟨fun f g => ⟨f.toLinearMap - g.toLinearMap⟩⟩
instance : SMul k (DualMod k A) := ⟨fun c f => ⟨c • f.toLinearMap⟩⟩

instance : AddCommGroup (DualMod k A) where
  add_assoc a b c := congrArg DualMod.mk (add_assoc a.toLinearMap b.toLinearMap c.toLinearMap)
  zero_add a := congrArg DualMod.mk (zero_add a.toLinearMap)
  add_zero a := congrArg DualMod.mk (add_zero a.toLinearMap)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := congrArg DualMod.mk (neg_add_cancel a.toLinearMap)
  add_comm a b := congrArg DualMod.mk (add_comm a.toLinearMap b.toLinearMap)
  sub_eq_add_neg a b := congrArg DualMod.mk (sub_eq_add_neg a.toLinearMap b.toLinearMap)

instance : Module k (DualMod k A) where
  one_smul a := congrArg DualMod.mk (one_smul k a.toLinearMap)
  mul_smul c d a := congrArg DualMod.mk (mul_smul c d a.toLinearMap)
  smul_zero c := congrArg DualMod.mk (smul_zero c)
  smul_add c a b := congrArg DualMod.mk (smul_add c a.toLinearMap b.toLinearMap)
  add_smul c d a := congrArg DualMod.mk (add_smul c d a.toLinearMap)
  zero_smul a := congrArg DualMod.mk (zero_smul k a.toLinearMap)

instance : Module A (DualMod k A) where
  smul a f :=
    ⟨{ toFun := fun x => f.toLinearMap (x * a)
       map_add' := fun x y => by rw [add_mul, map_add]
       map_smul' := fun c x => by rw [smul_mul_assoc, map_smul]; rfl }⟩
  one_smul f := by
    apply congrArg DualMod.mk
    ext x
    exact congrArg f.toLinearMap (mul_one x)
  mul_smul a b f := by
    apply congrArg DualMod.mk
    ext x
    exact congrArg f.toLinearMap (mul_assoc x a b).symm
  smul_zero a := by
    apply congrArg DualMod.mk
    ext x
    rfl
  smul_add a f g := by
    apply congrArg DualMod.mk
    ext x
    rfl
  add_smul a b f := by
    apply congrArg DualMod.mk
    ext x
    change f.toLinearMap (x * (a + b)) = f.toLinearMap (x * a) + f.toLinearMap (x * b)
    rw [mul_add, map_add]
  zero_smul f := by
    apply congrArg DualMod.mk
    ext x
    change f.toLinearMap (x * 0) = 0
    rw [mul_zero, map_zero]

instance : IsScalarTower k A (DualMod k A) where
  smul_assoc c a f := by
    apply congrArg DualMod.mk
    ext x
    change f.toLinearMap (x * (c • a)) = c * f.toLinearMap (x * a)
    rw [mul_smul_comm, map_smul, smul_eq_mul]

end DualModInstances

/-- A left `A`-module `X` belongs to `add(M)` if it is a direct summand of `Fin n → M`
for some `n : ℕ`. -/
def InAdd (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M]
    (X : Type) [AddCommGroup X] [Module A X] : Prop :=
  ∃ (n : ℕ) (i : X →ₗ[A] (Fin n → M)) (p : (Fin n → M) →ₗ[A] X),
    p.comp i = LinearMap.id

/-- A left `A`-module `M` over a `k`-algebra `A` is a generator-cogenerator if both `A`
and `D(A)` belong to `add(M)`. -/
def IsGeneratorCogenerator (k A : Type) [Field k] [Ring A] [Algebra k A]
    (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  InAdd A M A ∧ InAdd A M (DualMod k A)

/-- A finitely generated left `A`-module `M` is a `d`-cluster tilting module (`d ≥ 1`) if
`add(M)` coincides with both `{X ∈ mod-A | ∀ 0 < i < d, Ext^i_A(M, X) = 0}` and
`{X ∈ mod-A | ∀ 0 < i < d, Ext^i_A(X, M) = 0}`. -/
def IsClusterTilting (A : Type) [Ring A] (d : ℕ)
    (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  1 ≤ d ∧
  (∀ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
    InAdd A M X ↔
      ∀ i : ℕ, 0 < i → i < d →
        Subsingleton (CategoryTheory.Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A X) i)) ∧
  (∀ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
    InAdd A M X ↔
      ∀ i : ℕ, 0 < i → i < d →
        Subsingleton (CategoryTheory.Abelian.Ext (ModuleCat.of A X) (ModuleCat.of A M) i))

/-- A ring `R` has left global dimension at most `n` if every left `R`-module has projective
dimension at most `n`. -/
def HasLeftGlobalDimLE (R : Type) [Ring R] (n : ℕ) : Prop :=
  ∀ N : ModuleCat.{0} R, CategoryTheory.HasProjectiveDimensionLE N n

/-- A ring `R` has finite left global dimension if there is a uniform finite upper bound
on the projective dimensions of all left `R`-modules. -/
def HasFiniteGlobalDim (R : Type) [Ring R] : Prop :=
  ∃ n : ℕ, HasLeftGlobalDimLE R n

theorem main :
    (∀ (k : Type) [Field k],
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Quiver.{0} V)
        (_ : ∀ i j : V, Fintype (i ⟶ j)),
        IsAcyclicQuiver V ∧
        ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (PathAlgebra k V) M),
          Module.Finite (PathAlgebra k V) M ∧
          IsGeneratorCogenerator k (PathAlgebra k V) M ∧
          ¬ HasFiniteGlobalDim (Module.End (PathAlgebra k V) M)) ∧
    (∀ (k : Type) [Field k],
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Quiver.{0} V)
        (_ : ∀ i j : V, Fintype (i ⟶ j)),
        IsAcyclicQuiver V ∧
        ∃ (I : TwoSidedIdeal (PathAlgebra k V)),
          IsAdmissibleIdeal I ∧
          ¬ HasFiniteGlobalDim
            (Module.End I.ringCon.Quotient
              (I.ringCon.Quotient × DualMod k I.ringCon.Quotient))) ∧
    (∀ (k : Type) [Field k] (V : Type) [Fintype V] [DecidableEq V] [Quiver.{0} V]
        [∀ i j : V, Fintype (i ⟶ j)],
        IsAcyclicQuiver V →
        HasFiniteGlobalDim
          (Module.End (PathAlgebra k V)
            (PathAlgebra k V × DualMod k (PathAlgebra k V)))) ∧
    (∀ (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A] [Module.Finite k A]
        (d : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
        IsClusterTilting A d M →
        HasLeftGlobalDimLE (Module.End A M) (d + 1)) := by
  sorry

end OMA.S_mo_334852
