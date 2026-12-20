import OMAStatements.S_mo_334852

/-!
Proof of MathOverflow 334852 (Endomorphism ring of a generator-cogenerator over acyclic algebras).

Section 1: General homological algebra toolkit (PathAlgebra/DualMod API, injectivity of D(A),
           Noetherian finrank invariants, Auslander Baer-criterion global dimension theorem,
           and triangular block-matrix algebra global dimension theorem).
Section 2: Result 1 (Q1 negative: Kronecker quiver with M = A ⊕ D(A) ⊕ R).
Section 3: Result 2a (Q2 negative: bound quiver algebra A_6 with M = A_6 ⊕ D(A_6)).
Section 4: Result 2b (Q2 positive: hereditary acyclic path algebra kQ with M = A ⊕ D(A)).
Section 5: Result 3 (Q3 positive: Iyama's theorem gldim(End_A(M)) ≤ d + 1 for d-cluster tilting M).
-/

open CategoryTheory Abelian
open OMA.S_mo_334852

namespace Mo334852Proof

/-! ### Section 1: General Homological Algebra Toolkit -/

section PathAlgebraAPI

variable {k V : Type} [Field k] [Quiver.{0} V]

lemma pathAlgebra_ext {x y : PathAlgebra k V} (h : x.toFinsupp = y.toFinsupp) : x = y := by
  cases x; cases y; simp only [PathAlgebra.mk.injEq]; exact h

@[simp] lemma toFinsupp_zero : (0 : PathAlgebra k V).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (x y : PathAlgebra k V) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl
@[simp] lemma toFinsupp_neg (x : PathAlgebra k V) : (-x).toFinsupp = -x.toFinsupp := rfl
@[simp] lemma toFinsupp_sub (x y : PathAlgebra k V) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl
@[simp] lemma toFinsupp_smul (c : k) (x : PathAlgebra k V) :
    (c • x).toFinsupp = c • x.toFinsupp := rfl

lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → PathAlgebra k V) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

noncomputable def pathBasis (k : Type) [Field k] {V : Type} [Quiver.{0} V]
    (p : QuiverPath V) : PathAlgebra k V :=
  ⟨Finsupp.single p 1⟩

noncomputable def vertexIdem (k : Type) [Field k] {V : Type} [Quiver.{0} V]
    (v : V) : PathAlgebra k V :=
  pathBasis k ⟨v, v, Quiver.Path.nil⟩

noncomputable def arrowElem (k : Type) [Field k] {V : Type} [Quiver.{0} V]
    {a b : V} (e : a ⟶ b) : PathAlgebra k V :=
  pathBasis k ⟨a, b, e.toPath⟩

@[simp] lemma toFinsupp_pathBasis (p : QuiverPath V) :
    (pathBasis k p).toFinsupp = Finsupp.single p 1 := rfl

lemma toFinsupp_mul [DecidableEq V] (x y : PathAlgebra k V) :
    (x * y).toFinsupp = pathMulLinear k x.toFinsupp y.toFinsupp := rfl

lemma pathBasis_mul [DecidableEq V] (q p : QuiverPath V) :
    pathBasis k q * pathBasis k p =
      match pathMul q p with
      | some r => pathBasis k r
      | none => 0 := by
  apply pathAlgebra_ext
  simp only [toFinsupp_mul, toFinsupp_pathBasis, pathMulLinear, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, one_smul, pathBasisMul]
  cases pathMul q p <;> rfl

lemma vertexIdem_mul_vertexIdem [DecidableEq V] (u v : V) :
    vertexIdem k u * vertexIdem k v = if u = v then vertexIdem k u else 0 := by
  rw [vertexIdem, vertexIdem, pathBasis_mul]
  simp only [pathMul]
  split_ifs with h1 h2 h3
  · subst h1; simp
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · rfl

lemma vertexIdem_mul_self [DecidableEq V] (v : V) :
    vertexIdem k v * vertexIdem k v = vertexIdem k v := by
  simp [vertexIdem_mul_vertexIdem]

lemma vertexIdem_mul_pathBasis [DecidableEq V] (w : V) (p : QuiverPath V) :
    vertexIdem k w * pathBasis k p = if p.2.1 = w then pathBasis k p else 0 := by
  rcases p with ⟨a, b, p⟩
  rw [vertexIdem, pathBasis_mul]
  simp only [pathMul]
  split_ifs with h
  · subst h; simp
  · rfl

lemma pathBasis_mul_vertexIdem [DecidableEq V] (p : QuiverPath V) (w : V) :
    pathBasis k p * vertexIdem k w = if w = p.1 then pathBasis k p else 0 := by
  rcases p with ⟨a, b, p⟩
  rw [vertexIdem, pathBasis_mul]
  simp only [pathMul]
  split_ifs with h
  · subst h; simp
  · rfl

lemma sum_vertexIdem [Fintype V] :
    (∑ v : V, vertexIdem k v) = (1 : PathAlgebra k V) := by
  apply pathAlgebra_ext
  rw [toFinsupp_sum]
  rfl

lemma toFinsupp_eq_sum_pathBasis (x : PathAlgebra k V) :
    x = ∑ p ∈ x.toFinsupp.support, x.toFinsupp p • pathBasis k p := by
  classical
  apply pathAlgebra_ext
  rw [toFinsupp_sum]
  ext q
  simp only [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hq : q ∈ x.toFinsupp.support
  · rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hpq; simp [hpq]
    · intro h; exact absurd hq h
  · rw [Finsupp.notMem_support_iff.mp hq]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    simp [hpq]

end PathAlgebraAPI

section DualModAPI

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

lemma dualMod_ext {f g : DualMod k A} (h : f.toLinearMap = g.toLinearMap) : f = g := by
  cases f; cases g; simp only [DualMod.mk.injEq]; exact h

@[simp] lemma dualMod_zero_apply (x : A) : (0 : DualMod k A).toLinearMap x = 0 := rfl
@[simp] lemma dualMod_add_apply (f g : DualMod k A) (x : A) :
    (f + g).toLinearMap x = f.toLinearMap x + g.toLinearMap x := rfl
@[simp] lemma dualMod_smul_apply (a : A) (f : DualMod k A) (x : A) :
    (a • f).toLinearMap x = f.toLinearMap (x * a) := rfl
@[simp] lemma dualMod_ksmul_apply (c : k) (f : DualMod k A) (x : A) :
    (c • f).toLinearMap x = c * f.toLinearMap x := rfl

def dualModLinearEquiv (k A : Type) [Field k] [Ring A] [Algebra k A] :
    DualMod k A ≃ₗ[k] (A →ₗ[k] k) where
  toFun := DualMod.toLinearMap
  invFun := DualMod.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

lemma dualMod_finite_k [Module.Finite k A] : Module.Finite k (DualMod k A) :=
  Module.Finite.equiv (dualModLinearEquiv k A).symm

lemma module_finite_of_finite_k {X : Type} [AddCommGroup X] [Module A X]
    [Module k X] [IsScalarTower k A X] [Module.Finite k X] : Module.Finite A X := by
  obtain ⟨s, hs⟩ := ‹Module.Finite k X›
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span k (s : Set X) := hs.symm ▸ Submodule.mem_top
  exact Submodule.span_le_restrictScalars k A (s : Set X) hx

lemma dualMod_finite_A [Module.Finite k A] : Module.Finite A (DualMod k A) := by
  have : Module.Finite k (DualMod k A) := dualMod_finite_k
  exact module_finite_of_finite_k (k := k) (A := A)

lemma isNoetherianRing_of_finite_k [Module.Finite k A] : IsNoetherianRing A := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let I_k : Submodule k A := I.restrictScalars k
  have : Module.Finite k I_k := Module.Finite.of_injective I_k.subtype Subtype.val_injective
  obtain ⟨s, hs⟩ := this
  refine ⟨s.image Subtype.val, ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    rw [Finset.mem_coe, Finset.mem_image] at hy
    rcases hy with ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  · intro x hx
    have hmem : (⟨x, hx⟩ : I_k) ∈ Submodule.span k (s : Set I_k) := hs.symm ▸ Submodule.mem_top
    have hmap := Submodule.apply_mem_span_image_of_mem_span I_k.subtype hmem
    have hsub : Submodule.span k (Subtype.val '' (s : Set I_k)) ≤
        (Submodule.span A (s.image Subtype.val : Set A)).restrictScalars k := by
      rw [Submodule.span_le]
      rintro y ⟨z, hz, rfl⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
    exact hsub hmap

/-- Every left `A`-module `X` carries a canonical `k`-vector space structure via `algebraMap k A`,
and `Hom_A(X, D(A)) ≃ Hom_k(X, k)`. -/
def dualModHomEquiv {X : Type} [AddCommGroup X] [Module A X]
    [Module k X] [IsScalarTower k A X] :
    (X →ₗ[A] DualMod k A) ≃ₗ[k] (X →ₗ[k] k) where
  toFun g :=
    { toFun := fun x => (g x).toLinearMap 1
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        change (g (c • x)).toLinearMap 1 = c * (g x).toLinearMap 1
        rw [← algebraMap_smul A c x, map_smul, dualMod_smul_apply, one_mul,
          Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul] }
  invFun ψ :=
    { toFun := fun x =>
        ⟨{ toFun := fun a => ψ (a • x)
           map_add' := fun a b => by rw [add_smul, map_add]
           map_smul' := fun c a => by rw [smul_assoc, map_smul]; rfl }⟩
      map_add' := fun x y => by apply dualMod_ext; ext a; simp [smul_add]
      map_smul' := fun a x => by
        apply dualMod_ext; ext b
        change ψ (b • (a • x)) = ψ ((b * a) • x)
        rw [mul_smul] }
  left_inv g := by
    ext x
    apply dualMod_ext
    ext a
    change (g (a • x)).toLinearMap 1 = (g x).toLinearMap a
    rw [map_smul, dualMod_smul_apply, one_mul]
  right_inv ψ := by
    ext x
    change ψ ((1 : A) • x) = ψ x
    rw [one_smul]
  map_add' g₁ g₂ := by ext x; rfl
  map_smul' c g := by ext x; rfl

lemma dualMod_moduleInjective : Module.Injective A (DualMod k A) := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  let _ : Module k X := Module.compHom X (algebraMap k A)
  let _ : Module k Y := Module.compHom Y (algebraMap k A)
  have _ : IsScalarTower k A X :=
    ⟨fun c a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have _ : IsScalarTower k A Y :=
    ⟨fun c a y => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let fk : X →ₗ[k] Y := f.restrictScalars k
  have hfk : Function.Injective fk := hf
  let ψ : X →ₗ[k] k := dualModHomEquiv g
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range fk)
  let eRange : X ≃ₗ[k] LinearMap.range fk := LinearEquiv.ofInjective fk hfk
  let proj : Y →ₗ[k] LinearMap.range fk := Submodule.projectionOnto _ _ hW
  let ψ' : Y →ₗ[k] k := ψ.comp (eRange.symm.toLinearMap.comp proj)
  refine ⟨dualModHomEquiv.symm ψ', fun x => ?_⟩
  apply dualMod_ext; ext a
  change ψ' (a • f x) = (g x).toLinearMap a
  have hax : a • f x = fk (a • x) := by rw [← map_smul]; rfl
  rw [hax]
  have hproj : proj (fk (a • x)) = ⟨fk (a • x), ⟨a • x, rfl⟩⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨fk (a • x), ⟨a • x, rfl⟩⟩
  have he : eRange.symm ⟨fk (a • x), ⟨a • x, rfl⟩⟩ = a • x := by
    apply eRange.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  simp only [ψ', LinearMap.comp_apply, LinearEquiv.coe_coe, hproj, he]
  change (g (a • x)).toLinearMap 1 = (g x).toLinearMap a
  rw [map_smul, dualMod_smul_apply, one_mul]

lemma dualMod_catInjective : Injective (ModuleCat.of A (DualMod k A)) :=
  (Module.injective_iff_injective_object A (DualMod k A)).mp dualMod_moduleInjective

end DualModAPI

section HomologicalHelpers

lemma shortExact_of_linearMaps {R : Type} [Ring R]
    {X₁ X₂ X₃ : Type} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
    [Module R X₁] [Module R X₂] [Module R X₃]
    (f : X₁ →ₗ[R] X₂) (g : X₂ →ₗ[R] X₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    (ShortComplex.moduleCatMk f g (by
      ext x
      have hx : f x ∈ LinearMap.ker g := hfg ▸ ⟨x, rfl⟩
      exact hx)).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    exact hfg
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

lemma hasProjectiveDimensionLT_of_equiv {R : Type} [Ring R]
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    (e : X ≃ₗ[R] Y) (n : ℕ) [HasProjectiveDimensionLT (ModuleCat.of R X) n] :
    HasProjectiveDimensionLT (ModuleCat.of R Y) n :=
  hasProjectiveDimensionLT_of_iso e.toModuleIso n

/-- Auslander's Baer-criterion theorem: if every cyclic left `R`-module `R ⧸ I` has projective
dimension at most `n`, then every left `R`-module has projective dimension at most `n`. -/
lemma hasInjectiveDimensionLE_of_forall_ideal_ext {R : Type} [Ring R] :
    ∀ (n : ℕ) (Y : ModuleCat.{0} R),
      (∀ (I : Ideal R) (i : ℕ), n + 1 ≤ i →
        Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) Y i)) →
      HasInjectiveDimensionLE Y n := by
  intro n
  induction n with
  | zero =>
    intro Y hY
    rw [HasInjectiveDimensionLE, zero_add, ← injective_iff_hasInjectiveDimensionLT_one,
      ← Module.injective_iff_injective_object, ← Module.Baer.iff_injective]
    intro I g
    let S := ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; exact (Submodule.Quotient.mk_eq_zero I).mpr x.2)
    have hS : S.ShortExact :=
      shortExact_of_linearMaps I.subtype I.mkQ Subtype.val_injective (Submodule.mkQ_surjective I)
        (by rw [Submodule.range_subtype, Submodule.ker_mkQ])
    have hsub : Subsingleton (Ext S.X₃ Y 1) := hY I 1 le_rfl
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ (ModuleCat.ofHom g))
      (add_zero 1) (Subsingleton.elim _ _)
    obtain ⟨g', rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
    refine ⟨g'.hom, fun x hx => ?_⟩
    have heq : S.f ≫ g' = ModuleCat.ofHom (X := ModuleCat.of R I) (Y := Y) g := by
      apply Ext.homEquiv₀.symm.injective
      change Ext.mk₀ (S.f ≫ g') = Ext.mk₀ (ModuleCat.ofHom (X := ModuleCat.of R I) (Y := Y) g)
      rw [← Ext.mk₀_comp_mk₀]
      exact hx₂
    exact congrArg (fun φ : ModuleCat.of R I ⟶ Y => φ ⟨x, hx⟩) heq
  | succ n ih =>
    intro Y hY
    let ⟨E, hE, f, hf⟩ := EnoughInjectives.presentation Y
    have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
    let C : ModuleCat.{0} R := ModuleCat.of R (E ⧸ LinearMap.range f.hom)
    let q : E ⟶ C := ModuleCat.ofHom (LinearMap.range f.hom).mkQ
    let S : ShortComplex (ModuleCat.{0} R) := ShortComplex.mk f q (by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
    have hS : S.ShortExact :=
      { exact := by
          rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
          exact (Submodule.ker_mkQ _).symm
        mono_f := hf
        epi_g := (ModuleCat.epi_iff_surjective q).mpr (Submodule.mkQ_surjective _) }
    change HasInjectiveDimensionLT S.X₁ (n + 2)
    rw [← hS.hasInjectiveDimensionLT_X₃_iff n hE]
    apply ih C
    intro I i hi
    refine ⟨fun e₁ e₂ => ?_⟩
    suffices ∀ e : Ext (ModuleCat.of R (R ⧸ I)) C i, e = 0 by
      rw [this e₁, this e₂]
    intro e
    have hsub : Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) Y (i + 1)) :=
      hY I (i + 1) (by omega)
    have hcomp : e.comp hS.extClass (rfl : i + 1 = i + 1) = 0 := Subsingleton.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (R ⧸ I)) hS e rfl hcomp
    have hx20 : x₂ = 0 := by
      cases i with
      | zero => omega
      | succ j => exact Ext.eq_zero_of_injective x₂
    rw [← hx₂, hx20, Ext.zero_comp]

lemma hasLeftGlobalDimLE_of_forall_ideal {R : Type} [Ring R] (n : ℕ)
    (h : ∀ I : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n) :
    HasLeftGlobalDimLE R n := by
  intro M
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  intro i hi Y e
  have hY : HasInjectiveDimensionLE Y n := by
    apply hasInjectiveDimensionLE_of_forall_ideal_ext n Y
    intro I j hj
    haveI := h I
    exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R (R ⧸ I)) (n + 1) j hj Y
  exact e.eq_zero_of_hasInjectiveDimensionLT (n + 1) hi

end HomologicalHelpers

section FinrankInvariants

variable {k B : Type} [Field k] [Ring B] [Algebra k B]

/-- The `k`-subspace `e • X` of a left `B`-module `X` for an idempotent `e ∈ B`. -/
def idemSubmodule (k : Type) [Field k] {B : Type} [Ring B] [Algebra k B]
    (e : B) (X : Type) [AddCommGroup X] [Module B X] :
    @Submodule k X _ _ (Module.compHom X (algebraMap k B)) := by
  letI : Module k X := Module.compHom X (algebraMap k B)
  exact
    { carrier := {x : X | e • x = x}
      add_mem' := fun {x y} hx hy => by change e • (x + y) = x + y; rw [smul_add, hx, hy]
      zero_mem' := smul_zero e
      smul_mem' := fun c x hx => by
        change e • (algebraMap k B c • x) = algebraMap k B c • x
        rw [← mul_smul, ← Algebra.commutes, mul_smul, hx] }

lemma finrank_idemSubmodule_shortExact [Module.Finite k B] (e : B) (he : e * e = e)
    {K F X : Type} [AddCommGroup K] [AddCommGroup F] [AddCommGroup X]
    [Module B K] [Module B F] [Module B X]
    [Module.Finite B K] [Module.Finite B F] [Module.Finite B X]
    (f : K →ₗ[B] F) (g : F →ₗ[B] X)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    letI : Module k K := Module.compHom K (algebraMap k B)
    letI : Module k F := Module.compHom F (algebraMap k B)
    letI : Module k X := Module.compHom X (algebraMap k B)
    Module.finrank k (idemSubmodule k e F) =
      Module.finrank k (idemSubmodule k e K) + Module.finrank k (idemSubmodule k e X) := by
  let _ : Module k K := Module.compHom K (algebraMap k B)
  let _ : Module k F := Module.compHom F (algebraMap k B)
  let _ : Module k X := Module.compHom X (algebraMap k B)
  have _ : IsScalarTower k B K := ⟨fun c b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have _ : IsScalarTower k B F := ⟨fun c b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have _ : IsScalarTower k B X := ⟨fun c b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have _ : Module.Finite k K := Module.Finite.trans B K
  have _ : Module.Finite k F := Module.Finite.trans B F
  have _ : Module.Finite k X := Module.Finite.trans B X
  have _ : Module.Finite k (idemSubmodule k e K) :=
    Module.Finite.of_injective (idemSubmodule k e K).subtype Subtype.val_injective
  have _ : Module.Finite k (idemSubmodule k e F) :=
    Module.Finite.of_injective (idemSubmodule k e F).subtype Subtype.val_injective
  have _ : Module.Finite k (idemSubmodule k e X) :=
    Module.Finite.of_injective (idemSubmodule k e X).subtype Subtype.val_injective
  let f' : idemSubmodule k e K →ₗ[k] idemSubmodule k e F :=
    { toFun := fun x => ⟨f x.1, by change e • f x.1 = f x.1; rw [← map_smul, x.2]⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by
        ext
        change f (algebraMap k B c • x.1) = algebraMap k B c • f x.1
        rw [map_smul] }
  let g' : idemSubmodule k e F →ₗ[k] idemSubmodule k e X :=
    { toFun := fun x => ⟨g x.1, by change e • g x.1 = g x.1; rw [← map_smul, x.2]⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by
        ext
        change g (algebraMap k B c • x.1) = algebraMap k B c • g x.1
        rw [map_smul] }
  have hf' : Function.Injective f' := fun x y hxy =>
    Subtype.ext (hf (congrArg Subtype.val hxy))
  have hg' : Function.Surjective g' := fun ⟨x, hx⟩ => by
    obtain ⟨y, rfl⟩ := hg x
    refine ⟨⟨e • y, by change e • (e • y) = e • y; rw [← mul_smul, he]⟩, ?_⟩
    apply Subtype.ext
    change g (e • y) = g y
    rw [map_smul]
    exact hx
  have hker : LinearMap.ker g' = LinearMap.range f' := by
    ext ⟨y, hy⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
    constructor
    · intro hgy
      have hmem : y ∈ LinearMap.range f := hfg ▸ hgy
      obtain ⟨x, rfl⟩ := hmem
      have hx : e • x = x := hf (by rw [map_smul]; exact hy)
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, _⟩, rfl⟩
      have hmem : f x ∈ LinearMap.ker g := hfg ▸ ⟨x, rfl⟩
      exact hmem
  have hrn := LinearMap.finrank_range_add_finrank_ker g'
  rw [LinearMap.range_eq_top.mpr hg', finrank_top, hker,
    LinearMap.finrank_range_of_inj hf'] at hrn
  omega

lemma pdim_invariant_finrank_even [Module.Finite k B] (e : B) (he : e * e = e)
    (hproj : ∀ (P : Type) [AddCommGroup P] [Module B P] [Module.Finite B P] [Module.Projective B P],
      letI : Module k P := Module.compHom P (algebraMap k B)
      Even (Module.finrank k (idemSubmodule k e P))) :
    ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module B X] [Module.Finite B X],
      HasProjectiveDimensionLE (ModuleCat.of B X) n →
      letI : Module k X := Module.compHom X (algebraMap k B)
      Even (Module.finrank k (idemSubmodule k e X)) := by
  have : IsNoetherianRing B := isNoetherianRing_of_finite_k (k := k)
  intro n
  induction n with
  | zero =>
    intro X _ _ _ hX
    have hP : Projective (ModuleCat.of B X) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hX
    have _ : Module.Projective B X := (IsProjective.iff_projective X).mpr hP
    exact hproj X
  | succ n ih =>
    intro X _ _ _ hX
    obtain ⟨s, hs⟩ := ‹Module.Finite B X›
    let r := s.card
    let equivS : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let F := Fin r → B
    let g : F →ₗ[B] X :=
      { toFun := fun v => ∑ i : Fin r, v i • (equivS i).1
        map_add' := fun u v => by
          change (∑ i : Fin r, (u i + v i) • (equivS i).1) = _
          simp only [add_smul, Finset.sum_add_distrib]
        map_smul' := fun b v => by
          change (∑ i : Fin r, (b * v i) • (equivS i).1) = b • ∑ i : Fin r, v i • (equivS i).1
          simp only [Finset.smul_sum, mul_smul] }
    have hg : Function.Surjective g := fun x => by
      have hx : x ∈ Submodule.span B (s : Set X) := hs.symm ▸ Submodule.mem_top
      rw [Finsupp.mem_span_iff_linearCombination] at hx
      obtain ⟨c, hc⟩ := hx
      refine ⟨fun i => c (equivS i), ?_⟩
      change ∑ i : Fin r, c (equivS i) • (equivS i).1 = x
      rw [← hc, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype c (fun i a => a • i.1) (fun _ => zero_smul B _)]
      exact Fintype.sum_equiv equivS _ _ (fun _ => rfl)
    let K := LinearMap.ker g
    have _ : Module.Finite B F := inferInstance
    have _ : IsNoetherian B F := isNoetherian_of_isNoetherianRing_of_finite B F
    have _ : Module.Finite B K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have hS : (ShortComplex.moduleCatMk K.subtype g (by ext x; exact x.2)).ShortExact :=
      shortExact_of_linearMaps K.subtype g Subtype.val_injective hg
        (by rw [Submodule.range_subtype])
    have hPF : Projective (ModuleCat.of B F) := (IsProjective.iff_projective F).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of B K) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n hPF).mp hX
    have hEvenF : letI : Module k F := Module.compHom F (algebraMap k B)
        Even (Module.finrank k (idemSubmodule k e F)) := hproj F
    have hEvenK : letI : Module k K := Module.compHom K (algebraMap k B)
        Even (Module.finrank k (idemSubmodule k e K)) := ih K hK
    have hAdd := finrank_idemSubmodule_shortExact (k := k) e he K.subtype g Subtype.val_injective hg
      (by rw [Submodule.range_subtype])
    rcases hEvenF with ⟨a, ha⟩
    rcases hEvenK with ⟨b, hb⟩
    refine ⟨a - b, ?_⟩
    omega

lemma pdim_invariant_finrank_eq [Module.Finite k B] (e₁ e₂ : B) (he₁ : e₁ * e₁ = e₁)
    (he₂ : e₂ * e₂ = e₂)
    (hproj : ∀ (P : Type) [AddCommGroup P] [Module B P] [Module.Finite B P] [Module.Projective B P],
      letI : Module k P := Module.compHom P (algebraMap k B)
      Module.finrank k (idemSubmodule k e₁ P) = Module.finrank k (idemSubmodule k e₂ P)) :
    ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module B X] [Module.Finite B X],
      HasProjectiveDimensionLE (ModuleCat.of B X) n →
      letI : Module k X := Module.compHom X (algebraMap k B)
      Module.finrank k (idemSubmodule k e₁ X) = Module.finrank k (idemSubmodule k e₂ X) := by
  have : IsNoetherianRing B := isNoetherianRing_of_finite_k (k := k)
  intro n
  induction n with
  | zero =>
    intro X _ _ _ hX
    have hP : Projective (ModuleCat.of B X) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hX
    have _ : Module.Projective B X := (IsProjective.iff_projective X).mpr hP
    exact hproj X
  | succ n ih =>
    intro X _ _ _ hX
    obtain ⟨s, hs⟩ := ‹Module.Finite B X›
    let r := s.card
    let equivS : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let F := Fin r → B
    let g : F →ₗ[B] X :=
      { toFun := fun v => ∑ i : Fin r, v i • (equivS i).1
        map_add' := fun u v => by
          change (∑ i : Fin r, (u i + v i) • (equivS i).1) = _
          simp only [add_smul, Finset.sum_add_distrib]
        map_smul' := fun b v => by
          change (∑ i : Fin r, (b * v i) • (equivS i).1) = b • ∑ i : Fin r, v i • (equivS i).1
          simp only [Finset.smul_sum, mul_smul] }
    have hg : Function.Surjective g := fun x => by
      have hx : x ∈ Submodule.span B (s : Set X) := hs.symm ▸ Submodule.mem_top
      rw [Finsupp.mem_span_iff_linearCombination] at hx
      obtain ⟨c, hc⟩ := hx
      refine ⟨fun i => c (equivS i), ?_⟩
      change ∑ i : Fin r, c (equivS i) • (equivS i).1 = x
      rw [← hc, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype c (fun i a => a • i.1) (fun _ => zero_smul B _)]
      exact Fintype.sum_equiv equivS _ _ (fun _ => rfl)
    let K := LinearMap.ker g
    have _ : Module.Finite B F := inferInstance
    have _ : IsNoetherian B F := isNoetherian_of_isNoetherianRing_of_finite B F
    have _ : Module.Finite B K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have hS : (ShortComplex.moduleCatMk K.subtype g (by ext x; exact x.2)).ShortExact :=
      shortExact_of_linearMaps K.subtype g Subtype.val_injective hg
        (by rw [Submodule.range_subtype])
    have hPF : Projective (ModuleCat.of B F) := (IsProjective.iff_projective F).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of B K) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n hPF).mp hX
    have hEqF := hproj F
    have hEqK := ih K hK
    have hAdd1 := finrank_idemSubmodule_shortExact (k := k) e₁ he₁ K.subtype g Subtype.val_injective hg
      (by rw [Submodule.range_subtype])
    have hAdd2 := finrank_idemSubmodule_shortExact (k := k) e₂ he₂ K.subtype g Subtype.val_injective hg
      (by rw [Submodule.range_subtype])
    omega

end FinrankInvariants

section TriangularGlobalDim

/-- Left ideal `B * p` for an idempotent `p ∈ B`, packaged as a left `B`-module. -/
def leftIdemProj {B : Type} [Ring B] (p : B) : Submodule B B where
  carrier := {b : B | b * p = b}
  add_mem' := fun {x y} hx hy => by show (x + y) * p = x + y; rw [add_mul, hx, hy]
  zero_mem' := zero_mul p
  smul_mem' := fun r x hx => by show (r * x) * p = r * x; rw [mul_assoc, hx]

lemma projective_finsupp_leftIdemProj {B : Type} [Ring B] (p : B) (hp : p * p = p) (ι : Type) :
    Module.Projective B (ι →₀ leftIdemProj p) := by
  let i : (ι →₀ leftIdemProj p) →ₗ[B] (ι →₀ B) :=
    Finsupp.mapRange.linearMap (leftIdemProj p).subtype
  let proj : B →ₗ[B] leftIdemProj p :=
    { toFun := fun b => ⟨b * p, by show (b * p) * p = b * p; rw [mul_assoc, hp]⟩
      map_add' := fun x y => by ext; exact add_mul x y p
      map_smul' := fun r x => by ext; exact mul_assoc r x p }
  let q : (ι →₀ B) →ₗ[B] (ι →₀ leftIdemProj p) := Finsupp.mapRange.linearMap proj
  have hqi : q.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro x
    ext a
    change (x a).1 * p = (x a).1
    exact (x a).2
  exact Module.Projective.of_split i q hqi

/-- Every `k`-algebra `B` admitting an upper-triangular orthogonal idempotent decomposition into
`N` simple matrix-algebra blocks `M_{r_i}(k)` has left global dimension at most `N`. -/
lemma hasLeftGlobalDimLE_of_triangular_blocks {k B : Type} [Field k] [Ring B] [Algebra k B]
    (N : ℕ) (e : Fin N → B)
    (he_orth : ∀ i j : Fin N, e i * e j = if i = j then e i else 0)
    (he_sum : ∑ i : Fin N, e i = 1)
    (he_tri : ∀ i j : Fin N, j < i → ∀ b : B, e i * b * e j = 0)
    (he_mat : ∀ i : Fin N, ∃ (r : ℕ) (_ : 0 < r) (u : Fin r → Fin r → B),
      (∀ a b, e i * u a b = u a b ∧ u a b * e i = u a b) ∧
      (∑ a : Fin r, u a a = e i) ∧
      (∀ a b c d, u a b * u c d = if b = c then u a d else 0) ∧
      (∀ b : B, ∃ c : Fin r → Fin r → k, e i * b * e i = ∑ a, ∑ d, c a d • u a d)) :
    HasLeftGlobalDimLE B N := by
  have hstep : ∀ (t : ℕ), t ≤ N →
      ∀ (M : Type) [AddCommGroup M] [Module B M],
        (∀ (i : Fin N), t ≤ i.1 → ∀ m : M, e i • m = 0) →
        HasProjectiveDimensionLT (ModuleCat.of B M) t := by
    intro t
    induction t with
    | zero =>
      intro _ M _ _ hM
      have hzero : Subsingleton M := by
        refine ⟨fun x y => ?_⟩
        have hx : ∀ m : M, m = 0 := fun m => by
          calc m = (1 : B) • m := (one_smul B m).symm
            _ = (∑ i : Fin N, e i) • m := by rw [he_sum]
            _ = ∑ i : Fin N, e i • m := Finset.sum_smul
            _ = 0 := Finset.sum_eq_zero fun i _ => hM i (Nat.zero_le _) m
        rw [hx x, hx y]
      have hiz : Limits.IsZero (ModuleCat.of B M) :=
        ModuleCat.isZero_iff_subsingleton.mpr hzero
      exact hiz.hasProjectiveDimensionLT_zero
    | succ t ih =>
      intro ht M _ _ hM
      let i0 : Fin N := ⟨t, ht⟩
      obtain ⟨r, hr, u, hu_idem, hu_sum, hu_mul, hu_span⟩ := he_mat i0
      let zeroR : Fin r := ⟨0, hr⟩
      let p : B := u zeroR zeroR
      have hp : p * p = p := by simp [p, hu_mul]
      have hpe : p * e i0 = p := (hu_idem zeroR zeroR).2
      have hep : e i0 * p = p := (hu_idem zeroR zeroR).1
      let _ : Module k M := Module.compHom M (algebraMap k B)
      let W : Submodule k M := idemSubmodule k p M
      let BW := Module.Basis.ofVectorSpace k W
      let ι := Module.Basis.ofVectorSpaceIndex k W
      let F := ι →₀ leftIdemProj p
      have _ : Module.Projective B F := projective_finsupp_leftIdemProj p hp ι
      let Φ : F →ₗ[B] M :=
        { toFun := fun x => x.sum fun α b => b.1 • (BW α).1
          map_add' := fun x y =>
            Finsupp.sum_add_index' (fun _ => zero_smul B _) (fun _ _ _ => add_smul _ _ _)
          map_smul' := fun r x => by
            change (r • x).sum (fun α b => b.1 • (BW α).1) = r • x.sum (fun α b => b.1 • (BW α).1)
            rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
            rw [Finset.sum_subset (Finsupp.support_smul (b := r) (g := x))]
            · refine Finset.sum_congr rfl fun α _ => ?_
              exact mul_smul r (x α).1 (BW α).1
            · intro α _ hα
              have h0 : (r • x) α = 0 := Finsupp.notMem_support_iff.mp hα
              change ((r • x) α).1 • (BW α).1 = 0
              rw [h0]; exact zero_smul B _ }
      let K := LinearMap.ker Φ
      let Im := LinearMap.range Φ
      let C := M ⧸ Im
      have hK_vanish : ∀ (i : Fin N), t ≤ i.1 → ∀ x : K, e i • x = 0 := by
        intro i hi ⟨x, hx⟩
        apply Subtype.ext
        ext α
        change e i * (x α).1 = 0
        have hxp : (x α).1 * p = (x α).1 := (x α).2
        by_cases hti : t < i.1
        · have hlt : i0 < i := hti
          calc e i * (x α).1 = e i * ((x α).1 * p) := by rw [hxp]
            _ = e i * ((x α).1 * (e i0 * p)) := by rw [hep]
            _ = (e i * (x α).1 * e i0) * p := by simp [mul_assoc]
            _ = 0 * p := by rw [he_tri i i0 hlt]
            _ = 0 := zero_mul p
        · have hieq : i = i0 := Fin.ext (by show i.1 = t; omega)
          subst hieq
          have hcoeff : ∀ β : ι, ∃ c : Fin r → k, e i0 * (x β).1 = ∑ a : Fin r, c a • u a zeroR := by
            intro β
            obtain ⟨c, hc⟩ := hu_span (x β).1
            refine ⟨fun a => c a zeroR, ?_⟩
            calc e i0 * (x β).1 = e i0 * ((x β).1 * p) := by rw [(x β).2]
              _ = e i0 * ((x β).1 * (e i0 * p)) := by rw [hep]
              _ = (e i0 * (x β).1 * e i0) * p := by simp [mul_assoc]
              _ = (∑ a : Fin r, ∑ d : Fin r, c a d • u a d) * u zeroR zeroR := by rw [hc]
              _ = ∑ a : Fin r, ∑ d : Fin r, c a d • (u a d * u zeroR zeroR) := by
                simp only [Finset.sum_mul, smul_mul_assoc]
              _ = ∑ a : Fin r, c a zeroR • u a zeroR := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_eq_single zeroR]
                · simp [hu_mul]
                · intro d _ hd; simp [hu_mul, hd]
                · intro h; exact absurd (Finset.mem_univ zeroR) h
          choose c hc using hcoeff
          by_cases hα : α ∈ x.support
          · suffices hc0 : ∀ a : Fin r, c α a = 0 by
              rw [hc α]
              exact Finset.sum_eq_zero fun a _ => by rw [hc0 a, zero_smul]
            intro b
            have hΦ0 : Φ x = 0 := hx
            have huΦ : u zeroR b • Φ x = 0 := by rw [hΦ0, smul_zero]
            have hsumW : (∑ β ∈ x.support, c β b • (BW β : W)) = 0 := by
              apply Subtype.ext
              rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
              have hΦsum : Φ x = ∑ β ∈ x.support, (x β).1 • (BW β).1 := rfl
              rw [hΦsum, Finset.smul_sum] at huΦ
              rw [← huΦ]
              refine Finset.sum_congr rfl fun β _ => ?_
              change algebraMap k B (c β b) • (BW β).1 = u zeroR b • ((x β).1 • (BW β).1)
              rw [← mul_smul]
              have hmul : u zeroR b * (x β).1 = c β b • p := by
                calc u zeroR b * (x β).1 = (u zeroR b * e i0) * (x β).1 := by rw [(hu_idem zeroR b).2]
                  _ = u zeroR b * (e i0 * (x β).1) := by rw [mul_assoc]
                  _ = u zeroR b * ∑ a : Fin r, c β a • u a zeroR := by rw [hc β]
                  _ = ∑ a : Fin r, c β a • (u zeroR b * u a zeroR) := by
                    simp only [Finset.mul_sum, mul_smul_comm]
                  _ = c β b • u zeroR zeroR := by
                    rw [Finset.sum_eq_single b]
                    · simp [hu_mul]
                    · intro a _ hab; simp [hu_mul, Ne.symm hab]
                    · intro h; exact absurd (Finset.mem_univ b) h
              rw [hmul, Algebra.smul_def, mul_smul]
              have hBWp : p • (BW β).1 = (BW β).1 := (BW β).2
              rw [hBWp]
            have hlin := Fintype.linearIndependent_iff.mp (BW.linearIndependent.comp
              (Subtype.val : x.support → ι) Subtype.val_injective)
            have hsum' : ∑ β : x.support, c β.1 b • BW β.1 = 0 := by
              rw [← Finset.sum_attach x.support (fun β => c β b • BW β)] at hsumW
              exact hsumW
            exact hlin (fun β => c β.1 b) hsum' ⟨α, hα⟩
          · have hxα : (x α).1 = 0 := congrArg Subtype.val (Finsupp.notMem_support_iff.mp hα)
            rw [hxα, mul_zero]
      have hC_vanish : ∀ (i : Fin N), t ≤ i.1 → ∀ q : C, e i • q = 0 := by
        intro i hi q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective Im q
        change Submodule.Quotient.mk (e i • m) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        by_cases hti : t < i.1
        · rw [hM i hti m]; exact Submodule.zero_mem _
        · have hieq : i = i0 := Fin.ext (by show i.1 = t; omega)
          subst hieq
          have he_decomp : e i0 • m = ∑ a : Fin r, u a zeroR • (u zeroR a • m) := by
            calc e i0 • m = (∑ a : Fin r, u a a) • m := by rw [hu_sum]
              _ = ∑ a : Fin r, u a a • m := Finset.sum_smul
              _ = ∑ a : Fin r, u a zeroR • (u zeroR a • m) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [← mul_smul, hu_mul]; simp
          rw [he_decomp]
          refine Submodule.sum_mem _ fun a _ => ?_
          have hmemW : u zeroR a • m ∈ W := by
            change p • (u zeroR a • m) = u zeroR a • m
            rw [← mul_smul, hu_mul]; simp
          let w : W := ⟨u zeroR a • m, hmemW⟩
          have hw : w = ∑ α ∈ (BW.repr w).support, (BW.repr w α) • BW α := by
            conv_lhs => rw [← BW.linearCombination_repr w]
            rfl
          have hwval : u zeroR a • m =
              ∑ α ∈ (BW.repr w).support, (algebraMap k B (BW.repr w α)) • (BW α).1 := by
            have h1 := congrArg Subtype.val hw
            rw [Submodule.coe_sum] at h1
            exact h1
          rw [hwval, Finset.smul_sum]
          refine Submodule.sum_mem _ fun α _ => ?_
          rw [← mul_smul]
          have hmemProj : u a zeroR * algebraMap k B (BW.repr w α) ∈ leftIdemProj p := by
            show (u a zeroR * algebraMap k B (BW.repr w α)) * p =
              u a zeroR * algebraMap k B (BW.repr w α)
            rw [mul_assoc, Algebra.commutes, ← mul_assoc, hu_mul]; simp
          refine ⟨Finsupp.single α ⟨u a zeroR * algebraMap k B (BW.repr w α), hmemProj⟩, ?_⟩
          simp [Φ, Finsupp.sum_single_index]
      have hK_lt : HasProjectiveDimensionLT (ModuleCat.of B K) t := ih (by omega) K hK_vanish
      have hC_lt : HasProjectiveDimensionLT (ModuleCat.of B C) t := ih (by omega) C hC_vanish
      let Φ' : F →ₗ[B] Im := Φ.rangeRestrict
      have hΦ'_surj : Function.Surjective Φ' := LinearMap.surjective_rangeRestrict Φ
      have hkerΦ' : LinearMap.ker Φ' = K := LinearMap.ker_rangeRestrict Φ
      let iK : (K : Type) →ₗ[B] F := Submodule.subtype K
      have hcomp1 : Φ'.comp iK = 0 := by
        apply LinearMap.ext; intro x
        exact Subtype.ext (show Φ x.1 = 0 from x.2)
      let S1 := ShortComplex.moduleCatMk (X₁ := (K : Type)) (X₂ := F) (X₃ := (Im : Type)) iK Φ' hcomp1
      have hS1 : S1.ShortExact :=
        { exact := by
            rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
            exact (Submodule.range_subtype K).trans hkerΦ'.symm
          mono_f := (ModuleCat.mono_iff_injective S1.f).mpr Subtype.val_injective
          epi_g := (ModuleCat.epi_iff_surjective S1.g).mpr hΦ'_surj }
      have hF_proj : Projective (ModuleCat.of B F) :=
        (IsProjective.iff_projective F).mp inferInstance
      have hF_lt : HasProjectiveDimensionLT (ModuleCat.of B F) (t + 1) :=
        hasProjectiveDimensionLT_of_ge (ModuleCat.of B F) 1 (t + 1) (by omega)
      have hIm_lt : HasProjectiveDimensionLT (ModuleCat.of B Im) (t + 1) :=
        hS1.hasProjectiveDimensionLT_X₃ t hK_lt hF_lt
      have hS2 : (ShortComplex.moduleCatMk Im.subtype Im.mkQ
          (by ext x; exact (Submodule.Quotient.mk_eq_zero Im).mpr x.2)).ShortExact :=
        shortExact_of_linearMaps Im.subtype Im.mkQ Subtype.val_injective (Submodule.mkQ_surjective Im)
          (by rw [Submodule.range_subtype, Submodule.ker_mkQ])
      have hC_lt' : HasProjectiveDimensionLT (ModuleCat.of B C) (t + 1) :=
        hasProjectiveDimensionLT_of_ge (ModuleCat.of B C) t (t + 1) (by omega)
      exact hS2.hasProjectiveDimensionLT_X₂ (t + 1) hIm_lt hC_lt'
  intro M
  have hM := hstep N le_rfl M (fun i hi => absurd hi (not_le.mpr i.2))
  exact hasProjectiveDimensionLT_of_ge M N (N + 1) (Nat.le_succ N)

end TriangularGlobalDim

section EndAlgebraHelpers

/-- Scalar `k`-module structure on `X →ₗ[A] M` via `algebraMap k A`. -/
def homModK (k A : Type) [Field k] [Ring A] [Algebra k A]
    {M X : Type} [AddCommGroup M] [Module A M] [AddCommGroup X] [Module A X] :
    Module k (X →ₗ[A] M) where
  smul c φ :=
    { toFun := fun x => algebraMap k A c • φ x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply]
        rw [map_smul, ← mul_smul, ← mul_smul, Algebra.commutes] }
  one_smul φ := by apply LinearMap.ext; intro x; change algebraMap k A 1 • φ x = φ x; rw [map_one, one_smul]
  mul_smul c₁ c₂ φ := by
    apply LinearMap.ext; intro x
    change algebraMap k A (c₁ * c₂) • φ x = algebraMap k A c₁ • (algebraMap k A c₂ • φ x)
    rw [map_mul, mul_smul]
  smul_zero c := by apply LinearMap.ext; intro x; change algebraMap k A c • (0 : M) = 0; exact smul_zero _
  smul_add c φ₁ φ₂ := by
    apply LinearMap.ext; intro x
    change algebraMap k A c • (φ₁ x + φ₂ x) = algebraMap k A c • φ₁ x + algebraMap k A c • φ₂ x
    exact smul_add (algebraMap k A c) (φ₁ x) (φ₂ x)
  add_smul c₁ c₂ φ := by
    apply LinearMap.ext; intro x
    change algebraMap k A (c₁ + c₂) • φ x = algebraMap k A c₁ • φ x + algebraMap k A c₂ • φ x
    rw [map_add, add_smul]
  zero_smul φ := by apply LinearMap.ext; intro x; change algebraMap k A 0 • φ x = 0; rw [map_zero, zero_smul]

/-- Canonical `k`-algebra structure on `Module.End A M` for a `k`-algebra `A`. -/
def endAlgebraK (k A : Type) [Field k] [Ring A] [Algebra k A]
    (M : Type) [AddCommGroup M] [Module A M] :
    Algebra k (Module.End A M) :=
  letI : Module k (Module.End A M) := homModK k A
  { algebraMap :=
      { toFun := fun c =>
          { toFun := fun m => algebraMap k A c • m
            map_add' := fun m₁ m₂ => smul_add _ _ _
            map_smul' := fun a m => by
              simp only [RingHom.id_apply]
              rw [← mul_smul, ← mul_smul, Algebra.commutes] }
        map_one' := by apply LinearMap.ext; intro m; change algebraMap k A 1 • m = m; rw [map_one, one_smul]
        map_mul' := fun c₁ c₂ => by
          apply LinearMap.ext; intro m
          change algebraMap k A (c₁ * c₂) • m = algebraMap k A c₁ • (algebraMap k A c₂ • m)
          rw [map_mul, mul_smul]
        map_zero' := by apply LinearMap.ext; intro m; change algebraMap k A 0 • m = 0; rw [map_zero, zero_smul]
        map_add' := fun c₁ c₂ => by
          apply LinearMap.ext; intro m
          change algebraMap k A (c₁ + c₂) • m = algebraMap k A c₁ • m + algebraMap k A c₂ • m
          rw [map_add, add_smul] }
    commutes' := fun c f => by
      apply LinearMap.ext; intro m
      change algebraMap k A c • f m = f (algebraMap k A c • m)
      rw [map_smul]
    smul_def' := fun c f => by apply LinearMap.ext; intro m; rfl }

lemma hom_finite_k {k A : Type} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    {M X : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup X] [Module A X] [Module.Finite A X] :
    letI : Module k (X →ₗ[A] M) := homModK k A
    Module.Finite k (X →ₗ[A] M) := by
  letI : Module k M := Module.compHom M (algebraMap k A)
  letI : Module k X := Module.compHom X (algebraMap k A)
  haveI : IsScalarTower k A M := ⟨fun c a m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  haveI : IsScalarTower k A X := ⟨fun c a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  haveI : Module.Finite k M := Module.Finite.trans A M
  haveI : Module.Finite k X := Module.Finite.trans A X
  letI : Module k (X →ₗ[A] M) := homModK k A
  let incl : (X →ₗ[A] M) →ₗ[k] (X →ₗ[k] M) :=
    { toFun := fun φ => φ.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun c φ => by ext x; rfl }
  have hinj : Function.Injective incl := fun φ₁ φ₂ h => by
    ext x; exact congrArg (fun f : X →ₗ[k] M => f x) h
  exact Module.Finite.of_injective incl hinj

end EndAlgebraHelpers

/-! ### Section 2: Result 1 (Q1 Negative — Kronecker Quiver with M = A ⊕ D(A) ⊕ R) -/

section Result1Kronecker

inductive KronV : Type
  | v0
  | v1
  deriving DecidableEq

instance : Fintype KronV where
  elems := {.v0, .v1}
  complete := fun v => by cases v <;> simp

inductive KronHom : KronV → KronV → Type
  | arr (i : Fin 2) : KronHom .v0 .v1
  deriving DecidableEq

instance : Quiver.{0} KronV where
  Hom := KronHom

instance (a b : KronV) : Fintype (a ⟶ b) := by
  change Fintype (KronHom a b)
  cases a <;> cases b
  · exact ⟨∅, fun e => nomatch e⟩
  · exact ⟨{KronHom.arr 0, KronHom.arr 1}, fun e => by cases e with | arr i => fin_cases i <;> simp⟩
  · exact ⟨∅, fun e => nomatch e⟩
  · exact ⟨∅, fun e => nomatch e⟩

lemma kron_isAcyclic : IsAcyclicQuiver KronV := by
  intro a p
  cases p with
  | nil => rfl
  | cons q e =>
    change KronHom _ _ at e
    cases e
    cases q with
    | cons _ e' =>
      change KronHom _ _ at e'
      cases e'

abbrev kronP_e0 : QuiverPath KronV := ⟨.v0, .v0, Quiver.Path.nil⟩
abbrev kronP_e1 : QuiverPath KronV := ⟨.v1, .v1, Quiver.Path.nil⟩
abbrev kronP_a0 : QuiverPath KronV := ⟨.v0, .v1, Quiver.Path.nil.cons (KronHom.arr 0)⟩
abbrev kronP_a1 : QuiverPath KronV := ⟨.v0, .v1, Quiver.Path.nil.cons (KronHom.arr 1)⟩

lemma kronPath_cases (p : QuiverPath KronV) :
    p = kronP_e0 ∨ p = kronP_e1 ∨ p = kronP_a0 ∨ p = kronP_a1 := by
  rcases p with ⟨a, b, p⟩
  cases p with
  | nil =>
    cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | cons q e =>
    change KronHom _ _ at e
    cases e with
    | arr i =>
      cases q with
      | nil =>
        fin_cases i
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      | cons _ e' =>
        change KronHom _ _ at e'
        cases e'

lemma kronPath_finite : Finite (QuiverPath KronV) := by
  refine Finite.of_surjective (fun i : Fin 4 =>
      match i with
      | 0 => kronP_e0
      | 1 => kronP_e1
      | 2 => kronP_a0
      | 3 => kronP_a1) fun p => ?_
  rcases kronPath_cases p with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

lemma kronAlg_finite_k (k : Type) [Field k] : Module.Finite k (PathAlgebra k KronV) := by
  haveI : Finite (QuiverPath KronV) := kronPath_finite
  haveI : Fintype (QuiverPath KronV) := Fintype.ofFinite _
  let e : PathAlgebra k KronV ≃ₗ[k] (QuiverPath KronV →₀ k) :=
    { toFun := PathAlgebra.toFinsupp
      invFun := PathAlgebra.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

lemma kronAlg_eq_lincomb {k : Type} [Field k] (x : PathAlgebra k KronV) :
    x = x.toFinsupp kronP_e0 • pathBasis k kronP_e0 +
        x.toFinsupp kronP_e1 • pathBasis k kronP_e1 +
        x.toFinsupp kronP_a0 • pathBasis k kronP_a0 +
        x.toFinsupp kronP_a1 • pathBasis k kronP_a1 := by
  classical
  have h01 : kronP_e0 ≠ kronP_e1 := by decide
  have h02 : kronP_e0 ≠ kronP_a0 := by intro h; cases h
  have h03 : kronP_e0 ≠ kronP_a1 := by intro h; cases h
  have h12 : kronP_e1 ≠ kronP_a0 := by intro h; cases h
  have h13 : kronP_e1 ≠ kronP_a1 := by intro h; cases h
  have h23 : kronP_a0 ≠ kronP_a1 := by intro h; cases h
  apply pathAlgebra_ext
  ext p
  rcases kronPath_cases p with rfl | rfl | rfl | rfl <;>
    simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]

/-- The 4-dimensional indecomposable regular Kronecker module `R = (k^2 ⇉ k^2)` with
`α ↦ I_2`, `β ↦ J_2(0)`. -/
structure KronR (k : Type) [Field k] where
  u : Fin 2 → k
  v : Fin 2 → k

section KronRInstances

variable {k : Type} [Field k]

instance : Zero (KronR k) := ⟨⟨0, 0⟩⟩
instance : Add (KronR k) := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
instance : Neg (KronR k) := ⟨fun x => ⟨-x.u, -x.v⟩⟩
instance : Sub (KronR k) := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
instance : SMul k (KronR k) := ⟨fun c x => ⟨c • x.u, c • x.v⟩⟩

lemma kronR_ext {x y : KronR k} (hu : x.u = y.u) (hv : x.v = y.v) : x = y := by
  cases x; cases y; simp only [KronR.mk.injEq]; exact ⟨hu, hv⟩

instance : AddCommGroup (KronR k) where
  add_assoc a b c := kronR_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := kronR_ext (zero_add _) (zero_add _)
  add_zero a := kronR_ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := kronR_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := kronR_ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := kronR_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module k (KronR k) where
  one_smul a := kronR_ext (one_smul k _) (one_smul k _)
  mul_smul c d a := kronR_ext (mul_smul c d _) (mul_smul c d _)
  smul_zero c := kronR_ext (smul_zero c) (smul_zero c)
  smul_add c a b := kronR_ext (smul_add c _ _) (smul_add c _ _)
  add_smul c d a := kronR_ext (add_smul c d _) (add_smul c d _)
  zero_smul a := kronR_ext (zero_smul k _) (zero_smul k _)

def kronRAct (x : PathAlgebra k KronV) (r : KronR k) : KronR k :=
  ⟨x.toFinsupp kronP_e0 • r.u,
   x.toFinsupp kronP_e1 • r.v + x.toFinsupp kronP_a0 • r.u +
     x.toFinsupp kronP_a1 • ![r.u 1, 0]⟩

@[simp] lemma kronR_zero_u : (0 : KronR k).u = 0 := rfl
@[simp] lemma kronR_zero_v : (0 : KronR k).v = 0 := rfl
@[simp] lemma kronR_add_u (x y : KronR k) : (x + y).u = x.u + y.u := rfl
@[simp] lemma kronR_add_v (x y : KronR k) : (x + y).v = x.v + y.v := rfl
@[simp] lemma kronR_ksmul_u (c : k) (x : KronR k) : (c • x).u = c • x.u := rfl
@[simp] lemma kronR_ksmul_v (c : k) (x : KronR k) : (c • x).v = c • x.v := rfl

lemma kron_path_ne :
    kronP_e0 ≠ kronP_e1 ∧ kronP_e0 ≠ kronP_a0 ∧ kronP_e0 ≠ kronP_a1 ∧
    kronP_e1 ≠ kronP_a0 ∧ kronP_e1 ≠ kronP_a1 ∧ kronP_a0 ≠ kronP_a1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

lemma kron_mul_e0 (x y : PathAlgebra k KronV) :
    (x * y).toFinsupp kronP_e0 = x.toFinsupp kronP_e0 * y.toFinsupp kronP_e0 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kron_path_ne
  conv_lhs => rw [kronAlg_eq_lincomb x, kronAlg_eq_lincomb y]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, pathBasis_mul, pathMul,
    toFinsupp_add, toFinsupp_smul, toFinsupp_pathBasis, toFinsupp_zero,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
  simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
    mul_comm]

lemma kron_mul_e1 (x y : PathAlgebra k KronV) :
    (x * y).toFinsupp kronP_e1 = x.toFinsupp kronP_e1 * y.toFinsupp kronP_e1 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kron_path_ne
  conv_lhs => rw [kronAlg_eq_lincomb x, kronAlg_eq_lincomb y]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, pathBasis_mul, pathMul,
    toFinsupp_add, toFinsupp_smul, toFinsupp_pathBasis, toFinsupp_zero,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
  simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
    mul_comm]

lemma kron_mul_a0 (x y : PathAlgebra k KronV) :
    (x * y).toFinsupp kronP_a0 =
      x.toFinsupp kronP_e1 * y.toFinsupp kronP_a0 + x.toFinsupp kronP_a0 * y.toFinsupp kronP_e0 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kron_path_ne
  conv_lhs => rw [kronAlg_eq_lincomb x, kronAlg_eq_lincomb y]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, pathBasis_mul, pathMul,
    toFinsupp_add, toFinsupp_smul, toFinsupp_pathBasis, toFinsupp_zero,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
  simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring

lemma kron_mul_a1 (x y : PathAlgebra k KronV) :
    (x * y).toFinsupp kronP_a1 =
      x.toFinsupp kronP_e1 * y.toFinsupp kronP_a1 + x.toFinsupp kronP_a1 * y.toFinsupp kronP_e0 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kron_path_ne
  conv_lhs => rw [kronAlg_eq_lincomb x, kronAlg_eq_lincomb y]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, pathBasis_mul, pathMul,
    toFinsupp_add, toFinsupp_smul, toFinsupp_pathBasis, toFinsupp_zero,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_mul]
  simp [h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  ring

lemma kron_one_toFinsupp :
    (1 : PathAlgebra k KronV).toFinsupp kronP_e0 = 1 ∧
    (1 : PathAlgebra k KronV).toFinsupp kronP_e1 = 1 ∧
    (1 : PathAlgebra k KronV).toFinsupp kronP_a0 = 0 ∧
    (1 : PathAlgebra k KronV).toFinsupp kronP_a1 = 0 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kron_path_ne
  have h1 : (1 : PathAlgebra k KronV).toFinsupp =
      Finsupp.single kronP_e0 (1 : k) + Finsupp.single kronP_e1 (1 : k) := by
    change ∑ v : KronV, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : QuiverPath KronV) (1 : k) = _
    rw [show (Finset.univ : Finset KronV) = {.v0, .v1} from rfl, Finset.sum_pair (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [h1, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]

instance : Module (PathAlgebra k KronV) (KronR k) where
  smul := kronRAct
  one_smul r := by
    obtain ⟨he0, he1, ha0, ha1⟩ := kron_one_toFinsupp (k := k)
    apply kronR_ext
    · ext i; change (1 : PathAlgebra k KronV).toFinsupp kronP_e0 * r.u i = r.u i; rw [he0, one_mul]
    · ext i
      change (1 : PathAlgebra k KronV).toFinsupp kronP_e1 * r.v i +
        (1 : PathAlgebra k KronV).toFinsupp kronP_a0 * r.u i +
        (1 : PathAlgebra k KronV).toFinsupp kronP_a1 * (![r.u 1, 0] : Fin 2 → k) i = r.v i
      rw [he1, ha0, ha1]; ring
  mul_smul x y r := by
    apply kronR_ext
    · ext i
      change (x * y).toFinsupp kronP_e0 * r.u i = x.toFinsupp kronP_e0 * (y.toFinsupp kronP_e0 * r.u i)
      rw [kron_mul_e0, mul_assoc]
    · ext i
      change (x * y).toFinsupp kronP_e1 * r.v i + (x * y).toFinsupp kronP_a0 * r.u i +
        (x * y).toFinsupp kronP_a1 * (![r.u 1, 0] : Fin 2 → k) i =
        x.toFinsupp kronP_e1 * (y.toFinsupp kronP_e1 * r.v i + y.toFinsupp kronP_a0 * r.u i +
          y.toFinsupp kronP_a1 * (![r.u 1, 0] : Fin 2 → k) i) +
        x.toFinsupp kronP_a0 * (y.toFinsupp kronP_e0 * r.u i) +
        x.toFinsupp kronP_a1 * (![y.toFinsupp kronP_e0 * r.u 1, 0] : Fin 2 → k) i
      fin_cases i <;>
        simp [kron_mul_e1, kron_mul_a0, kron_mul_a1] <;> ring
  smul_zero x := by
    apply kronR_ext
    · ext i; change x.toFinsupp kronP_e0 * 0 = 0; ring
    · ext i; fin_cases i <;>
        (change x.toFinsupp kronP_e1 * 0 + x.toFinsupp kronP_a0 * 0 +
          x.toFinsupp kronP_a1 * (![(0 : k), 0] : Fin 2 → k) _ = 0; simp)
  smul_add x r s := by
    apply kronR_ext
    · ext i; change x.toFinsupp kronP_e0 * (r.u i + s.u i) =
        x.toFinsupp kronP_e0 * r.u i + x.toFinsupp kronP_e0 * s.u i; ring
    · ext i; fin_cases i <;>
        (change x.toFinsupp kronP_e1 * (r.v _ + s.v _) + x.toFinsupp kronP_a0 * (r.u _ + s.u _) +
          x.toFinsupp kronP_a1 * (![r.u 1 + s.u 1, 0] : Fin 2 → k) _ =
          (x.toFinsupp kronP_e1 * r.v _ + x.toFinsupp kronP_a0 * r.u _ +
            x.toFinsupp kronP_a1 * (![r.u 1, 0] : Fin 2 → k) _) +
          (x.toFinsupp kronP_e1 * s.v _ + x.toFinsupp kronP_a0 * s.u _ +
            x.toFinsupp kronP_a1 * (![s.u 1, 0] : Fin 2 → k) _); simp; ring)
  add_smul x y r := by
    apply kronR_ext
    · ext i; change (x.toFinsupp kronP_e0 + y.toFinsupp kronP_e0) * r.u i =
        x.toFinsupp kronP_e0 * r.u i + y.toFinsupp kronP_e0 * r.u i; ring
    · ext i; fin_cases i <;>
        (change (x.toFinsupp kronP_e1 + y.toFinsupp kronP_e1) * r.v _ +
          (x.toFinsupp kronP_a0 + y.toFinsupp kronP_a0) * r.u _ +
          (x.toFinsupp kronP_a1 + y.toFinsupp kronP_a1) * (![r.u 1, 0] : Fin 2 → k) _ =
          (x.toFinsupp kronP_e1 * r.v _ + x.toFinsupp kronP_a0 * r.u _ +
            x.toFinsupp kronP_a1 * (![r.u 1, 0] : Fin 2 → k) _) +
          (y.toFinsupp kronP_e1 * r.v _ + y.toFinsupp kronP_a0 * r.u _ +
            y.toFinsupp kronP_a1 * (![r.u 1, 0] : Fin 2 → k) _); simp; ring)
  zero_smul r := by
    apply kronR_ext
    · ext i; change (0 : k) * r.u i = 0; ring
    · ext i; change (0 : k) * r.v i + 0 * r.u i + 0 * (![r.u 1, 0] : Fin 2 → k) i = 0; ring

@[simp] lemma kronR_smul_u (x : PathAlgebra k KronV) (r : KronR k) :
    (x • r).u = x.toFinsupp kronP_e0 • r.u := rfl

@[simp] lemma kronR_smul_v (x : PathAlgebra k KronV) (r : KronR k) :
    (x • r).v = x.toFinsupp kronP_e1 • r.v + x.toFinsupp kronP_a0 • r.u +
      x.toFinsupp kronP_a1 • ![r.u 1, 0] := rfl

instance : IsScalarTower k (PathAlgebra k KronV) (KronR k) where
  smul_assoc c x r := by
    apply kronR_ext
    · ext i; simp [mul_assoc]
    · ext i; fin_cases i <;>
        (change c * x.toFinsupp kronP_e1 * r.v _ + c * x.toFinsupp kronP_a0 * r.u _ +
          c * x.toFinsupp kronP_a1 * (![r.u 1, 0] : Fin 2 → k) _ =
          c * (x.toFinsupp kronP_e1 * r.v _ + x.toFinsupp kronP_a0 * r.u _ +
            x.toFinsupp kronP_a1 * (![r.u 1, 0] : Fin 2 → k) _); ring)

lemma kronR_finite_k : Module.Finite k (KronR k) := by
  let e : KronR k ≃ₗ[k] ((Fin 2 → k) × (Fin 2 → k)) :=
    { toFun := fun r => (r.u, r.v)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.equiv e.symm

lemma kron_hom_R_A_zero (f : KronR k →ₗ[PathAlgebra k KronV] PathAlgebra k KronV) : f = 0 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kron_path_ne
  let e0 := pathBasis k kronP_e0
  let a0 := pathBasis k kronP_a0
  let a1 := pathBasis k kronP_a1
  let u0 : KronR k := ⟨![1, 0], 0⟩
  let u1 : KronR k := ⟨![0, 1], 0⟩
  let v0 : KronR k := ⟨0, ![1, 0]⟩
  let v1 : KronR k := ⟨0, ![0, 1]⟩
  have he0u0 : e0 • u0 = u0 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [e0, u0, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have he0u1 : e0 • u1 = u1 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [e0, u1, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have ha0u0 : a0 • u0 = v0 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a0, u0, v0, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have ha0u1 : a0 • u1 = v1 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a0, u1, v1, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have ha1u0 : a1 • u0 = 0 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a1, u0, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have ha1u1 : a1 • u1 = v0 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a1, u1, v0, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have he0_kill : ∀ x : PathAlgebra k KronV, e0 * x = x →
      x.toFinsupp kronP_e1 = 0 ∧ x.toFinsupp kronP_a0 = 0 ∧ x.toFinsupp kronP_a1 = 0 := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [← hx, kron_mul_e1]; simp [e0, h01]
    · rw [← hx, kron_mul_a0]; simp [e0, h01, h02]
    · rw [← hx, kron_mul_a1]; simp [e0, h01, h03]
  have hfu0 : f u0 = 0 := by
    have h1 : e0 * f u0 = f u0 := by change e0 • f u0 = f u0; rw [← map_smul, he0u0]
    have h2 : a1 * f u0 = 0 := by change a1 • f u0 = 0; rw [← map_smul, ha1u0, map_zero]
    have hc := congrArg (fun z : PathAlgebra k KronV => z.toFinsupp kronP_a1) h2
    rw [kron_mul_a1] at hc
    simp [a1, h13.symm] at hc
    obtain ⟨h_e1, h_a0, h_a1⟩ := he0_kill (f u0) h1
    rw [kronAlg_eq_lincomb (f u0), hc, h_e1, h_a0, h_a1]; simp
  have hfv0 : f v0 = 0 := by rw [← ha0u0, map_smul, hfu0, smul_zero]
  have hfu1 : f u1 = 0 := by
    have h1 : e0 * f u1 = f u1 := by change e0 • f u1 = f u1; rw [← map_smul, he0u1]
    have h2 : a1 * f u1 = 0 := by change a1 • f u1 = 0; rw [← map_smul, ha1u1, hfv0]
    have hc := congrArg (fun z : PathAlgebra k KronV => z.toFinsupp kronP_a1) h2
    rw [kron_mul_a1] at hc
    simp [a1, h13.symm] at hc
    obtain ⟨h_e1, h_a0, h_a1⟩ := he0_kill (f u1) h1
    rw [kronAlg_eq_lincomb (f u1), hc, h_e1, h_a0, h_a1]; simp
  have hfv1 : f v1 = 0 := by rw [← ha0u1, map_smul, hfu1, smul_zero]
  ext r
  have hr : r = r.u 0 • u0 + r.u 1 • u1 + r.v 0 • v0 + r.v 1 • v1 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;> simp [u0, u1, v0, v1]
  have hfk : ∀ (c : k) (x : KronR k), f (c • x) = c • f x := fun c x => by
    rw [← algebraMap_smul (PathAlgebra k KronV) c x, map_smul, algebraMap_smul]
  rw [hr, map_add, map_add, map_add, hfk, hfk, hfk, hfk, hfu0, hfu1, hfv0, hfv1]
  simp

lemma kron_hom_D_R_zero (f : DualMod k (PathAlgebra k KronV) →ₗ[PathAlgebra k KronV] KronR k) :
    f = 0 := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kron_path_ne
  let e0 := pathBasis k kronP_e0
  let e1 := pathBasis k kronP_e1
  let a0 := pathBasis k kronP_a0
  let a1 := pathBasis k kronP_a1
  let dualOf : QuiverPath KronV → DualMod k (PathAlgebra k KronV) := fun p =>
    ⟨{ toFun := fun x => x.toFinsupp p
       map_add' := fun x y => rfl
       map_smul' := fun c x => rfl }⟩
  let d_e0 := dualOf kronP_e0
  let d_e1 := dualOf kronP_e1
  let d_a0 := dualOf kronP_a0
  let d_a1 := dualOf kronP_a1
  have hde0_e0 : e0 • d_e0 = d_e0 := by
    apply dualMod_ext; ext x
    change (x * e0).toFinsupp kronP_e0 = x.toFinsupp kronP_e0
    rw [kron_mul_e0]; simp [e0]
  have hde0_a0 : a0 • d_e0 = 0 := by
    apply dualMod_ext; ext x
    change (x * a0).toFinsupp kronP_e0 = 0
    rw [kron_mul_e0]; simp [a0, h02.symm]
  have hda0_e0 : e0 • d_a0 = d_a0 := by
    apply dualMod_ext; ext x
    change (x * e0).toFinsupp kronP_a0 = x.toFinsupp kronP_a0
    rw [kron_mul_a0]; simp [e0, h02]
  have hda1_e0 : e0 • d_a1 = d_a1 := by
    apply dualMod_ext; ext x
    change (x * e0).toFinsupp kronP_a1 = x.toFinsupp kronP_a1
    rw [kron_mul_a1]; simp [e0, h03]
  have hda1_a0 : a0 • d_a1 = 0 := by
    apply dualMod_ext; ext x
    change (x * a0).toFinsupp kronP_a1 = 0
    rw [kron_mul_a1]; simp [a0, h02.symm, h23]
  have hda1_a1 : a1 • d_a1 = d_e1 := by
    apply dualMod_ext; ext x
    change (x * a1).toFinsupp kronP_a1 = x.toFinsupp kronP_e1
    rw [kron_mul_a1]; simp [a1, h03.symm]
  have hda0_a0 : a0 • d_a0 = d_e1 := by
    apply dualMod_ext; ext x
    change (x * a0).toFinsupp kronP_a0 = x.toFinsupp kronP_e1
    rw [kron_mul_a0]; simp [a0, h02.symm]
  have hfd_e0 : f d_e0 = 0 := by
    have h1 : e0 • f d_e0 = f d_e0 := by rw [← map_smul, hde0_e0]
    have h2 : a0 • f d_e0 = 0 := by rw [← map_smul, hde0_a0, map_zero]
    have hv : (f d_e0).v = 0 := by
      have := congrArg KronR.v h1
      simpa [e0, h01, h02, h03] using this.symm
    have hu : (f d_e0).u = 0 := by
      have := congrArg KronR.v h2
      simpa [a0, h12.symm, h23] using this
    exact kronR_ext hu hv
  have hfd_a1 : f d_a1 = 0 := by
    have h1 : e0 • f d_a1 = f d_a1 := by rw [← map_smul, hda1_e0]
    have h2 : a0 • f d_a1 = 0 := by rw [← map_smul, hda1_a0, map_zero]
    have hv : (f d_a1).v = 0 := by
      have := congrArg KronR.v h1
      simpa [e0, h01, h02, h03] using this.symm
    have hu : (f d_a1).u = 0 := by
      have := congrArg KronR.v h2
      simpa [a0, h12.symm, h23] using this
    exact kronR_ext hu hv
  have hfd_e1 : f d_e1 = 0 := by rw [← hda1_a1, map_smul, hfd_a1, smul_zero]
  have hfd_a0 : f d_a0 = 0 := by
    have h1 : e0 • f d_a0 = f d_a0 := by rw [← map_smul, hda0_e0]
    have h2 : a0 • f d_a0 = 0 := by rw [← map_smul, hda0_a0, hfd_e1]
    have hv : (f d_a0).v = 0 := by
      have := congrArg KronR.v h1
      simpa [e0, h01, h02, h03] using this.symm
    have hu : (f d_a0).u = 0 := by
      have := congrArg KronR.v h2
      simpa [a0, h12.symm, h23] using this
    exact kronR_ext hu hv
  apply LinearMap.ext; intro φ
  have hφ : φ = φ.toLinearMap e0 • d_e0 + φ.toLinearMap e1 • d_e1 +
      φ.toLinearMap a0 • d_a0 + φ.toLinearMap a1 • d_a1 := by
    apply dualMod_ext; apply LinearMap.ext; intro x
    change φ.toLinearMap x = _
    conv_lhs => rw [kronAlg_eq_lincomb x]
    simp only [map_add, map_smul, dualMod_add_apply, dualMod_ksmul_apply, smul_eq_mul]
    change x.toFinsupp kronP_e0 * φ.toLinearMap (pathBasis k kronP_e0) +
        x.toFinsupp kronP_e1 * φ.toLinearMap (pathBasis k kronP_e1) +
        x.toFinsupp kronP_a0 * φ.toLinearMap (pathBasis k kronP_a0) +
        x.toFinsupp kronP_a1 * φ.toLinearMap (pathBasis k kronP_a1) =
      φ.toLinearMap (pathBasis k kronP_e0) * x.toFinsupp kronP_e0 +
        φ.toLinearMap (pathBasis k kronP_e1) * x.toFinsupp kronP_e1 +
        φ.toLinearMap (pathBasis k kronP_a0) * x.toFinsupp kronP_a0 +
        φ.toLinearMap (pathBasis k kronP_a1) * x.toFinsupp kronP_a1
    ring
  have hfk : ∀ (c : k) (ψ : DualMod k (PathAlgebra k KronV)), f (c • ψ) = c • f ψ := fun c ψ => by
    rw [← algebraMap_smul (PathAlgebra k KronV) c ψ, map_smul, algebraMap_smul]
  rw [hφ, map_add, map_add, map_add, hfk, hfk, hfk, hfk, hfd_e0, hfd_e1, hfd_a0, hfd_a1]
  simp

lemma kron_end_R_characterize (f : KronR k →ₗ[PathAlgebra k KronV] KronR k) :
    ∃ a b : k, ∀ r : KronR k,
      f r = ⟨![a * r.u 0 + b * r.u 1, a * r.u 1], ![a * r.v 0 + b * r.v 1, a * r.v 1]⟩ := by
  classical
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := kron_path_ne
  let e0 := pathBasis k kronP_e0
  let a0 := pathBasis k kronP_a0
  let a1 := pathBasis k kronP_a1
  let u0 : KronR k := ⟨![1, 0], 0⟩
  let u1 : KronR k := ⟨![0, 1], 0⟩
  let v0 : KronR k := ⟨0, ![1, 0]⟩
  let v1 : KronR k := ⟨0, ![0, 1]⟩
  have he0u0 : e0 • u0 = u0 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [e0, u0, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have he0u1 : e0 • u1 = u1 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [e0, u1, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have ha0u0 : a0 • u0 = v0 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a0, u0, v0, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have ha0u1 : a0 • u1 = v1 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a0, u1, v1, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have ha1u0 : a1 • u0 = 0 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a1, u0, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  have ha1u1 : a1 • u1 = v0 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a1, u1, v0, h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  let a : k := (f u0).u 0
  let b : k := (f u1).u 0
  have hu0v : (f u0).v = 0 := by
    have h := congrArg KronR.v (show e0 • f u0 = f u0 by rw [← map_smul, he0u0])
    simpa [e0, h01, h02, h03] using h.symm
  have hu1v : (f u1).v = 0 := by
    have h := congrArg KronR.v (show e0 • f u1 = f u1 by rw [← map_smul, he0u1])
    simpa [e0, h01, h02, h03] using h.symm
  have hu01 : (f u0).u 1 = 0 := by
    have h := congrArg (fun z : KronR k => z.v 0) (show a1 • f u0 = 0 by rw [← map_smul, ha1u0, map_zero])
    simpa [a1, h13.symm, h23.symm] using h
  have hfv0_1 : f v0 = a0 • f u0 := by rw [← ha0u0, map_smul]
  have hfv0_2 : f v0 = a1 • f u1 := by rw [← ha1u1, map_smul]
  have hu11 : (f u1).u 1 = a := by
    have h := congrArg (fun z : KronR k => z.v 0) (hfv0_2.symm.trans hfv0_1)
    simpa [a0, a1, a, h12.symm, h13.symm, h23, h23.symm] using h
  have hfu0 : f u0 = ⟨![a, 0], 0⟩ := by
    apply kronR_ext
    · ext i; fin_cases i <;> simp [a, hu01]
    · exact hu0v
  have hfu1 : f u1 = ⟨![b, a], 0⟩ := by
    apply kronR_ext
    · ext i; fin_cases i <;> simp [b, hu11]
    · exact hu1v
  have hfv0 : f v0 = ⟨0, ![a, 0]⟩ := by
    rw [hfv0_1, hfu0]
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a0, h02, h02.symm, h12, h12.symm, h23, h23.symm]
  have hfv1 : f v1 = ⟨0, ![b, a]⟩ := by
    rw [← ha0u1, map_smul, hfu1]
    apply kronR_ext <;> ext i <;> fin_cases i <;>
      simp [a0, h02, h02.symm, h12, h12.symm, h23, h23.symm]
  refine ⟨a, b, fun r => ?_⟩
  have hr : r = r.u 0 • u0 + r.u 1 • u1 + r.v 0 • v0 + r.v 1 • v1 := by
    apply kronR_ext <;> ext i <;> fin_cases i <;> simp [u0, u1, v0, v1]
  have hfk : ∀ (c : k) (x : KronR k), f (c • x) = c • f x := fun c x => by
    rw [← algebraMap_smul (PathAlgebra k KronV) c x, map_smul, algebraMap_smul]
  conv_lhs => rw [hr]
  rw [map_add, map_add, map_add, hfk, hfk, hfk, hfk, hfu0, hfu1, hfv0, hfv1]
  apply kronR_ext <;> ext i <;> fin_cases i <;>
    (simp only [kronR_add_u, kronR_add_v, kronR_ksmul_u, kronR_ksmul_v, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]; dsimp; ring)

end KronRInstances

abbrev KronA (k : Type) [Field k] := PathAlgebra k KronV
abbrev KronM (k : Type) [Field k] := KronA k × DualMod k (KronA k) × KronR k

theorem result1_kronecker (k : Type) [Field k] :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Quiver.{0} V)
      (_ : ∀ i j : V, Fintype (i ⟶ j)),
      IsAcyclicQuiver V ∧
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (PathAlgebra k V) M),
        Module.Finite (PathAlgebra k V) M ∧
        IsGeneratorCogenerator k (PathAlgebra k V) M ∧
        ¬ HasFiniteGlobalDim (Module.End (PathAlgebra k V) M) := by
  haveI : Module.Finite k (KronA k) := kronAlg_finite_k k
  haveI : Module.Finite k (DualMod k (KronA k)) := dualMod_finite_k
  haveI : Module.Finite k (KronR k) := kronR_finite_k
  haveI : Module.Finite (KronA k) (DualMod k (KronA k)) := dualMod_finite_A
  haveI : Module.Finite (KronA k) (KronR k) := module_finite_of_finite_k (k := k) (A := KronA k)
  have hMfin : Module.Finite (KronA k) (KronM k) := inferInstance
  have hGen : IsGeneratorCogenerator k (KronA k) (KronM k) := by
    refine ⟨⟨1, ?_, ?_, ?_⟩, ⟨1, ?_, ?_, ?_⟩⟩
    · exact
        { toFun := fun a _ => (a, 0, 0)
          map_add' := fun x y => funext fun _ => Prod.ext rfl (Prod.ext (by simp) (by simp))
          map_smul' := fun r x => funext fun _ => Prod.ext rfl (Prod.ext (by simp) (by simp)) }
    · exact
        { toFun := fun f => (f 0).1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    · apply LinearMap.ext; intro a; rfl
    · exact
        { toFun := fun φ _ => (0, φ, 0)
          map_add' := fun x y => funext fun _ => Prod.ext (by simp) (Prod.ext rfl (by simp))
          map_smul' := fun r x => funext fun _ => Prod.ext (by simp) (Prod.ext rfl (by simp)) }
    · exact
        { toFun := fun f => (f 0).2.1
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    · apply LinearMap.ext; intro φ; rfl
  refine ⟨KronV, inferInstance, inferInstance, inferInstance, inferInstance,
    kron_isAcyclic, KronM k, inferInstance, inferInstance, hMfin, hGen, ?_⟩
  let B := Module.End (KronA k) (KronM k)
  haveI : Module.Finite k (DualMod k (KronA k) × KronR k) := inferInstance
  haveI : Module.Finite k (KronM k) := inferInstance
  letI : Algebra k B :=
    { algebraMap :=
        { toFun := fun c =>
            { toFun := fun m => c • m
              map_add' := fun m₁ m₂ => smul_add c m₁ m₂
              map_smul' := fun a m => by
                simp only [RingHom.id_apply]
                exact (smul_comm a c m).symm }
          map_one' := by apply LinearMap.ext; intro m; exact one_smul k m
          map_mul' := fun c₁ c₂ => by apply LinearMap.ext; intro m; exact mul_smul c₁ c₂ m
          map_zero' := by apply LinearMap.ext; intro m; exact zero_smul k m
          map_add' := fun c₁ c₂ => by apply LinearMap.ext; intro m; exact add_smul c₁ c₂ m }
      commutes' := fun c f => by
        apply LinearMap.ext; intro m
        change c • f m = f (c • m)
        rw [← algebraMap_smul (KronA k) c m, map_smul, algebraMap_smul]
      smul_def' := fun c f => by apply LinearMap.ext; intro m; rfl }
  have hBfin : Module.Finite k B := by
    let incl : B →ₗ[k] (KronM k →ₗ[k] KronM k) :=
      { toFun := fun f => f.restrictScalars k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun f g h => by
      apply LinearMap.ext; intro m; exact congrArg (fun φ : KronM k →ₗ[k] KronM k => φ m) h
    exact Module.Finite.of_injective incl hinj
  let eR : B :=
    { toFun := fun m => (0, 0, m.2.2)
      map_add' := fun _ _ => Prod.ext (by simp) (Prod.ext (by simp) rfl)
      map_smul' := fun _ _ => Prod.ext (by simp) (Prod.ext (by simp) rfl) }
  let xR : B :=
    { toFun := fun m => (0, 0, ⟨![m.2.2.u 1, 0], ![m.2.2.v 1, 0]⟩)
      map_add' := fun m₁ m₂ => by
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        apply kronR_ext <;> ext i <;> fin_cases i <;> simp
      map_smul' := fun a m => by
        refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
        apply kronR_ext <;> ext i <;> fin_cases i <;>
          (simp only [Prod.smul_snd, kronR_smul_u, kronR_smul_v, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]; dsimp; try ring) }
  have heR_idem : eR * eR = eR := by apply LinearMap.ext; intro m; rfl
  have hxR_sq : xR * xR = 0 := by
    apply LinearMap.ext; intro m
    refine Prod.ext rfl (Prod.ext rfl ?_)
    apply kronR_ext <;> ext i <;> fin_cases i <;> rfl
  have heR_xR : eR * xR = xR := by apply LinearMap.ext; intro m; rfl
  have hxR_eR : xR * eR = xR := by apply LinearMap.ext; intro m; rfl
  have hRA : ∀ (f : B) (r : KronR k), (f (0, 0, r)).1 = 0 := by
    intro f r
    let g : KronR k →ₗ[KronA k] KronA k :=
      { toFun := fun s => (f (0, 0, s)).1
        map_add' := fun s₁ s₂ => by
          rw [show (0, 0, s₁ + s₂) = ((0, 0, s₁) : KronM k) + (0, 0, s₂) by simp, map_add]; rfl
        map_smul' := fun a s => by
          rw [show (0, 0, a • s) = a • ((0, 0, s) : KronM k) by simp, map_smul]; rfl }
    have hg0 : g = 0 := kron_hom_R_A_zero g
    exact congrArg (fun φ : KronR k →ₗ[KronA k] KronA k => φ r) hg0
  have hDR : ∀ (f : B) (φ : DualMod k (KronA k)), (f (0, φ, 0)).2.2 = 0 := by
    intro f φ
    let g : DualMod k (KronA k) →ₗ[KronA k] KronR k :=
      { toFun := fun ψ => (f (0, ψ, 0)).2.2
        map_add' := fun ψ₁ ψ₂ => by
          rw [show (0, ψ₁ + ψ₂, 0) = ((0, ψ₁, 0) : KronM k) + (0, ψ₂, 0) by simp, map_add]; rfl
        map_smul' := fun a ψ => by
          rw [show (0, a • ψ, 0) = a • ((0, ψ, 0) : KronM k) by simp, map_smul]; rfl }
    have hg0 : g = 0 := kron_hom_D_R_zero g
    exact congrArg (fun φ' : DualMod k (KronA k) →ₗ[KronA k] KronR k => φ' φ) hg0
  have hRR : ∀ f : B, ∃ a b : k, ∀ r : KronR k,
      (f (0, 0, r)).2.2 = ⟨![a * r.u 0 + b * r.u 1, a * r.u 1], ![a * r.v 0 + b * r.v 1, a * r.v 1]⟩ := by
    intro f
    let g : KronR k →ₗ[KronA k] KronR k :=
      { toFun := fun s => (f (0, 0, s)).2.2
        map_add' := fun s₁ s₂ => by
          rw [show (0, 0, s₁ + s₂) = ((0, 0, s₁) : KronM k) + (0, 0, s₂) by simp, map_add]; rfl
        map_smul' := fun a s => by
          rw [show (0, 0, a • s) = a • ((0, 0, s) : KronM k) by simp, map_smul]; rfl }
    exact kron_end_R_characterize g
  have hker_eq_im : ∀ f : B, eR * f = f → xR * f = 0 → ∃ g : B, eR * g = g ∧ xR * g = f := by
    intro f hf hx
    have hf1 : ∀ m : KronM k, (f m).1 = 0 := fun m => by
      have := congrArg (fun h : B => (h m).1) hf; exact this.symm
    have hf2 : ∀ m : KronM k, (f m).2.1 = 0 := fun m => by
      have := congrArg (fun h : B => (h m).2.1) hf; exact this.symm
    let r1 : KronR k := (f (1, 0, 0)).2.2
    have hr1_u1 : r1.u 1 = 0 := by
      have h0 := congrArg (fun h : B => (h (1, 0, 0)).2.2.u 0) hx
      change (f (1, 0, 0)).2.2.u 1 = 0 at h0
      exact h0
    have hr1_v1 : r1.v 1 = 0 := by
      have h0 := congrArg (fun h : B => (h (1, 0, 0)).2.2.v 0) hx
      change (f (1, 0, 0)).2.2.v 1 = 0 at h0
      exact h0
    let r1' : KronR k := ⟨![0, r1.u 0], ![0, r1.v 0]⟩
    obtain ⟨a, b, hab⟩ := hRR f
    have ha0 : a = 0 := by
      have h0 := congrArg (fun h : B => (h (0, 0, ⟨![0, 1], 0⟩)).2.2.u 0) hx
      change (f (0, 0, ⟨![0, 1], 0⟩)).2.2.u 1 = 0 at h0
      rw [hab ⟨![0, 1], 0⟩] at h0
      simpa using h0
    let g : B :=
      { toFun := fun m => (0, 0, m.1 • r1' + b • m.2.2)
        map_add' := fun m₁ m₂ => by
          refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
          change (m₁.1 + m₂.1) • r1' + b • (m₁.2.2 + m₂.2.2) =
            (m₁.1 • r1' + b • m₁.2.2) + (m₂.1 • r1' + b • m₂.2.2)
          rw [add_smul, smul_add]; abel
        map_smul' := fun c m => by
          refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
          change (c * m.1) • r1' + b • (c • m.2.2) = c • (m.1 • r1' + b • m.2.2)
          rw [smul_add, mul_smul]
          congr 1
          rw [← algebraMap_smul (KronA k) b, ← algebraMap_smul (KronA k) b,
            ← mul_smul, ← mul_smul, Algebra.commutes] }
    refine ⟨g, by apply LinearMap.ext; intro m; rfl, ?_⟩
    apply LinearMap.ext; intro m
    refine Prod.ext (hf1 m).symm (Prod.ext (hf2 m).symm ?_)
    have hm : m = m.1 • ((1, 0, 0) : KronM k) + (0, m.2.1, 0) + (0, 0, m.2.2) := by
      refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    have hfm : (f m).2.2 = m.1 • r1 + (f (0, 0, m.2.2)).2.2 := by
      conv_lhs => rw [hm, map_add, map_add, map_smul]
      simp [r1, hDR f m.2.1]
    rw [hfm, hab m.2.2, ha0]
    change (xR (0, 0, m.1 • r1' + b • m.2.2)).2.2 = _
    have hx_lin : xR (0, 0, m.1 • r1' + b • m.2.2) =
        m.1 • xR (0, 0, r1') + b • xR (0, 0, m.2.2) := by
      have h1 : ((0, 0, m.1 • r1' + b • m.2.2) : KronM k) =
          m.1 • ((0, 0, r1') : KronM k) + b • ((0, 0, m.2.2) : KronM k) := by
        refine Prod.ext (by simp) (Prod.ext (by simp) rfl)
      rw [h1, map_add, map_smul, ← algebraMap_smul (KronA k) b, map_smul, algebraMap_smul]
    rw [hx_lin]
    have hxr1 : (xR (0, 0, r1')).2.2 = r1 := by
      apply kronR_ext <;> ext i <;> fin_cases i
      · rfl
      · exact hr1_u1.symm
      · rfl
      · exact hr1_v1.symm
    change m.1 • (xR (0, 0, r1')).2.2 + b • (xR (0, 0, m.2.2)).2.2 = _
    rw [hxr1]
    congr 1
    apply kronR_ext <;> ext i <;> fin_cases i
    · change b * m.2.2.u 1 = 0 * m.2.2.u 0 + b * m.2.2.u 1; ring
    · change b * 0 = 0 * m.2.2.u 1; ring
    · change b * m.2.2.v 1 = 0 * m.2.2.v 0 + b * m.2.2.v 1; ring
    · change b * 0 = 0 * m.2.2.v 1; ring
  have hproj_even : ∀ (P : Type) [AddCommGroup P] [Module B P] [Module.Finite B P]
      [Module.Projective B P],
      letI : Module k P := Module.compHom P (algebraMap k B)
      Even (Module.finrank k (idemSubmodule k eR P)) := by
    classical
    intro P _ _ _ _
    letI : Module k P := Module.compHom P (algebraMap k B)
    haveI : IsScalarTower k B P := ⟨fun c b p => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    haveI : Module.Finite k P := Module.Finite.trans B P
    haveI : Module.Finite k (idemSubmodule k eR P) :=
      Module.Finite.of_injective (idemSubmodule k eR P).subtype Subtype.val_injective
    -- Retract of a free module (P →₀ B)
    let freeToP : (P →₀ B) →ₗ[B] P :=
      { toFun := fun x => x.sum fun p b => b • p
        map_add' := fun x y => Finsupp.sum_add_index' (fun _ => zero_smul B _) (fun _ _ _ => add_smul _ _ _)
        map_smul' := fun r x => by
          change (r • x).sum (fun p b => b • p) = r • x.sum (fun p b => b • p)
          rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
          rw [Finset.sum_subset (Finsupp.support_smul (b := r) (g := x))]
          · refine Finset.sum_congr rfl fun p _ => mul_smul r (x p) p
          · intro p _ hp
            have h0 : (r • x) p = 0 := Finsupp.notMem_support_iff.mp hp
            rw [h0, zero_smul] }
    have hsurj : Function.Surjective freeToP := fun p =>
      ⟨Finsupp.single p 1, by simp [freeToP, Finsupp.sum_single_index]⟩
    obtain ⟨sect, hsect⟩ := Module.projective_lifting_property freeToP LinearMap.id hsurj
    -- Define k-linear endomorphism T = xR • - on idemSubmodule k eR P
    let T : idemSubmodule k eR P →ₗ[k] idemSubmodule k eR P :=
      { toFun := fun v => ⟨xR • v.1, by change eR • (xR • v.1) = xR • v.1; rw [← mul_smul, heR_xR]⟩
        map_add' := fun v₁ v₂ => by ext; exact smul_add xR v₁.1 v₂.1
        map_smul' := fun c v => by
          ext
          change xR • (algebraMap k B c • v.1) = algebraMap k B c • (xR • v.1)
          rw [← mul_smul, ← Algebra.commutes, mul_smul] }
    have hkerT : LinearMap.ker T = LinearMap.range T := by
      apply le_antisymm
      · intro v hv
        have hxRv : xR • v.1 = 0 := congrArg Subtype.val hv
        let y : P →₀ B := eR • sect v.1
        have hy_eR : ∀ p : P, eR * y p = y p := fun p => by
          change eR * (eR * sect v.1 p) = eR * sect v.1 p
          rw [← mul_assoc, heR_idem]
        have hy_xR : ∀ p : P, xR * y p = 0 := fun p => by
          have h1 : xR • sect v.1 = 0 := by
            rw [← map_smul, hxRv, map_zero]
          have h2 : (xR • sect v.1) p = 0 := congrArg (fun z : P →₀ B => z p) h1
          change xR * (eR * sect v.1 p) = 0
          rw [← mul_assoc, hxR_eR]
          exact h2
        have hlift : ∀ p : P, ∃ g : B, eR * g = g ∧ xR * g = y p :=
          fun p => hker_eq_im (y p) (hy_eR p) (hy_xR p)
        choose g hg_e hg_x using hlift
        let w : P →₀ B := Finsupp.onFinset y.support (fun p => if p ∈ y.support then g p else 0)
          (fun p hp => by by_contra h; simp [h] at hp)
        have hxw : xR • w = y := by
          apply Finsupp.ext; intro p
          change xR * w p = y p
          by_cases hp : p ∈ y.support
          · simp only [w, Finsupp.onFinset_apply, hp, ite_true]
            exact hg_x p
          · simp only [w, Finsupp.onFinset_apply, hp, ite_false, mul_zero]
            exact (Finsupp.notMem_support_iff.mp hp).symm
        let u : idemSubmodule k eR P :=
          ⟨eR • freeToP w, by change eR • (eR • freeToP w) = eR • freeToP w; rw [← mul_smul, heR_idem]⟩
        refine ⟨u, ?_⟩
        apply Subtype.ext
        change xR • (eR • freeToP w) = v.1
        rw [← mul_smul, hxR_eR, ← map_smul, hxw]
        change freeToP (eR • sect v.1) = v.1
        rw [map_smul]
        have hfv : freeToP (sect v.1) = v.1 := congrArg (fun φ : P →ₗ[B] P => φ v.1) hsect
        rw [hfv]
        exact v.2
      · rintro _ ⟨v, rfl⟩
        apply Subtype.ext
        change xR • (xR • v.1) = 0
        rw [← mul_smul, hxR_sq, zero_smul]
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hkerT] at hrn
    refine ⟨Module.finrank k (LinearMap.range T), ?_⟩
    omega
  -- Ring homomorphism χ : B →+* k picking the diagonal scalar of End_A(R)
  let χfun : B → k := fun f => (f (0, 0, ⟨![1, 0], 0⟩)).2.2.u 0
  have hχ_spec : ∀ f : B, ∃ b : k, ∀ r : KronR k,
      (f (0, 0, r)).2.2 = ⟨![χfun f * r.u 0 + b * r.u 1, χfun f * r.u 1],
        ![χfun f * r.v 0 + b * r.v 1, χfun f * r.v 1]⟩ := by
    intro f
    obtain ⟨a, b, hab⟩ := hRR f
    have ha : χfun f = a := by
      dsimp only [χfun]
      rw [hab ⟨![1, 0], 0⟩]
      simp
    rw [ha]
    exact ⟨b, hab⟩
  let χ : B →+* k :=
    { toFun := χfun
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun f g => rfl
      map_mul' := fun f g => by
        dsimp only [χfun]
        obtain ⟨bf, hbf⟩ := hχ_spec f
        obtain ⟨bg, hbg⟩ := hχ_spec g
        let u0 : KronR k := ⟨![1, 0], 0⟩
        have hgu0 : g (0, 0, u0) = (0, (g (0, 0, u0)).2.1, (g (0, 0, u0)).2.2) :=
          Prod.ext (hRA g u0) rfl
        have hdecomp : g (0, 0, u0) =
            ((0, (g (0, 0, u0)).2.1, 0) : KronM k) + (0, 0, (g (0, 0, u0)).2.2) := by
          rw [hgu0]; refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
        change (f (g (0, 0, u0))).2.2.u 0 = _
        rw [hdecomp, map_add]
        change (f (0, (g (0, 0, u0)).2.1, 0)).2.2.u 0 + (f (0, 0, (g (0, 0, u0)).2.2)).2.2.u 0 = _
        rw [hDR f _, hbf _, hbg u0]
        simp [χfun, u0] }
  let SR : Type := ULift.{0} k
  letI : AddCommGroup SR := inferInstanceAs (AddCommGroup (ULift k))
  letI : Module B SR :=
    { smul := fun b s => ⟨χ b * s.down⟩
      one_smul := fun s => congrArg ULift.up (by simp [map_one])
      mul_smul := fun b₁ b₂ s => congrArg ULift.up (by
        change χ (b₁ * b₂) * s.down = χ b₁ * (χ b₂ * s.down)
        rw [map_mul, mul_assoc])
      smul_zero := fun b => congrArg ULift.up (mul_zero (χ b))
      smul_add := fun b s₁ s₂ => congrArg ULift.up (mul_add (χ b) s₁.down s₂.down)
      add_smul := fun b₁ b₂ s => congrArg ULift.up (by
        change χ (b₁ + b₂) * s.down = χ b₁ * s.down + χ b₂ * s.down
        rw [map_add, add_mul])
      zero_smul := fun s => congrArg ULift.up (by rw [map_zero, zero_mul]) }
  have hχ_alg : ∀ c : k, χ (algebraMap k B c) = c := fun c => by
    change (c • (⟨![1, 0], 0⟩ : KronR k)).u 0 = c
    simp
  have hSR_fin : Module.Finite B SR := by
    refine ⟨⟨{⟨1⟩}, ?_⟩⟩
    rw [eq_top_iff]
    intro s _
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨algebraMap k B s.down, congrArg ULift.up ?_⟩
    change χ (algebraMap k B s.down) * 1 = s.down
    rw [hχ_alg, mul_one]
  intro ⟨n, hn⟩
  have hEven := pdim_invariant_finrank_even (k := k) (B := B) eR heR_idem hproj_even n SR (hn (ModuleCat.of B SR))
  letI : Module k SR := Module.compHom SR (algebraMap k B)
  have hχ_eR : χ eR = 1 := rfl
  have hequiv : idemSubmodule k eR SR ≃ₗ[k] k :=
    { toFun := fun s => s.1.down
      invFun := fun c => ⟨⟨c⟩, congrArg ULift.up (by change χ eR * c = c; rw [hχ_eR, one_mul])⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c s => by
        change χ (algebraMap k B c) * s.1.down = c * s.1.down
        rw [hχ_alg] }
  have hfr : Module.finrank k (idemSubmodule k eR SR) = 1 := by
    rw [hequiv.finrank_eq, Module.finrank_self]
  rw [hfr] at hEven
  exact Nat.not_even_one hEven

end Result1Kronecker

/-! ### Section 3: Result 2a (Q2 Negative — Bound Quiver Algebra A_6 with M = A_6 ⊕ D(A_6)) -/

section Result2aA6

inductive Q6V : Type
  | v0
  | v1
  | v2
  deriving DecidableEq

instance : Fintype Q6V where
  elems := {.v0, .v1, .v2}
  complete := fun v => by cases v <;> simp

inductive Q6Hom : Q6V → Q6V → Type
  | a : Q6Hom .v0 .v1
  | b : Q6Hom .v1 .v2
  | c : Q6Hom .v0 .v2
  deriving DecidableEq

instance : Quiver.{0} Q6V where
  Hom := Q6Hom

instance (u v : Q6V) : Fintype (u ⟶ v) := by
  change Fintype (Q6Hom u v)
  cases u <;> cases v
  · exact ⟨∅, fun e => nomatch e⟩
  · exact ⟨{Q6Hom.a}, fun e => by cases e; simp⟩
  · exact ⟨{Q6Hom.c}, fun e => by cases e; simp⟩
  · exact ⟨∅, fun e => nomatch e⟩
  · exact ⟨∅, fun e => nomatch e⟩
  · exact ⟨{Q6Hom.b}, fun e => by cases e; simp⟩
  · exact ⟨∅, fun e => nomatch e⟩
  · exact ⟨∅, fun e => nomatch e⟩
  · exact ⟨∅, fun e => nomatch e⟩

lemma q6_isAcyclic : IsAcyclicQuiver Q6V := by
  intro u p
  cases p with
  | nil => rfl
  | cons q e =>
    change Q6Hom _ _ at e
    cases e with
    | a =>
      cases q with
      | cons _ e' => change Q6Hom _ _ at e'; cases e'
    | b =>
      cases q with
      | cons q' e' =>
        change Q6Hom _ _ at e'
        cases e' with
        | a =>
          cases q' with
          | cons _ e'' => change Q6Hom _ _ at e''; cases e''
    | c =>
      cases q with
      | cons _ e' => change Q6Hom _ _ at e'; cases e'

abbrev q6P_e0 : QuiverPath Q6V := ⟨.v0, .v0, Quiver.Path.nil⟩
abbrev q6P_e1 : QuiverPath Q6V := ⟨.v1, .v1, Quiver.Path.nil⟩
abbrev q6P_e2 : QuiverPath Q6V := ⟨.v2, .v2, Quiver.Path.nil⟩
abbrev q6P_a  : QuiverPath Q6V := ⟨.v0, .v1, Quiver.Path.nil.cons Q6Hom.a⟩
abbrev q6P_b  : QuiverPath Q6V := ⟨.v1, .v2, Quiver.Path.nil.cons Q6Hom.b⟩
abbrev q6P_c  : QuiverPath Q6V := ⟨.v0, .v2, Quiver.Path.nil.cons Q6Hom.c⟩
abbrev q6P_ba : QuiverPath Q6V := ⟨.v0, .v2, (Quiver.Path.nil.cons Q6Hom.a).cons Q6Hom.b⟩

def q6PathIdx : QuiverPath Q6V → Fin 7
  | ⟨.v0, .v0, Quiver.Path.nil⟩ => 0
  | ⟨.v1, .v1, Quiver.Path.nil⟩ => 1
  | ⟨.v2, .v2, Quiver.Path.nil⟩ => 2
  | ⟨.v0, .v1, Quiver.Path.cons Quiver.Path.nil Q6Hom.a⟩ => 3
  | ⟨.v1, .v2, Quiver.Path.cons Quiver.Path.nil Q6Hom.b⟩ => 4
  | ⟨.v0, .v2, Quiver.Path.cons Quiver.Path.nil Q6Hom.c⟩ => 5
  | _ => 6

lemma q6Path_cases (p : QuiverPath Q6V) :
    p = q6P_e0 ∨ p = q6P_e1 ∨ p = q6P_e2 ∨ p = q6P_a ∨ p = q6P_b ∨ p = q6P_c ∨ p = q6P_ba := by
  rcases p with ⟨u, v, p⟩
  cases p with
  | nil =>
    cases u
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | cons q e =>
    change Q6Hom _ _ at e
    cases e with
    | a =>
      cases q with
      | nil => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | cons _ e' => change Q6Hom _ _ at e'; cases e'
    | b =>
      cases q with
      | nil => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | cons q' e' =>
        change Q6Hom _ _ at e'
        cases e' with
        | a =>
          cases q' with
          | nil => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          | cons _ e'' => change Q6Hom _ _ at e''; cases e''
    | c =>
      cases q with
      | nil => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | cons _ e' => change Q6Hom _ _ at e'; cases e'

lemma q6Path_ne_of_idx {p q : QuiverPath Q6V} (h : q6PathIdx p ≠ q6PathIdx q) : p ≠ q :=
  fun hpq => h (congrArg q6PathIdx hpq)

lemma q6Alg_eq_lincomb {k : Type} [Field k] (x : PathAlgebra k Q6V) :
    x = x.toFinsupp q6P_e0 • pathBasis k q6P_e0 +
        x.toFinsupp q6P_e1 • pathBasis k q6P_e1 +
        x.toFinsupp q6P_e2 • pathBasis k q6P_e2 +
        x.toFinsupp q6P_a  • pathBasis k q6P_a +
        x.toFinsupp q6P_b  • pathBasis k q6P_b +
        x.toFinsupp q6P_c  • pathBasis k q6P_c +
        x.toFinsupp q6P_ba • pathBasis k q6P_ba := by
  classical
  apply pathAlgebra_ext; ext p
  rcases q6Path_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Finsupp.single_apply, q6Path_ne_of_idx]

lemma q6_mul_ba_left {k : Type} [Field k] (x : PathAlgebra k Q6V) :
    x * pathBasis k q6P_ba = x.toFinsupp q6P_e2 • pathBasis k q6P_ba := by
  conv_lhs => rw [q6Alg_eq_lincomb x]
  simp only [add_mul, smul_mul_assoc, pathBasis_mul, pathMul]
  simp

lemma q6_mul_ba_right {k : Type} [Field k] (y : PathAlgebra k Q6V) :
    pathBasis k q6P_ba * y = y.toFinsupp q6P_e0 • pathBasis k q6P_ba := by
  conv_lhs => rw [q6Alg_eq_lincomb y]
  simp only [mul_add, mul_smul_comm, pathBasis_mul, pathMul]
  simp

/-- The admissible two-sided ideal `I_6 = (b * a)` of `k Q_6`. -/
noncomputable def I6 (k : Type) [Field k] : TwoSidedIdeal (PathAlgebra k Q6V) :=
  TwoSidedIdeal.mk'
    {x : PathAlgebra k Q6V | ∀ p : QuiverPath Q6V, p ≠ q6P_ba → x.toFinsupp p = 0}
    (fun _ _ => rfl)
    (fun {x y} hx hy p hp => by simp [hx p hp, hy p hp])
    (fun {x} hx p hp => by simp [hx p hp])
    (fun {x y} hy => by
      have hy_eq : y = y.toFinsupp q6P_ba • pathBasis k q6P_ba := by
        rw [q6Alg_eq_lincomb y]
        rw [hy q6P_e0 (q6Path_ne_of_idx (by decide)),
            hy q6P_e1 (q6Path_ne_of_idx (by decide)),
            hy q6P_e2 (q6Path_ne_of_idx (by decide)),
            hy q6P_a  (q6Path_ne_of_idx (by decide)),
            hy q6P_b  (q6Path_ne_of_idx (by decide)),
            hy q6P_c  (q6Path_ne_of_idx (by decide))]
        simp
      rw [hy_eq, mul_smul_comm, q6_mul_ba_left, smul_smul]
      intro p hp
      rw [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply, Finsupp.single_eq_of_ne hp,
        smul_zero])
    (fun {x y} hx => by
      have hx_eq : x = x.toFinsupp q6P_ba • pathBasis k q6P_ba := by
        rw [q6Alg_eq_lincomb x]
        rw [hx q6P_e0 (q6Path_ne_of_idx (by decide)),
            hx q6P_e1 (q6Path_ne_of_idx (by decide)),
            hx q6P_e2 (q6Path_ne_of_idx (by decide)),
            hx q6P_a  (q6Path_ne_of_idx (by decide)),
            hx q6P_b  (q6Path_ne_of_idx (by decide)),
            hx q6P_c  (q6Path_ne_of_idx (by decide))]
        simp
      rw [hx_eq, smul_mul_assoc, q6_mul_ba_right, smul_smul]
      intro p hp
      rw [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply, Finsupp.single_eq_of_ne hp,
        smul_zero])

lemma I6_isAdmissible (k : Type) [Field k] : IsAdmissibleIdeal (I6 k) := by
  intro x hx p hp
  have hmem : ∀ q : QuiverPath Q6V, q ≠ q6P_ba → x.toFinsupp q = 0 := by
    simpa [I6] using hx
  have hpba : p = q6P_ba := by
    by_contra hne
    exact hp (hmem p hne)
  rw [hpba]
  decide

abbrev A6 (k : Type) [Field k] := (I6 k).ringCon.Quotient
abbrev M6 (k : Type) [Field k] := A6 k × DualMod k (A6 k)

section A6Coords

variable {k : Type} [Field k]

noncomputable def a6Mk (x : PathAlgebra k Q6V) : A6 k := (I6 k).ringCon.mk' x

noncomputable def a6CoordFun (p : QuiverPath Q6V) (hp : p ≠ q6P_ba) : A6 k → k :=
  Quotient.lift (fun x : PathAlgebra k Q6V => x.toFinsupp p) fun x y hxy => by
    have hdiff : ∀ q : QuiverPath Q6V, q ≠ q6P_ba → (x - y).toFinsupp q = 0 := hxy
    have h0 := hdiff p hp
    simp only [toFinsupp_sub, Finsupp.sub_apply, sub_eq_zero] at h0
    exact h0

noncomputable def a6CoordLin (p : QuiverPath Q6V) (hp : p ≠ q6P_ba) : A6 k →ₗ[k] k where
  toFun := a6CoordFun p hp
  map_add' := fun x y => by
    induction x using Quotient.inductionOn' with | h x =>
    induction y using Quotient.inductionOn' with | h y =>
    rfl
  map_smul' := fun c x => by
    induction x using Quotient.inductionOn' with | h x =>
    rfl

noncomputable def a6c0 : A6 k →ₗ[k] k := a6CoordLin q6P_e0 (q6Path_ne_of_idx (by decide))
noncomputable def a6c1 : A6 k →ₗ[k] k := a6CoordLin q6P_e1 (q6Path_ne_of_idx (by decide))
noncomputable def a6c2 : A6 k →ₗ[k] k := a6CoordLin q6P_e2 (q6Path_ne_of_idx (by decide))
noncomputable def a6ca : A6 k →ₗ[k] k := a6CoordLin q6P_a  (q6Path_ne_of_idx (by decide))
noncomputable def a6cb : A6 k →ₗ[k] k := a6CoordLin q6P_b  (q6Path_ne_of_idx (by decide))
noncomputable def a6cc : A6 k →ₗ[k] k := a6CoordLin q6P_c  (q6Path_ne_of_idx (by decide))

noncomputable def a6e0 : A6 k := a6Mk (pathBasis k q6P_e0)
noncomputable def a6e1 : A6 k := a6Mk (pathBasis k q6P_e1)
noncomputable def a6e2 : A6 k := a6Mk (pathBasis k q6P_e2)
noncomputable def a6a  : A6 k := a6Mk (pathBasis k q6P_a)
noncomputable def a6b  : A6 k := a6Mk (pathBasis k q6P_b)
noncomputable def a6c  : A6 k := a6Mk (pathBasis k q6P_c)

lemma q6Path_eq_iff (p q : QuiverPath Q6V) : p = q ↔ q6PathIdx p = q6PathIdx q := by
  constructor
  · intro h; rw [h]
  · intro h
    rcases q6Path_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases q6Path_cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; revert h; decide)

@[simp] lemma a6CoordLin_a6Mk (p : QuiverPath Q6V) (hp : p ≠ q6P_ba) (x : PathAlgebra k Q6V) :
    a6CoordLin p hp (a6Mk x) = x.toFinsupp p := rfl

lemma a6_basis_coords :
    (a6c0 (a6e0 : A6 k) = 1 ∧ a6c1 (a6e0 : A6 k) = 0 ∧ a6c2 (a6e0 : A6 k) = 0 ∧
     a6ca (a6e0 : A6 k) = 0 ∧ a6cb (a6e0 : A6 k) = 0 ∧ a6cc (a6e0 : A6 k) = 0) ∧
    (a6c0 (a6e1 : A6 k) = 0 ∧ a6c1 (a6e1 : A6 k) = 1 ∧ a6c2 (a6e1 : A6 k) = 0 ∧
     a6ca (a6e1 : A6 k) = 0 ∧ a6cb (a6e1 : A6 k) = 0 ∧ a6cc (a6e1 : A6 k) = 0) ∧
    (a6c0 (a6e2 : A6 k) = 0 ∧ a6c1 (a6e2 : A6 k) = 0 ∧ a6c2 (a6e2 : A6 k) = 1 ∧
     a6ca (a6e2 : A6 k) = 0 ∧ a6cb (a6e2 : A6 k) = 0 ∧ a6cc (a6e2 : A6 k) = 0) ∧
    (a6c0 (a6a : A6 k) = 0 ∧ a6c1 (a6a : A6 k) = 0 ∧ a6c2 (a6a : A6 k) = 0 ∧
     a6ca (a6a : A6 k) = 1 ∧ a6cb (a6a : A6 k) = 0 ∧ a6cc (a6a : A6 k) = 0) ∧
    (a6c0 (a6b : A6 k) = 0 ∧ a6c1 (a6b : A6 k) = 0 ∧ a6c2 (a6b : A6 k) = 0 ∧
     a6ca (a6b : A6 k) = 0 ∧ a6cb (a6b : A6 k) = 1 ∧ a6cc (a6b : A6 k) = 0) ∧
    (a6c0 (a6c : A6 k) = 0 ∧ a6c1 (a6c : A6 k) = 0 ∧ a6c2 (a6c : A6 k) = 0 ∧
     a6ca (a6c : A6 k) = 0 ∧ a6cb (a6c : A6 k) = 0 ∧ a6cc (a6c : A6 k) = 1) := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  · simp only [a6c0, a6c1, a6c2, a6ca, a6cb, a6cc, a6e0, a6e1, a6e2, a6a, a6b, a6c,
      a6CoordLin_a6Mk, toFinsupp_pathBasis, Finsupp.single_apply, q6Path_eq_iff, q6PathIdx]
    simp

lemma a6_ext {x y : A6 k} (h0 : a6c0 x = a6c0 y) (h1 : a6c1 x = a6c1 y) (h2 : a6c2 x = a6c2 y)
    (ha : a6ca x = a6ca y) (hb : a6cb x = a6cb y) (hc : a6cc x = a6cc y) : x = y := by
  induction x using Quotient.inductionOn' with | h x =>
  induction y using Quotient.inductionOn' with | h y =>
  apply Quotient.sound'
  intro p hp
  simp only [toFinsupp_sub, Finsupp.sub_apply, sub_eq_zero]
  rcases q6Path_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact ha
  · exact hb
  · exact hc
  · exact absurd rfl hp

lemma a6_eq_lincomb (x : A6 k) :
    x = a6c0 x • a6e0 + a6c1 x • a6e1 + a6c2 x • a6e2 +
        a6ca x • a6a + a6cb x • a6b + a6cc x • a6c := by
  have hbc := a6_basis_coords (k := k)
  apply a6_ext <;> simp [hbc]

lemma a6_mul_coords (x y : A6 k) :
    a6c0 (x * y) = a6c0 x * a6c0 y ∧
    a6c1 (x * y) = a6c1 x * a6c1 y ∧
    a6c2 (x * y) = a6c2 x * a6c2 y ∧
    a6ca (x * y) = a6c1 x * a6ca y + a6ca x * a6c0 y ∧
    a6cb (x * y) = a6c2 x * a6cb y + a6cb x * a6c1 y ∧
    a6cc (x * y) = a6c2 x * a6cc y + a6cc x * a6c0 y := by
  classical
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  have hmk : ∀ z : PathAlgebra k Q6V, Quotient.mk (I6 k).ringCon.toSetoid z = a6Mk z := fun _ => rfl
  rw [hmk x, hmk y]
  have hmul_mk : a6Mk x * a6Mk y = a6Mk (x * y) := rfl
  rw [hmul_mk]
  have hxy : x * y =
      (x.toFinsupp q6P_e0 * y.toFinsupp q6P_e0) • pathBasis k q6P_e0 +
      (x.toFinsupp q6P_e1 * y.toFinsupp q6P_e1) • pathBasis k q6P_e1 +
      (x.toFinsupp q6P_e2 * y.toFinsupp q6P_e2) • pathBasis k q6P_e2 +
      (x.toFinsupp q6P_e1 * y.toFinsupp q6P_a + x.toFinsupp q6P_a * y.toFinsupp q6P_e0) • pathBasis k q6P_a +
      (x.toFinsupp q6P_e2 * y.toFinsupp q6P_b + x.toFinsupp q6P_b * y.toFinsupp q6P_e1) • pathBasis k q6P_b +
      (x.toFinsupp q6P_e2 * y.toFinsupp q6P_c + x.toFinsupp q6P_c * y.toFinsupp q6P_e0) • pathBasis k q6P_c +
      (x.toFinsupp q6P_e2 * y.toFinsupp q6P_ba + x.toFinsupp q6P_b * y.toFinsupp q6P_a +
       x.toFinsupp q6P_ba * y.toFinsupp q6P_e0) • pathBasis k q6P_ba := by
    conv_lhs => rw [q6Alg_eq_lincomb x, q6Alg_eq_lincomb y]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, pathBasis_mul, pathMul]
    simp only [q6P_e0, q6P_e1, q6P_e2, q6P_a, q6P_b, q6P_c, q6P_ba]
    simp only [reduceCtorEq, ↓reduceDIte, ↓reduceIte, Quiver.Path.nil_comp, Quiver.Path.comp_nil,
      Quiver.Path.comp_cons, Quiver.Hom.toPath, smul_zero, add_zero, zero_add]
    module
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [a6c0, a6c1, a6c2, a6ca, a6cb, a6cc, a6CoordLin_a6Mk]
    rw [hxy]
    simp only [toFinsupp_add, toFinsupp_smul, toFinsupp_pathBasis,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, q6Path_eq_iff, q6PathIdx]
    simp

lemma a6_one_coords :
    a6c0 (1 : A6 k) = 1 ∧ a6c1 (1 : A6 k) = 1 ∧ a6c2 (1 : A6 k) = 1 ∧
    a6ca (1 : A6 k) = 0 ∧ a6cb (1 : A6 k) = 0 ∧ a6cc (1 : A6 k) = 0 := by
  classical
  have h1 : (1 : PathAlgebra k Q6V).toFinsupp =
      Finsupp.single q6P_e0 (1 : k) + Finsupp.single q6P_e1 (1 : k) +
      Finsupp.single q6P_e2 (1 : k) := by
    change ∑ v : Q6V, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : QuiverPath Q6V) (1 : k) = _
    have huniv : (Finset.univ : Finset Q6V) = {.v0, .v1, .v2} := rfl
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · change (1 : PathAlgebra k Q6V).toFinsupp _ = _
    rw [h1]
    simp only [Finsupp.add_apply, Finsupp.single_apply, q6Path_eq_iff, q6PathIdx]
    simp

lemma a6_finite_k : Module.Finite k (A6 k) := by
  have hbc := a6_basis_coords (k := k)
  let e : A6 k ≃ₗ[k] (Fin 6 → k) :=
    { toFun := fun x => ![a6c0 x, a6c1 x, a6c2 x, a6ca x, a6cb x, a6cc x]
      invFun := fun v => v 0 • a6e0 + v 1 • a6e1 + v 2 • a6e2 +
        v 3 • a6a + v 4 • a6b + v 5 • a6c
      left_inv := fun x => (a6_eq_lincomb x).symm
      right_inv := fun v => by
        ext i; fin_cases i <;> simp [hbc]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  exact Module.Finite.equiv e.symm

-- Dual basis vectors of DualMod k (A6 k)
noncomputable def a6d0 : DualMod k (A6 k) := ⟨a6c0⟩
noncomputable def a6d1 : DualMod k (A6 k) := ⟨a6c1⟩
noncomputable def a6d2 : DualMod k (A6 k) := ⟨a6c2⟩
noncomputable def a6da : DualMod k (A6 k) := ⟨a6ca⟩
noncomputable def a6db : DualMod k (A6 k) := ⟨a6cb⟩
noncomputable def a6dc : DualMod k (A6 k) := ⟨a6cc⟩

lemma a6_dual_eq_lincomb (φ : DualMod k (A6 k)) :
    φ = φ.toLinearMap a6e0 • a6d0 + φ.toLinearMap a6e1 • a6d1 +
        φ.toLinearMap a6e2 • a6d2 + φ.toLinearMap a6a • a6da +
        φ.toLinearMap a6b • a6db + φ.toLinearMap a6c • a6dc := by
  apply dualMod_ext; apply LinearMap.ext; intro x
  conv_lhs => rw [a6_eq_lincomb x]
  simp only [map_add, map_smul, dualMod_add_apply, dualMod_ksmul_apply, smul_eq_mul,
    a6d0, a6d1, a6d2, a6da, a6db, a6dc]
  ring

end A6Coords

/-- Nakayama classification of finitely generated projective modules over a finite-dimensional
basic algebra with nilpotent radical and orthogonal primitive idempotents. -/
lemma fg_projective_decomp_of_nilpotent_rad {k B : Type} [Field k] [Ring B] [Algebra k B]
    [Module.Finite k B] {m : ℕ} (e : Fin m → B)
    (he_orth : ∀ i j : Fin m, e i * e j = if i = j then e i else 0)
    (he_sum : ∑ i : Fin m, e i = 1)
    (χ : Fin m → (B →+* k))
    (hχ_diag : ∀ (i : Fin m) (b : B), e i * b * e i = algebraMap k B (χ i b) * e i)
    (hχ_idem : ∀ i j : Fin m, χ i (e j) = if i = j then 1 else 0)
    (hχ_alg : ∀ (i : Fin m) (c : k), χ i (algebraMap k B c) = c)
    (L : ℕ)
    (hnilp : ∀ (xs : List B), xs.length = L → (∀ x ∈ xs, ∀ i : Fin m, χ i x = 0) → xs.prod = 0)
    (Q : Type) [AddCommGroup Q] [Module B Q] [Module.Finite B Q] [Module.Projective B Q] :
    ∃ (mult : Fin m → ℕ),
      Nonempty (Q ≃ₗ[B] (∀ j : Fin m, Fin (mult j) → leftIdemProj (e j))) := by
  classical
  let radPred : B → Prop := fun b => ∀ i : Fin m, χ i b = 0
  have hrad_add : ∀ {x y}, radPred x → radPred y → radPred (x + y) := fun hx hy i => by
    rw [map_add, hx i, hy i, add_zero]
  have hrad_mul_l : ∀ b {r}, radPred r → radPred (b * r) := fun b {_} hr i => by
    rw [map_mul, hr i, mul_zero]
  have hrad_mul_r : ∀ {r} b, radPred r → radPred (r * b) := fun {_} b hr i => by
    rw [map_mul, hr i, zero_mul]
  -- Radical submodule of any B-module N
  let radOf : ∀ (N : Type) [AddCommGroup N] [Module B N], Submodule B N := fun N _ _ =>
    { carrier := {y : N | ∃ l : List (B × N), (∀ p ∈ l, radPred p.1) ∧ y = (l.map fun p => p.1 • p.2).sum}
      zero_mem' := ⟨[], by simp, rfl⟩
      add_mem' := fun {x y} ⟨l₁, hl₁, hx⟩ ⟨l₂, hl₂, hy⟩ =>
        ⟨l₁ ++ l₂, fun p hp => by rcases List.mem_append.mp hp with h | h; exact hl₁ p h; exact hl₂ p h,
         by rw [hx, hy, List.map_append, List.sum_append]⟩
      smul_mem' := fun b {x} ⟨l, hl, hx⟩ =>
        ⟨l.map fun p => (b * p.1, p.2),
         fun p hp => by
           rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
           exact hrad_mul_l b (hl q hq),
         by
           rw [hx]
           clear hx
           induction l with
           | nil => simp
           | cons a tl ih =>
             simp only [List.map_cons, List.sum_cons, smul_add, mul_smul]
             rw [ih (fun p hp => hl p (List.mem_cons_of_mem a hp))]⟩ }
  -- Nakayama lemma: if radOf N = ⊤ then Subsingleton N
  have hnakayama : ∀ (N : Type) [AddCommGroup N] [Module B N],
      radOf N = ⊤ → Subsingleton N := by
    intro N _ _ htop
    have hstep : ∀ (t : ℕ), t ≤ L → ∀ (xs : List B), xs.length = L - t →
        (∀ x ∈ xs, radPred x) → ∀ y : N, xs.prod • y = 0 := by
      intro t
      induction t with
      | zero =>
        intro _ xs hlen hxs y
        rw [Nat.sub_zero] at hlen
        rw [hnilp xs hlen hxs, zero_smul]
      | succ t ih =>
        intro ht xs hlen hxs y
        have hy : y ∈ radOf N := htop.symm ▸ Submodule.mem_top
        rcases hy with ⟨l, hl, rfl⟩
        clear htop
        induction l with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.map_cons, List.sum_cons, smul_add]
          have h1 : xs.prod • (a.1 • a.2) = 0 := by
            rw [← mul_smul]
            have hprod : xs.prod * a.1 = (xs ++ [a.1]).prod := by simp
            rw [hprod]
            apply ih (by omega) (xs ++ [a.1]) (by simp; omega)
            intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact hxs x h
            · rw [List.mem_singleton.mp h]; exact hl a (List.mem_cons_self)
          rw [h1, zero_add]
          exact ihtl (fun p hp => hl p (List.mem_cons_of_mem a hp))
    refine ⟨fun x y => ?_⟩
    have h0 : ∀ z : N, z = 0 := fun z => by
      have := hstep L le_rfl [] (by simp) (by simp) z
      simpa using this
    rw [h0 x, h0 y]
  -- Now decompose Q / radOf Q by idempotents e j
  letI : Module k Q := Module.compHom Q (algebraMap k B)
  haveI : IsScalarTower k B Q := ⟨fun c b q => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  haveI : Module.Finite k Q := Module.Finite.trans B Q
  let Qbar := Q ⧸ radOf Q
  haveI : Module.Finite k Qbar :=
    Module.Finite.of_surjective ((radOf Q).mkQ.restrictScalars k)
      (fun q => Submodule.Quotient.mk_surjective (radOf Q) q)
  let Vj : Fin m → Submodule k Qbar := fun j =>
    { carrier := {q : Qbar | e j • q = q}
      add_mem' := fun {x y} hx hy => by change e j • (x + y) = x + y; rw [smul_add, hx, hy]
      zero_mem' := smul_zero (e j)
      smul_mem' := fun c x hx => by
        change e j • (c • x) = c • x
        rw [← algebraMap_smul B c x, ← mul_smul, ← Algebra.commutes, mul_smul, hx] }
  haveI : ∀ j : Fin m, Module.Finite k (Vj j) := fun j =>
    Module.Finite.of_injective (Vj j).subtype Subtype.val_injective
  let mult : Fin m → ℕ := fun j => Module.finrank k (Vj j)
  let BVj : ∀ j : Fin m, Module.Basis (Fin (mult j)) k (Vj j) := fun j =>
    Module.finBasis k (Vj j)
  -- Lift each basis element of Vj j to qLift j α ∈ e j • Q
  have hlift : ∀ (j : Fin m) (α : Fin (mult j)),
      ∃ q : Q, e j • q = q ∧ Submodule.Quotient.mk q = (BVj j α).1 := by
    intro j α
    obtain ⟨q0, hq0⟩ := Submodule.Quotient.mk_surjective (radOf Q) (BVj j α).1
    refine ⟨e j • q0, ?_, ?_⟩
    · rw [← mul_smul, he_orth j j]; simp
    · change e j • Submodule.Quotient.mk q0 = (BVj j α).1
      rw [hq0]
      exact (BVj j α).2
  choose qLift hqLift_e hqLift_mk using hlift
  let P := ∀ j : Fin m, Fin (mult j) → leftIdemProj (e j)
  let φ : P →ₗ[B] Q :=
    { toFun := fun v => ∑ j : Fin m, ∑ α : Fin (mult j), (v j α).1 • qLift j α
      map_add' := fun v₁ v₂ => by
        change (∑ j : Fin m, ∑ α : Fin (mult j), ((v₁ j α).1 + (v₂ j α).1) • qLift j α) =
          (∑ j : Fin m, ∑ α : Fin (mult j), (v₁ j α).1 • qLift j α) +
          (∑ j : Fin m, ∑ α : Fin (mult j), (v₂ j α).1 • qLift j α)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun b v => by
        change (∑ j : Fin m, ∑ α : Fin (mult j), (b * (v j α).1) • qLift j α) =
          b • ∑ j : Fin m, ∑ α : Fin (mult j), (v j α).1 • qLift j α
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun α _ => mul_smul b (v j α).1 (qLift j α) }
  -- Step 1: φ is surjective by Nakayama!
  have hφ_surj : Function.Surjective φ := by
    let C := Q ⧸ LinearMap.range φ
    have hCrad : radOf C = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range φ) z
      -- Decompose mk_rad(q) = ∑ j, e j • mk_rad(q) in Qbar
      let qbar : Qbar := (radOf Q).mkQ q
      have hdecomp : qbar = ∑ j : Fin m, (⟨e j • qbar, by
          change e j • (e j • qbar) = e j • qbar; rw [← mul_smul, he_orth j j]; simp⟩ : Vj j).1 := by
        calc qbar = (1 : B) • qbar := (one_smul B qbar).symm
          _ = (∑ j : Fin m, e j) • qbar := by rw [he_sum]
          _ = ∑ j : Fin m, e j • qbar := Finset.sum_smul
      let c : ∀ j : Fin m, Fin (mult j) → k := fun j =>
        (BVj j).repr ⟨e j • qbar, by
          change e j • (e j • qbar) = e j • qbar; rw [← mul_smul, he_orth j j]; simp⟩
      let v : P := fun j α =>
        ⟨algebraMap k B (c j α) * e j, by
          show (algebraMap k B (c j α) * e j) * e j = algebraMap k B (c j α) * e j
          rw [mul_assoc, he_orth j j]; simp⟩
      have hdiff_rad : q - φ v ∈ radOf Q := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (radOf Q).mkQ (q - φ v) = 0
        rw [map_sub, sub_eq_zero]
        change qbar = (radOf Q).mkQ (∑ j : Fin m, ∑ α : Fin (mult j),
          (algebraMap k B (c j α) * e j) • qLift j α)
        rw [hdecomp, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum]
        let w : Vj j := ⟨e j • qbar, by
          change e j • (e j • qbar) = e j • qbar; rw [← mul_smul, he_orth j j]; simp⟩
        have hw : w = ∑ α : Fin (mult j), c j α • BVj j α := ((BVj j).sum_repr w).symm
        have hwval : w.1 = ∑ α : Fin (mult j), (algebraMap k B (c j α)) • (BVj j α).1 := by
          have := congrArg Subtype.val hw
          rw [Submodule.coe_sum] at this
          rw [this]
          refine Finset.sum_congr rfl fun α _ => ?_
          change c j α • (BVj j α).1 = algebraMap k B (c j α) • (BVj j α).1
          exact (algebraMap_smul B (c j α) (BVj j α).1).symm
        rw [hwval]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [mul_smul, hqLift_e j α, (radOf Q).mkQ.map_smul]
        change algebraMap k B (c j α) • (BVj j α).1 =
          algebraMap k B (c j α) • Submodule.Quotient.mk (qLift j α)
        rw [hqLift_mk j α]
      rcases hdiff_rad with ⟨l, hl, hqdiff⟩
      have hmk : (LinearMap.range φ).mkQ q = (LinearMap.range φ).mkQ (q - φ v) := by
        rw [map_sub, show (LinearMap.range φ).mkQ (φ v) = 0 from
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩, sub_zero]
      change (LinearMap.range φ).mkQ q ∈ radOf C
      rw [hmk, hqdiff]
      refine ⟨l.map fun p => (p.1, (LinearMap.range φ).mkQ p.2),
        fun p hp => by rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩; exact hl r hr, ?_⟩
      clear hqdiff hmk
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, map_add, LinearMap.map_smul]
        rw [ih (fun p hp => hl p (List.mem_cons_of_mem a hp))]
    have hsubC : Subsingleton C := hnakayama C hCrad
    intro q
    have h0 : (Submodule.Quotient.mk q : C) = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  -- Step 2: Since Q is projective, φ splits: P ≃ Q × K
  obtain ⟨sect, hsect⟩ := Module.projective_lifting_property φ LinearMap.id hφ_surj
  let K := LinearMap.ker φ
  -- Step 3: Compare k-dimensions of P/rad P and Q/rad Q; get K/rad K = 0 => K = 0!
  haveI : Module.Finite k P := by
    haveI : ∀ j : Fin m, Module.Finite B (leftIdemProj (e j)) := fun j => by
      letI : IsNoetherianRing B := isNoetherianRing_of_finite_k (k := k)
      exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    haveI : Module.Finite B P := inferInstance
    exact Module.Finite.trans B P
  -- Any element b ∈ leftIdemProj (e j) satisfies b - χ j b • e j ∈ radOf (leftIdemProj (e j))!
  have hPbar_span : ∀ v : P,
      v - (fun j α => ⟨algebraMap k B (χ j (v j α).1) * e j, by
        show (algebraMap k B (χ j (v j α).1) * e j) * e j = algebraMap k B (χ j (v j α).1) * e j
        rw [mul_assoc, he_orth j j]; simp⟩) ∈ radOf P := by
    intro v
    let diff : P := v - fun j α => ⟨algebraMap k B (χ j (v j α).1) * e j, by
      show (algebraMap k B (χ j (v j α).1) * e j) * e j = algebraMap k B (χ j (v j α).1) * e j
      rw [mul_assoc, he_orth j j]; simp⟩
    have hdiff_rad : ∀ j α, radPred (diff j α).1 := fun j α i => by
      change χ i ((v j α).1 - algebraMap k B (χ j (v j α).1) * e j) = 0
      rw [map_sub, map_mul, hχ_alg, hχ_idem]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ite_false, mul_zero, sub_zero]
        have hve : (v j α).1 * e j = (v j α).1 := (v j α).2
        rw [← hve, map_mul, hχ_idem, if_neg hij, mul_zero]
    -- Write diff as sum over j, α of (diff j α).1 • unit_{j, α}
    let unitP : ∀ j : Fin m, Fin (mult j) → P := fun j α j' α' =>
      if hj : j' = j then
        if α' = hj ▸ α then ⟨e j', by show e j' * e j' = e j'; rw [he_orth j' j']; simp⟩ else 0
      else 0
    have hdiff_eq : diff = ∑ j : Fin m, ∑ α : Fin (mult j), (diff j α).1 • unitP j α := by
      ext j' α'
      have happ : ∀ (f : Fin m → P), (∑ j : Fin m, f j) j' α' = ∑ j : Fin m, f j j' α' := fun f => by
        rw [Finset.sum_apply, Finset.sum_apply]
      have happ2 : ∀ (j : Fin m) (g : Fin (mult j) → P),
          (∑ α : Fin (mult j), g α) j' α' = ∑ α : Fin (mult j), g α j' α' := fun j g => by
        rw [Finset.sum_apply, Finset.sum_apply]
      show (diff j' α').1 = ((∑ j : Fin m, ∑ α : Fin (mult j), (diff j α).1 • unitP j α) j' α').1
      rw [happ]
      simp only [happ2, AddSubmonoidClass.coe_finset_sum]
      rw [Finset.sum_eq_single j']
      · rw [Finset.sum_eq_single α']
        · change (diff j' α').1 = (diff j' α').1 * (unitP j' α' j' α').1
          simp only [unitP, dite_true, ite_true]
          exact (diff j' α').2.symm
        · intro α _ hα
          change ((diff j' α).1 * (unitP j' α j' α').1) = 0
          simp [unitP, Ne.symm hα]
        · intro h; exact absurd (Finset.mem_univ α') h
      · intro j _ hjj'
        refine Finset.sum_eq_zero fun α _ => ?_
        change ((diff j α).1 * (unitP j α j' α').1) = 0
        simp [unitP, Ne.symm hjj']
      · intro h; exact absurd (Finset.mem_univ j') h
    change diff ∈ radOf P
    rw [hdiff_eq]
    refine Submodule.sum_mem (radOf P) fun j _ => Submodule.sum_mem (radOf P) fun α _ => ?_
    exact ⟨[((diff j α).1, unitP j α)], fun p hp => by rw [List.mem_singleton.mp hp]; exact hdiff_rad j α,
      by simp⟩
  -- Hence P / radOf P has finrank k ≤ ∑ j, mult j = finrank k Qbar!
  let Pbar := P ⧸ radOf P
  haveI : Module.Finite k Pbar :=
    Module.Finite.of_surjective ((radOf P).mkQ.restrictScalars k)
      (fun p => Submodule.Quotient.mk_surjective (radOf P) p)
  -- Surjection (∀ j, Fin (mult j) → k) →ₗ[k] Pbar
  let toPbar : (∀ j : Fin m, Fin (mult j) → k) →ₗ[k] Pbar :=
    { toFun := fun c => (radOf P).mkQ fun j α =>
        ⟨algebraMap k B (c j α) * e j, by
          show (algebraMap k B (c j α) * e j) * e j = algebraMap k B (c j α) * e j
          rw [mul_assoc, he_orth j j]; simp⟩
      map_add' := fun c₁ c₂ => by
        rw [← map_add]; congr 1; ext j α
        change algebraMap k B (c₁ j α + c₂ j α) * e j =
          algebraMap k B (c₁ j α) * e j + algebraMap k B (c₂ j α) * e j
        rw [map_add, add_mul]
      map_smul' := fun s c => by
        change (radOf P).mkQ _ = s • (radOf P).mkQ _
        conv_rhs => rw [← algebraMap_smul B s]
        rw [← (radOf P).mkQ.map_smul]; congr 1; ext j α
        change algebraMap k B (s * c j α) * e j = algebraMap k B s * (algebraMap k B (c j α) * e j)
        rw [map_mul, mul_assoc] }
  have htoPbar_surj : Function.Surjective toPbar := fun x => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (radOf P) x
    refine ⟨fun j α => χ j (v j α).1, ?_⟩
    symm
    change (radOf P).mkQ v = (radOf P).mkQ (fun j α =>
      ⟨algebraMap k B (χ j (v j α).1) * e j, by
        show (algebraMap k B (χ j (v j α).1) * e j) * e j = algebraMap k B (χ j (v j α).1) * e j
        rw [mul_assoc, he_orth j j]; simp⟩)
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hPbar_span v)
  have hPbar_le : Module.finrank k Pbar ≤ ∑ j : Fin m, mult j := by
    have h1 := LinearMap.finrank_range_le toPbar
    rw [LinearMap.range_eq_top.mpr htoPbar_surj, finrank_top] at h1
    have h2 : Module.finrank k (∀ j : Fin m, Fin (mult j) → k) = ∑ j : Fin m, mult j := by
      simp [Module.finrank_pi, Module.finrank_pi_fintype]
    omega
  -- Also Qbar ≃ₗ[k] Π j, Vj j so finrank k Qbar = ∑ j, mult j
  have hQbar_eq : Module.finrank k Qbar = ∑ j : Fin m, mult j := by
    let eQ : Qbar ≃ₗ[k] (∀ j : Fin m, Vj j) :=
      { toFun := fun q j => ⟨e j • q, by
          change e j • (e j • q) = e j • q; rw [← mul_smul, he_orth j j]; simp⟩
        invFun := fun f => ∑ j : Fin m, (f j).1
        left_inv := fun q => by
          calc (∑ j : Fin m, e j • q) = (∑ j : Fin m, e j) • q := Finset.sum_smul.symm
            _ = (1 : B) • q := by rw [he_sum]
            _ = q := one_smul B q
        right_inv := fun f => by
          ext j
          change e j • (∑ i : Fin m, (f i).1) = (f j).1
          rw [Finset.smul_sum, Finset.sum_eq_single j]
          · exact (f j).2
          · intro i _ hij
            have hfi : e i • (f i).1 = (f i).1 := (f i).2
            rw [← hfi, ← mul_smul, he_orth j i, if_neg (Ne.symm hij), zero_smul]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        map_add' := fun q₁ q₂ => by ext j; exact smul_add (e j) q₁ q₂
        map_smul' := fun c q => by
          ext j
          change e j • (c • q) = c • (e j • q)
          rw [← algebraMap_smul B c q, ← algebraMap_smul B c (e j • q),
            ← mul_smul, ← Algebra.commutes, mul_smul] }
    rw [eQ.finrank_eq, Module.finrank_pi_fintype]
  -- Induced split surjection Pbar → Qbar with kernel K / radOf K
  haveI : Module.Finite k K := Module.Finite.of_injective (K.subtype.restrictScalars k)
    (fun _ _ h => Subtype.ext h)
  let Kbar := K ⧸ radOf K
  haveI : Module.Finite k Kbar :=
    Module.Finite.of_surjective ((radOf K).mkQ.restrictScalars k)
      (fun x => Submodule.Quotient.mk_surjective (radOf K) x)
  -- P ≃ₗ[B] Q × K via (φ, id - sect ∘ φ)
  let splitEquiv : P ≃ₗ[B] Q × K :=
    { toFun := fun v => (φ v, ⟨v - sect (φ v), by
        show φ (v - sect (φ v)) = 0
        rw [map_sub, show φ (sect (φ v)) = φ v from congrArg (fun f : Q →ₗ[B] Q => f (φ v)) hsect,
          sub_self]⟩)
      invFun := fun p => sect p.1 + p.2.1
      left_inv := fun v => by simp
      right_inv := fun ⟨q, ⟨x, hx⟩⟩ => by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change φ (sect q + x) = q
          rw [map_add, show φ x = 0 from hx, add_zero]
          exact congrArg (fun f : Q →ₗ[B] Q => f q) hsect
        · change (sect q + x) - sect (φ (sect q + x)) = x
          rw [map_add, show φ x = 0 from hx, add_zero,
            show φ (sect q) = q from congrArg (fun f : Q →ₗ[B] Q => f q) hsect]
          abel
      map_add' := fun v₁ v₂ => by
        refine Prod.ext (map_add φ v₁ v₂) (Subtype.ext ?_)
        change (v₁ + v₂) - sect (φ (v₁ + v₂)) = (v₁ - sect (φ v₁)) + (v₂ - sect (φ v₂))
        rw [map_add, map_add]; abel
      map_smul' := fun b v => by
        refine Prod.ext (map_smul φ b v) (Subtype.ext ?_)
        change b • v - sect (φ (b • v)) = b • (v - sect (φ v))
        rw [map_smul, map_smul, smul_sub] }
  -- Induced k-linear equivalence Pbar ≃ₗ[k] Qbar × Kbar
  have hrad_map : ∀ v : P, v ∈ radOf P ↔ φ v ∈ radOf Q ∧ (splitEquiv v).2 ∈ radOf K := by
    intro v
    constructor
    · rintro ⟨l, hl, rfl⟩
      constructor
      · refine ⟨l.map fun p => (p.1, φ p.2),
          fun p hp => by rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩; exact hl r hr, ?_⟩
        clear hl
        induction l with
        | nil => simp
        | cons a tl ih => simp [map_add, map_smul, ih]
      · refine ⟨l.map fun p => (p.1, (splitEquiv p.2).2),
          fun p hp => by rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩; exact hl r hr, ?_⟩
        clear hl
        induction l with
        | nil => simp
        | cons a tl ih =>
          have hadd : (splitEquiv (a.1 • a.2 + (tl.map fun p => p.1 • p.2).sum)).2 =
              a.1 • (splitEquiv a.2).2 + (splitEquiv (tl.map fun p => p.1 • p.2).sum).2 := by
            rw [map_add, map_smul]; rfl
          simp only [List.map_cons, List.sum_cons, hadd, ih]
    · rintro ⟨⟨l₁, hl₁, hq⟩, ⟨l₂, hl₂, hk⟩⟩
      have hv : v = sect (φ v) + (splitEquiv v).2.1 := (splitEquiv.left_inv v).symm
      rw [hv, hq, hk]
      apply Submodule.add_mem (radOf P)
      · refine ⟨l₁.map fun p => (p.1, sect p.2),
          fun p hp => by rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩; exact hl₁ r hr, ?_⟩
        clear hl₁ hq hk hv
        induction l₁ with
        | nil => simp
        | cons a tl ih => simp [map_add, map_smul, ih]
      · refine ⟨l₂.map fun p => (p.1, p.2.1),
          fun p hp => by rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩; exact hl₂ r hr, ?_⟩
        clear hl₂ hq hk hv
        induction l₂ with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, Submodule.coe_add, Submodule.coe_smul, ih]
  let barMap : P →ₗ[k] Qbar × Kbar :=
    { toFun := fun v => ((radOf Q).mkQ (φ v), (radOf K).mkQ (splitEquiv v).2)
      map_add' := fun v₁ v₂ => by
        refine Prod.ext
          (by change (radOf Q).mkQ (φ (v₁ + v₂)) = (radOf Q).mkQ (φ v₁) + (radOf Q).mkQ (φ v₂); rw [map_add, map_add])
          (by change (radOf K).mkQ (splitEquiv (v₁ + v₂)).2 = (radOf K).mkQ (splitEquiv v₁).2 + (radOf K).mkQ (splitEquiv v₂).2
              rw [map_add]; exact (radOf K).mkQ.map_add _ _)
      map_smul' := fun c v => by
        refine Prod.ext
          (by
            change (radOf Q).mkQ (φ (c • v)) = c • (radOf Q).mkQ (φ v)
            rw [← algebraMap_smul B c v, map_smul, (radOf Q).mkQ.map_smul, algebraMap_smul])
          (by
            change (radOf K).mkQ (splitEquiv (c • v)).2 = c • (radOf K).mkQ (splitEquiv v).2
            rw [← algebraMap_smul B c v, map_smul]
            change (radOf K).mkQ (algebraMap k B c • (splitEquiv v).2) = _
            rw [(radOf K).mkQ.map_smul, algebraMap_smul]) }
  have hbar_ker : LinearMap.ker barMap = (radOf P).restrictScalars k := by
    ext v
    change ((radOf Q).mkQ (φ v), (radOf K).mkQ (splitEquiv v).2) = 0 ↔ v ∈ radOf P
    rw [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    exact (hrad_map v).symm
  have hbar_surj : Function.Surjective barMap := fun ⟨qbar', kbar'⟩ => by
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective (radOf Q) qbar'
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (radOf K) kbar'
    refine ⟨splitEquiv.symm (q, x), ?_⟩
    have hsp := splitEquiv.apply_symm_apply (q, x)
    refine Prod.ext ?_ ?_
    · change Submodule.Quotient.mk (splitEquiv (splitEquiv.symm (q, x))).1 = _
      rw [hsp]
    · change Submodule.Quotient.mk (splitEquiv (splitEquiv.symm (q, x))).2 = _
      rw [hsp]
  have hbar_dim : Module.finrank k Pbar = Module.finrank k Qbar + Module.finrank k Kbar := by
    have h1 := LinearMap.finrank_range_add_finrank_ker barMap
    rw [LinearMap.range_eq_top.mpr hbar_surj, finrank_top, hbar_ker, Module.finrank_prod] at h1
    have h2 := Submodule.finrank_quotient_add_finrank ((radOf P).restrictScalars k)
    have h3 : Module.finrank k (P ⧸ (radOf P).restrictScalars k) = Module.finrank k Pbar := rfl
    omega
  have hKbar0 : Module.finrank k Kbar = 0 := by omega
  have hKbar_sub : Subsingleton Kbar := Module.finrank_zero_iff.mp hKbar0
  have hKrad : radOf K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have h0 : (Submodule.Quotient.mk x : Kbar) = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hK0 : Subsingleton K := hnakayama K hKrad
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have : (⟨v, hv⟩ : K) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val this
  exact ⟨mult, ⟨(LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩⟩

section A6EndAlg

variable {k : Type} [Field k]

abbrev B6 (k : Type) [Field k] := Module.End (A6 k) (M6 k)

noncomputable def a6BAlg (k : Type) [Field k] : Algebra k (B6 k) where
  algebraMap :=
    { toFun := fun c =>
        { toFun := fun m => c • m
          map_add' := fun m₁ m₂ => smul_add c m₁ m₂
          map_smul' := fun a m => by simp only [RingHom.id_apply]; exact (smul_comm a c m).symm }
      map_one' := by apply LinearMap.ext; intro m; exact one_smul k m
      map_mul' := fun c₁ c₂ => by apply LinearMap.ext; intro m; exact mul_smul c₁ c₂ m
      map_zero' := by apply LinearMap.ext; intro m; exact zero_smul k m
      map_add' := fun c₁ c₂ => by apply LinearMap.ext; intro m; exact add_smul c₁ c₂ m }
  commutes' := fun c f => by
    apply LinearMap.ext; intro m
    change c • f m = f (c • m)
    rw [← algebraMap_smul (A6 k) c m, map_smul, algebraMap_smul]
  smul_def' := fun c f => by apply LinearMap.ext; intro m; rfl

noncomputable local instance : Algebra k (B6 k) := a6BAlg k

lemma a6_B6_finite_k : @Module.Finite k (B6 k) _ _ (a6BAlg k).toModule := by
  haveI : Module.Finite k (A6 k) := a6_finite_k
  haveI : Module.Finite k (DualMod k (A6 k)) := dualMod_finite_k
  haveI : Module.Finite k (M6 k) := inferInstance
  letI : Module k (B6 k) := (a6BAlg k).toModule
  let incl : B6 k →ₗ[k] (M6 k →ₗ[k] M6 k) :=
    { toFun := fun f => f.restrictScalars k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective incl := fun f g h => by
    apply LinearMap.ext; intro m; exact congrArg (fun φ : M6 k →ₗ[k] M6 k => φ m) h
  exact Module.Finite.of_injective incl hinj

lemma a6_e_sum : (a6e0 : A6 k) + a6e1 + a6e2 = 1 := by
  have hbc := a6_basis_coords (k := k); have h1c := a6_one_coords (k := k)
  apply a6_ext <;> simp [hbc, h1c]
lemma a6_e0_e0 : (a6e0 : A6 k) * a6e0 = a6e0 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e1_e1 : (a6e1 : A6 k) * a6e1 = a6e1 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e2_e2 : (a6e2 : A6 k) * a6e2 = a6e2 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e0_e1 : (a6e0 : A6 k) * a6e1 = 0 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e0_e2 : (a6e0 : A6 k) * a6e2 = 0 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e1_e0 : (a6e1 : A6 k) * a6e0 = 0 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e1_e2 : (a6e1 : A6 k) * a6e2 = 0 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e2_e0 : (a6e2 : A6 k) * a6e0 = 0 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e2_e1 : (a6e2 : A6 k) * a6e1 = 0 := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_a_e0  : (a6a : A6 k) * a6e0 = a6a := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_b_e1  : (a6b : A6 k) * a6e1 = a6b := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_c_e0  : (a6c : A6 k) * a6e0 = a6c := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_b_a   : (a6b : A6 k) * a6a  = 0   := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e1_a  : (a6e1 : A6 k) * a6a = a6a := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e2_b  : (a6e2 : A6 k) * a6b = a6b := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]
lemma a6_e2_c  : (a6e2 : A6 k) * a6c = a6c := by have hbc := a6_basis_coords (k := k); apply a6_ext <;> simp [a6_mul_coords, hbc]

lemma a6_d0_e0 : (a6e0 : A6 k) • (a6d0 : DualMod k (A6 k)) = a6d0 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6d0, a6_mul_coords, hbc]
lemma a6_d0_a : (a6a : A6 k) • (a6d0 : DualMod k (A6 k)) = 0 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6d0, a6_mul_coords, hbc]
lemma a6_d0_c : (a6c : A6 k) • (a6d0 : DualMod k (A6 k)) = 0 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6d0, a6_mul_coords, hbc]
lemma a6_da_e0 : (a6e0 : A6 k) • (a6da : DualMod k (A6 k)) = a6da := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6da, a6_mul_coords, hbc]
lemma a6_da_a : (a6a : A6 k) • (a6da : DualMod k (A6 k)) = a6d1 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6da, a6d1, a6_mul_coords, hbc]
lemma a6_da_c : (a6c : A6 k) • (a6da : DualMod k (A6 k)) = 0 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6da, a6_mul_coords, hbc]
lemma a6_db_e1 : (a6e1 : A6 k) • (a6db : DualMod k (A6 k)) = a6db := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6db, a6_mul_coords, hbc]
lemma a6_db_b : (a6b : A6 k) • (a6db : DualMod k (A6 k)) = a6d2 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6db, a6d2, a6_mul_coords, hbc]
lemma a6_dc_e0 : (a6e0 : A6 k) • (a6dc : DualMod k (A6 k)) = a6dc := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6dc, a6_mul_coords, hbc]
lemma a6_dc_c : (a6c : A6 k) • (a6dc : DualMod k (A6 k)) = a6d2 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6dc, a6d2, a6_mul_coords, hbc]
lemma a6_dc_a : (a6a : A6 k) • (a6dc : DualMod k (A6 k)) = 0 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6dc, a6_mul_coords, hbc]
lemma a6_d2_e2 : (a6e2 : A6 k) • (a6d2 : DualMod k (A6 k)) = a6d2 := by
  have hbc := a6_basis_coords (k := k); apply dualMod_ext; apply LinearMap.ext; intro y; simp [a6d2, a6_mul_coords, hbc]

noncomputable def a6ProjP (ev : A6 k) : B6 k where
  toFun m := (m.1 * ev, 0)
  map_add' m₁ m₂ := Prod.ext (add_mul m₁.1 m₂.1 ev) (by simp)
  map_smul' r m := Prod.ext (mul_assoc r m.1 ev) (by simp)

noncomputable def a6ProjD (ev : A6 k) : B6 k where
  toFun m := (0, ⟨{ toFun := fun y => m.2.toLinearMap (ev * y)
                    map_add' := fun y₁ y₂ => by rw [mul_add, map_add]
                    map_smul' := fun c y => by rw [mul_smul_comm, map_smul]; rfl }⟩)
  map_add' _ _ := Prod.ext (by simp) (dualMod_ext (by ext y; rfl))
  map_smul' r m := Prod.ext (by simp) (dualMod_ext (by
    ext y; change m.2.toLinearMap ((ev * y) * r) = m.2.toLinearMap (ev * (y * r))
    rw [mul_assoc]))

noncomputable def a6Idem : Fin 6 → B6 k
  | 0 => a6ProjP a6e0
  | 1 => a6ProjP a6e1
  | 2 => a6ProjP a6e2
  | 3 => a6ProjD a6e0
  | 4 => a6ProjD a6e1
  | 5 => a6ProjD a6e2

def a6Level : Fin 6 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | 3 => 4
  | 4 => 3
  | 5 => 2

lemma a6_e_orth (i j : Fin 6) :
    (a6Idem i : B6 k) * a6Idem j = if i = j then a6Idem i else 0 := by
  have hPP : ∀ u v : A6 k, a6ProjP u * a6ProjP v = a6ProjP (v * u) := fun u v => by
    apply LinearMap.ext; intro m; exact Prod.ext (mul_assoc m.1 v u) rfl
  have hDD : ∀ u v : A6 k, a6ProjD u * a6ProjD v = a6ProjD (v * u) := fun u v => by
    apply LinearMap.ext; intro m
    exact Prod.ext rfl (dualMod_ext (LinearMap.ext fun y => congrArg m.2.toLinearMap (mul_assoc v u y).symm))
  have hPD : ∀ u v : A6 k, a6ProjP u * a6ProjD v = 0 := fun u v => by
    apply LinearMap.ext; intro m; exact Prod.ext (zero_mul u) rfl
  have hDP : ∀ u v : A6 k, a6ProjD u * a6ProjP v = 0 := fun u v => by
    apply LinearMap.ext; intro m; exact Prod.ext rfl (dualMod_ext (LinearMap.ext fun _ => rfl))
  have hP0 : a6ProjP (0 : A6 k) = 0 := by apply LinearMap.ext; intro m; exact Prod.ext (mul_zero m.1) rfl
  have hD0 : a6ProjD (0 : A6 k) = 0 := by
    apply LinearMap.ext; intro m
    exact Prod.ext rfl (dualMod_ext (LinearMap.ext fun y => by change m.2.toLinearMap (0 * y) = 0; rw [zero_mul, map_zero]))
  fin_cases i <;> fin_cases j <;>
    dsimp [a6Idem] <;>
    simp [hPP, hDD, hPD, hDP, hP0, hD0,
      a6_e0_e0, a6_e1_e1, a6_e2_e2, a6_e0_e1, a6_e0_e2, a6_e1_e0, a6_e1_e2, a6_e2_e0, a6_e2_e1]

lemma a6_e_sum_B : (∑ i : Fin 6, (a6Idem i : B6 k)) = 1 := by
  apply LinearMap.ext; intro m
  rw [LinearMap.sum_apply, Fin.sum_univ_six]
  refine Prod.ext ?_ (dualMod_ext (by
    ext y
    change 0 + 0 + 0 + m.2.toLinearMap (a6e0 * y) + m.2.toLinearMap (a6e1 * y) +
      m.2.toLinearMap (a6e2 * y) = m.2.toLinearMap y
    simp only [zero_add]
    rw [← map_add, ← map_add, ← add_mul, ← add_mul, a6_e_sum, one_mul]))
  change m.1 * a6e0 + m.1 * a6e1 + m.1 * a6e2 + 0 + 0 + 0 = m.1
  rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, a6_e_sum, mul_one]

lemma a6_P0_eq (m : M6 k) :
    a6Idem 0 m = (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c, 0) := by
  have hbc := a6_basis_coords (k := k)
  refine Prod.ext ?_ rfl
  change m.1 * a6e0 = _
  apply a6_ext <;> simp [a6_mul_coords, hbc]

lemma a6_P1_eq (m : M6 k) :
    a6Idem 1 m = (a6c1 m.1 • a6e1 + a6cb m.1 • a6b, 0) := by
  have hbc := a6_basis_coords (k := k)
  refine Prod.ext ?_ rfl
  change m.1 * a6e1 = _
  apply a6_ext <;> simp [a6_mul_coords, hbc]

lemma a6_P2_eq (m : M6 k) :
    a6Idem 2 m = (a6c2 m.1 • a6e2, 0) := by
  have hbc := a6_basis_coords (k := k)
  refine Prod.ext ?_ rfl
  change m.1 * a6e2 = _
  apply a6_ext <;> simp [a6_mul_coords, hbc]

lemma a6_I0_eq (m : M6 k) :
    a6Idem 3 m = (0, m.2.toLinearMap a6e0 • a6d0) := by
  have hbc := a6_basis_coords (k := k)
  refine Prod.ext rfl (dualMod_ext (by
    apply LinearMap.ext; intro y
    change m.2.toLinearMap (a6e0 * y) = m.2.toLinearMap a6e0 * a6c0 y
    have hmul : a6e0 * y = a6c0 y • a6e0 := by apply a6_ext <;> simp [a6_mul_coords, hbc]
    rw [hmul, map_smul, smul_eq_mul, mul_comm]))

lemma a6_I1_eq (m : M6 k) :
    a6Idem 4 m = (0, m.2.toLinearMap a6e1 • a6d1 + m.2.toLinearMap a6a • a6da) := by
  have hbc := a6_basis_coords (k := k)
  refine Prod.ext rfl (dualMod_ext (by
    apply LinearMap.ext; intro y
    change m.2.toLinearMap (a6e1 * y) =
      m.2.toLinearMap a6e1 * a6c1 y + m.2.toLinearMap a6a * a6ca y
    have hmul : a6e1 * y = a6c1 y • a6e1 + a6ca y • a6a := by
      apply a6_ext <;> simp [a6_mul_coords, hbc]
    rw [hmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring))

lemma a6_I2_eq (m : M6 k) :
    a6Idem 5 m = (0, m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db +
        m.2.toLinearMap a6c • a6dc) := by
  have hbc := a6_basis_coords (k := k)
  refine Prod.ext rfl (dualMod_ext (by
    apply LinearMap.ext; intro y
    change m.2.toLinearMap (a6e2 * y) =
      m.2.toLinearMap a6e2 * a6c2 y + m.2.toLinearMap a6b * a6cb y +
      m.2.toLinearMap a6c * a6cc y
    have hmul : a6e2 * y = a6c2 y • a6e2 + a6cb y • a6b + a6cc y • a6c := by
      apply a6_ext <;> simp [a6_mul_coords, hbc]
    rw [hmul, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]; ring))

lemma a6_hk_lin (f : B6 k) (c : k) (m : M6 k) : f (c • m) = c • f m := by
  rw [← algebraMap_smul (A6 k) c m, map_smul, algebraMap_smul]

lemma a6_gen_P0 (g : B6 k) (m : M6 k) :
    ((g * a6Idem 0 : B6 k) m) = ((a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c : A6 k) • g (a6e0, 0)) := by
  change g (a6Idem 0 m) = _
  rw [a6_P0_eq m]
  have h1 : (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c, (0 : DualMod k (A6 k))) =
      (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c : A6 k) • ((a6e0, 0) : M6 k) := by
    refine Prod.ext ?_ (by simp)
    change _ = (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c) * a6e0
    simp only [add_mul, smul_mul_assoc, a6_e0_e0 (k := k), a6_a_e0 (k := k), a6_c_e0 (k := k)]
  rw [h1, map_smul]

lemma a6_gen_P1 (g : B6 k) (m : M6 k) :
    ((g * a6Idem 1 : B6 k) m) = ((a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) • g (a6e1, 0)) := by
  change g (a6Idem 1 m) = _
  rw [a6_P1_eq m]
  have h1 : (a6c1 m.1 • a6e1 + a6cb m.1 • a6b, (0 : DualMod k (A6 k))) =
      (a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) • ((a6e1, 0) : M6 k) := by
    refine Prod.ext ?_ (by simp)
    change _ = (a6c1 m.1 • a6e1 + a6cb m.1 • a6b) * a6e1
    simp only [add_mul, smul_mul_assoc, a6_e1_e1 (k := k), a6_b_e1 (k := k)]
  rw [h1, map_smul]

lemma a6_gen_P2 (g : B6 k) (m : M6 k) : ((g * a6Idem 2 : B6 k) m) = a6c2 m.1 • g (a6e2, 0) := by
  change g (a6Idem 2 m) = _
  rw [a6_P2_eq m]
  have h1 : (a6c2 m.1 • a6e2, (0 : DualMod k (A6 k))) = a6c2 m.1 • ((a6e2, 0) : M6 k) :=
    Prod.ext rfl (by simp)
  rw [h1, a6_hk_lin]

lemma a6_gen_I0 (g : B6 k) (m : M6 k) : ((g * a6Idem 3 : B6 k) m) = m.2.toLinearMap a6e0 • g (0, a6d0) := by
  change g (a6Idem 3 m) = _
  rw [a6_I0_eq m]
  have h1 : ((0 : A6 k), m.2.toLinearMap a6e0 • a6d0) =
      m.2.toLinearMap a6e0 • ((0, a6d0) : M6 k) := Prod.ext (by simp) rfl
  rw [h1, a6_hk_lin]

lemma a6_gen_I1 (g : B6 k) (m : M6 k) :
    ((g * a6Idem 4 : B6 k) m) = ((m.2.toLinearMap a6e1 • a6a + m.2.toLinearMap a6a • a6e0 : A6 k) • g (0, a6da)) := by
  change g (a6Idem 4 m) = _
  rw [a6_I1_eq m]
  have h1 : ((0 : A6 k), m.2.toLinearMap a6e1 • a6d1 + m.2.toLinearMap a6a • a6da) =
      (m.2.toLinearMap a6e1 • a6a + m.2.toLinearMap a6a • a6e0 : A6 k) • ((0, a6da) : M6 k) := by
    refine Prod.ext (by simp) ?_
    change _ = (m.2.toLinearMap a6e1 • a6a + m.2.toLinearMap a6a • a6e0) • a6da
    rw [add_smul, smul_assoc, smul_assoc, a6_da_a (k := k), a6_da_e0 (k := k)]
  rw [h1, map_smul]

lemma a6_gen_I2 (g : B6 k) (m : M6 k) :
    ((g * a6Idem 5 : B6 k) m) = ((m.2.toLinearMap a6e2 • a6b + m.2.toLinearMap a6b • a6e1 : A6 k) • g (0, a6db)) +
      m.2.toLinearMap a6c • g (0, a6dc) := by
  change g (a6Idem 5 m) = _
  rw [a6_I2_eq m]
  have h1 : ((0 : A6 k), m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db +
      m.2.toLinearMap a6c • a6dc) =
      (m.2.toLinearMap a6e2 • a6b + m.2.toLinearMap a6b • a6e1 : A6 k) • ((0, a6db) : M6 k) +
      m.2.toLinearMap a6c • ((0, a6dc) : M6 k) := by
    refine Prod.ext (by simp) ?_
    change _ = (m.2.toLinearMap a6e2 • a6b + m.2.toLinearMap a6b • a6e1) • a6db +
      m.2.toLinearMap a6c • a6dc
    rw [add_smul, smul_assoc, smul_assoc, a6_db_b (k := k), a6_db_e1 (k := k)]
  rw [h1, map_add, map_smul, a6_hk_lin]

lemma a6_lower_zero (i j : Fin 6) (hij : a6Level i < a6Level j) (f : B6 k) :
    a6Idem i * f * a6Idem j = 0 := by
  let B := B6 k
  let e : Fin 6 → B := a6Idem (k := k)
  let level := a6Level
  have hbc := a6_basis_coords (k := k)
  have hP0_eq : ∀ m : M6 k, e 0 m = (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c, 0) := a6_P0_eq
  have hP1_eq : ∀ m : M6 k, e 1 m = (a6c1 m.1 • a6e1 + a6cb m.1 • a6b, 0) := a6_P1_eq
  have hP2_eq : ∀ m : M6 k, e 2 m = (a6c2 m.1 • a6e2, 0) := a6_P2_eq
  have hI0_eq : ∀ m : M6 k, e 3 m = (0, m.2.toLinearMap a6e0 • a6d0) := a6_I0_eq
  have hI1_eq : ∀ m : M6 k, e 4 m = (0, m.2.toLinearMap a6e1 • a6d1 + m.2.toLinearMap a6a • a6da) := a6_I1_eq
  have hI2_eq : ∀ m : M6 k, e 5 m = (0, m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db + m.2.toLinearMap a6c • a6dc) := a6_I2_eq
  have hgen_P0 : ∀ (g : B) (m : M6 k), (g * e 0) m = ((a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c : A6 k) • g (a6e0, 0)) := a6_gen_P0
  have hgen_P1 : ∀ (g : B) (m : M6 k), (g * e 1) m = ((a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) • g (a6e1, 0)) := a6_gen_P1
  have hgen_P2 : ∀ (g : B) (m : M6 k), (g * e 2) m = a6c2 m.1 • g (a6e2, 0) := a6_gen_P2
  have hgen_I0 : ∀ (g : B) (m : M6 k), (g * e 3) m = m.2.toLinearMap a6e0 • g (0, a6d0) := a6_gen_I0
  have hgen_I1 : ∀ (g : B) (m : M6 k), (g * e 4) m = ((m.2.toLinearMap a6e1 • a6a + m.2.toLinearMap a6a • a6e0 : A6 k) • g (0, a6da)) := a6_gen_I1
  have hgen_I2 : ∀ (g : B) (m : M6 k), (g * e 5) m = ((m.2.toLinearMap a6e2 • a6b + m.2.toLinearMap a6b • a6e1 : A6 k) • g (0, a6db)) + m.2.toLinearMap a6c • g (0, a6dc) := a6_gen_I2
  have h_e0_e0 := a6_e0_e0 (k := k); have h_e1_e1 := a6_e1_e1 (k := k); have h_e2_e2 := a6_e2_e2 (k := k)
  have h_a_e0 := a6_a_e0 (k := k); have h_b_e1 := a6_b_e1 (k := k); have h_c_e0 := a6_c_e0 (k := k)
  have h_b_a := a6_b_a (k := k); have h_e1_a := a6_e1_a (k := k); have h_e2_b := a6_e2_b (k := k); have h_e2_c := a6_e2_c (k := k)
  have h_d0_e0 := a6_d0_e0 (k := k); have h_d0_a := a6_d0_a (k := k); have h_d0_c := a6_d0_c (k := k)
  have h_da_e0 := a6_da_e0 (k := k); have h_da_a := a6_da_a (k := k); have h_da_c := a6_da_c (k := k)
  have h_db_e1 := a6_db_e1 (k := k); have h_db_b := a6_db_b (k := k)
  have h_dc_e0 := a6_dc_e0 (k := k); have h_dc_c := a6_dc_c (k := k); have h_dc_a := a6_dc_a (k := k)
  have h_d2_e2 := a6_d2_e2 (k := k)
  change e i * f * e j = 0
  have hlower_zero : ∀ (i j : Fin 6), level i < level j → ∀ f : B, e i * f * e j = 0 := by
    intro i j hij f
    have hkill_P0_e0 : ∀ m : M6 k, (a6e0 : A6 k) • e 0 m = e 0 m →
        e 0 m = (a6c0 m.1 • a6e0, 0) := fun m hm => by
      have hm1 := congrArg (fun z : M6 k => z.1) hm
      rw [hP0_eq m] at hm1 ⊢
      have ha0 : a6ca m.1 = 0 := by
        have := congrArg a6ca hm1; simp [a6_mul_coords, hbc] at this; exact this.symm
      have hc0 : a6cc m.1 = 0 := by
        have := congrArg a6cc hm1; simp [a6_mul_coords, hbc] at this; exact this.symm
      simp [ha0, hc0]
    have hkill_I2_e0 : ∀ m : M6 k, (a6e0 : A6 k) • e 5 m = e 5 m →
        e 5 m = (0, m.2.toLinearMap a6c • a6dc) := fun m hm => by
      have hm2 := congrArg (fun z : M6 k => z.2) hm
      rw [hI2_eq m] at hm2 ⊢
      have h20 : m.2.toLinearMap a6e2 = 0 := by
        have := congrArg (fun φ : DualMod k (A6 k) => φ.toLinearMap a6e2) hm2
        simp [a6d2, a6db, a6dc, a6_mul_coords, hbc] at this; exact this.symm
      have hb0 : m.2.toLinearMap a6b = 0 := by
        have := congrArg (fun φ : DualMod k (A6 k) => φ.toLinearMap a6b) hm2
        simp [a6d2, a6db, a6dc, a6_mul_coords, hbc] at this; exact this.symm
      simp [h20, hb0]
    -- Helper: kill by generator evaluation
    match i, j with
    | 0, 3 =>
      apply LinearMap.ext; intro m
      rw [hgen_I0 (e 0 * f) m]
      have h0 : (e 0 * f) (0, a6d0) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 0 * f) (0, a6d0) = (e 0 * f) (0, a6d0) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_d0_e0
        have heq := hkill_P0_e0 (f (0, a6d0)) hfix
        have hc : (a6c : A6 k) • (e 0 * f) (0, a6d0) = 0 := by
          rw [← map_smul, show (a6c : A6 k) • ((0, a6d0) : M6 k) = 0 from Prod.ext (by simp) h_d0_c,
            map_zero]
        change (a6c : A6 k) • e 0 (f (0, a6d0)) = 0 at hc
        change e 0 (f (0, a6d0)) = 0
        rw [heq] at hc ⊢
        have hval : a6c0 (f (0, a6d0)).1 = 0 := by
          have := congrArg (fun z : M6 k => a6cc z.1) hc
          simpa [a6_mul_coords, hbc] using this
        simp [hval]
      rw [h0, smul_zero]; rfl
    | 0, 4 =>
      apply LinearMap.ext; intro m
      rw [hgen_I1 (e 0 * f) m]
      have h0 : (e 0 * f) (0, a6da) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 0 * f) (0, a6da) = (e 0 * f) (0, a6da) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_da_e0
        have heq := hkill_P0_e0 (f (0, a6da)) hfix
        have hc : (a6c : A6 k) • (e 0 * f) (0, a6da) = 0 := by
          rw [← map_smul, show (a6c : A6 k) • ((0, a6da) : M6 k) = 0 from Prod.ext (by simp) h_da_c,
            map_zero]
        change (a6c : A6 k) • e 0 (f (0, a6da)) = 0 at hc
        change e 0 (f (0, a6da)) = 0
        rw [heq] at hc ⊢
        have hval : a6c0 (f (0, a6da)).1 = 0 := by
          have := congrArg (fun z : M6 k => a6cc z.1) hc
          simpa [a6_mul_coords, hbc] using this
        simp [hval]
      rw [h0, smul_zero]; rfl
    | 1, 0 =>
      apply LinearMap.ext; intro m
      rw [hgen_P0 (e 1 * f) m]
      have h0 : (e 1 * f) (a6e0, 0) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 1 * f) (a6e0, 0) = (e 1 * f) (a6e0, 0) := by
          rw [← map_smul]; congr 1; exact Prod.ext h_e0_e0 (by simp)
        rw [← hfix]; change (a6e0 : A6 k) • e 1 (f (a6e0, 0)) = 0
        rw [hP1_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [h0, smul_zero]; rfl
    | 1, 3 =>
      apply LinearMap.ext; intro m
      rw [hgen_I0 (e 1 * f) m]
      have h0 : (e 1 * f) (0, a6d0) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 1 * f) (0, a6d0) = (e 1 * f) (0, a6d0) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_d0_e0
        rw [← hfix]; change (a6e0 : A6 k) • e 1 (f (0, a6d0)) = 0
        rw [hP1_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [h0, smul_zero]; rfl
    | 1, 4 =>
      apply LinearMap.ext; intro m
      rw [hgen_I1 (e 1 * f) m]
      have h0 : (e 1 * f) (0, a6da) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 1 * f) (0, a6da) = (e 1 * f) (0, a6da) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_da_e0
        rw [← hfix]; change (a6e0 : A6 k) • e 1 (f (0, a6da)) = 0
        rw [hP1_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [h0, smul_zero]; rfl
    | 1, 5 =>
      apply LinearMap.ext; intro m
      rw [hgen_I2 (e 1 * f) m]
      have hdc : (e 1 * f) (0, a6dc) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 1 * f) (0, a6dc) = (e 1 * f) (0, a6dc) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_dc_e0
        rw [← hfix]; change (a6e0 : A6 k) • e 1 (f (0, a6dc)) = 0
        rw [hP1_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      have hd2 : (e 1 * f) (0, a6d2) = 0 := by
        rw [show ((0, a6d2) : M6 k) = (a6c : A6 k) • ((0, a6dc) : M6 k) from Prod.ext (by simp) h_dc_c.symm,
          map_smul, hdc, smul_zero]
      have hdb : (e 1 * f) (0, a6db) = 0 := by
        have hfix : (a6e1 : A6 k) • (e 1 * f) (0, a6db) = (e 1 * f) (0, a6db) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_db_e1
        have hb : (a6b : A6 k) • (e 1 * f) (0, a6db) = 0 := by
          rw [← map_smul, show (a6b : A6 k) • ((0, a6db) : M6 k) = (0, a6d2) from Prod.ext (by simp) h_db_b, hd2]
        change (a6b : A6 k) • e 1 (f (0, a6db)) = 0 at hb
        change e 1 (f (0, a6db)) = 0
        have h1eq : e 1 (f (0, a6db)) = (a6c1 (f (0, a6db)).1 • a6e1, 0) := by
          change (a6e1 : A6 k) • e 1 (f (0, a6db)) = e 1 (f (0, a6db)) at hfix
          rw [← hfix]
          rw [hP1_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
            simp [a6_mul_coords, hbc]
        rw [h1eq] at hb ⊢
        have hval : a6c1 (f (0, a6db)).1 = 0 := by
          have := congrArg (fun z : M6 k => a6cb z.1) hb
          simpa [a6_mul_coords, hbc] using this
        simp [hval]
      rw [hdb, hdc, smul_zero, smul_zero, add_zero]; rfl
    | 2, 0 =>
      apply LinearMap.ext; intro m
      rw [hgen_P0 (e 2 * f) m]
      have h0 : (e 2 * f) (a6e0, 0) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 2 * f) (a6e0, 0) = (e 2 * f) (a6e0, 0) := by
          rw [← map_smul]; congr 1; exact Prod.ext h_e0_e0 (by simp)
        rw [← hfix]; change (a6e0 : A6 k) • e 2 (f (a6e0, 0)) = 0
        rw [hP2_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [h0, smul_zero]; rfl
    | 2, 1 =>
      apply LinearMap.ext; intro m
      rw [hgen_P1 (e 2 * f) m]
      have h0 : (e 2 * f) (a6e1, 0) = 0 := by
        have hfix : (a6e1 : A6 k) • (e 2 * f) (a6e1, 0) = (e 2 * f) (a6e1, 0) := by
          rw [← map_smul]; congr 1; exact Prod.ext h_e1_e1 (by simp)
        rw [← hfix]; change (a6e1 : A6 k) • e 2 (f (a6e1, 0)) = 0
        rw [hP2_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [h0, smul_zero]; rfl
    | 2, 3 =>
      apply LinearMap.ext; intro m
      rw [hgen_I0 (e 2 * f) m]
      have h0 : (e 2 * f) (0, a6d0) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 2 * f) (0, a6d0) = (e 2 * f) (0, a6d0) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_d0_e0
        rw [← hfix]; change (a6e0 : A6 k) • e 2 (f (0, a6d0)) = 0
        rw [hP2_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [h0, smul_zero]; rfl
    | 2, 4 =>
      apply LinearMap.ext; intro m
      rw [hgen_I1 (e 2 * f) m]
      have h0 : (e 2 * f) (0, a6da) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 2 * f) (0, a6da) = (e 2 * f) (0, a6da) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_da_e0
        rw [← hfix]; change (a6e0 : A6 k) • e 2 (f (0, a6da)) = 0
        rw [hP2_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [h0, smul_zero]; rfl
    | 2, 5 =>
      apply LinearMap.ext; intro m
      rw [hgen_I2 (e 2 * f) m]
      have hdb : (e 2 * f) (0, a6db) = 0 := by
        have hfix : (a6e1 : A6 k) • (e 2 * f) (0, a6db) = (e 2 * f) (0, a6db) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_db_e1
        rw [← hfix]; change (a6e1 : A6 k) • e 2 (f (0, a6db)) = 0
        rw [hP2_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      have hdc : (e 2 * f) (0, a6dc) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 2 * f) (0, a6dc) = (e 2 * f) (0, a6dc) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_dc_e0
        rw [← hfix]; change (a6e0 : A6 k) • e 2 (f (0, a6dc)) = 0
        rw [hP2_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [hdb, hdc, smul_zero, smul_zero, add_zero]; rfl
    | 4, 3 =>
      apply LinearMap.ext; intro m
      rw [hgen_I0 (e 4 * f) m]
      have h0 : (e 4 * f) (0, a6d0) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 4 * f) (0, a6d0) = (e 4 * f) (0, a6d0) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_d0_e0
        have ha : (a6a : A6 k) • (e 4 * f) (0, a6d0) = 0 := by
          rw [← map_smul, show (a6a : A6 k) • ((0, a6d0) : M6 k) = 0 from Prod.ext (by simp) h_d0_a,
            map_zero]
        have heq : (e 4 * f) (0, a6d0) = (0, (f (0, a6d0)).2.toLinearMap a6a • a6da) := by
          rw [← hfix]; change (a6e0 : A6 k) • e 4 (f (0, a6d0)) = _
          rw [hI1_eq]; refine Prod.ext (by simp) (dualMod_ext (by
            apply LinearMap.ext; intro y; simp [a6d1, a6da, a6_mul_coords, hbc]))
        rw [heq] at ha ⊢
        have hval : (f (0, a6d0)).2.toLinearMap a6a = 0 := by
          have := congrArg (fun z : M6 k => z.2.toLinearMap a6e1) ha
          simpa [a6da, a6_mul_coords, hbc] using this
        simp [hval]
      rw [h0, smul_zero]; rfl
    | 5, 3 =>
      apply LinearMap.ext; intro m
      rw [hgen_I0 (e 5 * f) m]
      have h0 : (e 5 * f) (0, a6d0) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 5 * f) (0, a6d0) = (e 5 * f) (0, a6d0) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_d0_e0
        have heq := hkill_I2_e0 (f (0, a6d0)) hfix
        have hc : (a6c : A6 k) • (e 5 * f) (0, a6d0) = 0 := by
          rw [← map_smul, show (a6c : A6 k) • ((0, a6d0) : M6 k) = 0 from Prod.ext (by simp) h_d0_c,
            map_zero]
        change (a6c : A6 k) • e 5 (f (0, a6d0)) = 0 at hc
        change e 5 (f (0, a6d0)) = 0
        rw [heq] at hc ⊢
        have hval : (f (0, a6d0)).2.toLinearMap a6c = 0 := by
          have := congrArg (fun z : M6 k => z.2.toLinearMap a6e2) hc
          simpa [a6dc, a6_mul_coords, hbc] using this
        simp [hval]
      rw [h0, smul_zero]; rfl
    | 5, 4 =>
      apply LinearMap.ext; intro m
      rw [hgen_I1 (e 5 * f) m]
      have h0 : (e 5 * f) (0, a6da) = 0 := by
        have hfix : (a6e0 : A6 k) • (e 5 * f) (0, a6da) = (e 5 * f) (0, a6da) := by
          rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_da_e0
        have heq := hkill_I2_e0 (f (0, a6da)) hfix
        have hc : (a6c : A6 k) • (e 5 * f) (0, a6da) = 0 := by
          rw [← map_smul, show (a6c : A6 k) • ((0, a6da) : M6 k) = 0 from Prod.ext (by simp) h_da_c,
            map_zero]
        change (a6c : A6 k) • e 5 (f (0, a6da)) = 0 at hc
        change e 5 (f (0, a6da)) = 0
        rw [heq] at hc ⊢
        have hval : (f (0, a6da)).2.toLinearMap a6c = 0 := by
          have := congrArg (fun z : M6 k => z.2.toLinearMap a6e2) hc
          simpa [a6dc, a6_mul_coords, hbc] using this
        simp [hval]
      rw [h0, smul_zero]; rfl
    | 0, 0 | 0, 1 | 0, 2 | 0, 5 | 1, 1 | 1, 2 | 2, 2
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
    | 4, 0 | 4, 1 | 4, 2 | 4, 4 | 4, 5
    | 5, 0 | 5, 1 | 5, 2 | 5, 5 => exfalso; exact absurd hij (by decide)
  exact hlower_zero i j hij f

lemma a6_50_char (f : B6 k) (m : M6 k) :
    ((a6Idem 5 * f * a6Idem 0 : B6 k) m) = (0, (f (a6e0, 0)).2.toLinearMap a6c •
      (a6c0 m.1 • a6dc + a6cc m.1 • a6d2)) := by
  have hbc := a6_basis_coords (k := k)
  let e := a6Idem (k := k)
  have hI2_eq := a6_I2_eq (k := k)
  have hgen_P0 := a6_gen_P0 (k := k)
  have h_e0_e0 := a6_e0_e0 (k := k)
  have h_dc_e0 := a6_dc_e0 (k := k); have h_dc_a := a6_dc_a (k := k); have h_dc_c := a6_dc_c (k := k)
  change (e 5 * f * e 0) m = _
  rw [hgen_P0 (e 5 * f) m]
  have hfix : (a6e0 : A6 k) • (e 5 * f) (a6e0, 0) = (e 5 * f) (a6e0, 0) := by
    rw [← map_smul]; congr 1; exact Prod.ext h_e0_e0 (by simp)
  have heq : (e 5 * f) (a6e0, 0) = (0, (f (a6e0, 0)).2.toLinearMap a6c • a6dc) := by
    rw [← hfix]; change (a6e0 : A6 k) • e 5 (f (a6e0, 0)) = _
    rw [hI2_eq]; refine Prod.ext (by simp) (dualMod_ext (by
      apply LinearMap.ext; intro y; simp [a6d2, a6db, a6dc, a6_mul_coords, hbc]))
  rw [heq]
  refine Prod.ext (by simp) ?_
  change (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c) •
    ((f (a6e0, 0)).2.toLinearMap a6c • a6dc) = _
  rw [smul_comm]
  congr 1
  rw [add_smul, add_smul, smul_assoc, smul_assoc, smul_assoc, h_dc_e0, h_dc_a, h_dc_c,
    smul_zero, add_zero]

lemma a6_05_char (f : B6 k) (m : M6 k) :
    ((a6Idem 0 * f * a6Idem 5 : B6 k) m) = (a6ca (f (0, a6db)).1 • (m.2.toLinearMap a6b • a6a), 0) := by
  have hbc := a6_basis_coords (k := k)
  let e := a6Idem (k := k)
  have hP0_eq := a6_P0_eq (k := k)
  have hgen_I2 := a6_gen_I2 (k := k)
  have h_b_a := a6_b_a (k := k); have h_e1_a := a6_e1_a (k := k)
  have h_db_e1 := a6_db_e1 (k := k); have h_db_b := a6_db_b (k := k)
  have h_dc_e0 := a6_dc_e0 (k := k); have h_dc_c := a6_dc_c (k := k)
  change (e 0 * f * e 5) m = _
  rw [hgen_I2 (e 0 * f) m]
  have hbb_P0 : ∀ x : M6 k, (a6b : A6 k) • e 0 x = 0 := fun x => by
    rw [hP0_eq x]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
      simp [a6_mul_coords, hbc]
  have hd2 : (e 0 * f) (0, a6d2) = 0 := by
    rw [show ((0, a6d2) : M6 k) = (a6b : A6 k) • ((0, a6db) : M6 k) from Prod.ext (by simp) h_db_b.symm,
      map_smul]
    exact hbb_P0 (f (0, a6db))
  have hdc : (e 0 * f) (0, a6dc) = 0 := by
    have hfix : (a6e0 : A6 k) • (e 0 * f) (0, a6dc) = (e 0 * f) (0, a6dc) := by
      rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_dc_e0
    have hc : (a6c : A6 k) • (e 0 * f) (0, a6dc) = 0 := by
      rw [← map_smul, show (a6c : A6 k) • ((0, a6dc) : M6 k) = (0, a6d2) from Prod.ext (by simp) h_dc_c, hd2]
    have h1eq : (e 0 * f) (0, a6dc) = (a6c0 (f (0, a6dc)).1 • a6e0, 0) := by
      rw [← hfix]; change (a6e0 : A6 k) • e 0 (f (0, a6dc)) = _
      rw [hP0_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
        simp [a6_mul_coords, hbc]
    rw [h1eq] at hc ⊢
    have hval : a6c0 (f (0, a6dc)).1 = 0 := by
      have := congrArg (fun z : M6 k => a6cc z.1) hc
      simpa [a6_mul_coords, hbc] using this
    simp [hval]
  have hdb : (e 0 * f) (0, a6db) = (a6ca (f (0, a6db)).1 • a6a, 0) := by
    have hfix : (a6e1 : A6 k) • (e 0 * f) (0, a6db) = (e 0 * f) (0, a6db) := by
      rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_db_e1
    rw [← hfix]; change (a6e1 : A6 k) • e 0 (f (0, a6db)) = _
    rw [hP0_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
      simp [a6_mul_coords, hbc]
  rw [hdb, hdc, smul_zero, add_zero]
  refine Prod.ext ?_ (by simp)
  change (m.2.toLinearMap a6e2 • a6b + m.2.toLinearMap a6b • a6e1 : A6 k) *
    (a6ca (f (0, a6db)).1 • a6a) = _
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    h_b_a, h_e1_a, smul_zero, smul_zero, zero_add, smul_comm]

lemma a6_050_zero (f g : B6 k) : (a6Idem 0 * f * a6Idem 5) * (a6Idem 5 * g * a6Idem 0) = 0 := by
  have hbc := a6_basis_coords (k := k)
  apply LinearMap.ext; intro m
  change (a6Idem 0 * f * a6Idem 5 : B6 k) ((a6Idem 5 * g * a6Idem 0 : B6 k) m) = 0
  rw [a6_50_char g m, a6_05_char f _]
  refine Prod.ext ?_ rfl
  simp [a6dc, a6d2, hbc]

lemma a6_505_zero (f g : B6 k) : (a6Idem 5 * f * a6Idem 0) * (a6Idem 0 * g * a6Idem 5) = 0 := by
  have hbc := a6_basis_coords (k := k)
  apply LinearMap.ext; intro m
  change (a6Idem 5 * f * a6Idem 0 : B6 k) ((a6Idem 0 * g * a6Idem 5 : B6 k) m) = 0
  rw [a6_05_char g m, a6_50_char f _]
  refine Prod.ext rfl ?_
  simp [hbc]

noncomputable def a6ChiFun : Fin 6 → B6 k → k
  | 0 => fun f => a6c0 (f (a6e0, 0)).1
  | 1 => fun f => a6c1 (f (a6e1, 0)).1
  | 2 => fun f => a6c2 (f (a6e2, 0)).1
  | 3 => fun f => (f (0, a6d0)).2.toLinearMap a6e0
  | 4 => fun f => (f (0, a6da)).2.toLinearMap a6a
  | 5 => fun f => (f (0, a6dc)).2.toLinearMap a6c

lemma a6_diag (i : Fin 6) (f : B6 k) :
    a6Idem i * f * a6Idem i = algebraMap k (B6 k) (a6ChiFun i f) * a6Idem i := by
  let B := B6 k
  let e : Fin 6 → B := a6Idem (k := k)
  let χfun : Fin 6 → B → k := a6ChiFun (k := k)
  have hbc := a6_basis_coords (k := k)
  have hP0_eq : ∀ m : M6 k, e 0 m = (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c, 0) := a6_P0_eq
  have hP1_eq : ∀ m : M6 k, e 1 m = (a6c1 m.1 • a6e1 + a6cb m.1 • a6b, 0) := a6_P1_eq
  have hP2_eq : ∀ m : M6 k, e 2 m = (a6c2 m.1 • a6e2, 0) := a6_P2_eq
  have hI0_eq : ∀ m : M6 k, e 3 m = (0, m.2.toLinearMap a6e0 • a6d0) := a6_I0_eq
  have hI1_eq : ∀ m : M6 k, e 4 m = (0, m.2.toLinearMap a6e1 • a6d1 + m.2.toLinearMap a6a • a6da) := a6_I1_eq
  have hI2_eq : ∀ m : M6 k, e 5 m = (0, m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db + m.2.toLinearMap a6c • a6dc) := a6_I2_eq
  have hgen_P0 : ∀ (g : B) (m : M6 k), (g * e 0) m = ((a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c : A6 k) • g (a6e0, 0)) := a6_gen_P0
  have hgen_P1 : ∀ (g : B) (m : M6 k), (g * e 1) m = ((a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) • g (a6e1, 0)) := a6_gen_P1
  have hgen_P2 : ∀ (g : B) (m : M6 k), (g * e 2) m = a6c2 m.1 • g (a6e2, 0) := a6_gen_P2
  have hgen_I0 : ∀ (g : B) (m : M6 k), (g * e 3) m = m.2.toLinearMap a6e0 • g (0, a6d0) := a6_gen_I0
  have hgen_I1 : ∀ (g : B) (m : M6 k), (g * e 4) m = ((m.2.toLinearMap a6e1 • a6a + m.2.toLinearMap a6a • a6e0 : A6 k) • g (0, a6da)) := a6_gen_I1
  have hgen_I2 : ∀ (g : B) (m : M6 k), (g * e 5) m = ((m.2.toLinearMap a6e2 • a6b + m.2.toLinearMap a6b • a6e1 : A6 k) • g (0, a6db)) + m.2.toLinearMap a6c • g (0, a6dc) := a6_gen_I2
  have h_e0_e0 := a6_e0_e0 (k := k); have h_e1_e1 := a6_e1_e1 (k := k); have h_e2_e2 := a6_e2_e2 (k := k)
  have h_a_e0 := a6_a_e0 (k := k); have h_b_e1 := a6_b_e1 (k := k); have h_c_e0 := a6_c_e0 (k := k)
  have h_da_e0 := a6_da_e0 (k := k); have h_da_a := a6_da_a (k := k)
  have h_db_e1 := a6_db_e1 (k := k); have h_db_b := a6_db_b (k := k)
  have h_dc_e0 := a6_dc_e0 (k := k); have h_dc_c := a6_dc_c (k := k)
  change e i * f * e i = algebraMap k B (χfun i f) * e i
  have hdiag : ∀ (i : Fin 6) (f : B), e i * f * e i = algebraMap k B (χfun i f) * e i := by
    intro i f
    match i with
    | 0 =>
      apply LinearMap.ext; intro m
      rw [hgen_P0 (e 0 * f) m]
      have hfix : (a6e0 : A6 k) • (e 0 * f) (a6e0, 0) = (e 0 * f) (a6e0, 0) := by
        rw [← map_smul]; congr 1; exact Prod.ext h_e0_e0 (by simp)
      have heq : (e 0 * f) (a6e0, 0) = (a6c0 (f (a6e0, 0)).1 • a6e0, 0) := by
        rw [← hfix]; change (a6e0 : A6 k) • e 0 (f (a6e0, 0)) = _
        rw [hP0_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [heq]; change _ = χfun 0 f • e 0 m
      rw [hP0_eq m]
      refine Prod.ext ?_ (by simp)
      change (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c : A6 k) *
        (a6c0 (f (a6e0, 0)).1 • a6e0) = χfun 0 f • (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c)
      simp only [add_mul, smul_mul_assoc, mul_smul_comm, h_e0_e0, h_a_e0, h_c_e0, smul_add,
        smul_comm (a6c0 m.1), smul_comm (a6ca m.1), smul_comm (a6cc m.1), χfun]
      rfl
    | 1 =>
      apply LinearMap.ext; intro m
      rw [hgen_P1 (e 1 * f) m]
      have hfix : (a6e1 : A6 k) • (e 1 * f) (a6e1, 0) = (e 1 * f) (a6e1, 0) := by
        rw [← map_smul]; congr 1; exact Prod.ext h_e1_e1 (by simp)
      have heq : (e 1 * f) (a6e1, 0) = (a6c1 (f (a6e1, 0)).1 • a6e1, 0) := by
        rw [← hfix]; change (a6e1 : A6 k) • e 1 (f (a6e1, 0)) = _
        rw [hP1_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [heq]; change _ = χfun 1 f • e 1 m
      rw [hP1_eq m]
      refine Prod.ext ?_ (by simp)
      change (a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) * (a6c1 (f (a6e1, 0)).1 • a6e1) =
        χfun 1 f • (a6c1 m.1 • a6e1 + a6cb m.1 • a6b)
      simp only [add_mul, smul_mul_assoc, mul_smul_comm, h_e1_e1, h_b_e1, smul_add,
        smul_comm (a6c1 m.1), smul_comm (a6cb m.1), χfun]
      rfl
    | 2 =>
      apply LinearMap.ext; intro m
      rw [hgen_P2 (e 2 * f) m]
      change a6c2 m.1 • e 2 (f (a6e2, 0)) = χfun 2 f • e 2 m
      rw [hP2_eq, hP2_eq]
      refine Prod.ext ?_ (by simp)
      change a6c2 m.1 • (a6c2 (f (a6e2, 0)).1 • a6e2) = a6c2 (f (a6e2, 0)).1 • (a6c2 m.1 • a6e2)
      rw [smul_comm]
    | 3 =>
      apply LinearMap.ext; intro m
      rw [hgen_I0 (e 3 * f) m]
      change m.2.toLinearMap a6e0 • e 3 (f (0, a6d0)) = χfun 3 f • e 3 m
      rw [hI0_eq, hI0_eq]
      refine Prod.ext (by simp) ?_
      change m.2.toLinearMap a6e0 • ((f (0, a6d0)).2.toLinearMap a6e0 • a6d0) =
        (f (0, a6d0)).2.toLinearMap a6e0 • (m.2.toLinearMap a6e0 • a6d0)
      rw [smul_comm]
    | 4 =>
      apply LinearMap.ext; intro m
      rw [hgen_I1 (e 4 * f) m]
      have hfix : (a6e0 : A6 k) • (e 4 * f) (0, a6da) = (e 4 * f) (0, a6da) := by
        rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_da_e0
      have heq : (e 4 * f) (0, a6da) = (0, (f (0, a6da)).2.toLinearMap a6a • a6da) := by
        rw [← hfix]; change (a6e0 : A6 k) • e 4 (f (0, a6da)) = _
        rw [hI1_eq]; refine Prod.ext (by simp) (dualMod_ext (by
          apply LinearMap.ext; intro y; simp [a6d1, a6da, a6_mul_coords, hbc]))
      rw [heq]; change _ = χfun 4 f • e 4 m
      rw [hI1_eq m]
      refine Prod.ext (by simp) ?_
      change (m.2.toLinearMap a6e1 • a6a + m.2.toLinearMap a6a • a6e0) •
        ((f (0, a6da)).2.toLinearMap a6a • a6da) = _
      rw [smul_comm]
      congr 1
      rw [add_smul, smul_assoc, smul_assoc, h_da_a, h_da_e0]
    | 5 =>
      apply LinearMap.ext; intro m
      rw [hgen_I2 (e 5 * f) m]
      have hfix_c : (a6e0 : A6 k) • (e 5 * f) (0, a6dc) = (e 5 * f) (0, a6dc) := by
        rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_dc_e0
      have heq_c : (e 5 * f) (0, a6dc) = (0, (f (0, a6dc)).2.toLinearMap a6c • a6dc) := by
        rw [← hfix_c]; change (a6e0 : A6 k) • e 5 (f (0, a6dc)) = _
        rw [hI2_eq]; refine Prod.ext (by simp) (dualMod_ext (by
          apply LinearMap.ext; intro y; simp [a6d2, a6db, a6dc, a6_mul_coords, hbc]))
      have hfix_b : (a6e1 : A6 k) • (e 5 * f) (0, a6db) = (e 5 * f) (0, a6db) := by
        rw [← map_smul]; congr 1; exact Prod.ext (by simp) h_db_e1
      have heq_b : (e 5 * f) (0, a6db) = (0, (f (0, a6db)).2.toLinearMap a6b • a6db) := by
        rw [← hfix_b]; change (a6e1 : A6 k) • e 5 (f (0, a6db)) = _
        rw [hI2_eq]; refine Prod.ext (by simp) (dualMod_ext (by
          apply LinearMap.ext; intro y; simp [a6d2, a6db, a6dc, a6_mul_coords, hbc]))
      -- Show (f (0, a6db)).2 a6b = (f (0, a6dc)).2 a6c via b • db = d2 = c • dc!
      have hbc_eq : (f (0, a6db)).2.toLinearMap a6b = (f (0, a6dc)).2.toLinearMap a6c := by
        have h1 : (a6b : A6 k) • (e 5 * f) (0, a6db) = (a6c : A6 k) • (e 5 * f) (0, a6dc) := by
          rw [← map_smul, ← map_smul]
          congr 1
          exact Prod.ext (by simp) (h_db_b.trans h_dc_c.symm)
        rw [heq_b, heq_c] at h1
        have h2 := congrArg (fun z : M6 k => z.2.toLinearMap a6e2) h1
        simpa [a6db, a6dc, a6_mul_coords, hbc] using h2
      rw [heq_b, heq_c, hbc_eq]
      change _ = χfun 5 f • e 5 m
      rw [hI2_eq m]
      refine Prod.ext (by simp) ?_
      change (m.2.toLinearMap a6e2 • a6b + m.2.toLinearMap a6b • a6e1) •
        ((f (0, a6dc)).2.toLinearMap a6c • a6db) +
        m.2.toLinearMap a6c • ((f (0, a6dc)).2.toLinearMap a6c • a6dc) = _
      rw [smul_comm (m.2.toLinearMap a6e2 • a6b + m.2.toLinearMap a6b • a6e1),
        smul_comm (m.2.toLinearMap a6c), ← smul_add]
      congr 1
      rw [add_smul, smul_assoc, smul_assoc, h_db_b, h_db_e1]
  exact hdiag i f

lemma a6_e_ne_zero (i : Fin 6) : (a6Idem i : B6 k) ≠ 0 := by
  have hbc := a6_basis_coords (k := k)
  intro hi
  fin_cases i
  · have := congrArg (fun f : B6 k => a6c0 (f (a6e0, 0)).1) hi
    dsimp [a6Idem, a6ProjP] at this; rw [a6_e0_e0] at this; simp [hbc] at this
  · have := congrArg (fun f : B6 k => a6c1 (f (a6e1, 0)).1) hi
    dsimp [a6Idem, a6ProjP] at this; rw [a6_e1_e1] at this; simp [hbc] at this
  · have := congrArg (fun f : B6 k => a6c2 (f (a6e2, 0)).1) hi
    dsimp [a6Idem, a6ProjP] at this; rw [a6_e2_e2] at this; simp [hbc] at this
  · have := congrArg (fun f : B6 k => (f (0, a6d0)).2.toLinearMap a6e0) hi
    dsimp [a6Idem, a6ProjD, a6d0] at this; rw [a6_e0_e0] at this; simp [hbc] at this
  · have := congrArg (fun f : B6 k => (f (0, a6da)).2.toLinearMap a6a) hi
    dsimp [a6Idem, a6ProjD, a6da] at this; rw [a6_e1_a] at this; simp [hbc] at this
  · have := congrArg (fun f : B6 k => (f (0, a6dc)).2.toLinearMap a6c) hi
    dsimp [a6Idem, a6ProjD, a6dc] at this; rw [a6_e2_c] at this; simp [hbc] at this

lemma a6_scalar_inj (i : Fin 6) (c₁ c₂ : k)
    (h : algebraMap k (B6 k) c₁ * a6Idem i = algebraMap k (B6 k) c₂ * a6Idem i) : c₁ = c₂ := by
  by_contra hne
  have h0 : algebraMap k (B6 k) (c₁ - c₂) * a6Idem i = 0 := by
    rw [map_sub, sub_mul, sub_eq_zero]; exact h
  have hinv : algebraMap k (B6 k) (c₁ - c₂)⁻¹ * (algebraMap k (B6 k) (c₁ - c₂) * a6Idem i) = 0 := by
    rw [h0, mul_zero]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul] at hinv
  exact a6_e_ne_zero i hinv

lemma a6_chi_mul (i : Fin 6) (f g : B6 k) : a6ChiFun i (f * g) = a6ChiFun i f * a6ChiFun i g := by
  let B := B6 k; let e := a6Idem (k := k); let level := a6Level; let χfun := a6ChiFun (k := k)
  have he_orth : ∀ u v : Fin 6, e u * e v = if u = v then e u else 0 := a6_e_orth
  have he_sum : ∑ u : Fin 6, e u = 1 := a6_e_sum_B
  have hdiag : ∀ (u : Fin 6) (h : B), e u * h * e u = algebraMap k B (χfun u h) * e u := a6_diag
  have hlower_zero : ∀ (u v : Fin 6), level u < level v → ∀ h : B, e u * h * e v = 0 := a6_lower_zero
  have h050_zero : ∀ u v : B, (e 0 * u * e 5) * (e 5 * v * e 0) = 0 := a6_050_zero
  have h505_zero : ∀ u v : B, (e 5 * u * e 0) * (e 0 * v * e 5) = 0 := a6_505_zero
  apply a6_scalar_inj i
  change algebraMap k B (χfun i (f * g)) * e i = algebraMap k B (χfun i f * χfun i g) * e i
  rw [← hdiag i (f * g), map_mul]
  have hexp : e i * (f * g) * e i = ∑ j : Fin 6, (e i * f * e j) * (e j * g * e i) := by
    calc e i * (f * g) * e i = e i * f * (1 * g) * e i := by simp [mul_assoc]
      _ = e i * f * ((∑ j : Fin 6, e j) * g) * e i := by rw [he_sum]
      _ = ∑ j : Fin 6, e i * f * e j * g * e i := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      _ = ∑ j : Fin 6, (e i * f * e j) * (e j * g * e i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjj : e j * e j = e j := by rw [he_orth j j]; simp
        calc e i * f * e j * g * e i = e i * f * (e j * e j) * g * e i := by rw [hjj]
          _ = (e i * f * e j) * (e j * g * e i) := by simp [mul_assoc]
  rw [hexp, Finset.sum_eq_single i]
  · rw [hdiag i f, hdiag i g]
    have hcomm : e i * algebraMap k B (χfun i g) = algebraMap k B (χfun i g) * e i :=
      (Algebra.commutes (χfun i g) (e i)).symm
    have hii : e i * e i = e i := by rw [he_orth i i]; simp
    calc (algebraMap k B (χfun i f) * e i) * (algebraMap k B (χfun i g) * e i)
        = algebraMap k B (χfun i f) * (e i * algebraMap k B (χfun i g)) * e i := by simp [mul_assoc]
      _ = algebraMap k B (χfun i f) * (algebraMap k B (χfun i g) * e i) * e i := by rw [hcomm]
      _ = algebraMap k B (χfun i f) * algebraMap k B (χfun i g) * (e i * e i) := by simp [mul_assoc]
      _ = algebraMap k B (χfun i f) * algebraMap k B (χfun i g) * e i := by rw [hii]
  · intro j _ hji
    by_cases hlt : level i < level j
    · rw [hlower_zero i j hlt f, zero_mul]
    · by_cases hgt : level j < level i
      · rw [hlower_zero j i hgt g, mul_zero]
      · fin_cases i <;> fin_cases j <;> dsimp [level, a6Level] at hlt hgt <;> try omega
        · exact h050_zero f g
        · exact h505_zero f g
  · intro hi; exact absurd (Finset.mem_univ i) hi

noncomputable def a6Chi (i : Fin 6) : B6 k →+* k where
  toFun := a6ChiFun i
  map_one' := a6_scalar_inj i _ _ (by rw [← a6_diag i 1, mul_one, a6_e_orth i i]; simp)
  map_zero' := a6_scalar_inj i _ _ (by rw [← a6_diag i 0]; simp)
  map_add' f g := a6_scalar_inj i _ _ (by
    rw [← a6_diag i (f + g), mul_add, add_mul, a6_diag i f, a6_diag i g, map_add, add_mul])
  map_mul' := a6_chi_mul i

lemma a6_chi_idem (i j : Fin 6) : a6Chi (k := k) i (a6Idem j) = if i = j then 1 else 0 := by
  apply a6_scalar_inj i
  change algebraMap k (B6 k) (a6ChiFun i (a6Idem j)) * a6Idem i = _
  rw [← a6_diag i (a6Idem j)]
  by_cases hij : i = j
  · subst hij; rw [a6_e_orth i i, if_pos rfl, a6_e_orth i i, if_pos rfl]; simp
  · rw [a6_e_orth i j, if_neg hij, zero_mul, if_neg hij, map_zero, zero_mul]

lemma a6_chi_alg (i : Fin 6) (c : k) : a6Chi (k := k) i (algebraMap k (B6 k) c) = c := by
  apply a6_scalar_inj i
  change algebraMap k (B6 k) (a6ChiFun i (algebraMap k (B6 k) c)) * a6Idem i = _
  rw [← a6_diag i (algebraMap k (B6 k) c), ← Algebra.commutes, mul_assoc, a6_e_orth i i, if_pos rfl]

lemma a6_rad_nilp (xs : List (B6 k)) (hlen : xs.length = 10)
    (hxs : ∀ x ∈ xs, ∀ i : Fin 6, a6Chi i x = 0) : xs.prod = 0 := by
  let B := B6 k; let e := a6Idem (k := k); let level := a6Level; let χ := a6Chi (k := k)
  have he_orth : ∀ u v : Fin 6, e u * e v = if u = v then e u else 0 := a6_e_orth
  have he_sum : ∑ u : Fin 6, e u = 1 := a6_e_sum_B
  have hdiag : ∀ (u : Fin 6) (h : B), e u * h * e u = algebraMap k B (χ u h) * e u := a6_diag
  have hlower_zero : ∀ (u v : Fin 6), level u < level v → ∀ h : B, e u * h * e v = 0 := a6_lower_zero
  have h050_zero : ∀ u v : B, (e 0 * u * e 5) * (e 5 * v * e 0) = 0 := a6_050_zero
  have h505_zero : ∀ u v : B, (e 5 * u * e 0) * (e 0 * v * e 5) = 0 := a6_505_zero
  have hrad2_strict : ∀ f g : B, (∀ t, χ t f = 0) → (∀ t, χ t g = 0) →
      ∀ i j : Fin 6, level i ≤ level j → e i * (f * g) * e j = 0 := by
    intro f g hf hg i j hij
    have hexp : e i * (f * g) * e j = ∑ t : Fin 6, (e i * f * e t) * (e t * g * e j) := by
      calc e i * (f * g) * e j = e i * f * (1 * g) * e j := by simp [mul_assoc]
        _ = e i * f * ((∑ t : Fin 6, e t) * g) * e j := by rw [he_sum]
        _ = ∑ t : Fin 6, e i * f * e t * g * e j := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        _ = ∑ t : Fin 6, (e i * f * e t) * (e t * g * e j) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have htt : e t * e t = e t := by rw [he_orth t t]; simp
          calc e i * f * e t * g * e j = e i * f * (e t * e t) * g * e j := by rw [htt]
            _ = (e i * f * e t) * (e t * g * e j) := by simp [mul_assoc]
    rw [hexp]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : level i < level t
    · rw [hlower_zero i t h1 f, zero_mul]
    · by_cases h2 : level t < level j
      · rw [hlower_zero t j h2 g, mul_zero]
      · by_cases hit : i = t
        · subst hit
          have h0 : e i * f * e i = 0 := by
            rw [hdiag i f, hf i, map_zero, zero_mul]
          rw [h0, zero_mul]
        · by_cases htj : t = j
          · subst htj
            have h0 : e t * g * e t = 0 := by
              rw [hdiag t g, hg t, map_zero, zero_mul]
            rw [h0, mul_zero]
          · fin_cases i <;> fin_cases t <;> fin_cases j <;>
              dsimp [level, a6Level] at hij h1 h2 <;> try omega <;> try contradiction
            · exact h050_zero f g
            · exact h505_zero f g
  have hnilp : ∀ (xs : List B), xs.length = 10 → (∀ x ∈ xs, ∀ i : Fin 6, χ i x = 0) → xs.prod = 0 := by
    -- By induction on k ≤ 5: product of 2*k radical elements kills all (i, j) with level i < level j + k
    have hpow : ∀ (r : ℕ) (xs : List B), xs.length = 2 * r →
        (∀ x ∈ xs, ∀ i : Fin 6, χ i x = 0) →
        ∀ i j : Fin 6, level i < level j + r → e i * xs.prod * e j = 0 := by
      intro r
      induction r with
      | zero =>
        intro xs hlen _ i j hij
        rw [Nat.mul_zero] at hlen
        rw [List.length_eq_zero_iff.mp hlen, List.prod_nil, mul_one, he_orth i j]
        have hne : i ≠ j := fun h => by subst h; omega
        simp [hne]
      | succ r ih =>
        intro xs hlen hxs i j hij
        match xs with
        | a :: b :: rest =>
          have hrest_len : rest.length = 2 * r := by simp at hlen; omega
          have ha : ∀ t, χ t a = 0 := hxs a (by simp)
          have hb : ∀ t, χ t b = 0 := hxs b (by simp)
          have hrest : ∀ x ∈ rest, ∀ t, χ t x = 0 := fun x hx => hxs x (by simp [hx])
          have hprod : (a :: b :: rest).prod = (a * b) * rest.prod := by simp [mul_assoc]
          rw [hprod]
          have hexp : e i * ((a * b) * rest.prod) * e j =
              ∑ t : Fin 6, (e i * (a * b) * e t) * (e t * rest.prod * e j) := by
            calc e i * ((a * b) * rest.prod) * e j
                = e i * (a * b) * ((∑ t : Fin 6, e t) * rest.prod) * e j := by
                  rw [he_sum, one_mul]; simp only [mul_assoc]
              _ = ∑ t : Fin 6, e i * (a * b) * e t * rest.prod * e j := by
                simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              _ = ∑ t : Fin 6, (e i * (a * b) * e t) * (e t * rest.prod * e j) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                have htt : e t * e t = e t := by rw [he_orth t t]; simp
                calc e i * (a * b) * e t * rest.prod * e j
                    = e i * (a * b) * (e t * e t) * rest.prod * e j := by rw [htt]
                  _ = (e i * (a * b) * e t) * (e t * rest.prod * e j) := by simp [mul_assoc]
          rw [hexp]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases h1 : level i ≤ level t
          · rw [hrad2_strict a b ha hb i t h1, zero_mul]
          · rw [ih rest hrest_len hrest t j (by omega), mul_zero]
        | [] => simp at hlen
        | [_] => simp at hlen; omega
    intro xs hlen hxs
    calc xs.prod = 1 * xs.prod * 1 := by simp
      _ = (∑ i : Fin 6, e i) * xs.prod * (∑ j : Fin 6, e j) := by rw [he_sum]
      _ = ∑ i : Fin 6, ∑ j : Fin 6, e i * xs.prod * e j := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        apply hpow 5 xs hlen hxs i j
        fin_cases i <;> fin_cases j <;> dsimp [level, a6Level] <;> omega
  exact hnilp xs hlen hxs

lemma a6_zero_dim (i j : Fin 6) (h0 : ∀ f : B6 k, a6Idem i * f * a6Idem j = 0) :
    letI : Module k (leftIdemProj (a6Idem j : B6 k)) :=
      Module.compHom (leftIdemProj (a6Idem j : B6 k)) (algebraMap k (B6 k))
    Module.finrank k (idemSubmodule k (a6Idem i : B6 k) (leftIdemProj (a6Idem j : B6 k))) = 0 := by
  letI : Module k (leftIdemProj (a6Idem j : B6 k)) :=
    Module.compHom (leftIdemProj (a6Idem j : B6 k)) (algebraMap k (B6 k))
  have hsub : Subsingleton (idemSubmodule k (a6Idem i : B6 k) (leftIdemProj (a6Idem j : B6 k))) := by
    refine ⟨fun x y => ?_⟩
    have hval : ∀ z : idemSubmodule k (a6Idem i : B6 k) (leftIdemProj (a6Idem j : B6 k)), z = 0 := fun z => by
      apply Subtype.ext; apply Subtype.ext
      have h1 : a6Idem i * z.1.1 = z.1.1 := congrArg Subtype.val z.2
      have h2 : z.1.1 * a6Idem j = z.1.1 := z.1.2
      calc z.1.1 = a6Idem i * z.1.1 := h1.symm
        _ = a6Idem i * (z.1.1 * a6Idem j) := by rw [h2]
        _ = a6Idem i * z.1.1 * a6Idem j := (mul_assoc _ _ _).symm
        _ = 0 := h0 z.1.1
    rw [hval x, hval y]
  exact Module.finrank_zero_of_subsingleton

lemma a6_one_dim (i j : Fin 6) (g0 : B6 k) (hg0_ne : g0 ≠ 0)
    (hgi : a6Idem i * g0 = g0) (hgj : g0 * a6Idem j = g0)
    (hspan : ∀ f : B6 k, ∃ c : k, a6Idem i * f * a6Idem j = algebraMap k (B6 k) c * g0) :
    letI : Module k (leftIdemProj (a6Idem j : B6 k)) :=
      Module.compHom (leftIdemProj (a6Idem j : B6 k)) (algebraMap k (B6 k))
    Module.finrank k (idemSubmodule k (a6Idem i : B6 k) (leftIdemProj (a6Idem j : B6 k))) = 1 := by
  letI : Module k (leftIdemProj (a6Idem j : B6 k)) :=
    Module.compHom (leftIdemProj (a6Idem j : B6 k)) (algebraMap k (B6 k))
  let W := idemSubmodule k (a6Idem i : B6 k) (leftIdemProj (a6Idem j : B6 k))
  let toW : k →ₗ[k] W :=
    { toFun := fun c =>
        ⟨⟨algebraMap k (B6 k) c * g0, by show (algebraMap k (B6 k) c * g0) * a6Idem j = _; rw [mul_assoc, hgj]⟩,
         Subtype.ext (by
           change a6Idem i * (algebraMap k (B6 k) c * g0) = algebraMap k (B6 k) c * g0
           rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hgi])⟩
      map_add' := fun c₁ c₂ => Subtype.ext (Subtype.ext (by
        change algebraMap k (B6 k) (c₁ + c₂) * g0 = algebraMap k (B6 k) c₁ * g0 + algebraMap k (B6 k) c₂ * g0
        rw [map_add, add_mul]))
      map_smul' := fun s c => Subtype.ext (Subtype.ext (by
        change algebraMap k (B6 k) (s * c) * g0 = algebraMap k (B6 k) s * (algebraMap k (B6 k) c * g0)
        rw [map_mul, mul_assoc])) }
  let equivK : k ≃ₗ[k] W :=
    LinearEquiv.ofBijective toW
      ⟨fun c₁ c₂ heq => by
        by_contra hne
        have h0 : algebraMap k (B6 k) (c₁ - c₂) * g0 = 0 := by
          have hval := congrArg (fun z : W => z.1.1) heq
          change algebraMap k (B6 k) c₁ * g0 = algebraMap k (B6 k) c₂ * g0 at hval
          rw [map_sub, sub_mul, sub_eq_zero]; exact hval
        have hinv : algebraMap k (B6 k) (c₁ - c₂)⁻¹ * (algebraMap k (B6 k) (c₁ - c₂) * g0) = 0 := by
          rw [h0, mul_zero]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul] at hinv
        exact hg0_ne hinv,
       fun ⟨⟨f, hfj⟩, hfi⟩ => by
        obtain ⟨c, hc⟩ := hspan f
        refine ⟨c, Subtype.ext (Subtype.ext ?_)⟩
        change algebraMap k (B6 k) c * g0 = f
        rw [← hc]
        have h1 : a6Idem i * f = f := congrArg Subtype.val hfi
        rw [h1, hfj]⟩
  rw [← equivK.finrank_eq, Module.finrank_self]

lemma a6_col_eq_0 :
    letI : Module k (leftIdemProj (a6Idem 0 : B6 k)) :=
      Module.compHom (leftIdemProj (a6Idem 0 : B6 k)) (algebraMap k (B6 k))
    Module.finrank k (idemSubmodule k (a6Idem 0 : B6 k) (leftIdemProj (a6Idem 0 : B6 k))) =
    Module.finrank k (idemSubmodule k (a6Idem 5 : B6 k) (leftIdemProj (a6Idem 0 : B6 k))) := by
  let B := B6 k; let e : Fin 6 → B := a6Idem (k := k); let χfun : Fin 6 → B → k := a6ChiFun (k := k)
  have hbc := a6_basis_coords (k := k)
  have he_orth : ∀ u v : Fin 6, e u * e v = if u = v then e u else 0 := a6_e_orth
  have he_ne_zero : ∀ u : Fin 6, e u ≠ 0 := a6_e_ne_zero
  have hdiag : ∀ (u : Fin 6) (f : B), e u * f * e u = algebraMap k B (χfun u f) * e u := a6_diag
  have h50_char : ∀ (f : B) (m : M6 k),
      (e 5 * f * e 0) m = (0, (f (a6e0, 0)).2.toLinearMap a6c • (a6c0 m.1 • a6dc + a6cc m.1 • a6d2)) := a6_50_char
  have hP0_eq : ∀ m : M6 k, e 0 m = (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c, 0) := a6_P0_eq
  have hI2_eq : ∀ m : M6 k, e 5 m =
      (0, m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db + m.2.toLinearMap a6c • a6dc) := a6_I2_eq
  have hone_dim := a6_one_dim (k := k) (j := 0)
  letI : Module k (leftIdemProj (e 0)) := Module.compHom (leftIdemProj (e 0)) (algebraMap k B)
  have hL : Module.finrank k (idemSubmodule k (e 0) (leftIdemProj (e 0))) = 1 :=
    hone_dim 0 (e 0) (he_ne_zero 0) (by rw [he_orth 0 0]; simp) (by rw [he_orth 0 0]; simp)
      (fun f => ⟨χfun 0 f, hdiag 0 f⟩)
  let g50 : B :=
    { toFun := fun m => (0, a6c0 m.1 • a6dc + a6cc m.1 • a6d2)
      map_add' := fun m₁ m₂ => Prod.ext (by simp) (by
        change a6c0 (m₁.1 + m₂.1) • a6dc + a6cc (m₁.1 + m₂.1) • a6d2 =
          (a6c0 m₁.1 • a6dc + a6cc m₁.1 • a6d2) + (a6c0 m₂.1 • a6dc + a6cc m₂.1 • a6d2)
        simp only [map_add, add_smul]; abel)
      map_smul' := fun r m => Prod.ext (by simp) (by
        apply dualMod_ext; apply LinearMap.ext; intro y
        change a6c0 (r * m.1) * a6cc y + a6cc (r * m.1) * a6c2 y =
          a6c0 m.1 * a6cc (y * r) + a6cc m.1 * a6c2 (y * r)
        simp only [a6_mul_coords]; ring) }
  have hg50_ne : g50 ≠ 0 := fun h0 => by
    have := congrArg (fun f : B => (f (a6e0, 0)).2.toLinearMap a6c) h0
    change a6c0 (a6e0 : A6 k) * a6cc a6c + a6cc a6e0 * a6c2 a6c = 0 at this
    simp [hbc] at this
  have hg50_5 : e 5 * g50 = g50 := by
    apply LinearMap.ext; intro m
    change e 5 (0, a6c0 m.1 • a6dc + a6cc m.1 • a6d2) = (0, a6c0 m.1 • a6dc + a6cc m.1 • a6d2)
    rw [hI2_eq]; refine Prod.ext rfl ?_
    simp only [dualMod_add_apply, dualMod_ksmul_apply, a6dc, a6d2, hbc, mul_one, mul_zero,
      add_zero, zero_add, zero_smul]
    abel
  have hg50_0 : g50 * e 0 = g50 := by
    apply LinearMap.ext; intro m
    change g50 (e 0 m) = (0, a6c0 m.1 • a6dc + a6cc m.1 • a6d2)
    rw [hP0_eq m]; refine Prod.ext rfl ?_
    change a6c0 (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c) • a6dc +
      a6cc (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c) • a6d2 = _
    simp [hbc]
  have hR : Module.finrank k (idemSubmodule k (e 5) (leftIdemProj (e 0))) = 1 :=
    hone_dim 5 g50 hg50_ne hg50_5 hg50_0 fun f => by
      refine ⟨(f (a6e0, 0)).2.toLinearMap a6c, ?_⟩
      apply LinearMap.ext; intro m
      rw [h50_char f m]
      refine Prod.ext (by change (0 : A6 k) = _ • (0 : A6 k); rw [smul_zero]) rfl
  rw [hL, hR]

lemma a6_col_eq_1 :
    letI : Module k (leftIdemProj (a6Idem 1 : B6 k)) :=
      Module.compHom (leftIdemProj (a6Idem 1 : B6 k)) (algebraMap k (B6 k))
    Module.finrank k (idemSubmodule k (a6Idem 0 : B6 k) (leftIdemProj (a6Idem 1 : B6 k))) =
    Module.finrank k (idemSubmodule k (a6Idem 5 : B6 k) (leftIdemProj (a6Idem 1 : B6 k))) := by
  let B := B6 k; let e : Fin 6 → B := a6Idem (k := k)
  have hbc := a6_basis_coords (k := k)
  have hP0_eq : ∀ m : M6 k, e 0 m = (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c, 0) := a6_P0_eq
  have hP1_eq : ∀ m : M6 k, e 1 m = (a6c1 m.1 • a6e1 + a6cb m.1 • a6b, 0) := a6_P1_eq
  have hI2_eq : ∀ m : M6 k, e 5 m =
      (0, m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db + m.2.toLinearMap a6c • a6dc) := a6_I2_eq
  have hgen_P1 : ∀ (g : B) (m : M6 k), (g * e 1) m = ((a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) • g (a6e1, 0)) := a6_gen_P1
  have h_e1_e1 := a6_e1_e1 (k := k); have h_e1_a := a6_e1_a (k := k); have h_b_a := a6_b_a (k := k)
  have h_db_e1 := a6_db_e1 (k := k); have h_db_b := a6_db_b (k := k)
  have hone_dim := a6_one_dim (k := k) (j := 1)
  letI : Module k (leftIdemProj (e 1)) := Module.compHom (leftIdemProj (e 1)) (algebraMap k B)
  let g01 : B :=
    { toFun := fun m => (a6c1 m.1 • a6a, 0)
      map_add' := fun m₁ m₂ => Prod.ext (by
        change a6c1 (m₁.1 + m₂.1) • a6a = a6c1 m₁.1 • a6a + a6c1 m₂.1 • a6a
        rw [map_add, add_smul]) (by simp)
      map_smul' := fun r m => Prod.ext (by
        change a6c1 (r * m.1) • a6a = r * (a6c1 m.1 • a6a)
        apply a6_ext <;> simp [a6_mul_coords, hbc] <;> ring) (by simp) }
  have hg01_ne : g01 ≠ 0 := fun h0 => by
    have := congrArg (fun f : B => a6ca (f (a6e1, 0)).1) h0
    change a6ca (a6c1 a6e1 • a6a) = 0 at this
    simp [hbc] at this
  have hg01_0 : e 0 * g01 = g01 := by
    apply LinearMap.ext; intro m
    change e 0 (a6c1 m.1 • a6a, 0) = (a6c1 m.1 • a6a, 0)
    rw [hP0_eq]; refine Prod.ext ?_ rfl; simp [hbc]
  have hg01_1 : g01 * e 1 = g01 := by
    apply LinearMap.ext; intro m
    change g01 (e 1 m) = (a6c1 m.1 • a6a, 0)
    rw [hP1_eq]; refine Prod.ext ?_ rfl
    change a6c1 (a6c1 m.1 • a6e1 + a6cb m.1 • a6b) • a6a = _
    simp [hbc]
  have hL : Module.finrank k (idemSubmodule k (e 0) (leftIdemProj (e 1))) = 1 :=
    hone_dim 0 g01 hg01_ne hg01_0 hg01_1 fun f => by
      refine ⟨a6ca (f (a6e1, 0)).1, ?_⟩
      apply LinearMap.ext; intro m
      rw [hgen_P1 (e 0 * f) m]
      have hfix : (a6e1 : A6 k) • (e 0 * f) (a6e1, 0) = (e 0 * f) (a6e1, 0) := by
        rw [← map_smul]; congr 1; exact Prod.ext h_e1_e1 (by simp)
      have heq : (e 0 * f) (a6e1, 0) = (a6ca (f (a6e1, 0)).1 • a6a, 0) := by
        rw [← hfix]; change (a6e1 : A6 k) • e 0 (f (a6e1, 0)) = _
        rw [hP0_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [heq]; refine Prod.ext ?_ (by change (0 : DualMod k (A6 k)) = _ • (0 : DualMod k (A6 k)); rw [smul_zero])
      change (a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) * (a6ca (f (a6e1, 0)).1 • a6a) =
        a6ca (f (a6e1, 0)).1 • (a6c1 m.1 • a6a)
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        h_e1_a, h_b_a, smul_zero, smul_zero, add_zero, smul_comm]
  let g51 : B :=
    { toFun := fun m => (0, a6c1 m.1 • a6db + a6cb m.1 • a6d2)
      map_add' := fun m₁ m₂ => Prod.ext (by simp) (by
        change a6c1 (m₁.1 + m₂.1) • a6db + a6cb (m₁.1 + m₂.1) • a6d2 =
          (a6c1 m₁.1 • a6db + a6cb m₁.1 • a6d2) + (a6c1 m₂.1 • a6db + a6cb m₂.1 • a6d2)
        simp only [map_add, add_smul]; abel)
      map_smul' := fun r m => Prod.ext (by simp) (by
        apply dualMod_ext; apply LinearMap.ext; intro y
        change a6c1 (r * m.1) * a6cb y + a6cb (r * m.1) * a6c2 y =
          a6c1 m.1 * a6cb (y * r) + a6cb m.1 * a6c2 (y * r)
        simp only [a6_mul_coords]; ring) }
  have hg51_ne : g51 ≠ 0 := fun h0 => by
    have := congrArg (fun f : B => (f (a6e1, 0)).2.toLinearMap a6b) h0
    change a6c1 (a6e1 : A6 k) * a6cb a6b + a6cb a6e1 * a6c2 a6b = 0 at this
    simp [hbc] at this
  have hg51_5 : e 5 * g51 = g51 := by
    apply LinearMap.ext; intro m
    change e 5 (0, a6c1 m.1 • a6db + a6cb m.1 • a6d2) = (0, a6c1 m.1 • a6db + a6cb m.1 • a6d2)
    rw [hI2_eq]; refine Prod.ext rfl ?_
    simp only [dualMod_add_apply, dualMod_ksmul_apply, a6db, a6d2, hbc, mul_one, mul_zero,
      add_zero, zero_add, zero_smul]
    abel
  have hg51_1 : g51 * e 1 = g51 := by
    apply LinearMap.ext; intro m
    change g51 (e 1 m) = (0, a6c1 m.1 • a6db + a6cb m.1 • a6d2)
    rw [hP1_eq]; refine Prod.ext rfl ?_
    change a6c1 (a6c1 m.1 • a6e1 + a6cb m.1 • a6b) • a6db +
      a6cb (a6c1 m.1 • a6e1 + a6cb m.1 • a6b) • a6d2 = _
    simp [hbc]
  have hR : Module.finrank k (idemSubmodule k (e 5) (leftIdemProj (e 1))) = 1 :=
    hone_dim 5 g51 hg51_ne hg51_5 hg51_1 fun f => by
      refine ⟨(f (a6e1, 0)).2.toLinearMap a6b, ?_⟩
      apply LinearMap.ext; intro m
      rw [hgen_P1 (e 5 * f) m]
      have hfix : (a6e1 : A6 k) • (e 5 * f) (a6e1, 0) = (e 5 * f) (a6e1, 0) := by
        rw [← map_smul]; congr 1; exact Prod.ext h_e1_e1 (by simp)
      have heq : (e 5 * f) (a6e1, 0) = (0, (f (a6e1, 0)).2.toLinearMap a6b • a6db) := by
        rw [← hfix]; change (a6e1 : A6 k) • e 5 (f (a6e1, 0)) = _
        rw [hI2_eq]; refine Prod.ext (by simp) (dualMod_ext (by
          apply LinearMap.ext; intro y; simp [a6d2, a6db, a6dc, a6_mul_coords, hbc]))
      rw [heq]; refine Prod.ext (by change (a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) • (0 : A6 k) = (_ : k) • (0 : A6 k); rw [smul_zero, smul_zero]) ?_
      change (a6c1 m.1 • a6e1 + a6cb m.1 • a6b : A6 k) • ((f (a6e1, 0)).2.toLinearMap a6b • a6db) =
        (f (a6e1, 0)).2.toLinearMap a6b • (a6c1 m.1 • a6db + a6cb m.1 • a6d2)
      rw [smul_comm]
      congr 1
      rw [add_smul, smul_assoc, smul_assoc, h_db_e1, h_db_b]
  rw [hL, hR]

lemma a6_col_eq_2 :
    letI : Module k (leftIdemProj (a6Idem 2 : B6 k)) :=
      Module.compHom (leftIdemProj (a6Idem 2 : B6 k)) (algebraMap k (B6 k))
    Module.finrank k (idemSubmodule k (a6Idem 0 : B6 k) (leftIdemProj (a6Idem 2 : B6 k))) =
    Module.finrank k (idemSubmodule k (a6Idem 5 : B6 k) (leftIdemProj (a6Idem 2 : B6 k))) := by
  let B := B6 k; let e : Fin 6 → B := a6Idem (k := k)
  have hbc := a6_basis_coords (k := k)
  have hP0_eq : ∀ m : M6 k, e 0 m = (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c, 0) := a6_P0_eq
  have hP2_eq : ∀ m : M6 k, e 2 m = (a6c2 m.1 • a6e2, 0) := a6_P2_eq
  have hI2_eq : ∀ m : M6 k, e 5 m =
      (0, m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db + m.2.toLinearMap a6c • a6dc) := a6_I2_eq
  have hgen_P2 : ∀ (g : B) (m : M6 k), (g * e 2) m = a6c2 m.1 • g (a6e2, 0) := a6_gen_P2
  have h_e2_e2 := a6_e2_e2 (k := k)
  have hone_dim := a6_one_dim (k := k) (j := 2)
  letI : Module k (leftIdemProj (e 2)) := Module.compHom (leftIdemProj (e 2)) (algebraMap k B)
  let g02 : B :=
    { toFun := fun m => (a6c2 m.1 • a6c, 0)
      map_add' := fun m₁ m₂ => Prod.ext (by
        change a6c2 (m₁.1 + m₂.1) • a6c = a6c2 m₁.1 • a6c + a6c2 m₂.1 • a6c
        rw [map_add, add_smul]) (by simp)
      map_smul' := fun r m => Prod.ext (by
        change a6c2 (r * m.1) • a6c = r * (a6c2 m.1 • a6c)
        apply a6_ext <;> simp [a6_mul_coords, hbc] <;> ring) (by simp) }
  have hg02_ne : g02 ≠ 0 := fun h0 => by
    have := congrArg (fun f : B => a6cc (f (a6e2, 0)).1) h0
    change a6cc (a6c2 a6e2 • a6c) = 0 at this
    simp [hbc] at this
  have hg02_0 : e 0 * g02 = g02 := by
    apply LinearMap.ext; intro m
    change e 0 (a6c2 m.1 • a6c, 0) = (a6c2 m.1 • a6c, 0)
    rw [hP0_eq]; refine Prod.ext ?_ rfl; simp [hbc]
  have hg02_2 : g02 * e 2 = g02 := by
    apply LinearMap.ext; intro m
    change g02 (e 2 m) = (a6c2 m.1 • a6c, 0)
    rw [hP2_eq]; refine Prod.ext ?_ rfl
    change a6c2 (a6c2 m.1 • a6e2) • a6c = _
    simp [hbc]
  have hL : Module.finrank k (idemSubmodule k (e 0) (leftIdemProj (e 2))) = 1 :=
    hone_dim 0 g02 hg02_ne hg02_0 hg02_2 fun f => by
      refine ⟨a6cc (f (a6e2, 0)).1, ?_⟩
      apply LinearMap.ext; intro m
      rw [hgen_P2 (e 0 * f) m]
      have hfix : (a6e2 : A6 k) • (e 0 * f) (a6e2, 0) = (e 0 * f) (a6e2, 0) := by
        rw [← map_smul]; congr 1; exact Prod.ext h_e2_e2 (by simp)
      have heq : (e 0 * f) (a6e2, 0) = (a6cc (f (a6e2, 0)).1 • a6c, 0) := by
        rw [← hfix]; change (a6e2 : A6 k) • e 0 (f (a6e2, 0)) = _
        rw [hP0_eq]; refine Prod.ext (a6_ext ?_ ?_ ?_ ?_ ?_ ?_) (by simp) <;>
          simp [a6_mul_coords, hbc]
      rw [heq]; refine Prod.ext ?_ (by change a6c2 m.1 • (0 : DualMod k (A6 k)) = (_ : k) • (0 : DualMod k (A6 k)); rw [smul_zero, smul_zero])
      change a6c2 m.1 • (a6cc (f (a6e2, 0)).1 • a6c) = a6cc (f (a6e2, 0)).1 • (a6c2 m.1 • a6c)
      rw [smul_comm]
  let g52 : B :=
    { toFun := fun m => (0, a6c2 m.1 • a6d2)
      map_add' := fun m₁ m₂ => Prod.ext (by simp) (by
        change a6c2 (m₁.1 + m₂.1) • a6d2 = a6c2 m₁.1 • a6d2 + a6c2 m₂.1 • a6d2
        rw [map_add, add_smul])
      map_smul' := fun r m => Prod.ext (by simp) (by
        apply dualMod_ext; apply LinearMap.ext; intro y
        change a6c2 (r * m.1) * a6c2 y = a6c2 m.1 * a6c2 (y * r)
        simp only [a6_mul_coords]; ring) }
  have hg52_ne : g52 ≠ 0 := fun h0 => by
    have := congrArg (fun f : B => (f (a6e2, 0)).2.toLinearMap a6e2) h0
    change a6c2 (a6e2 : A6 k) * a6c2 a6e2 = 0 at this
    simp [hbc] at this
  have hg52_5 : e 5 * g52 = g52 := by
    apply LinearMap.ext; intro m
    change e 5 (0, a6c2 m.1 • a6d2) = (0, a6c2 m.1 • a6d2)
    rw [hI2_eq]; refine Prod.ext rfl ?_
    simp [a6d2, hbc]
  have hg52_2 : g52 * e 2 = g52 := by
    apply LinearMap.ext; intro m
    change g52 (e 2 m) = (0, a6c2 m.1 • a6d2)
    rw [hP2_eq]; refine Prod.ext rfl ?_
    change a6c2 (a6c2 m.1 • a6e2) • a6d2 = _
    simp [hbc]
  have hR : Module.finrank k (idemSubmodule k (e 5) (leftIdemProj (e 2))) = 1 :=
    hone_dim 5 g52 hg52_ne hg52_5 hg52_2 fun f => by
      refine ⟨(f (a6e2, 0)).2.toLinearMap a6e2, ?_⟩
      apply LinearMap.ext; intro m
      rw [hgen_P2 (e 5 * f) m]
      have hfix : (a6e2 : A6 k) • (e 5 * f) (a6e2, 0) = (e 5 * f) (a6e2, 0) := by
        rw [← map_smul]; congr 1; exact Prod.ext h_e2_e2 (by simp)
      have heq : (e 5 * f) (a6e2, 0) = (0, (f (a6e2, 0)).2.toLinearMap a6e2 • a6d2) := by
        rw [← hfix]; change (a6e2 : A6 k) • e 5 (f (a6e2, 0)) = _
        rw [hI2_eq]; refine Prod.ext (by simp) (dualMod_ext (by
          apply LinearMap.ext; intro y; simp [a6d2, a6db, a6dc, a6_mul_coords, hbc]))
      rw [heq]; refine Prod.ext (by change a6c2 m.1 • (0 : A6 k) = (_ : k) • (0 : A6 k); rw [smul_zero, smul_zero]) ?_
      change a6c2 m.1 • ((f (a6e2, 0)).2.toLinearMap a6e2 • a6d2) =
        (f (a6e2, 0)).2.toLinearMap a6e2 • (a6c2 m.1 • a6d2)
      rw [smul_comm]
  rw [hL, hR]

lemma a6_col_eq_5 :
    letI : Module k (leftIdemProj (a6Idem 5 : B6 k)) :=
      Module.compHom (leftIdemProj (a6Idem 5 : B6 k)) (algebraMap k (B6 k))
    Module.finrank k (idemSubmodule k (a6Idem 0 : B6 k) (leftIdemProj (a6Idem 5 : B6 k))) =
    Module.finrank k (idemSubmodule k (a6Idem 5 : B6 k) (leftIdemProj (a6Idem 5 : B6 k))) := by
  let B := B6 k; let e : Fin 6 → B := a6Idem (k := k); let χfun : Fin 6 → B → k := a6ChiFun (k := k)
  have hbc := a6_basis_coords (k := k)
  have he_orth : ∀ u v : Fin 6, e u * e v = if u = v then e u else 0 := a6_e_orth
  have he_ne_zero : ∀ u : Fin 6, e u ≠ 0 := a6_e_ne_zero
  have hdiag : ∀ (u : Fin 6) (f : B), e u * f * e u = algebraMap k B (χfun u f) * e u := a6_diag
  have h05_char : ∀ (f : B) (m : M6 k),
      (e 0 * f * e 5) m = (a6ca (f (0, a6db)).1 • (m.2.toLinearMap a6b • a6a), 0) := a6_05_char
  have hP0_eq : ∀ m : M6 k, e 0 m = (a6c0 m.1 • a6e0 + a6ca m.1 • a6a + a6cc m.1 • a6c, 0) := a6_P0_eq
  have hI2_eq : ∀ m : M6 k, e 5 m =
      (0, m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db + m.2.toLinearMap a6c • a6dc) := a6_I2_eq
  have hone_dim := a6_one_dim (k := k) (j := 5)
  letI : Module k (leftIdemProj (e 5)) := Module.compHom (leftIdemProj (e 5)) (algebraMap k B)
  let g05 : B :=
    { toFun := fun m => (m.2.toLinearMap a6b • a6a, 0)
      map_add' := fun m₁ m₂ => Prod.ext (by
        change (m₁.2.toLinearMap a6b + m₂.2.toLinearMap a6b) • a6a =
          m₁.2.toLinearMap a6b • a6a + m₂.2.toLinearMap a6b • a6a
        rw [add_smul]) (by simp)
      map_smul' := fun r m => Prod.ext (by
        change m.2.toLinearMap (a6b * r) • a6a = r * (m.2.toLinearMap a6b • a6a)
        have hbr : a6b * r = a6c1 r • a6b := by apply a6_ext <;> simp [a6_mul_coords, hbc]
        rw [hbr, map_smul, smul_eq_mul]
        apply a6_ext <;> simp [a6_mul_coords, hbc] <;> ring) (by simp) }
  have hg05_ne : g05 ≠ 0 := fun h0 => by
    have := congrArg (fun f : B => a6ca (f (0, a6db)).1) h0
    change a6ca (a6cb a6b • a6a) = 0 at this
    simp [hbc] at this
  have hg05_0 : e 0 * g05 = g05 := by
    apply LinearMap.ext; intro m
    change e 0 (m.2.toLinearMap a6b • a6a, 0) = (m.2.toLinearMap a6b • a6a, 0)
    rw [hP0_eq]; refine Prod.ext ?_ rfl; simp [hbc]
  have hg05_5 : g05 * e 5 = g05 := by
    apply LinearMap.ext; intro m
    change g05 (e 5 m) = (m.2.toLinearMap a6b • a6a, 0)
    rw [hI2_eq]; refine Prod.ext ?_ rfl
    change ((m.2.toLinearMap a6e2 • a6d2 + m.2.toLinearMap a6b • a6db +
      m.2.toLinearMap a6c • a6dc : DualMod k (A6 k)).toLinearMap a6b) • a6a = _
    simp [a6d2, a6db, a6dc, hbc]
  have hL : Module.finrank k (idemSubmodule k (e 0) (leftIdemProj (e 5))) = 1 :=
    hone_dim 0 g05 hg05_ne hg05_0 hg05_5 fun f => by
      refine ⟨a6ca (f (0, a6db)).1, ?_⟩
      apply LinearMap.ext; intro m
      rw [h05_char f m]
      refine Prod.ext rfl (by change (0 : DualMod k (A6 k)) = _ • (0 : DualMod k (A6 k)); rw [smul_zero])
  have hR : Module.finrank k (idemSubmodule k (e 5) (leftIdemProj (e 5))) = 1 :=
    hone_dim 5 (e 5) (he_ne_zero 5) (by rw [he_orth 5 5]; simp) (by rw [he_orth 5 5]; simp)
      (fun f => ⟨χfun 5 f, hdiag 5 f⟩)
  rw [hL, hR]

lemma a6_col_eq (j : Fin 6) :
    letI : Module k (leftIdemProj (a6Idem j : B6 k)) :=
      Module.compHom (leftIdemProj (a6Idem j : B6 k)) (algebraMap k (B6 k))
    Module.finrank k (idemSubmodule k (a6Idem 0 : B6 k) (leftIdemProj (a6Idem j : B6 k))) =
    Module.finrank k (idemSubmodule k (a6Idem 5 : B6 k) (leftIdemProj (a6Idem j : B6 k))) := by
  match j with
  | 0 => exact a6_col_eq_0
  | 1 => exact a6_col_eq_1
  | 2 => exact a6_col_eq_2
  | 3 =>
    rw [a6_zero_dim 0 3 (a6_lower_zero 0 3 (by decide)),
        a6_zero_dim 5 3 (a6_lower_zero 5 3 (by decide))]
  | 4 =>
    rw [a6_zero_dim 0 4 (a6_lower_zero 0 4 (by decide)),
        a6_zero_dim 5 4 (a6_lower_zero 5 4 (by decide))]
  | 5 => exact a6_col_eq_5

lemma finrank_idemSubmodule_pi {k B : Type} [Field k] [Ring B] [Algebra k B]
    [Module.Finite k B] (e : B) (he : e * e = e)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y : ι → Type) [∀ a, AddCommGroup (Y a)] [∀ a, Module B (Y a)] [∀ a, Module.Finite B (Y a)] :
    letI : Module k (∀ a : ι, Y a) := Module.compHom (∀ a : ι, Y a) (algebraMap k B)
    Module.finrank k (idemSubmodule k e (∀ a : ι, Y a)) =
      ∑ a : ι, (letI : Module k (Y a) := Module.compHom (Y a) (algebraMap k B)
                Module.finrank k (idemSubmodule k e (Y a))) := by
  have hsub : ∀ (s : Finset ι),
      letI : Module k (∀ a : s, Y a.1) := Module.compHom (∀ a : s, Y a.1) (algebraMap k B)
      Module.finrank k (idemSubmodule k e (∀ a : s, Y a.1)) =
        ∑ a ∈ s, (letI : Module k (Y a) := Module.compHom (Y a) (algebraMap k B)
                  Module.finrank k (idemSubmodule k e (Y a))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      let _ : Module k (∀ a : (∅ : Finset ι), Y a.1) :=
        Module.compHom (∀ a : (∅ : Finset ι), Y a.1) (algebraMap k B)
      have _ : Subsingleton (idemSubmodule k e (∀ a : (∅ : Finset ι), Y a.1)) :=
        ⟨fun x y => Subtype.ext (funext fun a => absurd a.2 (Finset.notMem_empty a.1))⟩
      exact Module.finrank_zero_of_subsingleton
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ← ih]
      let f : Y a →ₗ[B] (∀ x : (insert a s : Finset ι), Y x.1) :=
        { toFun := fun y x => if h : x.1 = a then Eq.ndrec (motive := Y) y h.symm else 0
          map_add' := fun y₁ y₂ => by
            funext ⟨x1, hx1⟩
            dsimp only [Pi.add_apply]
            split_ifs with h
            · subst h; rfl
            · simp
          map_smul' := fun r y => by
            funext ⟨x1, hx1⟩
            dsimp only [RingHom.id_apply, Pi.smul_apply]
            split_ifs with h
            · subst h; rfl
            · simp }
      let g : (∀ x : (insert a s : Finset ι), Y x.1) →ₗ[B] (∀ x : s, Y x.1) :=
        { toFun := fun v x => v ⟨x.1, Finset.mem_insert_of_mem x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hf : Function.Injective f := fun y₁ y₂ h => by
        have h1 := congrArg (fun v : ∀ x : (insert a s : Finset ι), Y x.1 =>
          v ⟨a, Finset.mem_insert_self a s⟩) h
        dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at h1
        rw [dif_pos rfl, dif_pos rfl] at h1
        exact h1
      have hg : Function.Surjective g := fun v => by
        refine ⟨fun x => if h : x.1 ∈ s then v ⟨x.1, h⟩ else 0, ?_⟩
        funext x
        dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_pos x.2]
      have hfg : LinearMap.range f = LinearMap.ker g := by
        ext v
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨y, rfl⟩
          funext x
          have hne : x.1 ≠ a := fun h => ha (h ▸ x.2)
          simp [f, g, hne]
        · intro hv
          refine ⟨v ⟨a, Finset.mem_insert_self a s⟩, ?_⟩
          funext x
          dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h
          · rcases x with ⟨x1, hx1⟩; dsimp only at h ⊢; subst h; rfl
          · have hxs : x.1 ∈ s := (Finset.mem_insert.mp x.2).resolve_left h
            exact (congrArg (fun w : ∀ z : s, Y z.1 => w ⟨x.1, hxs⟩) hv).symm
      exact finrank_idemSubmodule_shortExact (k := k) e he f g hf hg hfg
  let equivAll : (∀ a : ι, Y a) ≃ₗ[B] (∀ a : (Finset.univ : Finset ι), Y a.1) :=
    { toFun := fun v a => v a.1
      invFun := fun v a => v ⟨a, Finset.mem_univ a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let _ : Module k (∀ a : ι, Y a) := Module.compHom (∀ a : ι, Y a) (algebraMap k B)
  let _ : Module k (∀ a : (Finset.univ : Finset ι), Y a.1) :=
    Module.compHom (∀ a : (Finset.univ : Finset ι), Y a.1) (algebraMap k B)
  let equivIdem : idemSubmodule k e (∀ a : ι, Y a) ≃ₗ[k]
      idemSubmodule k e (∀ a : (Finset.univ : Finset ι), Y a.1) :=
    { toFun := fun x => ⟨equivAll x.1, by
        change e • equivAll x.1 = equivAll x.1; rw [← map_smul, x.2]⟩
      invFun := fun y => ⟨equivAll.symm y.1, by
        change e • equivAll.symm y.1 = equivAll.symm y.1; rw [← map_smul, y.2]⟩
      left_inv := fun x => Subtype.ext (equivAll.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (equivAll.apply_symm_apply y.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun c x => Subtype.ext (map_smul equivAll (algebraMap k B c) x.1) }
  rw [equivIdem.finrank_eq, hsub Finset.univ]

lemma finrank_idemSubmodule_of_equiv_pi {k B : Type} [Field k] [Ring B] [Algebra k B]
    [Module.Finite k B] {m : ℕ} (e : Fin m → B) (i₁ i₂ : Fin m)
    (he₁ : e i₁ * e i₁ = e i₁) (he₂ : e i₂ * e i₂ = e i₂)
    (hcol : ∀ j : Fin m,
      letI : Module k (leftIdemProj (e j)) := Module.compHom (leftIdemProj (e j)) (algebraMap k B)
      Module.finrank k (idemSubmodule k (e i₁) (leftIdemProj (e j))) =
      Module.finrank k (idemSubmodule k (e i₂) (leftIdemProj (e j))))
    {Q : Type} [AddCommGroup Q] [Module B Q] (mult : Fin m → ℕ)
    (eQ : Q ≃ₗ[B] (∀ j : Fin m, Fin (mult j) → leftIdemProj (e j))) :
    letI : Module k Q := Module.compHom Q (algebraMap k B)
    Module.finrank k (idemSubmodule k (e i₁) Q) =
    Module.finrank k (idemSubmodule k (e i₂) Q) := by
  have _ : IsNoetherianRing B := isNoetherianRing_of_finite_k (k := k)
  have _ : ∀ j : Fin m, Module.Finite B (leftIdemProj (e j)) :=
    fun j => Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (leftIdemProj (e j)))
  let P := ∀ j : Fin m, Fin (mult j) → leftIdemProj (e j)
  let _ : Module k Q := Module.compHom Q (algebraMap k B)
  let _ : Module k P := Module.compHom P (algebraMap k B)
  have hcalc : ∀ (i : Fin m) (hei : e i * e i = e i),
      Module.finrank k (idemSubmodule k (e i) Q) =
        ∑ j : Fin m, mult j *
          (letI : Module k (leftIdemProj (e j)) :=
            Module.compHom (leftIdemProj (e j)) (algebraMap k B)
           Module.finrank k (idemSubmodule k (e i) (leftIdemProj (e j)))) := by
    intro i hei
    let equivI : idemSubmodule k (e i) Q ≃ₗ[k] idemSubmodule k (e i) P :=
      { toFun := fun q => ⟨eQ q.1, by
          change e i • eQ q.1 = eQ q.1; rw [← map_smul, q.2]⟩
        invFun := fun p => ⟨eQ.symm p.1, by
          change e i • eQ.symm p.1 = eQ.symm p.1; rw [← map_smul, p.2]⟩
        left_inv := fun q => Subtype.ext (eQ.symm_apply_apply q.1)
        right_inv := fun p => Subtype.ext (eQ.apply_symm_apply p.1)
        map_add' := fun _ _ => Subtype.ext (map_add eQ _ _)
        map_smul' := fun c q => Subtype.ext (map_smul eQ (algebraMap k B c) q.1) }
    rw [equivI.finrank_eq]
    rw [finrank_idemSubmodule_pi (k := k) (B := B) (e i) hei
      (fun j : Fin m => Fin (mult j) → leftIdemProj (e j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [finrank_idemSubmodule_pi (k := k) (B := B) (e i) hei
      (fun _ : Fin (mult j) => leftIdemProj (e j))]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hcalc i₁ he₁, hcalc i₂ he₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcol j]

theorem result2a_A6 (k : Type) [Field k] :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Quiver.{0} V)
      (_ : ∀ i j : V, Fintype (i ⟶ j)),
      IsAcyclicQuiver V ∧
      ∃ (I : TwoSidedIdeal (PathAlgebra k V)),
        IsAdmissibleIdeal I ∧
        ¬ HasFiniteGlobalDim
          (Module.End I.ringCon.Quotient
            (I.ringCon.Quotient × DualMod k I.ringCon.Quotient)) := by
  refine ⟨Q6V, inferInstance, inferInstance, inferInstance, inferInstance,
    q6_isAcyclic, I6 k, I6_isAdmissible k, ?_⟩
  let B := B6 k
  haveI : @Module.Finite k B _ _ (a6BAlg k).toModule := a6_B6_finite_k
  let e : Fin 6 → B := a6Idem (k := k)
  let χ : Fin 6 → (B →+* k) := a6Chi (k := k)
  have he_orth : ∀ i j : Fin 6, e i * e j = if i = j then e i else 0 := a6_e_orth
  have he_sum : ∑ i : Fin 6, e i = 1 := a6_e_sum_B
  have hdiag : ∀ (i : Fin 6) (f : B), e i * f * e i = algebraMap k B (χ i f) * e i := a6_diag
  have hχ_idem : ∀ i j : Fin 6, χ i (e j) = if i = j then 1 else 0 := a6_chi_idem
  have hχ_alg : ∀ (i : Fin 6) (c : k), χ i (algebraMap k B c) = c := a6_chi_alg
  have hnilp : ∀ (xs : List B), xs.length = 10 → (∀ x ∈ xs, ∀ i : Fin 6, χ i x = 0) → xs.prod = 0 := a6_rad_nilp
  have hcol_eq : ∀ j : Fin 6,
      letI : Module k (leftIdemProj (e j)) := Module.compHom (leftIdemProj (e j)) (algebraMap k B)
      Module.finrank k (idemSubmodule k (e 0) (leftIdemProj (e j))) =
      Module.finrank k (idemSubmodule k (e 5) (leftIdemProj (e j))) := a6_col_eq
  -- Hence every f.g. projective B-module Q satisfies finrank k (e 0 • Q) = finrank k (e 5 • Q)
  have hproj_eq : ∀ (Q : Type) [AddCommGroup Q] [Module B Q] [Module.Finite B Q]
      [Module.Projective B Q],
      letI : Module k Q := Module.compHom Q (algebraMap k B)
      Module.finrank k (idemSubmodule k (e 0) Q) =
      Module.finrank k (idemSubmodule k (e 5) Q) := by
    intro Q _ _ _ _
    obtain ⟨mult, ⟨eQ⟩⟩ := @fg_projective_decomp_of_nilpotent_rad k B _ _ (a6BAlg k)
      a6_B6_finite_k 6 e he_orth he_sum χ hdiag hχ_idem hχ_alg 10 hnilp Q _ _ _ _
    exact @finrank_idemSubmodule_of_equiv_pi k B _ _ (a6BAlg k) a6_B6_finite_k 6 e 0 5
      (by rw [he_orth 0 0]; simp) (by rw [he_orth 5 5]; simp)
      hcol_eq Q _ _ mult eQ
  -- Apply pdim_invariant_finrank_eq to the 1-dimensional simple B-module S0 via χ 0
  let S0 : Type := ULift.{0} k
  letI : AddCommGroup S0 := inferInstanceAs (AddCommGroup (ULift k))
  letI : Module B S0 :=
    { smul := fun b s => ⟨χ 0 b * s.down⟩
      one_smul := fun s => congrArg ULift.up (by simp [map_one])
      mul_smul := fun b₁ b₂ s => congrArg ULift.up (by
        change χ 0 (b₁ * b₂) * s.down = χ 0 b₁ * (χ 0 b₂ * s.down)
        rw [map_mul, mul_assoc])
      smul_zero := fun b => congrArg ULift.up (mul_zero (χ 0 b))
      smul_add := fun b s₁ s₂ => congrArg ULift.up (mul_add (χ 0 b) s₁.down s₂.down)
      add_smul := fun b₁ b₂ s => congrArg ULift.up (by
        change χ 0 (b₁ + b₂) * s.down = χ 0 b₁ * s.down + χ 0 b₂ * s.down
        rw [map_add, add_mul])
      zero_smul := fun s => congrArg ULift.up (by rw [map_zero, zero_mul]) }
  have hS0_fin : Module.Finite B S0 := by
    refine ⟨⟨{⟨1⟩}, ?_⟩⟩
    rw [eq_top_iff]
    intro s _
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨algebraMap k B s.down, congrArg ULift.up ?_⟩
    change χ 0 (algebraMap k B s.down) * 1 = s.down
    rw [hχ_alg 0, mul_one]
  intro ⟨n, hn⟩
  have hEq := @pdim_invariant_finrank_eq k B _ _ (a6BAlg k) a6_B6_finite_k (e 0) (e 5)
    (by rw [he_orth 0 0]; simp) (by rw [he_orth 5 5]; simp) hproj_eq n S0 _ _ hS0_fin (hn (ModuleCat.of B S0))
  letI : Module k S0 := Module.compHom S0 (algebraMap k B)
  have heq0 : idemSubmodule k (e 0) S0 ≃ₗ[k] k :=
    { toFun := fun s => s.1.down
      invFun := fun c => ⟨⟨c⟩, congrArg ULift.up (by
        change χ 0 (e 0) * c = c; rw [hχ_idem 0 0]; simp)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c s => by
        change χ 0 (algebraMap k B c) * s.1.down = c * s.1.down
        rw [hχ_alg 0] }
  have hfr0 : Module.finrank k (idemSubmodule k (e 0) S0) = 1 := by
    rw [heq0.finrank_eq, Module.finrank_self]
  have hsub5 : Subsingleton (idemSubmodule k (e 5) S0) := by
    refine ⟨fun x y => ?_⟩
    have h0 : ∀ z : idemSubmodule k (e 5) S0, z = 0 := fun z => by
      apply Subtype.ext; apply congrArg ULift.up
      have hz := congrArg ULift.down z.2
      change χ 0 (e 5) * z.1.down = z.1.down at hz
      rw [hχ_idem 0 5] at hz
      simpa using hz.symm
    rw [h0 x, h0 y]
  have hfr5 : Module.finrank k (idemSubmodule k (e 5) S0) = 0 := Module.finrank_zero_of_subsingleton
  rw [hfr0, hfr5] at hEq
  exact one_ne_zero hEq

end A6EndAlg

end Result2aA6

/-! ### Section 4: Result 2b (Q2 Positive — Hereditary Acyclic Path Algebra kQ with M = A ⊕ D(A)) -/

section Result2bHereditary

section AcyclicQuiverCombinatorics

variable {V : Type} [Quiver.{0} V]

def pathVerts : ∀ {a b : V}, Quiver.Path a b → List V
  | a, _, .nil => [a]
  | _, b, .cons p _ => b :: pathVerts p

lemma pathVerts_length {a b : V} (p : Quiver.Path a b) :
    (pathVerts p).length = p.length + 1 := by
  induction p with
  | nil => simp [pathVerts]
  | cons p _ ih => simp [pathVerts, ih]

lemma path_split_at_vertex {a b : V} (p : Quiver.Path a b) {v : V} (hv : v ∈ pathVerts p) :
    ∃ (q₁ : Quiver.Path a v) (q₂ : Quiver.Path v b), q₁.length + q₂.length = p.length := by
  induction p with
  | nil =>
    rw [pathVerts, List.mem_singleton] at hv
    subst hv
    exact ⟨.nil, .nil, rfl⟩
  | cons p e ih =>
    rw [pathVerts, List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨p.cons e, .nil, by simp⟩
    · obtain ⟨q₁, q₂, hlen⟩ := ih hmem
      exact ⟨q₁, q₂.cons e, by simp; omega⟩

lemma pathVerts_nodup (hacyc : IsAcyclicQuiver V) {a b : V} (p : Quiver.Path a b) :
    (pathVerts p).Nodup := by
  induction p with
  | nil => simp [pathVerts]
  | cons p e ih =>
    rw [pathVerts, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih⟩
    obtain ⟨_, q₂, _⟩ := path_split_at_vertex p hmem
    have h0 := hacyc _ (q₂.cons e)
    simp at h0

lemma path_length_lt_card [Fintype V] [DecidableEq V] (hacyc : IsAcyclicQuiver V)
    {a b : V} (p : Quiver.Path a b) : p.length < Fintype.card V := by
  have hle : (pathVerts p).length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup (pathVerts_nodup hacyc p)]
    exact Finset.card_le_univ _
  rw [pathVerts_length] at hle
  omega

lemma path_self_eq_nil (hacyc : IsAcyclicQuiver V) {a : V} (p : Quiver.Path a a) :
    p = Quiver.Path.nil := by
  cases p with
  | nil => rfl
  | cons q e =>
    have h0 := hacyc a (q.cons e)
    simp at h0

/-- Every finite acyclic quiver admits a topological vertex ordering `σ : Fin |V| ≃ V` such
that every arrow `σ i ⟶ σ j` satisfies `i < j`. -/
lemma exists_topological_order [Fintype V] [DecidableEq V] (hacyc : IsAcyclicQuiver V) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), Nonempty (σ i ⟶ σ j) → i < j := by
  classical
  by_cases hne : Nonempty V
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne
    let S : V → Finset ℕ := fun v =>
      (Finset.range (Fintype.card V)).filter (fun L => ∃ (u : V) (p : Quiver.Path u v), p.length = L)
    have hS_ne : ∀ v : V, (S v).Nonempty := fun v =>
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpos, ⟨v, .nil, rfl⟩⟩⟩
    let depth : V → ℕ := fun v => (S v).max' (hS_ne v)
    have hdepth_lt : ∀ {u v : V}, Nonempty (u ⟶ v) → depth u < depth v := by
      rintro u v ⟨e⟩
      have hmem : depth u ∈ S u := Finset.max'_mem (S u) (hS_ne u)
      rcases (Finset.mem_filter.mp hmem).2 with ⟨w, p, hp⟩
      have hlen : (p.cons e).length = depth u + 1 := by simp [hp]
      have hlt : depth u + 1 < Fintype.card V := hlen ▸ path_length_lt_card hacyc (p.cons e)
      have hmem' : depth u + 1 ∈ S v :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨w, p.cons e, hlen⟩⟩
      have hle : depth u + 1 ≤ depth v := Finset.le_max' (S v) _ hmem'
      omega
    let e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let π : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (fun i => depth (e0 i))
    let σ : Fin (Fintype.card V) ≃ V := π.trans e0
    refine ⟨σ, fun i j he => ?_⟩
    have hlt : depth (σ i) < depth (σ j) := hdepth_lt he
    have hmono : Monotone (fun idx => depth (σ idx)) := Tuple.monotone_sort (fun idx => depth (e0 idx))
    by_contra hnot
    have hji : j ≤ i := not_lt.mp hnot
    have hle : depth (σ j) ≤ depth (σ i) := hmono hji
    omega
  · haveI : IsEmpty V := not_nonempty_iff.mp hne
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    let σ : Fin (Fintype.card V) ≃ V :=
      (Equiv.cast (congrArg Fin hcard)).trans (Equiv.equivOfIsEmpty (Fin 0) V)
    exact ⟨σ, fun i => (IsEmpty.false (σ i)).elim⟩

lemma topOrder_path_le {n : ℕ} {σ : Fin n ≃ V}
    (hσ : ∀ i j : Fin n, Nonempty (σ i ⟶ σ j) → i < j)
    {i j : Fin n} (p : Quiver.Path (σ i) (σ j)) : i ≤ j := by
  generalize htarget : σ j = t at p
  induction p generalizing j with
  | nil =>
    have hij : i = j := σ.injective htarget.symm
    exact le_of_eq hij
  | cons q e ih =>
    subst htarget
    rename_i mid
    let m : Fin n := σ.symm mid
    have hm : σ m = mid := σ.apply_symm_apply mid
    have him : i ≤ m := ih hm
    have hmj : m < j := hσ m j ⟨hm.symm ▸ e⟩
    exact le_of_lt (lt_of_le_of_lt him hmj)

lemma vertexIdem_mul_mul_vertexIdem_eq_zero {k : Type} [Field k] [Fintype V] [DecidableEq V]
    {n : ℕ} {σ : Fin n ≃ V} (hσ : ∀ i j : Fin n, Nonempty (σ i ⟶ σ j) → i < j)
    {i j : Fin n} (hij : i < j) (a : PathAlgebra k V) :
    vertexIdem k (σ i) * a * vertexIdem k (σ j) = 0 := by
  rw [toFinsupp_eq_sum_pathBasis a, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, vertexIdem_mul_pathBasis]
  split_ifs with h1
  · rw [pathBasis_mul_vertexIdem]
    split_ifs with h2
    · rcases p with ⟨u, v, q⟩
      dsimp only at h1 h2
      subst h1; subst h2
      have hle : j ≤ i := topOrder_path_le hσ q
      exact absurd hle (not_le.mpr hij)
    · simp
  · simp

lemma vertexIdem_mul_mul_vertexIdem_diag {k : Type} [Field k] [Fintype V] [DecidableEq V]
    (hacyc : IsAcyclicQuiver V) (v : V) (a : PathAlgebra k V) :
    vertexIdem k v * a * vertexIdem k v =
      a.toFinsupp ⟨v, v, Quiver.Path.nil⟩ • vertexIdem k v := by
  classical
  let p0 : QuiverPath V := ⟨v, v, Quiver.Path.nil⟩
  have hterm : ∀ p : QuiverPath V,
      vertexIdem k v * (a.toFinsupp p • pathBasis k p) * vertexIdem k v =
        if p = p0 then a.toFinsupp p0 • vertexIdem k v else 0 := fun p => by
    rw [mul_smul_comm, vertexIdem_mul_pathBasis]
    by_cases h1 : p.2.1 = v
    · rw [if_pos h1, smul_mul_assoc, pathBasis_mul_vertexIdem]
      by_cases h2 : v = p.1
      · rw [if_pos h2]
        rcases p with ⟨u, w, q⟩
        dsimp only at h1 h2
        subst h1; subst h2
        have hq : q = Quiver.Path.nil := path_self_eq_nil hacyc q
        subst hq
        simp [p0, vertexIdem]
      · rw [if_neg h2, smul_zero, if_neg (fun h => h2 (by rw [h]))]
    · rw [if_neg h1, smul_zero, zero_mul, if_neg (fun h => h1 (by rw [h]))]
  conv_lhs => rw [toFinsupp_eq_sum_pathBasis a]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm]
  by_cases hmem : p0 ∈ a.toFinsupp.support
  · rw [Finset.sum_eq_single p0]
    · rw [if_pos rfl]
    · intro p _ hp; simp [hp]
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hmem, zero_smul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hne : p ≠ p0 := fun h => hmem (h ▸ hp)
    simp [hne]

/-- Structurally recursive helper splitting a nonempty path into its first arrow and suffix. -/
def pathSplitFirstAux {a d : V} :
    ∀ {b c : V}, Quiver.Path a b → (b ⟶ c) → Quiver.Path c d →
      Σ x : V, (a ⟶ x) × Quiver.Path x d
  | _, _, .nil, e, acc => ⟨_, e, acc⟩
  | _, _, .cons q e', e, acc => pathSplitFirstAux q e' (e.toPath.comp acc)

lemma pathSplitFirstAux_comp {a b c d : V} (p : Quiver.Path a b) (e : b ⟶ c)
    (acc : Quiver.Path c d) :
    (pathSplitFirstAux p e acc).2.1.toPath.comp (pathSplitFirstAux p e acc).2.2 =
      (p.cons e).comp acc := by
  induction p generalizing c with
  | nil => rfl
  | cons q e' ih =>
    change (pathSplitFirstAux q e' (e.toPath.comp acc)).2.1.toPath.comp
      (pathSplitFirstAux q e' (e.toPath.comp acc)).2.2 = ((q.cons e').cons e).comp acc
    rw [ih e' (e.toPath.comp acc)]
    change ((q.cons e').comp (e.toPath.comp acc)) = (((q.cons e').comp e.toPath).comp acc)
    rw [Quiver.Path.comp_assoc]

lemma pathSplitFirstAux_toPath_comp {a b c d f : V} (e : a ⟶ b) (q : Quiver.Path b c)
    (e' : c ⟶ d) (acc : Quiver.Path d f) :
    pathSplitFirstAux (e.toPath.comp q) e' acc = ⟨b, e, (q.cons e').comp acc⟩ := by
  induction q generalizing d with
  | nil => rfl
  | cons q' e'' ih =>
    change pathSplitFirstAux (e.toPath.comp q') e'' (e'.toPath.comp acc) =
      ⟨b, e, ((q'.cons e'').cons e').comp acc⟩
    rw [ih e'' (e'.toPath.comp acc)]
    congr 2
    change (q'.cons e'').comp (e'.toPath.comp acc) = ((q'.cons e'').comp e'.toPath).comp acc
    rw [Quiver.Path.comp_assoc]

/-- Split a nonempty quiver path into its first arrow and remaining subpath. -/
def pathSplitFirst {a : V} :
    ∀ {c : V} (p : Quiver.Path a c), p.length ≠ 0 →
      Σ b : V, (a ⟶ b) × Quiver.Path b c
  | _, .nil, h => absurd rfl h
  | _, .cons q e, _ => pathSplitFirstAux q e .nil

lemma pathSplitFirst_comp {a c : V} (p : Quiver.Path a c) (hp : p.length ≠ 0) :
    (pathSplitFirst p hp).2.1.toPath.comp (pathSplitFirst p hp).2.2 = p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons q e => exact pathSplitFirstAux_comp q e .nil

lemma pathSplitFirst_length {a c : V} (p : Quiver.Path a c) (hp : p.length ≠ 0) :
    (pathSplitFirst p hp).2.2.length + 1 = p.length := by
  have hlen := congrArg Quiver.Path.length (pathSplitFirst_comp p hp)
  rw [Quiver.Path.length_comp] at hlen
  simp [Quiver.Hom.toPath] at hlen
  omega

lemma pathSplitFirst_toPath_comp {a b c : V} (e : a ⟶ b) (q : Quiver.Path b c) :
    pathSplitFirst (e.toPath.comp q) (by
      rw [Quiver.Path.length_comp]
      simp [Quiver.Hom.toPath]) = ⟨b, e, q⟩ := by
  cases q with
  | nil => rfl
  | cons q' e' => exact pathSplitFirstAux_toPath_comp e q' e' .nil

lemma pathSplitFirst_eq_of_eq {a b c : V} {p : Quiver.Path a c} {hp : p.length ≠ 0}
    {e : a ⟶ b} {q : Quiver.Path b c} (h : p = e.toPath.comp q) :
    pathSplitFirst p hp = ⟨b, e, q⟩ := by
  subst h
  exact pathSplitFirst_toPath_comp e q

lemma toFinsupp_mul_arrowElem_eq {k : Type} [Field k] [Fintype V] [DecidableEq V]
    (x : PathAlgebra k V) {a b c : V} (e : a ⟶ b) (q : Quiver.Path b c) :
    (x * arrowElem k e).toFinsupp ⟨a, c, e.toPath.comp q⟩ = x.toFinsupp ⟨b, c, q⟩ := by
  classical
  have hx : x * arrowElem k e =
      ∑ r ∈ x.toFinsupp.support, (x.toFinsupp r • pathBasis k r) * arrowElem k e := by
    conv_lhs => rw [toFinsupp_eq_sum_pathBasis x]
    exact Finset.sum_mul _ _ _
  rw [hx, toFinsupp_sum]
  simp only [Finsupp.finsetSum_apply]
  let r0 : QuiverPath V := ⟨b, c, q⟩
  have hterm : ∀ r : QuiverPath V,
      ((x.toFinsupp r • pathBasis k r) * arrowElem k e).toFinsupp ⟨a, c, e.toPath.comp q⟩ =
        if r = r0 then x.toFinsupp r0 else 0 := fun r => by
    rw [smul_mul_assoc, arrowElem, pathBasis_mul]
    rcases r with ⟨u, v, s⟩
    simp only [pathMul]
    by_cases h1 : b = u
    · subst u
      rw [dif_pos rfl]
      simp only [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply, Finsupp.single_apply,
        smul_eq_mul]
      by_cases heq : (⟨a, v, e.toPath.comp s⟩ : QuiverPath V) = ⟨a, c, e.toPath.comp q⟩
      · have hv : v = c := congrArg (fun p : QuiverPath V => p.2.1) heq
        subst hv
        have hp : e.toPath.comp s = e.toPath.comp q := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
        have hlen_ne : ∀ {x y : V} (e0 : x ⟶ b) (t : Quiver.Path b y), (e0.toPath.comp t).length ≠ 0 := by
          intro x y e0 t; rw [Quiver.Path.length_comp]; simp [Quiver.Hom.toPath]
        have hsp : pathSplitFirst (e.toPath.comp s) (hlen_ne e s) =
            pathSplitFirst (e.toPath.comp q) (hlen_ne e q) := by congr 1
        rw [pathSplitFirst_toPath_comp, pathSplitFirst_toPath_comp] at hsp
        have hsq : s = q := congrArg (fun z => z.2) (eq_of_heq (Sigma.mk.inj hsp).2)
        subst hsq
        rw [if_pos rfl, mul_one, if_pos rfl]
      · have hne : (⟨b, v, s⟩ : QuiverPath V) ≠ r0 := fun h => by
          have hv : v = c := congrArg (fun p : QuiverPath V => p.2.1) h
          subst hv
          have hs : s = q := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
          subst hs
          exact heq rfl
        rw [if_neg heq, mul_zero, if_neg hne]
    · rw [dif_neg h1]
      have hne : (⟨u, v, s⟩ : QuiverPath V) ≠ r0 := fun h => h1 (congrArg Sigma.fst h).symm
      rw [if_neg hne]; simp
  simp_rw [hterm]
  by_cases hmem : r0 ∈ x.toFinsupp.support
  · rw [Finset.sum_eq_single r0]
    · rw [if_pos rfl]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd hmem h
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hne : r ≠ r0 := fun h => hmem (h ▸ hr)
    simp [hne]

lemma toFinsupp_mul_arrowElem_ne {k : Type} [Field k] [Fintype V] [DecidableEq V]
    (x : PathAlgebra k V) {a b : V} (e : a ⟶ b) (p : QuiverPath V)
    (hne : ∀ (c : V) (q : Quiver.Path b c), p ≠ ⟨a, c, e.toPath.comp q⟩) :
    (x * arrowElem k e).toFinsupp p = 0 := by
  classical
  have hx : x * arrowElem k e =
      ∑ r ∈ x.toFinsupp.support, (x.toFinsupp r • pathBasis k r) * arrowElem k e := by
    conv_lhs => rw [toFinsupp_eq_sum_pathBasis x]
    exact Finset.sum_mul _ _ _
  rw [hx, toFinsupp_sum]
  simp only [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [smul_mul_assoc, arrowElem, pathBasis_mul]
  rcases r with ⟨u, v, s⟩
  simp only [pathMul]
  split_ifs with h1
  · subst h1
    rw [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (hne v s), smul_zero]
  · simp

lemma arrowElem_mul_vertexIdem {k : Type} [Field k] [DecidableEq V] {a b : V} (e : a ⟶ b) :
    arrowElem k e * vertexIdem k a = arrowElem k e := by
  rw [arrowElem, pathBasis_mul_vertexIdem]; simp

lemma vertexIdem_mul_arrowElem {k : Type} [Field k] [DecidableEq V] {a b : V} (e : a ⟶ b) :
    vertexIdem k b * arrowElem k e = arrowElem k e := by
  rw [arrowElem, vertexIdem_mul_pathBasis]; simp

end AcyclicQuiverCombinatorics

section HereditaryPathAlgebra

variable {k V : Type} [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ i j : V, Fintype (i ⟶ j)]

omit [∀ i j : V, Fintype (i ⟶ j)] in
/-- Any finite product of direct sums of vertex projectives `A e_v` is projective over `A = kQ`. -/
lemma projective_pi_finsupp_leftIdemProj {X : Type} [Fintype X] [DecidableEq X]
    (ι : X → Type) (v_of : X → V) :
    Module.Projective (PathAlgebra k V)
      (∀ x : X, ι x →₀ leftIdemProj (vertexIdem k (v_of x))) := by
  classical
  let A := PathAlgebra k V
  let P := ∀ x : X, ι x →₀ leftIdemProj (vertexIdem k (v_of x))
  let F := (Σ x : X, ι x) →₀ A
  let sect : P →ₗ[A] F :=
    { toFun := fun f => ∑ x : X, (f x).sum fun α a => Finsupp.single ⟨x, α⟩ a.1
      map_add' := fun f₁ f₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _)
          (fun _ _ _ => Finsupp.single_add _ _ _)
      map_smul' := fun r f => by
        simp only [RingHom.id_apply]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hrf : (r • f) x = r • f x := rfl
        rw [hrf, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
        rw [Finset.sum_subset (Finsupp.support_smul (b := r) (g := f x))]
        · refine Finset.sum_congr rfl fun α _ => ?_
          change Finsupp.single (⟨x, α⟩ : Σ y, ι y) (r * (f x α).1) =
            r • Finsupp.single (⟨x, α⟩ : Σ y, ι y) (f x α).1
          rw [Finsupp.smul_single]; rfl
        · intro α _ hα
          have h0 : (r • f x) α = 0 := Finsupp.notMem_support_iff.mp hα
          rw [h0]; simp }
  let retr : F →ₗ[A] P :=
    { toFun := fun g x => g.sum fun p a =>
        if h : p.1 = x then
          Finsupp.single (h ▸ p.2) ⟨a * vertexIdem k (v_of x), by
            show (a * vertexIdem k (v_of x)) * vertexIdem k (v_of x) = a * vertexIdem k (v_of x)
            rw [mul_assoc, vertexIdem_mul_self]⟩
        else 0
      map_add' := fun g₁ g₂ => by
        funext x
        exact Finsupp.sum_add_index'
          (fun p => by split_ifs <;> simp)
          (fun p a b => by
            split_ifs with h
            · rw [← Finsupp.single_add]; congr 1; apply Subtype.ext; exact add_mul a b _
            · simp)
      map_smul' := fun r g => by
        funext x
        dsimp only [RingHom.id_apply]
        rw [Pi.smul_apply, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
        rw [Finset.sum_subset (Finsupp.support_smul (b := r) (g := g))]
        · refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs with h
          · rw [Finsupp.smul_single]; congr 1; apply Subtype.ext; exact mul_assoc r (g p) _
          · simp
        · intro p _ hp
          have h0 : (r • g) p = 0 := Finsupp.notMem_support_iff.mp hp
          rw [h0]
          split_ifs <;> simp }
  have hri : retr.comp sect = LinearMap.id := by
    apply LinearMap.ext; intro f
    funext x
    ext α
    change (retr (sect f) x α).1 = (f x α).1
    have hsect : sect f = ∑ y : X, (f y).sum fun β a => Finsupp.single ⟨y, β⟩ a.1 := rfl
    rw [hsect, map_sum]
    have happ : ∀ (h : X → P), (∑ y : X, h y) x α = ∑ y : X, h y x α := fun h => by
      rw [Finset.sum_apply, Finsupp.finsetSum_apply]
    have hretr_single : ∀ (y : X) (β : ι y) (a : A),
        (retr (Finsupp.single ⟨y, β⟩ a) x α).1 =
          if h : y = x then
            if h ▸ β = α then a * vertexIdem k (v_of x) else 0
          else 0 := fun y β a => by
      dsimp only [retr, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finsupp.sum_single_index (by split_ifs <;> simp)]
      split_ifs with h1 h2
      · subst h2; simp [Finsupp.single_eq_same]
      · simp [Finsupp.single_eq_of_ne (Ne.symm h2)]
      · simp
    rw [happ, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single x]
    · rw [Finsupp.sum, map_sum]
      have happ2 : ∀ (h : ι x → P), (∑ β ∈ (f x).support, h β) x α =
          ∑ β ∈ (f x).support, h β x α := fun h => by
        rw [Finset.sum_apply, Finsupp.finsetSum_apply]
      rw [happ2, AddSubmonoidClass.coe_finsetSum]
      by_cases hα : α ∈ (f x).support
      · rw [Finset.sum_eq_single α]
        · rw [hretr_single x α (f x α).1, dif_pos rfl, if_pos rfl]
          exact (f x α).2
        · intro β _ hβα
          rw [hretr_single x β (f x β).1, dif_pos rfl, if_neg hβα]
        · intro h; exact absurd hα h
      · rw [Finsupp.notMem_support_iff.mp hα]
        refine Finset.sum_eq_zero fun β hβ => ?_
        have hβα : β ≠ α := fun h => hα (h ▸ hβ)
        rw [hretr_single x β (f x β).1, dif_pos rfl, if_neg hβα]
    · intro y _ hyx
      rw [Finsupp.sum, map_sum]
      have happ2 : ∀ (h : ι y → P), (∑ β ∈ (f y).support, h β) x α =
          ∑ β ∈ (f y).support, h β x α := fun h => by
        rw [Finset.sum_apply, Finsupp.finsetSum_apply]
      rw [happ2, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [hretr_single y β (f y β).1, dif_neg hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  exact Module.Projective.of_split sect retr hri

/-- Extract length-`L + 1` paths starting with arrow `e : a ⟶ b`, stripping `e`. -/
noncomputable def extractPathTerm (L : ℕ) {a b : V} (e : a ⟶ b) :
    QuiverPath V → k → PathAlgebra k V
  | ⟨pa, pc, pq⟩, c =>
    letI := Classical.propDecidable
    if h : pa = a ∧ pq.length = L + 1 then
      match pathSplitFirst pq (by rw [h.2]; exact Nat.succ_ne_zero L) with
      | ⟨b', e', r'⟩ =>
        if hsp : b' = b ∧ HEq e' e then
          c • pathBasis k ⟨b, pc, hsp.1 ▸ r'⟩
        else 0
    else 0

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma extractPathTerm_mul_vertexIdem (L : ℕ) {a b : V} (e : a ⟶ b) (p : QuiverPath V) (c : k) :
    extractPathTerm (k := k) (V := V) L e p c * vertexIdem k b =
      extractPathTerm (k := k) (V := V) L e p c := by
  classical
  rcases p with ⟨pa, pc, pq⟩
  dsimp only [extractPathTerm]
  split_ifs with h hsp
  · rw [smul_mul_assoc, pathBasis_mul_vertexIdem]; simp
  · exact zero_mul _
  · exact zero_mul _

noncomputable def extractIdemProj (L : ℕ) {a b : V} (e : a ⟶ b)
    (x : leftIdemProj (vertexIdem k a)) : leftIdemProj (vertexIdem k b) :=
  ⟨∑ p ∈ x.1.toFinsupp.support, extractPathTerm (k := k) (V := V) L e p (x.1.toFinsupp p), by
    show (∑ p ∈ x.1.toFinsupp.support, extractPathTerm (k := k) (V := V) L e p (x.1.toFinsupp p)) *
      vertexIdem k b = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => extractPathTerm_mul_vertexIdem L e p (x.1.toFinsupp p)⟩

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma extractIdemProj_zero (L : ℕ) {a b : V} (e : a ⟶ b) :
    extractIdemProj (k := k) (V := V) L e 0 = 0 := by
  apply Subtype.ext
  simp [extractIdemProj]

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma extractIdemProj_coord (L : ℕ) {a b : V} (e : a ⟶ b)
    (x : leftIdemProj (vertexIdem k a)) (q : QuiverPath V) :
    (extractIdemProj (k := k) (V := V) L e x).1.toFinsupp q =
      if hq : q.1 = b ∧ q.2.2.length = L then
        x.1.toFinsupp ⟨a, q.2.1, e.toPath.comp (hq.1 ▸ q.2.2)⟩
      else 0 := by
  classical
  rcases q with ⟨u, c, q⟩
  change (∑ p ∈ x.1.toFinsupp.support,
    extractPathTerm (k := k) (V := V) L e p (x.1.toFinsupp p)).toFinsupp ⟨u, c, q⟩ = _
  rw [toFinsupp_sum, Finsupp.finsetSum_apply]
  by_cases hq : u = b ∧ q.length = L
  · rcases hq with ⟨rfl, hql⟩
    rw [dif_pos ⟨rfl, hql⟩]
    let p0 : QuiverPath V := ⟨a, c, e.toPath.comp q⟩
    have hterm : ∀ p : QuiverPath V,
        (extractPathTerm (k := k) (V := V) L e p (x.1.toFinsupp p)).toFinsupp ⟨u, c, q⟩ =
          if p = p0 then x.1.toFinsupp p0 else 0 := fun p => by
      rcases p with ⟨pa, pc, pq⟩
      dsimp only [extractPathTerm]
      by_cases h : pa = a ∧ pq.length = L + 1
      · rw [dif_pos h]
        rcases h with ⟨rfl, hpql⟩
        have hpq0 : pq.length ≠ 0 := by rw [hpql]; exact Nat.succ_ne_zero L
        have hsp_comp := pathSplitFirst_comp pq hpq0
        rcases hsp_eq : pathSplitFirst pq hpq0 with ⟨b', e', r'⟩
        rw [hsp_eq] at hsp_comp
        dsimp only at hsp_comp
        by_cases hsp : b' = u ∧ HEq e' e
        · rw [dif_pos hsp]
          rcases hsp with ⟨rfl, he'⟩
          have he_eq : e' = e := eq_of_heq he'
          subst he_eq
          simp only [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply,
            Finsupp.single_apply, smul_eq_mul]
          by_cases heq : (⟨b', pc, r'⟩ : QuiverPath V) = ⟨b', c, q⟩
          · have hpc : pc = c := congrArg (fun z : QuiverPath V => z.2.1) heq
            subst hpc
            have hrq : r' = q := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
            subst hrq
            subst hsp_comp
            simp [p0]
          · have hne : (⟨pa, pc, pq⟩ : QuiverPath V) ≠ p0 := fun hp0 => by
              have hpc : pc = c := congrArg (fun z : QuiverPath V => z.2.1) hp0
              subst hpc
              have hpq : pq = e'.toPath.comp q :=
                eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hp0).2)).2
              have hsp0 : pathSplitFirst pq hpq0 = ⟨b', e', q⟩ :=
                pathSplitFirst_eq_of_eq hpq
              rw [hsp0] at hsp_eq
              have hrq : q = r' := congrArg (fun z => z.2) (eq_of_heq (Sigma.mk.inj hsp_eq).2)
              subst hrq; exact heq rfl
            simp [heq, hne]
        · rw [dif_neg hsp, toFinsupp_zero, Finsupp.zero_apply]
          have hne : (⟨pa, pc, pq⟩ : QuiverPath V) ≠ p0 := fun hp0 => by
            have hpc : pc = c := congrArg (fun z : QuiverPath V => z.2.1) hp0
            subst hpc
            have hpq : pq = e.toPath.comp q :=
              eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hp0).2)).2
            have hsp0 : pathSplitFirst pq hpq0 = ⟨u, e, q⟩ :=
              pathSplitFirst_eq_of_eq hpq
            rw [hsp0] at hsp_eq
            have hb : u = b' := congrArg Sigma.fst hsp_eq
            subst hb
            have he' : e = e' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hsp_eq).2)
            subst he'
            exact hsp ⟨rfl, HEq.rfl⟩
          simp [hne]
      · rw [dif_neg h, toFinsupp_zero, Finsupp.zero_apply]
        have hne : (⟨pa, pc, pq⟩ : QuiverPath V) ≠ p0 := fun hp0 => by
          have hpa : pa = a := congrArg Sigma.fst hp0
          subst hpa
          have hpc : pc = c := congrArg (fun z : QuiverPath V => z.2.1) hp0
          subst hpc
          have hpq : pq = e.toPath.comp q :=
            eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hp0).2)).2
          subst hpq
          apply h
          refine ⟨rfl, ?_⟩
          rw [Quiver.Path.length_comp]
          simp [Quiver.Hom.toPath, hql]
          omega
        simp [hne]
    simp_rw [hterm]
    by_cases hmem : p0 ∈ x.1.toFinsupp.support
    · rw [Finset.sum_eq_single p0]
      · rw [if_pos rfl]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : p ≠ p0 := fun h => hmem (h ▸ hp)
      simp [hne]
  · rw [dif_neg hq]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨pa, pc, pq⟩
    dsimp only [extractPathTerm]
    by_cases h : pa = a ∧ pq.length = L + 1
    · rw [dif_pos h]
      have hpq0 : pq.length ≠ 0 := by rw [h.2]; exact Nat.succ_ne_zero L
      have hlen1 := pathSplitFirst_length pq hpq0
      rcases hsp_eq : pathSplitFirst pq hpq0 with ⟨b', e', r'⟩
      rw [hsp_eq] at hlen1
      dsimp only at hlen1
      by_cases hsp : b' = b ∧ HEq e' e
      · rw [dif_pos hsp]
        rcases hsp with ⟨rfl, _⟩
        simp only [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul]
        have hne : (⟨b', pc, r'⟩ : QuiverPath V) ≠ ⟨u, c, q⟩ := fun heq => by
          have hub : b' = u := congrArg Sigma.fst heq
          subst hub
          have hpc : pc = c := congrArg (fun z : QuiverPath V => z.2.1) heq
          subst hpc
          have hrq : r' = q := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
          subst hrq
          exact hq ⟨rfl, by omega⟩
        simp [hne]
      · rw [dif_neg hsp]; simp
    · rw [dif_neg h]; simp

section PathAlgebraResolution

variable {k V N : Type} [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ i j : V, Fintype (i ⟶ j)] [AddCommGroup N] [Module (PathAlgebra k V) N]
  [Module k N] [IsScalarTower k (PathAlgebra k V) N]

abbrev QuiverArr (V : Type) [Quiver.{0} V] := Σ a b : V, a ⟶ b

def paResNv (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] (v : V) : Submodule k N where
  carrier := {x : N | vertexIdem k v • x = x}
  add_mem' := fun {x y} hx hy => by change vertexIdem k v • (x + y) = x + y; rw [smul_add, hx, hy]
  zero_mem' := smul_zero (vertexIdem k v)
  smul_mem' := fun c x hx => by
    change vertexIdem k v • (c • x) = c • x
    rw [← algebraMap_smul (PathAlgebra k V) c x, ← mul_smul, ← Algebra.commutes, mul_smul, hx]

noncomputable abbrev paResIdx (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] (v : V) : Type :=
  Module.Basis.ofVectorSpaceIndex k (paResNv k V N v)

noncomputable def paResBasis (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] (v : V) :
    Module.Basis (paResIdx k V N v) k (paResNv k V N v) :=
  Module.Basis.ofVectorSpace k (paResNv k V N v)

abbrev paResP0 (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] : Type :=
  ∀ v : V, paResIdx k V N v →₀ leftIdemProj (vertexIdem k v)

abbrev paResP1 (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] : Type :=
  ∀ arr : QuiverArr V, paResIdx k V N arr.1 →₀ leftIdemProj (vertexIdem k arr.2.1)

noncomputable def paResCArrow {a b : V} (e : a ⟶ b) (α : paResIdx k V N a) :
    paResIdx k V N b →₀ k :=
  (paResBasis k V N b).repr ⟨arrowElem k e • (paResBasis k V N a α).1, by
    change vertexIdem k b • (arrowElem k e • (paResBasis k V N a α).1) =
      arrowElem k e • (paResBasis k V N a α).1
    rw [← mul_smul, vertexIdem_mul_arrowElem]⟩

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paResCArrow_sum {a b : V} (e : a ⟶ b) (α : paResIdx k V N a) :
    (paResCArrow (k := k) (V := V) (N := N) e α).sum
        (fun β r => algebraMap k (PathAlgebra k V) r • (paResBasis k V N b β).1) =
      arrowElem k e • (paResBasis k V N a α).1 := by
  have h1 := (paResBasis k V N b).linearCombination_repr ⟨arrowElem k e • (paResBasis k V N a α).1, by
    change vertexIdem k b • (arrowElem k e • (paResBasis k V N a α).1) =
      arrowElem k e • (paResBasis k V N a α).1
    rw [← mul_smul, vertexIdem_mul_arrowElem]⟩
  have h2 := congrArg Subtype.val h1
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at h2
  dsimp only at h2
  rw [← h2, Finsupp.sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  change algebraMap k (PathAlgebra k V) _ • (paResBasis k V N b β).1 =
    _ • (paResBasis k V N b β).1
  rw [algebraMap_smul]; rfl

noncomputable def paResEps (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] :
    paResP0 k V N →ₗ[PathAlgebra k V] N where
  toFun f := ∑ v : V, (f v).sum fun α x => x.1 • (paResBasis k V N v α).1
  map_add' f₁ f₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  map_smul' r f := by
    simp only [RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hrf : (r • f) v = r • f v := rfl
    rw [hrf, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    rw [Finset.sum_subset (Finsupp.support_smul (b := r) (g := f v))]
    · refine Finset.sum_congr rfl fun α _ => mul_smul r (f v α).1 (paResBasis k V N v α).1
    · intro α _ hα
      have h0 : (r • f v) α = 0 := Finsupp.notMem_support_iff.mp hα
      rw [h0]; exact zero_smul _ _

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paResEps_surj : Function.Surjective (paResEps k V N) := fun m => by
  let mkElem : ∀ (v : V), k → leftIdemProj (vertexIdem k v) := fun v r =>
    ⟨r • vertexIdem k v, by
      change (r • vertexIdem k v) * vertexIdem k v = r • vertexIdem k v
      rw [smul_mul_assoc, vertexIdem_mul_self]⟩
  have hmk0 : ∀ v : V, mkElem v 0 = 0 := fun v => Subtype.ext (zero_smul k _)
  let f : paResP0 k V N := fun v =>
    let w : paResNv k V N v := ⟨vertexIdem k v • m, by
      change vertexIdem k v • (vertexIdem k v • m) = vertexIdem k v • m
      rw [← mul_smul, vertexIdem_mul_self]⟩
    ((paResBasis k V N v).repr w).mapRange (mkElem v) (hmk0 v)
  refine ⟨f, ?_⟩
  calc paResEps k V N f = ∑ v : V, vertexIdem k v • m := by
        refine Finset.sum_congr rfl fun v _ => ?_
        let w : paResNv k V N v := ⟨vertexIdem k v • m, by
          change vertexIdem k v • (vertexIdem k v • m) = vertexIdem k v • m
          rw [← mul_smul, vertexIdem_mul_self]⟩
        have hw := congrArg Subtype.val ((paResBasis k V N v).linearCombination_repr w)
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum] at hw
        change (f v).sum (fun α x => x.1 • (paResBasis k V N v α).1) = w.1
        rw [← hw]
        have hsum : (f v).sum (fun α x => x.1 • (paResBasis k V N v α).1) =
            ((paResBasis k V N v).repr w).sum (fun α r => (mkElem v r).1 • (paResBasis k V N v α).1) :=
          Finsupp.sum_mapRange_index (fun _ => zero_smul _ _)
        rw [hsum, Finsupp.sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        change (((paResBasis k V N v).repr w α) • vertexIdem k v) • (paResBasis k V N v α).1 =
          ((paResBasis k V N v).repr w α) • (paResBasis k V N v α).1
        rw [Algebra.smul_def, mul_smul]
        have hBv : vertexIdem k v • (paResBasis k V N v α).1 = (paResBasis k V N v α).1 :=
          (paResBasis k V N v α).2
        rw [hBv, algebraMap_smul]
    _ = (∑ v : V, vertexIdem k v) • m := Finset.sum_smul.symm
    _ = (1 : PathAlgebra k V) • m := by rw [sum_vertexIdem]
    _ = m := one_smul _ m

noncomputable def paResMulArrow {a b : V} (e : a ⟶ b) :
    leftIdemProj (vertexIdem k b) →ₗ[PathAlgebra k V] leftIdemProj (vertexIdem k a) where
  toFun x := ⟨x.1 * arrowElem k e, by
    show (x.1 * arrowElem k e) * vertexIdem k a = x.1 * arrowElem k e
    rw [mul_assoc, arrowElem_mul_vertexIdem]⟩
  map_add' x y := Subtype.ext (add_mul x.1 y.1 _)
  map_smul' r x := Subtype.ext (mul_assoc r x.1 _)

noncomputable def paResPhi1 (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [∀ i j : V, Fintype (i ⟶ j)] [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] :
    paResP1 k V N →ₗ[PathAlgebra k V] paResP0 k V N where
  toFun g w := ∑ b : V, ∑ e : w ⟶ b,
    (g ⟨w, b, e⟩).mapRange (paResMulArrow (k := k) e) (map_zero _)
  map_add' g₁ g₂ := by
    funext w; ext α
    simp only [Pi.add_apply, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.mapRange_apply,
      map_add, Finset.sum_add_distrib]
  map_smul' r g := by
    funext w; ext α
    simp only [RingHom.id_apply, Pi.smul_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Finsupp.mapRange_apply, map_smul, Finset.smul_sum]

noncomputable def paResScaleTerm {a b : V} (e : a ⟶ b) (α : paResIdx k V N a) :
    leftIdemProj (vertexIdem k b) →ₗ[PathAlgebra k V]
      (paResIdx k V N b →₀ leftIdemProj (vertexIdem k b)) where
  toFun x := (paResCArrow (k := k) (V := V) (N := N) e α).mapRange
    (fun r => ⟨algebraMap k (PathAlgebra k V) r * x.1, by
      change (algebraMap k (PathAlgebra k V) r * x.1) * vertexIdem k b =
        algebraMap k (PathAlgebra k V) r * x.1
      rw [mul_assoc, x.2]⟩)
    (by apply Subtype.ext; simp)
  map_add' x y := by
    ext β
    change algebraMap k (PathAlgebra k V) _ * (x.1 + y.1) =
      algebraMap k (PathAlgebra k V) _ * x.1 + algebraMap k (PathAlgebra k V) _ * y.1
    exact mul_add _ _ _
  map_smul' s x := by
    ext β
    change algebraMap k (PathAlgebra k V) _ * (s * x.1) =
      s * (algebraMap k (PathAlgebra k V) _ * x.1)
    rw [← mul_assoc, Algebra.commutes, mul_assoc]

noncomputable def paResPhi2 (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [∀ i j : V, Fintype (i ⟶ j)] [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] :
    paResP1 k V N →ₗ[PathAlgebra k V] paResP0 k V N where
  toFun g w := ∑ a : V, ∑ e : a ⟶ w,
    (g ⟨a, w, e⟩).sum fun α x => paResScaleTerm (k := k) (V := V) (N := N) e α x
  map_add' g₁ g₂ := by
    funext w
    change (∑ a : V, ∑ e : a ⟶ w, ((g₁ + g₂) ⟨a, w, e⟩).sum fun α x =>
        paResScaleTerm (k := k) (V := V) (N := N) e α x) =
      (∑ a : V, ∑ e : a ⟶ w, (g₁ ⟨a, w, e⟩).sum fun α x =>
        paResScaleTerm (k := k) (V := V) (N := N) e α x) +
      (∑ a : V, ∑ e : a ⟶ w, (g₂ ⟨a, w, e⟩).sum fun α x =>
        paResScaleTerm (k := k) (V := V) (N := N) e α x)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)
  map_smul' r g := by
    funext w
    change (∑ a : V, ∑ e : a ⟶ w, ((r • g) ⟨a, w, e⟩).sum fun α x =>
        paResScaleTerm (k := k) (V := V) (N := N) e α x) =
      r • (∑ a : V, ∑ e : a ⟶ w, (g ⟨a, w, e⟩).sum fun α x =>
        paResScaleTerm (k := k) (V := V) (N := N) e α x)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hrg : (r • g) ⟨a, w, e⟩ = r • g ⟨a, w, e⟩ := rfl
    rw [hrg, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    rw [Finset.sum_subset (Finsupp.support_smul (b := r) (g := g ⟨a, w, e⟩))]
    · refine Finset.sum_congr rfl fun α _ =>
        map_smul (paResScaleTerm (k := k) (V := V) (N := N) e α) r (g ⟨a, w, e⟩ α)
    · intro α _ hα
      have h0 : (r • g ⟨a, w, e⟩) α = 0 := Finsupp.notMem_support_iff.mp hα
      rw [h0, map_zero]

noncomputable def paResPhi (k V N : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    [∀ i j : V, Fintype (i ⟶ j)] [AddCommGroup N] [Module (PathAlgebra k V) N] [Module k N]
    [IsScalarTower k (PathAlgebra k V) N] :
    paResP1 k V N →ₗ[PathAlgebra k V] paResP0 k V N :=
  paResPhi1 k V N - paResPhi2 k V N

lemma paRes_eps_comp_phi :
    (paResEps k V N).comp (paResPhi k V N) = 0 := by
  classical
  apply LinearMap.ext; intro g
  change paResEps k V N (paResPhi1 k V N g - paResPhi2 k V N g) = 0
  rw [map_sub, sub_eq_zero]
  have hsum_finsupp : ∀ {a : V} {ι' : Type} (s : Finset ι')
      (h : ι' → (paResIdx k V N a →₀ leftIdemProj (vertexIdem k a))),
      (∑ i ∈ s, h i).sum (fun α x => x.1 • (paResBasis k V N a α).1) =
        ∑ i ∈ s, (h i).sum (fun α x => x.1 • (paResBasis k V N a α).1) := fun {a ι'} s h => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
  have h1 : paResEps k V N (paResPhi1 k V N g) = ∑ a : V, ∑ b : V, ∑ e : a ⟶ b,
      (g ⟨a, b, e⟩).sum fun α x => (x.1 * arrowElem k e) • (paResBasis k V N a α).1 := by
    dsimp only [paResEps, paResPhi1, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsum_finsupp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsum_finsupp]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact Finsupp.sum_mapRange_index (fun _ => zero_smul _ _)
  have h2 : paResEps k V N (paResPhi2 k V N g) = ∑ b : V, ∑ a : V, ∑ e : a ⟶ b,
      (g ⟨a, b, e⟩).sum fun α x => x.1 • (arrowElem k e • (paResBasis k V N a α).1) := by
    dsimp only [paResEps, paResPhi2, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hsum_finsupp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsum_finsupp]
    refine Finset.sum_congr rfl fun e _ => ?_
    conv_lhs => arg 1; rw [Finsupp.sum]
    rw [hsum_finsupp, Finsupp.sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [paResScaleTerm, LinearMap.coe_mk, AddHom.coe_mk]
    have hsm : ((paResCArrow (k := k) (V := V) (N := N) e α).mapRange
        (fun r => (⟨algebraMap k (PathAlgebra k V) r * (g ⟨a, b, e⟩ α).1, by
          change (algebraMap k (PathAlgebra k V) r * (g ⟨a, b, e⟩ α).1) * vertexIdem k b =
            algebraMap k (PathAlgebra k V) r * (g ⟨a, b, e⟩ α).1
          rw [mul_assoc, (g ⟨a, b, e⟩ α).2]⟩ : leftIdemProj (vertexIdem k b)))
        (by apply Subtype.ext; simp)).sum (fun β y => y.1 • (paResBasis k V N b β).1) =
        (paResCArrow (k := k) (V := V) (N := N) e α).sum
          (fun β r => (algebraMap k (PathAlgebra k V) r * (g ⟨a, b, e⟩ α).1) •
            (paResBasis k V N b β).1) :=
      Finsupp.sum_mapRange_index (fun _ => zero_smul _ _)
    rw [hsm]
    rw [← paResCArrow_sum (k := k) (V := V) (N := N) e α, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    change (algebraMap k (PathAlgebra k V) (paResCArrow (k := k) (V := V) (N := N) e α β) *
        (g ⟨a, b, e⟩ α).1) • (paResBasis k V N b β).1 =
      (g ⟨a, b, e⟩ α).1 • (algebraMap k (PathAlgebra k V)
        (paResCArrow (k := k) (V := V) (N := N) e α β) • (paResBasis k V N b β).1)
    rw [← mul_smul, Algebra.commutes]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ => mul_smul _ _ _

lemma paRes_phi_coord (g : paResP1 k V N) (w : V) (α : paResIdx k V N w) (p : QuiverPath V) :
    (paResPhi k V N g w α).1.toFinsupp p =
      (∑ b : V, ∑ e : w ⟶ b, ((g ⟨w, b, e⟩ α).1 * arrowElem k e).toFinsupp p) -
      (∑ a : V, ∑ e : a ⟶ w,
        (g ⟨a, w, e⟩).sum fun α' x =>
          paResCArrow (k := k) (V := V) (N := N) e α' α * x.1.toFinsupp p) := by
  change ((paResPhi1 k V N g w α).1 - (paResPhi2 k V N g w α).1).toFinsupp p = _
  rw [toFinsupp_sub, Finsupp.sub_apply]
  congr 1
  · dsimp only [paResPhi1, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, toFinsupp_sum]
    rfl
  · dsimp only [paResPhi2, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, toFinsupp_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
    rw [Finsupp.sum, Finsupp.sum]
    simp only [Finsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, toFinsupp_sum]
    refine Finset.sum_congr rfl fun α' _ => ?_
    change (algebraMap k (PathAlgebra k V)
      (paResCArrow (k := k) (V := V) (N := N) e α' α) * (g ⟨a, w, e⟩ α').1).toFinsupp p = _
    rw [← Algebra.smul_def, toFinsupp_smul, Finsupp.smul_apply, smul_eq_mul]

lemma paRes_phi_inj (hacyc : IsAcyclicQuiver V) :
    Function.Injective (paResPhi k V N) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hdown : ∀ (d : ℕ) (arr : QuiverArr V) (α : paResIdx k V N arr.1) (q : QuiverPath V),
      Fintype.card V - d ≤ q.2.2.length → (g arr α).1.toFinsupp q = 0 := by
    intro d
    induction d with
    | zero =>
      intro arr α q hq
      exfalso
      have hlt := path_length_lt_card hacyc q.2.2
      omega
    | succ d ih =>
      rintro ⟨a, b, e⟩ α ⟨u, c, q⟩ hlen
      dsimp only at hlen
      by_cases hge : Fintype.card V - d ≤ q.length
      · exact ih ⟨a, b, e⟩ α ⟨u, c, q⟩ hge
      · by_cases hub : u = b
        · subst u
          let p : QuiverPath V := ⟨a, c, e.toPath.comp q⟩
          have hplen : Fintype.card V - d ≤ p.2.2.length := by
            change Fintype.card V - d ≤ (e.toPath.comp q).length
            rw [Quiver.Path.length_comp]
            simp only [Quiver.Hom.toPath, Quiver.Path.length_cons, Quiver.Path.length_nil]
            omega
          have h0 : (paResPhi k V N g a α).1.toFinsupp p = 0 := by rw [hg]; rfl
          rw [paRes_phi_coord g a α p] at h0
          have hsum2 : (∑ a' : V, ∑ e' : a' ⟶ a,
              (g ⟨a', a, e'⟩).sum fun α' x =>
                paResCArrow (k := k) (V := V) (N := N) e' α' α * x.1.toFinsupp p) = 0 := by
            refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun e' _ => ?_
            rw [Finsupp.sum]
            refine Finset.sum_eq_zero fun α' _ => ?_
            rw [ih ⟨a', a, e'⟩ α' p hplen, mul_zero]
          have hsum1 : (∑ b' : V, ∑ e' : a ⟶ b',
              ((g ⟨a, b', e'⟩ α).1 * arrowElem k e').toFinsupp p) =
              (g ⟨a, b, e⟩ α).1.toFinsupp ⟨b, c, q⟩ := by
            have hlen_ne : ∀ {x y : V} (e0 : a ⟶ x) (t : Quiver.Path x y),
                (e0.toPath.comp t).length ≠ 0 := by
              intro x y e0 t; rw [Quiver.Path.length_comp]; simp [Quiver.Hom.toPath]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single e]
              · exact toFinsupp_mul_arrowElem_eq _ e q
              · intro e' _ he'
                apply toFinsupp_mul_arrowElem_ne
                intro c' q' heq
                have hc' : c = c' := congrArg (fun z : QuiverPath V => z.2.1) heq
                subst hc'
                have hpq : e.toPath.comp q = e'.toPath.comp q' :=
                  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
                have hsp : pathSplitFirst (e.toPath.comp q) (hlen_ne e q) =
                    pathSplitFirst (e'.toPath.comp q') (hlen_ne e' q') := by congr 1
                rw [pathSplitFirst_toPath_comp, pathSplitFirst_toPath_comp] at hsp
                have hee : e = e' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hsp).2)
                exact he' hee.symm
              · intro h; exact absurd (Finset.mem_univ e) h
            · intro b' _ hb'
              refine Finset.sum_eq_zero fun e' _ => ?_
              apply toFinsupp_mul_arrowElem_ne
              intro c' q' heq
              have hc' : c = c' := congrArg (fun z : QuiverPath V => z.2.1) heq
              subst hc'
              have hpq : e.toPath.comp q = e'.toPath.comp q' :=
                eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
              have hsp : pathSplitFirst (e.toPath.comp q) (hlen_ne e q) =
                  pathSplitFirst (e'.toPath.comp q') (hlen_ne e' q') := by congr 1
              rw [pathSplitFirst_toPath_comp, pathSplitFirst_toPath_comp] at hsp
              have hbb : b = b' := congrArg Sigma.fst hsp
              exact hb' hbb.symm
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hsum1, hsum2, sub_zero] at h0
          exact h0
        · have hright : (g ⟨a, b, e⟩ α).1 * vertexIdem k b = (g ⟨a, b, e⟩ α).1 := (g ⟨a, b, e⟩ α).2
          rw [← hright, toFinsupp_eq_sum_pathBasis (g ⟨a, b, e⟩ α).1, Finset.sum_mul,
            toFinsupp_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [smul_mul_assoc, pathBasis_mul_vertexIdem]
          split_ifs with h1
          · have hne : r ≠ ⟨u, c, q⟩ := fun h => hub (by rw [h] at h1; exact h1.symm)
            rw [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply,
              Finsupp.single_eq_of_ne hne.symm, smul_zero]
          · simp
  funext arr
  ext α
  apply pathAlgebra_ext
  ext q
  exact hdown (Fintype.card V) arr α q (by simp)

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paRes_ker_zero (f : paResP0 k V N) (hf : paResEps k V N f = 0)
    (hlen : ∀ (v : V) (α : paResIdx k V N v) (p : QuiverPath V),
      (f v α).1.toFinsupp p ≠ 0 → p.2.2.length ≤ 0) : f = 0 := by
  classical
  have hf_scalar : ∀ (v : V) (α : paResIdx k V N v),
      (f v α).1 = (f v α).1.toFinsupp ⟨v, v, .nil⟩ • vertexIdem k v := fun v α => by
    apply pathAlgebra_ext; ext p
    rw [toFinsupp_smul]
    change (f v α).1.toFinsupp p =
      (f v α).1.toFinsupp ⟨v, v, .nil⟩ *
        (Finsupp.single (⟨v, v, .nil⟩ : QuiverPath V) (1 : k)) p
    rw [Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hp : p = ⟨v, v, .nil⟩
    · subst hp; simp
    · rw [if_neg (Ne.symm hp)]
      by_contra hne0
      have hl0 : p.2.2.length = 0 := Nat.le_zero.mp (hlen v α p hne0)
      rcases p with ⟨u, w, q⟩
      cases q with
      | cons _ _ => simp at hl0
      | nil =>
        have hright : (f v α).1 * vertexIdem k v = (f v α).1 := (f v α).2
        have huv : u = v := by
          by_contra huv
          apply hne0
          rw [← hright, toFinsupp_eq_sum_pathBasis (f v α).1, Finset.sum_mul,
            toFinsupp_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [smul_mul_assoc, pathBasis_mul_vertexIdem]
          split_ifs with h1
          · have hne : r ≠ ⟨u, u, .nil⟩ := fun h => huv (by rw [h] at h1; exact h1.symm)
            rw [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply,
              Finsupp.single_eq_of_ne hne.symm, smul_zero]
          · simp
        subst huv
        exact hp rfl
  funext w
  have hsum_w : (∑ α ∈ (f w).support,
      (f w α).1.toFinsupp ⟨w, w, .nil⟩ • paResBasis k V N w α) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    have hwf : vertexIdem k w • paResEps k V N f = 0 := by rw [hf, smul_zero]
    rw [← hwf]
    change _ = vertexIdem k w • ∑ v : V, (f v).sum fun α x => x.1 • (paResBasis k V N v α).1
    rw [Finset.smul_sum, Finset.sum_eq_single w]
    · rw [Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      conv_rhs => rw [hf_scalar w α]
      change ((f w α).1.toFinsupp ⟨w, w, .nil⟩) • (paResBasis k V N w α).1 =
        vertexIdem k w • (((f w α).1.toFinsupp ⟨w, w, .nil⟩ • vertexIdem k w) •
          (paResBasis k V N w α).1)
      rw [Algebra.smul_def, mul_smul, (paResBasis k V N w α).2, ← mul_smul,
        ← Algebra.commutes, mul_smul, (paResBasis k V N w α).2, algebraMap_smul]
    · intro v _ hvw
      rw [Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [hf_scalar v α, Algebra.smul_def, mul_smul, ← mul_smul, ← mul_smul,
        ← Algebra.commutes, mul_assoc, vertexIdem_mul_vertexIdem,
        if_neg (Ne.symm hvw), mul_zero, zero_smul]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  ext α
  rw [hf_scalar w α]
  change (f w α).1.toFinsupp ⟨w, w, .nil⟩ • vertexIdem k w = 0
  by_cases hα : α ∈ (f w).support
  · have hlin := Fintype.linearIndependent_iff.mp ((paResBasis k V N w).linearIndependent.comp
      (Subtype.val : (f w).support → paResIdx k V N w) Subtype.val_injective)
    have hsum' : ∑ β : (f w).support,
        (f w β.1).1.toFinsupp ⟨w, w, .nil⟩ • paResBasis k V N w β.1 = 0 := by
      rw [← Finset.sum_attach (f w).support
        (fun β => (f w β).1.toFinsupp ⟨w, w, .nil⟩ • paResBasis k V N w β)] at hsum_w
      exact hsum_w
    rw [hlin _ hsum' ⟨α, hα⟩, zero_smul]
  · have h0 : (f w α).1 = 0 := congrArg Subtype.val (Finsupp.notMem_support_iff.mp hα)
    rw [h0]; simp

lemma paRes_ker_step (L : ℕ) (f : paResP0 k V N)
    (hlen : ∀ (v : V) (α : paResIdx k V N v) (p : QuiverPath V),
      (f v α).1.toFinsupp p ≠ 0 → p.2.2.length ≤ L + 1) :
    ∃ g : paResP1 k V N,
      ∀ (w : V) (α : paResIdx k V N w) (p : QuiverPath V),
        ((f - paResPhi k V N g) w α).1.toFinsupp p ≠ 0 → p.2.2.length ≤ L := by
  classical
  let g : paResP1 k V N := fun ⟨a, b, e⟩ =>
    (f a).mapRange (extractIdemProj (k := k) (V := V) L e) (extractIdemProj_zero L e)
  refine ⟨g, fun w α p hp_ne => ?_⟩
  by_contra hgt
  have hle1 : p.2.2.length ≤ L + 1 := by
    by_contra hgt1
    apply hp_ne
    change ((f w α).1 - (paResPhi k V N g w α).1).toFinsupp p = 0
    rw [toFinsupp_sub, Finsupp.sub_apply, paRes_phi_coord g w α p]
    have hf0 : (f w α).1.toFinsupp p = 0 := by
      by_contra hne0; exact hgt1 (hlen w α p hne0)
    have hs2 : (∑ a : V, ∑ e : a ⟶ w,
        (g ⟨a, w, e⟩).sum fun α' x =>
          paResCArrow (k := k) (V := V) (N := N) e α' α * x.1.toFinsupp p) = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ => ?_
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun α' _ => ?_
      have hx0 : (g ⟨a, w, e⟩ α').1.toFinsupp p = 0 := by
        change (extractIdemProj (k := k) (V := V) L e (f a α')).1.toFinsupp p = 0
        rw [extractIdemProj_coord, dif_neg (fun h => by omega)]
      rw [hx0, mul_zero]
    have hs1 : (∑ b : V, ∑ e : w ⟶ b,
        ((g ⟨w, b, e⟩ α).1 * arrowElem k e).toFinsupp p) = 0 := by
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : p.1 = w
      · rcases p with ⟨pa, pc, pq⟩
        dsimp only at h1 hgt hgt1
        subst pa
        have hpq0 : pq.length ≠ 0 := by omega
        let sp := pathSplitFirst pq hpq0
        by_cases hsp : sp.1 = b ∧ HEq sp.2.1 e
        · rcases hsp with ⟨hsp1, hsp2⟩
          have hpq_eq : pq = e.toPath.comp (hsp1 ▸ sp.2.2) := by
            have hcomp := pathSplitFirst_comp pq hpq0
            rw [← hcomp]
            change sp.2.1.toPath.comp sp.2.2 = e.toPath.comp (hsp1 ▸ sp.2.2)
            rcases sp with ⟨b', e', r'⟩; dsimp only at hsp1 hsp2 ⊢; subst hsp1
            have : e' = e := eq_of_heq hsp2; subst this; rfl
          rw [hpq_eq, toFinsupp_mul_arrowElem_eq]
          change (extractIdemProj (k := k) (V := V) L e (f w α)).1.toFinsupp
            ⟨b, pc, hsp1 ▸ sp.2.2⟩ = 0
          rw [extractIdemProj_coord]
          have hlen_sp : (hsp1 ▸ sp.2.2).length ≠ L := by
            have h1' : sp.2.2.length + 1 = pq.length := pathSplitFirst_length pq hpq0
            have h2' : (hsp1 ▸ sp.2.2).length = sp.2.2.length := by
              rcases sp with ⟨b', e', r'⟩; dsimp only at hsp1 ⊢; subst hsp1; rfl
            omega
          rw [dif_neg (fun h => hlen_sp h.2)]
        · apply toFinsupp_mul_arrowElem_ne
          intro c' q' heq
          have hc' : pc = c' := congrArg (fun z : QuiverPath V => z.2.1) heq
          subst hc'
          have hpq' : pq = e.toPath.comp q' :=
            eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
          apply hsp
          have hsp' : pathSplitFirst pq hpq0 = ⟨b, e, q'⟩ := by
            subst hpq'; exact pathSplitFirst_toPath_comp e q'
          change (pathSplitFirst pq hpq0).1 = b ∧ HEq (pathSplitFirst pq hpq0).2.1 e
          rw [hsp']; exact ⟨rfl, HEq.rfl⟩
      · apply toFinsupp_mul_arrowElem_ne
        intro c' q' heq
        exact h1 (congrArg Sigma.fst heq)
    rw [hf0, hs1, hs2, sub_zero, sub_self]
  have hplen : p.2.2.length = L + 1 := by omega
  apply hp_ne
  change ((f w α).1 - (paResPhi k V N g w α).1).toFinsupp p = 0
  rw [toFinsupp_sub, Finsupp.sub_apply, paRes_phi_coord g w α p]
  have hs2 : (∑ a : V, ∑ e : a ⟶ w,
      (g ⟨a, w, e⟩).sum fun α' x =>
        paResCArrow (k := k) (V := V) (N := N) e α' α * x.1.toFinsupp p) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun α' _ => ?_
    have hx0 : (g ⟨a, w, e⟩ α').1.toFinsupp p = 0 := by
      change (extractIdemProj (k := k) (V := V) L e (f a α')).1.toFinsupp p = 0
      rw [extractIdemProj_coord, dif_neg (fun h => by omega)]
    rw [hx0, mul_zero]
  by_cases hpw : p.1 = w
  · rcases p with ⟨pa, pc, pq⟩; dsimp only at hpw hplen; subst pa
    have hpq0 : pq.length ≠ 0 := by omega
    let sp := pathSplitFirst pq hpq0
    have hcomp : sp.2.1.toPath.comp sp.2.2 = pq := pathSplitFirst_comp pq hpq0
    have hsplen : sp.2.2.length = L := by
      have h1' : sp.2.2.length + 1 = pq.length := pathSplitFirst_length pq hpq0
      omega
    have hs1 : (∑ b : V, ∑ e : w ⟶ b,
        ((g ⟨w, b, e⟩ α).1 * arrowElem k e).toFinsupp ⟨w, pc, pq⟩) =
        (f w α).1.toFinsupp ⟨w, pc, pq⟩ := by
      rw [Finset.sum_eq_single sp.1]
      · rw [Finset.sum_eq_single sp.2.1]
        · rw [← hcomp, toFinsupp_mul_arrowElem_eq]
          change (extractIdemProj (k := k) (V := V) L sp.2.1 (f w α)).1.toFinsupp
            ⟨sp.1, pc, sp.2.2⟩ = _
          rw [extractIdemProj_coord, dif_pos ⟨rfl, hsplen⟩]
        · intro e' _ he'
          apply toFinsupp_mul_arrowElem_ne
          intro c' q' heq
          have hc' : pc = c' := congrArg (fun z : QuiverPath V => z.2.1) heq
          subst hc'
          have hpq' : pq = e'.toPath.comp q' :=
            eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
          have hsp' : pathSplitFirst pq hpq0 = ⟨sp.1, e', q'⟩ :=
            pathSplitFirst_eq_of_eq hpq'
          have hee : sp.2.1 = e' := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj hsp').2)
          exact he' hee.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun e' _ => ?_
        apply toFinsupp_mul_arrowElem_ne
        intro c' q' heq
        have hc' : pc = c' := congrArg (fun z : QuiverPath V => z.2.1) heq
        subst hc'
        have hpq' : pq = e'.toPath.comp q' :=
          eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj heq).2)).2
        have hsp' : pathSplitFirst pq hpq0 = ⟨b', e', q'⟩ :=
          pathSplitFirst_eq_of_eq hpq'
        exact hb' (congrArg Sigma.fst hsp').symm
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs1, hs2, sub_zero, sub_self]
  · have hf0 : (f w α).1.toFinsupp p = 0 := by
      have hright : (f w α).1 * vertexIdem k w = (f w α).1 := (f w α).2
      rw [← hright, toFinsupp_eq_sum_pathBasis (f w α).1, Finset.sum_mul,
        toFinsupp_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [smul_mul_assoc, pathBasis_mul_vertexIdem]
      split_ifs with h1
      · have hne : r ≠ p := fun h => hpw (by rw [h] at h1; exact h1.symm)
        rw [toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne hne.symm, smul_zero]
      · simp
    have hs1 : (∑ b : V, ∑ e : w ⟶ b,
        ((g ⟨w, b, e⟩ α).1 * arrowElem k e).toFinsupp p) = 0 := by
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun e _ => ?_
      apply toFinsupp_mul_arrowElem_ne
      intro c' q' heq
      exact hpw (congrArg Sigma.fst heq)
    rw [hf0, hs1, hs2, sub_zero, sub_self]

lemma paRes_ker_eq_range (hacyc : IsAcyclicQuiver V) :
    LinearMap.range (paResPhi k V N) = LinearMap.ker (paResEps k V N) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact congrArg (fun h : paResP1 k V N →ₗ[PathAlgebra k V] N => h g) (paRes_eps_comp_phi (k := k) (V := V) (N := N))
  · have hup : ∀ (L : ℕ) (f : paResP0 k V N), paResEps k V N f = 0 →
        (∀ (v : V) (α : paResIdx k V N v) (p : QuiverPath V),
          (f v α).1.toFinsupp p ≠ 0 → p.2.2.length ≤ L) →
        f ∈ LinearMap.range (paResPhi k V N) := by
      intro L
      induction L with
      | zero =>
        intro f hf hlen
        rw [paRes_ker_zero f hf hlen]
        exact ⟨0, map_zero _⟩
      | succ L ih =>
        intro f hf hlen
        obtain ⟨g, hg⟩ := paRes_ker_step L f hlen
        have hf'_eps : paResEps k V N (f - paResPhi k V N g) = 0 := by
          rw [map_sub, hf, show paResEps k V N (paResPhi k V N g) = 0 from
            congrArg (fun h : paResP1 k V N →ₗ[PathAlgebra k V] N => h g)
              (paRes_eps_comp_phi (k := k) (V := V) (N := N)), sub_self]
        obtain ⟨g', hg'⟩ := ih (f - paResPhi k V N g) hf'_eps hg
        refine ⟨g' + g, ?_⟩
        rw [map_add, hg']
        abel
    intro f hf
    exact hup (Fintype.card V) f hf (fun _ _ p _ => le_of_lt (path_length_lt_card hacyc p.2.2))

end PathAlgebraResolution

/-- Every finite acyclic path algebra `A = kQ` is hereditary: every left `A`-module has
projective dimension at most `1`. -/
lemma pathAlgebra_hasGlobalDimLE_one (hacyc : IsAcyclicQuiver V) :
    HasLeftGlobalDimLE (PathAlgebra k V) 1 := by
  classical
  intro Ncat
  let A := PathAlgebra k V
  let N : Type := Ncat
  let _ : Module k N := Module.compHom N (algebraMap k A)
  have _ : IsScalarTower k A N := ⟨fun c a m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hP0_proj : Module.Projective A (paResP0 k V N) :=
    projective_pi_finsupp_leftIdemProj (k := k) (V := V) (paResIdx k V N) id
  have hP1_proj : Module.Projective A (paResP1 k V N) :=
    projective_pi_finsupp_leftIdemProj (k := k) (V := V)
      (fun arr : QuiverArr V => paResIdx k V N arr.1) (fun arr : QuiverArr V => arr.2.1)
  have hS : (ShortComplex.moduleCatMk (paResPhi k V N) (paResEps k V N)
      (paRes_eps_comp_phi (k := k) (V := V) (N := N))).ShortExact :=
    shortExact_of_linearMaps (paResPhi k V N) (paResEps k V N)
      (paRes_phi_inj hacyc) paResEps_surj (paRes_ker_eq_range hacyc)
  have hP0_cat : Projective (ModuleCat.of A (paResP0 k V N)) :=
    (IsProjective.iff_projective (paResP0 k V N)).mp hP0_proj
  have hP1_cat : Projective (ModuleCat.of A (paResP1 k V N)) :=
    (IsProjective.iff_projective (paResP1 k V N)).mp hP1_proj
  have hP1_lt : HasProjectiveDimensionLT (ModuleCat.of A (paResP1 k V N)) 1 := inferInstance
  have hP0_lt : HasProjectiveDimensionLT (ModuleCat.of A (paResP0 k V N)) 2 :=
    hasProjectiveDimensionLT_of_ge (ModuleCat.of A (paResP0 k V N)) 1 2 (by omega)
  exact hS.hasProjectiveDimensionLT_X₃ 1 hP1_lt hP0_lt

end HereditaryPathAlgebra

section HereditaryEndAlg

variable {k V : Type} [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
  [∀ i j : V, Fintype (i ⟶ j)]

/-- Indecomposable injective summand `I_v ⊆ DualMod k (PathAlgebra k V)`. -/
noncomputable def paInjMod (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (v : V) : Submodule (PathAlgebra k V) (DualMod k (PathAlgebra k V)) where
  carrier := {φ | ∀ x : PathAlgebra k V, φ.toLinearMap (vertexIdem k v * x) = φ.toLinearMap x}
  add_mem' := fun {φ₁ φ₂} h₁ h₂ x => by
    change φ₁.toLinearMap (vertexIdem k v * x) + φ₂.toLinearMap (vertexIdem k v * x) =
      φ₁.toLinearMap x + φ₂.toLinearMap x
    rw [h₁ x, h₂ x]
  zero_mem' := fun _ => rfl
  smul_mem' := fun a {φ} hφ x => by
    change φ.toLinearMap ((vertexIdem k v * x) * a) = φ.toLinearMap (x * a)
    rw [mul_assoc, hφ (x * a)]

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paInjMod_injective (v : V) : Module.Injective (PathAlgebra k V) (paInjMod k V v) := by
  let A := PathAlgebra k V
  let i : paInjMod k V v →ₗ[A] DualMod k A := (paInjMod k V v).subtype
  let p : DualMod k A →ₗ[A] paInjMod k V v :=
    { toFun := fun φ =>
        ⟨⟨{ toFun := fun x => φ.toLinearMap (vertexIdem k v * x)
            map_add' := fun x y => by rw [mul_add, map_add]
            map_smul' := fun c x => by rw [mul_smul_comm, map_smul]; rfl }⟩,
         fun x => by
          change φ.toLinearMap (vertexIdem k v * (vertexIdem k v * x)) =
            φ.toLinearMap (vertexIdem k v * x)
          rw [← mul_assoc, vertexIdem_mul_self]⟩
      map_add' := fun _ _ => Subtype.ext (dualMod_ext (LinearMap.ext fun _ => rfl))
      map_smul' := fun a φ => Subtype.ext (dualMod_ext (LinearMap.ext fun x => by
        change φ.toLinearMap ((vertexIdem k v * x) * a) = φ.toLinearMap (vertexIdem k v * (x * a))
        rw [mul_assoc])) }
  have hpi : ∀ z : paInjMod k V v, p (i z) = z := fun z =>
    Subtype.ext (dualMod_ext (LinearMap.ext fun x => z.2 x))
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h, hh⟩ := (dualMod_moduleInjective (k := k) (A := A)).out f hf (i.comp g)
  exact ⟨p.comp h, fun x => by change p (h (f x)) = g x; rw [hh x]; exact hpi (g x)⟩

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paProjMod_projective (v : V) :
    Module.Projective (PathAlgebra k V) (leftIdemProj (vertexIdem k v)) := by
  let A := PathAlgebra k V
  let p : A →ₗ[A] leftIdemProj (vertexIdem k v) :=
    { toFun := fun a => ⟨a * vertexIdem k v, by
        show (a * vertexIdem k v) * vertexIdem k v = a * vertexIdem k v
        rw [mul_assoc, vertexIdem_mul_self]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun r x => Subtype.ext (mul_assoc r x _) }
  exact Module.Projective.of_split (leftIdemProj (vertexIdem k v)).subtype p
    (LinearMap.ext fun x => Subtype.ext x.2)

/-- Canonical socle functional `φ_v ∈ I_v` extracting the coefficient of `e_v`. -/
noncomputable def paSocDual (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (v : V) : paInjMod k V v :=
  ⟨⟨{ toFun := fun x => x.toFinsupp ⟨v, v, Quiver.Path.nil⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩,
   fun x => by
    classical
    change (vertexIdem k v * x).toFinsupp ⟨v, v, Quiver.Path.nil⟩ =
      x.toFinsupp ⟨v, v, Quiver.Path.nil⟩
    conv_lhs => rw [toFinsupp_eq_sum_pathBasis x, Finset.mul_sum, toFinsupp_sum]
    rw [Finsupp.finsetSum_apply]
    let p0 : QuiverPath V := ⟨v, v, Quiver.Path.nil⟩
    have hterm : ∀ p : QuiverPath V,
        (vertexIdem k v * (x.toFinsupp p • pathBasis k p)).toFinsupp p0 =
          if p = p0 then x.toFinsupp p0 else 0 := fun p => by
      rw [mul_smul_comm, vertexIdem_mul_pathBasis]
      by_cases h1 : p.2.1 = v
      · rw [if_pos h1, toFinsupp_smul, toFinsupp_pathBasis, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hp : p = p0 <;> simp [hp]
      · rw [if_neg h1, smul_zero, toFinsupp_zero, Finsupp.zero_apply,
          if_neg (fun h => h1 (by rw [h]))]
    change (∑ p ∈ x.toFinsupp.support,
      (vertexIdem k v * (x.toFinsupp p • pathBasis k p)).toFinsupp p0) = x.toFinsupp p0
    simp_rw [hterm]
    by_cases hmem : p0 ∈ x.toFinsupp.support
    · rw [Finset.sum_eq_single p0]
      · rw [if_pos rfl]
      · intro p _ hp; simp [hp]
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : p ≠ p0 := fun h => hmem (h ▸ hp)
      simp [hne]⟩

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paSocDual_ne_zero (v : V) : paSocDual k V v ≠ 0 := by
  intro h0
  have h1 := congrArg (fun z : paInjMod k V v => z.1.toLinearMap (vertexIdem k v)) h0
  change (Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : QuiverPath V) (1 : k)) ⟨v, v, Quiver.Path.nil⟩ = 0 at h1
  rw [Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paProjGen_ne_zero (v : V) :
    (⟨vertexIdem k v, vertexIdem_mul_self v⟩ : leftIdemProj (vertexIdem k v)) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun z : leftIdemProj (vertexIdem k v) =>
    z.1.toFinsupp ⟨v, v, Quiver.Path.nil⟩) h0
  change (Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : QuiverPath V) (1 : k)) ⟨v, v, Quiver.Path.nil⟩ = 0 at h1
  rw [Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma hom_paProj_eq_zero_of_lt {n : ℕ} {σ : Fin n ≃ V}
    (hσ : ∀ i j : Fin n, Nonempty (σ i ⟶ σ j) → i < j)
    {i j : Fin n} (hij : i < j)
    (f : leftIdemProj (vertexIdem k (σ i)) →ₗ[PathAlgebra k V] leftIdemProj (vertexIdem k (σ j))) :
    f = 0 := by
  let A := PathAlgebra k V
  let gen : leftIdemProj (vertexIdem k (σ i)) := ⟨vertexIdem k (σ i), vertexIdem_mul_self (σ i)⟩
  have hgen0 : f gen = 0 := by
    apply Subtype.ext
    have h1 : (f gen).1 = vertexIdem k (σ i) * (f gen).1 := by
      have hfix : vertexIdem k (σ i) • gen = gen := Subtype.ext (vertexIdem_mul_self (σ i))
      have := congrArg (fun z : leftIdemProj (vertexIdem k (σ j)) => z.1) (map_smul f (vertexIdem k (σ i)) gen)
      rw [hfix] at this
      exact this
    have h2 : (f gen).1 * vertexIdem k (σ j) = (f gen).1 := (f gen).2
    calc (f gen).1 = (f gen).1 * vertexIdem k (σ j) := h2.symm
      _ = vertexIdem k (σ i) * (f gen).1 * vertexIdem k (σ j) := by rw [← h1]
      _ = 0 := vertexIdem_mul_mul_vertexIdem_eq_zero hσ hij (f gen).1
  apply LinearMap.ext; intro x
  have hx : x = x.1 • gen := Subtype.ext x.2.symm
  rw [hx, map_smul, hgen0, smul_zero]; rfl

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma end_paProj_eq_scalar (hacyc : IsAcyclicQuiver V) (v : V)
    (f : leftIdemProj (vertexIdem k v) →ₗ[PathAlgebra k V] leftIdemProj (vertexIdem k v)) :
    ∃ c : k, ∀ x : leftIdemProj (vertexIdem k v), f x = algebraMap k (PathAlgebra k V) c • x := by
  let A := PathAlgebra k V
  let gen : leftIdemProj (vertexIdem k v) := ⟨vertexIdem k v, vertexIdem_mul_self v⟩
  let c : k := (f gen).1.toFinsupp ⟨v, v, Quiver.Path.nil⟩
  have hgen : (f gen).1 = c • vertexIdem k v := by
    have h1 : (f gen).1 = vertexIdem k v * (f gen).1 := by
      have hfix : vertexIdem k v • gen = gen := Subtype.ext (vertexIdem_mul_self v)
      have := congrArg (fun z : leftIdemProj (vertexIdem k v) => z.1) (map_smul f (vertexIdem k v) gen)
      rw [hfix] at this
      exact this
    calc (f gen).1 = (f gen).1 * vertexIdem k v := (f gen).2.symm
      _ = vertexIdem k v * (f gen).1 * vertexIdem k v := by rw [← h1]
      _ = c • vertexIdem k v := vertexIdem_mul_mul_vertexIdem_diag hacyc v (f gen).1
  refine ⟨c, fun x => ?_⟩
  have hx : x = x.1 • gen := Subtype.ext x.2.symm
  apply Subtype.ext
  rw [hx, map_smul]
  change x.1 * (f gen).1 = algebraMap k A c * (x.1 * vertexIdem k v)
  rw [hgen, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc]

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma hom_paInj_eq_zero_of_lt {n : ℕ} {σ : Fin n ≃ V}
    (hσ : ∀ i j : Fin n, Nonempty (σ i ⟶ σ j) → i < j)
    {i j : Fin n} (hij : i < j)
    (g : paInjMod k V (σ i) →ₗ[PathAlgebra k V] paInjMod k V (σ j)) :
    g = 0 := by
  let A := PathAlgebra k V
  apply LinearMap.ext; intro φ
  apply Subtype.ext; apply dualMod_ext; apply LinearMap.ext; intro x
  have hkill : vertexIdem k (σ j) • (x • φ) = 0 := by
    apply Subtype.ext; apply dualMod_ext; apply LinearMap.ext; intro y
    change φ.1.toLinearMap ((y * vertexIdem k (σ j)) * x) = 0
    rw [← φ.2 ((y * vertexIdem k (σ j)) * x), ← mul_assoc, ← mul_assoc,
      vertexIdem_mul_mul_vertexIdem_eq_zero hσ hij y, zero_mul, map_zero]
  calc (g φ).1.toLinearMap x = (g φ).1.toLinearMap (vertexIdem k (σ j) * x) := ((g φ).2 x).symm
    _ = (g φ).1.toLinearMap ((vertexIdem k (σ j) * vertexIdem k (σ j)) * x) := by
        rw [vertexIdem_mul_self]
    _ = (g φ).1.toLinearMap (vertexIdem k (σ j) * (vertexIdem k (σ j) * x)) := by rw [mul_assoc]
    _ = ((vertexIdem k (σ j) * x) • g φ).1.toLinearMap (vertexIdem k (σ j)) := rfl
    _ = (g (vertexIdem k (σ j) • (x • φ))).1.toLinearMap (vertexIdem k (σ j)) := by
        rw [mul_smul, map_smul, map_smul]
    _ = 0 := by rw [hkill, map_zero]; rfl

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma end_paInj_eq_scalar (hacyc : IsAcyclicQuiver V) (v : V)
    (g : paInjMod k V v →ₗ[PathAlgebra k V] paInjMod k V v) :
    ∃ c : k, ∀ φ : paInjMod k V v, g φ = algebraMap k (PathAlgebra k V) c • φ := by
  let A := PathAlgebra k V
  have hrank1 : ∀ ψ : paInjMod k V v,
      vertexIdem k v • ψ = algebraMap k A (ψ.1.toLinearMap (vertexIdem k v)) • paSocDual k V v := by
    intro ψ
    apply Subtype.ext; apply dualMod_ext; apply LinearMap.ext; intro x
    change ψ.1.toLinearMap (x * vertexIdem k v) =
      (paSocDual k V v).1.toLinearMap (x * algebraMap k A (ψ.1.toLinearMap (vertexIdem k v)))
    rw [← ψ.2 (x * vertexIdem k v), ← mul_assoc,
      vertexIdem_mul_mul_vertexIdem_diag hacyc v x, map_smul, smul_eq_mul]
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  let c : k := (g (paSocDual k V v)).1.toLinearMap (vertexIdem k v)
  refine ⟨c, fun φ => ?_⟩
  apply Subtype.ext; apply dualMod_ext; apply LinearMap.ext; intro x
  calc (g φ).1.toLinearMap x = (g φ).1.toLinearMap (vertexIdem k v * x) := ((g φ).2 x).symm
    _ = (g φ).1.toLinearMap ((vertexIdem k v * vertexIdem k v) * x) := by rw [vertexIdem_mul_self]
    _ = (g (vertexIdem k v • (x • φ))).1.toLinearMap (vertexIdem k v) := by
        rw [map_smul, map_smul]; rfl
    _ = (g (algebraMap k A ((x • φ).1.toLinearMap (vertexIdem k v)) • paSocDual k V v)).1.toLinearMap
          (vertexIdem k v) := by rw [hrank1 (x • φ)]
    _ = (algebraMap k A ((x • φ).1.toLinearMap (vertexIdem k v)) • g (paSocDual k V v)).1.toLinearMap
          (vertexIdem k v) := by rw [map_smul]
    _ = (g (paSocDual k V v)).1.toLinearMap (vertexIdem k v * algebraMap k A (φ.1.toLinearMap x)) := by
        change (g (paSocDual k V v)).1.toLinearMap
          (vertexIdem k v * algebraMap k A (φ.1.toLinearMap (vertexIdem k v * x))) = _
        rw [φ.2 x]
    _ = φ.1.toLinearMap x * c := by
        rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
    _ = (algebraMap k A c • φ).1.toLinearMap x := by
        change φ.1.toLinearMap x * c = φ.1.toLinearMap (x * algebraMap k A c)
        rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Hereditary dichotomy: over a finite acyclic path algebra `A = kQ`, any nonzero `A`-linear
map `f : I_u →ₗ[A] P_v` is an isomorphism! -/
lemma hom_paInj_paProj_bijective_of_ne_zero (hacyc : IsAcyclicQuiver V) (u v : V)
    (f : paInjMod k V u →ₗ[PathAlgebra k V] leftIdemProj (vertexIdem k v)) (hf : f ≠ 0) :
    Function.Bijective f := by
  let A := PathAlgebra k V
  let Im := LinearMap.range f
  let C := leftIdemProj (vertexIdem k v) ⧸ Im
  have hC_le : HasProjectiveDimensionLE (ModuleCat.of A C) 1 :=
    pathAlgebra_hasGlobalDimLE_one hacyc (ModuleCat.of A C)
  have hS : (ShortComplex.moduleCatMk Im.subtype Im.mkQ
      (by ext x; exact (Submodule.Quotient.mk_eq_zero Im).mpr x.2)).ShortExact :=
    shortExact_of_linearMaps Im.subtype Im.mkQ Subtype.val_injective (Submodule.mkQ_surjective Im)
      (by rw [Submodule.range_subtype, Submodule.ker_mkQ])
  have hP_proj : Projective (ModuleCat.of A (leftIdemProj (vertexIdem k v))) :=
    (IsProjective.iff_projective (leftIdemProj (vertexIdem k v))).mp (paProjMod_projective v)
  have hIm_lt : HasProjectiveDimensionLT (ModuleCat.of A Im) 1 :=
    (hS.hasProjectiveDimensionLT_X₃_iff 0 hP_proj).mp hC_le
  have hIm_proj : Module.Projective A Im :=
    (IsProjective.iff_projective Im).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr hIm_lt)
  -- Split f.rangeRestrict : I_u ↠ Im
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict f)
  let e1 : paInjMod k V u →ₗ[A] paInjMod k V u := s.comp f.rangeRestrict
  have he1_idem : e1.comp e1 = e1 := by
    apply LinearMap.ext; intro x
    change s (f.rangeRestrict (s (f.rangeRestrict x))) = s (f.rangeRestrict x)
    have hfs : f.rangeRestrict (s (f.rangeRestrict x)) = f.rangeRestrict x :=
      congrArg (fun h : Im →ₗ[A] Im => h (f.rangeRestrict x)) hs
    rw [hfs]
  obtain ⟨c, hc⟩ := end_paInj_eq_scalar hacyc u e1
  have hc_idem : c * c = c := by
    have h1 := congrArg (fun h : paInjMod k V u →ₗ[A] paInjMod k V u => h (paSocDual k V u)) he1_idem
    change e1 (e1 (paSocDual k V u)) = e1 (paSocDual k V u) at h1
    rw [hc, hc, ← mul_smul, ← map_mul] at h1
    have h2 := congrArg (fun z : paInjMod k V u => z.1.toLinearMap (vertexIdem k u)) h1
    change (paSocDual k V u).1.toLinearMap (vertexIdem k u * algebraMap k A (c * c)) =
      (paSocDual k V u).1.toLinearMap (vertexIdem k u * algebraMap k A c) at h2
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul,
      ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul] at h2
    have h1u : (paSocDual k V u).1.toLinearMap (vertexIdem k u) = 1 := by
      change (Finsupp.single (⟨u, u, Quiver.Path.nil⟩ : QuiverPath V) (1 : k)) ⟨u, u, Quiver.Path.nil⟩ = 1
      exact Finsupp.single_eq_same
    rw [h1u, mul_one, mul_one] at h2
    exact h2
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    apply hf
    apply LinearMap.ext; intro x
    have h1 : f.rangeRestrict (e1 x) = f.rangeRestrict x :=
      congrArg (fun h : Im →ₗ[A] Im => h (f.rangeRestrict x)) hs
    rw [hc, hc0, map_zero, zero_smul, map_zero] at h1
    exact congrArg Subtype.val h1.symm
  have hc1 : c = 1 := mul_left_cancel₀ hc_ne0 (by rw [hc_idem, mul_one])
  have hf_inj : Function.Injective f := fun x y hxy => by
    have h1 : e1 x = e1 y := by
      change s (f.rangeRestrict x) = s (f.rangeRestrict y)
      congr 1; exact Subtype.ext hxy
    rw [hc, hc, hc1, map_one, one_smul, one_smul] at h1
    exact h1
  -- Since I_u is injective, f : I_u ↪ P_v splits!
  obtain ⟨r, hr⟩ := (paInjMod_injective (k := k) (V := V) u).out f hf_inj LinearMap.id
  let e2 : leftIdemProj (vertexIdem k v) →ₗ[A] leftIdemProj (vertexIdem k v) := f.comp r
  have he2_idem : e2.comp e2 = e2 := by
    apply LinearMap.ext; intro y
    change f (r (f (r y))) = f (r y)
    rw [hr (r y)]; rfl
  obtain ⟨d, hd⟩ := end_paProj_eq_scalar hacyc v e2
  have hd_idem : d * d = d := by
    let gen : leftIdemProj (vertexIdem k v) := ⟨vertexIdem k v, vertexIdem_mul_self v⟩
    have h1 := congrArg (fun h : leftIdemProj (vertexIdem k v) →ₗ[A] leftIdemProj (vertexIdem k v) =>
      h gen) he2_idem
    change e2 (e2 gen) = e2 gen at h1
    rw [hd, hd, ← mul_smul, ← map_mul] at h1
    have h2 := congrArg (fun z : leftIdemProj (vertexIdem k v) =>
      z.1.toFinsupp ⟨v, v, Quiver.Path.nil⟩) h1
    change (algebraMap k A (d * d) * vertexIdem k v).toFinsupp ⟨v, v, Quiver.Path.nil⟩ =
      (algebraMap k A d * vertexIdem k v).toFinsupp ⟨v, v, Quiver.Path.nil⟩ at h2
    rw [← Algebra.smul_def, ← Algebra.smul_def, toFinsupp_smul, toFinsupp_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at h2
    have h1v : (vertexIdem k v).toFinsupp ⟨v, v, Quiver.Path.nil⟩ = 1 := Finsupp.single_eq_same
    rw [h1v, mul_one, mul_one] at h2
    exact h2
  have hd_ne0 : d ≠ 0 := by
    intro hd0
    apply hf
    apply LinearMap.ext; intro x
    have h1 : e2 (f x) = f x := by change f (r (f x)) = f x; rw [hr x]; rfl
    rw [hd, hd0, map_zero, zero_smul] at h1
    exact h1.symm
  have hd1 : d = 1 := mul_left_cancel₀ hd_ne0 (by rw [hd_idem, mul_one])
  have hf_surj : Function.Surjective f := fun y =>
    ⟨r y, by change e2 y = y; rw [hd, hd1, map_one, one_smul]⟩
  exact ⟨hf_inj, hf_surj⟩

abbrev paEndM (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V] : Type :=
  PathAlgebra k V × DualMod k (PathAlgebra k V)

abbrev paEndB (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V] : Type :=
  Module.End (PathAlgebra k V) (paEndM k V)

noncomputable def paEndP (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (v : V) : paEndB k V where
  toFun m := (m.1 * vertexIdem k v, 0)
  map_add' m₁ m₂ := Prod.ext (add_mul m₁.1 m₂.1 _) (add_zero (0 : DualMod k (PathAlgebra k V))).symm
  map_smul' r m := Prod.ext (mul_assoc r m.1 _) (smul_zero r).symm

noncomputable def paEndI (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (v : V) : paEndB k V where
  toFun m := (0, ⟨{ toFun := fun x => m.2.toLinearMap (vertexIdem k v * x)
                    map_add' := fun x y => by rw [mul_add, map_add]
                    map_smul' := fun c x => by rw [mul_smul_comm, map_smul]; rfl }⟩)
  map_add' _ _ := Prod.ext (add_zero (0 : PathAlgebra k V)).symm
    (dualMod_ext (LinearMap.ext fun _ => rfl))
  map_smul' r m := Prod.ext (smul_zero r).symm (dualMod_ext (LinearMap.ext fun x => by
    change m.2.toLinearMap ((vertexIdem k v * x) * r) =
      m.2.toLinearMap (vertexIdem k v * (x * r))
    rw [mul_assoc]))

noncomputable def paInclP (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (v : V) : leftIdemProj (vertexIdem k v) →ₗ[PathAlgebra k V] paEndM k V where
  toFun x := (x.1, 0)
  map_add' _ _ := Prod.ext rfl (add_zero (0 : DualMod k (PathAlgebra k V))).symm
  map_smul' r _ := Prod.ext rfl (smul_zero r).symm

noncomputable def paProjP (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (v : V) : paEndM k V →ₗ[PathAlgebra k V] leftIdemProj (vertexIdem k v) where
  toFun m := ⟨m.1 * vertexIdem k v, by
    show (m.1 * vertexIdem k v) * vertexIdem k v = m.1 * vertexIdem k v
    rw [mul_assoc, vertexIdem_mul_self]⟩
  map_add' m₁ m₂ := Subtype.ext (add_mul m₁.1 m₂.1 _)
  map_smul' r m := Subtype.ext (mul_assoc r m.1 _)

noncomputable def paInclI (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (v : V) : paInjMod k V v →ₗ[PathAlgebra k V] paEndM k V where
  toFun φ := (0, φ.1)
  map_add' _ _ := Prod.ext (add_zero (0 : PathAlgebra k V)).symm rfl
  map_smul' r _ := Prod.ext (smul_zero r).symm rfl

noncomputable def paProjI (k V : Type) [Field k] [Fintype V] [DecidableEq V] [Quiver.{0} V]
    (v : V) : paEndM k V →ₗ[PathAlgebra k V] paInjMod k V v where
  toFun m :=
    ⟨⟨{ toFun := fun x => m.2.toLinearMap (vertexIdem k v * x)
        map_add' := fun x y => by rw [mul_add, map_add]
        map_smul' := fun c x => by rw [mul_smul_comm, map_smul]; rfl }⟩,
     fun x => by
      change m.2.toLinearMap (vertexIdem k v * (vertexIdem k v * x)) =
        m.2.toLinearMap (vertexIdem k v * x)
      rw [← mul_assoc, vertexIdem_mul_self]⟩
  map_add' _ _ := Subtype.ext (dualMod_ext (LinearMap.ext fun _ => rfl))
  map_smul' r m := Subtype.ext (dualMod_ext (LinearMap.ext fun x => by
    change m.2.toLinearMap ((vertexIdem k v * x) * r) =
      m.2.toLinearMap (vertexIdem k v * (x * r))
    rw [mul_assoc]))

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paEndP_mul (u v : V) :
    paEndP k V u * paEndP k V v = if u = v then paEndP k V u else 0 := by
  apply LinearMap.ext; intro m
  by_cases huv : u = v
  · subst huv; rw [if_pos rfl]
    refine Prod.ext ?_ rfl
    change (m.1 * vertexIdem k u) * vertexIdem k u = m.1 * vertexIdem k u
    rw [mul_assoc, vertexIdem_mul_self]
  · rw [if_neg huv]
    refine Prod.ext ?_ rfl
    change (m.1 * vertexIdem k v) * vertexIdem k u = 0
    rw [mul_assoc, vertexIdem_mul_vertexIdem, if_neg (Ne.symm huv), mul_zero]

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paEndI_mul (u v : V) :
    paEndI k V u * paEndI k V v = if u = v then paEndI k V u else 0 := by
  apply LinearMap.ext; intro m
  by_cases huv : u = v
  · subst huv; rw [if_pos rfl]
    refine Prod.ext rfl (dualMod_ext (LinearMap.ext fun x => ?_))
    change m.2.toLinearMap (vertexIdem k u * (vertexIdem k u * x)) =
      m.2.toLinearMap (vertexIdem k u * x)
    rw [← mul_assoc, vertexIdem_mul_self]
  · rw [if_neg huv]
    refine Prod.ext rfl (dualMod_ext (LinearMap.ext fun x => ?_))
    change m.2.toLinearMap (vertexIdem k v * (vertexIdem k u * x)) = 0
    rw [← mul_assoc, vertexIdem_mul_vertexIdem, if_neg (Ne.symm huv), zero_mul, map_zero]

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paEndP_mul_paEndI (u v : V) : paEndP k V u * paEndI k V v = 0 :=
  LinearMap.ext fun _ => Prod.ext (zero_mul _) rfl

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paEndI_mul_paEndP (u v : V) : paEndI k V u * paEndP k V v = 0 :=
  LinearMap.ext fun _ => Prod.ext rfl (dualMod_ext (LinearMap.ext fun _ => rfl))

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paEnd_sum_one : (∑ v : V, paEndP k V v) + (∑ v : V, paEndI k V v) = 1 := by
  apply LinearMap.ext; intro m
  change (∑ v : V, paEndP k V v) m + (∑ v : V, paEndI k V v) m = m
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  refine Prod.ext ?_ (dualMod_ext (LinearMap.ext fun x => ?_))
  · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    change (∑ v : V, m.1 * vertexIdem k v) + (∑ _ : V, (0 : PathAlgebra k V)) = m.1
    rw [Finset.sum_const_zero, add_zero, ← Finset.mul_sum, sum_vertexIdem, mul_one]
  · rw [Prod.snd_add, dualMod_add_apply, Prod.snd_sum, Prod.snd_sum]
    have h0 : (∑ _ : V, (0 : DualMod k (PathAlgebra k V))).toLinearMap x = 0 := by
      rw [Finset.sum_const_zero]; rfl
    have hs : ∀ (s : Finset V) (h : V → DualMod k (PathAlgebra k V)),
        (∑ v ∈ s, h v).toLinearMap x = ∑ v ∈ s, (h v).toLinearMap x := fun s h => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dualMod_add_apply, ih]
    change (∑ _ : V, (0 : DualMod k (PathAlgebra k V))).toLinearMap x +
      (∑ v : V, (paEndI k V v m).2).toLinearMap x = m.2.toLinearMap x
    rw [h0, zero_add, hs]
    change (∑ v : V, m.2.toLinearMap (vertexIdem k v * x)) = m.2.toLinearMap x
    rw [← map_sum, ← Finset.sum_mul, sum_vertexIdem, one_mul]

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paProjP_comp_paInclP (v : V) : (paProjP k V v).comp (paInclP k V v) = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext x.2

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paProjI_comp_paInclI (v : V) : (paProjI k V v).comp (paInclI k V v) = LinearMap.id :=
  LinearMap.ext fun φ => Subtype.ext (dualMod_ext (LinearMap.ext fun x => φ.2 x))

def mat2 {α : Type} (a00 a01 a10 a11 : α) : Fin 2 → Fin 2 → α
  | 0, 0 => a00
  | 0, 1 => a01
  | 1, 0 => a10
  | 1, 1 => a11

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paEndB_smul_eq (c : k) (f : paEndB k V) :
    c • f = @HSMul.hSMul k (paEndB k V) (paEndB k V)
      (@instHSMul k (paEndB k V) (endAlgebraK k (PathAlgebra k V) (paEndM k V)).toSMul) c f := by
  apply LinearMap.ext; intro m
  refine Prod.ext ?_ (dualMod_ext (LinearMap.ext fun x => ?_))
  · change c • (f m).1 = algebraMap k (PathAlgebra k V) c * (f m).1
    exact Algebra.smul_def c (f m).1
  · change c * (f m).2.toLinearMap x = (f m).2.toLinearMap (x * algebraMap k (PathAlgebra k V) c)
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paEndP_diag (hacyc : IsAcyclicQuiver V) (v : V) (b : paEndB k V) :
    ∃ c : k, paEndP k V v * b * paEndP k V v = c • paEndP k V v := by
  obtain ⟨c, hc⟩ := end_paProj_eq_scalar (k := k) hacyc v
    ((paProjP k V v).comp (b.comp (paInclP k V v)))
  refine ⟨c, LinearMap.ext fun m => ?_⟩
  have h1 := congrArg (fun z => paInclP k V v z) (hc (paProjP k V v m))
  rw [map_smul] at h1
  rw [paEndB_smul_eq]
  exact h1

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma paEndI_diag (hacyc : IsAcyclicQuiver V) (v : V) (b : paEndB k V) :
    ∃ c : k, paEndI k V v * b * paEndI k V v = c • paEndI k V v := by
  obtain ⟨c, hc⟩ := end_paInj_eq_scalar (k := k) hacyc v
    ((paProjI k V v).comp (b.comp (paInclI k V v)))
  refine ⟨c, LinearMap.ext fun m => ?_⟩
  have h1 := congrArg (fun z => paInclI k V v z) (hc (paProjI k V v m))
  rw [map_smul] at h1
  rw [paEndB_smul_eq]
  exact h1

omit [∀ i j : V, Fintype (i ⟶ j)] in
lemma heredEnd_rank2_block (hacyc : IsAcyclicQuiver V) (v w : V)
    (ψ : paInjMod k V w ≃ₗ[PathAlgebra k V] leftIdemProj (vertexIdem k v)) :
    let e := paEndP k V v + paEndI k V w
    ∃ (r : ℕ) (_ : 0 < r) (u : Fin r → Fin r → paEndB k V),
      (∀ a b, e * u a b = u a b ∧ u a b * e = u a b) ∧
      (∑ a : Fin r, u a a = e) ∧
      (∀ a b c d, u a b * u c d = if b = c then u a d else 0) ∧
      (∀ b : paEndB k V, ∃ c : Fin r → Fin r → k, e * b * e = ∑ a, ∑ d, c a d • u a d) := by
  let u00 : paEndB k V := paEndP k V v
  let u11 : paEndB k V := paEndI k V w
  let u01 : paEndB k V := (paInclP k V v).comp (ψ.toLinearMap.comp (paProjI k V w))
  let u10 : paEndB k V := (paInclI k V w).comp (ψ.symm.toLinearMap.comp (paProjP k V v))
  have h00_00 : u00 * u00 = u00 := by rw [paEndP_mul, if_pos rfl]
  have h11_11 : u11 * u11 = u11 := by rw [paEndI_mul, if_pos rfl]
  have h00_11 : u00 * u11 = 0 := paEndP_mul_paEndI v w
  have h11_00 : u11 * u00 = 0 := paEndI_mul_paEndP w v
  have h00_01 : u00 * u01 = u01 := LinearMap.ext fun m => by
    change paInclP k V v (paProjP k V v (paInclP k V v (ψ (paProjI k V w m)))) = _
    have := congrArg (fun f => f (ψ (paProjI k V w m))) (paProjP_comp_paInclP (k := k) v)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this]; rfl
  have h01_11 : u01 * u11 = u01 := LinearMap.ext fun m => by
    change paInclP k V v (ψ (paProjI k V w (paInclI k V w (paProjI k V w m)))) = _
    have := congrArg (fun f => f (paProjI k V w m)) (paProjI_comp_paInclI (k := k) w)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this]; rfl
  have h11_10 : u11 * u10 = u10 := LinearMap.ext fun m => by
    change paInclI k V w (paProjI k V w (paInclI k V w (ψ.symm (paProjP k V v m)))) = _
    have := congrArg (fun f => f (ψ.symm (paProjP k V v m))) (paProjI_comp_paInclI (k := k) w)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this]; rfl
  have h10_00 : u10 * u00 = u10 := LinearMap.ext fun m => by
    change paInclI k V w (ψ.symm (paProjP k V v (paInclP k V v (paProjP k V v m)))) = _
    have := congrArg (fun f => f (paProjP k V v m)) (paProjP_comp_paInclP (k := k) v)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this]; rfl
  have h01_10 : u01 * u10 = u00 := LinearMap.ext fun m => by
    change paInclP k V v (ψ (paProjI k V w (paInclI k V w (ψ.symm (paProjP k V v m))))) =
      paInclP k V v (paProjP k V v m)
    have := congrArg (fun f => f (ψ.symm (paProjP k V v m))) (paProjI_comp_paInclI (k := k) w)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this, LinearEquiv.apply_symm_apply]
  have h10_01 : u10 * u01 = u11 := LinearMap.ext fun m => by
    change paInclI k V w (ψ.symm (paProjP k V v (paInclP k V v (ψ (paProjI k V w m))))) =
      paInclI k V w (paProjI k V w m)
    have := congrArg (fun f => f (ψ (paProjI k V w m))) (paProjP_comp_paInclP (k := k) v)
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this, LinearEquiv.symm_apply_apply]
  have h00_10 : u00 * u10 = 0 := LinearMap.ext fun _ => Prod.ext (zero_mul _) rfl
  have h11_01 : u11 * u01 = 0 := LinearMap.ext fun _ =>
    Prod.ext rfl (dualMod_ext (LinearMap.ext fun _ => rfl))
  have h01_00 : u01 * u00 = 0 := LinearMap.ext fun m => by
    change paInclP k V v (ψ (paProjI k V w (paEndP k V v m))) = 0
    have hz : paProjI k V w (paEndP k V v m) = 0 :=
      Subtype.ext (dualMod_ext (LinearMap.ext fun _ => rfl))
    rw [hz, map_zero, map_zero]
  have h10_11 : u10 * u11 = 0 := LinearMap.ext fun m => by
    change paInclI k V w (ψ.symm (paProjP k V v (paEndI k V w m))) = 0
    have hz : paProjP k V v (paEndI k V w m) = 0 := Subtype.ext (zero_mul _)
    rw [hz, map_zero, map_zero]
  have h01_01 : u01 * u01 = 0 := LinearMap.ext fun m => by
    change paInclP k V v (ψ (paProjI k V w (paInclP k V v (ψ (paProjI k V w m))))) = 0
    have hz : paProjI k V w (paInclP k V v (ψ (paProjI k V w m))) = 0 :=
      Subtype.ext (dualMod_ext (LinearMap.ext fun _ => rfl))
    rw [hz, map_zero, map_zero]
  have h10_10 : u10 * u10 = 0 := LinearMap.ext fun m => by
    change paInclI k V w (ψ.symm (paProjP k V v (paInclI k V w (ψ.symm (paProjP k V v m))))) = 0
    have hz : paProjP k V v (paInclI k V w (ψ.symm (paProjP k V v m))) = 0 :=
      Subtype.ext (zero_mul _)
    rw [hz, map_zero, map_zero]
  have hu_mul : ∀ a b c d : Fin 2,
      mat2 u00 u01 u10 u11 a b * mat2 u00 u01 u10 u11 c d =
        if b = c then mat2 u00 u01 u10 u11 a d else 0 := by
    intro a b c d
    match a, b, c, d with
    | 0, 0, 0, 0 => simp [mat2, h00_00]
    | 0, 0, 0, 1 => simp [mat2, h00_01]
    | 0, 0, 1, 0 => simp [mat2, h00_10]
    | 0, 0, 1, 1 => simp [mat2, h00_11]
    | 0, 1, 0, 0 => simp [mat2, h01_00]
    | 0, 1, 0, 1 => simp [mat2, h01_01]
    | 0, 1, 1, 0 => simp [mat2, h01_10]
    | 0, 1, 1, 1 => simp [mat2, h01_11]
    | 1, 0, 0, 0 => simp [mat2, h10_00]
    | 1, 0, 0, 1 => simp [mat2, h10_01]
    | 1, 0, 1, 0 => simp [mat2, h10_10]
    | 1, 0, 1, 1 => simp [mat2, h10_11]
    | 1, 1, 0, 0 => simp [mat2, h11_00]
    | 1, 1, 0, 1 => simp [mat2, h11_01]
    | 1, 1, 1, 0 => simp [mat2, h11_10]
    | 1, 1, 1, 1 => simp [mat2, h11_11]
  have hu_sum : ∑ a : Fin 2, mat2 u00 u01 u10 u11 a a = paEndP k V v + paEndI k V w := by
    rw [Fin.sum_univ_two]; rfl
  refine ⟨2, by omega, mat2 u00 u01 u10 u11, ?_, hu_sum, hu_mul, ?_⟩
  · intro a b
    constructor
    · rw [← hu_sum, Finset.sum_mul, Fin.sum_univ_two, hu_mul, hu_mul]
      match a with | 0 => simp | 1 => simp
    · rw [← hu_sum, Finset.mul_sum, Fin.sum_univ_two, hu_mul, hu_mul]
      match b with | 0 => simp | 1 => simp
  · intro b
    have hcoeff : ∀ a d : Fin 2, ∃ c : k,
        mat2 u00 u01 u10 u11 0 0 * (mat2 u00 u01 u10 u11 0 a * b * mat2 u00 u01 u10 u11 d 0) *
          mat2 u00 u01 u10 u11 0 0 = c • mat2 u00 u01 u10 u11 0 0 := fun a d =>
      paEndP_diag hacyc v (mat2 u00 u01 u10 u11 0 a * b * mat2 u00 u01 u10 u11 d 0)
    choose c hc using hcoeff
    refine ⟨c, ?_⟩
    rw [← hu_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsmul_mul : ∀ (s : k) (x y z : paEndB k V), x * (s • y) * z = s • (x * y * z) := by
      intro s x y z
      apply LinearMap.ext; intro m
      change x (s • y (z m)) = s • x (y (z m))
      have hxs : ∀ (u : paEndM k V), x (s • u) = s • x u := fun u => by
        have h1 : s • u = algebraMap k (PathAlgebra k V) s • u := by
          refine Prod.ext (Algebra.smul_def s u.1) (dualMod_ext (LinearMap.ext fun t => ?_))
          change s * u.2.toLinearMap t = u.2.toLinearMap (t * algebraMap k (PathAlgebra k V) s)
          rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
        have h2 : s • x u = algebraMap k (PathAlgebra k V) s • x u := by
          refine Prod.ext (Algebra.smul_def s (x u).1) (dualMod_ext (LinearMap.ext fun t => ?_))
          change s * (x u).2.toLinearMap t =
            (x u).2.toLinearMap (t * algebraMap k (PathAlgebra k V) s)
          rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul]
        rw [h1, h2, map_smul]
      exact hxs (y (z m))
    calc mat2 u00 u01 u10 u11 a a * b * mat2 u00 u01 u10 u11 d d
        = (mat2 u00 u01 u10 u11 a 0 * mat2 u00 u01 u10 u11 0 a) * b *
            (mat2 u00 u01 u10 u11 d 0 * mat2 u00 u01 u10 u11 0 d) := by
          rw [hu_mul, hu_mul]; simp
      _ = mat2 u00 u01 u10 u11 a 0 *
            (mat2 u00 u01 u10 u11 0 0 *
              (mat2 u00 u01 u10 u11 0 a * b * mat2 u00 u01 u10 u11 d 0) *
              mat2 u00 u01 u10 u11 0 0) *
            mat2 u00 u01 u10 u11 0 d := by
          have h1 : mat2 u00 u01 u10 u11 a 0 =
              mat2 u00 u01 u10 u11 a 0 * mat2 u00 u01 u10 u11 0 0 := by rw [hu_mul]; simp
          have h2 : mat2 u00 u01 u10 u11 0 d =
              mat2 u00 u01 u10 u11 0 0 * mat2 u00 u01 u10 u11 0 d := by rw [hu_mul]; simp
          conv_lhs => rw [h1, h2]
          simp [mul_assoc]
      _ = mat2 u00 u01 u10 u11 a 0 * (c a d • mat2 u00 u01 u10 u11 0 0) *
            mat2 u00 u01 u10 u11 0 d := by rw [hc a d]
      _ = c a d • (mat2 u00 u01 u10 u11 a 0 * mat2 u00 u01 u10 u11 0 0 *
            mat2 u00 u01 u10 u11 0 d) := hsmul_mul _ _ _ _
      _ = c a d • mat2 u00 u01 u10 u11 a d := by rw [hu_mul, if_pos rfl, hu_mul, if_pos rfl]

theorem result2b_hereditary (k : Type) [Field k] (V : Type) [Fintype V] [DecidableEq V]
    [Quiver.{0} V] [∀ i j : V, Fintype (i ⟶ j)] (hacyc : IsAcyclicQuiver V) :
    HasFiniteGlobalDim
      (Module.End (PathAlgebra k V)
        (PathAlgebra k V × DualMod k (PathAlgebra k V))) := by
  classical
  let A := PathAlgebra k V
  let n := Fintype.card V
  obtain ⟨σ, hσ⟩ := exists_topological_order hacyc
  have hPP_tri : ∀ {i j : Fin n}, j < i → ∀ b : paEndB k V, paEndP k V (σ i) * b * paEndP k V (σ j) = 0 :=
    fun {i j} hji b => by
      have h0 := hom_paProj_eq_zero_of_lt (k := k) hσ hji
        ((paProjP k V (σ i)).comp (b.comp (paInclP k V (σ j))))
      calc paEndP k V (σ i) * b * paEndP k V (σ j)
          = (paInclP k V (σ i)).comp
              (((paProjP k V (σ i)).comp (b.comp (paInclP k V (σ j)))).comp (paProjP k V (σ j))) :=
            LinearMap.ext fun _ => rfl
        _ = 0 := by rw [h0]; simp
  have hII_tri : ∀ {i j : Fin n}, j < i → ∀ b : paEndB k V, paEndI k V (σ i) * b * paEndI k V (σ j) = 0 :=
    fun {i j} hji b => by
      have h0 := hom_paInj_eq_zero_of_lt (k := k) hσ hji
        ((paProjI k V (σ i)).comp (b.comp (paInclI k V (σ j))))
      calc paEndI k V (σ i) * b * paEndI k V (σ j)
          = (paInclI k V (σ i)).comp
              (((paProjI k V (σ i)).comp (b.comp (paInclI k V (σ j)))).comp (paProjI k V (σ j))) :=
            LinearMap.ext fun _ => rfl
        _ = 0 := by rw [h0]; simp
  -- Classify projective-injective summands: IsProjI w ↔ ∃ v, I_{σ w} ≃ P_{σ v}
  let IsProjI : Fin n → Prop := fun w =>
    ∃ v : Fin n, Nonempty (paInjMod k V (σ w) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v)))
  have hiso_uniq_w : ∀ {w₁ w₂ v : Fin n},
      Nonempty (paInjMod k V (σ w₁) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v))) →
      Nonempty (paInjMod k V (σ w₂) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v))) →
      w₁ = w₂ := by
    rintro w₁ w₂ v ⟨e₁⟩ ⟨e₂⟩
    let iso : paInjMod k V (σ w₁) ≃ₗ[A] paInjMod k V (σ w₂) := e₁.trans e₂.symm
    rcases lt_trichotomy w₁ w₂ with hlt | heq | hgt
    · have h0 := hom_paInj_eq_zero_of_lt (k := k) hσ hlt iso.toLinearMap
      have hne : iso (paSocDual k V (σ w₁)) = 0 := congrArg (fun f => f (paSocDual k V (σ w₁))) h0
      exact absurd (iso.injective (hne.trans (map_zero iso).symm)) (paSocDual_ne_zero (σ w₁))
    · exact heq
    · have h0 := hom_paInj_eq_zero_of_lt (k := k) hσ hgt iso.symm.toLinearMap
      have hne : iso.symm (paSocDual k V (σ w₂)) = 0 :=
        congrArg (fun f => f (paSocDual k V (σ w₂))) h0
      exact absurd (iso.symm.injective (hne.trans (map_zero iso.symm).symm))
        (paSocDual_ne_zero (σ w₂))
  have hiso_uniq_v : ∀ {w v₁ v₂ : Fin n},
      Nonempty (paInjMod k V (σ w) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v₁))) →
      Nonempty (paInjMod k V (σ w) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v₂))) →
      v₁ = v₂ := by
    rintro w v₁ v₂ ⟨e₁⟩ ⟨e₂⟩
    let iso : leftIdemProj (vertexIdem k (σ v₁)) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v₂)) :=
      e₁.symm.trans e₂
    rcases lt_trichotomy v₁ v₂ with hlt | heq | hgt
    · have h0 := hom_paProj_eq_zero_of_lt (k := k) hσ hlt iso.toLinearMap
      let gen : leftIdemProj (vertexIdem k (σ v₁)) := ⟨vertexIdem k (σ v₁), vertexIdem_mul_self _⟩
      have hne : iso gen = 0 := congrArg (fun f => f gen) h0
      exact absurd (iso.injective (hne.trans (map_zero iso).symm)) (paProjGen_ne_zero (σ v₁))
    · exact heq
    · have h0 := hom_paProj_eq_zero_of_lt (k := k) hσ hgt iso.symm.toLinearMap
      let gen : leftIdemProj (vertexIdem k (σ v₂)) := ⟨vertexIdem k (σ v₂), vertexIdem_mul_self _⟩
      have hne : iso.symm gen = 0 := congrArg (fun f => f gen) h0
      exact absurd (iso.symm.injective (hne.trans (map_zero iso.symm).symm))
        (paProjGen_ne_zero (σ v₂))
  let matchI : Fin n → Option (Fin n) := fun v =>
    if h : ∃ w : Fin n, Nonempty (paInjMod k V (σ w) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v)))
    then some (Classical.choose h) else none
  have hmatchI_some : ∀ {v w : Fin n}, matchI v = some w →
      Nonempty (paInjMod k V (σ w) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v))) := by
    intro v w h
    dsimp only [matchI] at h
    split_ifs at h with hex
    · cases h; exact Classical.choose_spec hex
  have hmatchI_inj : ∀ {v₁ v₂ w : Fin n}, matchI v₁ = some w → matchI v₂ = some w → v₁ = v₂ :=
    fun h₁ h₂ => hiso_uniq_v (hmatchI_some h₁) (hmatchI_some h₂)
  have hmatchI_of_iso : ∀ {w v : Fin n},
      Nonempty (paInjMod k V (σ w) ≃ₗ[A] leftIdemProj (vertexIdem k (σ v))) →
      matchI v = some w := by
    intro w v hiso
    have hex : ∃ w' : Fin n, Nonempty (paInjMod k V (σ w') ≃ₗ[A] leftIdemProj (vertexIdem k (σ v))) :=
      ⟨w, hiso⟩
    dsimp only [matchI]
    rw [dif_pos hex]
    congr 1
    exact hiso_uniq_w (Classical.choose_spec hex) hiso
  let S_nonproj : Finset (Fin n) := Finset.univ.filter (fun w => ¬ IsProjI w)
  let m := S_nonproj.card
  let embNP : Fin m ↪o Fin n := S_nonproj.orderEmbOfFin rfl
  have hembNP_not_proj : ∀ t : Fin m, ¬ IsProjI (embNP t) := fun t =>
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S_nonproj rfl t)).2
  have hembNP_ne_match : ∀ (t : Fin m) (v w : Fin n), matchI v = some w → embNP t ≠ w := by
    intro t v w hw heq
    apply hembNP_not_proj t
    rw [heq]
    exact ⟨v, hmatchI_some hw⟩
  -- Define the m + n block idempotents E : Fin (m + n) → paEndB k V
  let E : Fin (m + n) → paEndB k V := fun idx =>
    if h : idx.1 < m then
      paEndI k V (σ (embNP ⟨idx.1, h⟩))
    else
      let v : Fin n := ⟨idx.1 - m, by omega⟩
      match matchI v with
      | none => paEndP k V (σ v)
      | some w => paEndP k V (σ v) + paEndI k V (σ w)
  have hE_orth : ∀ i j : Fin (m + n), E i * E j = if i = j then E i else 0 := by
    intro i j
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · simp only [E, dif_pos hi, dif_pos hj]
      rw [paEndI_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : σ (embNP ⟨i.1, hi⟩) ≠ σ (embNP ⟨j.1, hj⟩) := fun h =>
          hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) (embNP.injective (σ.injective h))))
        simp [hij, hne]
    · have hij : i ≠ j := fun h => by subst h; exact hj hi
      simp only [E, dif_pos hi, dif_neg hj, if_neg hij]
      generalize hw : matchI ⟨j.1 - m, by omega⟩ = opt
      cases opt with
      | none => exact paEndI_mul_paEndP _ _
      | some w =>
        rw [mul_add, paEndI_mul_paEndP, zero_add, paEndI_mul]
        have hne : σ (embNP ⟨i.1, hi⟩) ≠ σ w := fun h =>
          hembNP_ne_match ⟨i.1, hi⟩ ⟨j.1 - m, by omega⟩ w hw (σ.injective h)
        simp [hne]
    · have hij : i ≠ j := fun h => by subst h; exact hi hj
      simp only [E, dif_neg hi, dif_pos hj, if_neg hij]
      generalize hw : matchI ⟨i.1 - m, by omega⟩ = opt
      cases opt with
      | none => exact paEndP_mul_paEndI _ _
      | some w =>
        rw [add_mul, paEndP_mul_paEndI, zero_add, paEndI_mul]
        have hne : σ w ≠ σ (embNP ⟨j.1, hj⟩) := fun h =>
          hembNP_ne_match ⟨j.1, hj⟩ ⟨i.1 - m, by omega⟩ w hw (σ.injective h).symm
        simp [hne]
    · simp only [E, dif_neg hi, dif_neg hj]
      let vi : Fin n := ⟨i.1 - m, by omega⟩
      let vj : Fin n := ⟨j.1 - m, by omega⟩
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        cases matchI vi with
        | none => rw [paEndP_mul, if_pos rfl]
        | some w =>
          rw [add_mul, mul_add, mul_add, paEndP_mul, paEndP_mul_paEndI, paEndI_mul_paEndP,
            paEndI_mul]
          simp
      · rw [if_neg hij]
        have hvivj : vi ≠ vj := fun h => hij (Fin.ext (by
          have := congrArg Fin.val h; dsimp only [vi, vj] at this; omega))
        have hσne : σ vi ≠ σ vj := fun h => hvivj (σ.injective h)
        generalize hwi : matchI vi = opti
        generalize hwj : matchI vj = optj
        cases opti with
        | none =>
          cases optj with
          | none => rw [paEndP_mul, if_neg hσne]
          | some wj => rw [mul_add, paEndP_mul, paEndP_mul_paEndI, if_neg hσne, add_zero]
        | some wi =>
          cases optj with
          | none => rw [add_mul, paEndP_mul, paEndI_mul_paEndP, if_neg hσne, add_zero]
          | some wj =>
            have hwne : σ wi ≠ σ wj := fun h =>
              hvivj (hmatchI_inj hwi (σ.injective h ▸ hwj))
            rw [add_mul, mul_add, mul_add, paEndP_mul, paEndP_mul_paEndI, paEndI_mul_paEndP,
              paEndI_mul, if_neg hσne, if_neg hwne]
            simp
  have hE_sum : ∑ idx : Fin (m + n), E idx = 1 := by
    rw [Fin.sum_univ_add]
    have hleft : (∑ t : Fin m, E (Fin.castAdd n t)) = ∑ w ∈ S_nonproj, paEndI k V (σ w) := by
      have heq : (∑ t : Fin m, E (Fin.castAdd n t)) = ∑ t : Fin m, paEndI k V (σ (embNP t)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp [E, t.2]
      rw [heq]
      refine Finset.sum_bij (fun t _ => embNP t)
        (fun t _ => Finset.orderEmbOfFin_mem S_nonproj rfl t)
        (fun t₁ _ t₂ _ h => embNP.injective h)
        (fun w hw => ?_)
        (fun _ _ => rfl)
      have hw' : w ∈ Set.range embNP := by
        rw [Finset.range_orderEmbOfFin S_nonproj rfl]; exact hw
      rcases hw' with ⟨t, rfl⟩
      exact ⟨t, Finset.mem_univ t, rfl⟩
    have hright : (∑ v : Fin n, E (Fin.natAdd m v)) =
        (∑ v : Fin n, paEndP k V (σ v)) + ∑ w ∈ Finset.univ.filter IsProjI, paEndI k V (σ w) := by
      let optVal : Option (Fin n) → paEndB k V := fun o =>
        match o with | none => 0 | some w => paEndI k V (σ w)
      have hE_nat : ∀ v : Fin n, E (Fin.natAdd m v) =
          paEndP k V (σ v) + optVal (matchI v) := fun v => by
        have hnot : ¬ (m + v.1 < m) := by omega
        have hsub : (⟨m + v.1 - m, by omega⟩ : Fin n) = v := Fin.ext (Nat.add_sub_cancel_left m v.1)
        simp only [E, Fin.val_natAdd, dif_neg hnot, hsub, optVal]
        cases matchI v <;> simp
      simp_rw [hE_nat, Finset.sum_add_distrib]
      congr 1
      let S_hasI : Finset (Fin n) := Finset.univ.filter (fun v => (matchI v).isSome)
      have hopt : ∀ (o : Option (Fin n)) (ho : o.isSome = true),
          optVal o = paEndI k V (σ (o.get ho)) := by
        intro o; cases o with | none => intro ho; simp at ho | some w => intro _; rfl
      rw [← Finset.sum_subset (Finset.subset_univ S_hasI)]
      · refine Finset.sum_bij
          (fun v hv => Option.get (matchI v) (Finset.mem_filter.mp hv).2)
          (fun v hv => by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, v, ?_⟩
            exact hmatchI_some (Option.some_get (Finset.mem_filter.mp hv).2).symm)
          (fun v₁ hv₁ v₂ hv₂ heq => by
            have h1 := (Option.some_get (Finset.mem_filter.mp hv₁).2).symm
            have h2 := (Option.some_get (Finset.mem_filter.mp hv₂).2).symm
            rw [heq] at h1
            exact hmatchI_inj h1 h2)
          (fun w hw => by
            rcases (Finset.mem_filter.mp hw).2 with ⟨v, hiso⟩
            have hmv : matchI v = some w := hmatchI_of_iso hiso
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [hmv]; rfl⟩, ?_⟩
            simp [hmv])
          (fun v hv => hopt (matchI v) (Finset.mem_filter.mp hv).2)
      · intro v _ hv
        have hnone : matchI v = none := by
          cases h : matchI v with
          | none => rfl
          | some w => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by rw [h]; rfl⟩) hv
        rw [hnone]
    rw [hleft, hright]
    have hI_split : (∑ w ∈ S_nonproj, paEndI k V (σ w)) +
        (∑ w ∈ Finset.univ.filter IsProjI, paEndI k V (σ w)) =
        ∑ w : Fin n, paEndI k V (σ w) := by
      rw [add_comm]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ IsProjI (fun w => paEndI k V (σ w))
    have hP_all : (∑ v : Fin n, paEndP k V (σ v)) = ∑ v : V, paEndP k V v :=
      Fintype.sum_equiv σ (fun v => paEndP k V (σ v)) (paEndP k V) (fun _ => rfl)
    have hI_all : (∑ w : Fin n, paEndI k V (σ w)) = ∑ w : V, paEndI k V w :=
      Fintype.sum_equiv σ (fun w => paEndI k V (σ w)) (paEndI k V) (fun _ => rfl)
    calc (∑ w ∈ S_nonproj, paEndI k V (σ w)) +
          ((∑ v : Fin n, paEndP k V (σ v)) + ∑ w ∈ Finset.univ.filter IsProjI, paEndI k V (σ w))
        = (∑ v : Fin n, paEndP k V (σ v)) +
          ((∑ w ∈ S_nonproj, paEndI k V (σ w)) + ∑ w ∈ Finset.univ.filter IsProjI, paEndI k V (σ w)) := by abel
      _ = (∑ v : V, paEndP k V v) + ∑ w : V, paEndI k V w := by rw [hI_split, hP_all, hI_all]
      _ = 1 := paEnd_sum_one
  have hNP_to_P : ∀ (u v : Fin n), ¬ IsProjI u → ∀ b : paEndB k V, paEndP k V (σ v) * b * paEndI k V (σ u) = 0 := by
    intro u v hnp b
    let f : paInjMod k V (σ u) →ₗ[A] leftIdemProj (vertexIdem k (σ v)) :=
      (paProjP k V (σ v)).comp (b.comp (paInclI k V (σ u)))
    have hf0 : f = 0 := by
      by_contra hne
      have hbij := hom_paInj_paProj_bijective_of_ne_zero hacyc (σ u) (σ v) f hne
      exact hnp ⟨v, ⟨LinearEquiv.ofBijective f hbij⟩⟩
    calc paEndP k V (σ v) * b * paEndI k V (σ u)
        = (paInclP k V (σ v)).comp (f.comp (paProjI k V (σ u))) := LinearMap.ext fun _ => rfl
      _ = 0 := by rw [hf0]; simp
  have hNP_to_isoI : ∀ (u v w : Fin n), ¬ IsProjI u → matchI v = some w →
      ∀ b : paEndB k V, paEndI k V (σ w) * b * paEndI k V (σ u) = 0 := by
    intro u v w hnp hw b
    obtain ⟨ψ⟩ := hmatchI_some hw
    let f : paInjMod k V (σ u) →ₗ[A] paInjMod k V (σ w) :=
      (paProjI k V (σ w)).comp (b.comp (paInclI k V (σ u)))
    have hcomp0 : ψ.toLinearMap.comp f = 0 := by
      by_contra hne
      have hbij := hom_paInj_paProj_bijective_of_ne_zero hacyc (σ u) (σ v) (ψ.toLinearMap.comp f) hne
      exact hnp ⟨v, ⟨LinearEquiv.ofBijective _ hbij⟩⟩
    have hf0 : f = 0 := LinearMap.ext fun x =>
      ψ.injective (by rw [LinearMap.zero_apply, map_zero]; exact congrArg (fun g => g x) hcomp0)
    calc paEndI k V (σ w) * b * paEndI k V (σ u)
        = (paInclI k V (σ w)).comp (f.comp (paProjI k V (σ u))) := LinearMap.ext fun _ => rfl
      _ = 0 := by rw [hf0]; simp
  have hiso_tri_IP : ∀ {v₁ v₂ w₁ : Fin n}, v₁ < v₂ → matchI v₁ = some w₁ →
      ∀ b : paEndB k V, paEndP k V (σ v₂) * b * paEndI k V (σ w₁) = 0 := by
    intro v₁ v₂ w₁ hlt hw₁ b
    obtain ⟨ψ₁⟩ := hmatchI_some hw₁
    let f : paInjMod k V (σ w₁) →ₗ[A] leftIdemProj (vertexIdem k (σ v₂)) :=
      (paProjP k V (σ v₂)).comp (b.comp (paInclI k V (σ w₁)))
    have h0 := hom_paProj_eq_zero_of_lt (k := k) hσ hlt (f.comp ψ₁.symm.toLinearMap)
    have hf0 : f = 0 := LinearMap.ext fun x => by
      have := congrArg (fun g => g (ψ₁ x)) h0
      simpa using this
    calc paEndP k V (σ v₂) * b * paEndI k V (σ w₁)
        = (paInclP k V (σ v₂)).comp (f.comp (paProjI k V (σ w₁))) := LinearMap.ext fun _ => rfl
      _ = 0 := by rw [hf0]; simp
  have hiso_tri_PI : ∀ {v₁ v₂ w₂ : Fin n}, v₁ < v₂ → matchI v₂ = some w₂ →
      ∀ b : paEndB k V, paEndI k V (σ w₂) * b * paEndP k V (σ v₁) = 0 := by
    intro v₁ v₂ w₂ hlt hw₂ b
    obtain ⟨ψ₂⟩ := hmatchI_some hw₂
    let f : leftIdemProj (vertexIdem k (σ v₁)) →ₗ[A] paInjMod k V (σ w₂) :=
      (paProjI k V (σ w₂)).comp (b.comp (paInclP k V (σ v₁)))
    have h0 := hom_paProj_eq_zero_of_lt (k := k) hσ hlt (ψ₂.toLinearMap.comp f)
    have hf0 : f = 0 := LinearMap.ext fun x =>
      ψ₂.injective (by rw [LinearMap.zero_apply, map_zero]; exact congrArg (fun g => g x) h0)
    calc paEndI k V (σ w₂) * b * paEndP k V (σ v₁)
        = (paInclI k V (σ w₂)).comp (f.comp (paProjP k V (σ v₁))) := LinearMap.ext fun _ => rfl
      _ = 0 := by rw [hf0]; simp
  have hiso_tri_II : ∀ {v₁ v₂ w₁ w₂ : Fin n}, v₁ < v₂ → matchI v₁ = some w₁ → matchI v₂ = some w₂ →
      ∀ b : paEndB k V, paEndI k V (σ w₂) * b * paEndI k V (σ w₁) = 0 := by
    intro v₁ v₂ w₁ w₂ hlt hw₁ hw₂ b
    obtain ⟨ψ₁⟩ := hmatchI_some hw₁
    obtain ⟨ψ₂⟩ := hmatchI_some hw₂
    let f : paInjMod k V (σ w₁) →ₗ[A] paInjMod k V (σ w₂) :=
      (paProjI k V (σ w₂)).comp (b.comp (paInclI k V (σ w₁)))
    have h0 := hom_paProj_eq_zero_of_lt (k := k) hσ hlt
      (ψ₂.toLinearMap.comp (f.comp ψ₁.symm.toLinearMap))
    have hf0 : f = 0 := LinearMap.ext fun x =>
      ψ₂.injective (by
        rw [LinearMap.zero_apply, map_zero]
        have := congrArg (fun g => g (ψ₁ x)) h0
        simpa using this)
    calc paEndI k V (σ w₂) * b * paEndI k V (σ w₁)
        = (paInclI k V (σ w₂)).comp (f.comp (paProjI k V (σ w₁))) := LinearMap.ext fun _ => rfl
      _ = 0 := by rw [hf0]; simp
  have hE_tri : ∀ i j : Fin (m + n), j < i → ∀ b : paEndB k V, E i * b * E j = 0 := by
    intro i j hji b
    by_cases hi : i.1 < m
    · have hj : j.1 < m := lt_trans (show j.1 < i.1 from hji) hi
      simp only [E, dif_pos hi, dif_pos hj]
      exact hII_tri (embNP.lt_iff_lt.mpr (show (⟨j.1, hj⟩ : Fin m) < ⟨i.1, hi⟩ from hji)) b
    · by_cases hj : j.1 < m
      · simp only [E, dif_neg hi, dif_pos hj]
        generalize hw : matchI ⟨i.1 - m, by omega⟩ = opt
        cases opt with
        | none => exact hNP_to_P _ _ (hembNP_not_proj ⟨j.1, hj⟩) b
        | some w =>
          rw [add_mul, add_mul, hNP_to_P _ _ (hembNP_not_proj ⟨j.1, hj⟩) b,
            hNP_to_isoI _ _ w (hembNP_not_proj ⟨j.1, hj⟩) hw b, add_zero]
      · simp only [E, dif_neg hi, dif_neg hj]
        let vi : Fin n := ⟨i.1 - m, by omega⟩
        let vj : Fin n := ⟨j.1 - m, by omega⟩
        have hlt : vj < vi := show j.1 - m < i.1 - m by omega
        generalize hwi : matchI vi = opti
        generalize hwj : matchI vj = optj
        cases opti with
        | none =>
          cases optj with
          | none => exact hPP_tri hlt b
          | some wj => rw [mul_add, hPP_tri hlt b, hiso_tri_IP hlt hwj b, add_zero]
        | some wi =>
          cases optj with
          | none => rw [add_mul, add_mul, hPP_tri hlt b, hiso_tri_PI hlt hwi b, add_zero]
          | some wj =>
            rw [add_mul, add_mul, mul_add, mul_add, hPP_tri hlt b, hiso_tri_IP hlt hwj b,
              hiso_tri_PI hlt hwi b, hiso_tri_II hlt hwj hwi b]
            simp
  have hE_mat : ∀ i : Fin (m + n), ∃ (r : ℕ) (_ : 0 < r) (u : Fin r → Fin r → paEndB k V),
      (∀ a b, E i * u a b = u a b ∧ u a b * E i = u a b) ∧
      (∑ a : Fin r, u a a = E i) ∧
      (∀ a b c d, u a b * u c d = if b = c then u a d else 0) ∧
      (∀ b : paEndB k V, ∃ c : Fin r → Fin r → k, E i * b * E i = ∑ a, ∑ d, c a d • u a d) := by
    intro i
    by_cases hi : i.1 < m
    · have hEi : E i = paEndI k V (σ (embNP ⟨i.1, hi⟩)) := by simp only [E, dif_pos hi]
      rw [hEi]
      refine ⟨1, Nat.zero_lt_one, fun _ _ => paEndI k V (σ (embNP ⟨i.1, hi⟩)), ?_, ?_, ?_, ?_⟩
      · intro _ _; rw [paEndI_mul, if_pos rfl]; exact ⟨rfl, rfl⟩
      · simp
      · intro a b c d
        have hbc : b = c := Subsingleton.elim b c
        rw [paEndI_mul, if_pos rfl, if_pos hbc]
      · intro b
        obtain ⟨c, hc⟩ := paEndI_diag hacyc (σ (embNP ⟨i.1, hi⟩)) b
        exact ⟨fun _ _ => c, by simpa using hc⟩
    · let v : Fin n := ⟨i.1 - m, by omega⟩
      have hEi_match : E i = match matchI v with
          | none => paEndP k V (σ v)
          | some w => paEndP k V (σ v) + paEndI k V (σ w) := by
        dsimp only [E]; rw [dif_neg hi]
      cases hw : matchI v with
      | none =>
        have hEi : E i = paEndP k V (σ v) := by rw [hEi_match, hw]
        rw [hEi]
        refine ⟨1, Nat.zero_lt_one, fun _ _ => paEndP k V (σ v), ?_, ?_, ?_, ?_⟩
        · intro _ _; rw [paEndP_mul, if_pos rfl]; exact ⟨rfl, rfl⟩
        · simp
        · intro a b c d
          have hbc : b = c := Subsingleton.elim b c
          rw [paEndP_mul, if_pos rfl, if_pos hbc]
        · intro b
          obtain ⟨c, hc⟩ := paEndP_diag hacyc (σ v) b
          exact ⟨fun _ _ => c, by simpa using hc⟩
      | some w =>
        have hEi : E i = paEndP k V (σ v) + paEndI k V (σ w) := by rw [hEi_match, hw]
        rw [hEi]
        obtain ⟨ψ⟩ := hmatchI_some hw
        exact heredEnd_rank2_block hacyc (σ v) (σ w) ψ
  exact ⟨m + n, @hasLeftGlobalDimLE_of_triangular_blocks k (paEndB k V) _ _
    (endAlgebraK k (PathAlgebra k V) (paEndM k V)) (m + n) E hE_orth hE_sum hE_tri (fun i => by
      obtain ⟨r, hr, u, h1, h2, h3, h4⟩ := hE_mat i
      refine ⟨r, hr, u, h1, h2, h3, fun b => ?_⟩
      obtain ⟨c, hc⟩ := h4 b
      refine ⟨c, ?_⟩
      rw [hc]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
        paEndB_smul_eq (c a d) (u a d))⟩

end HereditaryEndAlg

end Result2bHereditary

/-! ### Section 5: Result 3 (Q3 Positive — Iyama's Theorem for d-Cluster Tilting Modules) -/

section Result3ClusterTilting

variable {k A : Type} [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

/-- Left `B = End_A(M)`-module structure on `X →ₗ[A] M` by postcomposition. -/
def homModB {M X : Type} [AddCommGroup M] [Module A M] [AddCommGroup X] [Module A X] :
    Module (Module.End A M) (X →ₗ[A] M) where
  smul f g := f.comp g
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := LinearMap.comp_zero _
  smul_add _ _ _ := LinearMap.comp_add _ _ _
  add_smul _ _ _ := LinearMap.add_comp _ _ _
  zero_smul _ := LinearMap.zero_comp _

lemma inAdd_dualMod_of_isClusterTilting {d : ℕ} {M : Type}
    [AddCommGroup M] [Module A M] (hCT : IsClusterTilting A d M) :
    InAdd A M (DualMod k A) := by
  haveI : Module.Finite A (DualMod k A) := dualMod_finite_A (k := k)
  haveI : Injective (ModuleCat.of A (DualMod k A)) := dualMod_catInjective (k := k)
  rw [hCT.2.1 (DualMod k A)]
  intro i hi _
  refine ⟨fun e₁ e₂ => ?_⟩
  cases i with
  | zero => omega
  | succ j => rw [Ext.eq_zero_of_injective e₁, Ext.eq_zero_of_injective e₂]

lemma inAdd_self {M : Type} [AddCommGroup M] [Module A M] : InAdd A M M :=
  ⟨1,
   { toFun := fun m _ => m
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl },
   { toFun := fun f => f 0
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl },
   by ext m; rfl⟩

lemma inAdd_fin {M : Type} [AddCommGroup M] [Module A M] (r : ℕ) : InAdd A M (Fin r → M) :=
  ⟨r, LinearMap.id, LinearMap.id, rfl⟩

lemma exists_left_addM_approx {M X : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup X] [Module A X] [Module.Finite A X]
    (hD : InAdd A M (DualMod k A)) :
    ∃ (r : ℕ) (α : X →ₗ[A] (Fin r → M)),
      Function.Injective α ∧
      ∀ φ : X →ₗ[A] M, ∃ ψ : (Fin r → M) →ₗ[A] M, ψ.comp α = φ := by
  classical
  letI : Module k M := Module.compHom M (algebraMap k A)
  letI : Module k X := Module.compHom X (algebraMap k A)
  haveI : IsScalarTower k A M := ⟨fun c a m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  haveI : IsScalarTower k A X := ⟨fun c a x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  letI : Module k (X →ₗ[A] M) := homModK k A
  have hfin : Module.Finite k (X →ₗ[A] M) := hom_finite_k (k := k) (A := A)
  obtain ⟨s, hs⟩ := hfin
  let r := s.card
  let equivS : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let α : X →ₗ[A] (Fin r → M) :=
    { toFun := fun x i => (equivS i).1 x
      map_add' := fun x y => by ext i; exact map_add (equivS i).1 x y
      map_smul' := fun a x => by ext i; exact map_smul (equivS i).1 a x }
  have hsurj : ∀ φ : X →ₗ[A] M, ∃ ψ : (Fin r → M) →ₗ[A] M, ψ.comp α = φ := by
    intro φ
    have hmem : φ ∈ Submodule.span k (s : Set (X →ₗ[A] M)) := hs.symm ▸ Submodule.mem_top
    rw [Finsupp.mem_span_iff_linearCombination] at hmem
    obtain ⟨c, hc⟩ := hmem
    let ψ : (Fin r → M) →ₗ[A] M :=
      { toFun := fun v => ∑ i : Fin r, algebraMap k A (c (equivS i)) • v i
        map_add' := fun v₁ v₂ => by
          change (∑ i : Fin r, algebraMap k A (c (equivS i)) • (v₁ i + v₂ i)) = _
          simp only [smul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          change (∑ i : Fin r, algebraMap k A (c (equivS i)) • (a • v i)) =
            a • ∑ i : Fin r, algebraMap k A (c (equivS i)) • v i
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_smul, ← mul_smul, Algebra.commutes] }
    refine ⟨ψ, ?_⟩
    ext x
    change (∑ i : Fin r, algebraMap k A (c (equivS i)) • (equivS i).1 x) = φ x
    have hc' : (∑ i : Fin r, c (equivS i) • (equivS i).1) = φ := by
      rw [← hc, Finsupp.linearCombination_apply]
      change (∑ i : Fin r, c (equivS i) • (equivS i).1) = c.sum fun i a => a • i.1
      rw [Finsupp.sum_fintype c (fun i a => a • i.1) (fun i => zero_smul k i.1)]
      exact Fintype.sum_equiv equivS _ _ (fun _ => rfl)
    rw [← hc']
    change _ = (∑ i : Fin r, c (equivS i) • (equivS i).1) x
    rw [LinearMap.sum_apply]
    rfl
  have hinj : Function.Injective α := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hall : ∀ φ : X →ₗ[A] M, φ x = 0 := fun φ => by
      obtain ⟨ψ, hψ⟩ := hsurj φ
      rw [← hψ, LinearMap.comp_apply, hx, map_zero]
    obtain ⟨m, iD, pD, hpD⟩ := hD
    have hallD : ∀ g : X →ₗ[A] DualMod k A, g x = 0 := fun g => by
      have hi : iD (g x) = 0 := by
        ext j
        let proj_j : (Fin m → M) →ₗ[A] M := LinearMap.proj j
        exact hall (proj_j.comp (iD.comp g))
      calc g x = (pD.comp iD) (g x) := by rw [hpD]; rfl
        _ = pD (iD (g x)) := rfl
        _ = 0 := by rw [hi, map_zero]
    have hallk : ∀ f : X →ₗ[k] k, f x = 0 := fun f => by
      have h0 := hallD (dualModHomEquiv.symm f)
      have := congrArg (fun φ : DualMod k A => φ.toLinearMap 1) h0
      simpa [dualModHomEquiv] using this
    by_contra hx0
    let b := Module.Basis.ofVectorSpace k X
    have hne : b.repr x ≠ 0 := fun h => hx0 (b.repr.injective (by simpa using h))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
    have h0 := hallk (b.coord i)
    exact hi h0
  exact ⟨r, α, hinj, hsurj⟩

lemma homModB_projective_of_inAdd {M X : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup X] [Module A X] (hX : InAdd A M X) :
    @Module.Projective (Module.End A M) _ (X →ₗ[A] M) _ homModB := by
  let B := Module.End A M
  letI : Module B (X →ₗ[A] M) := homModB
  obtain ⟨n, iX, pX, hpX⟩ := hX
  let sect : (X →ₗ[A] M) →ₗ[B] (Fin n → B) :=
    { toFun := fun φ j => φ.comp (pX.comp (LinearMap.single A (fun _ : Fin n => M) j))
      map_add' := fun φ₁ φ₂ => by ext j m; rfl
      map_smul' := fun b φ => by ext j m; rfl }
  let retr : (Fin n → B) →ₗ[B] (X →ₗ[A] M) :=
    { toFun := fun v => (∑ j : Fin n, (v j).comp (LinearMap.proj j)).comp iX
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext; intro x
        change (∑ j : Fin n, (v₁ j + v₂ j).comp (LinearMap.proj j)) (iX x) =
          (∑ j : Fin n, (v₁ j).comp (LinearMap.proj j)) (iX x) +
          (∑ j : Fin n, (v₂ j).comp (LinearMap.proj j)) (iX x)
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
        rw [← Finset.sum_add_distrib]
        rfl
      map_smul' := fun b v => by
        apply LinearMap.ext; intro x
        change (∑ j : Fin n, (b * v j).comp (LinearMap.proj j)) (iX x) =
          b ((∑ j : Fin n, (v j).comp (LinearMap.proj j)) (iX x))
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
        rfl }
  have hri : retr.comp sect = LinearMap.id := by
    apply LinearMap.ext; intro φ
    apply LinearMap.ext; intro x
    change (∑ j : Fin n, (sect φ j).comp (LinearMap.proj j)) (iX x) = φ x
    rw [LinearMap.sum_apply]
    change (∑ j : Fin n, φ (pX (LinearMap.single A (fun _ : Fin n => M) j (iX x j)))) = φ x
    rw [← map_sum, ← map_sum]
    have hsum : (∑ j : Fin n, LinearMap.single A (fun _ : Fin n => M) j (iX x j)) = iX x := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    have hpi : pX (iX x) = x := congrArg (fun f : X →ₗ[A] X => f x) hpX
    rw [hpi]
  exact Module.Projective.of_split sect retr hri

lemma hom_M_hasProjectiveDimensionLT (k : Type) [Field k] [Algebra k A] [Module.Finite k A]
    {d : ℕ} {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hCT : IsClusterTilting A d M) :
    ∀ (t : ℕ), t ≤ d - 1 →
      ∀ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
        (∀ j : ℕ, 0 < j → j ≤ d - 1 - t →
          Subsingleton (Ext (ModuleCat.of A X) (ModuleCat.of A M) j)) →
        letI : Module (Module.End A M) (X →ₗ[A] M) := homModB
        HasProjectiveDimensionLT (ModuleCat.of (Module.End A M) (X →ₗ[A] M)) (t + 1) := by
  let B := Module.End A M
  have hD : InAdd A M (DualMod k A) := inAdd_dualMod_of_isClusterTilting (k := k) hCT
  intro t
  induction t with
  | zero =>
    intro _ X _ _ _ hExt
    have hXadd : InAdd A M X := by
      rw [hCT.2.2 X]
      intro i hi hid
      exact hExt i hi (by omega)
    letI : Module B (X →ₗ[A] M) := homModB
    haveI : Module.Projective B (X →ₗ[A] M) := homModB_projective_of_inAdd hXadd
    haveI : Projective (ModuleCat.of B (X →ₗ[A] M)) :=
      (IsProjective.iff_projective (X →ₗ[A] M)).mp inferInstance
    exact inferInstance
  | succ t ih =>
    intro ht X _ _ _ hExt
    obtain ⟨r, α, hα_inj, hα_surj⟩ := exists_left_addM_approx (k := k) (A := A) (M := M) (X := X) hD
    let X' := (Fin r → M) ⧸ LinearMap.range α
    let π : (Fin r → M) →ₗ[A] X' := (LinearMap.range α).mkQ
    haveI : Module.Finite A X' := Module.Finite.of_surjective π (Submodule.mkQ_surjective _)
    have hcomp : π.comp α = 0 := by ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    let S := ShortComplex.moduleCatMk α π hcomp
    have hS : S.ShortExact :=
      shortExact_of_linearMaps α π hα_inj (Submodule.mkQ_surjective _) (by rw [Submodule.ker_mkQ])
    -- Show Ext^j(X', M) = 0 for 0 < j ≤ d - 1 - t
    have hExt' : ∀ j : ℕ, 0 < j → j ≤ d - 1 - t →
        Subsingleton (Ext (ModuleCat.of A X') (ModuleCat.of A M) j) := by
      intro j hj1 hj2
      have hMr : Subsingleton (Ext S.X₂ (ModuleCat.of A M) j) :=
        (hCT.2.2 (Fin r → M)).mp (inAdd_fin r) j hj1 (by omega)
      refine ⟨fun e₁ e₂ => ?_⟩
      suffices ∀ e : Ext S.X₃ (ModuleCat.of A M) j, e = 0 by rw [this e₁, this e₂]
      intro e
      have hzero : (Ext.mk₀ S.g).comp e (zero_add j) = 0 := Subsingleton.elim _ _
      obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of A M) e hzero
        (show 1 + (j - 1) = j by omega)
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₁
          obtain ⟨ψ, hψ⟩ := hα_surj φ.hom
          have hφeq : S.f ≫ ModuleCat.ofHom ψ = φ := ModuleCat.hom_ext hψ
          have hmk : Ext.mk₀ (S.f ≫ ModuleCat.ofHom ψ) =
              (Ext.mk₀ S.f).comp (Ext.mk₀ (ModuleCat.ofHom ψ)) (zero_add 0) :=
            (Ext.mk₀_comp_mk₀ S.f (ModuleCat.ofHom ψ)).symm
          rw [← hx₁, Ext.homEquiv₀_symm_apply, ← hφeq, hmk]
          simp only [ShortComplex.ShortExact.extClass_comp_assoc]
        | succ j'' =>
          have hsub : Subsingleton (Ext S.X₁ (ModuleCat.of A M) (j'' + 1 + 1 - 1)) :=
            hExt (j'' + 1 + 1 - 1) (by omega) (by omega)
          have hx10 : x₁ = 0 := Subsingleton.elim _ _
          rw [← hx₁, hx10, Ext.comp_zero]
    letI : Module B (X' →ₗ[A] M) := homModB
    letI : Module B ((Fin r → M) →ₗ[A] M) := homModB
    letI : Module B (X →ₗ[A] M) := homModB
    have hX'_lt : HasProjectiveDimensionLT (ModuleCat.of B (X' →ₗ[A] M)) (t + 1) :=
      ih (by omega) X' hExt'
    let πstar : (X' →ₗ[A] M) →ₗ[B] ((Fin r → M) →ₗ[A] M) :=
      { toFun := fun φ => φ.comp π
        map_add' := fun _ _ => LinearMap.add_comp _ _ _
        map_smul' := fun _ _ => rfl }
    let αstar : ((Fin r → M) →ₗ[A] M) →ₗ[B] (X →ₗ[A] M) :=
      { toFun := fun ψ => ψ.comp α
        map_add' := fun _ _ => LinearMap.add_comp _ _ _
        map_smul' := fun _ _ => rfl }
    have hπstar_inj : Function.Injective πstar := fun φ₁ φ₂ h => by
      apply LinearMap.ext; intro q
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      exact congrArg (fun f : (Fin r → M) →ₗ[A] M => f v) h
    have hαstar_surj : Function.Surjective αstar := hα_surj
    have hker : LinearMap.range πstar = LinearMap.ker αstar := by
      ext ψ
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨φ, rfl⟩
        ext x
        change φ (π (α x)) = 0
        have : π (α x) = 0 := congrArg (fun f : X →ₗ[A] X' => f x) hcomp
        rw [this, map_zero]
      · intro hψ
        have hle : LinearMap.range α ≤ LinearMap.ker ψ := by
          rintro _ ⟨x, rfl⟩
          exact congrArg (fun f : X →ₗ[A] M => f x) hψ
        refine ⟨(LinearMap.range α).liftQ ψ hle, ?_⟩
        ext v; rfl
    have hcompB : αstar.comp πstar = 0 := by
      ext φ x
      change φ (π (α x)) = 0
      have : π (α x) = 0 := congrArg (fun f : X →ₗ[A] X' => f x) hcomp
      rw [this, map_zero]
    have hSB : (ShortComplex.moduleCatMk πstar αstar hcompB).ShortExact :=
      shortExact_of_linearMaps πstar αstar hπstar_inj hαstar_surj hker
    haveI : Module.Projective B ((Fin r → M) →ₗ[A] M) :=
      homModB_projective_of_inAdd (inAdd_fin r)
    have hProj : Projective (ModuleCat.of B ((Fin r → M) →ₗ[A] M)) :=
      (IsProjective.iff_projective ((Fin r → M) →ₗ[A] M)).mp inferInstance
    exact (hSB.hasProjectiveDimensionLT_X₃_iff t hProj).mpr hX'_lt

theorem result3_clusterTilting (k : Type) [Field k] (A : Type) [Ring A] [Algebra k A]
    [Module.Finite k A] (d : ℕ) (M : Type) [AddCommGroup M] [Module A M]
    [Module.Finite A M] (hCT : IsClusterTilting A d M) :
    HasLeftGlobalDimLE (Module.End A M) (d + 1) := by
  let B := Module.End A M
  apply hasLeftGlobalDimLE_of_forall_ideal
  intro J
  letI : Algebra k B := endAlgebraK k A M
  have hBfin : Module.Finite k B := hom_finite_k (k := k) (A := A) (M := M) (X := M)
  haveI : IsNoetherianRing B := isNoetherianRing_of_finite_k (k := k)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  let r := s.card
  let equivS : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let h : M →ₗ[A] (Fin r → M) :=
    { toFun := fun m i => (equivS i).1 m
      map_add' := fun m₁ m₂ => by ext i; exact map_add (equivS i).1 m₁ m₂
      map_smul' := fun a m => by ext i; exact map_smul (equivS i).1 a m }
  let C := (Fin r → M) ⧸ LinearMap.range h
  let π : (Fin r → M) →ₗ[A] C := (LinearMap.range h).mkQ
  haveI : Module.Finite A C := Module.Finite.of_surjective π (Submodule.mkQ_surjective _)
  let ψ : (Fin r → B) →ₗ[B] B :=
    { toFun := fun g => ∑ i : Fin r, g i * (equivS i).1
      map_add' := fun g₁ g₂ => by
        change (∑ i : Fin r, (g₁ i + g₂ i) * (equivS i).1) = _
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun b g => by
        change (∑ i : Fin r, (b * g i) * (equivS i).1) = b * ∑ i : Fin r, g i * (equivS i).1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => mul_assoc b (g i) (equivS i).1 }
  have hrangeψ : LinearMap.range ψ = J := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      change (∑ i : Fin r, g i * (equivS i).1) ∈ J
      refine Submodule.sum_mem J fun i _ => ?_
      have hmem : (equivS i).1 ∈ J := by
        rw [← hs]; exact Submodule.subset_span (equivS i).2
      exact J.smul_mem (g i) hmem
    · intro x hx
      rw [← hs, Finsupp.mem_span_iff_linearCombination] at hx
      obtain ⟨c, hc⟩ := hx
      refine ⟨fun i => c (equivS i), ?_⟩
      change (∑ i : Fin r, c (equivS i) * (equivS i).1) = x
      rw [← hc, Finsupp.linearCombination_apply]
      change (∑ i : Fin r, c (equivS i) * (equivS i).1) = c.sum fun i a => a * i.1
      rw [Finsupp.sum_fintype c (fun i a => a * i.1) (fun _ => zero_mul _)]
      exact Fintype.sum_equiv equivS _ _ (fun _ => rfl)
  letI : Module B (C →ₗ[A] M) := homModB
  let Φ : (C →ₗ[A] M) →ₗ[B] (Fin r → B) :=
    { toFun := fun φ i => φ.comp (π.comp (LinearMap.single A (fun _ : Fin r => M) i))
      map_add' := fun _ _ => by ext i m; rfl
      map_smul' := fun _ _ => by ext i m; rfl }
  have hΦ_inj : Function.Injective Φ := fun φ₁ φ₂ heq => by
    apply LinearMap.ext; intro q
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    have hv : v = ∑ i : Fin r, LinearMap.single A (fun _ : Fin r => M) i (v i) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hv, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun g : Fin r → B => g i (v i)) heq
  let ψJ : (Fin r → B) →ₗ[B] J := ψ.codRestrict J (fun g => hrangeψ ▸ ⟨g, rfl⟩)
  have hψJ_surj : Function.Surjective ψJ := fun ⟨x, hx⟩ => by
    obtain ⟨g, hg⟩ := hrangeψ.symm ▸ hx
    exact ⟨g, Subtype.ext hg⟩
  have hker_ψJ : LinearMap.range Φ = LinearMap.ker ψJ := by
    ext g
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨φ, rfl⟩
      apply Subtype.ext
      apply LinearMap.ext; intro m
      change (∑ i : Fin r, (Φ φ i) * (equivS i).1) m = 0
      rw [LinearMap.sum_apply]
      change (∑ i : Fin r, φ (π (LinearMap.single A (fun _ : Fin r => M) i ((equivS i).1 m)))) = 0
      rw [← map_sum, ← map_sum]
      have hsum : (∑ i : Fin r, LinearMap.single A (fun _ : Fin r => M) i ((equivS i).1 m)) = h m := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [h]
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum]
      have hπh : π (h m) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩
      rw [hπh, map_zero]
    · intro hg
      let θ : (Fin r → M) →ₗ[A] M :=
        { toFun := fun v => ∑ i : Fin r, g i (v i)
          map_add' := fun v₁ v₂ => by simp [Finset.sum_add_distrib]
          map_smul' := fun a v => by simp [Finset.smul_sum] }
      have hle : LinearMap.range h ≤ LinearMap.ker θ := by
        rintro _ ⟨m, rfl⟩
        change (∑ i : Fin r, g i ((equivS i).1 m)) = 0
        have hgm : (∑ i : Fin r, g i * (equivS i).1) m = 0 := congrArg (fun x : J => x.1 m) hg
        rw [LinearMap.sum_apply] at hgm
        exact hgm
      refine ⟨(LinearMap.range h).liftQ θ hle, ?_⟩
      ext i m
      change θ (LinearMap.single A (fun _ : Fin r => M) i m) = g i m
      simp only [θ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcomp1 : ψJ.comp Φ = 0 := by
    apply LinearMap.ext; intro φ
    have hmem : Φ φ ∈ LinearMap.ker ψJ := hker_ψJ ▸ ⟨φ, rfl⟩
    exact hmem
  have hS1 : (ShortComplex.moduleCatMk Φ ψJ hcomp1).ShortExact :=
    shortExact_of_linearMaps Φ ψJ hΦ_inj hψJ_surj hker_ψJ
  have hcomp2 : J.mkQ.comp J.subtype = 0 := by
    ext x; exact (Submodule.Quotient.mk_eq_zero J).mpr x.2
  have hS2 : (ShortComplex.moduleCatMk J.subtype J.mkQ hcomp2).ShortExact :=
    shortExact_of_linearMaps J.subtype J.mkQ Subtype.val_injective (Submodule.mkQ_surjective J)
      (by rw [Submodule.range_subtype, Submodule.ker_mkQ])
  have hC_lt : HasProjectiveDimensionLT (ModuleCat.of B (C →ₗ[A] M)) d := by
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hCT.1
    rw [← hd1]
    exact hom_M_hasProjectiveDimensionLT k hCT (d - 1) le_rfl C (fun j hj1 hj2 => by omega)
  have hProj1 : Projective (ModuleCat.of B (Fin r → B)) :=
    (IsProjective.iff_projective (Fin r → B)).mp inferInstance
  have hProj2 : Projective (ModuleCat.of B B) :=
    (IsProjective.iff_projective B).mp inferInstance
  have hJ_lt : HasProjectiveDimensionLT (ModuleCat.of B J) (d + 1) :=
    hS1.hasProjectiveDimensionLT_X₃ d hC_lt
      (hasProjectiveDimensionLT_of_ge (ModuleCat.of B (Fin r → B)) 1 (d + 1) (by omega))
  exact hS2.hasProjectiveDimensionLT_X₃ (d + 1) hJ_lt
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of B B) 1 (d + 2) (by omega))

end Result3ClusterTilting

end Mo334852Proof

theorem OMA.solution : type_of% @OMA.S_mo_334852.main := by
  refine ⟨Mo334852Proof.result1_kronecker, Mo334852Proof.result2a_A6,
    Mo334852Proof.result2b_hereditary,
    fun k _ A _ _ _ d M _ _ _ hCT => Mo334852Proof.result3_clusterTilting k A d M hCT⟩
