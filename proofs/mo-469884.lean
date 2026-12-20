import OMAStatements.S_mo_469884

open CategoryTheory Limits TopRep ContRepresentation

namespace OMA.Proof_mo_469884

noncomputable section

universe u

section HomologyHelpers

variable {R : Type*} [Ring R] [TopologicalSpace R]

private def topModuleIsoToLinearEquiv {A B : TopModuleCat R} (e : A ≅ B) : A ≃ₗ[R] B where
  toFun := e.hom.hom
  invFun := e.inv.hom
  map_add' := map_add e.hom.hom
  map_smul' := map_smul e.hom.hom
  left_inv x := by
    have h := ConcreteCategory.congr_hom e.hom_inv_id x
    exact h
  right_inv y := by
    have h := ConcreteCategory.congr_hom e.inv_hom_id y
    exact h

private def toCyclesHom (S : ShortComplex (TopModuleCat R)) :
    S.X₁ ⟶ TopModuleCat.ker S.g :=
  (TopModuleCat.isLimitKer S.g).lift (KernelFork.ofι S.f S.zero)

private def topModuleLeftHomologyData (S : ShortComplex (TopModuleCat R)) :
    S.LeftHomologyData where
  K := TopModuleCat.ker S.g
  H := TopModuleCat.coker (toCyclesHom S)
  i := TopModuleCat.kerι S.g
  π := TopModuleCat.cokerπ (toCyclesHom S)
  wi := TopModuleCat.kerι_comp S.g
  hi := TopModuleCat.isLimitKer S.g
  wπ := TopModuleCat.comp_cokerπ (toCyclesHom S)
  hπ := TopModuleCat.isColimitCoker (toCyclesHom S)

private noncomputable def contCohomSuccEquiv
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep.{u} R G) (m : ℕ) :
    continuousCohomology (m + 1) X ≃ₗ[R]
      ((TopRep.homogeneousCochains X).sc' m (m + 1) (m + 2)).g.hom.ker ⧸
        (toCyclesHom ((TopRep.homogeneousCochains X).sc' m (m + 1) (m + 2))).hom.range :=
  let K := TopRep.homogeneousCochains X
  let S := K.sc' m (m + 1) (m + 2)
  let D := topModuleLeftHomologyData S
  let iso : K.homology (m + 1) ≅ D.H :=
    K.homologyIsoSc' m (m + 1) (m + 2) (by simp) (by simp) ≪≫
      S.leftHomologyIso.symm ≪≫ D.leftHomologyIso
  topModuleIsoToLinearEquiv iso

private lemma case_zero (p : ℕ) [Fact p.Prime]
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (V : TopRep.{u} ℚ_[p] G) [Module.Finite ℚ_[p] V] :
    Module.Finite ℚ_[p] (continuousCohomology 0 V) := by
  let e : continuousCohomology 0 V ≃ₗ[ℚ_[p]] V.ρ.invariants :=
    topModuleIsoToLinearEquiv (ContinuousCohomology.zeroIso V)
  have : Module.Finite ℚ_[p] V.ρ.invariants := inferInstance
  exact Module.Finite.equiv e.symm

end HomologyHelpers

section IterProdAndCurry

private def IterProd (G : Type u) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => G × IterProd G k

private instance instTopIterProd (G : Type u) [TopologicalSpace G] :
    (k : ℕ) → TopologicalSpace (IterProd G k)
  | 0 => inferInstanceAs (TopologicalSpace PUnit)
  | k + 1 =>
    letI := instTopIterProd G k
    inferInstanceAs (TopologicalSpace (G × IterProd G k))

private instance instCompactIterProd (G : Type u) [TopologicalSpace G] [CompactSpace G] :
    (k : ℕ) → CompactSpace (IterProd G k)
  | 0 => inferInstanceAs (CompactSpace PUnit)
  | k + 1 =>
    letI := instCompactIterProd G k
    inferInstanceAs (CompactSpace (G × IterProd G k))

private instance instT2IterProd (G : Type u) [TopologicalSpace G] [T2Space G] :
    (k : ℕ) → T2Space (IterProd G k)
  | 0 => inferInstanceAs (T2Space PUnit)
  | k + 1 =>
    letI := instT2IterProd G k
    inferInstanceAs (T2Space (G × IterProd G k))

private lemma locallyCompact_iterProd (G : Type u) [TopologicalSpace G] [CompactSpace G]
    [T2Space G] (k : ℕ) : LocallyCompactSpace (IterProd G k) :=
  letI := instCompactIterProd G k
  letI := instT2IterProd G k
  inferInstance

private noncomputable def resolutionCurry {R : Type*} [Ring R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (X : TopRep.{u} R G) :
    (k : ℕ) → TopRep.resolutionX X k ≃L[R] C(IterProd G k, X)
  | 0 =>
    { toFun := fun v ↦ ContinuousMap.const PUnit v
      invFun := fun f ↦ f PUnit.unit
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        ext x
        cases x
        rfl
      continuous_toFun := ContinuousMap.continuous_const'
      continuous_invFun := continuous_eval_const PUnit.unit }
  | k + 1 =>
    let ih := resolutionCurry X k
    letI : LocallyCompactSpace (IterProd G k) := locallyCompact_iterProd G k
    let ihC : C(TopRep.resolutionX X k, C(IterProd G k, X)) := ⟨ih, ih.continuous⟩
    let ihSymmC : C(C(IterProd G k, X), TopRep.resolutionX X k) := ⟨ih.symm, ih.symm.continuous⟩
    let post : C(G, TopRep.resolutionX X k) ≃L[R] C(G, C(IterProd G k, X)) :=
      { toFun := fun f ↦ ihC.comp f
        invFun := fun f ↦ ihSymmC.comp f
        map_add' := fun f₁ f₂ ↦ by
          ext g x
          change ih (f₁ g + f₂ g) x = ih (f₁ g) x + ih (f₂ g) x
          rw [map_add]
          rfl
        map_smul' := fun r f ↦ by
          ext g x
          change ih (r • f g) x = r • ih (f g) x
          rw [map_smul]
          rfl
        left_inv := fun f ↦ by
          ext g
          exact ih.symm_apply_apply (f g)
        right_inv := fun f ↦ by
          ext g x
          exact congrArg (fun h : C(IterProd G k, X) ↦ h x) (ih.apply_symm_apply (f g))
        continuous_toFun := ContinuousMap.continuous_postcomp ihC
        continuous_invFun := ContinuousMap.continuous_postcomp ihSymmC }
    let hcurry : C(G, C(IterProd G k, X)) ≃ₜ C(G × IterProd G k, X) :=
      (Homeomorph.curry (X := G) (Y := IterProd G k) (Z := X)).symm
    let uncurryCL : C(G, C(IterProd G k, X)) ≃L[R] C(G × IterProd G k, X) :=
      { toFun := hcurry
        invFun := hcurry.symm
        map_add' := fun _ _ ↦ by ext ⟨g, x⟩; rfl
        map_smul' := fun _ _ ↦ by ext ⟨g, x⟩; rfl
        left_inv := hcurry.left_inv
        right_inv := hcurry.right_inv
        continuous_toFun := hcurry.continuous
        continuous_invFun := hcurry.symm.continuous }
    post.trans uncurryCL

end IterProdAndCurry

section TopologicalHelpers

private lemma resolutionX_continuous_action {R : Type*} [Ring R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (X : TopRep.{u} R G)
    (hX : Continuous (fun p : G × X ↦ X.ρ p.1 p.2)) :
    ∀ k : ℕ, Continuous (fun p : G × TopRep.resolutionX X k ↦ (TopRep.resolutionX X k).ρ p.1 p.2)
  | 0 => hX
  | k + 1 => by
    have ih := resolutionX_continuous_action X hX k
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have heval : Continuous (fun z : C(G, TopRep.resolutionX X k) × G ↦ z.1 z.2) :=
      continuous_eval
    have h1 : Continuous (fun q : (G × C(G, TopRep.resolutionX X k)) × G ↦
        (q.1.1, q.1.2 (q.1.1⁻¹ * q.2))) := by
      refine Continuous.prodMk (continuous_fst.comp continuous_fst) ?_
      exact heval.comp (Continuous.prodMk (continuous_snd.comp continuous_fst)
        ((continuous_inv.comp (continuous_fst.comp continuous_fst)).mul continuous_snd))
    exact ih.comp h1

private lemma resolutionX_t2Space {R : Type*} [Ring R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep.{u} R G) [T2Space X] :
    ∀ k : ℕ, T2Space (TopRep.resolutionX X k)
  | 0 => inferInstance
  | k + 1 => by
    have : T2Space (TopRep.resolutionX X k) := resolutionX_t2Space X k
    exact inferInstance

private lemma isClosed_invariants {R : Type*} [Ring R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Y : TopRep.{u} R G) [T2Space Y] :
    IsClosed (Y.ρ.invariants : Set Y) := by
  have h : (Y.ρ.invariants : Set Y) = ⋂ g : G, {y : Y | Y.ρ g y = y} := by
    ext y
    simp [ContRepresentation.mem_invariants]
  rw [h]
  exact isClosed_iInter fun g ↦ isClosed_eq (Y.ρ g).continuous continuous_id

private lemma t2Space_homogeneousCochains {R : Type*} [Ring R] [TopologicalSpace R]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep.{u} R G) [T2Space X] (n : ℕ) :
    T2Space ((TopRep.homogeneousCochains X).X n) := by
  have : T2Space (TopRep.resolutionX X (n + 1)) := resolutionX_t2Space X (n + 1)
  change T2Space ((TopRep.resolutionX X (n + 1)).ρ.invariants)
  exact inferInstance

end TopologicalHelpers

section LatticeBasic

variable {p : ℕ} [Fact p.Prime]
variable {G : Type u} [Group G]
variable (V : TopRep.{u} ℚ_[p] G) [T2Space V] [Module.Finite ℚ_[p] V]

private noncomputable def equivFunV :
    V ≃L[ℚ_[p]] (Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) :=
  (Module.finBasis ℚ_[p] V).equivFunL

private def stdLattice : Set V :=
  {v : V | ‖equivFunV V v‖ ≤ 1}

private lemma stdLattice_zero : (0 : V) ∈ stdLattice V := by
  change ‖equivFunV V 0‖ ≤ 1
  rw [map_zero, norm_zero]
  exact zero_le_one

private lemma stdLattice_add {u v : V} (hu : u ∈ stdLattice V) (hv : v ∈ stdLattice V) :
    u + v ∈ stdLattice V := by
  change ‖equivFunV V (u + v)‖ ≤ 1
  rw [map_add, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have huj : ‖equivFunV V u j‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hu j
  have hvj : ‖equivFunV V v j‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mp hv j
  have hultra : ‖equivFunV V u j + equivFunV V v j‖ ≤
      max ‖equivFunV V u j‖ ‖equivFunV V v j‖ := by
    have ht := IsUltrametricDist.dist_triangle_max (equivFunV V u j) 0 (-equivFunV V v j)
    simp only [dist_eq_norm, sub_neg_eq_add, sub_zero, zero_add] at ht
    exact ht
  exact hultra.trans (max_le huj hvj)

private lemma stdLattice_smul (a : ℤ_[p]) {v : V} (hv : v ∈ stdLattice V) :
    (a : ℚ_[p]) • v ∈ stdLattice V := by
  change ‖equivFunV V ((a : ℚ_[p]) • v)‖ ≤ 1
  rw [map_smul, norm_smul]
  calc ‖(a : ℚ_[p])‖ * ‖equivFunV V v‖
      ≤ 1 * 1 := mul_le_mul (PadicInt.norm_le_one a) hv (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma stdLattice_preimage :
    stdLattice V = equivFunV V ⁻¹' Metric.closedBall (0 : Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) 1 := by
  ext v
  simp [stdLattice, Metric.mem_closedBall, dist_zero_right]

private lemma stdLattice_isOpen : IsOpen (stdLattice V) := by
  rw [stdLattice_preimage]
  refine IsOpen.preimage (equivFunV V).continuous ?_
  have hball : Metric.closedBall (0 : Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) 1 =
      Set.univ.pi (fun _ ↦ Metric.closedBall (0 : ℚ_[p]) 1) := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [hball]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ IsUltrametricDist.isOpen_closedBall 0 one_ne_zero

private lemma stdLattice_isClosed : IsClosed (stdLattice V) := by
  rw [stdLattice_preimage]
  exact Metric.isClosed_closedBall.preimage (equivFunV V).continuous

private lemma stdLattice_isCompact : IsCompact (stdLattice V) := by
  have hcomp : IsCompact (Metric.closedBall (0 : Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) 1) :=
    isCompact_closedBall _ 1
  have himg : stdLattice V =
      (equivFunV V).symm '' Metric.closedBall (0 : Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) 1 := by
    ext v
    constructor
    · intro hv
      refine ⟨equivFunV V v, ?_, (equivFunV V).symm_apply_apply v⟩
      simpa [stdLattice, Metric.mem_closedBall, dist_zero_right] using hv
    · rintro ⟨w, hw, rfl⟩
      simpa [stdLattice, Metric.mem_closedBall, dist_zero_right] using hw
  rw [himg]
  exact hcomp.image (equivFunV V).symm.continuous

private noncomputable def invLatticeSet : Set V :=
  {v : V | ∀ g : G, V.ρ g v ∈ stdLattice V}

private lemma invLatticeSet_subset : invLatticeSet V ⊆ stdLattice V := fun v hv ↦ by
  have h1 := hv 1
  rw [map_one] at h1
  exact h1

private lemma invLatticeSet_zero : (0 : V) ∈ invLatticeSet V := fun g ↦ by
  rw [map_zero]
  exact stdLattice_zero V

private lemma invLatticeSet_add {u v : V} (hu : u ∈ invLatticeSet V) (hv : v ∈ invLatticeSet V) :
    u + v ∈ invLatticeSet V := fun g ↦ by
  rw [map_add]
  exact stdLattice_add V (hu g) (hv g)

private lemma invLatticeSet_smul (a : ℤ_[p]) {v : V} (hv : v ∈ invLatticeSet V) :
    (a : ℚ_[p]) • v ∈ invLatticeSet V := fun g ↦ by
  rw [map_smul]
  exact stdLattice_smul V a (hv g)

private lemma invLatticeSet_neg {v : V} (hv : v ∈ invLatticeSet V) :
    -v ∈ invLatticeSet V := by
  have h := invLatticeSet_smul V (-1 : ℤ_[p]) hv
  rw [PadicInt.coe_neg, PadicInt.coe_one, neg_one_smul] at h
  exact h

private lemma invLatticeSet_Ginv (g : G) {v : V} (hv : v ∈ invLatticeSet V) :
    V.ρ g v ∈ invLatticeSet V := fun h ↦ by
  have hmul : V.ρ h (V.ρ g v) = V.ρ (h * g) v := by
    rw [map_mul]
    rfl
  rw [hmul]
  exact hv (h * g)

private lemma invLatticeSet_isClosed : IsClosed (invLatticeSet V) := by
  have h : invLatticeSet V = ⋂ g : G, (V.ρ g) ⁻¹' stdLattice V := by
    ext v
    simp [invLatticeSet]
  rw [h]
  exact isClosed_iInter fun g ↦ (stdLattice_isClosed V).preimage (V.ρ g).continuous

private lemma invLatticeSet_isCompact : IsCompact (invLatticeSet V) :=
  (stdLattice_isCompact V).of_isClosed_subset (invLatticeSet_isClosed V) (invLatticeSet_subset V)

private noncomputable def invLatticeAddSubgroup : AddSubgroup V where
  carrier := invLatticeSet V
  zero_mem' := invLatticeSet_zero V
  add_mem' := invLatticeSet_add V
  neg_mem' := invLatticeSet_neg V

private noncomputable def InvLattice : Type u :=
  invLatticeAddSubgroup V

private instance : AddCommGroup (InvLattice V) :=
  inferInstanceAs (AddCommGroup (invLatticeAddSubgroup V))

private instance : TopologicalSpace (InvLattice V) :=
  inferInstanceAs (TopologicalSpace (invLatticeAddSubgroup V))

private instance : IsTopologicalAddGroup (InvLattice V) :=
  inferInstanceAs (IsTopologicalAddGroup (invLatticeAddSubgroup V))

private noncomputable instance : SMul ℤ_[p] (InvLattice V) :=
  ⟨fun a x ↦ ⟨(a : ℚ_[p]) • x.1, invLatticeSet_smul V a x.2⟩⟩

private noncomputable instance : Module ℤ_[p] (InvLattice V) where
  one_smul x := Subtype.ext (by change (1 : ℚ_[p]) • x.1 = x.1; exact one_smul _ _)
  mul_smul a b x := Subtype.ext (by
    change ((a * b : ℤ_[p]) : ℚ_[p]) • x.1 = (a : ℚ_[p]) • ((b : ℚ_[p]) • x.1)
    rw [PadicInt.coe_mul, mul_smul])
  smul_zero a := Subtype.ext (by change (a : ℚ_[p]) • (0 : V) = 0; exact smul_zero _)
  smul_add a x y := Subtype.ext (by
    change (a : ℚ_[p]) • (x.1 + y.1) = (a : ℚ_[p]) • x.1 + (a : ℚ_[p]) • y.1
    exact smul_add _ _ _)
  add_smul a b x := Subtype.ext (by
    change ((a + b : ℤ_[p]) : ℚ_[p]) • x.1 = (a : ℚ_[p]) • x.1 + (b : ℚ_[p]) • x.1
    rw [PadicInt.coe_add, add_smul])
  zero_smul x := Subtype.ext (by change (0 : ℚ_[p]) • x.1 = 0; exact zero_smul _ _)

private instance : ContinuousSMul ℤ_[p] (InvLattice V) where
  continuous_smul := continuous_induced_rng.mpr
    ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))

private instance : CompactSpace (InvLattice V) :=
  isCompact_iff_compactSpace.mp (invLatticeSet_isCompact V)

private def latticeRep : TopRep.{u} ℤ_[p] G :=
  TopRep.of (X := InvLattice V) <| ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        { toFun := fun (t : InvLattice V) ↦ (⟨V.ρ g t.1, invLatticeSet_Ginv V g t.2⟩ : InvLattice V)
          map_add' := fun (t₁ t₂ : InvLattice V) ↦ Subtype.ext (map_add (V.ρ g) t₁.1 t₂.1)
          map_smul' := fun (a : ℤ_[p]) (t : InvLattice V) ↦
            Subtype.ext (map_smul (V.ρ g) (a : ℚ_[p]) t.1)
          cont := continuous_induced_rng.mpr ((V.ρ g).continuous.comp continuous_subtype_val) }
      map_one' := by
        apply ContinuousLinearMap.ext
        intro t
        apply Subtype.ext
        exact DFunLike.congr_fun (map_one V.ρ) t.1
      map_mul' := fun g h ↦ by
        apply ContinuousLinearMap.ext
        intro t
        apply Subtype.ext
        change V.ρ (g * h) t.1 = V.ρ g (V.ρ h t.1)
        rw [map_mul]
        rfl }

private noncomputable def pTimesLattice : Submodule ℤ_[p] (InvLattice V) :=
  LinearMap.range ((p : ℤ_[p]) • (LinearMap.id : InvLattice V →ₗ[ℤ_[p]] InvLattice V))

private lemma pTimesLattice_Ginv (g : G) {t : InvLattice V} (ht : t ∈ pTimesLattice V) :
    (latticeRep V).ρ g t ∈ pTimesLattice V := by
  rcases ht with ⟨s, rfl⟩
  refine ⟨(latticeRep V).ρ g s, ?_⟩
  exact (map_smul ((latticeRep V).ρ g) (p : ℤ_[p]) s).symm

private abbrev QuotLattice : Type u :=
  InvLattice V ⧸ pTimesLattice V

private lemma quotLattice_p_zero (q : QuotLattice V) : p • q = 0 := by
  refine Quotient.inductionOn' q fun t ↦ ?_
  change p • Submodule.mkQ (pTimesLattice V) t = 0
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨t, ?_⟩
  change (p : ℤ_[p]) • t = p • t
  exact Nat.cast_smul_eq_nsmul ℤ_[p] p t

private instance : Module (ZMod p) (QuotLattice V) :=
  AddCommGroup.zmodModule (quotLattice_p_zero V)

end LatticeBasic

section LatticeAndCohomology

variable {p : ℕ} [Fact p.Prime]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]
variable (V : TopRep.{u} ℚ_[p] G) [T2Space V] [Module.Finite ℚ_[p] V]

private lemma open_inv_set_of_open {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
    {V : Type u} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (act : G → V → V) (hact_cont : Continuous (fun x : G × V ↦ act x.1 x.2))
    (hact_zero : ∀ g, act g 0 = 0) (hact_add : ∀ g u v, act g (u + v) = act g u + act g v)
    {T₀ : Set V} (hT₀_open : IsOpen T₀) (hT₀_zero : (0 : V) ∈ T₀)
    (hT₀_add : ∀ u ∈ T₀, ∀ v ∈ T₀, u + v ∈ T₀) :
    IsOpen {v : V | ∀ g : G, act g v ∈ T₀} := by
  have hpre : IsOpen ((fun x : G × V ↦ act x.1 x.2) ⁻¹' T₀) := hT₀_open.preimage hact_cont
  have hloc : ∀ g : G, ∃ (U : Set G) (W : Set V),
      IsOpen U ∧ IsOpen W ∧ g ∈ U ∧ (0 : V) ∈ W ∧
        U ×ˢ W ⊆ (fun x : G × V ↦ act x.1 x.2) ⁻¹' T₀ := by
    intro g
    have hg0 : (g, (0 : V)) ∈ (fun x : G × V ↦ act x.1 x.2) ⁻¹' T₀ := by
      show act g 0 ∈ T₀
      rw [hact_zero g]
      exact hT₀_zero
    exact isOpen_prod_iff.mp hpre g 0 hg0
  choose U W hU_open hW_open hgU h0W hUW using hloc
  have hcov : (Set.univ : Set G) ⊆ ⋃ g : G, U g := fun g _ ↦ Set.mem_iUnion.mpr ⟨g, hgU g⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hcov
  let W0 : Set V := ⋂ g ∈ s, W g
  have hW0_open : IsOpen W0 := isOpen_biInter_finset fun g _ ↦ hW_open g
  have h0_W0 : (0 : V) ∈ W0 := Set.mem_iInter₂.mpr fun g _ ↦ h0W g
  have hW0_sub : W0 ⊆ {v : V | ∀ g : G, act g v ∈ T₀} := by
    intro w hw g
    have hg : g ∈ ⋃ g₀ ∈ s, U g₀ := hs (Set.mem_univ g)
    rcases Set.mem_iUnion₂.mp hg with ⟨g₀, hg₀s, hgU₀⟩
    have hgw : (g, w) ∈ U g₀ ×ˢ W g₀ := ⟨hgU₀, Set.mem_iInter₂.mp hw g₀ hg₀s⟩
    exact hUW g₀ hgw
  rw [isOpen_iff_mem_nhds]
  intro v hv
  let S : Set V := (fun x : V ↦ -v + x) ⁻¹' W0
  have hS_open : IsOpen S := hW0_open.preimage (continuous_const.add continuous_id)
  have hvS : v ∈ S := by
    show -v + v ∈ W0
    rw [neg_add_cancel]
    exact h0_W0
  refine Filter.mem_of_superset (hS_open.mem_nhds hvS) ?_
  intro x hx g
  have hx' : act g (-v + x) ∈ T₀ := hW0_sub hx g
  have hadd : act g (v + (-v + x)) ∈ T₀ := by
    rw [hact_add]
    exact hT₀_add _ (hv g) _ hx'
  rw [add_neg_cancel_left] at hadd
  exact hadd

private lemma invLatticeSet_isOpen (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    IsOpen (invLatticeSet V) :=
  open_inv_set_of_open (fun g v ↦ V.ρ g v) hcontV (fun g ↦ map_zero (V.ρ g))
    (fun g u v ↦ map_add (V.ρ g) u v) (stdLattice_isOpen V) (stdLattice_zero V)
    (fun _ hu _ hv ↦ stdLattice_add V hu hv)

private lemma latticeRep_continuous_action (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    Continuous (fun x : G × latticeRep V ↦ (latticeRep V).ρ x.1 x.2) :=
  continuous_induced_rng.mpr
    (hcontV.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

private lemma pTimesLattice_isOpen (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    IsOpen (pTimesLattice V : Set (InvLattice V)) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let mulP : V ≃ₜ V :=
    { toFun := fun v ↦ (p : ℚ_[p]) • v
      invFun := fun v ↦ (p : ℚ_[p])⁻¹ • v
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hp_ne, one_smul]
      continuous_toFun := continuous_const_smul (p : ℚ_[p])
      continuous_invFun := continuous_const_smul (p : ℚ_[p])⁻¹ }
  have hopen_img : IsOpen (mulP '' invLatticeSet V) :=
    mulP.isOpenMap _ (invLatticeSet_isOpen V hcontV)
  have hpre : (pTimesLattice V : Set (InvLattice V)) =
      Subtype.val ⁻¹' (mulP '' invLatticeSet V) := by
    ext t
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s.1, s.2, ?_⟩
      change (p : ℚ_[p]) • s.1 = t.1
      have hval := congrArg Subtype.val hs
      exact hval
    · rintro ⟨v, hv, hvt⟩
      refine ⟨⟨v, hv⟩, ?_⟩
      apply Subtype.ext
      exact hvt
  rw [hpre]
  exact hopen_img.preimage continuous_subtype_val

private lemma quotLattice_discrete (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    DiscreteTopology (QuotLattice V) := by
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  change IsOpen ((Submodule.mkQ (pTimesLattice V)) ⁻¹' s)
  have hq : (Submodule.mkQ (pTimesLattice V)) ⁻¹' s =
      ⋃ (t : InvLattice V) (_ : Submodule.mkQ (pTimesLattice V) t ∈ s),
        (fun x : InvLattice V ↦ t + x) '' (pTimesLattice V : Set (InvLattice V)) := by
    ext x
    constructor
    · intro hx
      refine Set.mem_iUnion₂.mpr ⟨x, hx, 0, (pTimesLattice V).zero_mem, add_zero x⟩
    · intro hx
      rcases Set.mem_iUnion₂.mp hx with ⟨t, ht, y, hy, rfl⟩
      change Submodule.mkQ (pTimesLattice V) (t + y) ∈ s
      rw [map_add, Submodule.mkQ_apply (pTimesLattice V) y,
        (Submodule.Quotient.mk_eq_zero (pTimesLattice V)).mpr hy, add_zero]
      exact ht
  rw [hq]
  refine isOpen_iUnion fun t ↦ isOpen_iUnion fun _ ↦ ?_
  exact (Homeomorph.addLeft t).isOpenMap _ (pTimesLattice_isOpen V hcontV)

private def quotRep (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    TopRep.{u} (ZMod p) G :=
  letI : DiscreteTopology (QuotLattice V) := quotLattice_discrete V hcontV
  letI : ContinuousSMul (ZMod p) (QuotLattice V) := ⟨continuous_of_discreteTopology⟩
  letI : IsTopologicalAddGroup (QuotLattice V) :=
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  let act (g : G) : QuotLattice V →+ QuotLattice V :=
    (Submodule.mapQ (pTimesLattice V) (pTimesLattice V)
      ((latticeRep V).ρ g).toLinearMap (fun _ ht ↦ pTimesLattice_Ginv V g ht)).toAddMonoidHom
  have hact_smul : ∀ (g : G) (a : ZMod p) (q : QuotLattice V),
      act g (a • q) = a • act g q := by
    intro g a q
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have ha : ∀ x : QuotLattice V, a • x = a.val • x := fun x ↦ by
      have hcast : a = (a.val : ZMod p) := (ZMod.natCast_zmod_val a).symm
      conv_lhs => rw [hcast]
      exact Nat.cast_smul_eq_nsmul (ZMod p) a.val x
    rw [ha q, ha (act g q), map_nsmul]
  TopRep.of (X := QuotLattice V) <| ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        { toFun := act g
          map_add' := map_add (act g)
          map_smul' := hact_smul g
          cont := continuous_of_discreteTopology }
      map_one' := by
        apply ContinuousLinearMap.ext
        intro q
        refine Quotient.inductionOn' q fun t ↦ ?_
        change Submodule.mkQ (pTimesLattice V) ((latticeRep V).ρ 1 t) =
          Submodule.mkQ (pTimesLattice V) t
        rw [map_one]
        rfl
      map_mul' := fun g h ↦ by
        apply ContinuousLinearMap.ext
        intro q
        refine Quotient.inductionOn' q fun t ↦ ?_
        change Submodule.mkQ (pTimesLattice V) ((latticeRep V).ρ (g * h) t) =
          Submodule.mkQ (pTimesLattice V) ((latticeRep V).ρ g ((latticeRep V).ρ h t))
        rw [map_mul]
        rfl }

private lemma quotRep_discrete (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    DiscreteTopology (quotRep V hcontV) :=
  quotLattice_discrete V hcontV

private lemma quotRep_finite_module (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    Module.Finite (ZMod p) (quotRep V hcontV) := by
  have : DiscreteTopology (QuotLattice V) := quotLattice_discrete V hcontV
  have : CompactSpace (QuotLattice V) := Quotient.compactSpace
  have hfin_univ : (Set.univ : Set (QuotLattice V)).Finite := isCompact_univ.finite_of_discrete
  have : Finite (QuotLattice V) := Set.finite_univ_iff.mp hfin_univ
  change Module.Finite (ZMod p) (QuotLattice V)
  exact Module.Finite.of_finite

private lemma quotRep_continuous_action (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    Continuous (fun x : G × quotRep V hcontV ↦ (quotRep V hcontV).ρ x.1 x.2) := by
  have : DiscreteTopology (quotRep V hcontV) := quotRep_discrete V hcontV
  rw [continuous_def]
  intro s _
  have hsplit : (fun x : G × quotRep V hcontV ↦ (quotRep V hcontV).ρ x.1 x.2) ⁻¹' s =
      ⋃ q : quotRep V hcontV,
        ((fun g : G ↦ (quotRep V hcontV).ρ g q) ⁻¹' s) ×ˢ ({q} : Set (quotRep V hcontV)) := by
    ext ⟨g, q⟩
    simp
  rw [hsplit]
  refine isOpen_iUnion fun q ↦ ?_
  refine IsOpen.prod ?_ (isOpen_discrete _)
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective (pTimesLattice V) q
  have hact : (fun g : G ↦ (quotRep V hcontV).ρ g (Submodule.mkQ (pTimesLattice V) t)) =
      (fun g : G ↦ Submodule.mkQ (pTimesLattice V) ((latticeRep V).ρ g t)) := rfl
  rw [hact]
  have hmk : Continuous (Submodule.mkQ (pTimesLattice V) : InvLattice V → QuotLattice V) :=
    continuous_quotient_mk'
  exact (isOpen_discrete s).preimage
    (hmk.comp
      ((latticeRep_continuous_action V hcontV).comp (continuous_id.prodMk continuous_const)))

private def inT : (k : ℕ) → Set (TopRep.resolutionX V k)
  | 0 => invLatticeSet V
  | k + 1 => {f | ∀ g : G, f g ∈ inT k}

private lemma inT_isOpen (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    ∀ k, IsOpen (inT V k)
  | 0 => invLatticeSet_isOpen V hcontV
  | k + 1 => by
    have ih := inT_isOpen hcontV k
    have h : inT V (k + 1) =
        {f : C(G, TopRep.resolutionX V k) | Set.MapsTo f Set.univ (inT V k)} := by
      ext f
      simp [inT, Set.MapsTo]
    rw [h]
    exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ ih

private lemma inT_smul_p : ∀ k (f : TopRep.resolutionX V k), f ∈ inT V k → (p : ℚ_[p]) • f ∈ inT V k
  | 0, _, hv => invLatticeSet_smul V (p : ℤ_[p]) hv
  | k + 1, f, hf => fun g ↦ inT_smul_p k (f g) (hf g)

private lemma inT_pow_p_mono (k : ℕ) (f : TopRep.resolutionX V k) {a b : ℕ} (hab : a ≤ b)
    (ha : (p : ℚ_[p]) ^ a • f ∈ inT V k) : (p : ℚ_[p]) ^ b • f ∈ inT V k := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction c with
  | zero => simpa using ha
  | succ c ih =>
    rw [← add_assoc, pow_succ', mul_smul]
    exact inT_smul_p V k _ ih

private lemma exists_pow_p_smul_mem_inT (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    ∀ k (f : TopRep.resolutionX V k), ∃ N : ℕ, (p : ℚ_[p]) ^ N • f ∈ inT V k
  | 0, v => by
    have htend : Filter.Tendsto (fun n : ℕ ↦ (p : ℚ_[p]) ^ n • v) Filter.atTop (nhds 0) := by
      have hp_tend : Filter.Tendsto (fun n : ℕ ↦ (p : ℚ_[p]) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
      have hsm := hp_tend.smul (tendsto_const_nhds (x := v))
      simpa [zero_smul] using hsm
    exact (htend.eventually ((invLatticeSet_isOpen V hcontV).mem_nhds (invLatticeSet_zero V))).exists
  | k + 1, f => by
    let U : ℕ → Set (TopRep.resolutionX V k) := fun N ↦ {y | (p : ℚ_[p]) ^ N • y ∈ inT V k}
    have hU_open : ∀ N, IsOpen (U N) := fun N ↦
      (inT_isOpen V hcontV k).preimage (continuous_const_smul ((p : ℚ_[p]) ^ N))
    have hcov : Set.range f ⊆ ⋃ N : ℕ, U N := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨N, hN⟩ := exists_pow_p_smul_mem_inT hcontV k (f g)
      exact Set.mem_iUnion.mpr ⟨N, hN⟩
    obtain ⟨s, hs⟩ := (isCompact_range f.continuous).elim_finite_subcover U hU_open hcov
    refine ⟨s.sup id, fun g ↦ ?_⟩
    have hg : f g ∈ ⋃ N ∈ s, U N := hs ⟨g, rfl⟩
    rcases Set.mem_iUnion₂.mp hg with ⟨N, hNs, hNU⟩
    exact inT_pow_p_mono V k (f g) (Finset.le_sup (f := id) hNs) hNU

private def ιResPack : (k : ℕ) →
    { F : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k →+ TopRep.resolutionX.{0, u, u} V k //
      Topology.IsEmbedding F }
  | 0 =>
    ⟨{ toFun := fun (x : InvLattice V) ↦ (x.1 : V)
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl },
     Topology.IsEmbedding.subtypeVal⟩
  | k + 1 =>
    let prev := ιResPack k
    ⟨{ toFun := fun f ↦ ContinuousMap.comp ⟨prev.1, prev.2.continuous⟩ f
       map_zero' := by ext g; exact map_zero prev.1
       map_add' := fun f₁ f₂ ↦ by ext g; exact map_add prev.1 (f₁ g) (f₂ g) },
     ContinuousMap.isEmbedding_postcomp ⟨prev.1, prev.2.continuous⟩ prev.2⟩

private def ιRes (k : ℕ) :
    TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k →+ TopRep.resolutionX.{0, u, u} V k :=
  (ιResPack V k).1

private lemma ιRes_isEmbedding (k : ℕ) : Topology.IsEmbedding (ιRes V k) :=
  (ιResPack V k).2

private lemma ιRes_injective (k : ℕ) : Function.Injective (ιRes V k) :=
  (ιRes_isEmbedding V k).injective

private lemma ιRes_smul : ∀ k (a : ℤ_[p]) (y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k),
    ιRes V k (a • y) = (a : ℚ_[p]) • ιRes V k y
  | 0, _, _ => rfl
  | k + 1, a, f => by ext g; exact ιRes_smul k a (f g)

private lemma ιRes_equiv : ∀ k (g : G) (y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k),
    ιRes V k ((TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k).ρ g y) =
      (TopRep.resolutionX.{0, u, u} V k).ρ g (ιRes V k y)
  | 0, _, _ => rfl
  | k + 1, g, f => by ext x; exact ιRes_equiv k g (f (g⁻¹ * x))

private lemma ιRes_d : ∀ k (y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k),
    ιRes V (k + 1) ((TopRep.d (latticeRep.{u} V) k).hom y) = (TopRep.d V k).hom (ιRes V k y)
  | 0, _ => by apply ContinuousMap.ext; intro g; rfl
  | k + 1, f => by
    apply ContinuousMap.ext
    intro g
    change ιRes V (k + 1) (f - (TopRep.d (latticeRep.{u} V) k).hom (f g)) =
      ιRes V (k + 1) f - (TopRep.d V k).hom (ιRes V k (f g))
    rw [map_sub, ιRes_d k (f g)]

private lemma range_ιRes : ∀ k, Set.range (ιRes V k) = inT V k
  | 0 => by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  | k + 1 => by
    have ih := range_ιRes k
    ext f
    constructor
    · rintro ⟨y, rfl⟩ g
      rw [← ih]
      exact ⟨y g, rfl⟩
    · intro hf
      have hhex : ∀ g : G, ∃ y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k,
          ιRes V k y = f g := fun g ↦ by
        have hfg : f g ∈ inT V k := hf g
        rw [← ih] at hfg
        exact hfg
      choose h hh using hhex
      have hcont : Continuous h := by
        rw [(ιRes_isEmbedding V k).continuous_iff]
        have : ιRes V k ∘ h = f := funext hh
        rw [this]
        exact f.continuous
      refine ⟨⟨h, hcont⟩, ?_⟩
      ext g
      exact hh g

private def qResPack (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    (k : ℕ) →
      { F : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k →+
            TopRep.resolutionX.{0, u, u} (quotRep.{u} V hcontV) k //
        Continuous F }
  | 0 => ⟨(Submodule.mkQ (pTimesLattice V)).toAddMonoidHom, continuous_quotient_mk'⟩
  | k + 1 =>
    let prev := qResPack hcontV k
    ⟨{ toFun := fun f ↦ ContinuousMap.comp ⟨prev.1, prev.2⟩ f
       map_zero' := by ext g; exact map_zero prev.1
       map_add' := fun f₁ f₂ ↦ by ext g; exact map_add prev.1 (f₁ g) (f₂ g) },
     ContinuousMap.continuous_postcomp ⟨prev.1, prev.2⟩⟩

private def qRes (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) (k : ℕ) :
    TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k →+
      TopRep.resolutionX.{0, u, u} (quotRep.{u} V hcontV) k :=
  (qResPack V hcontV k).1

private lemma qRes_equiv (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    ∀ k (g : G) (y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k),
      qRes V hcontV k ((TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k).ρ g y) =
        (TopRep.resolutionX.{0, u, u} (quotRep.{u} V hcontV) k).ρ g (qRes V hcontV k y)
  | 0, _, _ => rfl
  | k + 1, g, f => by ext x; exact qRes_equiv hcontV k g (f (g⁻¹ * x))

private lemma qRes_d (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    ∀ k (y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k),
      qRes V hcontV (k + 1) ((TopRep.d (latticeRep.{u} V) k).hom y) =
        (TopRep.d (quotRep.{u} V hcontV) k).hom (qRes V hcontV k y)
  | 0, _ => by apply ContinuousMap.ext; intro g; rfl
  | k + 1, f => by
    apply ContinuousMap.ext
    intro g
    change qRes V hcontV (k + 1) (f - (TopRep.d (latticeRep.{u} V) k).hom (f g)) =
      qRes V hcontV (k + 1) f -
        (TopRep.d (quotRep.{u} V hcontV) k).hom (qRes V hcontV k (f g))
    rw [map_sub, qRes_d hcontV k (f g)]

private lemma qRes_ker_mem_inT (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    ∀ k (y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k),
      qRes V hcontV k y = 0 → (p : ℚ_[p])⁻¹ • ιRes V k y ∈ inT V k
  | 0, y, hy => by
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hy' : y ∈ pTimesLattice V := (Submodule.Quotient.mk_eq_zero (pTimesLattice V)).mp hy
    rcases hy' with ⟨s, rfl⟩
    change (p : ℚ_[p])⁻¹ • ((p : ℚ_[p]) • s.1) ∈ invLatticeSet V
    rw [smul_smul, inv_mul_cancel₀ hp_ne, one_smul]
    exact s.2
  | k + 1, f, hf => fun g ↦
    qRes_ker_mem_inT hcontV k (f g)
      (congrArg (fun h : C(G, TopRep.resolutionX.{0, u, u} (quotRep.{u} V hcontV) k) ↦ h g) hf)

private lemma qRes_eq_zero_imp (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2))
    (k : ℕ) (y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k) (hy : qRes V hcontV k y = 0) :
    ∃ y' : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k, y = (p : ℤ_[p]) • y' := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmem : (p : ℚ_[p])⁻¹ • ιRes V k y ∈ Set.range (ιRes V k) := by
    rw [range_ιRes V k]
    exact qRes_ker_mem_inT V hcontV k y hy
  rcases hmem with ⟨y', hy'⟩
  refine ⟨y', ιRes_injective V k ?_⟩
  rw [ιRes_smul V k (p : ℤ_[p]) y', hy', smul_smul]
  have hp_coe : ((p : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) := by simp
  rw [hp_coe, mul_inv_cancel₀ hp_ne, one_smul]

private def liftResPack (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    (k : ℕ) →
      { F : TopRep.resolutionX.{0, u, u} (quotRep.{u} V hcontV) k →
            TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k //
        Continuous F ∧ ∀ y, qRes V hcontV k (F y) = y }
  | 0 =>
    letI : DiscreteTopology (quotRep.{u} V hcontV) := quotRep_discrete V hcontV
    ⟨Function.surjInv (Submodule.mkQ_surjective (pTimesLattice V)),
     continuous_of_discreteTopology,
     Function.surjInv_eq (Submodule.mkQ_surjective (pTimesLattice V))⟩
  | k + 1 =>
    let prev := liftResPack hcontV k
    ⟨fun f ↦ ContinuousMap.comp ⟨prev.1, prev.2.1⟩ f,
     ContinuousMap.continuous_postcomp ⟨prev.1, prev.2.1⟩,
     fun f ↦ by ext g; exact prev.2.2 (f g)⟩

private def ιCochain (n : ℕ) :
    (TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).X n →+
      (TopRep.homogeneousCochains.{0, u, u} V).X n where
  toFun σ := ⟨ιRes V (n + 1) σ.1, fun g ↦ by rw [← ιRes_equiv V (n + 1) g σ.1, σ.2 g]⟩
  map_zero' := Subtype.ext (map_zero (ιRes V (n + 1)))
  map_add' σ τ := Subtype.ext (map_add (ιRes V (n + 1)) σ.1 τ.1)

private lemma ιCochain_smul (n : ℕ) (a : ℤ_[p])
    (σ : (TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).X n) :
    ιCochain V n (a • σ) = (a : ℚ_[p]) • ιCochain V n σ :=
  Subtype.ext (ιRes_smul V (n + 1) a σ.1)

private lemma ιCochain_d (n : ℕ)
    (σ : (TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).X n) :
    ιCochain V (n + 1)
        (((TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).d n (n + 1)).hom σ) =
      ((TopRep.homogeneousCochains.{0, u, u} V).d n (n + 1)).hom (ιCochain V n σ) := by
  apply Subtype.ext
  change ιRes V (n + 2)
      (((TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).d n (n + 1)).hom σ).1 =
    (((TopRep.homogeneousCochains.{0, u, u} V).d n (n + 1)).hom (ιCochain V n σ)).1
  rw [TopRep.homogeneousCochains.d_apply, TopRep.homogeneousCochains.d_apply]
  exact ιRes_d V (n + 1) σ.1

private def qCochain (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) (n : ℕ) :
    (TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).X n →+
      (TopRep.homogeneousCochains.{0, u, u} (quotRep.{u} V hcontV)).X n where
  toFun σ := ⟨qRes V hcontV (n + 1) σ.1, fun g ↦ by
    rw [← qRes_equiv V hcontV (n + 1) g σ.1, σ.2 g]⟩
  map_zero' := Subtype.ext (map_zero (qRes V hcontV (n + 1)))
  map_add' σ τ := Subtype.ext (map_add (qRes V hcontV (n + 1)) σ.1 τ.1)

private lemma qCochain_d (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) (n : ℕ)
    (σ : (TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).X n) :
    qCochain V hcontV (n + 1)
        (((TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).d n (n + 1)).hom σ) =
      ((TopRep.homogeneousCochains.{0, u, u} (quotRep.{u} V hcontV)).d n (n + 1)).hom
        (qCochain V hcontV n σ) := by
  apply Subtype.ext
  change qRes V hcontV (n + 2)
      (((TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).d n (n + 1)).hom σ).1 =
    (((TopRep.homogeneousCochains.{0, u, u} (quotRep.{u} V hcontV)).d n (n + 1)).hom
      (qCochain V hcontV n σ)).1
  rw [TopRep.homogeneousCochains.d_apply, TopRep.homogeneousCochains.d_apply]
  exact qRes_d V hcontV (n + 1) σ.1

private lemma qCochain_surj (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) (n : ℕ) :
    Function.Surjective (qCochain V hcontV n) := by
  intro β
  let y₀ : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n := (liftResPack V hcontV n).1 (β.1 1)
  have hactT : Continuous (fun g : G ↦ (TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ g y₀) :=
    (resolutionX_continuous_action (latticeRep.{u} V) (latticeRep_continuous_action V hcontV) n).comp
      (continuous_id.prodMk continuous_const)
  let b_fun : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) (n + 1) :=
    ⟨fun g ↦ (TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ g y₀, hactT⟩
  have hb_inv : b_fun ∈ (TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) (n + 1)).ρ.invariants := by
    intro g
    ext x
    change (TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ g
        ((TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ (g⁻¹ * x) y₀) =
      (TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ x y₀
    have hmul : (TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ g
          ((TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ (g⁻¹ * x) y₀) =
        (TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ (g * (g⁻¹ * x)) y₀ := by
      have hm := map_mul (TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ g (g⁻¹ * x)
      exact (DFunLike.congr_fun hm y₀).symm
    rw [hmul, mul_inv_cancel_left]
  refine ⟨⟨b_fun, hb_inv⟩, ?_⟩
  apply Subtype.ext
  ext g
  change qRes V hcontV n ((TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) n).ρ g y₀) = β.1 g
  rw [qRes_equiv V hcontV n g y₀, (liftResPack V hcontV n).2.2 (β.1 1)]
  have hβ := congrArg
    (fun f : C(G, TopRep.resolutionX.{0, u, u} (quotRep.{u} V hcontV) n) ↦ f g) (β.2 g)
  simpa [mul_inv_cancel, inv_mul_cancel] using hβ

private noncomputable def resEquivFun (k : ℕ) :
    TopRep.resolutionX V k ≃L[ℚ_[p]] C(IterProd G k, Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) :=
  let eC : C(V, Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) := ⟨equivFunV V, (equivFunV V).continuous⟩
  let eSymmC : C(Fin (Module.finrank ℚ_[p] V) → ℚ_[p], V) :=
    ⟨(equivFunV V).symm, (equivFunV V).symm.continuous⟩
  (resolutionCurry V k).trans
    { toFun := fun f ↦ eC.comp f
      invFun := fun f ↦ eSymmC.comp f
      map_add' := fun f₁ f₂ ↦ by
        apply ContinuousMap.ext
        intro x
        exact map_add (equivFunV V) (f₁ x) (f₂ x)
      map_smul' := fun r f ↦ by
        apply ContinuousMap.ext
        intro x
        exact map_smul (equivFunV V) r (f x)
      left_inv := fun f ↦ by
        apply ContinuousMap.ext
        intro x
        exact (equivFunV V).symm_apply_apply (f x)
      right_inv := fun f ↦ by
        apply ContinuousMap.ext
        intro x
        exact (equivFunV V).apply_symm_apply (f x)
      continuous_toFun := ContinuousMap.continuous_postcomp eC
      continuous_invFun := ContinuousMap.continuous_postcomp eSymmC }

private lemma norm_resEquivFun_le_one :
    ∀ k (f : TopRep.resolutionX V k), f ∈ inT V k →
      ∀ x : IterProd G k, ‖resEquivFun V k f x‖ ≤ 1
  | 0, _, hv, _ => invLatticeSet_subset V hv
  | k + 1, f, hf, ⟨g, x⟩ => norm_resEquivFun_le_one k (f g) (hf g) x

private lemma tendsto_pow_p_inT_zero (k : ℕ) (u : ℕ → TopRep.resolutionX V k)
    (hu : ∀ N, u N ∈ inT V k) :
    Filter.Tendsto (fun N : ℕ ↦ (p : ℚ_[p]) ^ N • u N) Filter.atTop (nhds 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_one_lt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hp_inv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_one_lt
  have hlim : Filter.Tendsto (fun N : ℕ ↦ resEquivFun V k ((p : ℚ_[p]) ^ N • u N))
      Filter.atTop (nhds 0) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hgeom : Filter.Tendsto (fun N : ℕ ↦ ((p : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hp_inv_nonneg hp_inv_lt_one
    filter_upwards [hgeom.eventually (gt_mem_nhds hε)] with N hN x _
    rw [dist_comm, ContinuousMap.zero_apply, dist_zero_right]
    change ‖resEquivFun V k ((p : ℚ_[p]) ^ N • u N) x‖ < ε
    rw [map_smul, ContinuousMap.smul_apply, norm_smul, norm_pow, Padic.norm_p]
    calc ((p : ℝ)⁻¹) ^ N * ‖resEquivFun V k (u N) x‖
        ≤ ((p : ℝ)⁻¹) ^ N * 1 :=
          mul_le_mul_of_nonneg_left (norm_resEquivFun_le_one V k (u N) (hu N) x)
            (pow_nonneg hp_inv_nonneg N)
      _ = ((p : ℝ)⁻¹) ^ N := mul_one _
      _ < ε := hN
  have h0 := ((resEquivFun V k).symm.continuous.tendsto 0).comp hlim
  have h0' : ((resEquivFun V k).symm ∘ fun N : ℕ ↦ resEquivFun V k ((p : ℚ_[p]) ^ N • u N)) =
      (fun N : ℕ ↦ (p : ℚ_[p]) ^ N • u N) := by
    ext N
    exact (resEquivFun V k).symm_apply_apply _
  rw [h0', map_zero] at h0
  exact h0

private lemma exists_tendsto_sum_pow_p_inT (k : ℕ) (u : ℕ → TopRep.resolutionX V k)
    (hu : ∀ n, u n ∈ inT V k) :
    ∃ L : TopRep.resolutionX V k,
      Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • u n)
        Filter.atTop (nhds L) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_one_lt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hp_inv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_one_lt
  let term : ℕ → IterProd G k → (Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) :=
    fun n x ↦ resEquivFun V k ((p : ℚ_[p]) ^ n • u n) x
  have hsum_geom : Summable (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) :=
    summable_geometric_of_lt_one hp_inv_nonneg hp_inv_lt_one
  have hbound : ∀ n x, ‖term n x‖ ≤ ((p : ℝ)⁻¹) ^ n := fun n x ↦ by
    change ‖resEquivFun V k ((p : ℚ_[p]) ^ n • u n) x‖ ≤ ((p : ℝ)⁻¹) ^ n
    rw [map_smul, ContinuousMap.smul_apply, norm_smul, norm_pow, Padic.norm_p]
    calc ((p : ℝ)⁻¹) ^ n * ‖resEquivFun V k (u n) x‖
        ≤ ((p : ℝ)⁻¹) ^ n * 1 :=
          mul_le_mul_of_nonneg_left (norm_resEquivFun_le_one V k (u n) (hu n) x)
            (pow_nonneg hp_inv_nonneg n)
      _ = ((p : ℝ)⁻¹) ^ n := mul_one _
  have hunif : TendstoUniformly
      (fun N : ℕ ↦ fun x : IterProd G k ↦ ∑ n ∈ Finset.range N, term n x)
      (fun x : IterProd G k ↦ ∑' n : ℕ, term n x) Filter.atTop :=
    tendstoUniformly_tsum_nat hsum_geom hbound
  have hcont_lim : Continuous (fun x : IterProd G k ↦ ∑' n : ℕ, term n x) :=
    hunif.continuous (Filter.Frequently.of_forall fun N ↦
      continuous_finsetSum _ fun n _ ↦ (resEquivFun V k ((p : ℚ_[p]) ^ n • u n)).continuous)
  let F_lim : C(IterProd G k, Fin (Module.finrank ℚ_[p] V) → ℚ_[p]) :=
    ⟨fun x ↦ ∑' n : ℕ, term n x, hcont_lim⟩
  have hlim_F : Filter.Tendsto
      (fun N : ℕ ↦ resEquivFun V k (∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • u n))
      Filter.atTop (nhds F_lim) := by
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K _
    have hfun : (fun N : ℕ ↦ ⇑(resEquivFun V k (∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • u n))) =
        (fun N : ℕ ↦ fun x : IterProd G k ↦ ∑ n ∈ Finset.range N, term n x) := by
      ext N x
      simp [term, map_sum]
    rw [hfun]
    exact hunif.tendstoUniformlyOn (s := K)
  refine ⟨(resEquivFun V k).symm F_lim, ?_⟩
  have hres := ((resEquivFun V k).symm.continuous.tendsto F_lim).comp hlim_F
  have hres' : ((resEquivFun V k).symm ∘
        fun N : ℕ ↦ resEquivFun V k (∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • u n)) =
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • u n) := by
    ext N
    exact (resEquivFun V k).symm_apply_apply _
  rw [hres'] at hres
  exact hres

private lemma ιRes_smul_p (k : ℕ) (y : TopRep.resolutionX.{0, u, u} (latticeRep.{u} V) k) :
    ιRes V k ((p : ℤ_[p]) • y) = (p : ℚ_[p]) • ιRes V k y := by
  rw [ιRes_smul V k (p : ℤ_[p]) y]
  have hp_coe : ((p : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) := by simp
  rw [hp_coe]

private lemma ιCochain_smul_p (n : ℕ)
    (σ : (TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).X n) :
    ιCochain V n ((p : ℤ_[p]) • σ) = (p : ℚ_[p]) • ιCochain V n σ :=
  Subtype.ext (ιRes_smul_p V (n + 1) σ.1)

private lemma case_succ (m : ℕ)
    (hfin : ∀ (M : TopRep.{u} (ZMod p) G) [DiscreteTopology M] [Module.Finite (ZMod p) M],
      Continuous (fun x : G × M ↦ M.ρ x.1 x.2) →
      Module.Finite (ZMod p) (continuousCohomology (m + 1) M))
    (hcontV : Continuous (fun x : G × V ↦ V.ρ x.1 x.2)) :
    Module.Finite ℚ_[p] (continuousCohomology (m + 1) V) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_one_lt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_inv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hp_inv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_one_lt
  have hp_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let Q_rep : TopRep.{u} (ZMod p) G := quotRep.{u} V hcontV
  let T_rep : TopRep.{u} ℤ_[p] G := latticeRep.{u} V
  have hQ_disc : DiscreteTopology Q_rep := quotRep_discrete V hcontV
  have hQ_finmod : Module.Finite (ZMod p) Q_rep := quotRep_finite_module V hcontV
  have hQ_fincoh : Module.Finite (ZMod p) (continuousCohomology (m + 1) Q_rep) :=
    @hfin Q_rep hQ_disc hQ_finmod (quotRep_continuous_action V hcontV)
  have hQ_fin : Finite (continuousCohomology (m + 1) Q_rep) :=
    @Module.finite_of_finite (ZMod p) _ _ _ _ _ hQ_fincoh
  let S_Q := (TopRep.homogeneousCochains.{0, u, u} Q_rep).sc' m (m + 1) (m + 2)
  have hSQ_fin : Finite (S_Q.g.hom.ker ⧸ (toCyclesHom S_Q).hom.range) :=
    @Finite.of_equiv _ _ hQ_fin (contCohomSuccEquiv Q_rep m).toEquiv
  let Z_T := ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom.ker
  let qZ : Z_T → S_Q.g.hom.ker := fun z ↦
    ⟨qCochain V hcontV (m + 1) z.1, by
      change ((TopRep.homogeneousCochains.{0, u, u} Q_rep).d (m + 1) (m + 2)).hom
        (qCochain V hcontV (m + 1) z.1) = 0
      rw [← qCochain_d V hcontV (m + 1) z.1]
      have hz : ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z.1 = 0 := z.2
      rw [hz, map_zero]⟩
  let ψ : Z_T → S_Q.g.hom.ker ⧸ (toCyclesHom S_Q).hom.range :=
    fun z ↦ Submodule.Quotient.mk (qZ z)
  have hrange_fin : (Set.range ψ).Finite :=
    Set.Finite.subset (@Set.finite_univ _ hSQ_fin) (Set.subset_univ _)
  let _ : Fintype (Set.range ψ) := hrange_fin.fintype
  let r := Fintype.card (Set.range ψ)
  let enumRange : Fin r ≃ Set.range ψ := (Fintype.equivFin (Set.range ψ)).symm
  let c : Fin r → Z_T := fun j ↦ Classical.choose (enumRange j).2
  have hc_spec : ∀ j : Fin r, ψ (c j) = (enumRange j).1 := fun j ↦
    Classical.choose_spec (enumRange j).2
  have hc_cover : ∀ z : Z_T, ∃ j : Fin r, ψ z = ψ (c j) := fun z ↦
    ⟨enumRange.symm ⟨ψ z, ⟨z, rfl⟩⟩, by rw [hc_spec, Equiv.apply_symm_apply]⟩
  have one_step : ∀ z : Z_T,
      ∃ (j : Fin r) (b : (TopRep.homogeneousCochains.{0, u, u} T_rep).X m) (z' : Z_T),
        z.1 = (c j).1 +
          ((TopRep.homogeneousCochains.{0, u, u} T_rep).d m (m + 1)).hom b +
          (p : ℤ_[p]) • z'.1 := by
    intro z
    obtain ⟨j, hj⟩ := hc_cover z
    have hdiff_mem : qZ z - qZ (c j) ∈ (toCyclesHom S_Q).hom.range := by
      rw [← Submodule.Quotient.eq]
      exact hj
    rcases hdiff_mem with ⟨β, hβ⟩
    obtain ⟨b, hb⟩ := qCochain_surj V hcontV m β
    let w : (TopRep.homogeneousCochains.{0, u, u} T_rep).X (m + 1) :=
      z.1 - (c j).1 - ((TopRep.homogeneousCochains.{0, u, u} T_rep).d m (m + 1)).hom b
    have hw_q : qCochain V hcontV (m + 1) w = 0 := by
      have hβ' : ((TopRep.homogeneousCochains.{0, u, u} (quotRep.{u} V hcontV)).d m (m + 1)).hom β =
          qCochain V hcontV (m + 1) z.1 - qCochain V hcontV (m + 1) (c j).1 :=
        congrArg Subtype.val hβ
      change qCochain V hcontV (m + 1)
          (z.1 - (c j).1 -
            ((TopRep.homogeneousCochains.{0, u, u} (latticeRep.{u} V)).d m (m + 1)).hom b) = 0
      rw [map_sub, map_sub, qCochain_d V hcontV m b, hb, hβ', sub_self]
    obtain ⟨z'_val, hz'_val⟩ := qRes_eq_zero_imp V hcontV (m + 2) w.1 (congrArg Subtype.val hw_q)
    have hz'_inv : z'_val ∈ (TopRep.resolutionX.{0, u, u} T_rep (m + 2)).ρ.invariants := by
      intro g
      apply ιRes_injective V (m + 2)
      apply smul_right_injective (TopRep.resolutionX.{0, u, u} V (m + 2)) hp_ne_zero
      dsimp only
      rw [← ιRes_smul_p V (m + 2), ← ιRes_smul_p V (m + 2)]
      have h1 : (p : ℤ_[p]) • (TopRep.resolutionX.{0, u, u} T_rep (m + 2)).ρ g z'_val =
          (TopRep.resolutionX.{0, u, u} T_rep (m + 2)).ρ g ((p : ℤ_[p]) • z'_val) :=
        (map_smul ((TopRep.resolutionX.{0, u, u} T_rep (m + 2)).ρ g) (p : ℤ_[p]) z'_val).symm
      rw [h1, ← hz'_val, w.2 g]
    let z'_co : (TopRep.homogeneousCochains.{0, u, u} T_rep).X (m + 1) := ⟨z'_val, hz'_inv⟩
    have hw_eq : w = (p : ℤ_[p]) • z'_co := Subtype.ext hz'_val
    have hz'_ker : z'_co ∈ Z_T := by
      change ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z'_co = 0
      apply Subtype.ext
      apply ιRes_injective V (m + 3)
      apply smul_right_injective (TopRep.resolutionX.{0, u, u} V (m + 3)) hp_ne_zero
      have h0 : ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom w = 0 := by
        simp only [w, map_sub]
        have hz0 : ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z.1 = 0 := z.2
        have hc0 : ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom (c j).1 = 0 :=
          (c j).2
        have hd2 : ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom
            (((TopRep.homogeneousCochains.{0, u, u} T_rep).d m (m + 1)).hom b) = 0 :=
          ConcreteCategory.congr_hom
            ((TopRep.homogeneousCochains.{0, u, u} T_rep).d_comp_d m (m + 1) (m + 2)) b
        rw [hz0, hc0, hd2, sub_self, sub_zero]
      rw [hw_eq, map_smul] at h0
      have h0_val : ((p : ℤ_[p]) •
          ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z'_co).1 = 0 :=
        congrArg Subtype.val h0
      change (p : ℚ_[p]) • ιRes V (m + 3)
          (((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z'_co).1 =
        (p : ℚ_[p]) • ιRes V (m + 3) 0
      rw [← ιRes_smul_p V (m + 3), map_zero, smul_zero]
      change ιRes V (m + 3) ((p : ℤ_[p]) •
          ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z'_co).1 = 0
      rw [h0_val, map_zero]
    refine ⟨j, b, ⟨z'_co, hz'_ker⟩, ?_⟩
    calc z.1 = w + (c j).1 +
          ((TopRep.homogeneousCochains.{0, u, u} T_rep).d m (m + 1)).hom b := by
          dsimp only [w]
          abel
      _ = (p : ℤ_[p]) • z'_co + (c j).1 +
            ((TopRep.homogeneousCochains.{0, u, u} T_rep).d m (m + 1)).hom b := by rw [hw_eq]
      _ = (c j).1 + ((TopRep.homogeneousCochains.{0, u, u} T_rep).d m (m + 1)).hom b +
            (p : ℤ_[p]) • z'_co := by abel
  have span_Z_T : ∀ z₀ : Z_T,
      ∃ (a : Fin r → ℚ_[p]) (b : (TopRep.homogeneousCochains.{0, u, u} V).X m),
        ιCochain V (m + 1) z₀.1 =
          ∑ j : Fin r, a j • ιCochain V (m + 1) (c j).1 +
            ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom b := by
    intro z₀
    choose stepJ stepB stepZ hstep using one_step
    let zSeq : ℕ → Z_T := Nat.rec z₀ fun _ z ↦ stepZ z
    let jSeq : ℕ → Fin r := fun n ↦ stepJ (zSeq n)
    let bSeq : ℕ → (TopRep.homogeneousCochains.{0, u, u} T_rep).X m := fun n ↦ stepB (zSeq n)
    have hrec : ∀ N : ℕ,
        ιCochain V (m + 1) z₀.1 =
          ∑ j : Fin r,
            (∑ n ∈ Finset.range N, if jSeq n = j then (p : ℚ_[p]) ^ n else 0) •
              ιCochain V (m + 1) (c j).1 +
          ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom
            (∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • ιCochain V m (bSeq n)) +
          (p : ℚ_[p]) ^ N • ιCochain V (m + 1) (zSeq N).1 := by
      intro N
      induction N with
      | zero => simp [zSeq]
      | succ N ih =>
        have hN := hstep (zSeq N)
        have hN_V : ιCochain V (m + 1) (zSeq N).1 =
            ιCochain V (m + 1) (c (jSeq N)).1 +
            ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom (ιCochain V m (bSeq N)) +
            (p : ℚ_[p]) • ιCochain V (m + 1) (zSeq (N + 1)).1 := by
          have hmap := congrArg (ιCochain V (m + 1)) hN
          dsimp only [T_rep] at hmap
          rw [map_add, map_add, ιCochain_d V m, ιCochain_smul_p V (m + 1)] at hmap
          exact hmap
        have hsum_j :
            ∑ j : Fin r,
              (∑ n ∈ Finset.range (N + 1), if jSeq n = j then (p : ℚ_[p]) ^ n else 0) •
                ιCochain V (m + 1) (c j).1 =
            ∑ j : Fin r,
              (∑ n ∈ Finset.range N, if jSeq n = j then (p : ℚ_[p]) ^ n else 0) •
                ιCochain V (m + 1) (c j).1 +
              (p : ℚ_[p]) ^ N • ιCochain V (m + 1) (c (jSeq N)).1 := by
          simp_rw [Finset.sum_range_succ, add_smul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single (jSeq N)]
          · simp
          · intro j _ hne
            simp [Ne.symm hne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hsum_j, Finset.sum_range_succ, map_add, map_smul, pow_succ, mul_smul]
        rw [ih, hN_V, smul_add, smul_add]
        abel
    have hsum_geom : Summable (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ n) :=
      summable_geometric_of_lt_one hp_inv_nonneg hp_inv_lt_one
    have hcoeff_summable : ∀ j : Fin r,
        Summable (fun n : ℕ ↦ if jSeq n = j then (p : ℚ_[p]) ^ n else 0) := fun j ↦ by
      refine Summable.of_norm_bounded hsum_geom fun n ↦ ?_
      split_ifs
      · rw [norm_pow, Padic.norm_p]
      · rw [norm_zero]
        exact pow_nonneg hp_inv_nonneg n
    let a : Fin r → ℚ_[p] := fun j ↦ ∑' n : ℕ, if jSeq n = j then (p : ℚ_[p]) ^ n else 0
    have hlim_a : Filter.Tendsto
        (fun N : ℕ ↦ ∑ j : Fin r,
          (∑ n ∈ Finset.range N, if jSeq n = j then (p : ℚ_[p]) ^ n else 0) •
            ιCochain V (m + 1) (c j).1)
        Filter.atTop (nhds (∑ j : Fin r, a j • ιCochain V (m + 1) (c j).1)) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      exact ((hcoeff_summable j).hasSum.tendsto_sum_nat).smul tendsto_const_nhds
    have hb_inT : ∀ n : ℕ, (ιCochain V m (bSeq n)).1 ∈ inT V (m + 1) := fun n ↦ by
      rw [← range_ιRes V (m + 1)]
      exact ⟨(bSeq n).1, rfl⟩
    obtain ⟨b_val, hb_lim⟩ :=
      exists_tendsto_sum_pow_p_inT V (m + 1) (fun n ↦ (ιCochain V m (bSeq n)).1) hb_inT
    have : T2Space (TopRep.resolutionX.{0, u, u} V (m + 1)) := resolutionX_t2Space V (m + 1)
    have hb_mem : b_val ∈ (TopRep.resolutionX.{0, u, u} V (m + 1)).ρ.invariants := by
      refine (isClosed_invariants (TopRep.resolutionX.{0, u, u} V (m + 1))).mem_of_tendsto hb_lim ?_
      refine Filter.Eventually.of_forall fun N ↦ ?_
      exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (ιCochain V m (bSeq n)).2
    let b_lim : (TopRep.homogeneousCochains.{0, u, u} V).X m := ⟨b_val, hb_mem⟩
    have hb_sub_lim : Filter.Tendsto
        (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • ιCochain V m (bSeq n))
        Filter.atTop (nhds b_lim) := by
      refine tendsto_subtype_rng.mpr ?_
      have hval : (fun N : ℕ ↦
          ((∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • ιCochain V m (bSeq n)) :
            (TopRep.resolutionX.{0, u, u} V (m + 1)).ρ.invariants).1) =
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • (ιCochain V m (bSeq n)).1) := by
        funext N
        exact AddSubmonoidClass.coe_finsetSum
          (fun n ↦ (p : ℚ_[p]) ^ n • (ιCochain V m (bSeq n) :
            (TopRep.resolutionX.{0, u, u} V (m + 1)).ρ.invariants))
          (Finset.range N)
      exact hval.symm ▸ hb_lim
    have hlim_db : Filter.Tendsto
        (fun N : ℕ ↦ ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom
          (∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • ιCochain V m (bSeq n)))
        Filter.atTop (nhds (((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom b_lim)) :=
      (((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom.continuous.tendsto b_lim).comp
        hb_sub_lim
    have hz_inT : ∀ N : ℕ, (ιCochain V (m + 1) (zSeq N).1).1 ∈ inT V (m + 2) := fun N ↦ by
      rw [← range_ιRes V (m + 2)]
      exact ⟨(zSeq N).1.1, rfl⟩
    have hlim_rem : Filter.Tendsto
        (fun N : ℕ ↦ (p : ℚ_[p]) ^ N • ιCochain V (m + 1) (zSeq N).1)
        Filter.atTop (nhds 0) := by
      refine tendsto_subtype_rng.mpr ?_
      exact tendsto_pow_p_inT_zero V (m + 2)
        (fun N ↦ (ιCochain V (m + 1) (zSeq N).1).1) hz_inT
    have : T2Space ((TopRep.homogeneousCochains.{0, u, u} V).X (m + 1)) :=
      t2Space_homogeneousCochains V (m + 1)
    have hlim_rhs : Filter.Tendsto
        (fun N : ℕ ↦
          ∑ j : Fin r,
            (∑ n ∈ Finset.range N, if jSeq n = j then (p : ℚ_[p]) ^ n else 0) •
              ιCochain V (m + 1) (c j).1 +
          ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom
            (∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • ιCochain V m (bSeq n)) +
          (p : ℚ_[p]) ^ N • ιCochain V (m + 1) (zSeq N).1)
        Filter.atTop
        (nhds (∑ j : Fin r, a j • ιCochain V (m + 1) (c j).1 +
          ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom b_lim + 0)) :=
      (hlim_a.add hlim_db).add hlim_rem
    have hlim_const : Filter.Tendsto
        (fun _ : ℕ ↦ ιCochain V (m + 1) z₀.1) Filter.atTop (nhds (ιCochain V (m + 1) z₀.1)) :=
      tendsto_const_nhds
    have hlim_eq : Filter.Tendsto
        (fun _ : ℕ ↦ ιCochain V (m + 1) z₀.1) Filter.atTop
        (nhds (∑ j : Fin r, a j • ιCochain V (m + 1) (c j).1 +
          ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom b_lim + 0)) := by
      have hfun : (fun _ : ℕ ↦ ιCochain V (m + 1) z₀.1) =
          (fun N : ℕ ↦
            ∑ j : Fin r,
              (∑ n ∈ Finset.range N, if jSeq n = j then (p : ℚ_[p]) ^ n else 0) •
                ιCochain V (m + 1) (c j).1 +
            ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom
              (∑ n ∈ Finset.range N, (p : ℚ_[p]) ^ n • ιCochain V m (bSeq n)) +
            (p : ℚ_[p]) ^ N • ιCochain V (m + 1) (zSeq N).1) := funext hrec
      rw [hfun]
      exact hlim_rhs
    refine ⟨a, b_lim, ?_⟩
    have hu := tendsto_nhds_unique hlim_const hlim_eq
    rw [add_zero] at hu
    exact hu
  let S_V := (TopRep.homogeneousCochains.{0, u, u} V).sc' m (m + 1) (m + 2)
  let ιZ : Z_T → S_V.g.hom.ker := fun z ↦
    ⟨ιCochain V (m + 1) z.1, by
      change ((TopRep.homogeneousCochains.{0, u, u} V).d (m + 1) (m + 2)).hom
        (ιCochain V (m + 1) z.1) = 0
      rw [← ιCochain_d V (m + 1) z.1]
      have hz : ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z.1 = 0 := z.2
      rw [hz, map_zero]⟩
  let gen : Fin r → S_V.g.hom.ker ⧸ (toCyclesHom S_V).hom.range :=
    fun j ↦ Submodule.Quotient.mk (ιZ (c j))
  have hspan_top : Submodule.span ℚ_[p] (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine Submodule.Quotient.induction_on _ x fun zV ↦ ?_
    let zV_co : (TopRep.homogeneousCochains.{0, u, u} V).X (m + 1) := zV.1
    obtain ⟨N, hN⟩ := exists_pow_p_smul_mem_inT V hcontV (m + 2) zV_co.1
    rw [← range_ιRes V (m + 2)] at hN
    rcases hN with ⟨z0_val, hz0_val⟩
    have hz0_inv : z0_val ∈ (TopRep.resolutionX.{0, u, u} T_rep (m + 2)).ρ.invariants := by
      intro g
      apply ιRes_injective V (m + 2)
      rw [ιRes_equiv V (m + 2) g z0_val, hz0_val, map_smul, zV_co.2 g]
    let z0_co : (TopRep.homogeneousCochains.{0, u, u} T_rep).X (m + 1) := ⟨z0_val, hz0_inv⟩
    have hz0_eq : ιCochain V (m + 1) z0_co = (p : ℚ_[p]) ^ N • zV_co := Subtype.ext hz0_val
    have hz0_ker : z0_co ∈ Z_T := by
      change ((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z0_co = 0
      apply Subtype.ext
      apply ιRes_injective V (m + 3)
      have h1 : ιCochain V (m + 2)
          (((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z0_co) = 0 := by
        rw [ιCochain_d V (m + 1) z0_co, hz0_eq, map_smul]
        have hzV : ((TopRep.homogeneousCochains.{0, u, u} V).d (m + 1) (m + 2)).hom zV_co = 0 := zV.2
        rw [hzV, smul_zero]
      have h2 : ιRes V (m + 3)
          (((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z0_co).1 = 0 :=
        congrArg Subtype.val h1
      change ιRes V (m + 3)
          (((TopRep.homogeneousCochains.{0, u, u} T_rep).d (m + 1) (m + 2)).hom z0_co).1 =
        ιRes V (m + 3) 0
      rw [map_zero]
      exact h2
    obtain ⟨a, b, hab⟩ := span_Z_T ⟨z0_co, hz0_ker⟩
    have hzV_eq : zV_co =
        ∑ j : Fin r, (((p : ℚ_[p]) ^ N)⁻¹ * a j) • ιCochain V (m + 1) (c j).1 +
          ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom (((p : ℚ_[p]) ^ N)⁻¹ • b) := by
      have hpow_ne : (p : ℚ_[p]) ^ N ≠ 0 := pow_ne_zero N hp_ne_zero
      have hmul : ((p : ℚ_[p]) ^ N)⁻¹ • ((p : ℚ_[p]) ^ N • zV_co) =
          ((p : ℚ_[p]) ^ N)⁻¹ •
            (∑ j : Fin r, a j • ιCochain V (m + 1) (c j).1 +
              ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom b) :=
        congrArg (fun y ↦ ((p : ℚ_[p]) ^ N)⁻¹ • y) (hz0_eq.symm.trans hab)
      rw [smul_smul, inv_mul_cancel₀ hpow_ne, one_smul, smul_add, Finset.smul_sum, ← map_smul] at hmul
      simp_rw [smul_smul] at hmul
      exact hmul
    have hq_eq : (Submodule.Quotient.mk zV : S_V.g.hom.ker ⧸ (toCyclesHom S_V).hom.range) =
        ∑ j : Fin r, (((p : ℚ_[p]) ^ N)⁻¹ * a j) • gen j := by
      have hsum_mk : (∑ j : Fin r, (((p : ℚ_[p]) ^ N)⁻¹ * a j) • gen j) =
          Submodule.Quotient.mk (∑ j : Fin r, (((p : ℚ_[p]) ^ N)⁻¹ * a j) • ιZ (c j)) := by
        simp only [gen, ← Submodule.mkQ_apply, ← map_smul, ← map_sum]
      rw [hsum_mk, Submodule.Quotient.eq]
      refine ⟨((p : ℚ_[p]) ^ N)⁻¹ • b, ?_⟩
      apply Subtype.ext
      rw [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum]
      simp only [SetLike.val_smul]
      change ((TopRep.homogeneousCochains.{0, u, u} V).d m (m + 1)).hom (((p : ℚ_[p]) ^ N)⁻¹ • b) =
        zV_co - ∑ j : Fin r, (((p : ℚ_[p]) ^ N)⁻¹ * a j) • ιCochain V (m + 1) (c j).1
      rw [hzV_eq]
      abel
    rw [hq_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfin_quot : Module.Finite ℚ_[p] (S_V.g.hom.ker ⧸ (toCyclesHom S_V).hom.range) := by
    rw [Module.finite_def, ← hspan_top]
    exact Submodule.fg_span (Set.finite_range gen)
  exact Module.Finite.equiv (contCohomSuccEquiv V m).symm

end LatticeAndCohomology

end

end OMA.Proof_mo_469884

theorem OMA.solution : type_of% @OMA.S_mo_469884.main := by
  intro p _ G _ _ _ _ _ _ i hfin V _ _ hcontV
  cases i with
  | zero => exact OMA.Proof_mo_469884.case_zero p G V
  | succ m => exact OMA.Proof_mo_469884.case_succ V m hfin hcontV
