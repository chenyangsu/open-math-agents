import OMAStatements.S_mo_328301

/-!
Complete proof of MathOverflow 328301 (OMA.S_mo_328301.main).

Summary of the proof structure:
- Section 1: Basic properties of `tensorSub`, `tensorFil`, `prevFil`, `degSub`,
  `tensorGrPieceMap`, `tensorGrToGrTensor`, and nonvanishing of pure tensors over a field.
- Section 2: Filtration splitting over a field `k` (`Gr F ≃ₗ[k] V` respecting `F`),
  proving that the canonical lax-monoidal map `tensorGrToGrTensor F G` is bijective and
  degree-preserving, together with functoriality and associativity of `grMapOfFilMap`.
- Section 3: Existence, uniqueness, coassociativity, and ℕ-grading of the associated
  graded comultiplication `grComul`.
- Section 4: Coassociativity of `altProdComul` and admissibility + coalgebra compatibility
  of the true tensor/word filtration `altProdTensorFil`.
- Section 5: Canonical graded coalgebra isomorphism
  `AltProd k (Gr F₁) (Gr F₂) ≃ₗ[k] Gr (altProdTensorFil F₁ F₂)`.
- Section 6: Negative resolution for the author's literal filtration `altProdSumFil`:
  universal failure of coalgebra compatibility for all nontrivial filtered coalgebras (1a),
  universal failure of graded isomorphism for all nontrivial stabilizing filtered coalgebras (1b),
  and explicit 3-dimensional genuinely non-cocommutative witnesses over every field `k` (1c).
-/

open scoped TensorProduct DirectSum
open OMA.S_mo_328301

namespace Mo328301Proof

universe u

/-! ### Section 1: Basic lemmas on `tensorSub`, `tensorFil`, `Gr`, and pure tensors -/

section Basic

variable {k : Type u} [Field k]

lemma tensorSub_mono {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N]
    {U U' : Submodule k M} {V V' : Submodule k N} (hU : U ≤ U') (hV : V ≤ V') :
    tensorSub U V ≤ tensorSub U' V' :=
  TensorProduct.range_mapIncl_mono hU hV

lemma tmul_mem_tensorSub {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N]
    {U : Submodule k M} {V : Submodule k N} {u : M} {v : N}
    (hu : u ∈ U) (hv : v ∈ V) : u ⊗ₜ[k] v ∈ tensorSub U V :=
  ⟨⟨u, hu⟩ ⊗ₜ[k] ⟨v, hv⟩, rfl⟩

lemma tensorSub_le_iff {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N]
    {U : Submodule k M} {V : Submodule k N} {W : Submodule k (M ⊗[k] N)} :
    tensorSub U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, u ⊗ₜ[k] v ∈ W := by
  constructor
  · intro h u hu v hv
    exact h (tmul_mem_tensorSub hu hv)
  · rintro h _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul u v => exact h u.1 u.2 v.1 v.2

lemma tensorSub_bot_left {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] (V : Submodule k N) :
    tensorSub (⊥ : Submodule k M) V = ⊥ := by
  rw [eq_bot_iff, tensorSub_le_iff]
  intro u hu v _
  rw [(Submodule.mem_bot k).mp hu, TensorProduct.zero_tmul]
  exact Submodule.zero_mem _

lemma tensorSub_bot_right {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] (U : Submodule k M) :
    tensorSub U (⊥ : Submodule k N) = ⊥ := by
  rw [eq_bot_iff, tensorSub_le_iff]
  intro u _ v hv
  rw [(Submodule.mem_bot k).mp hv, TensorProduct.tmul_zero]
  exact Submodule.zero_mem _

lemma tensorSub_top_top {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N] :
    tensorSub (⊤ : Submodule k M) (⊤ : Submodule k N) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul u v => exact tmul_mem_tensorSub trivial trivial

lemma map_tensorSub {M M' N N' : Type u}
    [AddCommMonoid M] [Module k M] [AddCommMonoid M'] [Module k M']
    [AddCommMonoid N] [Module k N] [AddCommMonoid N'] [Module k N']
    (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (U : Submodule k M) (V : Submodule k N) :
    (tensorSub U V).map (TensorProduct.map f g) = tensorSub (U.map f) (V.map g) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorSub_le_iff]
    intro u hu v hv
    exact tmul_mem_tensorSub (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hv)
  · rw [tensorSub_le_iff]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact ⟨u ⊗ₜ[k] v, tmul_mem_tensorSub hu hv, rfl⟩

lemma tensorFil_mono {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N]
    {F : ℕ → Submodule k M} {G : ℕ → Submodule k N}
    (hF : Monotone F) : Monotone (tensorFil F G) := by
  intro m n hmn
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  have hpq' : (p + (n - m)) + q = n := by omega
  refine le_trans (tensorSub_mono (hF (Nat.le_add_right p (n - m))) le_rfl) ?_
  exact le_iSup_of_le (p + (n - m)) (le_iSup_of_le q (le_iSup_of_le hpq' le_rfl))

lemma tensorFil_zero {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N]
    {F : ℕ → Submodule k M} {G : ℕ → Submodule k N}
    (hF0 : F 0 = ⊥) : tensorFil F G 0 = ⊥ := by
  rw [eq_bot_iff]
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  have hp : p = 0 := by omega
  subst hp
  rw [hF0, tensorSub_bot_left]

lemma tensorFil_iSup_eq_top {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N]
    {F : ℕ → Submodule k M} {G : ℕ → Submodule k N}
    (hF : Monotone F) (hFtop : ⨆ n, F n = ⊤)
    (hG : Monotone G) (hGtop : ⨆ n, G n = ⊤) :
    ⨆ n, tensorFil F G n = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul u v =>
    have hu : u ∈ ⨆ p, F p := by rw [hFtop]; trivial
    have hv : v ∈ ⨆ q, G q := by rw [hGtop]; trivial
    obtain ⟨p, hp⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).mp hu
    obtain ⟨q, hq⟩ := (Submodule.mem_iSup_of_directed G hG.directed_le).mp hv
    exact Submodule.mem_iSup_of_mem (p + q) <|
      Submodule.mem_iSup_of_mem p <|
        Submodule.mem_iSup_of_mem q <|
          Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub hp hq)

lemma isAdmissibleFiltration_tensorFil {M N : Type u} [AddCommMonoid M] [Module k M]
    [AddCommMonoid N] [Module k N]
    {F : ℕ → Submodule k M} {G : ℕ → Submodule k N}
    (hF : IsAdmissibleFiltration F) (hG : IsAdmissibleFiltration G) :
    IsAdmissibleFiltration (tensorFil F G) :=
  ⟨tensorFil_mono hF.1, tensorFil_zero hF.2.1,
    tensorFil_iSup_eq_top hF.1 hF.2.2 hG.1 hG.2.2⟩

lemma map_tensorFil_le {M M' N N' : Type u}
    [AddCommMonoid M] [Module k M] [AddCommMonoid M'] [Module k M']
    [AddCommMonoid N] [Module k N] [AddCommMonoid N'] [Module k N']
    (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    {F : ℕ → Submodule k M} {F' : ℕ → Submodule k M'}
    {G : ℕ → Submodule k N} {G' : ℕ → Submodule k N'}
    (hf : ∀ n, (F n).map f ≤ F' n) (hg : ∀ n, (G n).map g ≤ G' n) (n : ℕ) :
    (tensorFil F G n).map (TensorProduct.map f g) ≤ tensorFil F' G' n := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  rw [← Submodule.map_le_iff_le_comap, map_tensorSub]
  exact le_trans (tensorSub_mono (hf p) (hg q))
    (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl)))

lemma assoc_tensorFil_le {M N P : Type u}
    [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    [AddCommMonoid P] [Module k P]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (H : ℕ → Submodule k P) (n : ℕ) :
    (tensorFil (tensorFil F G) H n).map (TensorProduct.assoc k M N P).toLinearMap ≤
      tensorFil F (tensorFil G H) n := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun pq => iSup_le fun r => iSup_le fun hpqr => ?_
  rw [tensorSub_le_iff]
  intro t ht z hz
  refine Submodule.iSup_induction (p := fun p => ⨆ (q : ℕ) (_ : p + q = pq), tensorSub (F p) (G q))
    (motive := fun t => (TensorProduct.assoc k M N P).toLinearMap (t ⊗ₜ[k] z) ∈
      tensorFil F (tensorFil G H) n) ht ?_ ?_ ?_
  · intro p t' ht'
    refine Submodule.iSup_induction (p := fun q => ⨆ (_ : p + q = pq), tensorSub (F p) (G q))
      (motive := fun t' => (TensorProduct.assoc k M N P).toLinearMap (t' ⊗ₜ[k] z) ∈
        tensorFil F (tensorFil G H) n) ht' ?_ ?_ ?_
    · intro q t'' ht''
      refine Submodule.iSup_induction (p := fun (_ : p + q = pq) => tensorSub (F p) (G q))
        (motive := fun t'' => (TensorProduct.assoc k M N P).toLinearMap (t'' ⊗ₜ[k] z) ∈
          tensorFil F (tensorFil G H) n) ht'' ?_ ?_ ?_
      · rintro hpq' _ ⟨u, rfl⟩
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, TensorProduct.add_tmul]
          exact Submodule.add_mem _ ha hb
        | tmul x y =>
          simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.coe_subtype,
            LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
          have hadd : p + (q + r) = n := by omega
          exact Submodule.mem_iSup_of_mem p <|
            Submodule.mem_iSup_of_mem (q + r) <|
              Submodule.mem_iSup_of_mem hadd <|
                tmul_mem_tensorSub x.2 <|
                  Submodule.mem_iSup_of_mem q <|
                    Submodule.mem_iSup_of_mem r <|
                      Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub y.2 hz)
      · simp
      · intro a b ha hb
        simp only [TensorProduct.add_tmul, map_add]
        exact Submodule.add_mem _ ha hb
    · simp
    · intro a b ha hb
      simp only [TensorProduct.add_tmul, map_add]
      exact Submodule.add_mem _ ha hb
  · simp
  · intro a b ha hb
    simp only [TensorProduct.add_tmul, map_add]
    exact Submodule.add_mem _ ha hb

lemma assoc_symm_tensorFil_le {M N P : Type u}
    [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    [AddCommMonoid P] [Module k P]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (H : ℕ → Submodule k P) (n : ℕ) :
    (tensorFil F (tensorFil G H) n).map (TensorProduct.assoc k M N P).symm.toLinearMap ≤
      tensorFil (tensorFil F G) H n := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun p => iSup_le fun qr => iSup_le fun hpqr => ?_
  rw [tensorSub_le_iff]
  intro x hx t ht
  refine Submodule.iSup_induction (p := fun q => ⨆ (r : ℕ) (_ : q + r = qr), tensorSub (G q) (H r))
    (motive := fun t => (TensorProduct.assoc k M N P).symm.toLinearMap (x ⊗ₜ[k] t) ∈
      tensorFil (tensorFil F G) H n) ht ?_ ?_ ?_
  · intro q t' ht'
    refine Submodule.iSup_induction (p := fun r => ⨆ (_ : q + r = qr), tensorSub (G q) (H r))
      (motive := fun t' => (TensorProduct.assoc k M N P).symm.toLinearMap (x ⊗ₜ[k] t') ∈
        tensorFil (tensorFil F G) H n) ht' ?_ ?_ ?_
    · intro r t'' ht''
      refine Submodule.iSup_induction (p := fun (_ : q + r = qr) => tensorSub (G q) (H r))
        (motive := fun t'' => (TensorProduct.assoc k M N P).symm.toLinearMap (x ⊗ₜ[k] t'') ∈
          tensorFil (tensorFil F G) H n) ht'' ?_ ?_ ?_
      · rintro hqr' _ ⟨u, rfl⟩
        induction u using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, TensorProduct.tmul_add]
          exact Submodule.add_mem _ ha hb
        | tmul y z =>
          simp only [TensorProduct.mapIncl, TensorProduct.map_tmul, Submodule.coe_subtype,
            LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul]
          have hadd : (p + q) + r = n := by omega
          exact Submodule.mem_iSup_of_mem (p + q) <|
            Submodule.mem_iSup_of_mem r <|
              Submodule.mem_iSup_of_mem hadd <|
                tmul_mem_tensorSub
                  (Submodule.mem_iSup_of_mem p <|
                    Submodule.mem_iSup_of_mem q <|
                      Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub hx y.2))
                  z.2
      · simp
      · intro a b ha hb
        simp only [TensorProduct.tmul_add, map_add]
        exact Submodule.add_mem _ ha hb
    · simp
    · intro a b ha hb
      simp only [TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ ha hb
  · simp
  · intro a b ha hb
    simp only [TensorProduct.tmul_add, map_add]
    exact Submodule.add_mem _ ha hb

lemma gr_lof_mk_eq_of_eq {M : Type u} [AddCommGroup M] [Module k M]
    (F : ℕ → Submodule k M) {m n : ℕ} (h : m = n) (x : F m) (y : F n) (hxy : x.1 = y.1) :
    DirectSum.lof k ℕ (GrPiece F) m (Submodule.Quotient.mk x) =
      DirectSum.lof k ℕ (GrPiece F) n (Submodule.Quotient.mk y) := by
  subst h
  exact congrArg (DirectSum.lof k ℕ (GrPiece F) m ∘ Submodule.Quotient.mk) (Subtype.ext hxy)

lemma tensorGrPieceMap_tmul {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (p q : ℕ)
    (x : F p) (y : G q) :
    tensorGrPieceMap F G p q (Submodule.Quotient.mk x ⊗ₜ[k] Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        ⟨x.1 ⊗ₜ[k] y.1,
          Submodule.mem_iSup_of_mem p <|
            Submodule.mem_iSup_of_mem q <|
              Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub x.2 y.2)⟩ :=
  rfl

lemma tensorGrToGrTensor_lof_tmul {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (p q : ℕ)
    (x : F p) (y : G q) :
    tensorGrToGrTensor F G
      (DirectSum.lof k ℕ (GrPiece F) p (Submodule.Quotient.mk x) ⊗ₜ[k]
        DirectSum.lof k ℕ (GrPiece G) q (Submodule.Quotient.mk y)) =
      DirectSum.lof k ℕ (GrPiece (tensorFil F G)) (p + q)
        (Submodule.Quotient.mk
          ⟨x.1 ⊗ₜ[k] y.1,
            Submodule.mem_iSup_of_mem p <|
              Submodule.mem_iSup_of_mem q <|
                Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub x.2 y.2)⟩) := by
  simp only [tensorGrToGrTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.directSum_lof_tmul_lof, DirectSum.toModule_lof, tensorGrPieceMap_tmul]

lemma ne_zero_tmul_ne_zero {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {x : M} {y : N} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[k] y ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hx
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero k hy
  intro h
  have h0 : (LinearMap.mul' k k ∘ₗ TensorProduct.map f g) (x ⊗ₜ[k] y) = 0 := by
    rw [h, map_zero]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply] at h0
  exact mul_ne_zero hf hg h0

lemma directSum_eq_sum_support {ι : Type*} [DecidableEq ι] {M : ι → Type u}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module k (M i)] [∀ i, DecidableEq (M i)]
    (z : ⨁ i, M i) :
    z = ∑ i ∈ z.support, DirectSum.lof k ι M i (z i) := by
  ext j
  change z j = (DirectSum.component k ι M j) (∑ i ∈ z.support, DirectSum.lof k ι M i (z i))
  rw [map_sum]
  by_cases hj : j ∈ z.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [DirectSum.component.of, hij]
    · intro h
      exact absurd hj h
  · have hzj : z j = 0 := by
      simpa [DFinsupp.mem_support_iff] using hj
    rw [hzj]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [DirectSum.component.of, hij]

end Basic

/-! ### Section 2: Filtration splitting, bijectivity of `tensorGrToGrTensor`, and `grMapOfFilMap` -/

section SplittingAndGr

variable {k : Type u} [Field k]

/-- For any k-vector space with an admissible filtration F, choose sections of each
graded piece quotient map and assemble them into a filtration-preserving linear
equivalence `Gr F ≃ₗ[k] V`. -/
lemma exists_fil_split {V : Type u} [AddCommGroup V] [Module k V]
    {F : ℕ → Submodule k V} (hF : IsAdmissibleFiltration F) :
    ∃ (σ : ∀ n : ℕ, GrPiece F n →ₗ[k] F n) (e : Gr F ≃ₗ[k] V),
      (∀ n g, Submodule.Quotient.mk (σ n g) = g) ∧
      (∀ n g, e (DirectSum.lof k ℕ (GrPiece F) n g) = (σ n g).1) ∧
      (∀ N (z : Gr F), e z ∈ F N ↔ ∀ m, N < m → z m = 0) ∧
      (∀ N (z : Gr F), e z ∈ prevFil F N ↔ ∀ m, N ≤ m → z m = 0) := by
  classical
  have hsec : ∀ n : ℕ, ∃ σ : GrPiece F n →ₗ[k] F n,
      ((prevFil F n).comap (F n).subtype).mkQ ∘ₗ σ = LinearMap.id := fun n =>
    LinearMap.exists_rightInverse_of_surjective _ (Submodule.range_mkQ _)
  choose σ hσ using hsec
  have hmk : ∀ n g, Submodule.Quotient.mk (σ n g) = g := fun n g =>
    LinearMap.congr_fun (hσ n) g
  let s : Gr F →ₗ[k] V := DirectSum.toModule k ℕ V fun n => (F n).subtype ∘ₗ σ n
  have hs_lof : ∀ n g, s (DirectSum.lof k ℕ (GrPiece F) n g) = (σ n g).1 := by
    intro n g
    simp [s]
  have hs_le : ∀ N (z : Gr F), (∀ m, N < m → z m = 0) → s z ∈ F N := by
    intro N z hz
    rw [directSum_eq_sum_support (k := k) z, map_sum]
    refine Submodule.sum_mem (F N) fun m hm => ?_
    have hmle : m ≤ N := by
      by_contra hlt
      exact (DFinsupp.mem_support_iff.mp hm) (hz m (Nat.lt_of_not_ge hlt))
    rw [hs_lof]
    exact hF.1 hmle (σ m (z m)).2
  have hs_inj : Function.Injective s := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hne
    have hsupp : z.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hne (DFinsupp.support_eq_empty.mp h)
    set N := z.support.max' hsupp with hN_def
    have hNmem : N ∈ z.support := Finset.max'_mem z.support hsupp
    have hzN : z N ≠ 0 := DFinsupp.mem_support_iff.mp hNmem
    have hNpos : 0 < N := by
      by_contra hN0
      have h0 : N = 0 := by omega
      have hsub : Subsingleton (F 0) := by
        rw [hF.2.1]; infer_instance
      have hq : Subsingleton (GrPiece F 0) := inferInstance
      rw [h0] at hzN
      exact hzN (Subsingleton.elim _ _)
    have hsum : z = DirectSum.lof k ℕ (GrPiece F) N (z N) +
        ∑ m ∈ z.support.erase N, DirectSum.lof k ℕ (GrPiece F) m (z m) := by
      conv_lhs => rw [directSum_eq_sum_support (k := k) z]
      exact (Finset.add_sum_erase _ _ hNmem).symm
    have hrest_mem :
        s (∑ m ∈ z.support.erase N, DirectSum.lof k ℕ (GrPiece F) m (z m)) ∈ prevFil F N := by
      cases hN : N with
      | zero => omega
      | succ N' =>
        rw [map_sum]
        refine Submodule.sum_mem (F N') fun m hm => ?_
        have hle' : m ≤ N' + 1 := by
          rw [← hN, hN_def]
          exact Finset.le_max' z.support m (Finset.mem_of_mem_erase hm)
        have hlt : m < N' + 1 := lt_of_le_of_ne hle' (Finset.ne_of_mem_erase hm)
        rw [hs_lof]
        exact hF.1 (Nat.lt_succ_iff.mp hlt) (σ m (z m)).2
    have hσN_mem : (σ N (z N)).1 ∈ prevFil F N := by
      have h0 : s (DirectSum.lof k ℕ (GrPiece F) N (z N)) +
          s (∑ m ∈ z.support.erase N, DirectSum.lof k ℕ (GrPiece F) m (z m)) = 0 := by
        rw [← map_add, ← hsum, hz]
      rw [hs_lof] at h0
      have heq : (σ N (z N)).1 =
          - s (∑ m ∈ z.support.erase N, DirectSum.lof k ℕ (GrPiece F) m (z m)) :=
        eq_neg_of_add_eq_zero_left h0
      rw [heq]
      exact Submodule.neg_mem _ hrest_mem
    have hq0 : Submodule.Quotient.mk (σ N (z N)) = (0 : GrPiece F N) :=
      (Submodule.Quotient.mk_eq_zero _).mpr hσN_mem
    rw [hmk N (z N)] at hq0
    exact hzN hq0
  have hs_mem_iff : ∀ N (x : V), x ∈ F N → ∃ z : Gr F, s z = x ∧ ∀ m, N < m → z m = 0 := by
    intro N
    induction N with
    | zero =>
      intro x hx
      rw [hF.2.1] at hx
      exact ⟨0, by simp [(Submodule.mem_bot k).mp hx], fun _ _ => rfl⟩
    | succ N ih =>
      intro x hx
      let g : GrPiece F (N + 1) := Submodule.Quotient.mk ⟨x, hx⟩
      let y : F (N + 1) := σ (N + 1) g
      have hdiff_q : Submodule.Quotient.mk (⟨x, hx⟩ - y : F (N + 1)) = (0 : GrPiece F (N + 1)) := by
        rw [Submodule.Quotient.mk_sub, hmk (N + 1) g, sub_self]
      have hdiff_mem : x - y.1 ∈ F N :=
        (Submodule.Quotient.mk_eq_zero ((prevFil F (N + 1)).comap (F (N + 1)).subtype)).mp hdiff_q
      obtain ⟨z', hz's, hz'deg⟩ := ih (x - y.1) hdiff_mem
      refine ⟨z' + DirectSum.lof k ℕ (GrPiece F) (N + 1) g, ?_, ?_⟩
      · rw [map_add, hz's, hs_lof]
        exact sub_add_cancel x y.1
      · intro m hm
        have hne : N + 1 ≠ m := by omega
        have hlt : N < m := by omega
        change (DirectSum.component k ℕ (GrPiece F) m)
          (z' + DirectSum.lof k ℕ (GrPiece F) (N + 1) g) = 0
        rw [map_add]
        have hz'0 : (DirectSum.component k ℕ (GrPiece F) m) z' = 0 := hz'deg m hlt
        rw [hz'0, zero_add]
        simp [DirectSum.component.of, hne]
  have hs_surj : Function.Surjective s := by
    intro x
    have hx : x ∈ ⨆ n, F n := by rw [hF.2.2]; trivial
    obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed F hF.1.directed_le).mp hx
    obtain ⟨z, hz, _⟩ := hs_mem_iff N x hN
    exact ⟨z, hz⟩
  let e : Gr F ≃ₗ[k] V := LinearEquiv.ofBijective s ⟨hs_inj, hs_surj⟩
  refine ⟨σ, e, hmk, hs_lof, ?_, ?_⟩
  · intro N z
    constructor
    · intro hz
      obtain ⟨z', hz's, hz'deg⟩ := hs_mem_iff N (e z) hz
      have hzz : z' = z := hs_inj hz's
      rwa [← hzz]
    · exact hs_le N z
  · intro N z
    cases N with
    | zero =>
      simp only [prevFil, Submodule.mem_bot, Nat.zero_le, true_implies]
      constructor
      · intro hz
        have h0 : z = 0 := e.injective (by simpa using hz)
        intro m; simp [h0]
      · intro hz
        have h0 : z = 0 := by ext m; exact hz m
        rw [h0, map_zero]
    | succ N' =>
      change e z ∈ F N' ↔ ∀ m, N' + 1 ≤ m → z m = 0
      constructor
      · intro hz m hm
        obtain ⟨z', hz's, hz'deg⟩ := hs_mem_iff N' (e z) hz
        have hzz : z' = z := hs_inj hz's
        rw [← hzz]
        exact hz'deg m (by omega)
      · intro hz
        exact hs_le N' z (fun m hm => hz m (by omega))

set_option maxHeartbeats 800000 in
/-- Over a field k, for admissible filtrations F and G, the canonical map
`tensorGrToGrTensor F G : Gr F ⊗[k] Gr G →ₗ[k] Gr (tensorFil F G)` is bijective and
identifies the degree-n slice of `Gr F ⊗ Gr G` with `Gr_n(M ⊗ N, F ⊗ G)`. -/
lemma tensorGrToGrTensor_bijective_and_deg {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {F : ℕ → Submodule k M} {G : ℕ → Submodule k N}
    (hF : IsAdmissibleFiltration F) (hG : IsAdmissibleFiltration G) :
    Function.Bijective (tensorGrToGrTensor F G) ∧
    ∀ n : ℕ,
      (⨆ (p : ℕ) (q : ℕ) (_ : p + q = n),
        tensorSub (degSub (GrPiece F) p) (degSub (GrPiece G) q)).map (tensorGrToGrTensor F G) =
        degSub (GrPiece (tensorFil F G)) n := by
  classical
  obtain ⟨σF, eF, hmkF, heFlof, heFmem, _⟩ := exists_fil_split hF
  obtain ⟨σG, eG, hmkG, heGlof, heGmem, _⟩ := exists_fil_split hG
  let E : (⨁ pq : ℕ × ℕ, GrPiece F pq.1 ⊗[k] GrPiece G pq.2) ≃ₗ[k] M ⊗[k] N :=
    (TensorProduct.directSum k k (GrPiece F) (GrPiece G)).symm.trans (TensorProduct.congr eF eG)
  have hE_lof : ∀ (p q : ℕ) (a : GrPiece F p) (b : GrPiece G q),
      E (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2) (p, q) (a ⊗ₜ[k] b)) =
        (σF p a).1 ⊗ₜ[k] (σG q b).1 := by
    intro p q a b
    simp [E, heFlof, heGlof]
  have hE_le_fil : ∀ (n : ℕ) (u : ⨁ pq : ℕ × ℕ, GrPiece F pq.1 ⊗[k] GrPiece G pq.2),
      (∀ pq : ℕ × ℕ, n < pq.1 + pq.2 → u pq = 0) → E u ∈ tensorFil F G n := by
    intro n u hu
    rw [directSum_eq_sum_support (k := k) u, map_sum]
    refine Submodule.sum_mem (tensorFil F G n) fun pq hpq => ?_
    have hle : pq.1 + pq.2 ≤ n := by
      by_contra hlt
      exact (DFinsupp.mem_support_iff.mp hpq) (hu pq (Nat.lt_of_not_ge hlt))
    refine tensorFil_mono hF.1 hle ?_
    refine Submodule.mem_iSup_of_mem pq.1 <|
      Submodule.mem_iSup_of_mem pq.2 <|
        Submodule.mem_iSup_of_mem rfl ?_
    induction u pq using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
    | tmul a b =>
      rw [hE_lof]
      exact tmul_mem_tensorSub (σF pq.1 a).2 (σG pq.2 b).2
  have hfil_le_E : ∀ (n : ℕ) (t : M ⊗[k] N), t ∈ tensorFil F G n →
      ∀ pq : ℕ × ℕ, n < pq.1 + pq.2 → E.symm t pq = 0 := by
    intro n t ht
    have hsub : tensorFil F G n ≤
        (⨆ (pq : ℕ × ℕ) (_ : pq.1 + pq.2 ≤ n),
          LinearMap.range
            (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2) pq)).map
          E.toLinearMap := by
      refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
      rw [tensorSub_le_iff]
      intro x hx y hy
      have hx' : ∀ m, p < m → (eF.symm x) m = 0 := (heFmem p (eF.symm x)).mp (by simpa using hx)
      have hy' : ∀ m, q < m → (eG.symm y) m = 0 := (heGmem q (eG.symm y)).mp (by simpa using hy)
      have hxy : x ⊗ₜ[k] y = E (TensorProduct.directSum k k (GrPiece F) (GrPiece G)
          (eF.symm x ⊗ₜ[k] eG.symm y)) := by
        simp [E]
      rw [hxy]
      refine Submodule.mem_map_of_mem ?_
      rw [directSum_eq_sum_support (k := k) (eF.symm x), directSum_eq_sum_support (k := k) (eG.symm y)]
      rw [TensorProduct.sum_tmul, map_sum]
      refine Submodule.sum_mem _ fun p' hp' => ?_
      rw [TensorProduct.tmul_sum, map_sum]
      refine Submodule.sum_mem _ fun q' hq' => ?_
      rw [TensorProduct.directSum_lof_tmul_lof]
      have hp'le : p' ≤ p := by
        by_contra hlt
        exact (DFinsupp.mem_support_iff.mp hp') (hx' p' (Nat.lt_of_not_ge hlt))
      have hq'le : q' ≤ q := by
        by_contra hlt
        exact (DFinsupp.mem_support_iff.mp hq') (hy' q' (Nat.lt_of_not_ge hlt))
      have hsum_le : p' + q' ≤ n := by omega
      exact Submodule.mem_iSup_of_mem (p', q') <|
        Submodule.mem_iSup_of_mem hsum_le ⟨_, rfl⟩
    obtain ⟨u, hu, hEu⟩ := hsub ht
    have hequ : E.symm t = u := by
      rw [← hEu]
      exact E.symm_apply_apply u
    rw [hequ]
    intro pq hpq
    refine Submodule.iSup_induction
      (p := fun pq' : ℕ × ℕ => ⨆ (_ : pq'.1 + pq'.2 ≤ n),
        LinearMap.range
          (DirectSum.lof k (ℕ × ℕ) (fun r => GrPiece F r.1 ⊗[k] GrPiece G r.2) pq'))
      (motive := fun u => u pq = 0) hu ?_ ?_ ?_
    · intro pq' u' hu'
      refine Submodule.iSup_induction
        (p := fun (_ : pq'.1 + pq'.2 ≤ n) =>
          LinearMap.range
            (DirectSum.lof k (ℕ × ℕ) (fun r => GrPiece F r.1 ⊗[k] GrPiece G r.2) pq'))
        (motive := fun u' => u' pq = 0) hu' ?_ ?_ ?_
      · rintro hle _ ⟨v, rfl⟩
        have hne : pq' ≠ pq := fun h => by subst h; omega
        change (DirectSum.component k (ℕ × ℕ) (fun r => GrPiece F r.1 ⊗[k] GrPiece G r.2) pq)
          (DirectSum.lof k (ℕ × ℕ) (fun r => GrPiece F r.1 ⊗[k] GrPiece G r.2) pq' v) = 0
        simp [DirectSum.component.of, hne]
      · simp
      · intro a b ha hb; simp [ha, hb]
    · simp
    · intro a b ha hb; simp [ha, hb]
  have hprev_iff : ∀ (n : ℕ) (t : M ⊗[k] N), t ∈ prevFil (tensorFil F G) n ↔
      ∀ pq : ℕ × ℕ, n ≤ pq.1 + pq.2 → E.symm t pq = 0 := by
    intro n t
    cases n with
    | zero =>
      simp only [prevFil, Submodule.mem_bot, Nat.zero_le, true_implies]
      constructor
      · intro ht pq; rw [ht, map_zero]; rfl
      · intro ht
        have h0 : E.symm t = 0 := by ext pq; exact ht pq
        exact E.symm.injective (by simpa using h0)
    | succ n' =>
      change t ∈ tensorFil F G n' ↔ ∀ pq : ℕ × ℕ, n' + 1 ≤ pq.1 + pq.2 → E.symm t pq = 0
      constructor
      · intro ht pq hpq
        exact hfil_le_E n' t ht pq (by omega)
      · intro ht
        have hmem := hE_le_fil n' (E.symm t) (fun pq hpq => ht pq (by omega))
        simpa using hmem
  let sliceMap (n : ℕ) : tensorFil F G n →ₗ[k] Gr F ⊗[k] Gr G :=
    ∑ p ∈ Finset.range (n + 1),
      TensorProduct.map
        (DirectSum.lof k ℕ (GrPiece F) p)
        (DirectSum.lof k ℕ (GrPiece G) (n - p)) ∘ₗ
      DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2) (p, n - p) ∘ₗ
      E.symm.toLinearMap ∘ₗ (tensorFil F G n).subtype
  have hslice_ker (n : ℕ) :
      ∀ t ∈ (prevFil (tensorFil F G) n).comap (tensorFil F G n).subtype,
        sliceMap n t = 0 := by
    intro t ht
    have h0 := (hprev_iff n t.1).mp ht
    dsimp only [sliceMap]
    simp only [LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
    have hle : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hzero : E.symm t.1 (p, n - p) = 0 := h0 (p, n - p) (by omega)
    change TensorProduct.map _ _ (E.symm t.1 (p, n - p)) = 0
    rw [hzero, map_zero]
  let invPiece (n : ℕ) : GrPiece (tensorFil F G) n →ₗ[k] Gr F ⊗[k] Gr G :=
    { toFun := fun q => Quotient.liftOn' q (fun t => sliceMap n t) (by
        intro a b hab
        have hsub : a - b ∈ (prevFil (tensorFil F G) n).comap (tensorFil F G n).subtype :=
          (Submodule.quotientRel_def _).mp hab
        have h0 := hslice_ker n (a - b) hsub
        have hab' : a = b + (a - b) := by abel
        rw [hab', (sliceMap n).map_add, h0, add_zero])
      map_add' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact (sliceMap n).map_add a b
      map_smul' := fun r x => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact (sliceMap n).map_smul r a }
  have hinvPiece (n : ℕ) (t : tensorFil F G n) :
      invPiece n (Submodule.Quotient.mk t) = sliceMap n t := rfl
  let inv : Gr (tensorFil F G) →ₗ[k] Gr F ⊗[k] Gr G :=
    DirectSum.toModule k ℕ (Gr F ⊗[k] Gr G) invPiece
  have hleft : inv ∘ₗ tensorGrToGrTensor F G = LinearMap.id := by
    apply TensorProduct.ext'
    intro a b
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢
      rw [ha₁, ha₂]
    | of p a =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [TensorProduct.tmul_add, map_add] at hb₁ hb₂ ⊢
        rw [hb₁, hb₂]
      | of q b =>
        rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
        have ha : a = Submodule.Quotient.mk (σF p a) := (hmkF p a).symm
        have hb : b = Submodule.Quotient.mk (σG q b) := (hmkG q b).symm
        rw [ha, hb]
        simp only [LinearMap.comp_apply, LinearMap.id_apply, tensorGrToGrTensor_lof_tmul,
          inv, DirectSum.toModule_lof, hinvPiece, sliceMap,
          LinearMap.coe_sum, Finset.sum_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
        have hEeq : E.symm ((σF p a).1 ⊗ₜ[k] (σG q b).1) =
            DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2) (p, q)
              (a ⊗ₜ[k] b) := by
          rw [← hE_lof p q a b, LinearEquiv.symm_apply_apply]
        rw [hEeq]
        rw [Finset.sum_eq_single p]
        · have hsub : p + q - p = q := Nat.add_sub_cancel_left p q
          have hpair : (p, q) = (p, p + q - p) := Prod.ext rfl hsub.symm
          rw [DirectSum.component.of, dif_pos hpair]
          revert hpair
          rw [hsub]
          intro hpair
          simp only [TensorProduct.map_tmul]
          rw [← ha, ← hb]
        · intro p' hp' hne
          have hpair : (p, q) ≠ (p', p + q - p') := fun h => hne (congrArg Prod.fst h).symm
          simp [DirectSum.component.of, hpair]
        · intro hp
          exact absurd (Finset.mem_range.mpr (by omega)) hp
  have hright : tensorGrToGrTensor F G ∘ₗ inv = LinearMap.id := by
    apply DirectSum.linearMap_ext
    intro n
    refine LinearMap.ext fun g => ?_
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, DirectSum.toModule_lof,
      hinvPiece, sliceMap, LinearMap.coe_sum, Finset.sum_apply,
      Submodule.coe_subtype, LinearEquiv.coe_coe, map_sum]
    have hterm : ∀ (p : ℕ) (hp : p ∈ Finset.range (n + 1)),
        tensorGrToGrTensor F G
          (TensorProduct.map (DirectSum.lof k ℕ (GrPiece F) p)
            (DirectSum.lof k ℕ (GrPiece G) (n - p))
            (DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
              (p, n - p) (E.symm t.1))) =
        DirectSum.lof k ℕ (GrPiece (tensorFil F G)) n
          (Submodule.Quotient.mk
            ⟨E (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
              (p, n - p)
              (DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
                (p, n - p) (E.symm t.1))),
              hE_le_fil n _ (by
                intro pq hpq
                have hne : (p, n - p) ≠ pq := by
                  intro h; subst h
                  have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
                  omega
                change (DirectSum.component k (ℕ × ℕ) _ pq)
                  (DirectSum.lof k (ℕ × ℕ) _ (p, n - p) _) = 0
                simp [DirectSum.component.of, hne])⟩) := by
      intro p hp
      have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hadd : p + (n - p) = n := by omega
      generalize DirectSum.component k (ℕ × ℕ)
        (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2) (p, n - p) (E.symm t.1) = v
      induction v using TensorProduct.induction_on with
      | zero =>
        simp only [LinearMap.map_zero, LinearEquiv.map_zero]
        have h0 : (⟨0, hE_le_fil n 0 (by intro pq _; simp)⟩ : tensorFil F G n) = 0 := rfl
        erw [h0, Submodule.Quotient.mk_zero, LinearMap.map_zero]
      | add a b ha hb =>
        rw [LinearMap.map_add, LinearMap.map_add, ha, hb, ← LinearMap.map_add,
          ← Submodule.Quotient.mk_add]
        refine gr_lof_mk_eq_of_eq (tensorFil F G) rfl _ _ ?_
        change E (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
            (p, n - p) a) +
          E (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
            (p, n - p) b) =
          E (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
            (p, n - p) (a + b))
        rw [LinearMap.map_add, LinearEquiv.map_add]
      | tmul a b =>
        have ha : a = Submodule.Quotient.mk (σF p a) := (hmkF p a).symm
        have hb : b = Submodule.Quotient.mk (σG (n - p) b) := (hmkG (n - p) b).symm
        rw [TensorProduct.map_tmul]
        conv_lhs => rw [ha, hb]
        rw [tensorGrToGrTensor_lof_tmul]
        exact gr_lof_mk_eq_of_eq (tensorFil F G) hadd _ _ (hE_lof p (n - p) a b).symm
    let g : {p // p ∈ Finset.range (n + 1)} → tensorFil F G n := fun p =>
      ⟨E (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
          (p.1, n - p.1)
          (DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
            (p.1, n - p.1) (E.symm t.1))),
        hE_le_fil n _ (by
          intro pq hpq
          have hne : (p.1, n - p.1) ≠ pq := by
            intro h; subst h
            have hp' : p.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp p.2)
            omega
          change (DirectSum.component k (ℕ × ℕ) _ pq)
            (DirectSum.lof k (ℕ × ℕ) _ (p.1, n - p.1) _) = 0
          simp [DirectSum.component.of, hne])⟩
    have hsum : ∑ p ∈ Finset.range (n + 1),
        tensorGrToGrTensor F G
          (TensorProduct.map (DirectSum.lof k ℕ (GrPiece F) p)
            (DirectSum.lof k ℕ (GrPiece G) (n - p))
            (DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
              (p, n - p) (E.symm t.1))) =
        ∑ p ∈ (Finset.range (n + 1)).attach,
          DirectSum.lof k ℕ (GrPiece (tensorFil F G)) n (Submodule.Quotient.mk (g p)) := by
      rw [← Finset.sum_attach (Finset.range (n + 1))]
      exact Finset.sum_congr rfl fun p _ => hterm p.1 p.2
    rw [hsum, ← map_sum]
    congr 1
    have hmk : (∑ p ∈ (Finset.range (n + 1)).attach,
        (Submodule.Quotient.mk (g p) : GrPiece (tensorFil F G) n)) =
        Submodule.Quotient.mk (∑ p ∈ (Finset.range (n + 1)).attach, g p) :=
      (map_sum ((prevFil (tensorFil F G) n).comap (tensorFil F G n).subtype).mkQ g _).symm
    rw [hmk, Submodule.Quotient.eq]
    have hsum_val :
        ((∑ p ∈ (Finset.range (n + 1)).attach, g p) - t).1 =
        (∑ p ∈ Finset.range (n + 1),
          E (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
            (p, n - p) (E.symm t.1 (p, n - p)))) + (-1 : k) • t.1 := by
      rw [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, sub_eq_add_neg, ← neg_one_smul k]
      congr 1
      rw [← Finset.sum_attach (Finset.range (n + 1))]
      rfl
    change ((∑ p ∈ (Finset.range (n + 1)).attach, g p) - t).1 ∈ prevFil (tensorFil F G) n
    rw [hsum_val, ← map_sum, hprev_iff]
    intro pq hpq
    rw [LinearEquiv.map_add, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply,
      DirectSum.add_apply, DirectSum.smul_apply]
    have hsum_apply :
        (∑ p ∈ Finset.range (n + 1),
          (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
            (p, n - p) (E.symm t.1 (p, n - p)))) pq =
        ∑ p ∈ Finset.range (n + 1),
          (DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2) pq)
            (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
              (p, n - p) (E.symm t.1 (p, n - p))) := by
      change (DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2) pq)
        (∑ p ∈ Finset.range (n + 1),
          (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
            (p, n - p) (E.symm t.1 (p, n - p)))) = _
      exact map_sum _ _ _
    rw [hsum_apply]
    by_cases hgt : n < pq.1 + pq.2
    · have h0 : E.symm t.1 pq = 0 := hfil_le_E n t.1 t.2 pq hgt
      rw [h0, smul_zero, add_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hne : (p, n - p) ≠ pq := by intro h; subst h; omega
      simp [DirectSum.component.of, hne]
    · have heq : pq.1 + pq.2 = n := by omega
      have hmem : pq.1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single pq.1]
      · have hsub : n - pq.1 = pq.2 := by omega
        have hpair : (pq.1, n - pq.1) = pq := Prod.ext rfl hsub
        have hcomp :
            (DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2) pq)
              (DirectSum.lof k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
                pq (E.symm t.1 pq)) = E.symm t.1 pq := by
          simp
        rw [hpair, hcomp]
        have h1 : E.symm t.1 pq + (-1 : k) • E.symm t.1 pq = (1 + (-1 : k)) • E.symm t.1 pq := by
          rw [add_smul, one_smul]
        rw [h1, add_neg_cancel, zero_smul]
      · intro p _ hne
        have hpair : (p, n - p) ≠ pq := fun h => hne (congrArg Prod.fst h)
        simp [DirectSum.component.of, hpair]
      · intro h; exact absurd hmem h
  have hbij : Function.Bijective (tensorGrToGrTensor F G) :=
    ⟨fun x y hxy => by
      have hx := LinearMap.congr_fun hleft x
      have hy := LinearMap.congr_fun hleft y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
      rw [← hx, ← hy, hxy],
     fun y => ⟨inv y, by
      have hy := LinearMap.congr_fun hright y
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using hy⟩⟩
  refine ⟨hbij, fun n => le_antisymm ?_ ?_⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    rw [tensorSub_le_iff]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change tensorGrToGrTensor F G _ ∈ degSub (GrPiece (tensorFil F G)) n
    rw [tensorGrToGrTensor_lof_tmul]
    rw [gr_lof_mk_eq_of_eq (tensorFil F G) hpq _
      ⟨x.1 ⊗ₜ[k] y.1, Submodule.mem_iSup_of_mem p <| Submodule.mem_iSup_of_mem q <|
        Submodule.mem_iSup_of_mem hpq (tmul_mem_tensorSub x.2 y.2)⟩ rfl]
    exact ⟨_, rfl⟩
  · rintro _ ⟨g, rfl⟩
    refine ⟨inv (DirectSum.lof k ℕ (GrPiece (tensorFil F G)) n g), ?_,
      LinearMap.congr_fun hright _⟩
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    simp only [inv, DirectSum.toModule_lof, hinvPiece, sliceMap,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearEquiv.coe_coe]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hle : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hadd : p + (n - p) = n := by omega
    refine Submodule.mem_iSup_of_mem p <|
      Submodule.mem_iSup_of_mem (n - p) <|
        Submodule.mem_iSup_of_mem hadd ?_
    generalize DirectSum.component k (ℕ × ℕ) (fun pq => GrPiece F pq.1 ⊗[k] GrPiece G pq.2)
      (p, n - p) (E.symm t.1) = v
    induction v using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero, Submodule.zero_mem]
    | add a b ha hb => rw [LinearMap.map_add]; exact Submodule.add_mem _ ha hb
    | tmul a b =>
      rw [TensorProduct.map_tmul]
      exact tmul_mem_tensorSub ⟨a, rfl⟩ ⟨b, rfl⟩

lemma tensorGrToGrTensor_bijective {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    {F : ℕ → Submodule k M} {G : ℕ → Submodule k N}
    (hF : IsAdmissibleFiltration F) (hG : IsAdmissibleFiltration G) :
    Function.Bijective (tensorGrToGrTensor F G) :=
  (tensorGrToGrTensor_bijective_and_deg hF hG).1

/-- Degree-n inclusion into `Gr (tensorFil F G)` with harmonized `AddCommGroup` instances. -/
noncomputable def grTensorLof {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (n : ℕ) :
    GrPiece (tensorFil F G) n →ₗ[k] Gr (tensorFil F G) :=
  DirectSum.lof k ℕ (GrPiece (tensorFil F G)) n

/-- Induced degree-n map `Gr_n(M, F) →ₗ[k] Gr_n(N, G)` from a filtered linear map `f`. -/
noncomputable def grPieceMapOfFilMap {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (F : ℕ → Submodule k M) (G : ℕ → Submodule k N)
    (hf : ∀ n, (F n).map f ≤ G n) (n : ℕ) :
    GrPiece F n →ₗ[k] GrPiece G n :=
  Submodule.liftQ ((prevFil F n).comap (F n).subtype)
    (((prevFil G n).comap (G n).subtype).mkQ ∘ₗ
      (f ∘ₗ (F n).subtype).codRestrict (G n) (fun x => hf n (Submodule.mem_map_of_mem x.2)))
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      cases n with
      | zero =>
        have hx0 : x.1 = 0 := (Submodule.mem_bot k).mp hx
        rw [hx0, map_zero]
        exact Submodule.zero_mem _
      | succ n' =>
        exact hf n' (Submodule.mem_map_of_mem hx))

/-- Induced graded linear map `Gr(M, F) →ₗ[k] Gr(N, G)` from a filtered linear map `f`. -/
noncomputable def grMapOfFilMap {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (F : ℕ → Submodule k M) (G : ℕ → Submodule k N)
    (hf : ∀ n, (F n).map f ≤ G n) :
    Gr F →ₗ[k] Gr G :=
  DirectSum.lmap (grPieceMapOfFilMap f F G hf)

lemma grMapOfFilMap_lof_mk {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (F : ℕ → Submodule k M) (G : ℕ → Submodule k N)
    (hf : ∀ n, (F n).map f ≤ G n) (n : ℕ) (x : F n) :
    grMapOfFilMap f F G hf (DirectSum.lof k ℕ (GrPiece F) n (Submodule.Quotient.mk x)) =
      DirectSum.lof k ℕ (GrPiece G) n
        (Submodule.Quotient.mk ⟨f x.1, hf n (Submodule.mem_map_of_mem x.2)⟩) := by
  simp only [grMapOfFilMap, DirectSum.lmap_lof, grPieceMapOfFilMap, Submodule.liftQ_apply,
    LinearMap.comp_apply, Submodule.mkQ_apply]
  rfl

lemma grMapOfFilMap_id {M : Type u} [AddCommGroup M] [Module k M]
    (F : ℕ → Submodule k M) (hf : ∀ n, (F n).map LinearMap.id ≤ F n) :
    grMapOfFilMap LinearMap.id F F hf = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  refine LinearMap.ext fun g => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  simp [grMapOfFilMap_lof_mk]

lemma grMapOfFilMap_zero {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N)
    (hf : ∀ n, (F n).map (0 : M →ₗ[k] N) ≤ G n) :
    grMapOfFilMap (0 : M →ₗ[k] N) F G hf = 0 := by
  apply DirectSum.linearMap_ext
  intro n
  refine LinearMap.ext fun g => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  simp only [LinearMap.comp_apply, grMapOfFilMap_lof_mk, LinearMap.zero_apply]
  have h0 : (⟨0, hf n (Submodule.mem_map_of_mem x.2)⟩ : G n) = 0 := Subtype.ext rfl
  rw [h0, Submodule.Quotient.mk_zero, map_zero]

lemma grMapOfFilMap_add {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f g : M →ₗ[k] N) (F : ℕ → Submodule k M) (G : ℕ → Submodule k N)
    (hf : ∀ n, (F n).map f ≤ G n) (hg : ∀ n, (F n).map g ≤ G n)
    (hfg : ∀ n, (F n).map (f + g) ≤ G n) :
    grMapOfFilMap (f + g) F G hfg = grMapOfFilMap f F G hf + grMapOfFilMap g F G hg := by
  apply DirectSum.linearMap_ext
  intro n
  refine LinearMap.ext fun u => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  simp only [LinearMap.comp_apply, LinearMap.add_apply, grMapOfFilMap_lof_mk, ← map_add,
    ← Submodule.Quotient.mk_add]
  rfl

lemma grMapOfFilMap_comp {M N P : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P]
    (f : M →ₗ[k] N) (g : N →ₗ[k] P)
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (H : ℕ → Submodule k P)
    (hf : ∀ n, (F n).map f ≤ G n) (hg : ∀ n, (G n).map g ≤ H n)
    (hfg : ∀ n, (F n).map (g ∘ₗ f) ≤ H n) :
    grMapOfFilMap (g ∘ₗ f) F H hfg = grMapOfFilMap g G H hg ∘ₗ grMapOfFilMap f F G hf := by
  apply DirectSum.linearMap_ext
  intro n
  refine LinearMap.ext fun u => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  simp [grMapOfFilMap_lof_mk]

lemma grMapOfFilMap_degSub {M N : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (f : M →ₗ[k] N) (F : ℕ → Submodule k M) (G : ℕ → Submodule k N)
    (hf : ∀ n, (F n).map f ≤ G n) (n : ℕ) :
    (degSub (GrPiece F) n).map (grMapOfFilMap f F G hf) ≤ degSub (GrPiece G) n := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨grPieceMapOfFilMap f F G hf n a, by simp [grMapOfFilMap]⟩

lemma tensorGrToGrTensor_natural {M M' N N' : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']
    [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
    (f : M →ₗ[k] M') (g : N →ₗ[k] N')
    (F : ℕ → Submodule k M) (F' : ℕ → Submodule k M')
    (G : ℕ → Submodule k N) (G' : ℕ → Submodule k N')
    (hf : ∀ n, (F n).map f ≤ F' n) (hg : ∀ n, (G n).map g ≤ G' n) :
    tensorGrToGrTensor F' G' ∘ₗ
        TensorProduct.map (grMapOfFilMap f F F' hf) (grMapOfFilMap g G G' hg) =
      grMapOfFilMap (TensorProduct.map f g) (tensorFil F G) (tensorFil F' G')
        (map_tensorFil_le f g hf hg) ∘ₗ tensorGrToGrTensor F G := by
  apply TensorProduct.ext'
  intro a b
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    simp only [TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢
    rw [ha₁, ha₂]
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ =>
      simp only [TensorProduct.tmul_add, map_add] at hb₁ hb₂ ⊢
      rw [hb₁, hb₂]
    | of q b =>
      rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, grMapOfFilMap_lof_mk,
        tensorGrToGrTensor_lof_tmul]

lemma tensorGrToGrTensor_assoc {M N P : Type u}
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    [AddCommGroup P] [Module k P]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (H : ℕ → Submodule k P) :
    grMapOfFilMap (TensorProduct.assoc k M N P).toLinearMap
        (tensorFil (tensorFil F G) H) (tensorFil F (tensorFil G H))
        (assoc_tensorFil_le F G H) ∘ₗ
      tensorGrToGrTensor (tensorFil F G) H ∘ₗ
      (tensorGrToGrTensor F G).rTensor (Gr H) =
    tensorGrToGrTensor F (tensorFil G H) ∘ₗ
      (tensorGrToGrTensor G H).lTensor (Gr F) ∘ₗ
      (TensorProduct.assoc k (Gr F) (Gr G) (Gr H)).toLinearMap := by
  apply TensorProduct.ext'
  intro ab c
  induction ab using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
    rw [hu, hv]
  | tmul a b =>
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢
      rw [ha₁, ha₂]
    | of p a =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add] at hb₁ hb₂ ⊢
        rw [hb₁, hb₂]
      | of q b =>
        induction c using DirectSum.induction_on with
        | zero => simp
        | add c₁ c₂ hc₁ hc₂ =>
          simp only [TensorProduct.tmul_add, map_add] at hc₁ hc₂ ⊢
          rw [hc₁, hc₂]
        | of r c =>
          rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
          simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
            LinearEquiv.coe_coe, TensorProduct.assoc_tmul, tensorGrToGrTensor_lof_tmul,
            grMapOfFilMap_lof_mk]
          exact gr_lof_mk_eq_of_eq (tensorFil F (tensorFil G H)) (Nat.add_assoc p q r) _ _ rfl

lemma tensorGrToGrTensor_assoc_symm_apply {A B C : Type u}
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    (FA : ℕ → Submodule k A) (FB : ℕ → Submodule k B) (FC : ℕ → Submodule k C)
    (a : Gr FA) (bc : Gr FB ⊗[k] Gr FC) :
    grMapOfFilMap (TensorProduct.assoc k A B C).symm.toLinearMap
        (tensorFil FA (tensorFil FB FC)) (tensorFil (tensorFil FA FB) FC)
        (assoc_symm_tensorFil_le FA FB FC)
      (tensorGrToGrTensor FA (tensorFil FB FC) (a ⊗ₜ[k] tensorGrToGrTensor FB FC bc)) =
    tensorGrToGrTensor (tensorFil FA FB) FC
      ((tensorGrToGrTensor FA FB).rTensor (Gr FC)
        ((TensorProduct.assoc k (Gr FA) (Gr FB) (Gr FC)).symm (a ⊗ₜ[k] bc))) := by
  induction bc using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
  | add u v hu hv =>
    simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, hu, hv]
  | tmul b c =>
    induction a using DirectSum.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero, LinearEquiv.map_zero]
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [TensorProduct.add_tmul, LinearMap.map_add, LinearEquiv.map_add, ha₁, ha₂]
    | of p a =>
      induction b using DirectSum.induction_on with
      | zero =>
        simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, LinearMap.map_zero,
          LinearEquiv.map_zero]
      | add b₁ b₂ hb₁ hb₂ =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, LinearMap.map_add,
          LinearEquiv.map_add, hb₁, hb₂]
      | of q b =>
        induction c using DirectSum.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
        | add c₁ c₂ hc₁ hc₂ =>
          simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, hc₁, hc₂]
        | of r c =>
          rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
          simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
            tensorGrToGrTensor_lof_tmul, grMapOfFilMap_lof_mk, LinearEquiv.coe_coe]
          exact gr_lof_mk_eq_of_eq (tensorFil (tensorFil FA FB) FC) (Nat.add_assoc p q r).symm _ _ rfl

end SplittingAndGr

/-! ### Section 3: Associated graded comultiplication `grComul` -/

section GrComul

variable {k : Type u} [Field k]

/-- The unique associated graded comultiplication on `Gr F` induced by `(C, Δ, F)`. -/
noncomputable def grComul {C : Type u} [AddCommGroup C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (F : ℕ → Submodule k C)
    (hF : IsAdmissibleFiltration F) (hΔ : IsCoalgebraFiltration Δ F) :
    Gr F →ₗ[k] Gr F ⊗[k] Gr F :=
  (LinearEquiv.ofBijective (tensorGrToGrTensor F F)
      (tensorGrToGrTensor_bijective hF hF)).symm.toLinearMap ∘ₗ
    grMapOfFilMap Δ F (tensorFil F F) hΔ

lemma tensorGrToGrTensor_comp_grComul {C : Type u} [AddCommGroup C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (F : ℕ → Submodule k C)
    (hF : IsAdmissibleFiltration F) (hΔ : IsCoalgebraFiltration Δ F) :
    tensorGrToGrTensor F F ∘ₗ grComul Δ F hF hΔ = grMapOfFilMap Δ F (tensorFil F F) hΔ := by
  ext z
  simp [grComul]

lemma isAssociatedGradedComul_iff {C : Type u} [AddCommGroup C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (F : ℕ → Submodule k C)
    (hΔ : IsCoalgebraFiltration Δ F) (ΔGr : Gr F →ₗ[k] Gr F ⊗[k] Gr F) :
    IsAssociatedGradedComul Δ F ΔGr ↔
      tensorGrToGrTensor F F ∘ₗ ΔGr = grMapOfFilMap Δ F (tensorFil F F) hΔ := by
  constructor
  · intro h
    apply DirectSum.linearMap_ext
    intro n
    refine LinearMap.ext fun g => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    obtain ⟨hx, hxeq⟩ := h n x
    simp only [LinearMap.comp_apply]
    rw [grMapOfFilMap_lof_mk Δ F (tensorFil F F) hΔ n x]
    exact hxeq
  · intro h n x
    refine ⟨hΔ n (Submodule.mem_map_of_mem x.2), ?_⟩
    have h1 := LinearMap.congr_fun h (DirectSum.lof k ℕ (GrPiece F) n (Submodule.Quotient.mk x))
    simp only [LinearMap.comp_apply] at h1
    rw [grMapOfFilMap_lof_mk Δ F (tensorFil F F) hΔ n x] at h1
    exact h1

lemma isAssociatedGradedComul_grComul {C : Type u} [AddCommGroup C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (F : ℕ → Submodule k C)
    (hF : IsAdmissibleFiltration F) (hΔ : IsCoalgebraFiltration Δ F) :
    IsAssociatedGradedComul Δ F (grComul Δ F hF hΔ) :=
  (isAssociatedGradedComul_iff Δ F hΔ _).mpr (tensorGrToGrTensor_comp_grComul Δ F hF hΔ)

lemma isAssociatedGradedComul_unique {C : Type u} [AddCommGroup C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (F : ℕ → Submodule k C)
    (hF : IsAdmissibleFiltration F) (hΔ : IsCoalgebraFiltration Δ F)
    {Δ' : Gr F →ₗ[k] Gr F ⊗[k] Gr F} (h' : IsAssociatedGradedComul Δ F Δ') :
    Δ' = grComul Δ F hF hΔ := by
  have heq : tensorGrToGrTensor F F ∘ₗ Δ' = tensorGrToGrTensor F F ∘ₗ grComul Δ F hF hΔ := by
    rw [(isAssociatedGradedComul_iff Δ F hΔ Δ').mp h', tensorGrToGrTensor_comp_grComul]
  have hinj := (tensorGrToGrTensor_bijective hF hF).1
  refine LinearMap.ext fun z => hinj (LinearMap.congr_fun heq z)

lemma isGradedComul_grComul {C : Type u} [AddCommGroup C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (F : ℕ → Submodule k C)
    (hF : IsAdmissibleFiltration F) (hΔ : IsCoalgebraFiltration Δ F) :
    IsGradedComul (GrPiece F) (grComul Δ F hF hΔ) := by
  intro n
  have hμ := tensorGrToGrTensor_bijective_and_deg (k := k) hF hF
  have hinj := hμ.1.1
  have hdeg := hμ.2 n
  rintro y ⟨x, hx, rfl⟩
  have hmem : tensorGrToGrTensor F F (grComul Δ F hF hΔ x) ∈
      degSub (k := k) (GrPiece (tensorFil F F)) n := by
    rw [← LinearMap.comp_apply, tensorGrToGrTensor_comp_grComul]
    exact grMapOfFilMap_degSub Δ F (tensorFil F F) hΔ n (Submodule.mem_map_of_mem hx)
  rw [← hdeg] at hmem
  obtain ⟨u, hu, heq⟩ := hmem
  rwa [← hinj heq]

lemma isCoassoc_grComul {C : Type u} [AddCommGroup C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (hco : IsCoassoc Δ) (F : ℕ → Submodule k C)
    (hF : IsAdmissibleFiltration F) (hΔ : IsCoalgebraFiltration Δ F) :
    IsCoassoc (grComul Δ F hF hΔ) := by
  set ΔGr := grComul Δ F hF hΔ
  have hμFF := tensorGrToGrTensor_bijective hF hF
  have hFF_adm := isAdmissibleFiltration_tensorFil hF hF
  let μR : Gr F ⊗[k] (Gr F ⊗[k] Gr F) →ₗ[k] Gr (tensorFil F (tensorFil F F)) :=
    tensorGrToGrTensor F (tensorFil F F) ∘ₗ (tensorGrToGrTensor F F).lTensor (Gr F)
  have hμR_inj : Function.Injective μR := by
    have h1 := (tensorGrToGrTensor_bijective hF hFF_adm).1
    let eFF : Gr F ⊗[k] Gr F ≃ₗ[k] Gr (tensorFil F F) := LinearEquiv.ofBijective _ hμFF
    have h2 : Function.Injective ((tensorGrToGrTensor F F).lTensor (Gr F)) := by
      have : (tensorGrToGrTensor F F).lTensor (Gr F) =
          (TensorProduct.congr (LinearEquiv.refl k (Gr F)) eFF).toLinearMap := by
        apply TensorProduct.ext'; intro a b; simp [eFF]
      rw [this]
      exact (TensorProduct.congr (LinearEquiv.refl k (Gr F)) eFF).injective
    exact h1.comp h2
  have hΔGr_eq : ∀ z, tensorGrToGrTensor F F (ΔGr z) = grMapOfFilMap Δ F (tensorFil F F) hΔ z :=
    LinearMap.congr_fun (tensorGrToGrTensor_comp_grComul Δ F hF hΔ)
  have hLfil : ∀ n, (tensorFil F F n).map
      ((TensorProduct.assoc k C C C).toLinearMap ∘ₗ Δ.rTensor C) ≤
      tensorFil F (tensorFil F F) n := by
    intro n
    rw [Submodule.map_comp]
    have h2 : (tensorFil F F n).map (Δ.rTensor C) ≤ tensorFil (tensorFil F F) F n := by
      simpa [LinearMap.rTensor] using
        map_tensorFil_le Δ (LinearMap.id : C →ₗ[k] C) hΔ (fun m => by simp) n
    exact le_trans (Submodule.map_mono h2) (assoc_tensorFil_le F F F n)
  have hRfil : ∀ n, (tensorFil F F n).map (Δ.lTensor C) ≤ tensorFil F (tensorFil F F) n := by
    intro n
    simpa [LinearMap.lTensor] using
      map_tensorFil_le (LinearMap.id : C →ₗ[k] C) Δ (fun m => by simp) hΔ n
  have hLstep : ∀ t : Gr F ⊗[k] Gr F,
      μR ((TensorProduct.assoc k (Gr F) (Gr F) (Gr F)).toLinearMap (ΔGr.rTensor (Gr F) t)) =
      grMapOfFilMap ((TensorProduct.assoc k C C C).toLinearMap ∘ₗ Δ.rTensor C)
        (tensorFil F F) (tensorFil F (tensorFil F F)) hLfil (tensorGrToGrTensor F F t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b =>
      induction a using DirectSum.induction_on with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => simp only [TensorProduct.add_tmul, map_add, ha₁, ha₂]
      | of p a =>
        induction b using DirectSum.induction_on with
        | zero => simp
        | add b₁ b₂ hb₁ hb₂ => simp only [TensorProduct.tmul_add, map_add, hb₁, hb₂]
        | of q b =>
          rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          have hassoc := LinearMap.congr_fun (tensorGrToGrTensor_assoc F F F)
            (ΔGr (DirectSum.lof k ℕ (GrPiece F) p (Submodule.Quotient.mk x)) ⊗ₜ[k]
              DirectSum.lof k ℕ (GrPiece F) q (Submodule.Quotient.mk y))
          simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul] at hassoc ⊢
          change μR _ = _
          simp only [μR, LinearMap.comp_apply]
          rw [← hassoc, hΔGr_eq, grMapOfFilMap_lof_mk Δ F (tensorFil F F) hΔ p x,
            tensorGrToGrTensor_lof_tmul, tensorGrToGrTensor_lof_tmul,
            grMapOfFilMap_lof_mk, grMapOfFilMap_lof_mk]
          rfl
  have hRstep : ∀ t : Gr F ⊗[k] Gr F,
      μR (ΔGr.lTensor (Gr F) t) =
      grMapOfFilMap (Δ.lTensor C) (tensorFil F F) (tensorFil F (tensorFil F F)) hRfil
        (tensorGrToGrTensor F F t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul a b =>
      induction a using DirectSum.induction_on with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => simp only [TensorProduct.add_tmul, map_add, ha₁, ha₂]
      | of p a =>
        induction b using DirectSum.induction_on with
        | zero => simp
        | add b₁ b₂ hb₁ hb₂ => simp only [TensorProduct.tmul_add, map_add, hb₁, hb₂]
        | of q b =>
          rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          simp only [μR, LinearMap.comp_apply, LinearMap.lTensor_tmul, hΔGr_eq]
          rw [grMapOfFilMap_lof_mk Δ F (tensorFil F F) hΔ q y,
            tensorGrToGrTensor_lof_tmul, tensorGrToGrTensor_lof_tmul, grMapOfFilMap_lof_mk]
          rfl
  apply DirectSum.linearMap_ext
  intro n
  refine LinearMap.ext fun g => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
  apply hμR_inj
  simp only [LinearMap.comp_apply]
  rw [hLstep, hRstep, hΔGr_eq, grMapOfFilMap_lof_mk Δ F (tensorFil F F) hΔ n x,
    grMapOfFilMap_lof_mk, grMapOfFilMap_lof_mk]
  have hcox : ((TensorProduct.assoc k C C C).toLinearMap ∘ₗ Δ.rTensor C) (Δ x.1) =
      Δ.lTensor C (Δ x.1) := LinearMap.congr_fun hco x.1
  exact gr_lof_mk_eq_of_eq (tensorFil F (tensorFil F F)) rfl _ _ hcox

end GrComul

/-! ### Section 4: Coassociativity of `altProdComul` and filtration `altProdTensorFil` -/

section AltProdCoalgebra

variable {k : Type u} [Field k]

/-- Restriction of `altProdComul` to `AltStart k C₁ C₂ b`, keeping the left factor in `AltStart b`. -/
noncomputable def altStartComul {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂) (b : Bool) :
    AltStart k C₁ C₂ b →ₗ[k] AltStart k C₁ C₂ b ⊗[k] AltProd k C₁ C₂ :=
  DirectSum.toModule k ℕ (AltStart k C₁ C₂ b ⊗[k] AltProd k C₁ C₂) fun m =>
    altWordComul Δ₁ Δ₂ m b

lemma inclStart_lof {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) (m : ℕ) (w : AltWord k C₁ C₂ b m) :
    inclStart b (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) m w) =
      DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m) w := by
  simp [inclStart]

/-- Canonical equivalence identifying `AltWord b 0 ⊗ AltWord (!b) m` with `AltWord b (m + 1)`. -/
noncomputable def wordEquiv {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) (m : ℕ) :
    AltWord k C₁ C₂ b 0 ⊗[k] AltWord k C₁ C₂ (!b) m ≃ₗ[k] AltWord k C₁ C₂ b (m + 1) :=
  { toFun := fun t => t
    invFun := fun t => t
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Well-typed pure tensor constructor into `AltWord k C₁ C₂ b (m + 1)`. -/
noncomputable def wordCons {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {b : Bool} {m : ℕ} (c : AltWord k C₁ C₂ b 0) (w : AltWord k C₁ C₂ (!b) m) :
    AltWord k C₁ C₂ b (m + 1) :=
  wordEquiv b m (c ⊗ₜ[k] w)

lemma wordCons_ext {C₁ C₂ N : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    [AddCommMonoid N] [Module k N] {b : Bool} {m : ℕ}
    {f g : AltWord k C₁ C₂ b (m + 1) →ₗ[k] N}
    (h : ∀ (c : AltWord k C₁ C₂ b 0) (w : AltWord k C₁ C₂ (!b) m),
      f (wordCons c w) = g (wordCons c w)) : f = g := by
  have heq : f ∘ₗ (wordEquiv b m).toLinearMap = g ∘ₗ (wordEquiv b m).toLinearMap :=
    TensorProduct.ext' h
  exact LinearMap.ext fun x => LinearMap.congr_fun heq ((wordEquiv b m).symm x)

lemma wordCons_mem_altWordFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (m : ℕ) (b : Bool) {p q : ℕ}
    {c : AltWord k C₁ C₂ b 0} {w : AltWord k C₁ C₂ (!b) m}
    (hc : c ∈ factorSub (F₁ p) (F₂ p) b) (hw : w ∈ altWordFil F₁ F₂ m (!b) q) :
    wordCons c w ∈ altWordFil F₁ F₂ (m + 1) b (p + q) := by
  change c ⊗ₜ[k] w ∈ tensorFil (fun r => factorSub (F₁ r) (F₂ r) b)
    (altWordFil F₁ F₂ m (!b)) (p + q)
  exact Submodule.mem_iSup_of_mem p <| Submodule.mem_iSup_of_mem q <|
    Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub hc hw)

lemma prependStart_tmul_lof {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) (c : AltWord k C₁ C₂ b 0) (m : ℕ) (w : AltWord k C₁ C₂ (!b) m) :
    prependStart b (c ⊗ₜ[k] DirectSum.lof k ℕ (AltWord k C₁ C₂ (!b)) m w) =
      DirectSum.lof k ℕ (AltWord k C₁ C₂ b) (m + 1) (wordCons c w) := by
  change DirectSum.toModule k ℕ (AltStart k C₁ C₂ b)
      (fun n => DirectSum.lof k ℕ (AltWord k C₁ C₂ b) (n + 1))
      (TensorProduct.directSumRight k k (AltWord k C₁ C₂ b 0) (AltWord k C₁ C₂ (!b))
        (c ⊗ₜ[k] DirectSum.lof k ℕ (AltWord k C₁ C₂ (!b)) m w)) = _
  rw [TensorProduct.directSumRight_tmul_lof]
  erw [DirectSum.toModule_lof]
  rfl

lemma altStartComul_lof {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (b : Bool) (m : ℕ) (w : AltWord k C₁ C₂ b m) :
    altStartComul Δ₁ Δ₂ b (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) m w) =
      altWordComul Δ₁ Δ₂ m b w :=
  DirectSum.toModule_lof k m w

lemma altProdComul_lof {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (p : Bool × ℕ) (w : AltWord k C₁ C₂ p.1 p.2) :
    altProdComul Δ₁ Δ₂ (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p w) =
      (inclStart p.1).rTensor (AltProd k C₁ C₂) (altWordComul Δ₁ Δ₂ p.2 p.1 w) := by
  dsimp only [altProdComul]
  erw [DirectSum.toModule_lof]
  rfl

lemma altWordComul_zero_apply {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (b : Bool) (c : AltWord k C₁ C₂ b 0) :
    altWordComul Δ₁ Δ₂ 0 b c =
      TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
        (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, 0))
        (factorComul Δ₁ Δ₂ b c) :=
  rfl

lemma altWordComul_succ_wordCons {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (m : ℕ) (b : Bool) (c : AltWord k C₁ C₂ b 0) (w : AltWord k C₁ C₂ (!b) m) :
    altWordComul Δ₁ Δ₂ (m + 1) b (wordCons c w) =
      DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0 c ⊗ₜ[k]
        DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (!b, m) w +
      TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
        (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m + 1) ∘ₗ
          (wordEquiv b m).toLinearMap)
        ((TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltWord k C₁ C₂ b 0)
          (AltWord k C₁ C₂ (!b) m)).toLinearMap
          (factorComul Δ₁ Δ₂ b c ⊗ₜ[k] w)) +
      (prependStart b).rTensor (AltProd k C₁ C₂)
        ((TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltStart k C₁ C₂ (!b))
          (AltProd k C₁ C₂)).symm.toLinearMap
          (c ⊗ₜ[k] altWordComul Δ₁ Δ₂ m (!b) w)) := by
  have h1 : altWordComul Δ₁ Δ₂ (m + 1) b (wordCons c w) =
      TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
        (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (!b, m)) (c ⊗ₜ[k] w) +
      TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
        (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m + 1) ∘ₗ
          (wordEquiv b m).toLinearMap)
        ((TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltWord k C₁ C₂ b 0)
          (AltWord k C₁ C₂ (!b) m)).toLinearMap
          (((factorComul Δ₁ Δ₂ b).rTensor (AltWord k C₁ C₂ (!b) m)) (c ⊗ₜ[k] w))) +
      (prependStart b).rTensor (AltProd k C₁ C₂)
        ((TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltStart k C₁ C₂ (!b))
          (AltProd k C₁ C₂)).symm.toLinearMap
          (((altWordComul Δ₁ Δ₂ m (!b)).lTensor (AltWord k C₁ C₂ b 0)) (c ⊗ₜ[k] w))) := rfl
  rw [h1, TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

lemma altProdComul_comp_inclStart {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂) (b : Bool) :
    altProdComul Δ₁ Δ₂ ∘ₗ inclStart b =
      (inclStart b).rTensor (AltProd k C₁ C₂) ∘ₗ altStartComul Δ₁ Δ₂ b := by
  apply DirectSum.linearMap_ext
  intro m
  refine LinearMap.ext fun w => ?_
  simp [altProdComul, inclStart, altStartComul]

lemma altStartComul_comp_prependStart {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂) (b : Bool) :
    altStartComul Δ₁ Δ₂ b ∘ₗ prependStart b =
      TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0) (inclStart (!b)) +
        (TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
            (inclStart b ∘ₗ prependStart b) ∘ₗ
          (TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltWord k C₁ C₂ b 0)
            (AltStart k C₁ C₂ (!b))).toLinearMap ∘ₗ
          (factorComul Δ₁ Δ₂ b).rTensor (AltStart k C₁ C₂ (!b))) +
        ((prependStart b).rTensor (AltProd k C₁ C₂) ∘ₗ
          (TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltStart k C₁ C₂ (!b))
            (AltProd k C₁ C₂)).symm.toLinearMap ∘ₗ
          (altStartComul Δ₁ Δ₂ (!b)).lTensor (AltWord k C₁ C₂ b 0)) := by
  apply TensorProduct.ext'
  intro c u
  induction u using DirectSum.induction_on with
  | zero => simp
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [TensorProduct.tmul_add, map_add] at hu₁ hu₂ ⊢
    rw [hu₁, hu₂]
  | of m w =>
    rw [← DirectSum.lof_eq_of k]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, prependStart_tmul_lof,
      altStartComul_lof, altWordComul_succ_wordCons, TensorProduct.map_tmul,
      inclStart_lof, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    congr 1
    congr 1
    generalize factorComul Δ₁ Δ₂ b c = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢
      rw [ha₁, ha₂]
    | tmul c₁ c₂ =>
      simp [prependStart_tmul_lof, inclStart_lof, wordCons]

lemma isCoassoc_factorComul {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁} {Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂}
    (h₁ : IsCoassoc Δ₁) (h₂ : IsCoassoc Δ₂) (b : Bool) :
    IsCoassoc (factorComul Δ₁ Δ₂ b) := by
  cases b
  · exact h₁
  · exact h₂

set_option maxHeartbeats 600000 in
lemma altWordComul_coassoc {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁} {Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂}
    (h₁ : IsCoassoc Δ₁) (h₂ : IsCoassoc Δ₂) :
    ∀ (m : ℕ) (b : Bool),
      (TensorProduct.assoc k (AltStart k C₁ C₂ b) (AltProd k C₁ C₂) (AltProd k C₁ C₂)).toLinearMap ∘ₗ
        (altStartComul Δ₁ Δ₂ b).rTensor (AltProd k C₁ C₂) ∘ₗ
        altWordComul Δ₁ Δ₂ m b =
      (altProdComul Δ₁ Δ₂).lTensor (AltStart k C₁ C₂ b) ∘ₗ
        altWordComul Δ₁ Δ₂ m b := by
  intro m
  induction m with
  | zero =>
    intro b
    refine LinearMap.ext fun c => ?_
    have hco := LinearMap.congr_fun (isCoassoc_factorComul h₁ h₂ b) c
    have hL :
        ((TensorProduct.assoc k (AltStart k C₁ C₂ b) (AltProd k C₁ C₂) (AltProd k C₁ C₂)).toLinearMap ∘ₗ
          (altStartComul Δ₁ Δ₂ b).rTensor (AltProd k C₁ C₂) ∘ₗ
          altWordComul Δ₁ Δ₂ 0 b) c =
        TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
          (TensorProduct.map
            (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, 0))
            (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, 0)))
          (((TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
            (factorComul Δ₁ Δ₂ b).rTensor _ ∘ₗ factorComul Δ₁ Δ₂ b) c) := by
      simp only [LinearMap.comp_apply, altWordComul]
      generalize factorComul Δ₁ Δ₂ b c = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]
      | tmul x y =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, altStartComul,
          DirectSum.toModule_lof, altWordComul, LinearMap.comp_apply]
        generalize factorComul Δ₁ Δ₂ b x = s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s₁ s₂ hs₁ hs₂ => simp only [TensorProduct.add_tmul, map_add, hs₁, hs₂]
        | tmul x₁ x₂ => simp
    have hR :
        ((altProdComul Δ₁ Δ₂).lTensor (AltStart k C₁ C₂ b) ∘ₗ
          altWordComul Δ₁ Δ₂ 0 b) c =
        TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
          (TensorProduct.map
            (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, 0))
            (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, 0)))
          (((factorComul Δ₁ Δ₂ b).lTensor _ ∘ₗ factorComul Δ₁ Δ₂ b) c) := by
      simp only [LinearMap.comp_apply, altWordComul]
      generalize factorComul Δ₁ Δ₂ b c = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a₁ a₂ ha₁ ha₂ => simp only [map_add, ha₁, ha₂]
      | tmul x y =>
        simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, altProdComul,
          DirectSum.toModule_lof, LinearMap.comp_apply, altWordComul]
        generalize factorComul Δ₁ Δ₂ b y = s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s₁ s₂ hs₁ hs₂ => simp only [TensorProduct.tmul_add, map_add, hs₁, hs₂]
        | tmul y₁ y₂ => simp [inclStart_lof]
    rw [hL, hR, hco]
  | succ m ih =>
    intro b
    apply wordCons_ext
    intro c w
    -- Expand both sides on `wordCons c w` into their 5 elementary tensor summands
    set s0 : AltWord k C₁ C₂ b 0 →ₗ[k] AltStart k C₁ C₂ b :=
      DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0
    set p0 : AltWord k C₁ C₂ b 0 →ₗ[k] AltProd k C₁ C₂ :=
      DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, 0)
    set lTail : AltWord k C₁ C₂ (!b) m →ₗ[k] AltProd k C₁ C₂ :=
      DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (!b, m)
    set lWhole : AltWord k C₁ C₂ b 0 ⊗[k] AltWord k C₁ C₂ (!b) m →ₗ[k] AltProd k C₁ C₂ :=
      DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m + 1) ∘ₗ
        (wordEquiv b m).toLinearMap
    have hL1 :
        (TensorProduct.assoc k _ _ _).toLinearMap
          ((altStartComul Δ₁ Δ₂ b).rTensor _ (s0 c ⊗ₜ[k] lTail w)) =
        (TensorProduct.map s0 (TensorProduct.map p0 lTail))
          ((TensorProduct.assoc k _ _ _).toLinearMap ((factorComul Δ₁ Δ₂ b c) ⊗ₜ[k] w)) := by
      rw [LinearMap.rTensor_tmul, altStartComul_lof, altWordComul_zero_apply]
      generalize factorComul Δ₁ Δ₂ b c = t
      induction t using TensorProduct.induction_on with
      | zero => simp [TensorProduct.zero_tmul]
      | add a₁ a₂ ha₁ ha₂ => simp only [TensorProduct.add_tmul, map_add, ha₁, ha₂]
      | tmul c₁ c₂ => simp [s0, p0]
    have hL2 :
        (TensorProduct.assoc k _ _ _).toLinearMap
          ((altStartComul Δ₁ Δ₂ b).rTensor _
            (TensorProduct.map s0 lWhole
              ((TensorProduct.assoc k _ _ _).toLinearMap (factorComul Δ₁ Δ₂ b c ⊗ₜ[k] w)))) =
        (TensorProduct.map s0 (TensorProduct.map p0 lWhole) ∘ₗ
          ((TensorProduct.assoc k _ _ _).toLinearMap).lTensor _ ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
          ((((TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
            (factorComul Δ₁ Δ₂ b).rTensor _ ∘ₗ factorComul Δ₁ Δ₂ b) c) ⊗ₜ[k] w) := by
      simp only [LinearMap.comp_apply]
      generalize factorComul Δ₁ Δ₂ b c = t
      induction t using TensorProduct.induction_on with
      | zero => simp [TensorProduct.zero_tmul]
      | add a₁ a₂ ha₁ ha₂ =>
        simp only [TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢
        rw [ha₁, ha₂]
      | tmul c₁ c₂ =>
        simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
          LinearMap.rTensor_tmul, s0, altStartComul_lof, altWordComul_zero_apply]
        generalize factorComul Δ₁ Δ₂ b c₁ = s
        induction s using TensorProduct.induction_on with
        | zero => simp [TensorProduct.zero_tmul]
        | add s₁ s₂ hs₁ hs₂ => simp only [TensorProduct.add_tmul, map_add, hs₁, hs₂]
        | tmul x₁ x₂ => simp [p0]
    have hL3 :
        (TensorProduct.assoc k _ _ _).toLinearMap
          ((altStartComul Δ₁ Δ₂ b).rTensor _
            (((prependStart b).rTensor _ ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap)
              (c ⊗ₜ[k] altWordComul Δ₁ Δ₂ m (!b) w))) =
        s0 c ⊗ₜ[k] ((inclStart (!b)).rTensor _ (altWordComul Δ₁ Δ₂ m (!b) w)) +
        (TensorProduct.map s0
            ((TensorProduct.map (inclStart b ∘ₗ prependStart b) LinearMap.id) ∘ₗ
              (TensorProduct.assoc k _ _ _).symm.toLinearMap) ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
          (factorComul Δ₁ Δ₂ b c ⊗ₜ[k] altWordComul Δ₁ Δ₂ m (!b) w) +
        ((prependStart b).rTensor _ ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap)
          (c ⊗ₜ[k] (((TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
            (altStartComul Δ₁ Δ₂ (!b)).rTensor _ ∘ₗ altWordComul Δ₁ Δ₂ m (!b)) w)) := by
      simp only [LinearMap.comp_apply]
      generalize altWordComul Δ₁ Δ₂ m (!b) w = r
      induction r using TensorProduct.induction_on with
      | zero =>
        simp only [TensorProduct.tmul_zero, LinearMap.map_zero, add_zero]
      | add r₁ r₂ hr₁ hr₂ =>
        simp only [TensorProduct.tmul_add, LinearMap.map_add] at hr₁ hr₂ ⊢
        rw [hr₁, hr₂]
        abel
      | tmul u v =>
        simp only [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
        rw [← LinearMap.comp_apply (altStartComul Δ₁ Δ₂ b) (prependStart b),
          altStartComul_comp_prependStart]
        simp only [LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
          TensorProduct.add_tmul, LinearEquiv.map_add, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
        congr 1
        congr 1
        · generalize factorComul Δ₁ Δ₂ b c = t
          induction t using TensorProduct.induction_on with
          | zero =>
            simp only [TensorProduct.zero_tmul, LinearMap.map_zero, LinearEquiv.map_zero]
          | add t₁ t₂ ht₁ ht₂ =>
            simp only [TensorProduct.add_tmul, LinearMap.map_add, LinearEquiv.map_add] at ht₁ ht₂ ⊢
            rw [ht₁, ht₂]
          | tmul c₁ c₂ =>
            simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
              TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply, s0]
        · generalize altStartComul Δ₁ Δ₂ (!b) u = s
          induction s using TensorProduct.induction_on with
          | zero =>
            simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, LinearMap.map_zero,
              LinearEquiv.map_zero]
          | add s₁ s₂ hs₁ hs₂ =>
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, LinearMap.map_add,
              LinearEquiv.map_add] at hs₁ hs₂ ⊢
            rw [hs₁, hs₂]
          | tmul u₁ u₂ =>
            simp only [TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
              LinearMap.rTensor_tmul]
    have hR1 :
        (altProdComul Δ₁ Δ₂).lTensor _ (s0 c ⊗ₜ[k] lTail w) =
        s0 c ⊗ₜ[k] ((inclStart (!b)).rTensor _ (altWordComul Δ₁ Δ₂ m (!b) w)) := by
      rw [LinearMap.lTensor_tmul]
      dsimp only [lTail]
      rw [altProdComul_lof]
    have hR2 :
        (altProdComul Δ₁ Δ₂).lTensor _
          (TensorProduct.map s0 lWhole
            ((TensorProduct.assoc k _ _ _).toLinearMap (factorComul Δ₁ Δ₂ b c ⊗ₜ[k] w))) =
        (TensorProduct.map s0 (TensorProduct.map p0 lTail))
          ((TensorProduct.assoc k _ _ _).toLinearMap ((factorComul Δ₁ Δ₂ b c) ⊗ₜ[k] w)) +
        (TensorProduct.map s0 (TensorProduct.map p0 lWhole) ∘ₗ
          ((TensorProduct.assoc k _ _ _).toLinearMap).lTensor _ ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
          ((((factorComul Δ₁ Δ₂ b).lTensor _ ∘ₗ factorComul Δ₁ Δ₂ b) c) ⊗ₜ[k] w) +
        (TensorProduct.map s0
            ((TensorProduct.map (inclStart b ∘ₗ prependStart b) LinearMap.id) ∘ₗ
              (TensorProduct.assoc k _ _ _).symm.toLinearMap) ∘ₗ
          (TensorProduct.assoc k _ _ _).toLinearMap)
          (factorComul Δ₁ Δ₂ b c ⊗ₜ[k] altWordComul Δ₁ Δ₂ m (!b) w) := by
      simp only [LinearMap.comp_apply]
      generalize factorComul Δ₁ Δ₂ b c = t
      induction t using TensorProduct.induction_on with
      | zero =>
        simp only [TensorProduct.zero_tmul, LinearMap.map_zero, add_zero]
      | add t₁ t₂ ht₁ ht₂ =>
        simp only [TensorProduct.add_tmul, LinearMap.map_add] at ht₁ ht₂ ⊢
        rw [ht₁, ht₂]
        abel
      | tmul c₁ c₂ =>
        simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
          LinearMap.lTensor_tmul, LinearMap.comp_apply, lWhole]
        rw [altProdComul_lof]
        change s0 c₁ ⊗ₜ[k] ((inclStart b).rTensor (AltProd k C₁ C₂)
          (altWordComul Δ₁ Δ₂ (m + 1) b (wordCons c₂ w))) = _
        rw [altWordComul_succ_wordCons]
        simp only [LinearMap.map_add, TensorProduct.tmul_add, LinearMap.rTensor_tmul]
        congr 1
        congr 1
        · simp [p0, lTail, inclStart_lof]
        · generalize factorComul Δ₁ Δ₂ b c₂ = s
          induction s using TensorProduct.induction_on with
          | zero =>
            simp only [TensorProduct.zero_tmul, TensorProduct.tmul_zero, LinearMap.map_zero,
              LinearEquiv.map_zero]
          | add s₁ s₂ hs₁ hs₂ =>
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, LinearMap.map_add,
              LinearEquiv.map_add] at hs₁ hs₂ ⊢
            rw [hs₁, hs₂]
          | tmul d₁ d₂ =>
            simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
              LinearMap.rTensor_tmul, LinearMap.comp_apply, p0, inclStart_lof]
        · generalize altWordComul Δ₁ Δ₂ m (!b) w = r
          induction r using TensorProduct.induction_on with
          | zero =>
            simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
          | add r₁ r₂ hr₁ hr₂ =>
            simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add] at hr₁ hr₂ ⊢
            rw [hr₁, hr₂]
          | tmul u v =>
            simp only [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
              TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
              LinearMap.id_apply]
    have hR3 :
        (altProdComul Δ₁ Δ₂).lTensor _
          (((prependStart b).rTensor _ ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap)
            (c ⊗ₜ[k] altWordComul Δ₁ Δ₂ m (!b) w)) =
        ((prependStart b).rTensor _ ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap)
          (c ⊗ₜ[k] (((altProdComul Δ₁ Δ₂).lTensor _ ∘ₗ altWordComul Δ₁ Δ₂ m (!b)) w)) := by
      simp only [LinearMap.comp_apply]
      generalize altWordComul Δ₁ Δ₂ m (!b) w = r
      induction r using TensorProduct.induction_on with
      | zero =>
        simp only [TensorProduct.tmul_zero, LinearMap.map_zero]
      | add r₁ r₂ hr₁ hr₂ =>
        simp only [TensorProduct.tmul_add, LinearMap.map_add] at hr₁ hr₂ ⊢
        rw [hr₁, hr₂]
      | tmul u v =>
        simp only [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul]
    simp only [LinearMap.comp_apply, altWordComul_succ_wordCons, map_add]
    change
      (TensorProduct.assoc k _ _ _).toLinearMap
        ((altStartComul Δ₁ Δ₂ b).rTensor _ (s0 c ⊗ₜ[k] lTail w)) +
      (TensorProduct.assoc k _ _ _).toLinearMap
        ((altStartComul Δ₁ Δ₂ b).rTensor _
          (TensorProduct.map s0 lWhole
            ((TensorProduct.assoc k _ _ _).toLinearMap (factorComul Δ₁ Δ₂ b c ⊗ₜ[k] w)))) +
      (TensorProduct.assoc k _ _ _).toLinearMap
        ((altStartComul Δ₁ Δ₂ b).rTensor _
          (((prependStart b).rTensor _ ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap)
            (c ⊗ₜ[k] altWordComul Δ₁ Δ₂ m (!b) w))) =
      (altProdComul Δ₁ Δ₂).lTensor _ (s0 c ⊗ₜ[k] lTail w) +
      (altProdComul Δ₁ Δ₂).lTensor _
        (TensorProduct.map s0 lWhole
          ((TensorProduct.assoc k _ _ _).toLinearMap (factorComul Δ₁ Δ₂ b c ⊗ₜ[k] w))) +
      (altProdComul Δ₁ Δ₂).lTensor _
        (((prependStart b).rTensor _ ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap)
          (c ⊗ₜ[k] altWordComul Δ₁ Δ₂ m (!b) w))
    rw [hL1, hL2, hL3, hR1, hR2, hR3, isCoassoc_factorComul h₁ h₂ b, ih (!b)]
    abel

lemma isCoassoc_altProdComul {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁} {Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂}
    (h₁ : IsCoassoc Δ₁) (h₂ : IsCoassoc Δ₂) :
    IsCoassoc (altProdComul Δ₁ Δ₂) := by
  apply DirectSum.linearMap_ext
  intro p
  refine LinearMap.ext fun w => ?_
  have hw := LinearMap.congr_fun (altWordComul_coassoc h₁ h₂ p.2 p.1) w
  have h1 := congrArg ((inclStart p.1).rTensor (AltProd k C₁ C₂ ⊗[k] AltProd k C₁ C₂)) hw
  have hL :
      ((inclStart p.1).rTensor (AltProd k C₁ C₂ ⊗[k] AltProd k C₁ C₂))
        (((TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
          (altStartComul Δ₁ Δ₂ p.1).rTensor _ ∘ₗ altWordComul Δ₁ Δ₂ p.2 p.1) w) =
      (((TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
        (altProdComul Δ₁ Δ₂).rTensor _ ∘ₗ altProdComul Δ₁ Δ₂)
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p w)) := by
    simp only [LinearMap.comp_apply]
    have hinner : altProdComul Δ₁ Δ₂
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p w) =
        (inclStart p.1).rTensor (AltProd k C₁ C₂) (altWordComul Δ₁ Δ₂ p.2 p.1 w) := by
      simp [altProdComul]
    rw [hinner]
    generalize altWordComul Δ₁ Δ₂ p.2 p.1 w = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂]
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul]
      have hinc := LinearMap.congr_fun (altProdComul_comp_inclStart Δ₁ Δ₂ p.1) u
      simp only [LinearMap.comp_apply] at hinc
      rw [hinc]
      generalize altStartComul Δ₁ Δ₂ p.1 u = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s₁ s₂ hs₁ hs₂ => simp only [TensorProduct.add_tmul, map_add, hs₁, hs₂]
      | tmul x y => simp
  have hR :
      ((inclStart p.1).rTensor (AltProd k C₁ C₂ ⊗[k] AltProd k C₁ C₂))
        (((altProdComul Δ₁ Δ₂).lTensor _ ∘ₗ altWordComul Δ₁ Δ₂ p.2 p.1) w) =
      (((altProdComul Δ₁ Δ₂).lTensor _ ∘ₗ altProdComul Δ₁ Δ₂)
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p w)) := by
    simp only [LinearMap.comp_apply]
    have hinner : altProdComul Δ₁ Δ₂
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p w) =
        (inclStart p.1).rTensor (AltProd k C₁ C₂) (altWordComul Δ₁ Δ₂ p.2 p.1 w) := by
      simp [altProdComul]
    rw [hinner]
    generalize altWordComul Δ₁ Δ₂ p.2 p.1 w = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂]
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  exact hL.symm.trans (h1.trans hR)

/-- The tensor/word filtration on `AltStart k C₁ C₂ b`. -/
noncomputable def altStartTensorFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool) (n : ℕ) :
    Submodule k (AltStart k C₁ C₂ b) :=
  ⨆ m : ℕ, (altWordFil F₁ F₂ m b n).map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) m)

lemma isAdmissibleFiltration_factorFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂) (b : Bool) :
    IsAdmissibleFiltration (fun n => factorSub (F₁ n) (F₂ n) b) := by
  cases b
  · exact hF₁
  · exact hF₂

lemma isAdmissibleFiltration_altWordFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂) :
    ∀ (m : ℕ) (b : Bool), IsAdmissibleFiltration (altWordFil F₁ F₂ m b) := by
  intro m
  induction m with
  | zero =>
    intro b
    exact isAdmissibleFiltration_factorFil hF₁ hF₂ b
  | succ m ih =>
    intro b
    exact isAdmissibleFiltration_tensorFil (isAdmissibleFiltration_factorFil hF₁ hF₂ b) (ih (!b))

lemma isAdmissibleFiltration_altStartTensorFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂) (b : Bool) :
    IsAdmissibleFiltration (altStartTensorFil F₁ F₂ b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hmn
    refine iSup_le fun r => ?_
    exact le_iSup_of_le r (Submodule.map_mono ((isAdmissibleFiltration_altWordFil hF₁ hF₂ r b).1 hmn))
  · rw [eq_bot_iff]
    refine iSup_le fun r => ?_
    rw [(isAdmissibleFiltration_altWordFil hF₁ hF₂ r b).2.1, Submodule.map_bot]
  · rw [Submodule.eq_top_iff']
    intro z
    induction z using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a c ha hc => exact Submodule.add_mem _ ha hc
    | of r w =>
      rw [← DirectSum.lof_eq_of k]
      have hw : w ∈ ⨆ n, altWordFil F₁ F₂ r b n := by
        rw [(isAdmissibleFiltration_altWordFil hF₁ hF₂ r b).2.2]; trivial
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
        (isAdmissibleFiltration_altWordFil hF₁ hF₂ r b).1.directed_le).mp hw
      exact Submodule.mem_iSup_of_mem n <|
        Submodule.mem_iSup_of_mem r (Submodule.mem_map_of_mem hn)

lemma isAdmissibleFiltration_altProdTensorFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂) :
    IsAdmissibleFiltration (altProdTensorFil F₁ F₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hmn
    refine iSup_le fun p => ?_
    exact le_iSup_of_le p
      (Submodule.map_mono ((isAdmissibleFiltration_altWordFil hF₁ hF₂ p.2 p.1).1 hmn))
  · rw [eq_bot_iff]
    refine iSup_le fun p => ?_
    rw [(isAdmissibleFiltration_altWordFil hF₁ hF₂ p.2 p.1).2.1, Submodule.map_bot]
  · rw [Submodule.eq_top_iff']
    intro z
    induction z using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a c ha hc => exact Submodule.add_mem _ ha hc
    | of p w =>
      rw [← DirectSum.lof_eq_of k]
      have hw : w ∈ ⨆ n, altWordFil F₁ F₂ p.2 p.1 n := by
        rw [(isAdmissibleFiltration_altWordFil hF₁ hF₂ p.2 p.1).2.2]; trivial
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _
        (isAdmissibleFiltration_altWordFil hF₁ hF₂ p.2 p.1).1.directed_le).mp hw
      exact Submodule.mem_iSup_of_mem n <|
        Submodule.mem_iSup_of_mem p (Submodule.mem_map_of_mem hn)

lemma inclStart_fil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool) (n : ℕ) :
    (altStartTensorFil F₁ F₂ b n).map (inclStart b) ≤ altProdTensorFil F₁ F₂ n := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun m => ?_
  rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp]
  have hcomp : inclStart b ∘ₗ DirectSum.lof k ℕ (AltWord k C₁ C₂ b) m =
      DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (b, m) := by
    ext w; simp [inclStart_lof]
  rw [hcomp]
  exact le_iSup_of_le (b, m) le_rfl

lemma prependStart_fil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool) (n : ℕ) :
    (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altStartTensorFil F₁ F₂ (!b)) n).map
      (prependStart b) ≤ altStartTensorFil F₁ F₂ b n := by
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  rw [tensorSub_le_iff]
  intro c hc u hu
  refine Submodule.iSup_induction
    (p := fun m => (altWordFil F₁ F₂ m (!b) q).map (DirectSum.lof k ℕ (AltWord k C₁ C₂ (!b)) m))
    (motive := fun u => prependStart b (c ⊗ₜ[k] u) ∈ altStartTensorFil F₁ F₂ b n) hu ?_ ?_ ?_
  · rintro m _ ⟨w, hw, rfl⟩
    rw [prependStart_tmul_lof]
    have hmem : c ⊗ₜ[k] w ∈ altWordFil F₁ F₂ (m + 1) b n :=
      Submodule.mem_iSup_of_mem p <|
        Submodule.mem_iSup_of_mem q <|
          Submodule.mem_iSup_of_mem hpq (tmul_mem_tensorSub (k := k) hc hw)
    exact Submodule.mem_iSup_of_mem (m + 1) (Submodule.mem_map_of_mem hmem)
  · simp
  · intro a₁ a₂ ha₁ ha₂
    rw [TensorProduct.tmul_add, map_add]
    exact Submodule.add_mem _ ha₁ ha₂

lemma isCoalgebraFiltration_factorComul {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁} {Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂}
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂) (b : Bool) :
    IsCoalgebraFiltration (factorComul Δ₁ Δ₂ b) (fun n => factorSub (F₁ n) (F₂ n) b) := by
  cases b
  · exact hΔ₁
  · exact hΔ₂

lemma altWordComul_fil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁} {Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂}
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂) :
    ∀ (m : ℕ) (b : Bool) (n : ℕ),
      (altWordFil F₁ F₂ m b n).map (altWordComul Δ₁ Δ₂ m b) ≤
        tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) n := by
  intro m
  induction m with
  | zero =>
    intro b n
    rw [altWordComul, Submodule.map_comp]
    have h1 := isCoalgebraFiltration_factorComul hΔ₁ hΔ₂ b n
    refine le_trans (Submodule.map_mono h1) ?_
    refine map_tensorFil_le _ _ ?_ ?_ n
    · intro p; exact le_iSup_of_le 0 le_rfl
    · intro q; exact le_iSup_of_le (b, 0) le_rfl
  | succ m ih =>
    intro b n
    rintro _ ⟨t, ht, rfl⟩
    have hsplit : altWordComul Δ₁ Δ₂ (m + 1) b t =
        TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
          (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (!b, m))
          ((wordEquiv b m).symm t) +
        (TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
            (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m + 1) ∘ₗ
              (wordEquiv b m).toLinearMap) ∘ₗ
          (TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltWord k C₁ C₂ b 0)
            (AltWord k C₁ C₂ (!b) m)).toLinearMap ∘ₗ
          (factorComul Δ₁ Δ₂ b).rTensor (AltWord k C₁ C₂ (!b) m)) ((wordEquiv b m).symm t) +
        ((prependStart b).rTensor (AltProd k C₁ C₂) ∘ₗ
          (TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltStart k C₁ C₂ (!b))
            (AltProd k C₁ C₂)).symm.toLinearMap ∘ₗ
          (altWordComul Δ₁ Δ₂ m (!b)).lTensor (AltWord k C₁ C₂ b 0)) ((wordEquiv b m).symm t) := rfl
    rw [hsplit]
    have ht' : (wordEquiv b m).symm t ∈
        tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) n := ht
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · -- Term 1: deconcatenation
      have hf0 : ∀ p, (factorSub (F₁ p) (F₂ p) b).map
          (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0) ≤ altStartTensorFil F₁ F₂ b p :=
        fun p => le_iSup_of_le (0 : ℕ) le_rfl
      have hfm : ∀ q, (altWordFil F₁ F₂ m (!b) q).map
          (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (!b, m)) ≤
          altProdTensorFil F₁ F₂ q :=
        fun q => le_iSup_of_le (!b, m) le_rfl
      have h1 : (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) n).map
          (TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
            (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (!b, m))) ≤
          tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) n :=
        map_tensorFil_le
          (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
          (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (!b, m))
          hf0 hfm n
      exact h1 (Submodule.mem_map_of_mem ht')
    · -- Term 2: internal comultiplication of head letter
      have h2a : (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) n).map
          ((factorComul Δ₁ Δ₂ b).rTensor (AltWord k C₁ C₂ (!b) m)) ≤
          tensorFil (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b)
              (fun p => factorSub (F₁ p) (F₂ p) b))
            (altWordFil F₁ F₂ m (!b)) n := by
        simpa [LinearMap.rTensor] using
          map_tensorFil_le (factorComul Δ₁ Δ₂ b) (LinearMap.id : AltWord k C₁ C₂ (!b) m →ₗ[k] _)
            (isCoalgebraFiltration_factorComul hΔ₁ hΔ₂ b) (fun q => by simp) n
      have h2b := assoc_tensorFil_le (fun p => factorSub (F₁ p) (F₂ p) b)
        (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) n
      have hf0 : ∀ p, (factorSub (F₁ p) (F₂ p) b).map
          (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0) ≤ altStartTensorFil F₁ F₂ b p :=
        fun p => le_iSup_of_le (0 : ℕ) le_rfl
      have hfw : ∀ q, (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b)
            (altWordFil F₁ F₂ m (!b)) q).map
          (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m + 1) ∘ₗ
            (wordEquiv b m).toLinearMap) ≤ altProdTensorFil F₁ F₂ q := fun q => by
        rintro _ ⟨u, hu, rfl⟩
        exact Submodule.mem_iSup_of_mem (b, m + 1) (Submodule.mem_map_of_mem hu)
      have h2c : (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b)
            (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b))) n).map
          (TensorProduct.map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
            (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m + 1) ∘ₗ
              (wordEquiv b m).toLinearMap)) ≤
          tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) n :=
        map_tensorFil_le
          (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
          (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m + 1) ∘ₗ
            (wordEquiv b m).toLinearMap)
          hf0 hfw n
      exact h2c (Submodule.mem_map_of_mem (h2b (Submodule.mem_map_of_mem
        (h2a (Submodule.mem_map_of_mem ht')))))
    · -- Term 3: recursive comultiplication of tail word
      have h3a : (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) n).map
          ((altWordComul Δ₁ Δ₂ m (!b)).lTensor (AltWord k C₁ C₂ b 0)) ≤
          tensorFil (fun p => factorSub (F₁ p) (F₂ p) b)
            (tensorFil (altStartTensorFil F₁ F₂ (!b)) (altProdTensorFil F₁ F₂)) n := by
        simpa [LinearMap.lTensor] using
          map_tensorFil_le (LinearMap.id : AltWord k C₁ C₂ b 0 →ₗ[k] _)
            (altWordComul Δ₁ Δ₂ m (!b)) (fun p => by simp) (ih (!b)) n
      have h3b := assoc_symm_tensorFil_le (fun p => factorSub (F₁ p) (F₂ p) b)
        (altStartTensorFil F₁ F₂ (!b)) (altProdTensorFil F₁ F₂) n
      have h3c : (tensorFil (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b)
            (altStartTensorFil F₁ F₂ (!b))) (altProdTensorFil F₁ F₂) n).map
          ((prependStart b).rTensor (AltProd k C₁ C₂)) ≤
          tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) n := by
        simpa [LinearMap.rTensor] using
          map_tensorFil_le (prependStart b) (LinearMap.id : AltProd k C₁ C₂ →ₗ[k] _)
            (prependStart_fil F₁ F₂ b) (fun q => by simp) n
      exact h3c (Submodule.mem_map_of_mem (h3b (Submodule.mem_map_of_mem
        (h3a (Submodule.mem_map_of_mem ht')))))

lemma isCoalgebraFiltration_altProdTensorFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁} {Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂}
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂) :
    IsCoalgebraFiltration (altProdComul Δ₁ Δ₂) (altProdTensorFil F₁ F₂) := by
  intro n
  rw [Submodule.map_le_iff_le_comap]
  refine iSup_le fun p => ?_
  rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp]
  have hcomp : altProdComul Δ₁ Δ₂ ∘ₗ
      DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p =
      (inclStart p.1).rTensor (AltProd k C₁ C₂) ∘ₗ altWordComul Δ₁ Δ₂ p.2 p.1 := by
    ext w; simp [altProdComul]
  rw [hcomp, Submodule.map_comp]
  have h1 := altWordComul_fil hΔ₁ hΔ₂ p.2 p.1 n
  have h2 : (tensorFil (altStartTensorFil F₁ F₂ p.1) (altProdTensorFil F₁ F₂) n).map
      ((inclStart p.1).rTensor (AltProd k C₁ C₂)) ≤
      tensorFil (altProdTensorFil F₁ F₂) (altProdTensorFil F₁ F₂) n := by
    simpa [LinearMap.rTensor] using
      map_tensorFil_le (inclStart p.1) (LinearMap.id : AltProd k C₁ C₂ →ₗ[k] _)
        (inclStart_fil F₁ F₂ p.1) (fun q => by simp) n
  exact le_trans (Submodule.map_mono h1) h2

end AltProdCoalgebra

/-! ### Section 5: Canonical graded coalgebra isomorphism for `F^tensor` -/

section CanonicalIso

variable {k : Type u} [Field k]

/-- Identity map on the single-letter summand `AltWord (Gr F₁) (Gr F₂) b 0`. -/
noncomputable def factorGrId {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) :
    ∀ b : Bool, AltWord k (Gr F₁) (Gr F₂) b 0 →ₗ[k] Gr (fun p => factorSub (F₁ p) (F₂ p) b)
  | false => LinearMap.id
  | true => LinearMap.id

/-- Canonical isomorphism `AltWord (Gr F₁) (Gr F₂) b m →ₗ[k] Gr (altWordFil F₁ F₂ m b)`. -/
noncomputable def altWordGrMap {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) :
    ∀ (m : ℕ) (b : Bool),
      AltWord k (Gr F₁) (Gr F₂) b m →ₗ[k] Gr (altWordFil F₁ F₂ m b)
  | 0, b => factorGrId F₁ F₂ b
  | m + 1, b =>
    tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) ∘ₗ
      TensorProduct.map (factorGrId F₁ F₂ b) (altWordGrMap F₁ F₂ m (!b))

/-- Well-typed identification of `Gr (fun p => factorSub (F₁ p) (F₂ p) b)`
with `Gr (altWordFil F₁ F₂ 0 b)`. -/
noncomputable def grWordEquiv0 {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool) :
    Gr (fun p => factorSub (F₁ p) (F₂ p) b) ≃ₗ[k] Gr (altWordFil F₁ F₂ 0 b) :=
  { toFun := fun x => x
    invFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma grWordEquiv0_lof_mk {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool) (n : ℕ)
    (x : factorSub (F₁ n) (F₂ n) b) :
    grWordEquiv0 F₁ F₂ b
        (DirectSum.lof k ℕ (GrPiece (fun p => factorSub (F₁ p) (F₂ p) b)) n
          (Submodule.Quotient.mk x)) =
      DirectSum.lof k ℕ (GrPiece (altWordFil F₁ F₂ 0 b)) n
        (Submodule.Quotient.mk ⟨x.1, x.2⟩) :=
  rfl

/-- Well-typed identification of `Gr (tensorFil (factorSub ...) (altWordFil m (!b)))`
with `Gr (altWordFil (m + 1) b)`. -/
noncomputable def grWordEquiv {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (m : ℕ) (b : Bool) :
    Gr (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b))) ≃ₗ[k]
      Gr (altWordFil F₁ F₂ (m + 1) b) :=
  { toFun := fun x => x
    invFun := fun x => x
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma grWordEquiv_lof_mk {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (m : ℕ) (b : Bool) (n : ℕ)
    (x : tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) n) :
    grWordEquiv F₁ F₂ m b
        (DirectSum.lof k ℕ
          (GrPiece (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)))) n
          (Submodule.Quotient.mk x)) =
      DirectSum.lof k ℕ (GrPiece (altWordFil F₁ F₂ (m + 1) b)) n
        (Submodule.Quotient.mk ⟨wordEquiv b m x.1, x.2⟩) :=
  rfl

lemma altWordGrMap_succ_wordCons {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (m : ℕ) (b : Bool) (c : AltWord k (Gr F₁) (Gr F₂) b 0)
    (w : AltWord k (Gr F₁) (Gr F₂) (!b) m) :
    altWordGrMap F₁ F₂ (m + 1) b (wordCons c w) =
      grWordEquiv F₁ F₂ m b
        (tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b))
          (factorGrId F₁ F₂ b c ⊗ₜ[k] altWordGrMap F₁ F₂ m (!b) w)) := by
  change (tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) ∘ₗ
      TensorProduct.map (factorGrId F₁ F₂ b) (altWordGrMap F₁ F₂ m (!b))) (c ⊗ₜ[k] w) = _
  rw [LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

lemma altWordGrMap_bijective {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂) :
    ∀ (m : ℕ) (b : Bool), Function.Bijective (altWordGrMap F₁ F₂ m b) := by
  intro m
  induction m with
  | zero =>
    intro b
    cases b <;> exact Function.bijective_id
  | succ m ih =>
    intro b
    have hμ := tensorGrToGrTensor_bijective
      (isAdmissibleFiltration_factorFil hF₁ hF₂ b)
      (isAdmissibleFiltration_altWordFil hF₁ hF₂ m (!b))
    have h0 : Function.Bijective (altWordGrMap F₁ F₂ 0 b) := by
      cases b <;> exact Function.bijective_id
    let e0 := LinearEquiv.ofBijective (altWordGrMap F₁ F₂ 0 b) h0
    let em := LinearEquiv.ofBijective (altWordGrMap F₁ F₂ m (!b)) (ih (!b))
    have hmap : TensorProduct.map (altWordGrMap F₁ F₂ 0 b) (altWordGrMap F₁ F₂ m (!b)) =
        (TensorProduct.congr e0 em).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    change Function.Bijective
      (tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) ∘
        TensorProduct.map (altWordGrMap F₁ F₂ 0 b) (altWordGrMap F₁ F₂ m (!b)))
    rw [hmap]
    exact hμ.comp (TensorProduct.congr e0 em).bijective

lemma altWordGrMap_degSub {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂) :
    ∀ (m : ℕ) (b : Bool) (n : ℕ),
      (altWordDegSub (k := k) (GrPiece F₁) (GrPiece F₂) m b n).map (altWordGrMap F₁ F₂ m b) =
        degSub (k := k) (GrPiece (altWordFil F₁ F₂ m b)) n := by
  intro m
  induction m with
  | zero =>
    intro b n
    cases b
    · exact Submodule.map_id (degSub (k := k) (GrPiece F₁) n)
    · exact Submodule.map_id (degSub (k := k) (GrPiece F₂) n)
  | succ m ih =>
    intro b n
    have h0 : ∀ p : ℕ,
        (factorSub (degSub (k := k) (GrPiece F₁) p) (degSub (k := k) (GrPiece F₂) p) b).map
          (factorGrId F₁ F₂ b) =
        degSub (k := k) (GrPiece (fun r => factorSub (F₁ r) (F₂ r) b)) p := fun p => by
      cases b
      · exact Submodule.map_id (degSub (k := k) (GrPiece F₁) p)
      · exact Submodule.map_id (degSub (k := k) (GrPiece F₂) p)
    have hcomp : (altWordDegSub (k := k) (GrPiece F₁) (GrPiece F₂) (m + 1) b n).map
        (altWordGrMap F₁ F₂ (m + 1) b) =
        ((tensorFil (fun p => factorSub (degSub (k := k) (GrPiece F₁) p)
            (degSub (k := k) (GrPiece F₂) p) b)
          (altWordDegSub (k := k) (GrPiece F₁) (GrPiece F₂) m (!b)) n).map
          (TensorProduct.map (factorGrId F₁ F₂ b) (altWordGrMap F₁ F₂ m (!b)))).map
        (tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b))) :=
      Submodule.map_comp _ _ _
    rw [hcomp]
    have hstep :
        (tensorFil (fun p => factorSub (degSub (k := k) (GrPiece F₁) p)
            (degSub (k := k) (GrPiece F₂) p) b)
          (altWordDegSub (k := k) (GrPiece F₁) (GrPiece F₂) m (!b)) n).map
          (TensorProduct.map (factorGrId F₁ F₂ b) (altWordGrMap F₁ F₂ m (!b))) =
        ⨆ (p : ℕ) (q : ℕ) (_ : p + q = n),
          tensorSub (degSub (k := k) (GrPiece (fun r => factorSub (F₁ r) (F₂ r) b)) p)
            (degSub (k := k) (GrPiece (altWordFil F₁ F₂ m (!b))) q) := by
      simp only [tensorFil, Submodule.map_iSup, map_tensorSub, h0, ih (!b)]
    rw [hstep]
    exact (tensorGrToGrTensor_bijective_and_deg (k := k)
      (isAdmissibleFiltration_factorFil hF₁ hF₂ b)
      (isAdmissibleFiltration_altWordFil hF₁ hF₂ m (!b))).2 n

lemma altWordFil_map_lof_le_altStartTensorFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool) (m n : ℕ) :
    (altWordFil F₁ F₂ m b n).map (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) m) ≤
      altStartTensorFil F₁ F₂ b n :=
  le_iSup_of_le m le_rfl

lemma altWordFil_map_lof_le_altProdTensorFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (p : Bool × ℕ) (n : ℕ) :
    (altWordFil F₁ F₂ p.2 p.1 n).map
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p) ≤
      altProdTensorFil F₁ F₂ n :=
  le_iSup_of_le p le_rfl

/-- Canonical map `AltStart (Gr F₁) (Gr F₂) b →ₗ[k] Gr (altStartTensorFil F₁ F₂ b)`. -/
noncomputable def altStartGrMap {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool) :
    AltStart k (Gr F₁) (Gr F₂) b →ₗ[k] Gr (altStartTensorFil F₁ F₂ b) :=
  DirectSum.toModule k ℕ (Gr (altStartTensorFil F₁ F₂ b)) fun m =>
    grMapOfFilMap (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) m)
      (altWordFil F₁ F₂ m b) (altStartTensorFil F₁ F₂ b)
      (altWordFil_map_lof_le_altStartTensorFil F₁ F₂ b m) ∘ₗ
    altWordGrMap F₁ F₂ m b

/-- Canonical map `AltProd (Gr F₁) (Gr F₂) →ₗ[k] Gr (altProdTensorFil F₁ F₂)`. -/
noncomputable def altProdGrMap {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) :
    AltProd k (Gr F₁) (Gr F₂) →ₗ[k] Gr (altProdTensorFil F₁ F₂) :=
  DirectSum.toModule k (Bool × ℕ) (Gr (altProdTensorFil F₁ F₂)) fun p =>
    grMapOfFilMap (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p)
      (altWordFil F₁ F₂ p.2 p.1) (altProdTensorFil F₁ F₂)
      (altWordFil_map_lof_le_altProdTensorFil F₁ F₂ p) ∘ₗ
    altWordGrMap F₁ F₂ p.2 p.1

lemma altStartGrMap_lof {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (b : Bool) (m : ℕ) (w : AltWord k (Gr F₁) (Gr F₂) b m) :
    altStartGrMap F₁ F₂ b (DirectSum.lof k ℕ (AltWord k (Gr F₁) (Gr F₂) b) m w) =
      grMapOfFilMap (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) m)
        (altWordFil F₁ F₂ m b) (altStartTensorFil F₁ F₂ b)
        (altWordFil_map_lof_le_altStartTensorFil F₁ F₂ b m)
        (altWordGrMap F₁ F₂ m b w) := by
  dsimp only [altStartGrMap]
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

lemma altProdGrMap_lof {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (p : Bool × ℕ) (w : AltWord k (Gr F₁) (Gr F₂) p.1 p.2) :
    altProdGrMap F₁ F₂
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) p w) =
      grMapOfFilMap (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p)
        (altWordFil F₁ F₂ p.2 p.1) (altProdTensorFil F₁ F₂)
        (altWordFil_map_lof_le_altProdTensorFil F₁ F₂ p)
        (altWordGrMap F₁ F₂ p.2 p.1 w) := by
  dsimp only [altProdGrMap]
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

lemma grMapOfFilMap_inclStart_apply {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool)
    (u : AltStart k (Gr F₁) (Gr F₂) b) :
    grMapOfFilMap (inclStart b) (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
        (inclStart_fil F₁ F₂ b) (altStartGrMap F₁ F₂ b u) =
      altProdGrMap F₁ F₂ (inclStart b u) := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | of m w =>
    rw [← DirectSum.lof_eq_of k]
    simp only [altStartGrMap, altProdGrMap, DirectSum.toModule_lof, LinearMap.comp_apply,
      inclStart_lof]
    generalize altWordGrMap F₁ F₂ m b w = y
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | of n g =>
      rw [← DirectSum.lof_eq_of k]
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
      simp only [grMapOfFilMap_lof_mk, inclStart_lof]

lemma altStartGrMap_prependStart_apply {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (b : Bool)
    (c : AltWord k (Gr F₁) (Gr F₂) b 0) (u : AltStart k (Gr F₁) (Gr F₂) (!b)) :
    altStartGrMap F₁ F₂ b (prependStart b (c ⊗ₜ[k] u)) =
      grMapOfFilMap (prependStart b)
        (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altStartTensorFil F₁ F₂ (!b)))
        (altStartTensorFil F₁ F₂ b) (prependStart_fil F₁ F₂ b)
        (tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) b) (altStartTensorFil F₁ F₂ (!b))
          (factorGrId F₁ F₂ b c ⊗ₜ[k] altStartGrMap F₁ F₂ (!b) u)) := by
  induction u using DirectSum.induction_on with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | of m w =>
    rw [← DirectSum.lof_eq_of k, prependStart_tmul_lof]
    simp only [altStartGrMap, DirectSum.toModule_lof, LinearMap.comp_apply,
      altWordGrMap_succ_wordCons]
    generalize factorGrId F₁ F₂ b c = a
    generalize altWordGrMap F₁ F₂ m (!b) w = y
    induction a using DirectSum.induction_on with
    | zero =>
      simp only [TensorProduct.zero_tmul, LinearMap.map_zero, LinearEquiv.map_zero]
    | add a₁ a₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, LinearMap.map_add, LinearEquiv.map_add, h₁, h₂]
    | of p a =>
      induction y using DirectSum.induction_on with
      | zero =>
        simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
      | add y₁ y₂ h₁ h₂ =>
        simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, h₁, h₂]
      | of q y =>
        rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        simp only [grMapOfFilMap_lof_mk, tensorGrToGrTensor_lof_tmul, grWordEquiv_lof_mk,
          prependStart_tmul_lof]
        rfl

lemma altProdGrMap_bijective_and_deg {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂) :
    Function.Bijective (altProdGrMap F₁ F₂) ∧
    ∀ n : ℕ,
      (altProdDegSub (k := k) (GrPiece F₁) (GrPiece F₂) n).map (altProdGrMap F₁ F₂) =
        degSub (k := k) (GrPiece (altProdTensorFil F₁ F₂)) n := by
  have hinj : Function.Injective (altProdGrMap F₁ F₂) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    ext p
    let π := DirectSum.component k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p
    have hπ : ∀ n, (altProdTensorFil F₁ F₂ n).map π ≤ altWordFil F₁ F₂ p.2 p.1 n := by
      intro n
      rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun q => ?_
      rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp]
      by_cases hqp : q = p
      · subst hqp
        have hcomp : π ∘ₗ DirectSum.lof k (Bool × ℕ) (fun r => AltWord k C₁ C₂ r.1 r.2) q =
            LinearMap.id := by
          ext w; simp [π]
        rw [hcomp, Submodule.map_id]
      · have hcomp : π ∘ₗ DirectSum.lof k (Bool × ℕ) (fun r => AltWord k C₁ C₂ r.1 r.2) q = 0 := by
          ext w; simp [π, DirectSum.component.of, hqp]
        rw [hcomp, Submodule.map_zero]
        exact bot_le
    have hproj : ∀ u : AltProd k (Gr F₁) (Gr F₂),
        grMapOfFilMap π (altProdTensorFil F₁ F₂) (altWordFil F₁ F₂ p.2 p.1) hπ
          (altProdGrMap F₁ F₂ u) =
        altWordGrMap F₁ F₂ p.2 p.1
          (DirectSum.component k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) p u) := by
      intro u
      induction u using DirectSum.induction_on with
      | zero => simp
      | add u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | of q w =>
        rw [← DirectSum.lof_eq_of k]
        simp only [altProdGrMap, DirectSum.toModule_lof, LinearMap.comp_apply]
        by_cases hqp : q = p
        · subst hqp
          rw [DirectSum.component.of, dif_pos rfl]
          generalize altWordGrMap F₁ F₂ q.2 q.1 w = y
          induction y using DirectSum.induction_on with
          | zero => simp
          | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | of n g =>
            rw [← DirectSum.lof_eq_of k]
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
            simp only [grMapOfFilMap_lof_mk]
            have hπx : π (DirectSum.lof k (Bool × ℕ) (fun r => AltWord k C₁ C₂ r.1 r.2) q x.1) =
                x.1 := by
              simp [π]
            exact gr_lof_mk_eq_of_eq (altWordFil F₁ F₂ q.2 q.1) rfl _ _ hπx
        · rw [DirectSum.component.of, dif_neg hqp, map_zero]
          generalize altWordGrMap F₁ F₂ q.2 q.1 w = y
          induction y using DirectSum.induction_on with
          | zero => simp
          | add y₁ y₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          | of n g =>
            rw [← DirectSum.lof_eq_of k]
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
            simp only [grMapOfFilMap_lof_mk]
            have hπx : π (DirectSum.lof k (Bool × ℕ) (fun r => AltWord k C₁ C₂ r.1 r.2) q x.1) =
                0 := by
              simp [π, DirectSum.component.of, hqp]
            refine (gr_lof_mk_eq_of_eq (altWordFil F₁ F₂ p.2 p.1) rfl _
              (0 : altWordFil F₁ F₂ p.2 p.1 n) hπx).trans ?_
            rw [Submodule.Quotient.mk_zero, map_zero]
    have h0 : altWordGrMap F₁ F₂ p.2 p.1 (z p) = 0 := by
      have h1 := hproj z
      rw [hz, map_zero] at h1
      exact h1.symm
    exact (altWordGrMap_bijective hF₁ hF₂ p.2 p.1).1 (by simpa using h0)
  have hdeg : ∀ n : ℕ,
      (altProdDegSub (k := k) (GrPiece F₁) (GrPiece F₂) n).map (altProdGrMap F₁ F₂) =
        degSub (k := k) (GrPiece (altProdTensorFil F₁ F₂)) n := by
    intro n
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      refine iSup_le fun p => ?_
      rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp]
      have hcomp : altProdGrMap F₁ F₂ ∘ₗ
          DirectSum.lof k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) p =
          grMapOfFilMap (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p)
            (altWordFil F₁ F₂ p.2 p.1) (altProdTensorFil F₁ F₂)
            (fun r => le_iSup_of_le p le_rfl) ∘ₗ altWordGrMap F₁ F₂ p.2 p.1 := by
        ext w; simp [altProdGrMap]
      rw [hcomp, Submodule.map_comp, altWordGrMap_degSub hF₁ hF₂ p.2 p.1 n]
      exact grMapOfFilMap_degSub _ _ _ _ n
    · rintro _ ⟨g, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
      have hkey : ∃ hx : x.1 ∈ altProdTensorFil F₁ F₂ n,
          DirectSum.lof k ℕ (GrPiece (altProdTensorFil F₁ F₂)) n
            (Submodule.Quotient.mk ⟨x.1, hx⟩) ∈
          (altProdDegSub (k := k) (GrPiece F₁) (GrPiece F₂) n).map (altProdGrMap F₁ F₂) := by
        refine Submodule.iSup_induction
          (p := fun p : Bool × ℕ => (altWordFil F₁ F₂ p.2 p.1 n).map
            (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p))
          (motive := fun y => ∃ hy : y ∈ altProdTensorFil F₁ F₂ n,
            DirectSum.lof k ℕ (GrPiece (altProdTensorFil F₁ F₂)) n
              (Submodule.Quotient.mk ⟨y, hy⟩) ∈
            (altProdDegSub (k := k) (GrPiece F₁) (GrPiece F₂) n).map (altProdGrMap F₁ F₂))
          x.2 ?_ ?_ ?_
        · rintro p _ ⟨w, hw, rfl⟩
          refine ⟨Submodule.mem_iSup_of_mem p (Submodule.mem_map_of_mem hw), ?_⟩
          have hmem : DirectSum.lof k ℕ (GrPiece (altWordFil F₁ F₂ p.2 p.1)) n
              (Submodule.Quotient.mk ⟨w, hw⟩) ∈
              degSub (k := k) (GrPiece (altWordFil F₁ F₂ p.2 p.1)) n :=
            ⟨_, rfl⟩
          rw [← altWordGrMap_degSub hF₁ hF₂ p.2 p.1 n] at hmem
          obtain ⟨u, hu, heq⟩ := hmem
          refine ⟨DirectSum.lof k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) p u,
            Submodule.mem_iSup_of_mem p (Submodule.mem_map_of_mem hu), ?_⟩
          simp only [altProdGrMap, DirectSum.toModule_lof, LinearMap.comp_apply, heq,
            grMapOfFilMap_lof_mk]
        · refine ⟨Submodule.zero_mem _, ?_⟩
          have h0 : (⟨0, Submodule.zero_mem _⟩ : altProdTensorFil F₁ F₂ n) = 0 := rfl
          rw [h0, Submodule.Quotient.mk_zero, map_zero]
          exact Submodule.zero_mem _
        · rintro a b ⟨ha, hma⟩ ⟨hb, hmb⟩
          refine ⟨Submodule.add_mem _ ha hb, ?_⟩
          have hadd : (⟨a + b, Submodule.add_mem _ ha hb⟩ : altProdTensorFil F₁ F₂ n) =
              ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
          rw [hadd, Submodule.Quotient.mk_add, map_add]
          exact Submodule.add_mem _ hma hmb
      obtain ⟨_, h⟩ := hkey
      exact h
  have hsurj : Function.Surjective (altProdGrMap F₁ F₂) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y₁ y₂ hy₁ hy₂ =>
      obtain ⟨x₁, rfl⟩ := hy₁
      obtain ⟨x₂, rfl⟩ := hy₂
      exact ⟨x₁ + x₂, map_add _ _ _⟩
    | of n g =>
      rw [← DirectSum.lof_eq_of k]
      have hmem : DirectSum.lof k ℕ (GrPiece (altProdTensorFil F₁ F₂)) n g ∈
          degSub (k := k) (GrPiece (altProdTensorFil F₁ F₂)) n := ⟨g, rfl⟩
      rw [← hdeg n] at hmem
      obtain ⟨x, _, hx⟩ := hmem
      exact ⟨x, hx⟩
  exact ⟨⟨hinj, hsurj⟩, hdeg⟩

set_option maxHeartbeats 600000 in
lemma factorGrId_comul_false {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (hF₁ : IsAdmissibleFiltration F₁) (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁)
    (hF₂ : IsAdmissibleFiltration F₂) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂)
    (c : AltWord k (Gr F₁) (Gr F₂) false 0) :
    tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) false)
        (fun p => factorSub (F₁ p) (F₂ p) false)
      (TensorProduct.map (factorGrId F₁ F₂ false) (factorGrId F₁ F₂ false)
        (factorComul (grComul Δ₁ F₁ hF₁ hΔ₁) (grComul Δ₂ F₂ hF₂ hΔ₂) false c)) =
    grMapOfFilMap (factorComul Δ₁ Δ₂ false) (fun p => factorSub (F₁ p) (F₂ p) false)
      (tensorFil (fun p => factorSub (F₁ p) (F₂ p) false) (fun p => factorSub (F₁ p) (F₂ p) false))
      (isCoalgebraFiltration_factorComul hΔ₁ hΔ₂ false)
      (factorGrId F₁ F₂ false c) := by
  let e1 : C₁ →ₗ[k] AltWord k C₁ C₂ false 0 :=
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he1 : ∀ n, (F₁ n).map e1 ≤ factorSub (F₁ n) (F₂ n) false := by
    rintro n _ ⟨x, hx, rfl⟩; exact hx
  let i1 : AltWord k (Gr F₁) (Gr F₂) false 0 →ₗ[k] Gr F₁ :=
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hfg : grMapOfFilMap e1 F₁ (fun p => factorSub (F₁ p) (F₂ p) false) he1 ∘ₗ i1 =
      factorGrId F₁ F₂ false := by
    refine LinearMap.ext fun z => ?_
    change grMapOfFilMap e1 F₁ (fun p => factorSub (F₁ p) (F₂ p) false) he1 (i1 z) =
      factorGrId F₁ F₂ false z
    have hzi : ∀ a : Gr F₁,
        grMapOfFilMap e1 F₁ (fun p => factorSub (F₁ p) (F₂ p) false) he1 a =
        factorGrId F₁ F₂ false a := by
      intro a
      induction a using DirectSum.induction_on with
      | zero => rw [LinearMap.map_zero]; rfl
      | add a₁ a₂ h₁ h₂ => rw [LinearMap.map_add, h₁, h₂]; rfl
      | of n g =>
        rw [← DirectSum.lof_eq_of k]
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
        rw [grMapOfFilMap_lof_mk]
        rfl
    exact hzi (i1 z)
  have hmap_comp :
      TensorProduct.map (factorGrId F₁ F₂ false) (factorGrId F₁ F₂ false) =
      TensorProduct.map
        (grMapOfFilMap e1 F₁ (fun p => factorSub (F₁ p) (F₂ p) false) he1)
        (grMapOfFilMap e1 F₁ (fun p => factorSub (F₁ p) (F₂ p) false) he1) ∘ₗ
      TensorProduct.map i1 i1 := by
    rw [← hfg, TensorProduct.map_comp]
  have hi1_map :
      TensorProduct.map i1 i1
        (factorComul (grComul Δ₁ F₁ hF₁ hΔ₁) (grComul Δ₂ F₂ hF₂ hΔ₂) false c) =
      grComul Δ₁ F₁ hF₁ hΔ₁ (i1 c) := by
    have h1 : TensorProduct.map i1 i1 =
        (LinearMap.id : Gr F₁ ⊗[k] Gr F₁ →ₗ[k] Gr F₁ ⊗[k] Gr F₁) := TensorProduct.map_id
    exact LinearMap.congr_fun h1 (grComul Δ₁ F₁ hF₁ hΔ₁ (i1 c))
  rw [hmap_comp, LinearMap.comp_apply, hi1_map,
    ← LinearMap.comp_apply (tensorGrToGrTensor _ _),
    tensorGrToGrTensor_natural e1 e1 F₁ _ F₁ _ he1 he1,
    LinearMap.comp_apply,
    ← LinearMap.comp_apply (tensorGrToGrTensor F₁ F₁),
    tensorGrToGrTensor_comp_grComul Δ₁ F₁ hF₁ hΔ₁, ← hfg, LinearMap.comp_apply]
  generalize i1 c = a
  induction a using DirectSum.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add a₁ a₂ h₁ h₂ => simp only [LinearMap.map_add, h₁, h₂]
  | of n g =>
    rw [← DirectSum.lof_eq_of k]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    rw [grMapOfFilMap_lof_mk Δ₁ F₁ (tensorFil F₁ F₁) hΔ₁, grMapOfFilMap_lof_mk,
      grMapOfFilMap_lof_mk,
      grMapOfFilMap_lof_mk (factorComul Δ₁ Δ₂ false) (fun p => factorSub (F₁ p) (F₂ p) false)
        (tensorFil (fun p => factorSub (F₁ p) (F₂ p) false) (fun p => factorSub (F₁ p) (F₂ p) false))
        (isCoalgebraFiltration_factorComul hΔ₁ hΔ₂ false)]
    have hΔeq : TensorProduct.map e1 e1 (Δ₁ x.1) = factorComul Δ₁ Δ₂ false (e1 x.1) := by
      change TensorProduct.map e1 e1 (Δ₁ x.1) = Δ₁ x.1
      generalize Δ₁ x.1 = t
      induction t using TensorProduct.induction_on with
      | zero => exact LinearMap.map_zero _
      | add t₁ t₂ h₁ h₂ => rw [LinearMap.map_add, h₁, h₂]; rfl
      | tmul u v => rw [TensorProduct.map_tmul]; rfl
    refine gr_lof_mk_eq_of_eq
      (tensorFil (fun p => factorSub (F₁ p) (F₂ p) false) (fun p => factorSub (F₁ p) (F₂ p) false))
      rfl _ _ ?_
    exact hΔeq

set_option maxHeartbeats 600000 in
lemma factorGrId_comul_true {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (hF₁ : IsAdmissibleFiltration F₁) (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁)
    (hF₂ : IsAdmissibleFiltration F₂) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂)
    (c : AltWord k (Gr F₁) (Gr F₂) true 0) :
    tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) true)
        (fun p => factorSub (F₁ p) (F₂ p) true)
      (TensorProduct.map (factorGrId F₁ F₂ true) (factorGrId F₁ F₂ true)
        (factorComul (grComul Δ₁ F₁ hF₁ hΔ₁) (grComul Δ₂ F₂ hF₂ hΔ₂) true c)) =
    grMapOfFilMap (factorComul Δ₁ Δ₂ true) (fun p => factorSub (F₁ p) (F₂ p) true)
      (tensorFil (fun p => factorSub (F₁ p) (F₂ p) true) (fun p => factorSub (F₁ p) (F₂ p) true))
      (isCoalgebraFiltration_factorComul hΔ₁ hΔ₂ true)
      (factorGrId F₁ F₂ true c) := by
  let e2 : C₂ →ₗ[k] AltWord k C₁ C₂ true 0 :=
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he2 : ∀ n, (F₂ n).map e2 ≤ factorSub (F₁ n) (F₂ n) true := by
    rintro n _ ⟨x, hx, rfl⟩; exact hx
  let i2 : AltWord k (Gr F₁) (Gr F₂) true 0 →ₗ[k] Gr F₂ :=
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hfg : grMapOfFilMap e2 F₂ (fun p => factorSub (F₁ p) (F₂ p) true) he2 ∘ₗ i2 =
      factorGrId F₁ F₂ true := by
    refine LinearMap.ext fun z => ?_
    change grMapOfFilMap e2 F₂ (fun p => factorSub (F₁ p) (F₂ p) true) he2 (i2 z) =
      factorGrId F₁ F₂ true z
    have hzi : ∀ a : Gr F₂,
        grMapOfFilMap e2 F₂ (fun p => factorSub (F₁ p) (F₂ p) true) he2 a =
        factorGrId F₁ F₂ true a := by
      intro a
      induction a using DirectSum.induction_on with
      | zero => rw [LinearMap.map_zero]; rfl
      | add a₁ a₂ h₁ h₂ => rw [LinearMap.map_add, h₁, h₂]; rfl
      | of n g =>
        rw [← DirectSum.lof_eq_of k]
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
        rw [grMapOfFilMap_lof_mk]
        rfl
    exact hzi (i2 z)
  have hmap_comp :
      TensorProduct.map (factorGrId F₁ F₂ true) (factorGrId F₁ F₂ true) =
      TensorProduct.map
        (grMapOfFilMap e2 F₂ (fun p => factorSub (F₁ p) (F₂ p) true) he2)
        (grMapOfFilMap e2 F₂ (fun p => factorSub (F₁ p) (F₂ p) true) he2) ∘ₗ
      TensorProduct.map i2 i2 := by
    rw [← hfg, TensorProduct.map_comp]
  have hi2_map :
      TensorProduct.map i2 i2
        (factorComul (grComul Δ₁ F₁ hF₁ hΔ₁) (grComul Δ₂ F₂ hF₂ hΔ₂) true c) =
      grComul Δ₂ F₂ hF₂ hΔ₂ (i2 c) := by
    have h1 : TensorProduct.map i2 i2 =
        (LinearMap.id : Gr F₂ ⊗[k] Gr F₂ →ₗ[k] Gr F₂ ⊗[k] Gr F₂) := TensorProduct.map_id
    exact LinearMap.congr_fun h1 (grComul Δ₂ F₂ hF₂ hΔ₂ (i2 c))
  rw [hmap_comp, LinearMap.comp_apply, hi2_map,
    ← LinearMap.comp_apply (tensorGrToGrTensor _ _),
    tensorGrToGrTensor_natural e2 e2 F₂ _ F₂ _ he2 he2,
    LinearMap.comp_apply,
    ← LinearMap.comp_apply (tensorGrToGrTensor F₂ F₂),
    tensorGrToGrTensor_comp_grComul Δ₂ F₂ hF₂ hΔ₂, ← hfg, LinearMap.comp_apply]
  generalize i2 c = a
  induction a using DirectSum.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add a₁ a₂ h₁ h₂ => simp only [LinearMap.map_add, h₁, h₂]
  | of n g =>
    rw [← DirectSum.lof_eq_of k]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    rw [grMapOfFilMap_lof_mk Δ₂ F₂ (tensorFil F₂ F₂) hΔ₂, grMapOfFilMap_lof_mk,
      grMapOfFilMap_lof_mk,
      grMapOfFilMap_lof_mk (factorComul Δ₁ Δ₂ true) (fun p => factorSub (F₁ p) (F₂ p) true)
        (tensorFil (fun p => factorSub (F₁ p) (F₂ p) true) (fun p => factorSub (F₁ p) (F₂ p) true))
        (isCoalgebraFiltration_factorComul hΔ₁ hΔ₂ true)]
    have hΔeq : TensorProduct.map e2 e2 (Δ₂ x.1) = factorComul Δ₁ Δ₂ true (e2 x.1) := by
      change TensorProduct.map e2 e2 (Δ₂ x.1) = Δ₂ x.1
      generalize Δ₂ x.1 = t
      induction t using TensorProduct.induction_on with
      | zero => exact LinearMap.map_zero _
      | add t₁ t₂ h₁ h₂ => rw [LinearMap.map_add, h₁, h₂]; rfl
      | tmul u v => rw [TensorProduct.map_tmul]; rfl
    refine gr_lof_mk_eq_of_eq
      (tensorFil (fun p => factorSub (F₁ p) (F₂ p) true) (fun p => factorSub (F₁ p) (F₂ p) true))
      rfl _ _ ?_
    exact hΔeq

lemma factorGrId_comul_apply {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (hF₁ : IsAdmissibleFiltration F₁) (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁)
    (hF₂ : IsAdmissibleFiltration F₂) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂)
    (b : Bool) (c : AltWord k (Gr F₁) (Gr F₂) b 0) :
    tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) b)
        (fun p => factorSub (F₁ p) (F₂ p) b)
      (TensorProduct.map (factorGrId F₁ F₂ b) (factorGrId F₁ F₂ b)
        (factorComul (grComul Δ₁ F₁ hF₁ hΔ₁) (grComul Δ₂ F₂ hF₂ hΔ₂) b c)) =
    grMapOfFilMap (factorComul Δ₁ Δ₂ b) (fun p => factorSub (F₁ p) (F₂ p) b)
      (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (fun p => factorSub (F₁ p) (F₂ p) b))
      (isCoalgebraFiltration_factorComul hΔ₁ hΔ₂ b)
      (factorGrId F₁ F₂ b c) := by
  cases b
  · exact factorGrId_comul_false Δ₁ Δ₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂ c
  · exact factorGrId_comul_true Δ₁ Δ₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂ c

set_option maxHeartbeats 600000 in
lemma altWordGrMap_comul_zero {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (hF₁ : IsAdmissibleFiltration F₁) (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁)
    (hF₂ : IsAdmissibleFiltration F₂) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂)
    (b : Bool) (c : AltWord k (Gr F₁) (Gr F₂) b 0) :
    tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
      (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
        (altWordComul (grComul Δ₁ F₁ hF₁ hΔ₁) (grComul Δ₂ F₂ hF₂ hΔ₂) 0 b c)) =
    grMapOfFilMap (altWordComul Δ₁ Δ₂ 0 b) (altWordFil F₁ F₂ 0 b)
      (tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂))
      (altWordComul_fil hΔ₁ hΔ₂ 0 b)
      (altWordGrMap F₁ F₂ 0 b c) := by
  set ΔGr₁ := grComul Δ₁ F₁ hF₁ hΔ₁
  set ΔGr₂ := grComul Δ₂ F₂ hF₂ hΔ₂
  have hfac := factorGrId_comul_apply Δ₁ Δ₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂
  set s0Gr : AltWord k (Gr F₁) (Gr F₂) b 0 →ₗ[k] AltStart k (Gr F₁) (Gr F₂) b :=
    DirectSum.lof k ℕ (AltWord k (Gr F₁) (Gr F₂) b) 0
  set p0Gr : AltWord k (Gr F₁) (Gr F₂) b 0 →ₗ[k] AltProd k (Gr F₁) (Gr F₂) :=
    DirectSum.lof k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) (b, 0)
  set s0 : AltWord k C₁ C₂ b 0 →ₗ[k] AltStart k C₁ C₂ b :=
    DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0
  set p0 : AltWord k C₁ C₂ b 0 →ₗ[k] AltProd k C₁ C₂ :=
    DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (b, 0)
  have h0step : ∀ t : AltWord k (Gr F₁) (Gr F₂) b 0 ⊗[k] AltWord k (Gr F₁) (Gr F₂) b 0,
      tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
        (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
          (TensorProduct.map s0Gr p0Gr t)) =
      grMapOfFilMap (TensorProduct.map s0 p0)
        (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (fun p => factorSub (F₁ p) (F₂ p) b))
        (tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂))
        (map_tensorFil_le s0 p0 (fun p => le_iSup_of_le 0 le_rfl)
          (fun q => le_iSup_of_le (b, 0) le_rfl))
        (tensorGrToGrTensor (fun p => factorSub (F₁ p) (F₂ p) b)
          (fun p => factorSub (F₁ p) (F₂ p) b)
          (TensorProduct.map (factorGrId F₁ F₂ b) (factorGrId F₁ F₂ b) t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul c₁ c₂ =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
      dsimp only [s0Gr, p0Gr]
      rw [altStartGrMap_lof, altProdGrMap_lof]
      change tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
          (grMapOfFilMap s0 (altWordFil F₁ F₂ 0 b) (altStartTensorFil F₁ F₂ b)
              (altWordFil_map_lof_le_altStartTensorFil F₁ F₂ b 0)
              (grWordEquiv0 F₁ F₂ b (factorGrId F₁ F₂ b c₁)) ⊗ₜ[k]
            grMapOfFilMap p0 (altWordFil F₁ F₂ 0 b) (altProdTensorFil F₁ F₂)
              (altWordFil_map_lof_le_altProdTensorFil F₁ F₂ (b, 0))
              (grWordEquiv0 F₁ F₂ b (factorGrId F₁ F₂ b c₂))) = _
      generalize factorGrId F₁ F₂ b c₁ = a₁
      generalize factorGrId F₁ F₂ b c₂ = a₂
      induction a₁ using DirectSum.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, LinearMap.map_zero, LinearEquiv.map_zero]
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [TensorProduct.add_tmul, LinearMap.map_add, LinearEquiv.map_add, hu₁, hu₂]
      | of p a₁ =>
        induction a₂ using DirectSum.induction_on with
        | zero => simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
        | add v₁ v₂ hv₁ hv₂ =>
          simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, hv₁, hv₂]
        | of q a₂ =>
          rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
          obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a₁
          obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ a₂
          simp only [grWordEquiv0_lof_mk, grMapOfFilMap_lof_mk, tensorGrToGrTensor_lof_tmul,
            TensorProduct.map_tmul]
  rw [altWordComul_zero_apply]
  change tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
      (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
        (TensorProduct.map s0Gr p0Gr (factorComul ΔGr₁ ΔGr₂ b c))) = _
  rw [h0step (factorComul ΔGr₁ ΔGr₂ b c), hfac b c]
  change grMapOfFilMap (TensorProduct.map s0 p0) _ _ _
      (grMapOfFilMap (factorComul Δ₁ Δ₂ b) _ _ _ (factorGrId F₁ F₂ b c)) =
    grMapOfFilMap (altWordComul Δ₁ Δ₂ 0 b) _ _ _ (factorGrId F₁ F₂ b c)
  generalize factorGrId F₁ F₂ b c = a
  induction a using DirectSum.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add a₁ a₂ h₁ h₂ => simp only [LinearMap.map_add, h₁, h₂]
  | of n g =>
    rw [← DirectSum.lof_eq_of k]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    erw [grMapOfFilMap_lof_mk, grMapOfFilMap_lof_mk, grMapOfFilMap_lof_mk]
    rfl

set_option maxHeartbeats 1200000 in
lemma altWordGrMap_comul_apply {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (hF₁ : IsAdmissibleFiltration F₁) (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁)
    (hF₂ : IsAdmissibleFiltration F₂) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂) :
    ∀ (m : ℕ) (b : Bool) (w : AltWord k (Gr F₁) (Gr F₂) b m),
      tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
        (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
          (altWordComul (grComul Δ₁ F₁ hF₁ hΔ₁) (grComul Δ₂ F₂ hF₂ hΔ₂) m b w)) =
      grMapOfFilMap (altWordComul Δ₁ Δ₂ m b) (altWordFil F₁ F₂ m b)
        (tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂))
        (altWordComul_fil hΔ₁ hΔ₂ m b)
        (altWordGrMap F₁ F₂ m b w) := by
  set ΔGr₁ := grComul Δ₁ F₁ hF₁ hΔ₁
  set ΔGr₂ := grComul Δ₂ F₂ hF₂ hΔ₂
  have hfac := factorGrId_comul_apply Δ₁ Δ₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂
  intro m
  induction m with
  | zero => exact altWordGrMap_comul_zero Δ₁ Δ₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂
  | succ m ih =>
    intro b
    let e0 := LinearEquiv.ofBijective (factorGrId F₁ F₂ b)
      (by cases b <;> exact Function.bijective_id)
    let em := LinearEquiv.ofBijective (altWordGrMap F₁ F₂ m (!b))
      (altWordGrMap_bijective hF₁ hF₂ m (!b))
    have he0 : ∀ a, factorGrId F₁ F₂ b (e0.symm a) = a := fun a => e0.apply_symm_apply a
    have hem : ∀ y, altWordGrMap F₁ F₂ m (!b) (em.symm y) = y := fun y => em.apply_symm_apply y
    set s0Gr : AltWord k (Gr F₁) (Gr F₂) b 0 →ₗ[k] AltStart k (Gr F₁) (Gr F₂) b :=
      DirectSum.lof k ℕ (AltWord k (Gr F₁) (Gr F₂) b) 0
    set lTailGr : AltWord k (Gr F₁) (Gr F₂) (!b) m →ₗ[k] AltProd k (Gr F₁) (Gr F₂) :=
      DirectSum.lof k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) (!b, m)
    set lWholeGr : AltWord k (Gr F₁) (Gr F₂) b 0 ⊗[k] AltWord k (Gr F₁) (Gr F₂) (!b) m →ₗ[k]
        AltProd k (Gr F₁) (Gr F₂) :=
      DirectSum.lof k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) (b, m + 1) ∘ₗ
        (wordEquiv b m).toLinearMap
    set s0 : AltWord k C₁ C₂ b 0 →ₗ[k] AltStart k C₁ C₂ b :=
      DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0
    set lTail : AltWord k C₁ C₂ (!b) m →ₗ[k] AltProd k C₁ C₂ :=
      DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (!b, m)
    set lWhole : AltWord k C₁ C₂ b 0 ⊗[k] AltWord k C₁ C₂ (!b) m →ₗ[k] AltProd k C₁ C₂ :=
      DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (b, m + 1) ∘ₗ
        (wordEquiv b m).toLinearMap
    have hT2_fil : ∀ n,
        (tensorFil (tensorFil (fun r => factorSub (F₁ r) (F₂ r) b)
            (fun r => factorSub (F₁ r) (F₂ r) b)) (altWordFil F₁ F₂ m (!b)) n).map
          (TensorProduct.map s0 lWhole ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap) ≤
        tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) n := by
      intro n
      rw [Submodule.map_comp]
      have h2b := assoc_tensorFil_le (fun r => factorSub (F₁ r) (F₂ r) b)
        (fun r => factorSub (F₁ r) (F₂ r) b) (altWordFil F₁ F₂ m (!b)) n
      have hf0 : ∀ r, (factorSub (F₁ r) (F₂ r) b).map s0 ≤ altStartTensorFil F₁ F₂ b r :=
        fun r => le_iSup_of_le (0 : ℕ) le_rfl
      have hfw : ∀ r, (tensorFil (fun p => factorSub (F₁ p) (F₂ p) b)
            (altWordFil F₁ F₂ m (!b)) r).map lWhole ≤ altProdTensorFil F₁ F₂ r := fun r => by
        rintro _ ⟨u, hu, rfl⟩
        exact Submodule.mem_iSup_of_mem (b, m + 1) (Submodule.mem_map_of_mem hu)
      have h2c : (tensorFil (fun r => factorSub (F₁ r) (F₂ r) b)
            (tensorFil (fun r => factorSub (F₁ r) (F₂ r) b) (altWordFil F₁ F₂ m (!b))) n).map
          (TensorProduct.map s0 lWhole) ≤
          tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) n :=
        map_tensorFil_le s0 lWhole hf0 hfw n
      exact le_trans (Submodule.map_mono h2b) h2c
    have hT3_fil : ∀ n,
        (tensorFil (fun r => factorSub (F₁ r) (F₂ r) b)
          (tensorFil (altStartTensorFil F₁ F₂ (!b)) (altProdTensorFil F₁ F₂)) n).map
          ((prependStart b).rTensor (AltProd k C₁ C₂) ∘ₗ
            (TensorProduct.assoc k _ _ _).symm.toLinearMap) ≤
        tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) n := by
      intro n
      rw [Submodule.map_comp]
      have h3b := assoc_symm_tensorFil_le (fun r => factorSub (F₁ r) (F₂ r) b)
        (altStartTensorFil F₁ F₂ (!b)) (altProdTensorFil F₁ F₂) n
      have h3c : (tensorFil (tensorFil (fun r => factorSub (F₁ r) (F₂ r) b)
            (altStartTensorFil F₁ F₂ (!b))) (altProdTensorFil F₁ F₂) n).map
          ((prependStart b).rTensor (AltProd k C₁ C₂)) ≤
          tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) n :=
        map_tensorFil_le (prependStart b) LinearMap.id (prependStart_fil F₁ F₂ b)
          (fun r => by rw [Submodule.map_id]) n
      exact le_trans (Submodule.map_mono h3b) h3c
    intro cw
    obtain ⟨t, rfl⟩ := (wordEquiv b m).surjective cw
    induction t using TensorProduct.induction_on with
    | zero => simp only [LinearEquiv.map_zero, LinearMap.map_zero]
    | add u₁ u₂ h₁ h₂ => simp only [LinearEquiv.map_add, LinearMap.map_add, h₁, h₂]
    | tmul c w =>
      change tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
          (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
            (altWordComul ΔGr₁ ΔGr₂ (m + 1) b (wordCons c w))) =
        grMapOfFilMap (altWordComul Δ₁ Δ₂ (m + 1) b) (altWordFil F₁ F₂ (m + 1) b)
          (tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂))
          (altWordComul_fil hΔ₁ hΔ₂ (m + 1) b)
          (altWordGrMap F₁ F₂ (m + 1) b (wordCons c w))
      obtain ⟨a, rfl⟩ := e0.symm.surjective c
      obtain ⟨y, rfl⟩ := em.symm.surjective w
      induction a using DirectSum.induction_on with
      | zero =>
        have hz : wordCons (e0.symm 0) (em.symm y) = 0 := by
          simp only [wordCons, LinearEquiv.map_zero, TensorProduct.zero_tmul]
        rw [hz]
        simp only [LinearMap.map_zero]
      | add a₁ a₂ ha₁ ha₂ =>
        have hadd : wordCons (e0.symm (a₁ + a₂)) (em.symm y) =
            wordCons (e0.symm a₁) (em.symm y) + wordCons (e0.symm a₂) (em.symm y) := by
          simp only [wordCons, LinearEquiv.map_add, TensorProduct.add_tmul]
        rw [hadd]
        simp only [LinearMap.map_add, ha₁, ha₂]
      | of p a =>
        induction y using DirectSum.induction_on with
        | zero =>
          have hz : wordCons (e0.symm (DirectSum.of _ p a)) (em.symm 0) = 0 := by
            simp only [wordCons, LinearEquiv.map_zero, TensorProduct.tmul_zero]
          rw [hz]
          simp only [LinearMap.map_zero]
        | add y₁ y₂ hy₁ hy₂ =>
          have hadd : wordCons (e0.symm (DirectSum.of _ p a)) (em.symm (y₁ + y₂)) =
              wordCons (e0.symm (DirectSum.of _ p a)) (em.symm y₁) +
              wordCons (e0.symm (DirectSum.of _ p a)) (em.symm y₂) := by
            simp only [wordCons, LinearEquiv.map_add, TensorProduct.tmul_add]
          rw [hadd]
          simp only [LinearMap.map_add, hy₁, hy₂]
        | of q y =>
          rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          set gx := DirectSum.lof k ℕ (GrPiece (fun r => factorSub (F₁ r) (F₂ r) b)) p
            (Submodule.Quotient.mk x)
          set gv := DirectSum.lof k ℕ (GrPiece (altWordFil F₁ F₂ m (!b))) q
            (Submodule.Quotient.mk v)
          -- Helper for Term 2
          have hT2_aux : ∀ t : AltWord k (Gr F₁) (Gr F₂) b 0 ⊗[k] AltWord k (Gr F₁) (Gr F₂) b 0,
              tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
                (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
                  (TensorProduct.map s0Gr lWholeGr
                    ((TensorProduct.assoc k _ _ _).toLinearMap (t ⊗ₜ[k] em.symm gv)))) =
              grMapOfFilMap (TensorProduct.map s0 lWhole ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap)
                (tensorFil (tensorFil (fun r => factorSub (F₁ r) (F₂ r) b)
                    (fun r => factorSub (F₁ r) (F₂ r) b)) (altWordFil F₁ F₂ m (!b)))
                (tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂))
                hT2_fil
                (tensorGrToGrTensor _ _
                  (tensorGrToGrTensor _ _
                    (TensorProduct.map (factorGrId F₁ F₂ b) (factorGrId F₁ F₂ b) t) ⊗ₜ[k]
                    gv)) := by
            intro t
            induction t using TensorProduct.induction_on with
            | zero =>
              simp only [TensorProduct.zero_tmul, LinearMap.map_zero]
            | add t₁ t₂ h₁ h₂ =>
              simp only [TensorProduct.add_tmul, LinearMap.map_add, h₁, h₂]
            | tmul c₁ c₂ =>
              obtain ⟨a₁, rfl⟩ := e0.symm.surjective c₁
              obtain ⟨a₂, rfl⟩ := e0.symm.surjective c₂
              induction a₁ using DirectSum.induction_on with
              | zero =>
                simp only [LinearEquiv.map_zero, TensorProduct.zero_tmul, LinearMap.map_zero]
              | add u₁ u₂ hu₁ hu₂ =>
                simp only [LinearEquiv.map_add, TensorProduct.add_tmul, LinearMap.map_add, hu₁, hu₂]
              | of p₁ a₁ =>
                induction a₂ using DirectSum.induction_on with
                | zero =>
                  simp only [LinearEquiv.map_zero, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
                    LinearMap.map_zero]
                | add v₁ v₂ hv₁ hv₂ =>
                  simp only [LinearEquiv.map_add, TensorProduct.tmul_add, TensorProduct.add_tmul,
                    LinearMap.map_add, hv₁, hv₂]
                | of p₂ a₂ =>
                  rw [← DirectSum.lof_eq_of k, ← DirectSum.lof_eq_of k]
                  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ a₁
                  obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ a₂
                  simp only [LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
                    s0Gr, lWholeGr, LinearMap.comp_apply]
                  rw [altStartGrMap_lof, altProdGrMap_lof]
                  change tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
                    (grMapOfFilMap s0 (altWordFil F₁ F₂ 0 b) (altStartTensorFil F₁ F₂ b)
                        (altWordFil_map_lof_le_altStartTensorFil F₁ F₂ b 0)
                        (grWordEquiv0 F₁ F₂ b (factorGrId F₁ F₂ b (e0.symm _))) ⊗ₜ[k]
                      grMapOfFilMap
                        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (b, m + 1))
                        (altWordFil F₁ F₂ (m + 1) b) (altProdTensorFil F₁ F₂)
                        (altWordFil_map_lof_le_altProdTensorFil F₁ F₂ (b, m + 1))
                        (altWordGrMap F₁ F₂ (m + 1) b (wordCons (e0.symm _) (em.symm gv)))) = _
                  rw [altWordGrMap_succ_wordCons, he0, he0, hem]
                  simp only [gv, grWordEquiv0_lof_mk, grWordEquiv_lof_mk,
                    tensorGrToGrTensor_lof_tmul, grMapOfFilMap_lof_mk, LinearMap.comp_apply,
                    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.map_tmul]
                  exact gr_lof_mk_eq_of_eq _ (Nat.add_assoc p₁ p₂ q).symm _ _ rfl
          -- Assemble all 3 terms!
          have hLHS1 :
              tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
                (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
                  (s0Gr (e0.symm gx) ⊗ₜ[k] lTailGr (em.symm gv))) =
              grTensorLof (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) (p + q)
                (Submodule.Quotient.mk ⟨s0 x.1 ⊗ₜ[k] lTail v.1,
                  Submodule.mem_iSup_of_mem p <| Submodule.mem_iSup_of_mem q <|
                    Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub
                      (Submodule.mem_iSup_of_mem 0 (Submodule.mem_map_of_mem x.2))
                      (Submodule.mem_iSup_of_mem (!b, m) (Submodule.mem_map_of_mem v.2)))⟩) := by
            rw [TensorProduct.map_tmul]
            dsimp only [s0Gr, lTailGr]
            rw [altStartGrMap_lof, altProdGrMap_lof]
            change tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
              (grMapOfFilMap s0 (altWordFil F₁ F₂ 0 b) (altStartTensorFil F₁ F₂ b)
                  (altWordFil_map_lof_le_altStartTensorFil F₁ F₂ b 0)
                  (grWordEquiv0 F₁ F₂ b (factorGrId F₁ F₂ b (e0.symm gx))) ⊗ₜ[k]
                grMapOfFilMap lTail (altWordFil F₁ F₂ m (!b)) (altProdTensorFil F₁ F₂)
                  (altWordFil_map_lof_le_altProdTensorFil F₁ F₂ (!b, m))
                  (altWordGrMap F₁ F₂ m (!b) (em.symm gv))) = _
            rw [he0, hem]
            simp only [gx, gv, grWordEquiv0_lof_mk, grMapOfFilMap_lof_mk,
              tensorGrToGrTensor_lof_tmul]
            rfl
          have hLHS2 :
              tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
                (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
                  (TensorProduct.map s0Gr lWholeGr
                    ((TensorProduct.assoc k _ _ _).toLinearMap
                      (factorComul ΔGr₁ ΔGr₂ b (e0.symm gx) ⊗ₜ[k] em.symm gv)))) =
              grTensorLof (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) (p + q)
                (Submodule.Quotient.mk ⟨(TensorProduct.map s0 lWhole ∘ₗ
                  (TensorProduct.assoc k _ _ _).toLinearMap) (factorComul Δ₁ Δ₂ b x.1 ⊗ₜ[k] v.1),
                  hT2_fil (p + q) (Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem p <|
                    Submodule.mem_iSup_of_mem q <| Submodule.mem_iSup_of_mem rfl
                      (tmul_mem_tensorSub
                        (isCoalgebraFiltration_factorComul hΔ₁ hΔ₂ b p
                          (Submodule.mem_map_of_mem x.2)) v.2)))⟩) := by
            rw [hT2_aux (factorComul ΔGr₁ ΔGr₂ b (e0.symm gx)), hfac b (e0.symm gx), he0]
            dsimp only [gx, gv]
            erw [grMapOfFilMap_lof_mk, tensorGrToGrTensor_lof_tmul, grMapOfFilMap_lof_mk]
            rfl
          have hT3_prep : ∀ r : AltStart k (Gr F₁) (Gr F₂) (!b) ⊗[k] AltProd k (Gr F₁) (Gr F₂),
              TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
                ((prependStart b).rTensor _
                  ((TensorProduct.assoc k _ _ _).symm.toLinearMap (e0.symm gx ⊗ₜ[k] r))) =
              TensorProduct.map
                (grMapOfFilMap (prependStart b)
                  (tensorFil (fun s => factorSub (F₁ s) (F₂ s) b) (altStartTensorFil F₁ F₂ (!b)))
                  (altStartTensorFil F₁ F₂ b) (prependStart_fil F₁ F₂ b))
                (grMapOfFilMap (LinearMap.id : AltProd k C₁ C₂ →ₗ[k] _)
                  (altProdTensorFil F₁ F₂) (altProdTensorFil F₁ F₂)
                  (fun s => by rw [Submodule.map_id]))
                ((tensorGrToGrTensor (fun s => factorSub (F₁ s) (F₂ s) b)
                    (altStartTensorFil F₁ F₂ (!b))).rTensor (Gr (altProdTensorFil F₁ F₂))
                  ((TensorProduct.assoc k _ _ _).symm
                    (gx ⊗ₜ[k] TensorProduct.map (altStartGrMap F₁ F₂ (!b)) (altProdGrMap F₁ F₂) r))) := by
            intro r
            induction r using TensorProduct.induction_on with
            | zero =>
              simp only [TensorProduct.tmul_zero, LinearMap.map_zero, LinearEquiv.map_zero]
            | add r₁ r₂ h₁ h₂ =>
              simp only [TensorProduct.tmul_add, LinearMap.map_add, LinearEquiv.map_add, h₁, h₂]
            | tmul u u' =>
              simp only [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
                LinearMap.rTensor_tmul, TensorProduct.map_tmul]
              rw [altStartGrMap_prependStart_apply, he0, grMapOfFilMap_id, LinearMap.id_apply]
          have hLHS3 :
              tensorGrToGrTensor (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂)
                (TensorProduct.map (altStartGrMap F₁ F₂ b) (altProdGrMap F₁ F₂)
                  ((prependStart b).rTensor _
                    ((TensorProduct.assoc k _ _ _).symm.toLinearMap
                      (e0.symm gx ⊗ₜ[k] altWordComul ΔGr₁ ΔGr₂ m (!b) (em.symm gv))))) =
              grTensorLof (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) (p + q)
                (Submodule.Quotient.mk ⟨((prependStart b).rTensor _ ∘ₗ
                  (TensorProduct.assoc k _ _ _).symm.toLinearMap)
                    (x.1 ⊗ₜ[k] altWordComul Δ₁ Δ₂ m (!b) v.1),
                  hT3_fil (p + q) (Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem p <|
                    Submodule.mem_iSup_of_mem q <| Submodule.mem_iSup_of_mem rfl
                      (tmul_mem_tensorSub x.2
                        (altWordComul_fil hΔ₁ hΔ₂ m (!b) q (Submodule.mem_map_of_mem v.2)))))⟩) := by
            rw [hT3_prep (altWordComul ΔGr₁ ΔGr₂ m (!b) (em.symm gv)),
              ← LinearMap.comp_apply (tensorGrToGrTensor (altStartTensorFil F₁ F₂ b)
                (altProdTensorFil F₁ F₂)),
              tensorGrToGrTensor_natural (prependStart b) (LinearMap.id : AltProd k C₁ C₂ →ₗ[k] _)
                (tensorFil (fun s => factorSub (F₁ s) (F₂ s) b) (altStartTensorFil F₁ F₂ (!b)))
                (altStartTensorFil F₁ F₂ b)
                (altProdTensorFil F₁ F₂) (altProdTensorFil F₁ F₂)
                (prependStart_fil F₁ F₂ b) (fun s => by rw [Submodule.map_id]),
              LinearMap.comp_apply,
              ← tensorGrToGrTensor_assoc_symm_apply
                (fun s => factorSub (F₁ s) (F₂ s) b)
                (altStartTensorFil F₁ F₂ (!b)) (altProdTensorFil F₁ F₂),
              ih (!b) (em.symm gv), hem]
            simp only [gx, gv, grMapOfFilMap_lof_mk, tensorGrToGrTensor_lof_tmul]
            exact gr_lof_mk_eq_of_eq (tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂))
              rfl _ _ rfl
          -- Compare LHS and RHS
          have hRHS :
              grMapOfFilMap (altWordComul Δ₁ Δ₂ (m + 1) b) (altWordFil F₁ F₂ (m + 1) b)
                (tensorFil (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂))
                (altWordComul_fil hΔ₁ hΔ₂ (m + 1) b)
                (altWordGrMap F₁ F₂ (m + 1) b (wordCons (e0.symm gx) (em.symm gv))) =
              grTensorLof (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) (p + q)
                (Submodule.Quotient.mk ⟨altWordComul Δ₁ Δ₂ (m + 1) b (wordCons x.1 v.1),
                  altWordComul_fil hΔ₁ hΔ₂ (m + 1) b (p + q)
                    (Submodule.mem_map_of_mem (wordCons_mem_altWordFil F₁ F₂ m b x.2 v.2))⟩) := by
            rw [altWordGrMap_succ_wordCons, he0, hem]
            simp only [gx, gv, tensorGrToGrTensor_lof_tmul, grWordEquiv_lof_mk,
              grMapOfFilMap_lof_mk]
            rfl
          rw [altWordComul_succ_wordCons, LinearMap.map_add, LinearMap.map_add,
            LinearMap.map_add, LinearMap.map_add, hRHS]
          refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hLHS1 hLHS2) hLHS3) ?_
          rw [← LinearMap.map_add, ← LinearMap.map_add,
            ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add]
          exact congrArg
            (grTensorLof (altStartTensorFil F₁ F₂ b) (altProdTensorFil F₁ F₂) (p + q))
            (congrArg Submodule.Quotient.mk
              (Subtype.ext (altWordComul_succ_wordCons Δ₁ Δ₂ m b x.1 v.1).symm))

lemma altProdGrMap_comul {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂)
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (hF₁ : IsAdmissibleFiltration F₁) (hΔ₁ : IsCoalgebraFiltration Δ₁ F₁)
    (hF₂ : IsAdmissibleFiltration F₂) (hΔ₂ : IsCoalgebraFiltration Δ₂ F₂) :
    TensorProduct.map (altProdGrMap F₁ F₂) (altProdGrMap F₁ F₂) ∘ₗ
        altProdComul (grComul Δ₁ F₁ hF₁ hΔ₁) (grComul Δ₂ F₂ hF₂ hΔ₂) =
      grComul (altProdComul Δ₁ Δ₂) (altProdTensorFil F₁ F₂)
        (isAdmissibleFiltration_altProdTensorFil hF₁ hF₂)
        (isCoalgebraFiltration_altProdTensorFil hΔ₁ hΔ₂) ∘ₗ
      altProdGrMap F₁ F₂ := by
  have hFP := isAdmissibleFiltration_altProdTensorFil hF₁ hF₂
  have hΔP := isCoalgebraFiltration_altProdTensorFil hΔ₁ hΔ₂
  have hinj := (tensorGrToGrTensor_bijective hFP hFP).1
  apply DirectSum.linearMap_ext
  intro p
  refine LinearMap.ext fun w => hinj ?_
  simp only [LinearMap.comp_apply, altProdComul_lof]
  have hR_eq := LinearMap.congr_fun
    (tensorGrToGrTensor_comp_grComul (altProdComul Δ₁ Δ₂) (altProdTensorFil F₁ F₂) hFP hΔP)
    (altProdGrMap F₁ F₂ (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) p w))
  simp only [LinearMap.comp_apply] at hR_eq
  rw [hR_eq]
  have hL1 : ∀ r : AltStart k (Gr F₁) (Gr F₂) p.1 ⊗[k] AltProd k (Gr F₁) (Gr F₂),
      TensorProduct.map (altProdGrMap F₁ F₂) (altProdGrMap F₁ F₂)
        ((inclStart p.1).rTensor (AltProd k (Gr F₁) (Gr F₂)) r) =
      TensorProduct.map
        (grMapOfFilMap (inclStart p.1) (altStartTensorFil F₁ F₂ p.1) (altProdTensorFil F₁ F₂)
          (inclStart_fil F₁ F₂ p.1))
        (grMapOfFilMap (LinearMap.id : AltProd k C₁ C₂ →ₗ[k] _)
          (altProdTensorFil F₁ F₂) (altProdTensorFil F₁ F₂) (fun q => by rw [Submodule.map_id]))
        (TensorProduct.map (altStartGrMap F₁ F₂ p.1) (altProdGrMap F₁ F₂) r) := by
    intro r
    induction r using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero]
    | add r₁ r₂ h₁ h₂ => simp only [LinearMap.map_add, h₁, h₂]
    | tmul u v =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul]
      rw [grMapOfFilMap_inclStart_apply, grMapOfFilMap_id, LinearMap.id_apply]
  rw [hL1,
    ← LinearMap.comp_apply (tensorGrToGrTensor (altProdTensorFil F₁ F₂) (altProdTensorFil F₁ F₂)),
    tensorGrToGrTensor_natural (inclStart p.1) (LinearMap.id : AltProd k C₁ C₂ →ₗ[k] _)
      (altStartTensorFil F₁ F₂ p.1) (altProdTensorFil F₁ F₂)
      (altProdTensorFil F₁ F₂) (altProdTensorFil F₁ F₂)
      (inclStart_fil F₁ F₂ p.1) (fun q => by rw [Submodule.map_id]),
    LinearMap.comp_apply,
    altWordGrMap_comul_apply Δ₁ Δ₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂ p.2 p.1 w,
    altProdGrMap_lof]
  generalize altWordGrMap F₁ F₂ p.2 p.1 w = y
  induction y using DirectSum.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add y₁ y₂ h₁ h₂ => simp only [LinearMap.map_add, h₁, h₂]
  | of n g =>
    rw [← DirectSum.lof_eq_of k]
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    simp only [grMapOfFilMap_lof_mk]
    rw [grMapOfFilMap_lof_mk (altProdComul Δ₁ Δ₂) (altProdTensorFil F₁ F₂)
      (tensorFil (altProdTensorFil F₁ F₂) (altProdTensorFil F₁ F₂)) hΔP]
    refine gr_lof_mk_eq_of_eq (tensorFil (altProdTensorFil F₁ F₂) (altProdTensorFil F₁ F₂))
      rfl _ _ ?_
    exact (altProdComul_lof Δ₁ Δ₂ p x.1).symm

end CanonicalIso

/-! ### Section 6: Negative resolution for the author's literal filtration `altProdSumFil` -/

section Counterexample

variable {k : Type u} [Field k]

lemma altWordSub_mono {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {U U' : Submodule k C₁} {V V' : Submodule k C₂}
    (hU : U ≤ U') (hV : V ≤ V') :
    ∀ (m : ℕ) (b : Bool), altWordSub U V m b ≤ altWordSub U' V' m b := by
  intro m
  induction m with
  | zero =>
    intro b
    cases b
    · exact hU
    · exact hV
  | succ m ih =>
    intro b
    exact tensorSub_mono (by cases b; exact hU; exact hV) (ih (!b))

lemma altProdSub_mono {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {U U' : Submodule k C₁} {V V' : Submodule k C₂}
    (hU : U ≤ U') (hV : V ≤ V') :
    altProdSub U V ≤ altProdSub U' V' :=
  iSup_le fun p => le_iSup_of_le p (Submodule.map_mono (altWordSub_mono hU hV p.2 p.1))

lemma altWordSub_bot_bot {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂] :
    ∀ (m : ℕ) (b : Bool), altWordSub (⊥ : Submodule k C₁) (⊥ : Submodule k C₂) m b = ⊥ := by
  intro m
  induction m with
  | zero => intro b; cases b <;> rfl
  | succ m _ =>
    intro b
    change tensorSub (factorSub (⊥ : Submodule k C₁) (⊥ : Submodule k C₂) b) _ = ⊥
    cases b
    · exact tensorSub_bot_left _
    · exact tensorSub_bot_left _

lemma altWordSub_top_top {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂] :
    ∀ (m : ℕ) (b : Bool), altWordSub (⊤ : Submodule k C₁) (⊤ : Submodule k C₂) m b = ⊤ := by
  intro m
  induction m with
  | zero => intro b; cases b <;> rfl
  | succ m ih =>
    intro b
    change tensorSub (factorSub (⊤ : Submodule k C₁) (⊤ : Submodule k C₂) b)
      (altWordSub ⊤ ⊤ m (!b)) = ⊤
    rw [ih (!b)]
    cases b
    · exact tensorSub_top_top
    · exact tensorSub_top_top

lemma altProdSub_top_top {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂] :
    altProdSub (⊤ : Submodule k C₁) (⊤ : Submodule k C₂) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a c ha hc => exact Submodule.add_mem _ ha hc
  | of p w =>
    rw [← DirectSum.lof_eq_of k]
    exact Submodule.mem_iSup_of_mem p <|
      Submodule.mem_map_of_mem (by rw [altWordSub_top_top]; trivial)

lemma altProdSumFil_admissible {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂) :
    IsAdmissibleFiltration (altProdSumFil F₁ F₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n hmn
    refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    have hpq' : (p + (n - m)) + q = n := by omega
    exact le_trans (altProdSub_mono (hF₁.1 (Nat.le_add_right p (n - m))) le_rfl)
      (le_iSup_of_le (p + (n - m)) (le_iSup_of_le q (le_iSup_of_le hpq' le_rfl)))
  · rw [eq_bot_iff]
    refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    rw [hF₁.2.1, hF₂.2.1]
    refine iSup_le fun r => ?_
    rw [altWordSub_bot_bot, Submodule.map_bot]
  · rw [eq_top_iff]
    intro z _
    have hmem : z ∈ ⨆ n, altProdTensorFil F₁ F₂ n := by
      rw [(isAdmissibleFiltration_altProdTensorFil hF₁ hF₂).2.2]; trivial
    have hle : ∀ n, altProdTensorFil F₁ F₂ n ≤ altProdSumFil F₁ F₂ (n + n) := by
      intro n
      refine iSup_le fun p => ?_
      have hword : ∀ (m : ℕ) (b : Bool) (r : ℕ),
          altWordFil F₁ F₂ m b r ≤ altWordSub (F₁ r) (F₂ r) m b := by
        intro m
        induction m with
        | zero => intro b r; cases b <;> exact le_rfl
        | succ m ih =>
          intro b r
          refine iSup_le fun a => iSup_le fun c => iSup_le fun hac => ?_
          have har : a ≤ r := by omega
          have hcr : c ≤ r := by omega
          refine le_trans (tensorSub_mono (by cases b; exact hF₁.1 har; exact hF₂.1 har)
            (le_trans (ih (!b) c) (altWordSub_mono (hF₁.1 hcr) (hF₂.1 hcr) m (!b)))) le_rfl
      exact le_iSup_of_le n <| le_iSup_of_le n <| le_iSup_of_le rfl <|
        le_iSup_of_le p (Submodule.map_mono (hword p.2 p.1 n))
    have htop_le : ⨆ n, altProdTensorFil F₁ F₂ n ≤ ⨆ n, altProdSumFil F₁ F₂ n :=
      iSup_le fun n => le_trans (hle n) (le_iSup_of_le (n + n) le_rfl)
    exact htop_le hmem

lemma exists_min_nonzero_fil {V : Type u} [AddCommGroup V] [Module k V] [Nontrivial V]
    {F : ℕ → Submodule k V} (hF : IsAdmissibleFiltration F) :
    ∃ p : ℕ, 0 < p ∧ F p ≠ ⊥ ∧ ∀ a < p, F a = ⊥ := by
  classical
  have hex : ∃ n : ℕ, F n ≠ ⊥ := by
    by_contra h
    push Not at h
    have htop : (⊤ : Submodule k V) = ⊥ := by
      rw [← hF.2.2, eq_bot_iff]
      exact iSup_le fun n => (h n).le
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have : v ∈ (⊥ : Submodule k V) := by rw [← htop]; trivial
    exact hv ((Submodule.mem_bot k).mp this)
  let p := Nat.find hex
  have hp : F p ≠ ⊥ := Nat.find_spec hex
  have hmin : ∀ a < p, F a = ⊥ := fun a ha => by
    by_contra hne
    exact Nat.find_min hex ha hne
  have hpos : 0 < p := by
    by_contra h0
    have : p = 0 := by omega
    rw [this, hF.2.1] at hp
    exact hp rfl
  exact ⟨p, hpos, hp, hmin⟩

lemma comul_eq_zero_at_min_fil {C : Type u} [AddCommGroup C] [Module k C]
    {Δ : C →ₗ[k] C ⊗[k] C} {F : ℕ → Submodule k C}
    (hΔ : IsCoalgebraFiltration Δ F) {p : ℕ} (hp0 : 0 < p) (hmin : ∀ a < p, F a = ⊥)
    {x : C} (hx : x ∈ F p) : Δ x = 0 := by
  have hmem : Δ x ∈ tensorFil F F p := hΔ p (Submodule.mem_map_of_mem hx)
  have hbot : tensorFil F F p = ⊥ := by
    rw [eq_bot_iff]
    refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
    by_cases ha : a < p
    · rw [hmin a ha, tensorSub_bot_left]
    · have hb : b < p := by omega
      rw [hmin b hb, tensorSub_bot_right]
  rw [hbot] at hmem
  exact (Submodule.mem_bot k).mp hmem

/-- Part (1a): For EVERY pair of nontrivial admissible filtered coassociative k-coalgebras,
the literal filtration `altProdSumFil` fails coalgebra compatibility. -/
lemma not_isCoalgebraFiltration_altProdSumFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    [Nontrivial C₁] [Nontrivial C₂]
    (A₁ : CoassocCoalgebra k C₁) (A₂ : CoassocCoalgebra k C₂)
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (hF₁ : IsAdmissibleFiltration F₁) (hΔ₁ : IsCoalgebraFiltration A₁.comul F₁)
    (hF₂ : IsAdmissibleFiltration F₂) (hΔ₂ : IsCoalgebraFiltration A₂.comul F₂) :
    ¬ IsCoalgebraFiltration (altProdComul A₁.comul A₂.comul) (altProdSumFil F₁ F₂) := by
  intro hcoal
  obtain ⟨p₁, hp₁_pos, hp₁_ne, hmin₁⟩ := exists_min_nonzero_fil hF₁
  obtain ⟨p₂, hp₂_pos, hp₂_ne, hmin₂⟩ := exists_min_nonzero_fil hF₂
  obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ F₁ p₁, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hp₁_ne
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot k).mpr (h v hv)
  obtain ⟨y, hy_mem, hy_ne⟩ : ∃ y ∈ F₂ p₂, y ≠ 0 := by
    by_contra h
    push Not at h
    apply hp₂_ne
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot k).mpr (h v hv)
  have hΔx : A₁.comul x = 0 := comul_eq_zero_at_min_fil hΔ₁ hp₁_pos hmin₁ hx_mem
  have hΔy : A₂.comul y = 0 := comul_eq_zero_at_min_fil hΔ₂ hp₂_pos hmin₂ hy_mem
  let w : AltProd k C₁ C₂ :=
    DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 2)
      (x ⊗ₜ[k] (y ⊗ₜ[k] x))
  have hw_mem : w ∈ altProdSumFil F₁ F₂ (p₁ + p₂) := by
    refine Submodule.mem_iSup_of_mem p₁ <|
      Submodule.mem_iSup_of_mem p₂ <|
        Submodule.mem_iSup_of_mem rfl <|
          Submodule.mem_iSup_of_mem (false, 2) <|
            Submodule.mem_map_of_mem ?_
    exact tmul_mem_tensorSub hx_mem (tmul_mem_tensorSub hy_mem hx_mem)
  have hΔw_mem : altProdComul A₁.comul A₂.comul w ∈
      tensorFil (altProdSumFil F₁ F₂) (altProdSumFil F₁ F₂) (p₁ + p₂) :=
    hcoal (p₁ + p₂) (Submodule.mem_map_of_mem hw_mem)
  -- Project onto `(false, 0) ⊗ (true, 1)` = `C₁ ⊗ (C₂ ⊗ C₁)`
  let π₁ : AltProd k C₁ C₂ →ₗ[k] AltWord k C₁ C₂ false 0 :=
    DirectSum.component k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 0)
  let π₂ : AltProd k C₁ C₂ →ₗ[k] AltWord k C₁ C₂ true 1 :=
    DirectSum.component k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (true, 1)
  let proj : AltProd k C₁ C₂ ⊗[k] AltProd k C₁ C₂ →ₗ[k]
      AltWord k C₁ C₂ false 0 ⊗[k] AltWord k C₁ C₂ true 1 :=
    TensorProduct.map π₁ π₂
  -- Show `proj` kills `tensorFil F_sum F_sum (p₁ + p₂)`
  have hproj_zero : proj (altProdComul A₁.comul A₂.comul w) = 0 := by
    have hkill : (tensorFil (altProdSumFil F₁ F₂) (altProdSumFil F₁ F₂) (p₁ + p₂)).map proj = ⊥ := by
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
      refine iSup_le fun i => iSup_le fun j => iSup_le fun hij => ?_
      rw [← Submodule.map_le_iff_le_comap, map_tensorSub]
      by_cases hi0 : i = 0
      · subst hi0
        have hsum0 : altProdSumFil F₁ F₂ 0 = ⊥ := (altProdSumFil_admissible hF₁ hF₂).2.1
        rw [hsum0, Submodule.map_bot, tensorSub_bot_left]
      · have hjlt : j < p₁ + p₂ := by omega
        have hπ₂j : (altProdSumFil F₁ F₂ j).map π₂ = ⊥ := by
          rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
          refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
          refine iSup_le fun q => ?_
          rw [← Submodule.map_le_iff_le_comap, ← Submodule.map_comp]
          by_cases hq : q = (true, 1)
          · subst hq
            have hcomp : π₂ ∘ₗ
                DirectSum.lof k (Bool × ℕ) (fun r => AltWord k C₁ C₂ r.1 r.2) (true, 1) =
                LinearMap.id := by
              ext t; simp [π₂]
            rw [hcomp, Submodule.map_id]
            by_cases ha : a < p₁
            · change tensorSub (F₂ b) (F₁ a) ≤ ⊥
              rw [hmin₁ a ha, tensorSub_bot_right]
            · have hb : b < p₂ := by omega
              change tensorSub (F₂ b) (F₁ a) ≤ ⊥
              rw [hmin₂ b hb, tensorSub_bot_left]
          · have hcomp : π₂ ∘ₗ
                DirectSum.lof k (Bool × ℕ) (fun r => AltWord k C₁ C₂ r.1 r.2) q = 0 := by
              ext t; simp [π₂, DirectSum.component.of, hq]
            rw [hcomp, Submodule.map_zero]
        rw [hπ₂j, tensorSub_bot_right]
    have hmem : proj (altProdComul A₁.comul A₂.comul w) ∈ (⊥ : Submodule k _) := by
      rw [← hkill]
      exact Submodule.mem_map_of_mem hΔw_mem
    exact (Submodule.mem_bot k).mp hmem
  -- Compute `proj (altProdComul A₁.comul A₂.comul w) = x ⊗ₜ (y ⊗ₜ x)` explicitly
  let cx : AltWord k C₁ C₂ false 0 := x
  let cy : AltWord k C₁ C₂ true 0 := y
  let yx : AltWord k C₁ C₂ true 1 := wordCons cy cx
  let xy : AltWord k C₁ C₂ false 1 := wordCons cx cy
  let xyx : AltWord k C₁ C₂ false 2 := wordCons cx yx
  have hcalc : proj (altProdComul A₁.comul A₂.comul w) = cx ⊗ₜ[k] yx := by
    have hΔcx : factorComul A₁.comul A₂.comul false cx = 0 := hΔx
    have hΔcy : factorComul A₁.comul A₂.comul true cy = 0 := hΔy
    have hΔyx : altWordComul A₁.comul A₂.comul 1 true yx =
        DirectSum.lof k ℕ (AltWord k C₁ C₂ true) 0 cy ⊗ₜ[k]
          DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 0) cx := by
      rw [show yx = wordCons cy cx from rfl, altWordComul_succ_wordCons, hΔcy,
        TensorProduct.zero_tmul, LinearMap.map_zero, LinearMap.map_zero, add_zero]
      have htail : altWordComul A₁.comul A₂.comul 0 false cx = 0 := by
        rw [altWordComul_zero_apply, hΔcx, LinearMap.map_zero]
      change _ + (prependStart true).rTensor _
        ((TensorProduct.assoc k _ _ _).symm.toLinearMap
          (cy ⊗ₜ[k] altWordComul A₁.comul A₂.comul 0 false cx)) = _
      rw [htail, TensorProduct.tmul_zero, LinearMap.map_zero, LinearMap.map_zero, add_zero]
      rfl
    have hΔxyx : altWordComul A₁.comul A₂.comul 2 false xyx =
        DirectSum.lof k ℕ (AltWord k C₁ C₂ false) 0 cx ⊗ₜ[k]
          DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (true, 1) yx +
        DirectSum.lof k ℕ (AltWord k C₁ C₂ false) 1 xy ⊗ₜ[k]
          DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 0) cx := by
      rw [show xyx = wordCons cx yx from rfl, altWordComul_succ_wordCons, hΔcx,
        TensorProduct.zero_tmul, LinearMap.map_zero, LinearMap.map_zero, add_zero]
      change _ + (prependStart false).rTensor _
        ((TensorProduct.assoc k _ _ _).symm.toLinearMap
          (cx ⊗ₜ[k] altWordComul A₁.comul A₂.comul 1 true yx)) = _
      rw [hΔyx]
      simp only [LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
      erw [prependStart_tmul_lof]
      rfl
    have hΔw : altProdComul A₁.comul A₂.comul w =
        DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 0) cx ⊗ₜ[k]
          DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (true, 1) yx +
        DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 1) xy ⊗ₜ[k]
          DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 0) cx := by
      have hw : w = DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 2) xyx :=
        rfl
      rw [hw, altProdComul_lof, hΔxyx, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        inclStart_lof, inclStart_lof]
    rw [hΔw, map_add]
    simp only [proj, TensorProduct.map_tmul, π₁, π₂]
    have h00 : (DirectSum.component k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 0))
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 0) cx) = cx := by
      simp
    have h11 : (DirectSum.component k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (true, 1))
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (true, 1) yx) = yx := by
      simp
    have h01 : (DirectSum.component k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 0))
        (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) (false, 1) xy) = 0 := by
      rw [DirectSum.component.of, dif_neg (by decide)]
    rw [h00, h11, h01, TensorProduct.zero_tmul, add_zero]
  have hyx_ne : yx ≠ 0 := by
    change (y ⊗ₜ[k] x : C₂ ⊗[k] C₁) ≠ 0
    exact ne_zero_tmul_ne_zero hy_ne hx_ne
  have hne : cx ⊗ₜ[k] yx ≠ 0 :=
    ne_zero_tmul_ne_zero (show cx ≠ 0 from hx_ne) hyx_ne
  exact hne (hcalc.symm.trans hproj_zero)

/-- Alternating pure-tensor chain `(gx ⊗ gy) ⊗ ... ⊗ (gx ⊗ gy)` of length `2 * (t + 1)`. -/
noncomputable def altPairChain {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    (gx : Gr F₁) (gy : Gr F₂) :
    ∀ t : ℕ, AltWord k (Gr F₁) (Gr F₂) false (2 * t + 1)
  | 0 => gx ⊗ₜ[k] gy
  | t + 1 => gx ⊗ₜ[k] (gy ⊗ₜ[k] altPairChain gx gy t)

lemma altPairChain_ne_zero {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    {gx : Gr F₁} {gy : Gr F₂} (hx : gx ≠ 0) (hy : gy ≠ 0) :
    ∀ t : ℕ, altPairChain gx gy t ≠ 0 := by
  intro t
  induction t with
  | zero => exact ne_zero_tmul_ne_zero hx hy
  | succ t ih => exact ne_zero_tmul_ne_zero hx (ne_zero_tmul_ne_zero hy ih)

lemma altPairChain_mem_degSub {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    {F₁ : ℕ → Submodule k C₁} {F₂ : ℕ → Submodule k C₂}
    {p₁ p₂ : ℕ} {gx : Gr F₁} {gy : Gr F₂}
    (hx : gx ∈ degSub (k := k) (GrPiece F₁) p₁) (hy : gy ∈ degSub (k := k) (GrPiece F₂) p₂) :
    ∀ t : ℕ, altPairChain gx gy t ∈
      altWordDegSub (k := k) (GrPiece F₁) (GrPiece F₂) (2 * t + 1) false ((t + 1) * (p₁ + p₂)) := by
  intro t
  induction t with
  | zero =>
    simp only [zero_add, one_mul]
    change (gx ⊗ₜ[k] gy : Gr F₁ ⊗[k] Gr F₂) ∈
      tensorFil (fun p => degSub (k := k) (GrPiece F₁) p)
        (fun q => degSub (k := k) (GrPiece F₂) q) (p₁ + p₂)
    exact Submodule.mem_iSup_of_mem p₁ <|
      Submodule.mem_iSup_of_mem p₂ <|
        Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub hx hy)
  | succ t ih =>
    have h1 : p₁ + (p₂ + (t + 1) * (p₁ + p₂)) = (t + 1 + 1) * (p₁ + p₂) := by ring
    change (gx ⊗ₜ[k] (gy ⊗ₜ[k] altPairChain gx gy t) :
        Gr F₁ ⊗[k] (Gr F₂ ⊗[k] AltWord k (Gr F₁) (Gr F₂) false (2 * t + 1))) ∈
      tensorFil (fun p => degSub (k := k) (GrPiece F₁) p)
        (tensorFil (fun q => degSub (k := k) (GrPiece F₂) q)
          (altWordDegSub (k := k) (GrPiece F₁) (GrPiece F₂) (2 * t + 1) false))
        ((t + 1 + 1) * (p₁ + p₂))
    exact Submodule.mem_iSup_of_mem p₁ <|
      Submodule.mem_iSup_of_mem (p₂ + (t + 1) * (p₁ + p₂)) <|
        Submodule.mem_iSup_of_mem h1 <|
          tmul_mem_tensorSub hx <|
            Submodule.mem_iSup_of_mem p₂ <|
              Submodule.mem_iSup_of_mem ((t + 1) * (p₁ + p₂)) <|
                Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub hy ih)

/-- Part (1b): For EVERY pair of nontrivial admissible filtered coassociative k-coalgebras
whose filtrations stabilize, `Gr(C₁ ∏ C₂, F^sum)` is not isomorphic as a graded k-vector space
to `Gr(C₁) ∏ Gr(C₂)`. -/
lemma not_exists_graded_iso_altProdSumFil {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    [Nontrivial C₁] [Nontrivial C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂)
    (hF₁ : IsAdmissibleFiltration F₁) (hF₂ : IsAdmissibleFiltration F₂)
    (hstab₁ : ∃ N₁, F₁ N₁ = ⊤) (hstab₂ : ∃ N₂, F₂ N₂ = ⊤) :
    ¬ ∃ e : AltProd k (Gr F₁) (Gr F₂) ≃ₗ[k] Gr (altProdSumFil F₁ F₂),
      ∀ n : ℕ,
        (altProdDegSub (GrPiece F₁) (GrPiece F₂) n).map e.toLinearMap =
          degSub (GrPiece (altProdSumFil F₁ F₂)) n := by
  rintro ⟨e, he⟩
  obtain ⟨N₁, hN₁⟩ := hstab₁
  obtain ⟨N₂, hN₂⟩ := hstab₂
  obtain ⟨p₁, hp₁_pos, hp₁_ne, hmin₁⟩ := exists_min_nonzero_fil hF₁
  obtain ⟨p₂, hp₂_pos, hp₂_ne, hmin₂⟩ := exists_min_nonzero_fil hF₂
  obtain ⟨x, hx_mem, hx_ne⟩ : ∃ x ∈ F₁ p₁, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hp₁_ne
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot k).mpr (h v hv)
  obtain ⟨y, hy_mem, hy_ne⟩ : ∃ y ∈ F₂ p₂, y ≠ 0 := by
    by_contra h
    push Not at h
    apply hp₂_ne
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot k).mpr (h v hv)
  have hgx_ne : (Submodule.Quotient.mk ⟨x, hx_mem⟩ : GrPiece F₁ p₁) ≠ 0 := by
    intro h0
    have hprev : x ∈ prevFil F₁ p₁ :=
      (Submodule.Quotient.mk_eq_zero ((prevFil F₁ p₁).comap (F₁ p₁).subtype)).mp h0
    cases p₁ with
    | zero => omega
    | succ p₁' =>
      rw [prevFil, hmin₁ p₁' (Nat.lt_succ_self p₁')] at hprev
      exact hx_ne ((Submodule.mem_bot k).mp hprev)
  have hgy_ne : (Submodule.Quotient.mk ⟨y, hy_mem⟩ : GrPiece F₂ p₂) ≠ 0 := by
    intro h0
    have hprev : y ∈ prevFil F₂ p₂ :=
      (Submodule.Quotient.mk_eq_zero ((prevFil F₂ p₂).comap (F₂ p₂).subtype)).mp h0
    cases p₂ with
    | zero => omega
    | succ p₂' =>
      rw [prevFil, hmin₂ p₂' (Nat.lt_succ_self p₂')] at hprev
      exact hy_ne ((Submodule.mem_bot k).mp hprev)
  let gx : Gr F₁ := DirectSum.lof k ℕ (GrPiece F₁) p₁ (Submodule.Quotient.mk ⟨x, hx_mem⟩)
  let gy : Gr F₂ := DirectSum.lof k ℕ (GrPiece F₂) p₂ (Submodule.Quotient.mk ⟨y, hy_mem⟩)
  have hgx_gr_ne : gx ≠ 0 := by
    intro h0
    have h1 := congrArg (DirectSum.component k ℕ (GrPiece F₁) p₁) h0
    rw [map_zero] at h1
    dsimp only [gx] at h1
    rw [DirectSum.component.of, dif_pos rfl] at h1
    exact hgx_ne h1
  have hgy_gr_ne : gy ≠ 0 := by
    intro h0
    have h1 := congrArg (DirectSum.component k ℕ (GrPiece F₂) p₂) h0
    rw [map_zero] at h1
    dsimp only [gy] at h1
    rw [DirectSum.component.of, dif_pos rfl] at h1
    exact hgy_ne h1
  let t : ℕ := N₁ + N₂
  let d : ℕ := (t + 1) * (p₁ + p₂)
  have hd_gt : N₁ + N₂ + 1 ≤ d := by
    have hp12 : 2 ≤ p₁ + p₂ := by omega
    have hmul : (t + 1) * 2 ≤ (t + 1) * (p₁ + p₂) := Nat.mul_le_mul_left (t + 1) hp12
    omega
  -- `altProdSumFil F₁ F₂ (N₁ + N₂) = ⊤`, so `GrPiece (altProdSumFil F₁ F₂) d` is trivial
  have hsum_top : ∀ n, N₁ + N₂ ≤ n → altProdSumFil F₁ F₂ n = ⊤ := by
    intro n hn
    rw [eq_top_iff]
    have hbase : (⊤ : Submodule k (AltProd k C₁ C₂)) ≤ altProdSumFil F₁ F₂ (N₁ + N₂) := by
      rw [← altProdSub_top_top, ← hN₁, ← hN₂]
      exact le_iSup_of_le N₁ (le_iSup_of_le N₂ (le_iSup_of_le rfl le_rfl))
    exact le_trans hbase ((altProdSumFil_admissible hF₁ hF₂).1 hn)
  have hgr_bot : degSub (k := k) (GrPiece (altProdSumFil F₁ F₂)) d = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨g, rfl⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    have hq0 : (Submodule.Quotient.mk u : GrPiece (altProdSumFil F₁ F₂) d) = 0 := by
      obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hprev_top : prevFil (altProdSumFil F₁ F₂) d = ⊤ := by
        rw [hd', prevFil, hsum_top d' (by omega)]
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      change u.1 ∈ prevFil (altProdSumFil F₁ F₂) d
      rw [hprev_top]
      trivial
    rw [hq0, map_zero]
    exact Submodule.zero_mem _
  -- Construct a nonzero homogeneous element of degree `d` in `AltProd k (Gr F₁) (Gr F₂)`
  let z : AltProd k (Gr F₁) (Gr F₂) :=
    DirectSum.lof k (Bool × ℕ) (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2)
      (false, 2 * t + 1) (altPairChain gx gy t)
  have hz_mem : z ∈ altProdDegSub (GrPiece F₁) (GrPiece F₂) d :=
    Submodule.mem_iSup_of_mem (false, 2 * t + 1) <|
      Submodule.mem_map_of_mem (altPairChain_mem_degSub ⟨_, rfl⟩ ⟨_, rfl⟩ t)
  have hz_ne : z ≠ 0 := by
    intro h0
    have h1 := congrArg (DirectSum.component k (Bool × ℕ)
      (fun q => AltWord k (Gr F₁) (Gr F₂) q.1 q.2) (false, 2 * t + 1)) h0
    rw [map_zero] at h1
    dsimp only [z] at h1
    rw [DirectSum.component.of, dif_pos rfl] at h1
    exact altPairChain_ne_zero hgx_gr_ne hgy_gr_ne t h1
  have hez_mem : e z ∈ degSub (k := k) (GrPiece (altProdSumFil F₁ F₂)) d := by
    rw [← he d]
    exact Submodule.mem_map_of_mem hz_mem
  rw [hgr_bot] at hez_mem
  exact hz_ne (e.injective (by simpa using (Submodule.mem_bot k).mp hez_mem))

/-! #### Explicit 3-dimensional genuinely non-cocommutative counterexample over any field `k` -/

abbrev ExSpace (k : Type u) := Fin 3 → k

def exBasis (k : Type u) [Field k] (i : Fin 3) : ExSpace k :=
  Pi.single i (1 : k)

noncomputable def exComul (k : Type u) [Field k] :
    ExSpace k →ₗ[k] ExSpace k ⊗[k] ExSpace k :=
  { toFun := fun f => f 2 • (exBasis k 0 ⊗ₜ[k] exBasis k 1)
    map_add' := fun f g => by simp [add_smul]
    map_smul' := fun r f => by simp [mul_smul] }

lemma isCoassoc_exComul (k : Type u) [Field k] : IsCoassoc (exComul k) := by
  refine LinearMap.ext fun f => ?_
  have h0 : exBasis k 0 2 = 0 := by simp [exBasis]
  have h1 : exBasis k 1 2 = 0 := by simp [exBasis]
  simp only [LinearMap.comp_apply, exComul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, h0, h1, zero_smul,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, LinearMap.map_zero, smul_zero]

lemma exComul_not_cocomm (k : Type u) [Field k] :
    (TensorProduct.comm k (ExSpace k) (ExSpace k)).toLinearMap ∘ₗ exComul k ≠ exComul k := by
  intro h
  have h2 := LinearMap.congr_fun h (exBasis k 2)
  let eval01 : ExSpace k ⊗[k] ExSpace k →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.proj (0 : Fin 3)) (LinearMap.proj (1 : Fin 3))
  have hev := congrArg eval01 h2
  have hp2 : exBasis k 2 2 = 1 := by simp [exBasis]
  have hp00 : exBasis k 0 0 = 1 := by simp [exBasis]
  have hp11 : exBasis k 1 1 = 1 := by simp [exBasis]
  have hp10 : exBasis k 1 0 = 0 := by simp [exBasis]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, exComul, LinearMap.coe_mk, AddHom.coe_mk,
    hp2, one_smul, TensorProduct.comm_tmul, eval01, TensorProduct.map_tmul, LinearMap.proj_apply,
    LinearMap.mul'_apply, hp10, hp00, hp11, zero_mul, mul_one] at hev
  exact zero_ne_one hev

def exFil (k : Type u) [Field k] : ℕ → Submodule k (ExSpace k)
  | 0 => ⊥
  | 1 => LinearMap.ker (LinearMap.proj (2 : Fin 3))
  | _ + 2 => ⊤

lemma isAdmissibleFiltration_exFil (k : Type u) [Field k] :
    IsAdmissibleFiltration (exFil k) := by
  refine ⟨?_, rfl, ?_⟩
  · intro m n hmn
    match m, n with
    | 0, _ => exact bot_le
    | 1, 0 => omega
    | 1, 1 => exact le_rfl
    | 1, _ + 2 => exact le_top
    | _ + 2, 0 => omega
    | _ + 2, 1 => omega
    | _ + 2, _ + 2 => exact le_rfl
  · rw [eq_top_iff]
    exact le_iSup_of_le 2 le_rfl

lemma isCoalgebraFiltration_exComul (k : Type u) [Field k] :
    IsCoalgebraFiltration (exComul k) (exFil k) := by
  intro n
  match n with
  | 0 =>
    rw [exFil, Submodule.map_bot]
    exact bot_le
  | 1 =>
    rintro _ ⟨f, hf, rfl⟩
    have hf2 : f 2 = 0 := hf
    simp only [exComul, LinearMap.coe_mk, AddHom.coe_mk, hf2, zero_smul]
    exact Submodule.zero_mem _
  | m + 2 =>
    rintro _ ⟨f, _, rfl⟩
    have h0 : exBasis k 0 ∈ exFil k 1 := by
      change exBasis k 0 2 = 0
      simp [exBasis]
    have h1 : exBasis k 1 ∈ exFil k 1 := by
      change exBasis k 1 2 = 0
      simp [exBasis]
    have hmem : exBasis k 0 ⊗ₜ[k] exBasis k 1 ∈
        tensorFil (exFil k) (exFil k) (m + 2) := by
      refine tensorFil_mono (isAdmissibleFiltration_exFil k).1 (show 2 ≤ m + 2 by omega) ?_
      exact Submodule.mem_iSup_of_mem 1 <|
        Submodule.mem_iSup_of_mem 1 <|
          Submodule.mem_iSup_of_mem rfl (tmul_mem_tensorSub h0 h1)
    exact Submodule.smul_mem _ (f 2) hmem

end Counterexample

end Mo328301Proof

theorem OMA.solution : type_of% @OMA.S_mo_328301.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1a)
    intro C₁ C₂ _ _ _ _ _ _ A₁ A₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂
    exact Mo328301Proof.not_isCoalgebraFiltration_altProdSumFil A₁ A₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂
  · -- Part (1b)
    intro C₁ C₂ _ _ _ _ _ _ A₁ A₂ F₁ F₂ hF₁ _ hF₂ _ hstab₁ hstab₂
    exact Mo328301Proof.not_exists_graded_iso_altProdSumFil F₁ F₂ hF₁ hF₂ hstab₁ hstab₂
  · -- Part (1c)
    let A : CoassocCoalgebra k (Mo328301Proof.ExSpace k) :=
      ⟨Mo328301Proof.exComul k, Mo328301Proof.isCoassoc_exComul k⟩
    have hF := Mo328301Proof.isAdmissibleFiltration_exFil k
    have hΔ := Mo328301Proof.isCoalgebraFiltration_exComul k
    have hnc := Mo328301Proof.exComul_not_cocomm k
    have : Nontrivial (Mo328301Proof.ExSpace k) := inferInstance
    refine ⟨Mo328301Proof.ExSpace k, Mo328301Proof.ExSpace k, inferInstance, inferInstance,
      inferInstance, inferInstance, A, A, Mo328301Proof.exFil k, Mo328301Proof.exFil k,
      hnc, hnc, hF, hΔ, hF, hΔ,
      Mo328301Proof.altProdSumFil_admissible hF hF,
      Mo328301Proof.not_isCoalgebraFiltration_altProdSumFil A A _ _ hF hΔ hF hΔ,
      Mo328301Proof.not_exists_graded_iso_altProdSumFil _ _ hF hF ⟨2, rfl⟩ ⟨2, rfl⟩⟩
  · -- Part 2
    intro C₁ C₂ _ _ _ _ A₁ A₂ F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂
    have hcoP := Mo328301Proof.isCoassoc_altProdComul A₁.coassoc A₂.coassoc
    have hFP := Mo328301Proof.isAdmissibleFiltration_altProdTensorFil hF₁ hF₂
    have hΔP := Mo328301Proof.isCoalgebraFiltration_altProdTensorFil hΔ₁ hΔ₂
    refine ⟨hcoP, hFP, hΔP,
      Mo328301Proof.grComul A₁.comul F₁ hF₁ hΔ₁,
      Mo328301Proof.grComul A₂.comul F₂ hF₂ hΔ₂,
      Mo328301Proof.grComul (altProdComul A₁.comul A₂.comul) (altProdTensorFil F₁ F₂) hFP hΔP,
      Mo328301Proof.isAssociatedGradedComul_grComul A₁.comul F₁ hF₁ hΔ₁,
      fun _ h' => Mo328301Proof.isAssociatedGradedComul_unique A₁.comul F₁ hF₁ hΔ₁ h',
      Mo328301Proof.isCoassoc_grComul A₁.comul A₁.coassoc F₁ hF₁ hΔ₁,
      Mo328301Proof.isGradedComul_grComul A₁.comul F₁ hF₁ hΔ₁,
      Mo328301Proof.isAssociatedGradedComul_grComul A₂.comul F₂ hF₂ hΔ₂,
      fun _ h' => Mo328301Proof.isAssociatedGradedComul_unique A₂.comul F₂ hF₂ hΔ₂ h',
      Mo328301Proof.isCoassoc_grComul A₂.comul A₂.coassoc F₂ hF₂ hΔ₂,
      Mo328301Proof.isGradedComul_grComul A₂.comul F₂ hF₂ hΔ₂,
      Mo328301Proof.isAssociatedGradedComul_grComul _ _ hFP hΔP,
      fun _ h' => Mo328301Proof.isAssociatedGradedComul_unique _ _ hFP hΔP h',
      Mo328301Proof.isCoassoc_grComul _ hcoP _ hFP hΔP,
      Mo328301Proof.isGradedComul_grComul _ _ hFP hΔP, ?_⟩
    have hiso := Mo328301Proof.altProdGrMap_bijective_and_deg hF₁ hF₂
    refine ⟨LinearEquiv.ofBijective (Mo328301Proof.altProdGrMap F₁ F₂) hiso.1,
      hiso.2,
      Mo328301Proof.altProdGrMap_comul A₁.comul A₂.comul F₁ F₂ hF₁ hΔ₁ hF₂ hΔ₂⟩
