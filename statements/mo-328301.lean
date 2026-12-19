import Mathlib

/-!
# Associated graded functor on products of filtered k-coalgebras

Source: https://mathoverflow.net/questions/328301
Credit: @chenyangsu

Given two non-cocommutative k-coalgebras C₁ and C₂ over a field k equipped with admissible
filtrations (F_0 C_i = 0 and colim_n F_n C_i = C_i), MathOverflow 328301 asks whether there
is an isomorphism

  Gr(C₁ ∏ C₂) ≅ Gr(C₁) ∏ Gr(C₂)

where C₁ ∏ C₂ = C₁ ⊕ C₂ ⊕ (C₁ ⊗ C₂) ⊕ (C₂ ⊗ C₁) ⊕ (C₁ ⊗ C₂ ⊗ C₁) ⊕ ... is the product in
conilpotent non-counital k-coalgebras (alternating tensor products with deconcatenation plus
internal comultiplication), and where the filtration on C₁ ∏ C₂ is specified as

  F_n^sum(C₁ ∏ C₂) = ∑_{p + q = n} (F_p C₁ ∏ F_q C₂).

This statement formalizes the complete two-part resolution over any field k:

1. Negative resolution for the literal filtration F^sum:
   - (1a) For every pair of nontrivial admissible filtered coassociative k-coalgebras C₁ and C₂,
     F^sum fails to be a coalgebra filtration on C₁ ∏ C₂.
   - (1b) For every pair of nontrivial admissible filtered coassociative k-coalgebras C₁ and C₂
     with stabilizing filtrations (such as any finite-dimensional filtered coalgebras), there
     exists no degree-preserving k-linear isomorphism
     Gr(C₁) ∏ Gr(C₂) ≃ₗ[k] Gr(C₁ ∏ C₂, F^sum).
   - (1c) Over every field k, there exist genuinely non-cocommutative admissible filtered
     coassociative k-coalgebras C₁, C₂ (with stabilizing filtrations) witnessing both failures,
     while F^sum is still an admissible vector-space filtration.

2. Positive resolution for the true tensor/word filtration F^tensor:
   When C₁ ∏ C₂ is equipped with the iterated tensor-product filtration F^tensor (in which a
   word c₁ ⊗ ... ⊗ c_r has filtration degree at most n whenever its factors lie in filtration
   degrees summing to n), for every pair of admissible filtered coassociative k-coalgebras
   (C₁, Δ₁, F₁) and (C₂, Δ₂, F₂):
   - (C₁ ∏ C₂, Δ_prod) is a coassociative k-coalgebra and F^tensor is an admissible coalgebra
     filtration on it;
   - C₁, C₂, and (C₁ ∏ C₂, F^tensor) each admit a unique associated graded comultiplication
     (which is coassociative and preserves the ℕ-grading);
   - there exists a degree-preserving k-coalgebra isomorphism
     Gr(C₁) ∏ Gr(C₂) ≃ₗ[k] Gr(C₁ ∏ C₂, F^tensor).
-/

open scoped TensorProduct DirectSum

namespace OMA.S_mo_328301

universe u

/-- A bundled k-vector space in universe u, used to construct iterated alternating tensor
products without mutual-recursion instance cycles. -/
structure VecSpace (k : Type u) [Field k] where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  module : Module k carrier

/-- Coassociativity of a k-linear comultiplication Δ : C →ₗ[k] C ⊗[k] C. -/
def IsCoassoc {k : Type u} [Field k] {C : Type u} [AddCommMonoid C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) : Prop :=
  (TensorProduct.assoc k C C C).toLinearMap ∘ₗ Δ.rTensor C ∘ₗ Δ = Δ.lTensor C ∘ₗ Δ

/-- A non-counital coassociative k-coalgebra structure on a k-vector space C. -/
structure CoassocCoalgebra (k : Type u) [Field k] (C : Type u)
    [AddCommMonoid C] [Module k C] where
  comul : C →ₗ[k] C ⊗[k] C
  coassoc : IsCoassoc comul

/-- The image of U ⊗[k] V inside M ⊗[k] N for submodules U ≤ M and V ≤ N. -/
noncomputable def tensorSub {k : Type u} [Field k]
    {M N : Type u} [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    (U : Submodule k M) (V : Submodule k N) : Submodule k (M ⊗[k] N) :=
  LinearMap.range (TensorProduct.mapIncl U V)

/-- The tensor-product filtration on M ⊗[k] N induced by filtrations F on M and G on N:
(F ⊗ G)_n = ∑_{p + q = n} im(F_p ⊗ G_q → M ⊗ N). -/
noncomputable def tensorFil {k : Type u} [Field k]
    {M N : Type u} [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (n : ℕ) : Submodule k (M ⊗[k] N) :=
  ⨆ (p : ℕ) (q : ℕ) (_ : p + q = n), tensorSub (F p) (G q)

/-- An increasing, exhaustive filtration F on a k-vector space V with F 0 = ⊥. -/
def IsAdmissibleFiltration {k : Type u} [Field k] {V : Type u}
    [AddCommMonoid V] [Module k V] (F : ℕ → Submodule k V) : Prop :=
  Monotone F ∧ F 0 = ⊥ ∧ ⨆ n, F n = ⊤

/-- Compatibility of a filtration F with a comultiplication Δ:
for every n, Δ(F_n) ≤ ∑_{p + q = n} im(F_p ⊗ F_q). -/
def IsCoalgebraFiltration {k : Type u} [Field k] {C : Type u}
    [AddCommMonoid C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (F : ℕ → Submodule k C) : Prop :=
  ∀ n : ℕ, (F n).map Δ ≤ tensorFil F F n

/-- The previous filtration step F_{n-1}, with the standard convention F_{-1} = ⊥. -/
def prevFil {k : Type u} [Field k] {V : Type u} [AddCommMonoid V] [Module k V]
    (F : ℕ → Submodule k V) : ℕ → Submodule k V
  | 0 => ⊥
  | n + 1 => F n

/-- The degree-n associated graded quotient F_n / F_{n-1}. -/
abbrev GrPiece {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℕ → Submodule k V) (n : ℕ) : Type u :=
  (F n) ⧸ (prevFil F n).comap (F n).subtype

/-- The associated graded k-vector space Gr(V, F) = ⨁_n F_n / F_{n-1}. -/
abbrev Gr {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
    (F : ℕ → Submodule k V) : Type u :=
  ⨁ n : ℕ, GrPiece F n

/-- The homogeneous degree-n subspace of an ℕ-graded k-vector space ⨁_m G_m. -/
noncomputable def degSub {k : Type u} [Field k] (G : ℕ → Type u)
    [∀ n, AddCommMonoid (G n)] [∀ n, Module k (G n)] (n : ℕ) :
    Submodule k (⨁ m : ℕ, G m) :=
  LinearMap.range (DirectSum.lof k ℕ G n)

/-- A comultiplication on an ℕ-graded k-vector space is graded if degree n maps into
∑_{p + q = n} G_p ⊗ G_q. -/
def IsGradedComul {k : Type u} [Field k] (G : ℕ → Type u)
    [∀ n, AddCommMonoid (G n)] [∀ n, Module k (G n)]
    (Δ : (⨁ m : ℕ, G m) →ₗ[k] (⨁ m : ℕ, G m) ⊗[k] (⨁ m : ℕ, G m)) : Prop :=
  ∀ n : ℕ, (degSub G n).map Δ ≤
    ⨆ (p : ℕ) (q : ℕ) (_ : p + q = n), tensorSub (degSub G p) (degSub G q)

/-- Canonical map Gr_p(M, F) ⊗[k] Gr_q(N, G) →ₗ[k] Gr_{p+q}(M ⊗[k] N, F ⊗ G)
sending [x] ⊗ₜ [y] to [x ⊗ₜ y]. -/
noncomputable def tensorGrPieceMap {k : Type u} [Field k]
    {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) (p q : ℕ) :
    GrPiece F p ⊗[k] GrPiece G q →ₗ[k] GrPiece (tensorFil F G) (p + q) :=
  let m : Submodule k (F p) := (prevFil F p).comap (F p).subtype
  let n : Submodule k (G q) := (prevFil G q).comap (G q).subtype
  let incl : F p ⊗[k] G q →ₗ[k] tensorFil F G (p + q) :=
    (TensorProduct.mapIncl (F p) (G q)).codRestrict (tensorFil F G (p + q)) fun t =>
      Submodule.mem_iSup_of_mem p <|
        Submodule.mem_iSup_of_mem q <|
          Submodule.mem_iSup_of_mem rfl ⟨t, rfl⟩
  let toQuot : F p ⊗[k] G q →ₗ[k] GrPiece (tensorFil F G) (p + q) :=
    ((prevFil (tensorFil F G) (p + q)).comap (tensorFil F G (p + q)).subtype).mkQ ∘ₗ incl
  Submodule.liftQ
      (LinearMap.range (TensorProduct.map m.subtype (LinearMap.id : G q →ₗ[k] G q)) ⊔
        LinearMap.range (TensorProduct.map (LinearMap.id : F p →ₗ[k] F p) n.subtype))
      toQuot
      (sup_le
        (by
          rintro _ ⟨t, rfl⟩
          rw [LinearMap.mem_ker]
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp [map_add, ha, hb]
          | tmul x y =>
            simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_coe, id_eq,
              toQuot, incl, LinearMap.comp_apply,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
            change x.1.1 ⊗ₜ[k] y.1 ∈ prevFil (tensorFil F G) (p + q)
            cases p with
            | zero =>
              have hx0 : x.1.1 = 0 := (Submodule.mem_bot k).mp x.2
              rw [hx0, TensorProduct.zero_tmul]
              exact Submodule.zero_mem _
            | succ p' =>
              rw [show p' + 1 + q = (p' + q) + 1 by omega]
              exact Submodule.mem_iSup_of_mem p' <|
                Submodule.mem_iSup_of_mem q <|
                  Submodule.mem_iSup_of_mem rfl ⟨⟨x.1.1, x.2⟩ ⊗ₜ[k] y, rfl⟩)
        (by
          rintro _ ⟨t, rfl⟩
          rw [LinearMap.mem_ker]
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add a b ha hb => simp [map_add, ha, hb]
          | tmul x y =>
            simp only [TensorProduct.map_tmul, Submodule.coe_subtype, LinearMap.id_coe, id_eq,
              toQuot, incl, LinearMap.comp_apply,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
            change x.1 ⊗ₜ[k] y.1.1 ∈ prevFil (tensorFil F G) (p + q)
            cases q with
            | zero =>
              have hy0 : y.1.1 = 0 := (Submodule.mem_bot k).mp y.2
              rw [hy0, TensorProduct.tmul_zero]
              exact Submodule.zero_mem _
            | succ q' =>
              exact Submodule.mem_iSup_of_mem p <|
                Submodule.mem_iSup_of_mem q' <|
                  Submodule.mem_iSup_of_mem rfl ⟨x ⊗ₜ[k] ⟨y.1.1, y.2⟩, rfl⟩)) ∘ₗ
    (TensorProduct.quotientTensorQuotientEquiv m n).toLinearMap

/-- The canonical lax-monoidal map Gr(M, F) ⊗[k] Gr(N, G) →ₗ[k] Gr(M ⊗[k] N, F ⊗ G). -/
noncomputable def tensorGrToGrTensor {k : Type u} [Field k]
    {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (F : ℕ → Submodule k M) (G : ℕ → Submodule k N) :
    Gr F ⊗[k] Gr G →ₗ[k] Gr (tensorFil F G) :=
  (DirectSum.toModule k (ℕ × ℕ) (Gr (tensorFil F G)) fun pq =>
    DirectSum.lof k ℕ (GrPiece (tensorFil F G)) (pq.1 + pq.2) ∘ₗ
      tensorGrPieceMap F G pq.1 pq.2) ∘ₗ
    (TensorProduct.directSum k k (GrPiece F) (GrPiece G)).toLinearMap

/-- Characterization of the associated graded comultiplication ΔGr on Gr(C, F):
for every n and x ∈ F_n C, Δ(x) lies in (F ⊗ F)_n(C ⊗ C) and its coset in Gr_n(C ⊗ C)
equals the image of ΔGr([x]_n) under the canonical map Gr(C) ⊗ Gr(C) → Gr(C ⊗ C). -/
def IsAssociatedGradedComul {k : Type u} [Field k] {C : Type u}
    [AddCommGroup C] [Module k C]
    (Δ : C →ₗ[k] C ⊗[k] C) (F : ℕ → Submodule k C)
    (ΔGr : Gr F →ₗ[k] Gr F ⊗[k] Gr F) : Prop :=
  ∀ (n : ℕ) (x : F n), ∃ hx : Δ x.1 ∈ tensorFil F F n,
    tensorGrToGrTensor F F
        (ΔGr (DirectSum.lof k ℕ (GrPiece F) n (Submodule.Quotient.mk x))) =
      DirectSum.lof k ℕ (GrPiece (tensorFil F F)) n (Submodule.Quotient.mk ⟨Δ x.1, hx⟩)

/-- Selector between C₁ (for false) and C₂ (for true). -/
def Factor (C₁ C₂ : Type u) : Bool → Type u
  | false => C₁
  | true => C₂

instance instAddCommGroupFactor {C₁ C₂ : Type u}
    [AddCommGroup C₁] [AddCommGroup C₂] : ∀ b : Bool, AddCommGroup (Factor C₁ C₂ b)
  | false => inferInstanceAs (AddCommGroup C₁)
  | true => inferInstanceAs (AddCommGroup C₂)

instance instModuleFactor {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂] :
    ∀ b : Bool, Module k (Factor C₁ C₂ b)
  | false => inferInstanceAs (Module k C₁)
  | true => inferInstanceAs (Module k C₂)

/-- Alternating tensor word of length m + 1 starting at C₁ (false) or C₂ (true):
AltWord false 0 = C₁, AltWord true 0 = C₂, AltWord false 1 = C₁ ⊗ C₂,
AltWord true 1 = C₂ ⊗ C₁, AltWord false 2 = C₁ ⊗ (C₂ ⊗ C₁), etc. -/
noncomputable def altWordSpace (k : Type u) [Field k] (C₁ C₂ : Type u)
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂] :
    Bool → ℕ → VecSpace k
  | b, 0 => ⟨Factor C₁ C₂ b, inferInstance, inferInstance⟩
  | b, m + 1 =>
    let tail := altWordSpace k C₁ C₂ (!b) m
    letI := tail.addCommGroup
    letI := tail.module
    ⟨Factor C₁ C₂ b ⊗[k] tail.carrier, inferInstance, inferInstance⟩

/-- Carrier type of the alternating tensor word of length m + 1 starting at b. -/
abbrev AltWord (k : Type u) [Field k] (C₁ C₂ : Type u)
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) (m : ℕ) : Type u :=
  (altWordSpace k C₁ C₂ b m).carrier

noncomputable instance instAddCommGroupAltWord (k : Type u) [Field k] (C₁ C₂ : Type u)
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) (m : ℕ) : AddCommGroup (AltWord k C₁ C₂ b m) :=
  (altWordSpace k C₁ C₂ b m).addCommGroup

noncomputable instance instModuleAltWord (k : Type u) [Field k] (C₁ C₂ : Type u)
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) (m : ℕ) : Module k (AltWord k C₁ C₂ b m) :=
  (altWordSpace k C₁ C₂ b m).module

/-- Alternating tensor words starting at factor b. -/
abbrev AltStart (k : Type u) [Field k] (C₁ C₂ : Type u)
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) : Type u :=
  ⨁ m : ℕ, AltWord k C₁ C₂ b m

/-- The alternating tensor product
C₁ ∏ C₂ = C₁ ⊕ C₂ ⊕ (C₁ ⊗ C₂) ⊕ (C₂ ⊗ C₁) ⊕ (C₁ ⊗ C₂ ⊗ C₁) ⊕ ... -/
abbrev AltProd (k : Type u) [Field k] (C₁ C₂ : Type u)
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂] : Type u :=
  ⨁ p : Bool × ℕ, AltWord k C₁ C₂ p.1 p.2

/-- Inclusion of alternating words starting at b into C₁ ∏ C₂. -/
noncomputable def inclStart {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) : AltStart k C₁ C₂ b →ₗ[k] AltProd k C₁ C₂ :=
  DirectSum.toModule k ℕ (AltProd k C₁ C₂) fun m =>
    DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m)

/-- Prepending a letter from C_b to an alternating word starting at !b. -/
noncomputable def prependStart {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (b : Bool) :
    AltWord k C₁ C₂ b 0 ⊗[k] AltStart k C₁ C₂ (!b) →ₗ[k] AltStart k C₁ C₂ b :=
  (DirectSum.toModule k ℕ (AltStart k C₁ C₂ b) fun m =>
    DirectSum.lof k ℕ (AltWord k C₁ C₂ b) (m + 1)) ∘ₗ
    (TensorProduct.directSumRight k k (AltWord k C₁ C₂ b 0) (AltWord k C₁ C₂ (!b))).toLinearMap

/-- Comultiplication selector for the single-letter summand C_b. -/
noncomputable def factorComul {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂) :
    ∀ b : Bool, AltWord k C₁ C₂ b 0 →ₗ[k] AltWord k C₁ C₂ b 0 ⊗[k] AltWord k C₁ C₂ b 0
  | false => Δ₁
  | true => Δ₂

/-- Comultiplication on alternating words of length m + 1 starting at b:
deconcatenation between adjacent alternating letters plus internal comultiplication
within each letter. -/
noncomputable def altWordComul {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂) :
    ∀ (m : ℕ) (b : Bool),
      AltWord k C₁ C₂ b m →ₗ[k] AltStart k C₁ C₂ b ⊗[k] AltProd k C₁ C₂
  | 0, b =>
    TensorProduct.map
      (DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0)
      (DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, 0)) ∘ₗ
      factorComul Δ₁ Δ₂ b
  | m + 1, b =>
    let singleStart : AltWord k C₁ C₂ b 0 →ₗ[k] AltStart k C₁ C₂ b :=
      DirectSum.lof k ℕ (AltWord k C₁ C₂ b) 0
    let lofTail : AltWord k C₁ C₂ (!b) m →ₗ[k] AltProd k C₁ C₂ :=
      DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (!b, m)
    let lofWhole : AltWord k C₁ C₂ b (m + 1) →ₗ[k] AltProd k C₁ C₂ :=
      DirectSum.lof k (Bool × ℕ) (fun p => AltWord k C₁ C₂ p.1 p.2) (b, m + 1)
    TensorProduct.map singleStart lofTail +
      (TensorProduct.map singleStart lofWhole ∘ₗ
        (TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltWord k C₁ C₂ b 0)
          (AltWord k C₁ C₂ (!b) m)).toLinearMap ∘ₗ
        (factorComul Δ₁ Δ₂ b).rTensor (AltWord k C₁ C₂ (!b) m)) +
      ((prependStart b).rTensor (AltProd k C₁ C₂) ∘ₗ
        (TensorProduct.assoc k (AltWord k C₁ C₂ b 0) (AltStart k C₁ C₂ (!b))
          (AltProd k C₁ C₂)).symm.toLinearMap ∘ₗ
        (altWordComul Δ₁ Δ₂ m (!b)).lTensor (AltWord k C₁ C₂ b 0))

/-- The canonical coalgebra product comultiplication on C₁ ∏ C₂. -/
noncomputable def altProdComul {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (Δ₁ : C₁ →ₗ[k] C₁ ⊗[k] C₁) (Δ₂ : C₂ →ₗ[k] C₂ ⊗[k] C₂) :
    AltProd k C₁ C₂ →ₗ[k] AltProd k C₁ C₂ ⊗[k] AltProd k C₁ C₂ :=
  DirectSum.toModule k (Bool × ℕ) (AltProd k C₁ C₂ ⊗[k] AltProd k C₁ C₂) fun p =>
    (inclStart p.1).rTensor (AltProd k C₁ C₂) ∘ₗ altWordComul Δ₁ Δ₂ p.2 p.1

/-- Selector between submodules U ≤ C₁ and V ≤ C₂. -/
def factorSub {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (U : Submodule k C₁) (V : Submodule k C₂) :
    ∀ b : Bool, Submodule k (AltWord k C₁ C₂ b 0)
  | false => U
  | true => V

/-- Alternating tensor product of submodules U ≤ C₁ and V ≤ C₂ on the (b, m) summand. -/
noncomputable def altWordSub {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (U : Submodule k C₁) (V : Submodule k C₂) :
    ∀ (m : ℕ) (b : Bool), Submodule k (AltWord k C₁ C₂ b m)
  | 0, b => factorSub U V b
  | m + 1, b =>
    show Submodule k (AltWord k C₁ C₂ b 0 ⊗[k] AltWord k C₁ C₂ (!b) m) from
      tensorSub (factorSub U V b) (altWordSub U V m (!b))

/-- The submodule U ∏ V ≤ C₁ ∏ C₂ spanned by all alternating tensor products of U and V. -/
noncomputable def altProdSub {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (U : Submodule k C₁) (V : Submodule k C₂) : Submodule k (AltProd k C₁ C₂) :=
  ⨆ p : Bool × ℕ,
    (altWordSub U V p.2 p.1).map
      (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p)

/-- The author's literal filtration on C₁ ∏ C₂ from MathOverflow 328301:
F_n^sum(C₁ ∏ C₂) = ∑_{p + q = n} (F_p C₁ ∏ F_q C₂). -/
noncomputable def altProdSumFil {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (n : ℕ) :
    Submodule k (AltProd k C₁ C₂) :=
  ⨆ (p : ℕ) (q : ℕ) (_ : p + q = n), altProdSub (F₁ p) (F₂ q)

/-- The iterated tensor-product filtration on the (b, m) alternating word summand. -/
noncomputable def altWordFil {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) :
    ∀ (m : ℕ) (b : Bool), ℕ → Submodule k (AltWord k C₁ C₂ b m)
  | 0, b, n => factorSub (F₁ n) (F₂ n) b
  | m + 1, b, n =>
    show Submodule k (AltWord k C₁ C₂ b 0 ⊗[k] AltWord k C₁ C₂ (!b) m) from
      tensorFil (fun p => factorSub (F₁ p) (F₂ p) b) (altWordFil F₁ F₂ m (!b)) n

/-- The true tensor/word filtration F^tensor on C₁ ∏ C₂, where each alternating word
summand carries the iterated tensor-product filtration. -/
noncomputable def altProdTensorFil {k : Type u} [Field k] {C₁ C₂ : Type u}
    [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
    (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂) (n : ℕ) :
    Submodule k (AltProd k C₁ C₂) :=
  ⨆ p : Bool × ℕ,
    (altWordFil F₁ F₂ p.2 p.1 n).map
      (DirectSum.lof k (Bool × ℕ) (fun q => AltWord k C₁ C₂ q.1 q.2) p)

/-- The homogeneous degree-n subspace on the (b, m) alternating word summand of
(⨁_r G₁ r) ∏ (⨁_r G₂ r), given by total degree of the tensor factors. -/
noncomputable def altWordDegSub {k : Type u} [Field k]
    (G₁ G₂ : ℕ → Type u)
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module k (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module k (G₂ n)] :
    ∀ (m : ℕ) (b : Bool), ℕ → Submodule k (AltWord k (⨁ r : ℕ, G₁ r) (⨁ r : ℕ, G₂ r) b m)
  | 0, b, n => factorSub (degSub G₁ n) (degSub G₂ n) b
  | m + 1, b, n =>
    show Submodule k (AltWord k (⨁ r : ℕ, G₁ r) (⨁ r : ℕ, G₂ r) b 0 ⊗[k]
        AltWord k (⨁ r : ℕ, G₁ r) (⨁ r : ℕ, G₂ r) (!b) m) from
      tensorFil (fun p => factorSub (degSub G₁ p) (degSub G₂ p) b)
        (altWordDegSub G₁ G₂ m (!b)) n

/-- The total-degree-n homogeneous subspace of (⨁_r G₁ r) ∏ (⨁_r G₂ r). -/
noncomputable def altProdDegSub {k : Type u} [Field k]
    (G₁ G₂ : ℕ → Type u)
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module k (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module k (G₂ n)] (n : ℕ) :
    Submodule k (AltProd k (⨁ r : ℕ, G₁ r) (⨁ r : ℕ, G₂ r)) :=
  ⨆ p : Bool × ℕ,
    (altWordDegSub G₁ G₂ p.2 p.1 n).map
      (DirectSum.lof k (Bool × ℕ)
        (fun q => AltWord k (⨁ r : ℕ, G₁ r) (⨁ r : ℕ, G₂ r) q.1 q.2) p)

theorem main :
    ∀ (k : Type u) [Field k],
      (∀ (C₁ C₂ : Type u) [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
          [Nontrivial C₁] [Nontrivial C₂]
          (A₁ : CoassocCoalgebra k C₁) (A₂ : CoassocCoalgebra k C₂)
          (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂),
          IsAdmissibleFiltration F₁ → IsCoalgebraFiltration A₁.comul F₁ →
          IsAdmissibleFiltration F₂ → IsCoalgebraFiltration A₂.comul F₂ →
          ¬ IsCoalgebraFiltration (altProdComul A₁.comul A₂.comul) (altProdSumFil F₁ F₂)) ∧
      (∀ (C₁ C₂ : Type u) [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
          [Nontrivial C₁] [Nontrivial C₂]
          (A₁ : CoassocCoalgebra k C₁) (A₂ : CoassocCoalgebra k C₂)
          (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂),
          IsAdmissibleFiltration F₁ → IsCoalgebraFiltration A₁.comul F₁ →
          IsAdmissibleFiltration F₂ → IsCoalgebraFiltration A₂.comul F₂ →
          (∃ N₁, F₁ N₁ = ⊤) → (∃ N₂, F₂ N₂ = ⊤) →
          ¬ ∃ e : AltProd k (Gr F₁) (Gr F₂) ≃ₗ[k] Gr (altProdSumFil F₁ F₂),
            ∀ n : ℕ,
              (altProdDegSub (GrPiece F₁) (GrPiece F₂) n).map e.toLinearMap =
                degSub (GrPiece (altProdSumFil F₁ F₂)) n) ∧
      (∃ (C₁ C₂ : Type u) (_ : AddCommGroup C₁) (_ : Module k C₁)
          (_ : AddCommGroup C₂) (_ : Module k C₂)
          (A₁ : CoassocCoalgebra k C₁) (A₂ : CoassocCoalgebra k C₂)
          (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂),
          (TensorProduct.comm k C₁ C₁).toLinearMap ∘ₗ A₁.comul ≠ A₁.comul ∧
          (TensorProduct.comm k C₂ C₂).toLinearMap ∘ₗ A₂.comul ≠ A₂.comul ∧
          IsAdmissibleFiltration F₁ ∧ IsCoalgebraFiltration A₁.comul F₁ ∧
          IsAdmissibleFiltration F₂ ∧ IsCoalgebraFiltration A₂.comul F₂ ∧
          IsAdmissibleFiltration (altProdSumFil F₁ F₂) ∧
          ¬ IsCoalgebraFiltration (altProdComul A₁.comul A₂.comul) (altProdSumFil F₁ F₂) ∧
          ¬ ∃ e : AltProd k (Gr F₁) (Gr F₂) ≃ₗ[k] Gr (altProdSumFil F₁ F₂),
            ∀ n : ℕ,
              (altProdDegSub (GrPiece F₁) (GrPiece F₂) n).map e.toLinearMap =
                degSub (GrPiece (altProdSumFil F₁ F₂)) n) ∧
      (∀ (C₁ C₂ : Type u) [AddCommGroup C₁] [Module k C₁] [AddCommGroup C₂] [Module k C₂]
          (A₁ : CoassocCoalgebra k C₁) (A₂ : CoassocCoalgebra k C₂)
          (F₁ : ℕ → Submodule k C₁) (F₂ : ℕ → Submodule k C₂),
          IsAdmissibleFiltration F₁ → IsCoalgebraFiltration A₁.comul F₁ →
          IsAdmissibleFiltration F₂ → IsCoalgebraFiltration A₂.comul F₂ →
          IsCoassoc (altProdComul A₁.comul A₂.comul) ∧
          IsAdmissibleFiltration (altProdTensorFil F₁ F₂) ∧
          IsCoalgebraFiltration (altProdComul A₁.comul A₂.comul) (altProdTensorFil F₁ F₂) ∧
          ∃ (ΔGr₁ : Gr F₁ →ₗ[k] Gr F₁ ⊗[k] Gr F₁)
            (ΔGr₂ : Gr F₂ →ₗ[k] Gr F₂ ⊗[k] Gr F₂)
            (ΔGrP : Gr (altProdTensorFil F₁ F₂) →ₗ[k]
              Gr (altProdTensorFil F₁ F₂) ⊗[k] Gr (altProdTensorFil F₁ F₂)),
            IsAssociatedGradedComul A₁.comul F₁ ΔGr₁ ∧
            (∀ Δ', IsAssociatedGradedComul A₁.comul F₁ Δ' → Δ' = ΔGr₁) ∧
            IsCoassoc ΔGr₁ ∧ IsGradedComul (GrPiece F₁) ΔGr₁ ∧
            IsAssociatedGradedComul A₂.comul F₂ ΔGr₂ ∧
            (∀ Δ', IsAssociatedGradedComul A₂.comul F₂ Δ' → Δ' = ΔGr₂) ∧
            IsCoassoc ΔGr₂ ∧ IsGradedComul (GrPiece F₂) ΔGr₂ ∧
            IsAssociatedGradedComul (altProdComul A₁.comul A₂.comul)
              (altProdTensorFil F₁ F₂) ΔGrP ∧
            (∀ Δ', IsAssociatedGradedComul (altProdComul A₁.comul A₂.comul)
              (altProdTensorFil F₁ F₂) Δ' → Δ' = ΔGrP) ∧
            IsCoassoc ΔGrP ∧ IsGradedComul (GrPiece (altProdTensorFil F₁ F₂)) ΔGrP ∧
            ∃ e : AltProd k (Gr F₁) (Gr F₂) ≃ₗ[k] Gr (altProdTensorFil F₁ F₂),
              (∀ n : ℕ,
                (altProdDegSub (GrPiece F₁) (GrPiece F₂) n).map e.toLinearMap =
                  degSub (GrPiece (altProdTensorFil F₁ F₂)) n) ∧
              TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ altProdComul ΔGr₁ ΔGr₂ =
                ΔGrP ∘ₗ e.toLinearMap) := by
  sorry

end OMA.S_mo_328301
