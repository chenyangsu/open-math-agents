import Mathlib

/-!
# Tensor product of representations on a compact quantum group

Source: https://mathoverflow.net/questions/409294
Asker: Andromeda
Credit: @chenyangsu (building on the algebraic characterization blueprint of @Cameron-Lyons)

Let `G` be a C*-algebraic compact quantum group in the sense of Woronowicz with function algebra
`(C(G), Δ)`, faithfully represented via an injective unital *-homomorphism `π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)`
with comultiplication `Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)` landing in the
spatial C*-tensor product `A ⊗_min A`. For arbitrary (possibly infinite-dimensional) complex
Hilbert spaces `H` and `K`, a representation `X ∈ M(B₀(H) ⊗_min A)` acts on the completed Hilbert
space tensor product `H ⊗̂ ℋ`, preserves the compact-tensor ideal `B₀(H) ⊗_min A` under left and
right multiplication, is invertible (or unitary) in `M(B₀(H) ⊗_min A)`, and satisfies the
corepresentation equation `(id ⊗ Δ)(X) = X₁₂ X₁₃`. The tensor product of representations `X` on `H`
and `Y` on `K` is `X ⊠ Y := X₁₃ Y₂₃ ∈ M(B₀(H ⊗̂ K) ⊗_min A)`.

We formalize the complete characterization and explicit reconstruction answering when a
representation `Z` on `H ⊗̂ K` is a tensor product `X ⊠ Y` (for both general invertible
representations and unitary representations, on arbitrary nonzero complex Hilbert spaces `H, K`
with fixed unit vectors `e₀ ∈ H`, `f₀ ∈ K`):

1. Closure: `X ⊠ Y` is a representation (resp. unitary representation) whenever `X` and `Y` are.
2. Fast test with a proposed left factor `X`: `∃ Y, Z = X ⊠ Y` holds iff the natural inclusion
   `B(H) ↪ B(H ⊗̂ K)` intertwines the adjoint coactions `Ad_X` and `Ad_Z`, which is already
   equivalent to checking the single rank-one column equation
   `Z (w_h ⊗ 1) = X₁₃ (w_h ⊗ 1) X₁₃⁻¹ Z` for `w_h = |h⟩⟨e₀| ⊗ 1_K`; moreover, `Y` is unique and
   given explicitly by the slice `(ι_{e₀}* ⊗ 1) X₁₃⁻¹ Z (ι_{e₀} ⊗ 1)`.
3. Symmetric fast test with a proposed right factor `Y`: `∃ X, Z = X ⊠ Y` holds iff the natural
   inclusion `B(K) ↪ B(H ⊗̂ K)` intertwines `Ad_{Y⁻¹}` and `Ad_{Z⁻¹}`, equivalently the single
   rank-one column equation `(w'_k ⊗ 1) Z = Z Y₂₃⁻¹ (w'_k ⊗ 1) Y₂₃` for `w'_k = 1_H ⊗ |k⟩⟨f₀|`;
   moreover, `X` is unique and given explicitly by `(ι_{f₀}* ⊗ 1) Z Y₂₃⁻¹ (ι_{f₀} ⊗ 1)`.
4. Intrinsic test with no proposed factors (unitary representations): `∃ X Y, Z = X ⊠ Y` iff for
   all `h ∈ H`, `T_h := Z (w_h ⊗ 1) Z*` lies on the `H`-leg (commutes with `1_H ⊗ |k⟩⟨f₀| ⊗ 1`
   for all `k ∈ K`) and there exists a partial isometry `v ∈ M(B₀(H) ⊗_min A)` with
   `v* v = |e₀⟩⟨e₀| ⊗ 1`, `(v v*)₁₃ = T_{e₀}`, and `(id ⊗ Δ)(v₁₃) = Z₁ (v₁₃)₂ Z₁* (v₁₃)₁`;
   moreover, explicit closed-form slices reconstruct unitary representations `X, Y` with
   `Z = X ⊠ Y`.
5. Intrinsic test with no proposed factors (general invertible representations): the inverse-row
   generalization using a pair `v, a ∈ M(B₀(H) ⊗_min A)` with `a v = |e₀⟩⟨e₀| ⊗ 1`,
   `(v a)₁₃ = T_{e₀}`, and `(id ⊗ Δ)(v₁₃) = Z₁ (v₁₃)₂ Z₁⁻¹ (v₁₃)₁`, together with explicit
   closed-form reconstruction of invertible representations `X, Y` with `Z = X ⊠ Y`.
-/

namespace OMA.S_mo_409294

open scoped TensorProduct InnerProductSpace

universe u v w

/-- Completed Hilbert space tensor product of two complex inner product spaces. -/
def HilbTensor (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] : Type _ :=
  UniformSpace.Completion (H ⊗[ℂ] K)

noncomputable instance instNormedAddCommGroupHilbTensor
    (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    NormedAddCommGroup (HilbTensor H K) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (H ⊗[ℂ] K)))

noncomputable instance instInnerProductSpaceHilbTensor
    (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    InnerProductSpace ℂ (HilbTensor H K) :=
  inferInstanceAs (InnerProductSpace ℂ (UniformSpace.Completion (H ⊗[ℂ] K)))

instance instCompleteSpaceHilbTensor
    (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    CompleteSpace (HilbTensor H K) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (H ⊗[ℂ] K)))

/-- Tensor product of two bounded linear operators on completed Hilbert space tensor products. -/
noncomputable def opTensor
    {H H' K K' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    (f : H →L[ℂ] H') (g : K →L[ℂ] K') :
    HilbTensor H K →L[ℂ] HilbTensor H' K' :=
  (TensorProduct.mapL f g).completion

/-- Canonical unitary flip `H ⊗̂ K → K ⊗̂ H`. -/
noncomputable def hilbComm (H K : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    HilbTensor H K →L[ℂ] HilbTensor K H :=
  (TensorProduct.commIsometry ℂ H K).toLinearIsometry.toContinuousLinearMap.completion

/-- Canonical unitary associator `(H ⊗̂ K) ⊗̂ L → H ⊗̂ (K ⊗̂ L)`. -/
noncomputable def hilbAssoc (H K L : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] :
    HilbTensor (HilbTensor H K) L →L[ℂ] HilbTensor H (HilbTensor K L) :=
  let eL : HilbTensor (H ⊗[ℂ] K) L →L[ℂ] HilbTensor (HilbTensor H K) L :=
    opTensor (UniformSpace.Completion.toComplL : (H ⊗[ℂ] K) →L[ℂ] HilbTensor H K) (1 : L →L[ℂ] L)
  let eR : HilbTensor H (K ⊗[ℂ] L) →L[ℂ] HilbTensor H (HilbTensor K L) :=
    opTensor (1 : H →L[ℂ] H) (UniformSpace.Completion.toComplL : (K ⊗[ℂ] L) →L[ℂ] HilbTensor K L)
  let a : HilbTensor (H ⊗[ℂ] K) L →L[ℂ] HilbTensor H (K ⊗[ℂ] L) :=
    (TensorProduct.assocIsometry ℂ H K L).toLinearIsometry.toContinuousLinearMap.completion
  eR.comp (a.comp (ContinuousLinearMap.adjoint eL))

/-- Inverse unitary associator `H ⊗̂ (K ⊗̂ L) → (H ⊗̂ K) ⊗̂ L`. -/
noncomputable def hilbAssocSymm (H K L : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] :
    HilbTensor H (HilbTensor K L) →L[ℂ] HilbTensor (HilbTensor H K) L :=
  (hilbAssoc H K L).adjoint

/-- Rank-one operator `|x⟩⟨y|` on a complex Hilbert space `H`, sending `z ↦ ⟪y, z⟫_ℂ • x`. -/
noncomputable def rankOne {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : H →L[ℂ] H :=
  (innerSL ℂ y).smulRight x

/-- Rank-one column operator `|h⟩⟨e₀| ⊗ 1_K` on `H ⊗̂ K`. -/
noncomputable def colRankOneH (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e₀ h : H) : HilbTensor H K →L[ℂ] HilbTensor H K :=
  opTensor (rankOne h e₀) (1 : K →L[ℂ] K)

/-- Rank-one column operator `1_H ⊗ |k⟩⟨f₀|` on `H ⊗̂ K`. -/
noncomputable def colRankOneK (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (f₀ k : K) : HilbTensor H K →L[ℂ] HilbTensor H K :=
  opTensor (1 : H →L[ℂ] H) (rankOne k f₀)

/-- Left tensor insertion `k ↦ h ⊗̂ k : K →L[ℂ] H ⊗̂ K`. -/
noncomputable def tensorLeftInsert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (h : H) : K →L[ℂ] HilbTensor H K :=
  UniformSpace.Completion.toComplL.comp (TensorProduct.mkL ℂ H K h)

/-- Matrix entry `(x, y)` of an operator `X ∈ B(E ⊗̂ ℋ)`, namely `ι_x* X ι_y ∈ B(ℋ)`. -/
noncomputable def matrixEntry
    {E ℋ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) (x y : E) : ℋ →L[ℂ] ℋ :=
  (tensorLeftInsert ℋ x).adjoint ∘L X ∘L tensorLeftInsert ℋ y

/-- Embedding `K ⊗̂ ℋ → (H ⊗̂ K) ⊗̂ ℋ` at a vector `h ∈ H`, sending `k ⊗ ξ ↦ (h ⊗ k) ⊗ ξ`. -/
noncomputable def embedH
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K ℋ : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (h : H) : HilbTensor K ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
  hilbAssocSymm H K ℋ ∘L tensorLeftInsert (HilbTensor K ℋ) h

/-- Embedding `H ⊗̂ ℋ → (H ⊗̂ K) ⊗̂ ℋ` at a vector `k ∈ K`, sending `h ⊗ ξ ↦ (h ⊗ k) ⊗ ξ`. -/
noncomputable def embedK
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (k : K) : HilbTensor H ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
  opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) ∘L embedH H ℋ k

/-- Leg-23 embedding `Y ↦ Y₂₃` from `B(K ⊗̂ ℋ)` into `B((H ⊗̂ K) ⊗̂ ℋ)`. -/
noncomputable def leg23
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K ℋ : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :
    HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
  hilbAssocSymm H K ℋ ∘L opTensor (1 : H →L[ℂ] H) Y ∘L hilbAssoc H K ℋ

/-- Leg-13 embedding `X ↦ X₁₃` from `B(H ⊗̂ ℋ)` into `B((H ⊗̂ K) ⊗̂ ℋ)`. -/
noncomputable def leg13
    (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {H ℋ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ) :
    HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
  opTensor (hilbComm K H) (1 : ℋ →L[ℂ] ℋ) ∘L leg23 K X ∘L
    opTensor (hilbComm H K) (1 : ℋ →L[ℂ] ℋ)

/-- Tensor product of representations `X ⊠ Y := X₁₃ Y₂₃` on `H ⊗̂ K`. -/
noncomputable def tensorProdRep
    {H K ℋ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ)
    (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ) :
    HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ :=
  leg13 K X * leg23 H Y

/-- Leg-12 embedding `X ↦ X₁₂` from `B(E ⊗̂ ℋ)` into `B(E ⊗̂ (ℋ ⊗̂ ℋ))`. -/
noncomputable def rep12
    {E ℋ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) :
    HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ) :=
  hilbAssoc E ℋ ℋ ∘L opTensor X (1 : ℋ →L[ℂ] ℋ) ∘L hilbAssocSymm E ℋ ℋ

/-- Leg-13 embedding `X ↦ X₁₃` from `B(E ⊗̂ ℋ)` into `B(E ⊗̂ (ℋ ⊗̂ ℋ))`. -/
noncomputable def rep13
    {E ℋ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) :
    HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ) :=
  opTensor (1 : E →L[ℂ] E) (hilbComm ℋ ℋ) ∘L rep12 X ∘L
    opTensor (1 : E →L[ℂ] E) (hilbComm ℋ ℋ)

/-- Spatial C*-tensor product `A ⊗_min B ⊆ B(ℋ₁ ⊗̂ ℋ₂)` induced by representations `π₁, π₂`. -/
def spatialTensor
    {A B ℋ₁ ℋ₂ : Type*}
    [CStarAlgebra A] [CStarAlgebra B]
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℂ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℂ ℋ₂] [CompleteSpace ℋ₂]
    (π₁ : A →⋆ₐ[ℂ] (ℋ₁ →L[ℂ] ℋ₁)) (π₂ : B →⋆ₐ[ℂ] (ℋ₂ →L[ℂ] ℋ₂)) :
    Set (HilbTensor ℋ₁ ℋ₂ →L[ℂ] HilbTensor ℋ₁ ℋ₂) :=
  closure (Submodule.span ℂ
    { T : HilbTensor ℋ₁ ℋ₂ →L[ℂ] HilbTensor ℋ₁ ℋ₂ |
      ∃ (a : A) (b : B), T = opTensor (π₁ a) (π₂ b) } : Set _)

/-- The compact-tensor C*-algebra `B₀(E) ⊗_min A ⊆ B(E ⊗̂ ℋ)`. -/
def compactTensor
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A ℋ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ)) :
    Set (HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) :=
  closure (Submodule.span ℂ
    { T : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ |
      ∃ (x y : E) (a : A), T = opTensor (rankOne x y) (π a) } : Set _)

/-- Membership in the multiplier algebra `M(B₀(E) ⊗_min A) ⊆ B(E ⊗̂ ℋ)`, realized canonically as
the idealizer of the nondegenerate C*-algebra `B₀(E) ⊗_min A`. -/
def InMultiplier
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A ℋ : Type*} [CStarAlgebra A]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) : Prop :=
  ∀ T ∈ compactTensor E π, X * T ∈ compactTensor E π ∧ T * X ∈ compactTensor E π

/-- `Xtilde = (id_{B₀(E)} ⊗ Δ)(X)`, characterized entrywise by `Δ(X_{x,y}) = (Xtilde)_{x,y}` for
all `x, y ∈ E`. -/
def IsDeltaImage
    {A ℋ E : Type*} [CStarAlgebra A]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))
    (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ)
    (Xtilde : HilbTensor E (HilbTensor ℋ ℋ) →L[ℂ] HilbTensor E (HilbTensor ℋ ℋ)) : Prop :=
  ∀ x y : E, ∃ a : A, π a = matrixEntry X x y ∧ Δ a = matrixEntry Xtilde x y

/-- Invertible representation `X ∈ M(B₀(E) ⊗_min A)` of `(A, Δ)` on the Hilbert space `E`. -/
def IsRep
    {A ℋ E : Type*} [CStarAlgebra A]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))
    (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) : Prop :=
  InMultiplier E π X ∧
  (∃ X' : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ,
    InMultiplier E π X' ∧ X * X' = 1 ∧ X' * X = 1) ∧
  IsDeltaImage π Δ X (rep12 X * rep13 X)

/-- Unitary representation `X ∈ M(B₀(E) ⊗_min A)` of `(A, Δ)` on the Hilbert space `E`. -/
def IsUnitaryRep
    {A ℋ E : Type*} [CStarAlgebra A]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
    (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ))
    (X : HilbTensor E ℋ →L[ℂ] HilbTensor E ℋ) : Prop :=
  InMultiplier E π X ∧
  X.adjoint * X = 1 ∧ X * X.adjoint = 1 ∧
  IsDeltaImage π Δ X (rep12 X * rep13 X)

theorem main :
    ∀ (A ℋ : Type u) [CStarAlgebra A]
      [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
      (π : A →⋆ₐ[ℂ] (ℋ →L[ℂ] ℋ))
      (Δ : A →⋆ₐ[ℂ] (HilbTensor ℋ ℋ →L[ℂ] HilbTensor ℋ ℋ)),
      Function.Injective π →
      (∀ a : A, Δ a ∈ spatialTensor π π) →
      ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (e₀ : H) (f₀ : K), ‖e₀‖ = 1 → ‖f₀‖ = 1 →
        -- (1) Tensor product of representations is a representation (invertible and unitary).
        (∀ (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ)
           (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ),
          IsRep π Δ X → IsRep π Δ Y → IsRep π Δ (tensorProdRep X Y)) ∧
        (∀ (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ)
           (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ),
          IsUnitaryRep π Δ X → IsUnitaryRep π Δ Y → IsUnitaryRep π Δ (tensorProdRep X Y)) ∧
        -- (2) Fast characterization and explicit unique reconstruction with candidate left factor X.
        (∀ (Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ)
           (X X' : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ),
          IsRep π Δ Z → InMultiplier (HilbTensor H K) π Z' → Z * Z' = 1 → Z' * Z = 1 →
          IsRep π Δ X → InMultiplier H π X' → X * X' = 1 → X' * X = 1 →
            ((∃ Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
                IsRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
              ∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
                leg13 K X * opTensor (colRankOneH K e₀ h) 1 * leg13 K X' * Z) ∧
            ((∃ Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
                IsRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
              ∀ T : H →L[ℂ] H,
                Z * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * Z' =
                  leg13 K X * opTensor (opTensor T (1 : K →L[ℂ] K)) 1 * leg13 K X') ∧
            ((∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
                leg13 K X * opTensor (colRankOneH K e₀ h) 1 * leg13 K X' * Z) →
              let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K X' ∘L Z ∘L embedH K ℋ e₀
              IsRep π Δ Y ∧ Z = tensorProdRep X Y ∧
                ∀ Y₁ : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
                  Z = tensorProdRep X Y₁ → Y₁ = Y)) ∧
        (∀ (Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ)
           (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ),
          IsUnitaryRep π Δ Z → IsUnitaryRep π Δ X →
            ((∃ Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
                IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
              ∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
                leg13 K X * opTensor (colRankOneH K e₀ h) 1 * (leg13 K X).adjoint * Z) ∧
            ((∀ h : H, Z * opTensor (colRankOneH K e₀ h) 1 =
                leg13 K X * opTensor (colRankOneH K e₀ h) 1 * (leg13 K X).adjoint * Z) →
              let Y := (embedH K ℋ e₀).adjoint ∘L (leg13 K X).adjoint ∘L Z ∘L embedH K ℋ e₀
              IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y ∧
                ∀ Y₁ : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ,
                  Z = tensorProdRep X Y₁ → Y₁ = Y)) ∧
        -- (3) Symmetric fast characterization and explicit unique reconstruction with right factor Y.
        (∀ (Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ)
           (Y Y' : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ),
          IsRep π Δ Z → InMultiplier (HilbTensor H K) π Z' → Z * Z' = 1 → Z' * Z = 1 →
          IsRep π Δ Y → InMultiplier K π Y' → Y * Y' = 1 → Y' * Y = 1 →
            ((∃ X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
                IsRep π Δ X ∧ Z = tensorProdRep X Y) ↔
              ∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
                Z * leg23 H Y' * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) ∧
            ((∃ X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
                IsRep π Δ X ∧ Z = tensorProdRep X Y) ↔
              ∀ S : K →L[ℂ] K,
                Z' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * Z =
                  leg23 H Y' * opTensor (opTensor (1 : H →L[ℂ] H) S) 1 * leg23 H Y) ∧
            ((∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
                Z * leg23 H Y' * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) →
              let X := (embedK H ℋ f₀).adjoint ∘L Z ∘L leg23 H Y' ∘L embedK H ℋ f₀
              IsRep π Δ X ∧ Z = tensorProdRep X Y ∧
                ∀ X₁ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
                  Z = tensorProdRep X₁ Y → X₁ = X)) ∧
        (∀ (Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ)
           (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ),
          IsUnitaryRep π Δ Z → IsUnitaryRep π Δ Y →
            ((∃ X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
                IsUnitaryRep π Δ X ∧ Z = tensorProdRep X Y) ↔
              ∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
                Z * (leg23 H Y).adjoint * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) ∧
            ((∀ k : K, opTensor (colRankOneK H f₀ k) 1 * Z =
                Z * (leg23 H Y).adjoint * opTensor (colRankOneK H f₀ k) 1 * leg23 H Y) →
              let X := (embedK H ℋ f₀).adjoint ∘L Z ∘L (leg23 H Y).adjoint ∘L embedK H ℋ f₀
              IsUnitaryRep π Δ X ∧ Z = tensorProdRep X Y ∧
                ∀ X₁ : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
                  Z = tensorProdRep X₁ Y → X₁ = X)) ∧
        -- (4) Intrinsic test and reconstruction with no proposed factors (unitary representations).
        (∀ (Z : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ),
          IsUnitaryRep π Δ Z →
            ((∃ (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ)
                (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ),
                IsUnitaryRep π Δ X ∧ IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
              (∀ (h : H) (k : K),
                Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z.adjoint)
                  (opTensor (colRankOneK H f₀ k) 1)) ∧
              ∃ v : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
                InMultiplier H π v ∧
                v.adjoint * v = opTensor (rankOne e₀ e₀) 1 ∧
                leg13 K (v * v.adjoint) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z.adjoint ∧
                IsDeltaImage π Δ (leg13 K v)
                  (rep12 Z * rep13 (leg13 K v) * (rep12 Z).adjoint * rep12 (leg13 K v))) ∧
            (∀ v : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
              (∀ (h : H) (k : K),
                Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z.adjoint)
                  (opTensor (colRankOneK H f₀ k) 1)) →
              InMultiplier H π v →
              v.adjoint * v = opTensor (rankOne e₀ e₀) 1 →
              leg13 K (v * v.adjoint) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z.adjoint →
              IsDeltaImage π Δ (leg13 K v)
                (rep12 Z * rep13 (leg13 K v) * (rep12 Z).adjoint * rep12 (leg13 K v)) →
              let Y := (embedH K ℋ e₀).adjoint ∘L (leg13 K v).adjoint ∘L Z ∘L embedH K ℋ e₀
              let X := (embedK H ℋ f₀).adjoint ∘L (Z * leg23 H Y.adjoint) ∘L embedK H ℋ f₀
              IsUnitaryRep π Δ X ∧ IsUnitaryRep π Δ Y ∧ Z = tensorProdRep X Y)) ∧
        -- (5) Intrinsic test and reconstruction with no proposed factors (invertible representations).
        (∀ (Z Z' : HilbTensor (HilbTensor H K) ℋ →L[ℂ] HilbTensor (HilbTensor H K) ℋ),
          IsRep π Δ Z → InMultiplier (HilbTensor H K) π Z' → Z * Z' = 1 → Z' * Z = 1 →
            ((∃ (X : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ)
                (Y : HilbTensor K ℋ →L[ℂ] HilbTensor K ℋ),
                IsRep π Δ X ∧ IsRep π Δ Y ∧ Z = tensorProdRep X Y) ↔
              (∀ (h : H) (k : K),
                Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
                  (opTensor (colRankOneK H f₀ k) 1)) ∧
              ∃ v a : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
                InMultiplier H π v ∧ InMultiplier H π a ∧
                a * v = opTensor (rankOne e₀ e₀) 1 ∧
                leg13 K (v * a) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z' ∧
                IsDeltaImage π Δ (leg13 K v)
                  (rep12 Z * rep13 (leg13 K v) * rep12 Z' * rep12 (leg13 K v))) ∧
            (∀ v a : HilbTensor H ℋ →L[ℂ] HilbTensor H ℋ,
              (∀ (h : H) (k : K),
                Commute (Z * opTensor (colRankOneH K e₀ h) 1 * Z')
                  (opTensor (colRankOneK H f₀ k) 1)) →
              InMultiplier H π v → InMultiplier H π a →
              a * v = opTensor (rankOne e₀ e₀) 1 →
              leg13 K (v * a) = Z * opTensor (colRankOneH K e₀ e₀) 1 * Z' →
              IsDeltaImage π Δ (leg13 K v)
                (rep12 Z * rep13 (leg13 K v) * rep12 Z' * rep12 (leg13 K v)) →
              let Y := (embedH K ℋ e₀).adjoint ∘L leg13 K a ∘L Z ∘L embedH K ℋ e₀
              let Y' := (embedH K ℋ e₀).adjoint ∘L Z' ∘L leg13 K v ∘L embedH K ℋ e₀
              let X := (embedK H ℋ f₀).adjoint ∘L (Z * leg23 H Y') ∘L embedK H ℋ f₀
              IsRep π Δ X ∧ IsRep π Δ Y ∧ Z = tensorProdRep X Y)) := by
  sorry

end OMA.S_mo_409294
