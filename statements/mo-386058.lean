import Mathlib

/-!
# Span of parabolic inductions of discrete series representations

Source: https://mathoverflow.net/questions/386058
Credit: @chenyangsu

Question (David Hansen). Let `G` be the `ℚ_p`-points of a reductive group, `Rep(G)` the category of
finite-length admissible smooth complex representations, `R(G)` its Grothendieck group, and `S` the set
of objects `ind_P^G σ` with `P = M U` a standard parabolic and `σ` an irreducible (essentially) discrete
series representation of `M` (`P = G` allowed). Property P3: the elements of `S` span `R(G) ⊗ ℚ`.
Is there any chance that P3 is always true? If not, is there a standard example of `G` where it fails?

Formalization. Mathlib has no general `p`-adic reductive groups, so we state the claim that P3 is always
true for the family `G = SL₂(ℚ_p)`, `p` prime (a special case of the universal claim; a disproof of
`main` therefore answers the question negatively). Conventions:

* `G p = SL₂(ℚ_p)` with Mathlib's topology (subspace of `2 × 2` matrices over `ℚ_p`) and the Borel
  σ-algebra.
* A representation is a `ℂ`-linear action `ρ : Representation ℂ H V` on a vector space `V : Type`.
  Every finite-length admissible representation of `SL₂(ℚ_p)` has countable dimension, so restricting
  the underlying spaces to `Type` loses no isomorphism class.
* Smooth: every vector has an open stabilizer. Admissible: the vectors fixed by any compact open subgroup
  form a finite-dimensional space. Finite length: there is a composition series of `G`-stable subspaces
  with no `G`-stable subspace strictly between consecutive terms.
* `R(G)` is the free abelian group on the objects of `Rep(G)` modulo `[B] - [A] - [C]` for every short
  exact sequence `0 → A → B → C → 0` of `G`-equivariant linear maps (this also identifies isomorphic
  objects).
* Standard parabolics of `SL₂` (w.r.t. the upper triangular Borel `B = T U`): `P = B` with Levi
  `T = {diag(a, a⁻¹)} ≅ ℚ_pˣ`, and `P = G`.
* For `P = B`: `T` is abelian and equals its own center, so every irreducible smooth representation `σ`
  of `T ≅ ℚ_pˣ` is essentially square integrable. The normalized induction `ind_B^G σ` is the space of
  `f : G → V_σ` with `f (b x) = δ_B(b)^(1/2) σ(a) f(x)` for `b = (a, y; 0, a⁻¹)`, where
  `δ_B(b)^(1/2) = ‖a‖_p`, and `f` right-invariant under some open subgroup; `G` acts by right
  translation. An object of `Rep(G)` lies in `S` (case `P = B`) if it is isomorphic to such a space.
* For `P = G`: `SL₂(ℚ_p)` has finite center and no nontrivial characters, so essentially discrete
  series = discrete series: irreducible representations all of whose matrix coefficients
  `g ↦ ℓ (ρ g v)` (with `ℓ` a smooth linear functional, i.e. fixed by an open subgroup) are square
  integrable for a (equivalently, every) Haar measure on `G`.
* P3 is stated literally as `Submodule.span ℚ (1 ⊗ S) = ⊤` in `ℚ ⊗[ℤ] R(G)`.
-/

open MeasureTheory TensorProduct

namespace OMA.S_mo_386058

/-- The group `SL₂(ℚ_p)`. -/
abbrev G (p : ℕ) [Fact p.Prime] : Type := Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]

/-- The Borel σ-algebra on `SL₂(ℚ_p)`. -/
noncomputable instance instMeasurableSpaceG (p : ℕ) [Fact p.Prime] : MeasurableSpace (G p) := borel (G p)

noncomputable instance instBorelSpaceG (p : ℕ) [Fact p.Prime] : BorelSpace (G p) := ⟨rfl⟩

/-- A complex linear representation of a group `H` on a vector space `V : Type`. -/
structure CRep (H : Type) [Group H] where
  V : Type
  [instACG : AddCommGroup V]
  [instMod : Module ℂ V]
  ρ : Representation ℂ H V

instance CRep.instAddCommGroupV {H : Type} [Group H] (X : CRep H) : AddCommGroup X.V := X.instACG

instance CRep.instModuleV {H : Type} [Group H] (X : CRep H) : Module ℂ X.V := X.instMod

section General

variable {H : Type} [Group H] [TopologicalSpace H] {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Smooth: every vector has an open stabilizer. -/
def IsSmooth (ρ : Representation ℂ H V) : Prop :=
  ∀ v : V, IsOpen {g : H | ρ g v = v}

/-- The subspace of vectors fixed by a subgroup `K`. -/
def fixedBy (ρ : Representation ℂ H V) (K : Subgroup H) : Submodule ℂ V where
  carrier := {v | ∀ k ∈ K, ρ k v = v}
  add_mem' := by
    intro a b ha hb k hk
    simp [map_add, ha k hk, hb k hk]
  zero_mem' := by
    intro k _
    simp
  smul_mem' := by
    intro c a ha k hk
    simp [map_smul, ha k hk]

/-- Admissible: the vectors fixed by any compact open subgroup form a finite-dimensional space. -/
def IsAdmissible (ρ : Representation ℂ H V) : Prop :=
  ∀ K : Subgroup H, IsOpen (K : Set H) → IsCompact (K : Set H) → FiniteDimensional ℂ (fixedBy ρ K)

/-- A `G`-stable subspace. -/
def IsStable (ρ : Representation ℂ H V) (W : Submodule ℂ V) : Prop :=
  ∀ g : H, ∀ w ∈ W, ρ g w ∈ W

/-- Irreducible: nonzero, and the only stable subspaces are `0` and everything. -/
def IsIrreducible (ρ : Representation ℂ H V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule ℂ V, IsStable ρ W → W = ⊥ ∨ W = ⊤

/-- Finite length: a composition series of stable subspaces. -/
def HasFiniteLength (ρ : Representation ℂ H V) : Prop :=
  ∃ (n : ℕ) (c : Fin (n + 1) → Submodule ℂ V),
    (∀ i, IsStable ρ (c i)) ∧ c 0 = ⊥ ∧ c (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, c i.castSucc < c i.succ ∧
      ∀ W : Submodule ℂ V, IsStable ρ W → c i.castSucc ≤ W → W ≤ c i.succ →
        W = c i.castSucc ∨ W = c i.succ

end General

/-- A short exact sequence `0 → A → B → C → 0` of representations. -/
def IsShortExact {H : Type} [Group H] (A B C : CRep H) : Prop :=
  ∃ (i : A.V →ₗ[ℂ] B.V) (q : B.V →ₗ[ℂ] C.V),
    (∀ g a, i (A.ρ g a) = B.ρ g (i a)) ∧ (∀ g b, q (B.ρ g b) = C.ρ g (q b)) ∧
    Function.Injective i ∧ Function.Surjective q ∧ LinearMap.range i = LinearMap.ker q

/-- The objects of `Rep(G)`: finite-length admissible smooth complex representations of `SL₂(ℚ_p)`. -/
def RepG (p : ℕ) [Fact p.Prime] : Type 1 :=
  {X : CRep (G p) // IsSmooth X.ρ ∧ IsAdmissible X.ρ ∧ HasFiniteLength X.ρ}

/-- The relations `[B] - [A] - [C]` of the Grothendieck group. -/
def sesRelations (p : ℕ) [Fact p.Prime] : AddSubgroup (FreeAbelianGroup (RepG p)) :=
  AddSubgroup.closure {x | ∃ A B C : RepG p, IsShortExact A.1 B.1 C.1 ∧
    x = FreeAbelianGroup.of B - FreeAbelianGroup.of A - FreeAbelianGroup.of C}

/-- The Grothendieck group `R(G)` of `Rep(G)`. -/
abbrev Groth (p : ℕ) [Fact p.Prime] : Type 1 :=
  FreeAbelianGroup (RepG p) ⧸ sesRelations p

/-- The class of an object in `R(G)`. -/
def cls (p : ℕ) [Fact p.Prime] (X : RepG p) : Groth p :=
  QuotientAddGroup.mk (FreeAbelianGroup.of X)

/-- The element `(a, y; 0, a⁻¹)` of the Borel subgroup `B`. -/
noncomputable def upper (p : ℕ) [Fact p.Prime] (a : ℚ_[p]ˣ) (y : ℚ_[p]) : G p :=
  ⟨!![(a : ℚ_[p]), y; 0, ((a⁻¹ : ℚ_[p]ˣ) : ℚ_[p])], by simp [Matrix.det_fin_two_of]⟩

/-- `f` lies in the normalized parabolic induction `ind_B^G σ`. -/
def IsInInd (p : ℕ) [Fact p.Prime] (σ : CRep ℚ_[p]ˣ) (f : G p → σ.V) : Prop :=
  (∀ (a : ℚ_[p]ˣ) (y : ℚ_[p]) (x : G p),
      f (upper p a y * x) = ((‖(a : ℚ_[p])‖ : ℝ) : ℂ) • σ.ρ a (f x)) ∧
    ∃ K : Subgroup (G p), IsOpen (K : Set (G p)) ∧ ∀ x : G p, ∀ k ∈ K, f (x * k) = f x

/-- `X` is isomorphic to `ind_B^G σ` (with `G` acting on `ind_B^G σ` by right translation). -/
def IsIsoToInd (p : ℕ) [Fact p.Prime] (X : CRep (G p)) (σ : CRep ℚ_[p]ˣ) : Prop :=
  ∃ e : X.V →ₗ[ℂ] (G p → σ.V), Function.Injective e ∧ Set.range e = {f | IsInInd p σ f} ∧
    ∀ (g : G p) (v : X.V) (x : G p), e (X.ρ g v) x = e v (x * g)

/-- Discrete series of `SL₂(ℚ_p)`: irreducible with square-integrable matrix coefficients. -/
def IsDiscreteSeries (p : ℕ) [Fact p.Prime] (X : CRep (G p)) : Prop :=
  IsIrreducible X.ρ ∧ ∃ μ : Measure (G p), μ.IsHaarMeasure ∧
    ∀ (v : X.V) (ℓ : Module.Dual ℂ X.V), IsOpen {g : G p | ℓ ∘ₗ X.ρ g = ℓ} →
      MemLp (fun g : G p => ℓ (X.ρ g v)) 2 μ

/-- The set `S ⊂ R(G)`: classes of `ind_B^G σ` (`σ` irreducible smooth of `T ≅ ℚ_pˣ`) and of
discrete series of `G` (the case `P = G`). -/
def S (p : ℕ) [Fact p.Prime] : Set (Groth p) :=
  {x | ∃ X : RepG p, x = cls p X ∧
    ((∃ σ : CRep ℚ_[p]ˣ, IsSmooth σ.ρ ∧ IsIrreducible σ.ρ ∧ IsIsoToInd p X.1 σ) ∨
      IsDiscreteSeries p X.1)}

/-- P3 for `SL₂(ℚ_p)` for every prime `p`: the elements of `S` span `R(G) ⊗ ℚ`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    Submodule.span ℚ ((fun x : Groth p => (1 : ℚ) ⊗ₜ[ℤ] x) '' S p) = ⊤ := by
  sorry

end OMA.S_mo_386058
