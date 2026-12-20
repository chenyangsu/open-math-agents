import Mathlib

/-!
# Are $p$-adic analytic Lie extensions asymptotically bad?

Source: https://mathoverflow.net/questions/347021
Credit: @chenyangsu

The root discriminant of a number field $F$ is $|D_F|^{1 / [F : \mathbb{Q}]}$, where $D_F$ is the
absolute discriminant of $F$. Given a number field $K$ and an infinite extension $L / K$, we say
$L / K$ is asymptotically good if there is no infinite sequence of distinct finite intermediate
subfields of $L / K$ with root discriminant tending to infinity; otherwise we say $L / K$ is
asymptotically bad.

The question asks whether every infinite $p$-adic analytic Lie extension $L / K$ (an infinite
Galois extension whose Galois group $\mathrm{Gal}(L / K)$, equipped with the Krull topology, is a
compact $p$-adic analytic Lie group) is asymptotically bad. By Lazard's and Cartan's theorems, a
topological group is a compact $p$-adic analytic Lie group if and only if it is compact and admits
a continuous injective group homomorphism into $\mathrm{GL}_d(\mathbb{Z}_p)$ for some
$d \in \mathbb{N}$.
-/

namespace OMA.S_mo_347021

/-- The root discriminant of a number field `F`, defined as `|Δ_F|^(1 / [F : ℚ])`. -/
noncomputable def rootDiscr (F : Type*) [Field F] [NumberField F] : ℝ :=
  (|(NumberField.discr F : ℝ)|) ^ ((Module.finrank ℚ F : ℝ)⁻¹)

/-- The root discriminant of a finite intermediate subfield `E` of an extension `L / K`
of a number field `K`. -/
noncomputable def intermediateRootDiscr {K : Type*} [Field K] [NumberField K]
    {L : Type*} [Field L] [Algebra K L]
    (E : IntermediateField K L) (hE : FiniteDimensional K E) : ℝ :=
  letI : NumberField E := NumberField.of_module_finite K E
  rootDiscr E

/-- An extension `L / K` of a number field `K` is asymptotically good if there is no infinite
sequence of distinct finite intermediate subfields of `L / K` whose root discriminants tend to
infinity. -/
def IsAsymptoticallyGood (K : Type*) [Field K] [NumberField K]
    (L : Type*) [Field L] [Algebra K L] : Prop :=
  ¬ ∃ (F : ℕ → IntermediateField K L) (hfin : ∀ n, FiniteDimensional K (F n)),
    Function.Injective F ∧
    Filter.Tendsto (fun n => intermediateRootDiscr (F n) (hfin n))
      Filter.atTop Filter.atTop

/-- An extension `L / K` of a number field `K` is asymptotically bad if it is not
asymptotically good. -/
def IsAsymptoticallyBad (K : Type*) [Field K] [NumberField K]
    (L : Type*) [Field L] [Algebra K L] : Prop :=
  ¬ IsAsymptoticallyGood K L

/-- A topological group `G` is a compact `p`-adic analytic Lie group if it is compact and
(by Lazard's and Cartan's theorems) admits a continuous injective group homomorphism into
`GL_d(ℤ_p)` for some `d : ℕ`. -/
def IsCompactPadicLieGroup (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G] :
    Prop :=
  CompactSpace G ∧
    ∃ (d : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℤ_[p]),
      Continuous ρ ∧ Function.Injective ρ

/-- Every infinite `p`-adic analytic Lie extension of a number field is asymptotically bad. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [Field K] [NumberField K]
      (L : Type) [Field L] [Algebra K L] [IsGalois K L],
      ¬ FiniteDimensional K L →
      IsCompactPadicLieGroup p (L ≃ₐ[K] L) →
      IsAsymptoticallyBad K L := by
  sorry

end OMA.S_mo_347021
