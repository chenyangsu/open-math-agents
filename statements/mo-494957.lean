import Mathlib

/-!
# Synthetic Differential Geometry and Machine Precision: Is there a conceptual link?

Source: https://mathoverflow.net/questions/494957
Asker: Guillaume Couffignal
Credit: @chenyangsu (formalizing the mathematical comparison framework of @PianothShaveck,
notes #2441736 and #2441914)

MathOverflow 494957 asks whether there is a conceptual link between the nilpotent infinitesimals
`D = {ε ∈ R | ε ^ 2 = 0}` governed by the Kock-Lawvere axiom of Synthetic Differential Geometry
(SDG) and the finite-resolution limit `ε_machine` of numerical representations (such as IEEE
floating-point arithmetic), raising two obstructions (nilpotency versus Archimedean real numbers,
and intuitionistic topos logic versus classical discrete models) with motivation from
finite-dimensional statistical geometry (the Fisher-Rao metric on the open probability simplex
`Δ̊_n`).

We formalize the exact mathematical comparison establishing both why SDG works functorially and
precisely where the analogy with classical finite-precision arithmetic breaks down:
1. Functor-of-points Kock-Lawvere property (algebraic SDG): over any commutative ring `R`, every
   natural transformation `η : D ⇒ 𝔸¹` on the category of commutative `R`-algebras (where
   `D(A) = {ε ∈ A | ε ^ 2 = 0}`) is uniquely affine,
   `η_A(ε) = algebraMap R A a + algebraMap R A b * ε` for a unique pair `(a, b) ∈ R × R`.
2. Archimedean and classical set-level obstructions:
   - On the Archimedean real line `ℝ`, nilpotent infinitesimals collapse (`D(ℝ) = {0}`), every
     positive threshold `ε > 0` satisfies `ε ^ 2 ≠ 0` and has an integer multiple exceeding `1`,
     and metric indistinguishability `|x - y| < ε` fails transitivity.
   - Over any commutative ring `A` containing a nonzero square-zero element, classical logic
     yields a set function `D(A) → A` that is not affine. Consequently, no nontrivial commutative
     ring `A` satisfies the classical set-level Kock-Lawvere property.
3. Fisher-Rao statistical geometry on the open probability simplex `Δ̊_n`:
   - For every interior distribution `p ∈ Δ̊_n`, the fiber of dual-number simplex points
     `γ : Fin (n + 1) → DualNumber ℝ` over `p` (`fst (γ i) = p i` and `∑ i, γ i = 1`) corresponds
     bijectively to the tangent space `T_p Δ̊_n = {v | ∑ i, v i = 0}` via the SDG 1-jet
     `simplexJet p v`.
   - For every finite representable grid `F : Finset ℝ`, every nearest-point rounding map
     `round : ℝ → ℝ` onto `F`, every interior point `p ∈ Δ̊_n` with coordinates in `F`, and every
     nonzero tangent vector `v ∈ T_p Δ̊_n`:
     (a) the Fisher-Rao squared norm `g_p(v, v) = ∑_i v_i ^ 2 / p_i` is strictly positive,
     (b) the SDG dual-number 1-jet `simplexJet p v` lies in the dual-number open simplex (sums to
         `1` with unit coordinates), is distinct from the trivial jet `simplexJet p 0`, and
         faithfully recovers `(p, v)`,
     (c) yet `round` collapses an entire uniform Fisher-Rao neighborhood around `p` onto `p`, and
         in particular there exists `δ > 0` such that `round (p i + t * v i) = p i` for all
         `|t| < δ` and all coordinates `i`, erasing every nonzero tangent direction locally.
-/

namespace OMA.S_mo_494957

universe u

/-- The first-order infinitesimal locus `D(A) = {ε ∈ A | ε ^ 2 = 0}` of a commutative ring `A`. -/
def Infinitesimals (A : Type u) [CommRing A] : Type u :=
  {ε : A // ε ^ 2 = 0}

/-- Pushforward of a first-order infinitesimal along an `R`-algebra homomorphism. -/
def mapInfinitesimal {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (d : Infinitesimals A) :
    Infinitesimals B :=
  ⟨φ d.1, by rw [← map_pow, d.2, map_zero]⟩

/-- A natural transformation `η : D ⇒ 𝔸¹` on the category of commutative `R`-algebras:
a family of maps `η_A : D(A) → A` commuting with every `R`-algebra homomorphism. -/
structure NaturalInfinitesimalMap (R : Type u) [CommRing R] where
  app : ∀ (A : Type u) [CommRing A] [Algebra R A], Infinitesimals A → A
  naturality : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (d : Infinitesimals A),
    app B (mapInfinitesimal φ d) = φ (app A d)

/-- The classical set-level Kock-Lawvere property on a commutative ring `A`: every set-theoretic
function `D(A) → A` is uniquely of the affine form `ε ↦ a + b * ε`. -/
def HasSetLevelKockLawvere (A : Type u) [CommRing A] : Prop :=
  ∀ f : Infinitesimals A → A, ∃! ab : A × A, ∀ d : Infinitesimals A, f d = ab.1 + ab.2 * d.1

/-- A map `round : ℝ → ℝ` is a nearest-point rounding onto a finite set `F : Finset ℝ` of
representable real numbers if every value lies in `F` and minimizes Euclidean distance to `x`
among all elements of `F`. -/
def IsNearestRounding (F : Finset ℝ) (round : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, round x ∈ F) ∧ ∀ x : ℝ, ∀ y ∈ F, |x - round x| ≤ |x - y|

/-- The open probability simplex `Δ̊_n = {p ∈ ℝ^{n+1} | (∀ i, 0 < p i) ∧ ∑ i, p i = 1}`. -/
def OpenSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {p | (∀ i : Fin (n + 1), 0 < p i) ∧ ∑ i : Fin (n + 1), p i = 1}

/-- The tangent space `T_p Δ̊_n = {v ∈ ℝ^{n+1} | ∑ i, v i = 0}` to the open probability simplex. -/
def SimplexTangent (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {v | ∑ i : Fin (n + 1), v i = 0}

/-- The Fisher-Rao Riemannian inner product `g_p(u, v) = ∑_i (u_i * v_i) / p_i` on `T_p Δ̊_n`. -/
noncomputable def fisherRaoMetric {n : ℕ} (p u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), u i * v i / p i

/-- The SDG first-order jet `p + ε v ∈ (DualNumber ℝ)^{n+1}` representing the infinitesimal
tangent displacement along `v` at `p`. -/
noncomputable def simplexJet {n : ℕ} (p v : Fin (n + 1) → ℝ) : Fin (n + 1) → DualNumber ℝ :=
  fun i => algebraMap ℝ (DualNumber ℝ) (p i) + algebraMap ℝ (DualNumber ℝ) (v i) * DualNumber.eps

theorem main :
    -- (1) Functor-of-points Kock-Lawvere property over every commutative ring `R`
    (∀ (R : Type u) [CommRing R] (η : NaturalInfinitesimalMap R),
      ∃! ab : R × R, ∀ (A : Type u) [CommRing A] [Algebra R A] (d : Infinitesimals A),
        η.app A d = algebraMap R A ab.1 + algebraMap R A ab.2 * d.1) ∧
    -- (2a) Archimedean collapse on `ℝ` and non-transitivity of threshold indistinguishability
    (∀ d : Infinitesimals ℝ, d.1 = 0) ∧
    (∀ ε : ℝ, 0 < ε →
      ε ^ 2 ≠ 0 ∧
      (∃ N : ℕ, 1 < (N : ℝ) * ε) ∧
      (∃ x y z : ℝ, |x - y| < ε ∧ |y - z| < ε ∧ ¬ |x - z| < ε)) ∧
    -- (2b) Classical set-level Kock-Lawvere fails on rings with nilpotents and on all nontrivial rings
    (∀ (A : Type u) [CommRing A], (∃ d : Infinitesimals A, d.1 ≠ 0) →
      ∃ f : Infinitesimals A → A,
        ¬ ∃ ab : A × A, ∀ d : Infinitesimals A, f d = ab.1 + ab.2 * d.1) ∧
    (∀ (A : Type u) [CommRing A] [Nontrivial A], ¬ HasSetLevelKockLawvere A) ∧
    -- (3) Fisher-Rao open-simplex geometry: SDG dual-number jets vs finite-precision rounding
    (∀ (n : ℕ) (p : Fin (n + 1) → ℝ), p ∈ OpenSimplex n →
      (∀ γ : Fin (n + 1) → DualNumber ℝ,
        (∀ i : Fin (n + 1), TrivSqZeroExt.fst (γ i) = p i) →
        ((∑ i : Fin (n + 1), γ i = 1) ↔
          (fun i => TrivSqZeroExt.snd (γ i)) ∈ SimplexTangent n ∧
          γ = simplexJet p (fun i => TrivSqZeroExt.snd (γ i)))) ∧
      (∀ (F : Finset ℝ) (round : ℝ → ℝ),
        IsNearestRounding F round → (∀ i : Fin (n + 1), p i ∈ F) →
        (∃ δ : ℝ, 0 < δ ∧
          ∀ w : Fin (n + 1) → ℝ, w ∈ SimplexTangent n → fisherRaoMetric p w w < δ ^ 2 →
            ∀ i : Fin (n + 1), round (p i + w i) = p i) ∧
        (∀ v : Fin (n + 1) → ℝ, v ∈ SimplexTangent n → v ≠ 0 →
          0 < fisherRaoMetric p v v ∧
          (∑ i : Fin (n + 1), simplexJet p v i = 1) ∧
          (∀ i : Fin (n + 1), IsUnit (simplexJet p v i)) ∧
          simplexJet p v ≠ simplexJet p 0 ∧
          (∀ i : Fin (n + 1),
            TrivSqZeroExt.fst (simplexJet p v i) = p i ∧
            TrivSqZeroExt.snd (simplexJet p v i) = v i) ∧
          ∃ δ : ℝ, 0 < δ ∧
            ∀ t : ℝ, |t| < δ → ∀ i : Fin (n + 1), round (p i + t * v i) = p i))) := by
  sorry

end OMA.S_mo_494957
