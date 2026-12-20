import Mathlib

/-!
# Elementary proof of lack of phase transition in Ising models with external fields

Source: https://mathoverflow.net/questions/152448
Credit: @chenyangsu

Consider the ferromagnetic nearest-neighbor Ising model on the square lattice `ℤ × ℤ`
with nonnegative coupling `J ≥ 0`, constant nonzero external magnetic field `h ≠ 0`,
and nonnegative inverse temperature `β ≥ 0`. For every finite volume `Λ : Finset (ℤ × ℤ)`
and boundary condition `η : ℤ × ℤ → Bool`, the finite-volume Gibbs measure assigns weight
`exp(-β * H_{Λ, J, h}(σ))` to each spin configuration `σ : Λ → Bool` extended by `η`
outside `Λ`, where `H_{Λ, J, h}` sums `-J * σ_u * σ_v` once over every interior and
boundary nearest-neighbor edge incident to `Λ` and `-h * σ_u` over every `u ∈ Λ`.

For every local observable `f : (ℤ × ℤ → Bool) → ℝ` depending only on a finite set
`A : Finset (ℤ × ℤ)` (in particular every cylinder event indicator), the finite-volume
Gibbs expectations under the all-plus and all-minus boundary conditions both converge
along the directed net of all finite volumes `Λ` (ordered by inclusion) to the same limit.
-/

open scoped BigOperators

namespace OMA.S_mo_152448

def spin (b : Bool) : ℝ :=
  if b then 1 else -1

def neighbors (v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)}

def extend (Λ : Finset (ℤ × ℤ)) (η : ℤ × ℤ → Bool) (σ : Λ → Bool) : ℤ × ℤ → Bool :=
  fun v => if hv : v ∈ Λ then σ ⟨v, hv⟩ else η v

noncomputable def interiorEnergy (Λ : Finset (ℤ × ℤ)) (s : ℤ × ℤ → Bool) : ℝ :=
  (∑ u ∈ Λ, ∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ), spin (s u) * spin (s v)) / 2

noncomputable def boundaryEnergy (Λ : Finset (ℤ × ℤ)) (s : ℤ × ℤ → Bool) : ℝ :=
  ∑ u ∈ Λ, ∑ w ∈ (neighbors u).filter (fun w => w ∉ Λ), spin (s u) * spin (s w)

noncomputable def magnetization (Λ : Finset (ℤ × ℤ)) (s : ℤ × ℤ → Bool) : ℝ :=
  ∑ u ∈ Λ, spin (s u)

noncomputable def hamiltonian (Λ : Finset (ℤ × ℤ)) (J h : ℝ) (s : ℤ × ℤ → Bool) : ℝ :=
  -(J * (interiorEnergy Λ s + boundaryEnergy Λ s) + h * magnetization Λ s)

noncomputable def boltzmannWeight (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (σ : Λ → Bool) : ℝ :=
  Real.exp (-β * hamiltonian Λ J h (extend Λ η σ))

noncomputable def partitionFunction (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) : ℝ :=
  ∑ σ : Λ → Bool, boltzmannWeight Λ β J h η σ

noncomputable def gibbsExp (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (f : (ℤ × ℤ → Bool) → ℝ) : ℝ :=
  (∑ σ : Λ → Bool, boltzmannWeight Λ β J h η σ * f (extend Λ η σ)) /
    partitionFunction Λ β J h η

def plusBC : ℤ × ℤ → Bool :=
  fun _ => true

def minusBC : ℤ × ℤ → Bool :=
  fun _ => false

def isLocal (A : Finset (ℤ × ℤ)) (f : (ℤ × ℤ → Bool) → ℝ) : Prop :=
  ∀ σ τ : ℤ × ℤ → Bool, (∀ v ∈ A, σ v = τ v) → f σ = f τ

theorem main :
    ∀ (β J h : ℝ), 0 ≤ β → 0 ≤ J → h ≠ 0 →
      ∀ (A : Finset (ℤ × ℤ)) (f : (ℤ × ℤ → Bool) → ℝ), isLocal A f →
        ∃ I : ℝ,
          Filter.Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ β J h plusBC f)
            Filter.atTop (nhds I) ∧
          Filter.Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ β J h minusBC f)
            Filter.atTop (nhds I) := by
  sorry

end OMA.S_mo_152448
