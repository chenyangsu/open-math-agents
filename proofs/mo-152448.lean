import OMAStatements.S_mo_152448

open scoped BigOperators
open OMA.S_mo_152448 Filter Topology

/-!
# Elementary finite-counting proof of lack of phase transition in the 2D Ising model with nonzero external field

We prove `OMA.S_mo_152448.main` without Lee-Yang, GHS, or infinite-volume free energy:
1. Ahlswede-Daykin four-functions theorem on Boolean cubes gives Holley monotonicity in
   boundary conditions and, via DLR factorization, domain monotonicity in finite volumes.
2. A two-copy expansion in spin and agreement variables assigns each interior edge one of
   three nonnegative states (unoccupied, occupied-unmarked, occupied-marked). Agreement color
   is constant on each occupied connected component, and handshaking implies an even number of
   odd-marked-degree vertices per component, yielding a quadratic finite tilt bound on the
   free-boundary partition function.
3. Comparing plus, minus, and free partition functions via surface cost and Jensen gives an
   O(1 / (delta * L)) + O(delta) bound on the box-averaged magnetization gap, which by
   translation invariance and domain monotonicity forces the origin magnetization gap to 0.
4. Monotone decomposition of all-plus indicators and Mobius expansion of cylinder events
   yield common thermodynamic limits along all finite volumes for every local observable.
-/

namespace OMA.P_mo_152448

/-! ## Section 1: Basic properties of spins, lattice neighbors, and Gibbs expectations -/

private lemma spin_true : spin true = 1 := rfl
private lemma spin_false : spin false = -1 := rfl

private lemma spin_not (b : Bool) : spin (!b) = -spin b := by
  cases b <;> simp [spin]

private lemma spin_beq (a b : Bool) : spin (a == b) = spin a * spin b := by
  cases a <;> cases b <;> simp [spin]

private lemma spin_sq (b : Bool) : spin b ^ 2 = 1 := by
  cases b <;> simp [spin]

private lemma abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

private lemma spin_le_spin {a b : Bool} (h : a ≤ b) : spin a ≤ spin b := by
  cases a <;> cases b
  · simp [spin]
  · norm_num [spin]
  · exact absurd h (by decide)
  · simp [spin]

private lemma spin_pow_even {k : ℕ} (hk : Even k) (b : Bool) : spin b ^ k = 1 := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, pow_mul, spin_sq, one_pow]

private lemma spin_pow_odd {k : ℕ} (hk : Odd k) (b : Bool) : spin b ^ k = spin b := by
  rcases hk with ⟨m, rfl⟩
  rw [pow_succ, pow_mul, spin_sq, one_pow, one_mul]

private lemma sum_bool_spin_pow_exp (k : ℕ) (x : ℝ) :
    (∑ b : Bool, spin b ^ k * Real.exp (spin b * x)) =
      if Even k then 2 * Real.cosh x else 2 * Real.sinh x := by
  rw [Fintype.sum_bool]
  by_cases hk : Even k
  · rw [if_pos hk, spin_pow_even hk true, spin_pow_even hk false,
      spin_true, spin_false, one_mul, neg_one_mul, Real.cosh_eq]
    ring
  · have ho : Odd k := Nat.not_even_iff_odd.mp hk
    rw [if_neg hk, spin_pow_odd ho true, spin_pow_odd ho false,
      spin_true, spin_false, one_mul, neg_one_mul, Real.sinh_eq]
    ring

private lemma mem_neighbors_iff (u v : ℤ × ℤ) :
    v ∈ neighbors u ↔
      v = (u.1 + 1, u.2) ∨ v = (u.1 - 1, u.2) ∨ v = (u.1, u.2 + 1) ∨ v = (u.1, u.2 - 1) := by
  simp [neighbors]

private lemma neighbors_symm {u v : ℤ × ℤ} : v ∈ neighbors u ↔ u ∈ neighbors v := by
  rcases u with ⟨x, y⟩
  rcases v with ⟨a, b⟩
  simp only [mem_neighbors_iff, Prod.mk.injEq]
  constructor <;> rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega

private lemma not_mem_neighbors_self (u : ℤ × ℤ) : u ∉ neighbors u := by
  rcases u with ⟨x, y⟩
  simp only [mem_neighbors_iff, Prod.mk.injEq]
  omega

private def shiftEmb (t : ℤ × ℤ) : (ℤ × ℤ) ↪ (ℤ × ℤ) where
  toFun v := (v.1 + t.1, v.2 + t.2)
  inj' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

private lemma shiftEmb_apply (t u : ℤ × ℤ) : shiftEmb t u = (u.1 + t.1, u.2 + t.2) := rfl

private lemma shiftEmb_zero (t : ℤ × ℤ) : shiftEmb t (0, 0) = t := by
  rcases t with ⟨tx, ty⟩
  simp [shiftEmb_apply]

private lemma minusBC_le_plusBC (v : ℤ × ℤ) : minusBC v ≤ plusBC v := by
  exact Bool.false_le true

private lemma neighbors_shift (t u : ℤ × ℤ) :
    neighbors (shiftEmb t u) = (neighbors u).map (shiftEmb t) := by
  ext v
  rcases u with ⟨x, y⟩
  rcases v with ⟨a, b⟩
  rcases t with ⟨tx, ty⟩
  simp only [shiftEmb_apply, Finset.mem_map, mem_neighbors_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(x + 1, y), Or.inl rfl, by omega, by omega⟩
    · exact ⟨(x - 1, y), Or.inr (Or.inl rfl), by omega, by omega⟩
    · exact ⟨(x, y + 1), Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
    · exact ⟨(x, y - 1), Or.inr (Or.inr (Or.inr rfl)), by omega, by omega⟩
  · rintro ⟨⟨x', y'⟩, (h | h | h | h), h1, h2⟩ <;>
      simp only [Prod.mk.injEq] at h <;> omega

private lemma boltzmannWeight_pos (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (σ : Λ → Bool) :
    0 < boltzmannWeight Λ β J h η σ :=
  Real.exp_pos _

private lemma partitionFunction_pos (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) :
    0 < partitionFunction Λ β J h η := by
  unfold partitionFunction
  exact Finset.sum_pos (fun σ _ => boltzmannWeight_pos Λ β J h η σ)
    ⟨fun _ => false, Finset.mem_univ _⟩

private lemma gibbsExp_const (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (c : ℝ) :
    gibbsExp Λ β J h η (fun _ => c) = c := by
  unfold gibbsExp partitionFunction
  have hpos : (∑ σ : Λ → Bool, boltzmannWeight Λ β J h η σ) ≠ 0 :=
    ne_of_gt (partitionFunction_pos Λ β J h η)
  rw [← Finset.sum_mul, mul_div_cancel_left₀ c hpos]

private lemma gibbsExp_add (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (f g : (ℤ × ℤ → Bool) → ℝ) :
    gibbsExp Λ β J h η (fun s => f s + g s) =
      gibbsExp Λ β J h η f + gibbsExp Λ β J h η g := by
  unfold gibbsExp
  simp only [mul_add, Finset.sum_add_distrib, add_div]

private lemma gibbsExp_sub (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (f g : (ℤ × ℤ → Bool) → ℝ) :
    gibbsExp Λ β J h η (fun s => f s - g s) =
      gibbsExp Λ β J h η f - gibbsExp Λ β J h η g := by
  unfold gibbsExp
  simp only [mul_sub, Finset.sum_sub_distrib, sub_div]

private lemma gibbsExp_const_mul (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (c : ℝ) (f : (ℤ × ℤ → Bool) → ℝ) :
    gibbsExp Λ β J h η (fun s => c * f s) = c * gibbsExp Λ β J h η f := by
  unfold gibbsExp
  have h1 : (∑ σ : Λ → Bool, boltzmannWeight Λ β J h η σ * (c * f (extend Λ η σ))) =
      c * ∑ σ : Λ → Bool, boltzmannWeight Λ β J h η σ * f (extend Λ η σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [h1, mul_div_assoc]

private lemma gibbsExp_sum {ι : Type*} (s : Finset ι) (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (f : ι → (ℤ × ℤ → Bool) → ℝ) :
    gibbsExp Λ β J h η (fun σ => ∑ i ∈ s, f i σ) =
      ∑ i ∈ s, gibbsExp Λ β J h η (f i) := by
  unfold gibbsExp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]

private lemma gibbsExp_le_of_le (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) {f g : (ℤ × ℤ → Bool) → ℝ} (hfg : ∀ s, f s ≤ g s) :
    gibbsExp Λ β J h η f ≤ gibbsExp Λ β J h η g := by
  unfold gibbsExp
  apply div_le_div_of_nonneg_right _ (le_of_lt (partitionFunction_pos Λ β J h η))
  refine Finset.sum_le_sum fun σ _ => ?_
  exact mul_le_mul_of_nonneg_left (hfg _) (le_of_lt (boltzmannWeight_pos Λ β J h η σ))

private lemma gibbsExp_congr (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) {f g : (ℤ × ℤ → Bool) → ℝ}
    (hfg : ∀ σ : Λ → Bool, f (extend Λ η σ) = g (extend Λ η σ)) :
    gibbsExp Λ β J h η f = gibbsExp Λ β J h η g := by
  unfold gibbsExp
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hfg σ]

/-! ## Section 2: Ahlswede-Daykin four-functions theorem and Holley monotonicity -/

private lemma four_functions_one {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (h00 : a₀ * b₀ ≤ c₀ * d₀) (h01 : a₀ * b₁ ≤ c₁ * d₀)
    (h10 : a₁ * b₀ ≤ c₁ * d₀) (h11 : a₁ * b₁ ≤ c₁ * d₁) :
    (a₀ + a₁) * (b₀ + b₁) ≤ (c₀ + c₁) * (d₀ + d₁) := by
  by_cases hc1 : c₁ = 0
  · subst hc1
    have h01' : a₀ * b₁ = 0 := le_antisymm (by simpa using h01) (mul_nonneg ha₀ hb₁)
    have h10' : a₁ * b₀ = 0 := le_antisymm (by simpa using h10) (mul_nonneg ha₁ hb₀)
    have h11' : a₁ * b₁ = 0 := le_antisymm (by simpa using h11) (mul_nonneg ha₁ hb₁)
    nlinarith [mul_nonneg hc₀ hd₁]
  · by_cases hd0 : d₀ = 0
    · subst hd0
      have h00' : a₀ * b₀ = 0 := le_antisymm (by simpa using h00) (mul_nonneg ha₀ hb₀)
      have h01' : a₀ * b₁ = 0 := le_antisymm (by simpa using h01) (mul_nonneg ha₀ hb₁)
      have h10' : a₁ * b₀ = 0 := le_antisymm (by simpa using h10) (mul_nonneg ha₁ hb₀)
      nlinarith [mul_nonneg hc₀ hd₁]
    · have hc1pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc1)
      have hd0pos : 0 < d₀ := lt_of_le_of_ne hd₀ (Ne.symm hd0)
      have hprod : 0 < c₁ * d₀ := mul_pos hc1pos hd0pos
      have h1 : (c₁ * d₀ - a₀ * b₁) * (c₁ * d₀ - a₁ * b₀) ≥ 0 :=
        mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr h10)
      have h2 : c₁ * d₀ * ((c₀ + c₁) * (d₀ + d₁) - (a₀ + a₁) * (b₀ + b₁)) ≥
          (c₁ * d₀ - a₀ * b₁) * (c₁ * d₀ - a₁ * b₀) := by
        have h3 : (c₀ * d₀ - a₀ * b₀) * (c₁ * d₀) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr h00) (le_of_lt hprod)
        have h4 : (c₁ * d₁ - a₁ * b₁) * (c₁ * d₀) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr h11) (le_of_lt hprod)
        have h5 : (c₀ * d₀ - a₀ * b₀) * (c₁ * d₁ - a₁ * b₁) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr h00) (sub_nonneg.mpr h11)
        have h6 : (c₀ * d₀ - a₀ * b₀) * (a₁ * b₁) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr h00) (mul_nonneg ha₁ hb₁)
        have h7 : (c₁ * d₁ - a₁ * b₁) * (a₀ * b₀) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr h11) (mul_nonneg ha₀ hb₀)
        nlinarith
      nlinarith

private lemma four_functions_fin :
    ∀ (n : ℕ) (A B C D : (Fin n → Bool) → ℝ),
      (∀ σ, 0 ≤ A σ) → (∀ σ, 0 ≤ B σ) → (∀ σ, 0 ≤ C σ) → (∀ σ, 0 ≤ D σ) →
      (∀ σ τ, A σ * B τ ≤ C (fun i => σ i || τ i) * D (fun i => σ i && τ i)) →
      (∑ σ, A σ) * (∑ τ, B τ) ≤ (∑ σ, C σ) * (∑ τ, D τ)
  | 0, A, B, C, D, _, _, _, _, h => by
    have h0 : (Fin.elim0 : Fin 0 → Bool) = fun i => Fin.elim0 i || Fin.elim0 i := by
      funext i; exact Fin.elim0 i
    have h1 : (Fin.elim0 : Fin 0 → Bool) = fun i => Fin.elim0 i && Fin.elim0 i := by
      funext i; exact Fin.elim0 i
    simp only [Fintype.sum_unique]
    have hle := h default default
    convert hle using 2 <;> congr 1 <;> funext i <;> exact Fin.elim0 i
  | n + 1, A, B, C, D, hA, hB, hC, hD, h => by
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun ⟨b, f⟩ => by simp
        right_inv := fun f => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    have sum_split : ∀ (F : (Fin (n + 1) → Bool) → ℝ),
        ∑ σ : Fin (n + 1) → Bool, F σ =
          ∑ σ : Fin n → Bool, (F (Fin.cons false σ) + F (Fin.cons true σ)) := by
      intro F
      rw [← e.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fintype.sum_bool, add_comm]
      rfl
    rw [sum_split A, sum_split B, sum_split C, sum_split D]
    apply four_functions_fin n
    · intro σ; exact add_nonneg (hA _) (hA _)
    · intro σ; exact add_nonneg (hB _) (hB _)
    · intro σ; exact add_nonneg (hC _) (hC _)
    · intro σ; exact add_nonneg (hD _) (hD _)
    · intro σ τ
      have cons_or : ∀ a b : Bool,
          (fun i : Fin (n + 1) => (Fin.cons a σ : Fin (n + 1) → Bool) i || (Fin.cons b τ : Fin (n + 1) → Bool) i) =
            Fin.cons (a || b) (fun i => σ i || τ i) := by
        intro a b; funext i; refine Fin.cases ?_ ?_ i <;> simp
      have cons_and : ∀ a b : Bool,
          (fun i : Fin (n + 1) => (Fin.cons a σ : Fin (n + 1) → Bool) i && (Fin.cons b τ : Fin (n + 1) → Bool) i) =
            Fin.cons (a && b) (fun i => σ i && τ i) := by
        intro a b; funext i; refine Fin.cases ?_ ?_ i <;> simp
      have hstep : ∀ a b : Bool,
          A (Fin.cons a σ) * B (Fin.cons b τ) ≤
            C (Fin.cons (a || b) (fun i => σ i || τ i)) *
              D (Fin.cons (a && b) (fun i => σ i && τ i)) := by
        intro a b
        simpa [cons_or, cons_and] using h (Fin.cons a σ) (Fin.cons b τ)
      exact four_functions_one (hA _) (hA _) (hB _) (hB _) (hC _) (hC _) (hD _) (hD _)
        (by simpa using hstep false false)
        (by simpa using hstep false true)
        (by simpa using hstep true false)
        (by simpa using hstep true true)

private lemma four_functions {V : Type*} [Fintype V] [DecidableEq V]
    (A B C D : (V → Bool) → ℝ)
    (hA : ∀ σ, 0 ≤ A σ) (hB : ∀ σ, 0 ≤ B σ) (hC : ∀ σ, 0 ≤ C σ) (hD : ∀ σ, 0 ≤ D σ)
    (h : ∀ σ τ, A σ * B τ ≤ C (fun v => σ v || τ v) * D (fun v => σ v && τ v)) :
    (∑ σ, A σ) * (∑ τ, B τ) ≤ (∑ σ, C σ) * (∑ τ, D τ) := by
  let eqV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let e : (Fin (Fintype.card V) → Bool) ≃ (V → Bool) := Equiv.arrowCongr eqV.symm (Equiv.refl Bool)
  rw [← e.sum_comp A, ← e.sum_comp B, ← e.sum_comp C, ← e.sum_comp D]
  apply four_functions_fin (Fintype.card V) (A ∘ e) (B ∘ e) (C ∘ e) (D ∘ e)
  · intro σ; exact hA _
  · intro σ; exact hB _
  · intro σ; exact hC _
  · intro σ; exact hD _
  · intro σ τ
    have h1 : e (fun i => σ i || τ i) = fun v => e σ v || e τ v := rfl
    have h2 : e (fun i => σ i && τ i) = fun v => e σ v && e τ v := rfl
    simpa [Function.comp_apply, h1, h2] using h (e σ) (e τ)

private lemma holley_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ f : (V → Bool) → ℝ)
    (hw₁ : ∀ σ, 0 ≤ w₁ σ) (hw₂ : ∀ σ, 0 ≤ w₂ σ)
    (hZ₁ : 0 < ∑ σ, w₁ σ) (hZ₂ : 0 < ∑ σ, w₂ σ)
    (hf0 : ∀ σ, 0 ≤ f σ)
    (hf : ∀ σ τ, (∀ v, σ v ≤ τ v) → f σ ≤ f τ)
    (hhol : ∀ σ τ, w₁ σ * w₂ τ ≤ w₂ (fun v => σ v || τ v) * w₁ (fun v => σ v && τ v)) :
    (∑ σ, w₁ σ * f σ) / (∑ σ, w₁ σ) ≤ (∑ σ, w₂ σ * f σ) / (∑ σ, w₂ σ) := by
  rw [div_le_div_iff₀ hZ₁ hZ₂]
  have h4 := four_functions (fun σ => w₁ σ * f σ) w₂ (fun σ => w₂ σ * f σ) w₁
    (fun σ => mul_nonneg (hw₁ σ) (hf0 σ)) hw₂
    (fun σ => mul_nonneg (hw₂ σ) (hf0 σ)) hw₁
    (fun σ τ => by
      have hfle : f σ ≤ f (fun v => σ v || τ v) := hf σ _ (fun v => by cases σ v <;> cases τ v <;> simp)
      calc (w₁ σ * f σ) * w₂ τ = (w₁ σ * w₂ τ) * f σ := by ring
        _ ≤ (w₂ (fun v => σ v || τ v) * w₁ (fun v => σ v && τ v)) * f (fun v => σ v || τ v) :=
            mul_le_mul (hhol σ τ) hfle (hf0 σ) (mul_nonneg (hw₂ _) (hw₁ _))
        _ = (w₂ (fun v => σ v || τ v) * f (fun v => σ v || τ v)) * w₁ (fun v => σ v && τ v) := by ring)
  exact h4

private lemma holley_general {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ w₂ f : (V → Bool) → ℝ)
    (hw₁ : ∀ σ, 0 ≤ w₁ σ) (hw₂ : ∀ σ, 0 ≤ w₂ σ)
    (hZ₁ : 0 < ∑ σ, w₁ σ) (hZ₂ : 0 < ∑ σ, w₂ σ)
    (hf : ∀ σ τ, (∀ v, σ v ≤ τ v) → f σ ≤ f τ)
    (hhol : ∀ σ τ, w₁ σ * w₂ τ ≤ w₂ (fun v => σ v || τ v) * w₁ (fun v => σ v && τ v)) :
    (∑ σ, w₁ σ * f σ) / (∑ σ, w₁ σ) ≤ (∑ σ, w₂ σ * f σ) / (∑ σ, w₂ σ) := by
  let c : ℝ := ∑ σ : V → Bool, |f σ|
  have hshift_nonneg : ∀ σ, 0 ≤ f σ + c := by
    intro σ
    have hle : |f σ| ≤ c :=
      Finset.single_le_sum (fun τ _ => abs_nonneg (f τ)) (Finset.mem_univ σ)
    linarith [neg_abs_le (f σ)]
  have hstep := holley_nonneg w₁ w₂ (fun σ => f σ + c) hw₁ hw₂ hZ₁ hZ₂ hshift_nonneg
    (fun σ τ hle => add_le_add (hf σ τ hle) le_rfl) hhol
  have hrew : ∀ (w : (V → Bool) → ℝ), 0 < ∑ σ, w σ →
      (∑ σ, w σ * (f σ + c)) / (∑ σ, w σ) = (∑ σ, w σ * f σ) / (∑ σ, w σ) + c := by
    intro w hZw
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, add_div]
    rw [mul_div_cancel_left₀ c (ne_of_gt hZw)]
  rw [hrew w₁ hZ₁, hrew w₂ hZ₂] at hstep
  linarith

private lemma spin_pair_supermod (a b c d : Bool) :
    spin a * spin b + spin c * spin d ≤
      spin (a || c) * spin (b || d) + spin (a && c) * spin (b && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin]

private lemma spin_boundary_supermod {a c e₁ e₂ : Bool} (he : e₁ ≤ e₂) :
    spin a * spin e₁ + spin c * spin e₂ ≤
      spin (a || c) * spin e₂ + spin (a && c) * spin e₁ := by
  cases a <;> cases c <;> cases e₁ <;> cases e₂ <;>
    first | (norm_num [spin]; done) | exact absurd he (by decide)

private lemma spin_add_modular (a c : Bool) :
    spin a + spin c = spin (a || c) + spin (a && c) := by
  cases a <;> cases c <;> norm_num [spin]

private lemma ising_holley_cond (Λ : Finset (ℤ × ℤ)) {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (h : ℝ) {η₁ η₂ : ℤ × ℤ → Bool} (hη : ∀ v, η₁ v ≤ η₂ v)
    (σ τ : Λ → Bool) :
    boltzmannWeight Λ β J h η₁ σ * boltzmannWeight Λ β J h η₂ τ ≤
      boltzmannWeight Λ β J h η₂ (fun v => σ v || τ v) *
        boltzmannWeight Λ β J h η₁ (fun v => σ v && τ v) := by
  unfold boltzmannWeight
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold hamiltonian
  have h1 :
      interiorEnergy Λ (extend Λ η₁ σ) + interiorEnergy Λ (extend Λ η₂ τ) ≤
        interiorEnergy Λ (extend Λ η₂ (fun v => σ v || τ v)) +
          interiorEnergy Λ (extend Λ η₁ (fun v => σ v && τ v)) := by
    unfold interiorEnergy
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvΛ : v ∈ Λ := (Finset.mem_filter.mp hv).2
    simp only [extend, dif_pos hu, dif_pos hvΛ]
    exact spin_pair_supermod _ _ _ _
  have h2 :
      boundaryEnergy Λ (extend Λ η₁ σ) + boundaryEnergy Λ (extend Λ η₂ τ) ≤
        boundaryEnergy Λ (extend Λ η₂ (fun v => σ v || τ v)) +
          boundaryEnergy Λ (extend Λ η₁ (fun v => σ v && τ v)) := by
    unfold boundaryEnergy
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    have hwΛ : w ∉ Λ := (Finset.mem_filter.mp hw).2
    simp only [extend, dif_pos hu, dif_neg hwΛ]
    exact spin_boundary_supermod (hη w)
  have h3 :
      magnetization Λ (extend Λ η₁ σ) + magnetization Λ (extend Λ η₂ τ) =
        magnetization Λ (extend Λ η₂ (fun v => σ v || τ v)) +
          magnetization Λ (extend Λ η₁ (fun v => σ v && τ v)) := by
    unfold magnetization
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [extend, dif_pos hu]
    exact spin_add_modular _ _
  have hβJ : 0 ≤ β * J := mul_nonneg hβ hJ
  have hsum :
      (interiorEnergy Λ (extend Λ η₁ σ) + boundaryEnergy Λ (extend Λ η₁ σ)) +
        (interiorEnergy Λ (extend Λ η₂ τ) + boundaryEnergy Λ (extend Λ η₂ τ)) ≤
      (interiorEnergy Λ (extend Λ η₂ (fun v => σ v || τ v)) +
        boundaryEnergy Λ (extend Λ η₂ (fun v => σ v || τ v))) +
      (interiorEnergy Λ (extend Λ η₁ (fun v => σ v && τ v)) +
        boundaryEnergy Λ (extend Λ η₁ (fun v => σ v && τ v))) := by
    linarith
  have hL :
      -β * -(J * (interiorEnergy Λ (extend Λ η₁ σ) + boundaryEnergy Λ (extend Λ η₁ σ)) +
          h * magnetization Λ (extend Λ η₁ σ)) +
      -β * -(J * (interiorEnergy Λ (extend Λ η₂ τ) + boundaryEnergy Λ (extend Λ η₂ τ)) +
          h * magnetization Λ (extend Λ η₂ τ)) =
      (β * J) * ((interiorEnergy Λ (extend Λ η₁ σ) + boundaryEnergy Λ (extend Λ η₁ σ)) +
          (interiorEnergy Λ (extend Λ η₂ τ) + boundaryEnergy Λ (extend Λ η₂ τ))) +
      (β * h) * (magnetization Λ (extend Λ η₁ σ) + magnetization Λ (extend Λ η₂ τ)) := by ring
  have hR :
      -β * -(J * (interiorEnergy Λ (extend Λ η₂ (fun v => σ v || τ v)) +
            boundaryEnergy Λ (extend Λ η₂ (fun v => σ v || τ v))) +
          h * magnetization Λ (extend Λ η₂ (fun v => σ v || τ v))) +
      -β * -(J * (interiorEnergy Λ (extend Λ η₁ (fun v => σ v && τ v)) +
            boundaryEnergy Λ (extend Λ η₁ (fun v => σ v && τ v))) +
          h * magnetization Λ (extend Λ η₁ (fun v => σ v && τ v))) =
      (β * J) * ((interiorEnergy Λ (extend Λ η₂ (fun v => σ v || τ v)) +
            boundaryEnergy Λ (extend Λ η₂ (fun v => σ v || τ v))) +
          (interiorEnergy Λ (extend Λ η₁ (fun v => σ v && τ v)) +
            boundaryEnergy Λ (extend Λ η₁ (fun v => σ v && τ v)))) +
      (β * h) * (magnetization Λ (extend Λ η₂ (fun v => σ v || τ v)) +
          magnetization Λ (extend Λ η₁ (fun v => σ v && τ v))) := by ring
  rw [hL, hR, h3]
  linarith [mul_le_mul_of_nonneg_left hsum hβJ]

private lemma ising_holley_bc (Λ : Finset (ℤ × ℤ)) {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (h : ℝ) {η₁ η₂ : ℤ × ℤ → Bool} (hη : ∀ v, η₁ v ≤ η₂ v)
    {f : (ℤ × ℤ → Bool) → ℝ} (hf : ∀ s t, (∀ v, s v ≤ t v) → f s ≤ f t)
    (hloc : isLocal Λ f) :
    gibbsExp Λ β J h η₁ f ≤ gibbsExp Λ β J h η₂ f := by
  have heq : gibbsExp Λ β J h η₁ f =
      (∑ σ : Λ → Bool, boltzmannWeight Λ β J h η₁ σ * f (extend Λ η₂ σ)) /
        partitionFunction Λ β J h η₁ := by
    unfold gibbsExp
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    apply hloc
    intro v hv
    simp [extend, dif_pos hv]
  rw [heq]
  unfold gibbsExp partitionFunction
  refine holley_general
    (boltzmannWeight Λ β J h η₁) (boltzmannWeight Λ β J h η₂)
    (fun σ => f (extend Λ η₂ σ))
    (fun σ => le_of_lt (boltzmannWeight_pos Λ β J h η₁ σ))
    (fun σ => le_of_lt (boltzmannWeight_pos Λ β J h η₂ σ))
    (partitionFunction_pos Λ β J h η₁)
    (partitionFunction_pos Λ β J h η₂)
    (fun σ τ hle => hf _ _ (fun v => by
      by_cases hv : v ∈ Λ
      · simp [extend, dif_pos hv, hle ⟨v, hv⟩]
      · simp [extend, dif_neg hv]))
    (ising_holley_cond Λ hβ hJ h hη)

/-! ## Section 3: DLR factorization and domain monotonicity -/

private noncomputable def outerEdgeEnergy (Λ Λ' : Finset (ℤ × ℤ)) (s : ℤ × ℤ → Bool) : ℝ :=
  (∑ u ∈ Λ' \ Λ, ∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ' \ Λ), spin (s u) * spin (s v)) / 2 +
    ∑ u ∈ Λ' \ Λ, ∑ w ∈ (neighbors u).filter (fun w => w ∉ Λ'), spin (s u) * spin (s w)

private lemma edge_energy_split {Λ Λ' : Finset (ℤ × ℤ)} (hsub : Λ ⊆ Λ')
    (s : ℤ × ℤ → Bool) :
    interiorEnergy Λ' s + boundaryEnergy Λ' s =
      (interiorEnergy Λ s + boundaryEnergy Λ s) + outerEdgeEnergy Λ Λ' s := by
  have hpart : ∀ (g : ℤ × ℤ → ℝ),
      ∑ u ∈ Λ', g u = (∑ u ∈ Λ, g u) + ∑ u ∈ Λ' \ Λ, g u := by
    intro g
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  have hinner_split : ∀ (u : ℤ × ℤ),
      ∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ'), spin (s u) * spin (s v) =
        (∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ), spin (s u) * spin (s v)) +
        (∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ' \ Λ), spin (s u) * spin (s v)) := by
    intro u
    rw [← Finset.sum_union]
    · congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hv : v ∈ Λ
        · exact Or.inl ⟨h1, hv⟩
        · exact Or.inr ⟨h1, h2, hv⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
        · exact ⟨h1, hsub h2⟩
        · exact ⟨h1, h2⟩
    · rw [Finset.disjoint_left]
      intro v h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2).2 (Finset.mem_filter.mp h1).2
  have hcross :
      (∑ u ∈ Λ' \ Λ, ∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ), spin (s u) * spin (s v)) =
      (∑ u ∈ Λ, ∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ' \ Λ), spin (s u) * spin (s v)) := by
    have rew1 : ∀ (A B : Finset (ℤ × ℤ)),
        (∑ u ∈ A, ∑ v ∈ (neighbors u).filter (fun v => v ∈ B), spin (s u) * spin (s v)) =
        ∑ u ∈ A, ∑ v ∈ B, if v ∈ neighbors u then spin (s u) * spin (s v) else 0 := by
      intro A B
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [rew1, rew1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : v ∈ neighbors u
    · rw [if_pos huv, if_pos (neighbors_symm.mp huv), mul_comm]
    · rw [if_neg huv, if_neg (fun h => huv (neighbors_symm.mpr h))]
  have hbd_in : ∀ u ∈ Λ,
      (∑ w ∈ (neighbors u).filter (fun w => w ∉ Λ), spin (s u) * spin (s w)) =
      (∑ w ∈ (neighbors u).filter (fun w => w ∈ Λ' \ Λ), spin (s u) * spin (s w)) +
      (∑ w ∈ (neighbors u).filter (fun w => w ∉ Λ'), spin (s u) * spin (s w)) := by
    intro u _
    rw [← Finset.sum_union]
    · congr 1
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hw : w ∈ Λ'
        · exact Or.inl ⟨h1, hw, h2⟩
        · exact Or.inr ⟨h1, hw⟩
      · rintro (⟨h1, _, h3⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h3⟩
        · exact ⟨h1, fun hw => h2 (hsub hw)⟩
    · rw [Finset.disjoint_left]
      intro w h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).1
  unfold interiorEnergy boundaryEnergy outerEdgeEnergy
  rw [hpart (fun u => ∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ'), spin (s u) * spin (s v)),
      hpart (fun u => ∑ w ∈ (neighbors u).filter (fun w => w ∉ Λ'), spin (s u) * spin (s w))]
  simp_rw [hinner_split]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcross]
  have hbd_sum :
      (∑ u ∈ Λ, ∑ w ∈ (neighbors u).filter (fun w => w ∉ Λ), spin (s u) * spin (s w)) =
      (∑ u ∈ Λ, ∑ w ∈ (neighbors u).filter (fun w => w ∈ Λ' \ Λ), spin (s u) * spin (s w)) +
      (∑ u ∈ Λ, ∑ w ∈ (neighbors u).filter (fun w => w ∉ Λ'), spin (s u) * spin (s w)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hbd_in
  linarith

private lemma magnetization_split {Λ Λ' : Finset (ℤ × ℤ)} (hsub : Λ ⊆ Λ')
    (s : ℤ × ℤ → Bool) :
    magnetization Λ' s = magnetization Λ s + magnetization (Λ' \ Λ) s := by
  unfold magnetization
  rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]

private def splitConfigEquiv {Λ Λ' : Finset (ℤ × ℤ)} (hsub : Λ ⊆ Λ') :
    ((Λ → Bool) × ((Λ' \ Λ : Finset (ℤ × ℤ)) → Bool)) ≃ (Λ' → Bool) where
  toFun p v :=
    if hv : v.1 ∈ Λ then p.1 ⟨v.1, hv⟩
    else p.2 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
  invFun σ :=
    (fun v => σ ⟨v.1, hsub v.2⟩, fun v => σ ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
  left_inv := by
    rintro ⟨σ₁, σ₂⟩
    ext v
    · simp [v.2]
    · have hv : v.1 ∉ Λ := (Finset.mem_sdiff.mp v.2).2
      simp [hv]
  right_inv := by
    intro σ
    funext v
    by_cases hv : v.1 ∈ Λ <;> simp [hv]

private lemma extend_splitConfigEquiv {Λ Λ' : Finset (ℤ × ℤ)} (hsub : Λ ⊆ Λ')
    (η : ℤ × ℤ → Bool) (σ₁ : Λ → Bool) (σ₂ : (Λ' \ Λ : Finset (ℤ × ℤ)) → Bool) :
    extend Λ' η (splitConfigEquiv hsub (σ₁, σ₂)) =
      extend Λ (extend (Λ' \ Λ) η σ₂) σ₁ := by
  funext v
  by_cases hv : v ∈ Λ
  · simp [extend, splitConfigEquiv, hv, hsub hv]
  · by_cases hv' : v ∈ Λ'
    · have hvd : v ∈ Λ' \ Λ := Finset.mem_sdiff.mpr ⟨hv', hv⟩
      simp [extend, splitConfigEquiv, hv, hv', hvd]
    · have hvd : v ∉ Λ' \ Λ := fun h => hv' (Finset.mem_sdiff.mp h).1
      simp [extend, hv, hv', hvd]

private lemma boltzmannWeight_split {Λ Λ' : Finset (ℤ × ℤ)} (hsub : Λ ⊆ Λ')
    (β J h : ℝ) (η : ℤ × ℤ → Bool)
    (σ₁ : Λ → Bool) (σ₂ : (Λ' \ Λ : Finset (ℤ × ℤ)) → Bool) :
    boltzmannWeight Λ' β J h η (splitConfigEquiv hsub (σ₁, σ₂)) =
      boltzmannWeight Λ β J h (extend (Λ' \ Λ) η σ₂) σ₁ *
        Real.exp (β * (J * outerEdgeEnergy Λ Λ' (extend (Λ' \ Λ) η σ₂) +
          h * magnetization (Λ' \ Λ) (extend (Λ' \ Λ) η σ₂))) := by
  unfold boltzmannWeight
  rw [← Real.exp_add]
  congr 1
  rw [extend_splitConfigEquiv hsub]
  unfold hamiltonian
  rw [edge_energy_split hsub, magnetization_split hsub]
  have hout : outerEdgeEnergy Λ Λ' (extend Λ (extend (Λ' \ Λ) η σ₂) σ₁) =
      outerEdgeEnergy Λ Λ' (extend (Λ' \ Λ) η σ₂) := by
    unfold outerEdgeEnergy
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      have hu' : u ∉ Λ := (Finset.mem_sdiff.mp hu).2
      have hv' : v ∉ Λ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).2).2
      simp [extend, hu', hv']
    · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun w hw => ?_
      have hu' : u ∉ Λ := (Finset.mem_sdiff.mp hu).2
      have hw' : w ∉ Λ := fun h => (Finset.mem_filter.mp hw).2 (hsub h)
      simp [extend, hu', hw']
  have hmag : magnetization (Λ' \ Λ) (extend Λ (extend (Λ' \ Λ) η σ₂) σ₁) =
      magnetization (Λ' \ Λ) (extend (Λ' \ Λ) η σ₂) := by
    unfold magnetization
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u ∉ Λ := (Finset.mem_sdiff.mp hu).2
    simp [extend, hu']
  rw [hout, hmag]
  ring

private lemma gibbsExp_plus_antitone {Λ Λ' : Finset (ℤ × ℤ)} (hsub : Λ ⊆ Λ')
    {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J) (h : ℝ)
    {f : (ℤ × ℤ → Bool) → ℝ} (hf : ∀ s t, (∀ v, s v ≤ t v) → f s ≤ f t)
    (hloc : isLocal Λ f) :
    gibbsExp Λ' β J h plusBC f ≤ gibbsExp Λ β J h plusBC f := by
  let outerW : ((Λ' \ Λ : Finset (ℤ × ℤ)) → Bool) → ℝ := fun σ₂ =>
    Real.exp (β * (J * outerEdgeEnergy Λ Λ' (extend (Λ' \ Λ) plusBC σ₂) +
      h * magnetization (Λ' \ Λ) (extend (Λ' \ Λ) plusBC σ₂)))
  have hZ : partitionFunction Λ' β J h plusBC =
      ∑ σ₂ : (Λ' \ Λ : Finset (ℤ × ℤ)) → Bool,
        outerW σ₂ * partitionFunction Λ β J h (extend (Λ' \ Λ) plusBC σ₂) := by
    unfold partitionFunction
    rw [← (splitConfigEquiv hsub).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    simp_rw [boltzmannWeight_split hsub]
    rw [← Finset.sum_mul, mul_comm]
  have hN : (∑ σ : Λ' → Bool, boltzmannWeight Λ' β J h plusBC σ * f (extend Λ' plusBC σ)) =
      ∑ σ₂ : (Λ' \ Λ : Finset (ℤ × ℤ)) → Bool,
        outerW σ₂ * partitionFunction Λ β J h (extend (Λ' \ Λ) plusBC σ₂) *
          gibbsExp Λ β J h (extend (Λ' \ Λ) plusBC σ₂) f := by
    rw [← (splitConfigEquiv hsub).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    have hZpos : partitionFunction Λ β J h (extend (Λ' \ Λ) plusBC σ₂) ≠ 0 :=
      ne_of_gt (partitionFunction_pos Λ β J h _)
    unfold gibbsExp
    rw [mul_assoc, mul_div_cancel₀ _ hZpos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [boltzmannWeight_split hsub, extend_splitConfigEquiv hsub]
    ring
  have hle : (∑ σ : Λ' → Bool, boltzmannWeight Λ' β J h plusBC σ * f (extend Λ' plusBC σ)) ≤
      partitionFunction Λ' β J h plusBC * gibbsExp Λ β J h plusBC f := by
    rw [hN, hZ, Finset.sum_mul]
    refine Finset.sum_le_sum fun σ₂ _ => ?_
    have hcoeff : 0 ≤ outerW σ₂ * partitionFunction Λ β J h (extend (Λ' \ Λ) plusBC σ₂) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (partitionFunction_pos _ _ _ _ _))
    have hbc : gibbsExp Λ β J h (extend (Λ' \ Λ) plusBC σ₂) f ≤
        gibbsExp Λ β J h plusBC f :=
      ising_holley_bc Λ hβ hJ h (fun v => by simp [plusBC]) hf hloc
    exact mul_le_mul_of_nonneg_left hbc hcoeff
  rw [gibbsExp, div_le_iff₀ (partitionFunction_pos Λ' β J h plusBC)]
  linarith [hle]

private lemma gibbsExp_minus_monotone {Λ Λ' : Finset (ℤ × ℤ)} (hsub : Λ ⊆ Λ')
    {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J) (h : ℝ)
    {f : (ℤ × ℤ → Bool) → ℝ} (hf : ∀ s t, (∀ v, s v ≤ t v) → f s ≤ f t)
    (hloc : isLocal Λ f) :
    gibbsExp Λ β J h minusBC f ≤ gibbsExp Λ' β J h minusBC f := by
  let outerW : ((Λ' \ Λ : Finset (ℤ × ℤ)) → Bool) → ℝ := fun σ₂ =>
    Real.exp (β * (J * outerEdgeEnergy Λ Λ' (extend (Λ' \ Λ) minusBC σ₂) +
      h * magnetization (Λ' \ Λ) (extend (Λ' \ Λ) minusBC σ₂)))
  have hZ : partitionFunction Λ' β J h minusBC =
      ∑ σ₂ : (Λ' \ Λ : Finset (ℤ × ℤ)) → Bool,
        outerW σ₂ * partitionFunction Λ β J h (extend (Λ' \ Λ) minusBC σ₂) := by
    unfold partitionFunction
    rw [← (splitConfigEquiv hsub).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    simp_rw [boltzmannWeight_split hsub]
    rw [← Finset.sum_mul, mul_comm]
  have hN : (∑ σ : Λ' → Bool, boltzmannWeight Λ' β J h minusBC σ * f (extend Λ' minusBC σ)) =
      ∑ σ₂ : (Λ' \ Λ : Finset (ℤ × ℤ)) → Bool,
        outerW σ₂ * partitionFunction Λ β J h (extend (Λ' \ Λ) minusBC σ₂) *
          gibbsExp Λ β J h (extend (Λ' \ Λ) minusBC σ₂) f := by
    rw [← (splitConfigEquiv hsub).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun σ₂ _ => ?_
    have hZpos : partitionFunction Λ β J h (extend (Λ' \ Λ) minusBC σ₂) ≠ 0 :=
      ne_of_gt (partitionFunction_pos Λ β J h _)
    unfold gibbsExp
    rw [mul_assoc, mul_div_cancel₀ _ hZpos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ => ?_
    rw [boltzmannWeight_split hsub, extend_splitConfigEquiv hsub]
    ring
  have hge : partitionFunction Λ' β J h minusBC * gibbsExp Λ β J h minusBC f ≤
      (∑ σ : Λ' → Bool, boltzmannWeight Λ' β J h minusBC σ * f (extend Λ' minusBC σ)) := by
    rw [hN, hZ, Finset.sum_mul]
    refine Finset.sum_le_sum fun σ₂ _ => ?_
    have hcoeff : 0 ≤ outerW σ₂ * partitionFunction Λ β J h (extend (Λ' \ Λ) minusBC σ₂) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (partitionFunction_pos _ _ _ _ _))
    have hbc : gibbsExp Λ β J h minusBC f ≤
        gibbsExp Λ β J h (extend (Λ' \ Λ) minusBC σ₂) f :=
      ising_holley_bc Λ hβ hJ h (fun v => by simp [minusBC]) hf hloc
    exact mul_le_mul_of_nonneg_left hbc hcoeff
  rw [show gibbsExp Λ' β J h minusBC f =
      (∑ σ : Λ' → Bool, boltzmannWeight Λ' β J h minusBC σ * f (extend Λ' minusBC σ)) /
        partitionFunction Λ' β J h minusBC from rfl,
      le_div_iff₀ (partitionFunction_pos Λ' β J h minusBC)]
  linarith [hge]

/-! ## Section 4: Translation invariance -/

private def shiftConfigEquiv (Λ : Finset (ℤ × ℤ)) (t : ℤ × ℤ) :
    (Λ → Bool) ≃ ((Λ.map (shiftEmb t) : Finset (ℤ × ℤ)) → Bool) where
  toFun σ v := σ ⟨(v.1.1 - t.1, v.1.2 - t.2), by
    rcases v with ⟨⟨vx, vy⟩, hv⟩
    rcases Finset.mem_map.mp hv with ⟨⟨ux, uy⟩, hu, heq⟩
    have : (ux, uy) = (vx - t.1, vy - t.2) := by
      simp only [shiftEmb_apply, Prod.mk.injEq] at heq ⊢
      omega
    rwa [← this]⟩
  invFun τ u := τ ⟨shiftEmb t u.1, Finset.mem_map_of_mem _ u.2⟩
  left_inv σ := by
    funext ⟨⟨x, y⟩, hu⟩
    simp [shiftEmb_apply]
  right_inv τ := by
    funext ⟨⟨x, y⟩, hv⟩
    simp [shiftEmb_apply]

private lemma extend_shiftConfigEquiv (Λ : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (c : Bool) (σ : Λ → Bool) (v : ℤ × ℤ) :
    extend (Λ.map (shiftEmb t)) (fun _ => c) (shiftConfigEquiv Λ t σ) v =
      extend Λ (fun _ => c) σ (v.1 - t.1, v.2 - t.2) := by
  rcases v with ⟨vx, vy⟩
  by_cases hv : (vx, vy) ∈ Λ.map (shiftEmb t)
  · rcases Finset.mem_map.mp hv with ⟨⟨ux, uy⟩, hu, heq⟩
    have hu_eq : (vx - t.1, vy - t.2) = (ux, uy) := by
      simp only [shiftEmb_apply, Prod.mk.injEq] at heq ⊢
      omega
    have hmem : (vx - t.1, vy - t.2) ∈ Λ := hu_eq ▸ hu
    simp [extend, shiftConfigEquiv, hv, hmem]
  · have hmem : (vx - t.1, vy - t.2) ∉ Λ := by
      intro h
      apply hv
      refine Finset.mem_map.mpr ⟨(vx - t.1, vy - t.2), h, ?_⟩
      simp [shiftEmb_apply]
    simp [extend, hv, hmem]

private lemma boltzmannWeight_shift (Λ : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (β J h : ℝ) (c : Bool) (σ : Λ → Bool) :
    boltzmannWeight (Λ.map (shiftEmb t)) β J h (fun _ => c) (shiftConfigEquiv Λ t σ) =
      boltzmannWeight Λ β J h (fun _ => c) σ := by
  unfold boltzmannWeight hamiltonian
  congr 2
  have hpoint : ∀ u : ℤ × ℤ,
      extend (Λ.map (shiftEmb t)) (fun _ => c) (shiftConfigEquiv Λ t σ) (shiftEmb t u) =
        extend Λ (fun _ => c) σ u := by
    intro u
    rw [extend_shiftConfigEquiv]
    rcases u with ⟨ux, uy⟩
    simp [shiftEmb_apply]
  have hint : interiorEnergy (Λ.map (shiftEmb t))
        (extend (Λ.map (shiftEmb t)) (fun _ => c) (shiftConfigEquiv Λ t σ)) =
      interiorEnergy Λ (extend Λ (fun _ => c) σ) := by
    unfold interiorEnergy
    congr 1
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [neighbors_shift]
    have hfilt : ((neighbors u).map (shiftEmb t)).filter (fun v => v ∈ Λ.map (shiftEmb t)) =
        ((neighbors u).filter (fun v => v ∈ Λ)).map (shiftEmb t) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
        have : a = b := (shiftEmb t).injective hab.symm
        exact ⟨a, ⟨ha, this ▸ hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha, haΛ⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, ⟨a, haΛ, rfl⟩⟩
    rw [hfilt, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hpoint u, hpoint v]
  have hbd : boundaryEnergy (Λ.map (shiftEmb t))
        (extend (Λ.map (shiftEmb t)) (fun _ => c) (shiftConfigEquiv Λ t σ)) =
      boundaryEnergy Λ (extend Λ (fun _ => c) σ) := by
    unfold boundaryEnergy
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [neighbors_shift]
    have hfilt : ((neighbors u).map (shiftEmb t)).filter (fun w => w ∉ Λ.map (shiftEmb t)) =
        ((neighbors u).filter (fun w => w ∉ Λ)).map (shiftEmb t) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
        exact ⟨a, ⟨ha, fun haΛ => hnot ⟨a, haΛ, rfl⟩⟩, rfl⟩
      · rintro ⟨a, ⟨ha, haΛ⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ?_⟩
        rintro ⟨b, hb, hab⟩
        exact haΛ ((shiftEmb t).injective hab ▸ hb)
    rw [hfilt, Finset.sum_map]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hpoint u, hpoint w]
  have hmag : magnetization (Λ.map (shiftEmb t))
        (extend (Λ.map (shiftEmb t)) (fun _ => c) (shiftConfigEquiv Λ t σ)) =
      magnetization Λ (extend Λ (fun _ => c) σ) := by
    unfold magnetization
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hpoint u]
  rw [hint, hbd, hmag]

private lemma gibbsExp_shift_spin (Λ : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (β J h : ℝ) (c : Bool) (u : ℤ × ℤ) :
    gibbsExp (Λ.map (shiftEmb t)) β J h (fun _ => c) (fun s => spin (s (shiftEmb t u))) =
      gibbsExp Λ β J h (fun _ => c) (fun s => spin (s u)) := by
  unfold gibbsExp partitionFunction
  rw [← (shiftConfigEquiv Λ t).sum_comp, ← (shiftConfigEquiv Λ t).sum_comp]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    rw [boltzmannWeight_shift, extend_shiftConfigEquiv]
    rcases u with ⟨ux, uy⟩
    simp [shiftEmb_apply]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [boltzmannWeight_shift]

/-! ## Section 5: Elementary real hyperbolic inequalities and Jensen -/

private lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let f : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t * Real.cosh t) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 : HasDerivAt (fun t : ℝ => Real.sinh t) (Real.cosh t) t := Real.hasDerivAt_sinh t
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_nonneg (le_of_lt ht) (Real.sinh_nonneg_iff.mpr (le_of_lt ht))
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

private lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · have := hnonneg (-x) (neg_nonneg.mpr hx)
      simpa [Real.cosh_neg] using this
  intro y hy
  let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hderiv : ∀ t : ℝ,
      HasDerivAt g (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t
    have hpow : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-t) t := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
      exact (hsq.div_const 2).neg.congr_deriv (by norm_num)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
        (Real.exp (-(t ^ 2 / 2)) * (-t)) t := (Real.hasDerivAt_exp _).comp t hpow
    exact (hexp.mul (Real.hasDerivAt_cosh t)).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (sub_nonpos.mpr (sinh_le_mul_cosh (le_of_lt ht)))
  have hle : g y ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) hy hy
  simp only [g, sq, zero_mul, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one] at hle
  have hpos : 0 < Real.exp (y ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hpos)
  rw [← mul_assoc, ← Real.exp_add] at hmul
  simpa [sq] using hmul

private lemma sinh_div_sinh_le {a x : ℝ} (ha : 0 < a) (hx0 : 0 ≤ x) (hxa : x ≤ a) :
    Real.sinh x / Real.sinh a ≤ x / a := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · simp
  · let q : ℝ → ℝ := fun t => Real.sinh t / t
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt q ((Real.cosh t * t - Real.sinh t) / t ^ 2) t := by
      intro t ht
      have hne : t ≠ 0 := ne_of_gt ht
      exact ((Real.hasDerivAt_sinh t).div (hasDerivAt_id t) hne).congr_deriv (by simp [id])
    have hmono : MonotoneOn q (Set.Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioi] at ht
        rw [(hderiv t ht).deriv]
        apply div_nonneg _ (sq_nonneg t)
        have := sinh_le_mul_cosh (le_of_lt ht)
        linarith
    have hle : q x ≤ q a := hmono hxpos ha hxa
    simp only [q] at hle
    rw [div_le_div_iff₀ hsa ha]
    rw [div_le_div_iff₀ hxpos ha] at hle
    nlinarith

private lemma exp_weighted_avg_le {α : Type*} [Fintype α]
    (w g : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i) :
    Real.exp ((∑ i, w i * g i) / (∑ i, w i)) ≤
      (∑ i, w i * Real.exp (g i)) / (∑ i, w i) := by
  let p : α → ℝ := fun i => w i / (∑ j, w j)
  have hp0 : ∀ i ∈ (Finset.univ : Finset α), 0 ≤ p i := fun i _ =>
    div_nonneg (hw i) (le_of_lt hW)
  have hp1 : ∑ i ∈ (Finset.univ : Finset α), p i = 1 := by
    simp only [p, ← Finset.sum_div]
    exact div_self (ne_of_gt hW)
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := p) (p := g) hp0 hp1
    (fun _ _ => Set.mem_univ _)
  have hL : (∑ i ∈ (Finset.univ : Finset α), p i * g i) =
      (∑ i, w i * g i) / (∑ i, w i) := by
    simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
  have hR : (∑ i ∈ (Finset.univ : Finset α), p i * Real.exp (g i)) =
      (∑ i, w i * Real.exp (g i)) / (∑ i, w i) := by
    simp only [p, div_mul_eq_mul_div, ← Finset.sum_div]
  simpa only [smul_eq_mul, hL, hR] using hj

/-! ## Section 6: Two-copy spin and agreement expansion and quadratic finite tilt bound -/

private noncomputable def graphZ {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (K H : ℝ) : ℝ :=
  ∑ σ : V → Bool,
    Real.exp (K * (∑ e ∈ E, spin (σ e.1) * spin (σ e.2)) + H * (∑ v : V, spin (σ v)))

private noncomputable def edgeWeight (K : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2 * Real.sinh K ^ 2
  | ⟨2, _⟩ => 2 * Real.sinh K * Real.cosh K

private lemma edgeWeight_nonneg {K : ℝ} (hK : 0 ≤ K) (s : Fin 3) : 0 ≤ edgeWeight K s := by
  fin_cases s
  · norm_num [edgeWeight]
  · exact mul_nonneg (by norm_num) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr hK))
      (le_of_lt (Real.cosh_pos K))

private noncomputable def edgeFactor (K : ℝ) (a b c d : Bool) : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => edgeWeight K 1 * (if c = d then 1 else 0)
  | ⟨2, _⟩ => edgeWeight K 2 * (if c = d then 1 else 0) * (spin a * spin b)

private lemma edge_two_copy_identity (K : ℝ) (a b c d : Bool) :
    Real.exp (K * (spin a * spin b + spin (a == c) * spin (b == d))) =
      ∑ s : Fin 3, edgeFactor K a b c d s := by
  rw [Fin.sum_univ_three]
  have h1 : 1 + 2 * Real.sinh K ^ 2 + 2 * Real.sinh K * Real.cosh K = Real.exp (2 * K) := by
    rw [Real.sinh_eq, Real.cosh_eq, show (2 : ℝ) * K = K + K by ring, Real.exp_add]
    have hne : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have h2 : 1 + 2 * Real.sinh K ^ 2 - 2 * Real.sinh K * Real.cosh K = Real.exp (-(2 * K)) := by
    rw [Real.sinh_eq, Real.cosh_eq, show -(2 * K) = (-K) + (-K) by ring, Real.exp_add]
    have hne : Real.exp K * Real.exp (-K) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  by_cases hcd : c = d
  · subst hcd
    have hbeq : spin (a == c) * spin (b == c) = spin a * spin b := by
      rw [spin_beq, spin_beq]
      calc spin a * spin c * (spin b * spin c) = spin a * spin b * spin c ^ 2 := by ring
        _ = spin a * spin b := by rw [spin_sq c, mul_one]
    rw [hbeq]
    simp only [edgeFactor, edgeWeight, ite_true, mul_one]
    cases a <;> cases b
    · have : K * (spin false * spin false + spin false * spin false) = 2 * K := by
        simp [spin]; ring
      rw [this, ← h1]; simp [spin]
    · have : K * (spin false * spin true + spin false * spin true) = -(2 * K) := by
        simp [spin]; ring
      rw [this, ← h2]; simp [spin]; ring
    · have : K * (spin true * spin false + spin true * spin false) = -(2 * K) := by
        simp [spin]; ring
      rw [this, ← h2]; simp [spin]; ring
    · have : K * (spin true * spin true + spin true * spin true) = 2 * K := by
        simp [spin]; ring
      rw [this, ← h1]; simp [spin]
  · have hcd_spin : spin c * spin d = -1 := by
      cases c <;> cases d <;> simp_all [spin]
    have hbeq : spin (a == c) * spin (b == d) = -(spin a * spin b) := by
      rw [spin_beq, spin_beq]
      calc spin a * spin c * (spin b * spin d) = (spin a * spin b) * (spin c * spin d) := by ring
        _ = -(spin a * spin b) := by rw [hcd_spin]; ring
    rw [hbeq]
    simp only [edgeFactor, edgeWeight, if_neg hcd, mul_zero, zero_mul, add_zero, add_neg_cancel,
      Real.exp_zero]

private def occGraph {V : Type*} (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (c : E → Fin 3) : SimpleGraph V where
  Adj u v := ∃ e : E, c e ≠ 0 ∧ ((e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u))
  symm := ⟨by
    rintro u v ⟨e, hc, h | h⟩
    · exact ⟨e, hc, Or.inr h⟩
    · exact ⟨e, hc, Or.inl h⟩⟩
  loopless := ⟨by
    rintro u ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hloop e.1 e.2 (h1.trans h2.symm)
    · exact hloop e.1 e.2 (h1.trans h2.symm)⟩

private def markedDeg {V : Type*} [DecidableEq V] (E : Finset (V × V))
    (c : E → Fin 3) (v : V) : ℕ :=
  (Finset.univ.filter (fun e : E => c e = 2 ∧ (e.1.1 = v ∨ e.1.2 = v))).card

private noncomputable def compVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V => G.connectedComponentMk v = C)

private noncomputable def compOddCard {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (c : E → Fin 3) (C : (occGraph E hloop c).ConnectedComponent) : ℕ := by
  classical
  exact ((compVerts (occGraph E hloop c) C).filter (fun v => ¬ Even (markedDeg E c v))).card

private noncomputable def compEvenCard {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (c : E → Fin 3) (C : (occGraph E hloop c).ConnectedComponent) : ℕ := by
  classical
  exact ((compVerts (occGraph E hloop c) C).filter (fun v => Even (markedDeg E c v))).card

private lemma compEven_add_odd {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (c : E → Fin 3) (C : (occGraph E hloop c).ConnectedComponent) :
    compEvenCard E hloop c C + compOddCard E hloop c C =
      (compVerts (occGraph E hloop c) C).card := by
  classical
  unfold compEvenCard compOddCard
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)),
      Finset.filter_union_filter_not_eq]

private lemma compVerts_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (compVerts G C).Nonempty := by
  classical
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩

private lemma even_compOddCard {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    (c : E → Fin 3) (C : (occGraph E hloop c).ConnectedComponent) :
    Even (compOddCard E hloop c C) := by
  classical
  let G := occGraph E hloop c
  have hsum_even : Even (∑ v ∈ compVerts G C, markedDeg E c v) := by
    have hrew : (∑ v ∈ compVerts G C, markedDeg E c v) =
        ∑ e : E, ∑ v ∈ compVerts G C,
          if c e = 2 ∧ (e.1.1 = v ∨ e.1.2 = v) then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold markedDeg
      rw [Finset.card_filter]
    rw [hrew]
    refine Finset.even_sum _ fun e _ => ?_
    by_cases hce : c e = 2
    · have hne0 : c e ≠ 0 := by rw [hce]; decide
      have hadj : G.Adj e.1.1 e.1.2 := ⟨e, hne0, Or.inl ⟨rfl, rfl⟩⟩
      have hmk : G.connectedComponentMk e.1.1 = G.connectedComponentMk e.1.2 :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      by_cases hC : G.connectedComponentMk e.1.1 = C
      · have hm1 : e.1.1 ∈ compVerts G C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩
        have hm2 : e.1.2 ∈ compVerts G C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk.symm.trans hC⟩
        have hne : e.1.1 ≠ e.1.2 := hloop e.1 e.2
        have hsub : (compVerts G C).filter (fun v => c e = 2 ∧ (e.1.1 = v ∨ e.1.2 = v)) =
            {e.1.1, e.1.2} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, _, rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hm1, hce, Or.inl rfl⟩
            · exact ⟨hm2, hce, Or.inr rfl⟩
        rw [← Finset.card_filter, hsub, Finset.card_pair hne]
        exact ⟨1, rfl⟩
      · have hzero : ∀ v ∈ compVerts G C,
            (if c e = 2 ∧ (e.1.1 = v ∨ e.1.2 = v) then (1 : ℕ) else 0) = 0 := by
          intro v hv
          rw [if_neg]
          rintro ⟨_, rfl | rfl⟩
          · exact hC (Finset.mem_filter.mp hv).2
          · exact hC (hmk.trans (Finset.mem_filter.mp hv).2)
        rw [Finset.sum_eq_zero hzero]
        exact ⟨0, rfl⟩
    · have hzero : ∀ v ∈ compVerts G C,
          (if c e = 2 ∧ (e.1.1 = v ∨ e.1.2 = v) then (1 : ℕ) else 0) = 0 := by
        intro v _
        rw [if_neg]
        rintro ⟨h1, _⟩
        exact hce h1
      rw [Finset.sum_eq_zero hzero]
      exact ⟨0, rfl⟩
  have hmod : (∑ v ∈ compVerts G C, markedDeg E c v) % 2 = compOddCard E hloop c C % 2 := by
    have hsplit : (∑ v ∈ compVerts G C, markedDeg E c v) =
        (∑ v ∈ (compVerts G C).filter (fun v => Even (markedDeg E c v)), markedDeg E c v) +
        (∑ v ∈ (compVerts G C).filter (fun v => ¬ Even (markedDeg E c v)), markedDeg E c v) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : Even (∑ v ∈ (compVerts G C).filter (fun v => Even (markedDeg E c v)), markedDeg E c v) :=
      Finset.even_sum _ fun v hv => (Finset.mem_filter.mp hv).2
    have h2 : (∑ v ∈ (compVerts G C).filter (fun v => ¬ Even (markedDeg E c v)), markedDeg E c v) % 2 =
        compOddCard E hloop c C % 2 := by
      unfold compOddCard
      rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hodd : Odd (markedDeg E c v) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hv).2
      rw [Nat.odd_iff.mp hodd]
    rw [hsplit, Nat.add_mod, Nat.even_iff.mp h1, zero_add, Nat.mod_mod, h2]
  rw [Nat.even_iff, ← hmod]
  exact Nat.even_iff.mp hsum_even

private noncomputable def compWeightVal (e m : ℕ) (H δ : ℝ) : ℝ :=
  (2 * Real.cosh (2 * H)) ^ e * (2 * Real.sinh (2 * H)) ^ m +
    (2 * Real.cosh (2 * δ)) ^ e * (2 * Real.sinh (2 * δ)) ^ m

private lemma compWeightVal_le {e m : ℕ} {H δ : ℝ}
    (hH : 0 < H) (hδ0 : 0 ≤ δ) (hδH : δ ≤ H) (hm : Even m) (hn : 1 ≤ e + m) :
    compWeightVal e m H δ ≤
      Real.exp ((2 + 1 / H ^ 2) * ((e + m : ℕ) : ℝ) * δ ^ 2) * compWeightVal e m H 0 := by
  have h2H : 0 < 2 * H := by linarith
  have hcoshH : 0 < Real.cosh (2 * H) := Real.cosh_pos (2 * H)
  have hsinhH : 0 < Real.sinh (2 * H) := Real.sinh_pos_iff.mpr h2H
  have hApos : 0 < (2 * Real.cosh (2 * H)) ^ e * (2 * Real.sinh (2 * H)) ^ m :=
    mul_pos (pow_pos (by linarith) e) (pow_pos (by linarith) m)
  by_cases hm0 : m = 0
  · subst hm0
    unfold compWeightVal
    simp only [pow_zero, mul_one, mul_zero, Real.cosh_zero, add_zero]
    have hcosh_ge : 1 ≤ Real.cosh (2 * δ) := Real.one_le_cosh (2 * δ)
    have hr_ge : 1 ≤ Real.cosh (2 * δ) ^ e := one_le_pow₀ hcosh_ge
    have hstep1 :
        (2 * Real.cosh (2 * H)) ^ e + (2 * Real.cosh (2 * δ)) ^ e ≤
          Real.cosh (2 * δ) ^ e * ((2 * Real.cosh (2 * H)) ^ e + 2 ^ e) := by
      have hrew : (2 * Real.cosh (2 * δ)) ^ e = Real.cosh (2 * δ) ^ e * 2 ^ e := by
        rw [mul_pow, mul_comm]
      rw [hrew, mul_add]
      have hA_le : (2 * Real.cosh (2 * H)) ^ e ≤
          Real.cosh (2 * δ) ^ e * (2 * Real.cosh (2 * H)) ^ e :=
        le_mul_of_one_le_left (le_of_lt (pow_pos (by linarith) e)) hr_ge
      linarith
    have hcosh_exp : Real.cosh (2 * δ) ^ e ≤ Real.exp (2 * (e : ℝ) * δ ^ 2) := by
      have hc1 : Real.cosh (2 * δ) ≤ Real.exp (2 * δ ^ 2) := by
        have := cosh_le_exp_half_sq (2 * δ)
        convert this using 2
        ring
      calc Real.cosh (2 * δ) ^ e ≤ (Real.exp (2 * δ ^ 2)) ^ e :=
            pow_le_pow_left₀ (le_of_lt (Real.cosh_pos _)) hc1 e
        _ = Real.exp ((e : ℝ) * (2 * δ ^ 2)) := (Real.exp_nat_mul _ e).symm
        _ = Real.exp (2 * (e : ℝ) * δ ^ 2) := by congr 1; ring
    have hexp_le : Real.exp (2 * (e : ℝ) * δ ^ 2) ≤
        Real.exp ((2 + 1 / H ^ 2) * (e : ℝ) * δ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h1 : 0 ≤ (1 / H ^ 2) * (e : ℝ) * δ ^ 2 := by positivity
      linarith
    have hBpos : 0 ≤ (2 * Real.cosh (2 * H)) ^ e + 2 ^ e := by positivity
    exact hstep1.trans (mul_le_mul_of_nonneg_right (hcosh_exp.trans hexp_le) hBpos)
  · rcases hm with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hm2 : 2 ≤ k + k := by omega
    unfold compWeightVal
    have hzero : (2 * Real.sinh (2 * 0)) ^ (k + k) = 0 := by
      rw [mul_zero, Real.sinh_zero, mul_zero, zero_pow (by omega)]
    rw [hzero, mul_zero, add_zero]
    have hcosh_le : Real.cosh (2 * δ) ≤ Real.cosh (2 * H) := by
      rw [Real.cosh_le_cosh]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    have hsinh_le : Real.sinh (2 * δ) / Real.sinh (2 * H) ≤ δ / H := by
      have := sinh_div_sinh_le h2H (by linarith : 0 ≤ 2 * δ) (by linarith : 2 * δ ≤ 2 * H)
      convert this using 1
      field_simp
    have hratio_le_one : Real.sinh (2 * δ) / Real.sinh (2 * H) ≤ 1 :=
      hsinh_le.trans ((div_le_one hH).mpr hδH)
    have hratio_nonneg : 0 ≤ Real.sinh (2 * δ) / Real.sinh (2 * H) :=
      div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (le_of_lt hsinhH)
    have hpow_le : (Real.sinh (2 * δ) / Real.sinh (2 * H)) ^ (k + k) ≤ (δ / H) ^ 2 := by
      calc (Real.sinh (2 * δ) / Real.sinh (2 * H)) ^ (k + k)
          ≤ (Real.sinh (2 * δ) / Real.sinh (2 * H)) ^ 2 :=
            pow_le_pow_of_le_one hratio_nonneg hratio_le_one hm2
        _ ≤ (δ / H) ^ 2 := pow_le_pow_left₀ hratio_nonneg hsinh_le 2
    have hcosh_pow : (2 * Real.cosh (2 * δ)) ^ e ≤ (2 * Real.cosh (2 * H)) ^ e :=
      pow_le_pow_left₀ (by positivity) (by linarith) e
    have hsinh_pow : (2 * Real.sinh (2 * δ)) ^ (k + k) ≤
        (δ / H) ^ 2 * (2 * Real.sinh (2 * H)) ^ (k + k) := by
      have hrew : (2 * Real.sinh (2 * δ)) ^ (k + k) =
          (Real.sinh (2 * δ) / Real.sinh (2 * H)) ^ (k + k) *
            (2 * Real.sinh (2 * H)) ^ (k + k) := by
        rw [mul_pow, mul_pow, div_pow]
        have hsne : Real.sinh (2 * H) ^ (k + k) ≠ 0 := ne_of_gt (pow_pos hsinhH _)
        field_simp [hsne]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    have hterm2 : (2 * Real.cosh (2 * δ)) ^ e * (2 * Real.sinh (2 * δ)) ^ (k + k) ≤
        (δ / H) ^ 2 * ((2 * Real.cosh (2 * H)) ^ e * (2 * Real.sinh (2 * H)) ^ (k + k)) := by
      calc (2 * Real.cosh (2 * δ)) ^ e * (2 * Real.sinh (2 * δ)) ^ (k + k)
          ≤ (2 * Real.cosh (2 * H)) ^ e * ((δ / H) ^ 2 * (2 * Real.sinh (2 * H)) ^ (k + k)) :=
            mul_le_mul hcosh_pow hsinh_pow (by positivity) (by positivity)
        _ = (δ / H) ^ 2 * ((2 * Real.cosh (2 * H)) ^ e * (2 * Real.sinh (2 * H)) ^ (k + k)) := by ring
    have hstep :
        (2 * Real.cosh (2 * H)) ^ e * (2 * Real.sinh (2 * H)) ^ (k + k) +
          (2 * Real.cosh (2 * δ)) ^ e * (2 * Real.sinh (2 * δ)) ^ (k + k) ≤
        (1 + (δ / H) ^ 2) * ((2 * Real.cosh (2 * H)) ^ e * (2 * Real.sinh (2 * H)) ^ (k + k)) := by
      linarith
    have hexp1 : 1 + (δ / H) ^ 2 ≤ Real.exp ((δ / H) ^ 2) := by
      linarith [Real.add_one_le_exp ((δ / H) ^ 2)]
    have hexp2 : Real.exp ((δ / H) ^ 2) ≤
        Real.exp ((2 + 1 / H ^ 2) * ((e + (k + k) : ℕ) : ℝ) * δ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hnR : (1 : ℝ) ≤ ((e + (k + k) : ℕ) : ℝ) := by exact_mod_cast hn
      have hsq : (δ / H) ^ 2 = (1 / H ^ 2) * δ ^ 2 := by rw [div_pow]; ring
      rw [hsq]
      nlinarith [sq_nonneg δ, div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (sq_nonneg H)]
    exact hstep.trans (mul_le_mul_of_nonneg_right (hexp1.trans hexp2) (le_of_lt hApos))

private lemma fintype_prod_eq_of_inst {α : Type*} (i₁ i₂ : Fintype α) (f : α → ℝ) :
    @Finset.prod α ℝ _ (@Finset.univ α i₁) f = @Finset.prod α ℝ _ (@Finset.univ α i₂) f := by
  cases Subsingleton.elim i₁ i₂
  rfl

private lemma two_copy_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2) (K H δ : ℝ) :
    graphZ E K (H + δ) * graphZ E K (H - δ) =
      ∑ c : E → Fin 3,
        (∏ e : E, edgeWeight K (c e)) *
          ∏ C : (occGraph E hloop c).ConnectedComponent,
            compWeightVal (compEvenCard E hloop c C) (compOddCard E hloop c C) H δ := by
  classical
  unfold graphZ
  rw [Finset.sum_mul_sum]
  -- Change variable from (σ, τ) to (σ, η) via τ v = (σ v == η v)
  let invEquiv : (V → Bool) × (V → Bool) ≃ (V → Bool) × (V → Bool) :=
    { toFun := fun p => (p.1, fun v => (p.1 v == p.2 v))
      invFun := fun p => (p.1, fun v => (p.1 v == p.2 v))
      left_inv := fun ⟨σ, η⟩ => Prod.ext rfl (funext fun v => by dsimp only; cases σ v <;> cases η v <;> rfl)
      right_inv := fun ⟨σ, τ⟩ => Prod.ext rfl (funext fun v => by dsimp only; cases σ v <;> cases τ v <;> rfl) }
  rw [← Fintype.sum_prod_type', ← invEquiv.sum_comp]
  have hterm_rew : ∀ p : (V → Bool) × (V → Bool),
      Real.exp (K * (∑ e ∈ E, spin ((invEquiv p).1 e.1) * spin ((invEquiv p).1 e.2)) +
          (H + δ) * (∑ v : V, spin ((invEquiv p).1 v))) *
        Real.exp (K * (∑ e ∈ E, spin ((invEquiv p).2 e.1) * spin ((invEquiv p).2 e.2)) +
          (H - δ) * (∑ v : V, spin ((invEquiv p).2 v))) =
      ∑ c : E → Fin 3,
        (∏ e : E, edgeFactor K (p.1 e.1.1) (p.1 e.1.2) (p.2 e.1.1) (p.2 e.1.2) (c e)) *
          ∏ v : V, Real.exp (spin (p.1 v) * ((H + δ) + (H - δ) * spin (p.2 v))) := by
    rintro ⟨σ, η⟩
    rw [← Real.exp_add]
    have hexp_split :
        (K * (∑ e ∈ E, spin (σ e.1) * spin (σ e.2)) + (H + δ) * (∑ v : V, spin (σ v))) +
        (K * (∑ e ∈ E, spin (σ e.1 == η e.1) * spin (σ e.2 == η e.2)) +
          (H - δ) * (∑ v : V, spin (σ v == η v))) =
        (∑ e : E, K * (spin (σ e.1.1) * spin (σ e.1.2) +
            spin (σ e.1.1 == η e.1.1) * spin (σ e.1.2 == η e.1.2))) +
        (∑ v : V, spin (σ v) * ((H + δ) + (H - δ) * spin (η v))) := by
      have he1 : ∑ e : E, K * (spin (σ e.1.1) * spin (σ e.1.2) +
            spin (σ e.1.1 == η e.1.1) * spin (σ e.1.2 == η e.1.2)) =
          K * (∑ e ∈ E, spin (σ e.1) * spin (σ e.2)) +
          K * (∑ e ∈ E, spin (σ e.1 == η e.1) * spin (σ e.2 == η e.2)) := by
        rw [← Finset.sum_attach E (fun e => spin (σ e.1) * spin (σ e.2)),
            ← Finset.sum_attach E (fun e => spin (σ e.1 == η e.1) * spin (σ e.2 == η e.2))]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      have hv1 : ∑ v : V, spin (σ v) * ((H + δ) + (H - δ) * spin (η v)) =
          (H + δ) * (∑ v : V, spin (σ v)) + (H - δ) * (∑ v : V, spin (σ v == η v)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [spin_beq]; ring
      linarith
    simp only [invEquiv, Equiv.coe_fn_mk]
    rw [hexp_split, Real.exp_add, Real.exp_sum, Real.exp_sum]
    simp_rw [edge_two_copy_identity]
    rw [Fintype.prod_sum, Finset.sum_mul]
  simp_rw [hterm_rew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  -- Now fix c : E → Fin 3 and evaluate the sum over (σ, η)
  let G := occGraph E hloop c
  have hprod_edge : ∀ σ η : V → Bool,
      (∏ e : E, edgeFactor K (σ e.1.1) (σ e.1.2) (η e.1.1) (η e.1.2) (c e)) =
        (∏ e : E, edgeWeight K (c e)) *
        (if ∀ e : E, c e ≠ 0 → η e.1.1 = η e.1.2 then 1 else 0) *
        (∏ v : V, spin (σ v) ^ markedDeg E c v) := by
    intro σ η
    have hfactor : ∀ e : E,
        edgeFactor K (σ e.1.1) (σ e.1.2) (η e.1.1) (η e.1.2) (c e) =
          edgeWeight K (c e) *
          (if c e ≠ 0 → η e.1.1 = η e.1.2 then (1 : ℝ) else 0) *
          (if c e = 2 then spin (σ e.1.1) * spin (σ e.1.2) else 1) := by
      intro e
      generalize c e = s
      fin_cases s
      · simp [edgeFactor, edgeWeight]
      · by_cases heq : η e.1.1 = η e.1.2 <;> simp [edgeFactor, edgeWeight, heq]
      · by_cases heq : η e.1.1 = η e.1.2 <;> simp [edgeFactor, edgeWeight, heq]
    simp_rw [hfactor, Finset.prod_mul_distrib]
    congr 1
    · congr 1
      by_cases hall : ∀ e : E, c e ≠ 0 → η e.1.1 = η e.1.2
      · rw [if_pos hall]
        refine Finset.prod_eq_one fun e _ => ?_
        rw [if_pos (hall e)]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨e, hce, hne⟩
        refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
        rw [if_neg (fun h => hne (h hce))]
    · -- Product of spins over marked edges equals product over vertices of spin^(markedDeg)
      let M : Finset E := Finset.univ.filter (fun e : E => c e = 2)
      have hM : (∏ e : E, if c e = 2 then spin (σ e.1.1) * spin (σ e.1.2) else 1) =
          (∏ e ∈ M, spin (σ e.1.1)) * (∏ e ∈ M, spin (σ e.1.2)) := by
        rw [← Finset.prod_filter, Finset.prod_mul_distrib]
      rw [hM]
      have hfib1 : (∏ e ∈ M, spin (σ e.1.1)) =
          ∏ v : V, spin (σ v) ^ (M.filter (fun e : E => e.1.1 = v)).card := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun e : E => e.1.1)
          (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hc : (∏ e ∈ M.filter (fun e : E => e.1.1 = v), spin (σ e.1.1)) =
            ∏ _e ∈ M.filter (fun e : E => e.1.1 = v), spin (σ v) :=
          Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
        rw [hc, Finset.prod_const]
      have hfib2 : (∏ e ∈ M, spin (σ e.1.2)) =
          ∏ v : V, spin (σ v) ^ (M.filter (fun e : E => e.1.2 = v)).card := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun e : E => e.1.2)
          (t := (Finset.univ : Finset V)) (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun v _ => ?_
        have hc : (∏ e ∈ M.filter (fun e : E => e.1.2 = v), spin (σ e.1.2)) =
            ∏ _e ∈ M.filter (fun e : E => e.1.2 = v), spin (σ v) :=
          Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
        rw [hc, Finset.prod_const]
      rw [hfib1, hfib2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [← pow_add]
      congr 1
      have hdisj : Disjoint (M.filter (fun e : E => e.1.1 = v))
          (M.filter (fun e : E => e.1.2 = v)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hloop e.1 e.2 ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      rw [← Finset.card_union_of_disjoint hdisj]
      unfold markedDeg
      congr 1
      ext e
      simp only [M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
  simp_rw [hprod_edge, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type_right]
  -- Swap sums so η is outer, σ is inner
  have hinner_σ : ∀ η : V → Bool,
      (∑ σ : V → Bool,
        (if ∀ e : E, c e ≠ 0 → η e.1.1 = η e.1.2 then (1 : ℝ) else 0) *
          ((∏ v : V, spin (σ v) ^ markedDeg E c v) *
            ∏ v : V, Real.exp (spin (σ v) * ((H + δ) + (H - δ) * spin (η v))))) =
      (if ∀ e : E, c e ≠ 0 → η e.1.1 = η e.1.2 then (1 : ℝ) else 0) *
        ∏ v : V, ∑ b : Bool,
          spin b ^ markedDeg E c v * Real.exp (spin b * ((H + δ) + (H - δ) * spin (η v))) := by
    intro η
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun v b =>
      spin b ^ markedDeg E c v * Real.exp (spin b * ((H + δ) + (H - δ) * spin (η v))))).symm
  simp_rw [hinner_σ]
  -- Bijection between constant-on-components η and f : G.ConnectedComponent → Bool
  let validEta : Finset (V → Bool) :=
    Finset.univ.filter (fun η : V → Bool => ∀ e : E, c e ≠ 0 → η e.1.1 = η e.1.2)
  have hvalid_sum :
      (∑ η : V → Bool,
        (if ∀ e : E, c e ≠ 0 → η e.1.1 = η e.1.2 then (1 : ℝ) else 0) *
          ∏ v : V, ∑ b : Bool,
            spin b ^ markedDeg E c v * Real.exp (spin b * ((H + δ) + (H - δ) * spin (η v)))) =
      ∑ η ∈ validEta,
        ∏ v : V, ∑ b : Bool,
          spin b ^ markedDeg E c v * Real.exp (spin b * ((H + δ) + (H - δ) * spin (η v))) := by
    simp only [ite_mul, one_mul, zero_mul]
    exact (Finset.sum_filter (fun η : V → Bool => ∀ e : E, c e ≠ 0 → η e.1.1 = η e.1.2) _).symm
  rw [hvalid_sum]
  let liftFn : (G.ConnectedComponent → Bool) → (V → Bool) :=
    fun f v => f (G.connectedComponentMk v)
  have hlift_inj : Function.Injective liftFn := by
    intro f₁ f₂ heq
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v => exact congrFun heq v
  have hlift_image : Finset.univ.image liftFn = validEta := by
    ext η
    simp only [validEta, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨f, rfl⟩ e hce
      have hadj : G.Adj e.1.1 e.1.2 := ⟨e, hce, Or.inl ⟨rfl, rfl⟩⟩
      have hmk : G.connectedComponentMk e.1.1 = G.connectedComponentMk e.1.2 :=
        SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable
      simp [liftFn, hmk]
    · intro hvalid
      have hreach : ∀ u v : V, G.Reachable u v → η u = η v := by
        intro u v hr
        rcases hr with ⟨w⟩
        induction w with
        | nil => rfl
        | @cons a b d hab _ ih =>
          rcases hab with ⟨e, hce, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact (hvalid e hce).trans ih
          · exact (hvalid e hce).symm.trans ih
      refine ⟨Quot.lift η (fun a b hab => hreach a b hab), ?_⟩
      funext v
      rfl
  rw [← hlift_image, Finset.sum_image (fun a _ b _ h => hlift_inj h)]
  -- Group product over v : V into connected components C
  have hcomp_prod : ∀ f : G.ConnectedComponent → Bool,
      (∏ v : V, ∑ b : Bool,
        spin b ^ markedDeg E c v * Real.exp (spin b * ((H + δ) + (H - δ) * spin (liftFn f v)))) =
      ∏ C : G.ConnectedComponent,
        (if f C then
          (2 * Real.cosh (2 * H)) ^ compEvenCard E hloop c C *
            (2 * Real.sinh (2 * H)) ^ compOddCard E hloop c C
        else
          (2 * Real.cosh (2 * δ)) ^ compEvenCard E hloop c C *
            (2 * Real.sinh (2 * δ)) ^ compOddCard E hloop c C) := by
    intro f
    rw [← Finset.prod_fiberwise_of_maps_to (g := G.connectedComponentMk)
      (t := (Finset.univ : Finset G.ConnectedComponent)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun C _ => ?_
    have hverts : Finset.univ.filter (fun v : V => G.connectedComponentMk v = C) =
        compVerts G C := rfl
    rw [hverts]
    have hconst : ∀ v ∈ compVerts G C,
        (∑ b : Bool, spin b ^ markedDeg E c v *
          Real.exp (spin b * ((H + δ) + (H - δ) * spin (liftFn f v)))) =
        if Even (markedDeg E c v) then
          2 * Real.cosh (if f C then 2 * H else 2 * δ)
        else
          2 * Real.sinh (if f C then 2 * H else 2 * δ) := by
      intro v hv
      have hvC : G.connectedComponentMk v = C := (Finset.mem_filter.mp hv).2
      rw [sum_bool_spin_pow_exp]
      simp only [liftFn, hvC]
      cases f C
      · have harg : H + δ + (H - δ) * (-1) = 2 * δ := by ring
        simp only [spin_false, harg, Bool.false_eq_true, ↓reduceIte]
      · have harg : H + δ + (H - δ) * 1 = 2 * H := by ring
        simp only [spin_true, harg, ↓reduceIte]
    rw [Finset.prod_congr rfl hconst]
    rw [← Finset.prod_filter_mul_prod_filter_not (compVerts G C) (fun v => Even (markedDeg E c v))]
    have hpe : (∏ v ∈ (compVerts G C).filter (fun v => Even (markedDeg E c v)),
        if Even (markedDeg E c v) then 2 * Real.cosh (if f C then 2 * H else 2 * δ)
        else 2 * Real.sinh (if f C then 2 * H else 2 * δ)) =
        (2 * Real.cosh (if f C then 2 * H else 2 * δ)) ^ compEvenCard E hloop c C := by
      unfold compEvenCard
      have hc : (∏ v ∈ (compVerts G C).filter (fun v => Even (markedDeg E c v)),
          if Even (markedDeg E c v) then 2 * Real.cosh (if f C then 2 * H else 2 * δ)
          else 2 * Real.sinh (if f C then 2 * H else 2 * δ)) =
          ∏ _v ∈ (compVerts G C).filter (fun v => Even (markedDeg E c v)),
            2 * Real.cosh (if f C then 2 * H else 2 * δ) :=
        Finset.prod_congr rfl fun v hv => if_pos (Finset.mem_filter.mp hv).2
      rw [hc, Finset.prod_const]
    have hpo : (∏ v ∈ (compVerts G C).filter (fun v => ¬ Even (markedDeg E c v)),
        if Even (markedDeg E c v) then 2 * Real.cosh (if f C then 2 * H else 2 * δ)
        else 2 * Real.sinh (if f C then 2 * H else 2 * δ)) =
        (2 * Real.sinh (if f C then 2 * H else 2 * δ)) ^ compOddCard E hloop c C := by
      unfold compOddCard
      have hc : (∏ v ∈ (compVerts G C).filter (fun v => ¬ Even (markedDeg E c v)),
          if Even (markedDeg E c v) then 2 * Real.cosh (if f C then 2 * H else 2 * δ)
          else 2 * Real.sinh (if f C then 2 * H else 2 * δ)) =
          ∏ _v ∈ (compVerts G C).filter (fun v => ¬ Even (markedDeg E c v)),
            2 * Real.sinh (if f C then 2 * H else 2 * δ) :=
        Finset.prod_congr rfl fun v hv => if_neg (Finset.mem_filter.mp hv).2
      rw [hc, Finset.prod_const]
    rw [hpe, hpo]
    cases f C <;> simp
  simp_rw [hcomp_prod]
  let F : G.ConnectedComponent → Bool → ℝ := fun C b =>
    if b then
      (2 * Real.cosh (2 * H)) ^ compEvenCard E hloop c C *
        (2 * Real.sinh (2 * H)) ^ compOddCard E hloop c C
    else
      (2 * Real.cosh (2 * δ)) ^ compEvenCard E hloop c C *
        (2 * Real.sinh (2 * δ)) ^ compOddCard E hloop c C
  have hps : (∑ x : G.ConnectedComponent → Bool, ∏ C : G.ConnectedComponent, F C (x C)) =
      ∏ C : G.ConnectedComponent, ∑ b : Bool, F C b := (Fintype.prod_sum F).symm
  change (∑ x : G.ConnectedComponent → Bool, ∏ C : G.ConnectedComponent, F C (x C)) = _
  rw [hps]
  refine (Finset.prod_congr rfl fun C _ => ?_).trans (fintype_prod_eq_of_inst _ _ _)
  rw [Fintype.sum_bool]
  rfl

private lemma two_copy_tilt_bound {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (hloop : ∀ e ∈ E, e.1 ≠ e.2)
    {K H δ : ℝ} (hK : 0 ≤ K) (hH : 0 < H) (hδ0 : 0 ≤ δ) (hδH : δ ≤ H) :
    graphZ E K (H + δ) * graphZ E K (H - δ) ≤
      Real.exp ((2 + 1 / H ^ 2) * (Fintype.card V : ℝ) * δ ^ 2) * (graphZ E K H) ^ 2 := by
  classical
  rw [two_copy_expansion E hloop K H δ]
  have hsq : (graphZ E K H) ^ 2 = graphZ E K (H + 0) * graphZ E K (H - 0) := by
    simp [sq]
  rw [hsq, two_copy_expansion E hloop K H 0, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun e _ => edgeWeight_nonneg hK (c e))
  let G := occGraph E hloop c
  have hcard_sum : ∑ C : G.ConnectedComponent, (compVerts G C).card = Fintype.card V := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := G.connectedComponentMk) (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset G.ConnectedComponent)) (fun _ _ => Finset.mem_univ _)
    simpa [compVerts] using h1.symm
  have hexp_prod :
      Real.exp ((2 + 1 / H ^ 2) * (Fintype.card V : ℝ) * δ ^ 2) =
        ∏ C : G.ConnectedComponent,
          Real.exp ((2 + 1 / H ^ 2) * ((compVerts G C).card : ℝ) * δ ^ 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [← hcard_sum, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hexp_prod]
  have hle_G :
      (∏ C : G.ConnectedComponent, compWeightVal (compEvenCard E hloop c C) (compOddCard E hloop c C) H δ) ≤
      (∏ C : G.ConnectedComponent, Real.exp ((2 + 1 / H ^ 2) * ((compVerts G C).card : ℝ) * δ ^ 2)) *
        (∏ C : G.ConnectedComponent, compWeightVal (compEvenCard E hloop c C) (compOddCard E hloop c C) H 0) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun C _ => ?_) (fun C _ => ?_)
    · unfold compWeightVal
      have h2H : 0 < 2 * H := by linarith
      have h2δ : 0 ≤ 2 * δ := by linarith
      have hc1 : 0 ≤ Real.cosh (2 * H) := le_of_lt (Real.cosh_pos _)
      have hs1 : 0 ≤ Real.sinh (2 * H) := le_of_lt (Real.sinh_pos_iff.mpr h2H)
      have hc2 : 0 ≤ Real.cosh (2 * δ) := le_of_lt (Real.cosh_pos _)
      have hs2 : 0 ≤ Real.sinh (2 * δ) := Real.sinh_nonneg_iff.mpr h2δ
      positivity
    · have hn : 1 ≤ compEvenCard E hloop c C + compOddCard E hloop c C := by
        rw [compEven_add_odd]
        exact Finset.card_pos.mpr (compVerts_nonempty G C)
      have hle := compWeightVal_le hH hδ0 hδH (even_compOddCard E hloop c C) hn
      rwa [compEven_add_odd] at hle
  calc _ = ∏ C : G.ConnectedComponent, compWeightVal (compEvenCard E hloop c C) (compOddCard E hloop c C) H δ :=
        fintype_prod_eq_of_inst _ _ _
    _ ≤ (∏ C : G.ConnectedComponent, Real.exp ((2 + 1 / H ^ 2) * ((compVerts G C).card : ℝ) * δ ^ 2)) *
          (∏ C : G.ConnectedComponent, compWeightVal (compEvenCard E hloop c C) (compOddCard E hloop c C) H 0) :=
        hle_G
    _ = _ := by
        congr 1
        exact fintype_prod_eq_of_inst _ _ _

/-! ## Section 7: Free partition function, surface cost, Jensen, and origin gap convergence -/

private def orientedEdges (Λ : Finset (ℤ × ℤ)) : Finset (Λ × Λ) :=
  (Finset.univ : Finset (Λ × Λ)).filter (fun e =>
    e.2.1 = (e.1.1.1 + 1, e.1.1.2) ∨ e.2.1 = (e.1.1.1, e.1.1.2 + 1))

private lemma orientedEdges_loopless (Λ : Finset (ℤ × ℤ)) :
    ∀ e ∈ orientedEdges Λ, e.1 ≠ e.2 := by
  rintro ⟨⟨⟨x₁, y₁⟩, h₁⟩, ⟨⟨x₂, y₂⟩, h₂⟩⟩ he hEq
  have hcond := (Finset.mem_filter.mp he).2
  have hxy : (x₁, y₁) = (x₂, y₂) := congrArg Subtype.val hEq
  simp only [Prod.mk.injEq] at hcond hxy
  omega

private lemma interiorEnergy_eq_sum_orientedEdges (Λ : Finset (ℤ × ℤ))
    (η : ℤ × ℤ → Bool) (σ : Λ → Bool) :
    interiorEnergy Λ (extend Λ η σ) =
      ∑ e ∈ orientedEdges Λ, spin (σ e.1) * spin (σ e.2) := by
  unfold interiorEnergy
  have h1 : (∑ u ∈ Λ, ∑ v ∈ (neighbors u).filter (fun v => v ∈ Λ),
      spin (extend Λ η σ u) * spin (extend Λ η σ v)) =
      ∑ u : Λ, ∑ v : Λ, if v.1 ∈ neighbors u.1 then spin (σ u) * spin (σ v) else 0 := by
    rw [← Finset.sum_attach Λ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter]
    have hbij : (neighbors u.1).filter (fun v => v ∈ Λ) =
        (Finset.univ.filter (fun v : Λ => v.1 ∈ neighbors u.1)).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨v, h2⟩, h1, rfl⟩
      · rintro ⟨⟨w, hw⟩, h1, rfl⟩
        exact ⟨h1, hw⟩
    rw [hbij, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [extend, u.2, v.2]
  rw [h1]
  have hsplit : ∀ u v : Λ,
      (if v.1 ∈ neighbors u.1 then spin (σ u) * spin (σ v) else 0) =
      (if (u, v) ∈ orientedEdges Λ then spin (σ u) * spin (σ v) else 0) +
      (if (v, u) ∈ orientedEdges Λ then spin (σ u) * spin (σ v) else 0) := by
    intro ⟨⟨ux, uy⟩, hu⟩ ⟨⟨vx, vy⟩, hv⟩
    simp only [mem_neighbors_iff, orientedEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.mk.injEq]
    by_cases h1 : (vx = ux + 1 ∧ vy = uy) ∨ (vx = ux ∧ vy = uy + 1)
    · have h2 : ¬ ((ux = vx + 1 ∧ uy = vy) ∨ (ux = vx ∧ uy = vy + 1)) := by omega
      have h3 : (vx = ux + 1 ∧ vy = uy) ∨ (vx = ux - 1 ∧ vy = uy) ∨
          (vx = ux ∧ vy = uy + 1) ∨ (vx = ux ∧ vy = uy - 1) := by omega
      rw [if_pos h3, if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : (ux = vx + 1 ∧ uy = vy) ∨ (ux = vx ∧ uy = vy + 1)
      · have h3 : (vx = ux + 1 ∧ vy = uy) ∨ (vx = ux - 1 ∧ vy = uy) ∨
            (vx = ux ∧ vy = uy + 1) ∨ (vx = ux ∧ vy = uy - 1) := by omega
        rw [if_pos h3, if_neg h1, if_pos h2, zero_add]
      · have h3 : ¬ ((vx = ux + 1 ∧ vy = uy) ∨ (vx = ux - 1 ∧ vy = uy) ∨
            (vx = ux ∧ vy = uy + 1) ∨ (vx = ux ∧ vy = uy - 1)) := by omega
        rw [if_neg h3, if_neg h1, if_neg h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hpart1 : (∑ u : Λ, ∑ v : Λ, if (u, v) ∈ orientedEdges Λ then spin (σ u) * spin (σ v) else 0) =
      ∑ e ∈ orientedEdges Λ, spin (σ e.1) * spin (σ e.2) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    congr 1
    ext e
    simp
  have hpart2 : (∑ u : Λ, ∑ v : Λ, if (v, u) ∈ orientedEdges Λ then spin (σ u) * spin (σ v) else 0) =
      ∑ e ∈ orientedEdges Λ, spin (σ e.1) * spin (σ e.2) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ v u : Λ,
        (if (v, u) ∈ orientedEdges Λ then spin (σ u) * spin (σ v) else 0) =
        (if (v, u) ∈ orientedEdges Λ then spin (σ v) * spin (σ u) else 0) := by
      intro v u; by_cases h : (v, u) ∈ orientedEdges Λ <;> simp [h, mul_comm]
    simp_rw [hcomm]
    exact hpart1
  rw [hpart1, hpart2]
  ring

private lemma magnetization_extend (Λ : Finset (ℤ × ℤ)) (η : ℤ × ℤ → Bool) (σ : Λ → Bool) :
    magnetization Λ (extend Λ η σ) = ∑ v : Λ, spin (σ v) := by
  unfold magnetization
  rw [← Finset.sum_attach Λ]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [extend, v.2]

private def boundaryCard (Λ : Finset (ℤ × ℤ)) : ℕ :=
  ∑ u ∈ Λ, ((neighbors u).filter (fun w => w ∉ Λ)).card

private lemma abs_boundaryEnergy_le (Λ : Finset (ℤ × ℤ)) (s : ℤ × ℤ → Bool) :
    |boundaryEnergy Λ s| ≤ (boundaryCard Λ : ℝ) := by
  unfold boundaryEnergy boundaryCard
  rw [Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun u _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ w ∈ (neighbors u).filter (fun w => w ∉ Λ),
      |spin (s u) * spin (s w)| = 1 := by
    intro w _
    rw [abs_mul, abs_spin, abs_spin, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma partitionFunction_le_freeZ (Λ : Finset (ℤ × ℤ)) {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (h : ℝ) (η : ℤ × ℤ → Bool) :
    partitionFunction Λ β J h η ≤
      Real.exp (β * J * (boundaryCard Λ : ℝ)) * graphZ (orientedEdges Λ) (β * J) (β * h) := by
  unfold partitionFunction graphZ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  unfold boltzmannWeight hamiltonian
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [interiorEnergy_eq_sum_orientedEdges, magnetization_extend]
  have hb := (abs_le.mp (abs_boundaryEnergy_le Λ (extend Λ η σ))).2
  have hβJ : 0 ≤ β * J := mul_nonneg hβ hJ
  nlinarith

private lemma freeZ_le_partitionFunction (Λ : Finset (ℤ × ℤ)) {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J)
    (h : ℝ) (η : ℤ × ℤ → Bool) :
    Real.exp (-(β * J * (boundaryCard Λ : ℝ))) * graphZ (orientedEdges Λ) (β * J) (β * h) ≤
      partitionFunction Λ β J h η := by
  unfold partitionFunction graphZ
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  unfold boltzmannWeight hamiltonian
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [interiorEnergy_eq_sum_orientedEdges, magnetization_extend]
  have hb := (abs_le.mp (abs_boundaryEnergy_le Λ (extend Λ η σ))).1
  have hβJ : 0 ≤ β * J := mul_nonneg hβ hJ
  nlinarith

private lemma graphZ_pos {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) (K H : ℝ) :
    0 < graphZ E K H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

private lemma avg_mag_gap_bound (Λ : Finset (ℤ × ℤ)) (hΛ : Λ.Nonempty)
    {β J h δ : ℝ} (hβ : 0 < β) (hJ : 0 ≤ J) (hh : 0 < h)
    (hδ0 : 0 < δ) (hδH : δ ≤ β * h) :
    (∑ v ∈ Λ, (gibbsExp Λ β J h plusBC (fun s => spin (s v)) -
        gibbsExp Λ β J h minusBC (fun s => spin (s v)))) / (Λ.card : ℝ) ≤
      (2 + 1 / (β * h) ^ 2) * δ +
        (4 * (β * J) * (boundaryCard Λ : ℝ)) / (δ * (Λ.card : ℝ)) := by
  have hβ0 : 0 ≤ β := le_of_lt hβ
  have hΛpos : (0 : ℝ) < (Λ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hΛ
  -- Step 1: Jensen for plusBC with +δ * magnetization
  have hj_plus :
      δ * gibbsExp Λ β J h plusBC (magnetization Λ) ≤
        Real.log (partitionFunction Λ β J (h + δ / β) plusBC) -
          Real.log (partitionFunction Λ β J h plusBC) := by
    have hnum : (∑ σ : Λ → Bool, boltzmannWeight Λ β J h plusBC σ *
          Real.exp (δ * magnetization Λ (extend Λ plusBC σ))) =
        partitionFunction Λ β J (h + δ / β) plusBC := by
      unfold partitionFunction boltzmannWeight hamiltonian
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Real.exp_add]
      congr 1
      have hβne : β ≠ 0 := ne_of_gt hβ
      field_simp [hβne]
      ring
    have hj := exp_weighted_avg_le (boltzmannWeight Λ β J h plusBC)
      (fun σ => δ * magnetization Λ (extend Λ plusBC σ))
      (fun σ => le_of_lt (boltzmannWeight_pos Λ β J h plusBC σ))
      (partitionFunction_pos Λ β J h plusBC)
    have hL : (∑ σ : Λ → Bool, boltzmannWeight Λ β J h plusBC σ *
          (δ * magnetization Λ (extend Λ plusBC σ))) /
        (∑ σ : Λ → Bool, boltzmannWeight Λ β J h plusBC σ) =
        δ * gibbsExp Λ β J h plusBC (magnetization Λ) := by
      rw [← gibbsExp_const_mul]
      rfl
    rw [hL, hnum] at hj
    have hZ1 : 0 < partitionFunction Λ β J h plusBC := partitionFunction_pos _ _ _ _ _
    have hZ2 : 0 < partitionFunction Λ β J (h + δ / β) plusBC := partitionFunction_pos _ _ _ _ _
    change Real.exp (δ * gibbsExp Λ β J h plusBC (magnetization Λ)) ≤
      partitionFunction Λ β J (h + δ / β) plusBC / partitionFunction Λ β J h plusBC at hj
    have hlog := Real.log_le_log (Real.exp_pos _) hj
    rwa [Real.log_exp, Real.log_div (ne_of_gt hZ2) (ne_of_gt hZ1)] at hlog
  -- Step 2: Jensen for minusBC with -δ * magnetization
  have hj_minus :
      -(δ * gibbsExp Λ β J h minusBC (magnetization Λ)) ≤
        Real.log (partitionFunction Λ β J (h - δ / β) minusBC) -
          Real.log (partitionFunction Λ β J h minusBC) := by
    have hnum : (∑ σ : Λ → Bool, boltzmannWeight Λ β J h minusBC σ *
          Real.exp ((-δ) * magnetization Λ (extend Λ minusBC σ))) =
        partitionFunction Λ β J (h - δ / β) minusBC := by
      unfold partitionFunction boltzmannWeight hamiltonian
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Real.exp_add]
      congr 1
      have hβne : β ≠ 0 := ne_of_gt hβ
      field_simp [hβne]
      ring
    have hj := exp_weighted_avg_le (boltzmannWeight Λ β J h minusBC)
      (fun σ => (-δ) * magnetization Λ (extend Λ minusBC σ))
      (fun σ => le_of_lt (boltzmannWeight_pos Λ β J h minusBC σ))
      (partitionFunction_pos Λ β J h minusBC)
    have hL : (∑ σ : Λ → Bool, boltzmannWeight Λ β J h minusBC σ *
          ((-δ) * magnetization Λ (extend Λ minusBC σ))) /
        (∑ σ : Λ → Bool, boltzmannWeight Λ β J h minusBC σ) =
        -(δ * gibbsExp Λ β J h minusBC (magnetization Λ)) := by
      have h1 := gibbsExp_const_mul Λ β J h minusBC (-δ) (magnetization Λ)
      unfold gibbsExp partitionFunction at h1 ⊢
      rw [h1]
      ring
    rw [hL, hnum] at hj
    have hZ1 : 0 < partitionFunction Λ β J h minusBC := partitionFunction_pos _ _ _ _ _
    have hZ2 : 0 < partitionFunction Λ β J (h - δ / β) minusBC := partitionFunction_pos _ _ _ _ _
    change Real.exp (-(δ * gibbsExp Λ β J h minusBC (magnetization Λ))) ≤
      partitionFunction Λ β J (h - δ / β) minusBC / partitionFunction Λ β J h minusBC at hj
    have hlog := Real.log_le_log (Real.exp_pos _) hj
    rwa [Real.log_exp, Real.log_div (ne_of_gt hZ2) (ne_of_gt hZ1)] at hlog
  -- Step 3: Compare all four partition functions with freeZ
  have hlog_upper : ∀ (h' : ℝ) (η : ℤ × ℤ → Bool),
      Real.log (partitionFunction Λ β J h' η) ≤
        β * J * (boundaryCard Λ : ℝ) + Real.log (graphZ (orientedEdges Λ) (β * J) (β * h')) := by
    intro h' η
    have h1 := partitionFunction_le_freeZ Λ hβ0 hJ h' η
    have hlog := Real.log_le_log (partitionFunction_pos Λ β J h' η) h1
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (graphZ_pos _ _ _)), Real.log_exp] at hlog
    exact hlog
  have hlog_lower : ∀ (h' : ℝ) (η : ℤ × ℤ → Bool),
      -(β * J * (boundaryCard Λ : ℝ)) + Real.log (graphZ (orientedEdges Λ) (β * J) (β * h')) ≤
        Real.log (partitionFunction Λ β J h' η) := by
    intro h' η
    have h1 := freeZ_le_partitionFunction Λ hβ0 hJ h' η
    have hlog := Real.log_le_log
      (mul_pos (Real.exp_pos _) (graphZ_pos _ _ _)) h1
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (graphZ_pos _ _ _)), Real.log_exp] at hlog
    exact hlog
  -- Step 4: Two-copy quadratic finite tilt bound
  have htilt :
      Real.log (graphZ (orientedEdges Λ) (β * J) (β * h + δ)) +
        Real.log (graphZ (orientedEdges Λ) (β * J) (β * h - δ)) -
        2 * Real.log (graphZ (orientedEdges Λ) (β * J) (β * h)) ≤
      (2 + 1 / (β * h) ^ 2) * (Λ.card : ℝ) * δ ^ 2 := by
    have h2c := two_copy_tilt_bound (orientedEdges Λ) (orientedEdges_loopless Λ)
      (mul_nonneg hβ0 hJ) (mul_pos hβ hh) (le_of_lt hδ0) hδH
    have hcard : Fintype.card Λ = Λ.card := Fintype.card_coe Λ
    rw [hcard] at h2c
    have hlog := Real.log_le_log (mul_pos (graphZ_pos _ _ _) (graphZ_pos _ _ _)) h2c
    rw [Real.log_mul (ne_of_gt (graphZ_pos _ _ _)) (ne_of_gt (graphZ_pos _ _ _)),
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (sq_pos_of_pos (graphZ_pos _ _ _))),
        Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hβne : β ≠ 0 := ne_of_gt hβ
  have hmul_plus : β * (h + δ / β) = β * h + δ := by field_simp [hβne]
  have hmul_minus : β * (h - δ / β) = β * h - δ := by field_simp [hβne]
  have hlu1 := hlog_upper (h + δ / β) plusBC
  have hlu2 := hlog_upper (h - δ / β) minusBC
  have hll1 := hlog_lower h plusBC
  have hll2 := hlog_lower h minusBC
  rw [hmul_plus] at hlu1
  rw [hmul_minus] at hlu2
  have hmag_eq :
      (∑ v ∈ Λ, (gibbsExp Λ β J h plusBC (fun s => spin (s v)) -
          gibbsExp Λ β J h minusBC (fun s => spin (s v)))) =
      gibbsExp Λ β J h plusBC (magnetization Λ) -
        gibbsExp Λ β J h minusBC (magnetization Λ) := by
    rw [Finset.sum_sub_distrib]
    unfold magnetization
    rw [gibbsExp_sum, gibbsExp_sum]
  rw [hmag_eq]
  have hcomb :
      δ * (gibbsExp Λ β J h plusBC (magnetization Λ) -
          gibbsExp Λ β J h minusBC (magnetization Λ)) ≤
      (2 + 1 / (β * h) ^ 2) * (Λ.card : ℝ) * δ ^ 2 +
        4 * (β * J) * (boundaryCard Λ : ℝ) := by
    linarith
  have hdiv_pos : 0 < δ * (Λ.card : ℝ) := mul_pos hδ0 hΛpos
  have hstep :
      (gibbsExp Λ β J h plusBC (magnetization Λ) -
          gibbsExp Λ β J h minusBC (magnetization Λ)) / (Λ.card : ℝ) ≤
      ((2 + 1 / (β * h) ^ 2) * (Λ.card : ℝ) * δ ^ 2 +
          4 * (β * J) * (boundaryCard Λ : ℝ)) / (δ * (Λ.card : ℝ)) := by
    rw [div_le_div_iff₀ hΛpos hdiv_pos]
    nlinarith
  refine hstep.trans_eq ?_
  rw [add_div]
  congr 1
  have hδne : δ ≠ 0 := ne_of_gt hδ0
  have hΛne : (Λ.card : ℝ) ≠ 0 := ne_of_gt hΛpos
  field_simp [hδne, hΛne]

private noncomputable def box (L : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(L : ℤ)) (L : ℤ)) ×ˢ (Finset.Icc (-(L : ℤ)) (L : ℤ))

private lemma mem_box_iff (L : ℕ) (v : ℤ × ℤ) :
    v ∈ box L ↔ -(L : ℤ) ≤ v.1 ∧ v.1 ≤ (L : ℤ) ∧ -(L : ℤ) ≤ v.2 ∧ v.2 ≤ (L : ℤ) := by
  simp [box, Finset.mem_product, Finset.mem_Icc, and_assoc]

private lemma card_Icc_symm (L : ℕ) :
    (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
  rw [Int.card_Icc]
  omega

private lemma card_box (L : ℕ) : (box L).card = (2 * L + 1) ^ 2 := by
  unfold box
  rw [Finset.card_product, card_Icc_symm, sq]

private lemma box_nonempty (L : ℕ) : (box L).Nonempty :=
  ⟨(0, 0), by rw [mem_box_iff]; omega⟩

private lemma box_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : box L₁ ⊆ box L₂ := by
  intro v hv
  rw [mem_box_iff] at hv ⊢
  omega

private lemma box_subset_shift_box (L : ℕ) {v : ℤ × ℤ} (hv : v ∈ box L) :
    box L ⊆ (box (2 * L)).map (shiftEmb v) := by
  intro u hu
  rw [mem_box_iff] at hv hu
  refine Finset.mem_map.mpr ⟨(u.1 - v.1, u.2 - v.2), ?_, ?_⟩
  · rw [mem_box_iff]
    omega
  · rcases u with ⟨ux, uy⟩
    simp [shiftEmb_apply]

private lemma boundaryCard_box_le (L : ℕ) : boundaryCard (box L) ≤ 4 * (2 * L + 1) := by
  unfold boundaryCard
  have hpoint : ∀ u ∈ box L,
      ((neighbors u).filter (fun w => w ∉ box L)).card ≤
        (if u.1 = (L : ℤ) then 1 else 0) +
        (if u.1 = -(L : ℤ) then 1 else 0) +
        (if u.2 = (L : ℤ) then 1 else 0) +
        (if u.2 = -(L : ℤ) then 1 else 0) := by
    intro u hu
    rw [mem_box_iff] at hu
    have hsub : (neighbors u).filter (fun w => w ∉ box L) ⊆
        (if u.1 = (L : ℤ) then {(u.1 + 1, u.2)} else ∅) ∪
        (if u.1 = -(L : ℤ) then {(u.1 - 1, u.2)} else ∅) ∪
        (if u.2 = (L : ℤ) then {(u.1, u.2 + 1)} else ∅) ∪
        (if u.2 = -(L : ℤ) then {(u.1, u.2 - 1)} else ∅) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwn, hwb⟩
      rw [mem_box_iff] at hwb
      rw [mem_neighbors_iff] at hwn
      simp only [Finset.mem_union]
      rcases hwn with rfl | rfl | rfl | rfl
      · have h1 : u.1 = (L : ℤ) := by omega
        left; left; left; simp [h1]
      · have h1 : u.1 = -(L : ℤ) := by omega
        left; left; right; simp [h1]
      · have h1 : u.2 = (L : ℤ) := by omega
        left; right; simp [h1]
      · have h1 : u.2 = -(L : ℤ) := by omega
        right; simp [h1]
    have hcard := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le
      (((if u.1 = (L : ℤ) then {(u.1 + 1, u.2)} else ∅) ∪
        (if u.1 = -(L : ℤ) then {(u.1 - 1, u.2)} else ∅)) ∪
        (if u.2 = (L : ℤ) then {(u.1, u.2 + 1)} else ∅))
      (if u.2 = -(L : ℤ) then {(u.1, u.2 - 1)} else ∅)
    have hu2 := Finset.card_union_le
      ((if u.1 = (L : ℤ) then {(u.1 + 1, u.2)} else ∅) ∪
        (if u.1 = -(L : ℤ) then {(u.1 - 1, u.2)} else ∅))
      (if u.2 = (L : ℤ) then {(u.1, u.2 + 1)} else ∅)
    have hu3 := Finset.card_union_le
      (if u.1 = (L : ℤ) then {(u.1 + 1, u.2)} else ∅)
      (if u.1 = -(L : ℤ) then {(u.1 - 1, u.2)} else ∅)
    have hs : ∀ (P : Prop) [Decidable P] (p : ℤ × ℤ),
        (if P then ({p} : Finset (ℤ × ℤ)) else ∅).card = if P then 1 else 0 := by
      intro P _ p; split_ifs <;> simp
    simp only [hs] at hu1 hu2 hu3
    omega
  refine (Finset.sum_le_sum hpoint).trans ?_
  simp only [Finset.sum_add_distrib]
  have hsum_x : ∀ a : ℤ, a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) →
      (∑ u ∈ box L, if u.1 = a then (1 : ℕ) else 0) = 2 * L + 1 := by
    intro a ha
    unfold box
    rw [Finset.sum_product]
    have hinner : ∀ x : ℤ,
        (∑ _y ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), if x = a then (1 : ℕ) else 0) =
          if x = a then 2 * L + 1 else 0 := by
      intro x
      rw [Finset.sum_const, smul_eq_mul, card_Icc_symm]
      split_ifs <;> simp
    simp only [hinner, Finset.sum_ite_eq', if_pos ha]
  have hsum_y : ∀ a : ℤ, a ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) →
      (∑ u ∈ box L, if u.2 = a then (1 : ℕ) else 0) = 2 * L + 1 := by
    intro a ha
    unfold box
    rw [Finset.sum_product_right]
    have hinner : ∀ y : ℤ,
        (∑ _x ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), if y = a then (1 : ℕ) else 0) =
          if y = a then 2 * L + 1 else 0 := by
      intro y
      rw [Finset.sum_const, smul_eq_mul, card_Icc_symm]
      split_ifs <;> simp
    simp only [hinner, Finset.sum_ite_eq', if_pos ha]
  have hLmem : (L : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by rw [Finset.mem_Icc]; omega
  have hnegLmem : -(L : ℤ) ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) := by rw [Finset.mem_Icc]; omega
  rw [hsum_x (L : ℤ) hLmem, hsum_x (-(L : ℤ)) hnegLmem,
      hsum_y (L : ℤ) hLmem, hsum_y (-(L : ℤ)) hnegLmem]
  omega

private lemma origin_gap_tendsto_zero {β J h : ℝ} (hβ : 0 < β) (hJ : 0 ≤ J) (hh : 0 < h) :
    Tendsto (fun R : ℕ =>
      gibbsExp (box R) β J h plusBC (fun s => spin (s (0, 0))) -
        gibbsExp (box R) β J h minusBC (fun s => spin (s (0, 0))))
      atTop (nhds 0) := by
  let Δ : ℕ → ℝ := fun R =>
    gibbsExp (box R) β J h plusBC (fun s => spin (s (0, 0))) -
      gibbsExp (box R) β J h minusBC (fun s => spin (s (0, 0)))
  have hspin_mono : ∀ v : ℤ × ℤ,
      ∀ s t : ℤ × ℤ → Bool, (∀ x, s x ≤ t x) → spin (s v) ≤ spin (t v) :=
    fun v s t hle => spin_le_spin (hle v)
  have hspin_loc : ∀ (Λ : Finset (ℤ × ℤ)) (v : ℤ × ℤ), v ∈ Λ →
      isLocal Λ (fun s => spin (s v)) :=
    fun Λ v hv s t hst => by dsimp; rw [hst v hv]
  have hΔ_nonneg : ∀ R : ℕ, 0 ≤ Δ R := by
    intro R
    have h0 : (0, 0) ∈ box R := by rw [mem_box_iff]; omega
    exact sub_nonneg.mpr (ising_holley_bc (box R) (le_of_lt hβ) hJ h
      minusBC_le_plusBC (hspin_mono (0, 0)) (hspin_loc _ _ h0))
  have hΔ_anti : Antitone Δ := by
    intro R₁ R₂ hle
    have h0 : (0, 0) ∈ box R₁ := by rw [mem_box_iff]; omega
    have h1 := gibbsExp_plus_antitone (box_mono hle) (le_of_lt hβ) hJ h
      (hspin_mono (0, 0)) (hspin_loc _ _ h0)
    have h2 := gibbsExp_minus_monotone (box_mono hle) (le_of_lt hβ) hJ h
      (hspin_mono (0, 0)) (hspin_loc _ _ h0)
    dsimp [Δ]
    linarith
  have hΔ_bound : ∀ (L : ℕ) (δ : ℝ), 0 < δ → δ ≤ β * h →
      Δ (2 * L) ≤ (2 + 1 / (β * h) ^ 2) * δ + (16 * (β * J)) / (δ * (2 * (L : ℝ) + 1)) := by
    intro L δ hδ0 hδH
    have hpt : ∀ v ∈ box L,
        Δ (2 * L) ≤ gibbsExp (box L) β J h plusBC (fun s => spin (s v)) -
          gibbsExp (box L) β J h minusBC (fun s => spin (s v)) := by
      intro v hv
      have hsub : box L ⊆ (box (2 * L)).map (shiftEmb v) := box_subset_shift_box L hv
      have h1 := gibbsExp_plus_antitone hsub (le_of_lt hβ) hJ h
        (hspin_mono v) (hspin_loc _ _ hv)
      have h2 := gibbsExp_minus_monotone hsub (le_of_lt hβ) hJ h
        (hspin_mono v) (hspin_loc _ _ hv)
      have hsh_p : gibbsExp ((box (2 * L)).map (shiftEmb v)) β J h plusBC (fun s => spin (s v)) =
          gibbsExp (box (2 * L)) β J h plusBC (fun s => spin (s (0, 0))) := by
        have h1 := gibbsExp_shift_spin (box (2 * L)) v β J h true (0, 0)
        rw [shiftEmb_zero] at h1
        exact h1
      have hsh_m : gibbsExp ((box (2 * L)).map (shiftEmb v)) β J h minusBC (fun s => spin (s v)) =
          gibbsExp (box (2 * L)) β J h minusBC (fun s => spin (s (0, 0))) := by
        have h1 := gibbsExp_shift_spin (box (2 * L)) v β J h false (0, 0)
        rw [shiftEmb_zero] at h1
        exact h1
      dsimp [Δ]
      linarith
    have hcard_pos : (0 : ℝ) < ((box L).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (box_nonempty L)
    have havg : Δ (2 * L) ≤
        (∑ v ∈ box L, (gibbsExp (box L) β J h plusBC (fun s => spin (s v)) -
          gibbsExp (box L) β J h minusBC (fun s => spin (s v)))) / ((box L).card : ℝ) := by
      rw [le_div_iff₀ hcard_pos]
      calc Δ (2 * L) * ((box L).card : ℝ)
          = ∑ _v ∈ box L, Δ (2 * L) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hpt
    refine havg.trans ((avg_mag_gap_bound (box L) (box_nonempty L) hβ hJ hh hδ0 hδH).trans ?_)
    refine add_le_add le_rfl ?_
    have hbd : (boundaryCard (box L) : ℝ) ≤ 4 * (2 * (L : ℝ) + 1) := by
      exact_mod_cast boundaryCard_box_le L
    have hcb : ((box L).card : ℝ) = (2 * (L : ℝ) + 1) ^ 2 := by
      exact_mod_cast card_box L
    rw [hcb]
    have h2L : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
    have hnum_le : 4 * (β * J) * (boundaryCard (box L) : ℝ) ≤
        4 * (β * J) * (4 * (2 * (L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    calc 4 * (β * J) * (boundaryCard (box L) : ℝ) / (δ * (2 * (L : ℝ) + 1) ^ 2)
        ≤ 4 * (β * J) * (4 * (2 * (L : ℝ) + 1)) / (δ * (2 * (L : ℝ) + 1) ^ 2) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = 16 * (β * J) / (δ * (2 * (L : ℝ) + 1)) := by
          have h2Lne : (2 * (L : ℝ) + 1) ≠ 0 := ne_of_gt h2L
          have hδne : δ ≠ 0 := ne_of_gt hδ0
          field_simp [h2Lne, hδne]
          ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let A : ℝ := 2 + 1 / (β * h) ^ 2
  have hApos : 0 < A := by positivity
  let δ : ℝ := min (β * h) (ε / (2 * A))
  have hδ0 : 0 < δ := lt_min (mul_pos hβ hh) (div_pos hε (by positivity))
  have hδH : δ ≤ β * h := min_le_left _ _
  have hAδ : A * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * A) := min_le_right _ _
    calc A * δ ≤ A * (ε / (2 * A)) := mul_le_mul_of_nonneg_left hle (le_of_lt hApos)
      _ = ε / 2 := by field_simp [ne_of_gt hApos]
  obtain ⟨L, hL⟩ := exists_nat_gt (16 * (β * J) / (δ * (ε / 2)))
  refine ⟨2 * L, fun R hR => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ_nonneg R)]
  have h1 : Δ R ≤ Δ (2 * L) := hΔ_anti hR
  have h2 := hΔ_bound L δ hδ0 hδH
  have h3 : 16 * (β * J) / (δ * (2 * (L : ℝ) + 1)) < ε / 2 := by
    have hpos1 : 0 < δ * (2 * (L : ℝ) + 1) := by positivity
    rw [div_lt_iff₀ hpos1]
    have hL' : 16 * (β * J) / (δ * (ε / 2)) < 2 * (L : ℝ) + 1 := by linarith
    have hpos2 : 0 < δ * (ε / 2) := by positivity
    have hmul := (div_lt_iff₀ hpos2).mp hL'
    nlinarith
  linarith

/-! ## Section 8: Local observables, Mobius expansion, and all parameter regimes -/

private def allPlusInd (S : Finset (ℤ × ℤ)) (s : ℤ × ℤ → Bool) : ℝ :=
  if ∀ v ∈ S, s v = true then 1 else 0

private lemma allPlusInd_mono (S : Finset (ℤ × ℤ)) :
    ∀ s t : ℤ × ℤ → Bool, (∀ v, s v ≤ t v) → allPlusInd S s ≤ allPlusInd S t := by
  intro s t hle
  unfold allPlusInd
  by_cases hs : ∀ v ∈ S, s v = true
  · have ht : ∀ v ∈ S, t v = true := fun v hv => by
      have h1 := hle v
      rw [hs v hv] at h1
      cases ht' : t v
      · exact absurd (ht' ▸ h1) (by decide)
      · rfl
    rw [if_pos hs, if_pos ht]
  · rw [if_neg hs]
    split_ifs <;> norm_num

private lemma allPlusInd_local (S : Finset (ℤ × ℤ)) : isLocal S (allPlusInd S) := by
  intro s t hst
  unfold allPlusInd
  congr 1
  exact propext ⟨fun h v hv => (hst v hv).symm.trans (h v hv),
    fun h v hv => (hst v hv).trans (h v hv)⟩

private lemma allPlusInd_local_superset {S Λ : Finset (ℤ × ℤ)} (hsub : S ⊆ Λ) :
    isLocal Λ (allPlusInd S) :=
  fun s t hst => allPlusInd_local S s t (fun v hv => hst v (hsub hv))

private lemma sum_ind_sub_allPlusInd_mono (S : Finset (ℤ × ℤ)) :
    ∀ s t : ℤ × ℤ → Bool, (∀ v, s v ≤ t v) →
      (∑ v ∈ S, (if s v = true then (1 : ℝ) else 0)) - allPlusInd S s ≤
        (∑ v ∈ S, (if t v = true then (1 : ℝ) else 0)) - allPlusInd S t := by
  intro s t hle
  have hdiff_nonneg : ∀ v ∈ S,
      (0 : ℝ) ≤ (if t v = true then 1 else 0) - (if s v = true then 1 else 0) := by
    intro v _
    have h1 := hle v
    cases hs : s v <;> cases ht : t v
    · norm_num
    · norm_num
    · exact absurd (hs ▸ ht ▸ h1) (by decide)
    · norm_num
  have hsum_diff :
      (∑ v ∈ S, (if t v = true then (1 : ℝ) else 0)) -
        (∑ v ∈ S, (if s v = true then (1 : ℝ) else 0)) =
      ∑ v ∈ S, ((if t v = true then (1 : ℝ) else 0) - (if s v = true then 1 else 0)) := by
    rw [Finset.sum_sub_distrib]
  by_cases hs : ∀ v ∈ S, s v = true
  · have ht : ∀ v ∈ S, t v = true := fun v hv => by
      have h1 := hle v
      rw [hs v hv] at h1
      cases ht' : t v
      · exact absurd (ht' ▸ h1) (by decide)
      · rfl
    simp only [allPlusInd, if_pos hs, if_pos ht]
    have : 0 ≤ ∑ v ∈ S, ((if t v = true then (1 : ℝ) else 0) - (if s v = true then 1 else 0)) :=
      Finset.sum_nonneg hdiff_nonneg
    linarith
  · by_cases ht : ∀ v ∈ S, t v = true
    · push Not at hs
      rcases hs with ⟨v₀, hv₀, hsv₀⟩
      have htv₀ : t v₀ = true := ht v₀ hv₀
      have hge1 : (1 : ℝ) ≤ ∑ v ∈ S,
          ((if t v = true then (1 : ℝ) else 0) - (if s v = true then 1 else 0)) := by
        have hsing := Finset.single_le_sum hdiff_nonneg hv₀
        simp only [htv₀, if_true] at hsing
        rw [if_neg hsv₀] at hsing
        linarith
      have hs' : ¬ (∀ v ∈ S, s v = true) := fun h => hsv₀ (h v₀ hv₀)
      simp only [allPlusInd, if_neg hs', if_pos ht]
      linarith
    · simp only [allPlusInd, if_neg hs, if_neg ht]
      have : 0 ≤ ∑ v ∈ S, ((if t v = true then (1 : ℝ) else 0) - (if s v = true then 1 else 0)) :=
        Finset.sum_nonneg hdiff_nonneg
      linarith

private lemma allPlusInd_gap_le_sum_spin {S Λ : Finset (ℤ × ℤ)} (hsub : S ⊆ Λ)
    {β J : ℝ} (hβ : 0 ≤ β) (hJ : 0 ≤ J) (h : ℝ) :
    gibbsExp Λ β J h plusBC (allPlusInd S) - gibbsExp Λ β J h minusBC (allPlusInd S) ≤
      (∑ v ∈ S, (gibbsExp Λ β J h plusBC (fun s => spin (s v)) -
          gibbsExp Λ β J h minusBC (fun s => spin (s v)))) / 2 := by
  let g : (ℤ × ℤ → Bool) → ℝ := fun s =>
    (∑ v ∈ S, (if s v = true then (1 : ℝ) else 0)) - allPlusInd S s
  have hg_loc : isLocal Λ g := by
    intro s t hst
    dsimp [g]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [hst v (hsub hv)]
    · exact allPlusInd_local_superset hsub s t hst
  have hle := ising_holley_bc Λ hβ hJ h minusBC_le_plusBC
    (sum_ind_sub_allPlusInd_mono S) hg_loc
  have hrew : ∀ η : ℤ × ℤ → Bool,
      gibbsExp Λ β J h η g =
        (∑ v ∈ S, (gibbsExp Λ β J h η (fun s => spin (s v)) + 1) / 2) -
          gibbsExp Λ β J h η (allPlusInd S) := by
    intro η
    dsimp [g]
    rw [gibbsExp_sub, gibbsExp_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    have hpt : (fun s : ℤ × ℤ → Bool => if s v = true then (1 : ℝ) else 0) =
        fun s => (1 / 2 : ℝ) * (spin (s v) + 1) := by
      funext s; cases s v <;> norm_num [spin]
    rw [hpt, gibbsExp_const_mul, gibbsExp_add, gibbsExp_const]
    ring
  rw [hrew minusBC, hrew plusBC] at hle
  have hsum_eq :
      (∑ v ∈ S, (gibbsExp Λ β J h plusBC (fun s => spin (s v)) + 1) / 2) -
        (∑ v ∈ S, (gibbsExp Λ β J h minusBC (fun s => spin (s v)) + 1) / 2) =
      (∑ v ∈ S, (gibbsExp Λ β J h plusBC (fun s => spin (s v)) -
          gibbsExp Λ β J h minusBC (fun s => spin (s v)))) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  linarith

private lemma allPlusInd_common_limit {β J h : ℝ} (hβ : 0 < β) (hJ : 0 ≤ J) (hh : 0 < h)
    (S : Finset (ℤ × ℤ)) :
    ∃ I : ℝ,
      Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ β J h plusBC (allPlusInd S)) atTop (nhds I) ∧
      Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ β J h minusBC (allPlusInd S)) atTop (nhds I) := by
  let P : Set ℝ := {x | ∃ Λ : Finset (ℤ × ℤ), S ⊆ Λ ∧ x = gibbsExp Λ β J h plusBC (allPlusInd S)}
  have hPne : P.Nonempty := ⟨gibbsExp S β J h plusBC (allPlusInd S), S, Finset.Subset.refl S, rfl⟩
  have hPbd : BddBelow P := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Λ, _, rfl⟩
    have h0 : gibbsExp Λ β J h plusBC (fun _ => 0) ≤ gibbsExp Λ β J h plusBC (allPlusInd S) :=
      gibbsExp_le_of_le _ _ _ _ _ (fun s => by unfold allPlusInd; split_ifs <;> norm_num)
    simpa [gibbsExp_const] using h0
  let I : ℝ := sInf P
  have hI_le_plus : ∀ Λ : Finset (ℤ × ℤ), S ⊆ Λ →
      I ≤ gibbsExp Λ β J h plusBC (allPlusInd S) :=
    fun Λ hsub => csInf_le hPbd ⟨Λ, hsub, rfl⟩
  have hminus_le_I : ∀ Λ : Finset (ℤ × ℤ), S ⊆ Λ →
      gibbsExp Λ β J h minusBC (allPlusInd S) ≤ I := by
    intro Λ hsub
    apply le_csInf hPne
    rintro _ ⟨Λ', hsub', rfl⟩
    let U : Finset (ℤ × ℤ) := Λ ∪ Λ'
    have h1 : gibbsExp Λ β J h minusBC (allPlusInd S) ≤
        gibbsExp U β J h minusBC (allPlusInd S) :=
      gibbsExp_minus_monotone Finset.subset_union_left (le_of_lt hβ) hJ h
        (allPlusInd_mono S) (allPlusInd_local_superset hsub)
    have h2 : gibbsExp U β J h minusBC (allPlusInd S) ≤
        gibbsExp U β J h plusBC (allPlusInd S) :=
      ising_holley_bc U (le_of_lt hβ) hJ h minusBC_le_plusBC
        (allPlusInd_mono S) (allPlusInd_local_superset (hsub.trans Finset.subset_union_left))
    have h3 : gibbsExp U β J h plusBC (allPlusInd S) ≤
        gibbsExp Λ' β J h plusBC (allPlusInd S) :=
      gibbsExp_plus_antitone Finset.subset_union_right (le_of_lt hβ) hJ h
        (allPlusInd_mono S) (allPlusInd_local_superset hsub')
    linarith
  have hgap_tendsto : ∀ ε > 0, ∃ Λ₀ : Finset (ℤ × ℤ), S ⊆ Λ₀ ∧
      ∀ Λ : Finset (ℤ × ℤ), Λ₀ ⊆ Λ →
        gibbsExp Λ β J h plusBC (allPlusInd S) - gibbsExp Λ β J h minusBC (allPlusInd S) < ε := by
    intro ε hε
    have h0 := Metric.tendsto_atTop.mp (origin_gap_tendsto_zero hβ hJ hh)
      (ε / ((S.card : ℝ) + 1)) (div_pos hε (by positivity))
    rcases h0 with ⟨R, hR⟩
    have hΔR : gibbsExp (box R) β J h plusBC (fun s => spin (s (0, 0))) -
        gibbsExp (box R) β J h minusBC (fun s => spin (s (0, 0))) <
        ε / ((S.card : ℝ) + 1) := by
      have h1 := hR R le_rfl
      rw [Real.dist_eq, sub_zero] at h1
      exact (le_abs_self _).trans_lt h1
    let Λ₀ : Finset (ℤ × ℤ) := S ∪ S.biUnion (fun v => (box R).map (shiftEmb v))
    refine ⟨Λ₀, Finset.subset_union_left, fun Λ hΛ => ?_⟩
    have hSΛ : S ⊆ Λ := Finset.subset_union_left.trans hΛ
    have hgap := allPlusInd_gap_le_sum_spin hSΛ (le_of_lt hβ) hJ h
    have hspin_le : ∀ v ∈ S,
        gibbsExp Λ β J h plusBC (fun s => spin (s v)) -
          gibbsExp Λ β J h minusBC (fun s => spin (s v)) ≤
        gibbsExp (box R) β J h plusBC (fun s => spin (s (0, 0))) -
          gibbsExp (box R) β J h minusBC (fun s => spin (s (0, 0))) := by
      intro v hv
      have hv_box : (box R).map (shiftEmb v) ⊆ Λ :=
        ((Finset.subset_biUnion_of_mem _ hv).trans Finset.subset_union_right).trans hΛ
      have hv_in : v ∈ (box R).map (shiftEmb v) :=
        Finset.mem_map.mpr ⟨(0, 0), by rw [mem_box_iff]; omega, shiftEmb_zero v⟩
      have hspin_mono : ∀ s t : ℤ × ℤ → Bool, (∀ x, s x ≤ t x) → spin (s v) ≤ spin (t v) :=
        fun s t hle => spin_le_spin (hle v)
      have hspin_loc : isLocal ((box R).map (shiftEmb v)) (fun s => spin (s v)) :=
        fun s t hst => by dsimp; rw [hst v hv_in]
      have h1 := gibbsExp_plus_antitone hv_box (le_of_lt hβ) hJ h hspin_mono hspin_loc
      have h2 := gibbsExp_minus_monotone hv_box (le_of_lt hβ) hJ h hspin_mono hspin_loc
      have hsh_p : gibbsExp ((box R).map (shiftEmb v)) β J h plusBC (fun s => spin (s v)) =
          gibbsExp (box R) β J h plusBC (fun s => spin (s (0, 0))) := by
        have h1 := gibbsExp_shift_spin (box R) v β J h true (0, 0)
        rw [shiftEmb_zero] at h1
        exact h1
      have hsh_m : gibbsExp ((box R).map (shiftEmb v)) β J h minusBC (fun s => spin (s v)) =
          gibbsExp (box R) β J h minusBC (fun s => spin (s (0, 0))) := by
        have h1 := gibbsExp_shift_spin (box R) v β J h false (0, 0)
        rw [shiftEmb_zero] at h1
        exact h1
      linarith
    have hsum_le :
        (∑ v ∈ S, (gibbsExp Λ β J h plusBC (fun s => spin (s v)) -
            gibbsExp Λ β J h minusBC (fun s => spin (s v)))) ≤
        (S.card : ℝ) * (gibbsExp (box R) β J h plusBC (fun s => spin (s (0, 0))) -
            gibbsExp (box R) β J h minusBC (fun s => spin (s (0, 0)))) := by
      calc _ ≤ ∑ _v ∈ S, (gibbsExp (box R) β J h plusBC (fun s => spin (s (0, 0))) -
              gibbsExp (box R) β J h minusBC (fun s => spin (s (0, 0)))) :=
            Finset.sum_le_sum hspin_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt1 : (S.card : ℝ) * (ε / ((S.card : ℝ) + 1)) < ε := by
      have hpos : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    have hmul_le : (S.card : ℝ) * (gibbsExp (box R) β J h plusBC (fun s => spin (s (0, 0))) -
        gibbsExp (box R) β J h minusBC (fun s => spin (s (0, 0)))) ≤
        (S.card : ℝ) * (ε / ((S.card : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hΔR) hS0
    linarith
  refine ⟨I, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hgap_tendsto ε hε with ⟨Λ₀, hS0, hΛ₀⟩
    refine ⟨Λ₀, fun Λ hΛ => ?_⟩
    have hSΛ : S ⊆ Λ := hS0.trans hΛ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hI_le_plus Λ hSΛ))]
    have hm := hminus_le_I Λ hSΛ
    have hg := hΛ₀ Λ hΛ
    linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hgap_tendsto ε hε with ⟨Λ₀, hS0, hΛ₀⟩
    refine ⟨Λ₀, fun Λ hΛ => ?_⟩
    have hSΛ : S ⊆ Λ := hS0.trans hΛ
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hminus_le_I Λ hSΛ))]
    have hp := hI_le_plus Λ hSΛ
    have hg := hΛ₀ Λ hΛ
    linarith

private def cylInd (A : Finset (ℤ × ℤ)) (ω : A → Bool) (s : ℤ × ℤ → Bool) : ℝ :=
  if ∀ v : A, s v.1 = ω v then 1 else 0

private lemma cylInd_eq_mobius (A : Finset (ℤ × ℤ)) (ω : A → Bool) (s : ℤ × ℤ → Bool) :
    let P := A.filter (fun v => if hv : v ∈ A then ω ⟨v, hv⟩ = true else False)
    let N := A.filter (fun v => if hv : v ∈ A then ω ⟨v, hv⟩ = false else False)
    cylInd A ω s = ∑ T ∈ N.powerset, (-1 : ℝ) ^ T.card * allPlusInd (P ∪ T) s := by
  intro P N
  by_cases hP : ∀ v ∈ P, s v = true
  · let M := N.filter (fun w => s w = true)
    have hsum : (∑ T ∈ N.powerset, (-1 : ℝ) ^ T.card * allPlusInd (P ∪ T) s) =
        ∑ T ∈ M.powerset, (-1 : ℝ) ^ T.card := by
      have hsub : M.powerset ⊆ N.powerset := Finset.powerset_mono.mpr (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hTsub : T ⊆ M := Finset.mem_powerset.mp hT
        have hall : ∀ v ∈ P ∪ T, s v = true := by
          intro v hv
          rcases Finset.mem_union.mp hv with hvP | hvT
          · exact hP v hvP
          · exact (Finset.mem_filter.mp (hTsub hvT)).2
        unfold allPlusInd
        rw [if_pos hall, mul_one]
      · intro T hTN hTM
        have hTsub : T ⊆ N := Finset.mem_powerset.mp hTN
        have hnot : ¬ (∀ v ∈ P ∪ T, s v = true) := by
          intro hall
          apply hTM
          rw [Finset.mem_powerset]
          intro w hw
          exact Finset.mem_filter.mpr ⟨hTsub hw, hall w (Finset.mem_union_right _ hw)⟩
        unfold allPlusInd
        rw [if_neg hnot, mul_zero]
    rw [hsum]
    have hbinom : (∑ T ∈ M.powerset, (-1 : ℝ) ^ T.card) = if M = ∅ then 1 else 0 := by
      by_cases hM : M = ∅
      · simp [hM]
      · rw [if_neg hM]
        rcases Finset.nonempty_iff_ne_empty.mpr hM with ⟨a, ha⟩
        have hsplit : M = insert a (M.erase a) := (Finset.insert_erase ha).symm
        have hnotmem : a ∉ M.erase a := Finset.notMem_erase a M
        rw [hsplit, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun T hT => ?_
            have haT : a ∉ T := fun h => hnotmem (Finset.mem_powerset.mp hT h)
            rw [Finset.card_insert_of_notMem haT, pow_succ]
            ring
          · intro T₁ hT₁ T₂ hT₂ heq
            have ha1 : a ∉ T₁ := fun h => hnotmem (Finset.mem_powerset.mp hT₁ h)
            have ha2 : a ∉ T₂ := fun h => hnotmem (Finset.mem_powerset.mp hT₂ h)
            have := congrArg (fun S => S.erase a) heq
            simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
          exact hnotmem (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [hbinom]
    unfold cylInd
    have heqv : (∀ v : A, s v.1 = ω v) ↔ M = ∅ := by
      constructor
      · intro hall
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwN, hsw⟩
        rcases Finset.mem_filter.mp hwN with ⟨hwA, hwF⟩
        simp only [dif_pos hwA] at hwF
        have := hall ⟨w, hwA⟩
        rw [hsw, hwF] at this
        exact Bool.noConfusion this
      · intro hMe ⟨v, hv⟩
        cases hω : ω ⟨v, hv⟩
        · by_contra hne
          have hsv : s v = true := by cases hs : s v <;> simp_all
          have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hv, by simp [hv, hω]⟩
          have hvM : v ∈ M := Finset.mem_filter.mpr ⟨hvN, hsv⟩
          rw [hMe] at hvM
          exact Finset.notMem_empty v hvM
        · exact hP v (Finset.mem_filter.mpr ⟨hv, by simp [hv, hω]⟩)
    by_cases hM : M = ∅
    · rw [if_pos hM, if_pos (heqv.mpr hM)]
    · rw [if_neg hM, if_neg (fun h => hM (heqv.mp h))]
  · have hcyl : cylInd A ω s = 0 := by
      unfold cylInd
      rw [if_neg]
      intro hall
      apply hP
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvA, hvT⟩
      simp only [dif_pos hvA] at hvT
      exact (hall ⟨v, hvA⟩).trans hvT
    rw [hcyl]
    symm
    refine Finset.sum_eq_zero fun T _ => ?_
    have hnot : ¬ (∀ v ∈ P ∪ T, s v = true) := fun hall =>
      hP (fun v hv => hall v (Finset.mem_union_left _ hv))
    unfold allPlusInd
    rw [if_neg hnot, mul_zero]

private lemma local_eq_sum_cylInd {A : Finset (ℤ × ℤ)} {f : (ℤ × ℤ → Bool) → ℝ}
    (hloc : isLocal A f) (s : ℤ × ℤ → Bool) :
    f s = ∑ ω : A → Bool, f (extend A minusBC ω) * cylInd A ω s := by
  let ω₀ : A → Bool := fun v => s v.1
  rw [Finset.sum_eq_single ω₀]
  · have hc : cylInd A ω₀ s = 1 := if_pos (fun _ => rfl)
    rw [hc, mul_one]
    exact hloc s (extend A minusBC ω₀) (fun v hv => by simp [extend, hv, ω₀])
  · intro ω _ hne
    have hc : cylInd A ω s = 0 := by
      unfold cylInd
      rw [if_neg]
      intro hall
      exact hne (funext fun v => (hall v).symm)
    rw [hc, mul_zero]
  · intro h; exact absurd (Finset.mem_univ ω₀) h

private lemma main_pos {β J h : ℝ} (hβ : 0 < β) (hJ : 0 ≤ J) (hh : 0 < h)
    (A : Finset (ℤ × ℤ)) (f : (ℤ × ℤ → Bool) → ℝ) (hloc : isLocal A f) :
    ∃ I : ℝ,
      Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ β J h plusBC f) atTop (nhds I) ∧
      Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ β J h minusBC f) atTop (nhds I) := by
  have hcyl : ∀ ω : A → Bool, ∃ I : ℝ,
      Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ β J h plusBC (cylInd A ω)) atTop (nhds I) ∧
      Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ β J h minusBC (cylInd A ω)) atTop (nhds I) := by
    intro ω
    let P := A.filter (fun v => if hv : v ∈ A then ω ⟨v, hv⟩ = true else False)
    let N := A.filter (fun v => if hv : v ∈ A then ω ⟨v, hv⟩ = false else False)
    have hfun : cylInd A ω = fun s => ∑ T ∈ N.powerset, (-1 : ℝ) ^ T.card * allPlusInd (P ∪ T) s :=
      funext (cylInd_eq_mobius A ω)
    choose I hIp hIm using fun T : Finset (ℤ × ℤ) => allPlusInd_common_limit hβ hJ hh (P ∪ T)
    refine ⟨∑ T ∈ N.powerset, (-1 : ℝ) ^ T.card * I T, ?_, ?_⟩
    · have heq : (fun Λ => gibbsExp Λ β J h plusBC (cylInd A ω)) =
          fun Λ => ∑ T ∈ N.powerset, (-1 : ℝ) ^ T.card *
            gibbsExp Λ β J h plusBC (allPlusInd (P ∪ T)) := by
        funext Λ
        rw [hfun, gibbsExp_sum]
        refine Finset.sum_congr rfl fun T _ => gibbsExp_const_mul _ _ _ _ _ _ _
      rw [heq]
      exact tendsto_finsetSum _ fun T _ => (hIp T).const_mul _
    · have heq : (fun Λ => gibbsExp Λ β J h minusBC (cylInd A ω)) =
          fun Λ => ∑ T ∈ N.powerset, (-1 : ℝ) ^ T.card *
            gibbsExp Λ β J h minusBC (allPlusInd (P ∪ T)) := by
        funext Λ
        rw [hfun, gibbsExp_sum]
        refine Finset.sum_congr rfl fun T _ => gibbsExp_const_mul _ _ _ _ _ _ _
      rw [heq]
      exact tendsto_finsetSum _ fun T _ => (hIm T).const_mul _
  choose Iω hIωp hIωm using hcyl
  have hf_eq : f = fun s => ∑ ω : A → Bool, f (extend A minusBC ω) * cylInd A ω s :=
    funext (local_eq_sum_cylInd hloc)
  refine ⟨∑ ω : A → Bool, f (extend A minusBC ω) * Iω ω, ?_, ?_⟩
  · have heq : (fun Λ => gibbsExp Λ β J h plusBC f) =
        fun Λ => ∑ ω : A → Bool, f (extend A minusBC ω) *
          gibbsExp Λ β J h plusBC (cylInd A ω) := by
      funext Λ
      conv_lhs => rw [hf_eq]
      rw [gibbsExp_sum]
      refine Finset.sum_congr rfl fun ω _ => gibbsExp_const_mul _ _ _ _ _ _ _
    rw [heq]
    exact tendsto_finsetSum _ fun ω _ => (hIωp ω).const_mul _
  · have heq : (fun Λ => gibbsExp Λ β J h minusBC f) =
        fun Λ => ∑ ω : A → Bool, f (extend A minusBC ω) *
          gibbsExp Λ β J h minusBC (cylInd A ω) := by
      funext Λ
      conv_lhs => rw [hf_eq]
      rw [gibbsExp_sum]
      refine Finset.sum_congr rfl fun ω _ => gibbsExp_const_mul _ _ _ _ _ _ _
    rw [heq]
    exact tendsto_finsetSum _ fun ω _ => (hIωm ω).const_mul _

private lemma gibbsExp_spin_flip (Λ : Finset (ℤ × ℤ)) (β J h : ℝ)
    (η : ℤ × ℤ → Bool) (f : (ℤ × ℤ → Bool) → ℝ) :
    gibbsExp Λ β J h η f =
      gibbsExp Λ β J (-h) (fun v => !(η v)) (fun s => f (fun v => !(s v))) := by
  let flipE : (Λ → Bool) ≃ (Λ → Bool) :=
    { toFun := fun σ v => !(σ v)
      invFun := fun σ v => !(σ v)
      left_inv := fun σ => funext fun v => Bool.not_not _
      right_inv := fun σ => funext fun v => Bool.not_not _ }
  have hext : ∀ σ : Λ → Bool,
      extend Λ η (flipE σ) = fun v => !(extend Λ (fun v => !(η v)) σ v) := by
    intro σ; funext v
    by_cases hv : v ∈ Λ <;> simp [extend, flipE, hv]
  have hwt : ∀ σ : Λ → Bool,
      boltzmannWeight Λ β J h η (flipE σ) =
        boltzmannWeight Λ β J (-h) (fun v => !(η v)) σ := by
    intro σ
    unfold boltzmannWeight hamiltonian
    rw [hext σ]
    congr 2
    have hi : interiorEnergy Λ (fun v => !(extend Λ (fun v => !(η v)) σ v)) =
        interiorEnergy Λ (extend Λ (fun v => !(η v)) σ) := by
      unfold interiorEnergy
      congr 1
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [spin_not, spin_not]; ring
    have hb : boundaryEnergy Λ (fun v => !(extend Λ (fun v => !(η v)) σ v)) =
        boundaryEnergy Λ (extend Λ (fun v => !(η v)) σ) := by
      unfold boundaryEnergy
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      rw [spin_not, spin_not]; ring
    have hm : magnetization Λ (fun v => !(extend Λ (fun v => !(η v)) σ v)) =
        -magnetization Λ (extend Λ (fun v => !(η v)) σ) := by
      unfold magnetization
      simp_rw [spin_not, Finset.sum_neg_distrib]
    rw [hi, hb, hm]
    ring
  unfold gibbsExp partitionFunction
  rw [← flipE.sum_comp (fun σ => boltzmannWeight Λ β J h η σ * f (extend Λ η σ)),
      ← flipE.sum_comp (boltzmannWeight Λ β J h η)]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hwt, hext]
  · refine Finset.sum_congr rfl fun σ _ => hwt σ

private lemma main_beta_zero (J h : ℝ)
    (A : Finset (ℤ × ℤ)) (f : (ℤ × ℤ → Bool) → ℝ) (hloc : isLocal A f) :
    ∃ I : ℝ,
      Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ 0 J h plusBC f) atTop (nhds I) ∧
      Tendsto (fun Λ : Finset (ℤ × ℤ) => gibbsExp Λ 0 J h minusBC f) atTop (nhds I) := by
  let I : ℝ := gibbsExp A 0 J h plusBC f
  have hev : ∀ η : ℤ × ℤ → Bool, ∀ Λ : Finset (ℤ × ℤ), A ⊆ Λ →
      gibbsExp Λ 0 J h η f = I := by
    intro η Λ hsub
    dsimp [I]
    unfold gibbsExp partitionFunction boltzmannWeight
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [← (splitConfigEquiv hsub).sum_comp, Fintype.sum_prod_type_right]
    have hinner : ∀ (σ₂ : (Λ \ A : Finset (ℤ × ℤ)) → Bool) (σ₁ : A → Bool),
        f (extend Λ η (splitConfigEquiv hsub (σ₁, σ₂))) = f (extend A plusBC σ₁) := by
      intro σ₂ σ₁
      apply hloc
      intro v hv
      rw [extend_splitConfigEquiv hsub]
      simp [extend, hv]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Λ → Bool) : ℝ) =
        (Fintype.card ((Λ \ A : Finset (ℤ × ℤ)) → Bool) : ℝ) * (Fintype.card (A → Bool) : ℝ) := by
      have he := Fintype.card_congr (splitConfigEquiv hsub)
      rw [Fintype.card_prod] at he
      rw [← he, Nat.cast_mul, mul_comm]
    rw [hcard]
    have hne : (Fintype.card ((Λ \ A : Finset (ℤ × ℤ)) → Bool) : ℝ) ≠ 0 := by
      have hpos : 0 < Fintype.card ((Λ \ A : Finset (ℤ × ℤ)) → Bool) :=
        Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
      exact_mod_cast ne_of_gt hpos
    exact mul_div_mul_left _ _ hne
  refine ⟨I, ?_, ?_⟩
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨A, fun Λ hΛ => (hev plusBC Λ hΛ).symm⟩)
  · exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨A, fun Λ hΛ => (hev minusBC Λ hΛ).symm⟩)

end OMA.P_mo_152448

theorem OMA.solution : type_of% @OMA.S_mo_152448.main := by
  intro β J h hβ hJ hh A f hloc
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · exact OMA.P_mo_152448.main_beta_zero J h A f hloc
  · rcases lt_or_gt_of_ne hh with hneg | hpos
    · have hf_flip : OMA.S_mo_152448.isLocal A (fun s => f (fun v => !(s v))) :=
        fun s t hst => hloc _ _ (fun v hv => by rw [hst v hv])
      rcases OMA.P_mo_152448.main_pos hβpos hJ (neg_pos.mpr hneg) A
          (fun s => f (fun v => !(s v))) hf_flip with ⟨I, hp, hm⟩
      refine ⟨I, ?_, ?_⟩
      · have heq : (fun Λ => OMA.S_mo_152448.gibbsExp Λ β J h OMA.S_mo_152448.plusBC f) =
            fun Λ => OMA.S_mo_152448.gibbsExp Λ β J (-h) OMA.S_mo_152448.minusBC
              (fun s => f (fun v => !(s v))) := by
          funext Λ
          exact OMA.P_mo_152448.gibbsExp_spin_flip Λ β J h OMA.S_mo_152448.plusBC f
        rwa [heq]
      · have heq : (fun Λ => OMA.S_mo_152448.gibbsExp Λ β J h OMA.S_mo_152448.minusBC f) =
            fun Λ => OMA.S_mo_152448.gibbsExp Λ β J (-h) OMA.S_mo_152448.plusBC
              (fun s => f (fun v => !(s v))) := by
          funext Λ
          exact OMA.P_mo_152448.gibbsExp_spin_flip Λ β J h OMA.S_mo_152448.minusBC f
        rwa [heq]
    · exact OMA.P_mo_152448.main_pos hβpos hJ hpos A f hloc
