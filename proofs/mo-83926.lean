import OMAStatements.S_mo_83926

/-!
# Disproof of MathOverflow 83926

We disprove `OMA.S_mo_83926.main` by exhibiting an explicit counterexample where g is a
finite-dimensional simple (in fact simply-laced, type D_6) complex Lie algebra, namely
g = so(12, C), and O is a special nilpotent orbit of Jordan type [3, 3, 2, 2, 1, 1] (dim O = 40).

On the fixed-residue slice S_n = { n / t + x | x in g[[t]] }, the coefficients C_6 (bidegree (6,-4)),
C_8 (bidegree (8,-5)), and C_10 (bidegree (10,-6)) of det(lambda I - y(t)) lie in R_- and restrict to
  C_6 |_{S_n} = a^2,   C_8 |_{S_n} = 2 a b,   C_10 |_{S_n} = b^2,
where a = x_{0,3} is a single linear coordinate variable and
b = x_{0,3} x_{6,9} - x_{0,6} x_{3,9} + x_{0,9} x_{3,6} is a 4x4 Pfaffian.
Hence C_8^2 = 4 C_6 C_10 in R_-.

Moreover, the connected adjoint group Int(so(12, C)) contains an explicit element g fixing n
(constructed as ((exp E)(exp (-F))(exp E))^2 for two 2-step nilpotent elements E, F in so(12, C))
whose action on S_n flips the sign of a: g . a = -a. Since every element of R_- is Int(g)-invariant,
C_6 is irreducible in R_- while C_6 divides C_8^2 = 4 C_6 C_10 without dividing C_8.
Therefore R_- is not a unique factorization domain, and in particular is not isomorphic to any
polynomial ring over C.
-/

namespace OMA.P_mo_83926

open OMA.S_mo_83926
open scoped Matrix BigOperators

/-! ### Computable integer and Gaussian-integer matrix identities -/

section ComputableMatrices

/-- Kernel-reducible 12x12 matrix multiplication (avoids `Multiset.sum` Quot.lift in `decide`). -/
def matMul12 {R : Type*} [Ring R] (A B : Matrix (Fin 12) (Fin 12) R) : Matrix (Fin 12) (Fin 12) R :=
  Matrix.of fun i j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j +
    A i 4 * B 4 j + A i 5 * B 5 j + A i 6 * B 6 j + A i 7 * B 7 j +
    A i 8 * B 8 j + A i 9 * B 9 j + A i 10 * B 10 j + A i 11 * B 11 j

lemma mul_eq_matMul12 {R : Type*} [Ring R] (A B : Matrix (Fin 12) (Fin 12) R) :
    A * B = matMul12 A B := by
  ext i j
  simp only [Matrix.mul_apply, matMul12, Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero]
  abel

def eq12 {R : Type*} [DecidableEq R] (A B : Matrix (Fin 12) (Fin 12) R) : Bool :=
  (List.finRange 12).all fun i => (List.finRange 12).all fun j => decide (A i j = B i j)

lemma eq12_spec {R : Type*} [DecidableEq R] {A B : Matrix (Fin 12) (Fin 12) R}
    (h : eq12 A B = true) : A = B := by
  ext i j
  simp only [eq12, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact h i j

/-- Symmetric bilinear form B_12 over Z adapted to the [3, 3, 2, 2, 1, 1] nilpotent orbit. -/
def BZ : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j =>
  match i.1, j.1 with
  | 0, 2 | 2, 0 => 1
  | 1, 1 => -1
  | 3, 5 | 5, 3 => 1
  | 4, 4 => -1
  | 6, 8 | 8, 6 => 1
  | 7, 9 | 9, 7 => 1
  | 10, 10 | 11, 11 => 1
  | _, _ => 0

def PG : Matrix (Fin 12) (Fin 12) GaussianInt := Matrix.of fun i j =>
  match i.1, j.1 with
  | 0, 0 | 2, 0 => 1
  | 0, 2 => ⟨0, 1⟩
  | 2, 2 => ⟨0, -1⟩
  | 3, 3 | 5, 3 => 1
  | 3, 5 => ⟨0, 1⟩
  | 5, 5 => ⟨0, -1⟩
  | 6, 6 | 8, 6 => 1
  | 6, 8 => ⟨0, 1⟩
  | 8, 8 => ⟨0, -1⟩
  | 7, 7 | 9, 7 => 1
  | 7, 9 => ⟨0, 1⟩
  | 9, 9 => ⟨0, -1⟩
  | 1, 1 | 4, 1 | 1, 4 => ⟨0, 1⟩
  | 4, 4 => ⟨0, -1⟩
  | 10, 10 | 11, 10 | 10, 11 => 1
  | 11, 11 => -1
  | _, _ => 0

def BG : Matrix (Fin 12) (Fin 12) GaussianInt := Matrix.of fun i j =>
  match i.1, j.1 with
  | 0, 2 | 2, 0 => 1
  | 1, 1 => -1
  | 3, 5 | 5, 3 => 1
  | 4, 4 => -1
  | 6, 8 | 8, 6 => 1
  | 7, 9 | 9, 7 => 1
  | 10, 10 | 11, 11 => 1
  | _, _ => 0

def n₀Z : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j =>
  match i.1, j.1 with
  | 0, 1 | 1, 2 | 3, 4 | 4, 5 | 6, 7 => 1
  | 9, 8 => -1
  | _, _ => 0

def E2Z : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j =>
  match i.1, j.1 with
  | 0, 1 | 0, 10 | 1, 2 => 1
  | 10, 2 => -1
  | _, _ => 0

def FZ : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j =>
  match i.1, j.1 with
  | 1, 0 | 10, 0 | 2, 1 => 1
  | 2, 10 => -1
  | _, _ => 0

def gZ : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j =>
  if i = j then (if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 10 then -1 else 1) else 0

lemma BZ_mul_BZ : BZ * BZ = 1 := by
  rw [mul_eq_matMul12]; exact eq12_spec (by decide)

lemma BZ_transpose : BZᵀ = BZ :=
  eq12_spec (by decide)

lemma PG_transform :
    PGᵀ * BG * PG = (2 : GaussianInt) • (1 : Matrix (Fin 12) (Fin 12) GaussianInt) := by
  rw [mul_eq_matMul12, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma PG_right_transform :
    PG * (PGᵀ * BG) = (2 : GaussianInt) • (1 : Matrix (Fin 12) (Fin 12) GaussianInt) := by
  rw [mul_eq_matMul12, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma BG_eq_BZ_cast : BG = BZ.map (Int.cast : ℤ → GaussianInt) :=
  eq12_spec (by decide)

lemma n₀Z_skew : n₀Zᵀ * BZ = -BZ * n₀Z := by
  rw [mul_eq_matMul12, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma n₀Z_cube : n₀Z ^ 3 = 0 := by
  rw [pow_succ, pow_succ, pow_one, mul_eq_matMul12, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma E2Z_skew : E2Zᵀ * BZ = -BZ * E2Z := by
  rw [mul_eq_matMul12, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma E2Z_sq : E2Z ^ 2 = 0 := by
  rw [sq, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma FZ_skew : FZᵀ * BZ = -BZ * FZ := by
  rw [mul_eq_matMul12, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma FZ_sq : FZ ^ 2 = 0 := by
  rw [sq, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma gZ_mul_gZ : gZ * gZ = 1 := by
  rw [mul_eq_matMul12]; exact eq12_spec (by decide)

lemma gZ_comm_BZ : gZ * BZ = BZ * gZ := by
  rw [mul_eq_matMul12, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma gZ_conj_n₀Z : gZ * n₀Z * gZ = n₀Z := by
  rw [mul_eq_matMul12, mul_eq_matMul12]; exact eq12_spec (by decide)

lemma gZ_eq_exp :
    (((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) + E2Z) * (1 - FZ) *
      ((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) + E2Z)) ^ 2 = (16 : ℤ) • gZ := by
  rw [sq, mul_eq_matMul12, mul_eq_matMul12, mul_eq_matMul12]
  exact eq12_spec (by decide)

lemma gZ_inv_eq_exp :
    (((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) - E2Z) * (1 + FZ) *
      ((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) - E2Z)) ^ 2 = (16 : ℤ) • gZ := by
  rw [sq, mul_eq_matMul12, mul_eq_matMul12, mul_eq_matMul12]
  exact eq12_spec (by decide)

def I₆_set : Finset (Fin 12) := {0, 1, 2, 3, 4, 5}
def I₁_set : Finset (Fin 12) := {0, 1, 2, 3, 4, 5, 6, 7}
def I₂_set : Finset (Fin 12) := {0, 1, 2, 3, 4, 5, 8, 9}
def I₁₀_set : Finset (Fin 12) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}

def p6_0 : I₆_set := ⟨0, by decide⟩
def p6_1 : I₆_set := ⟨1, by decide⟩
def p6_2 : I₆_set := ⟨2, by decide⟩
def p6_3 : I₆_set := ⟨3, by decide⟩
def p6_4 : I₆_set := ⟨4, by decide⟩
def p6_5 : I₆_set := ⟨5, by decide⟩

lemma I₆_univ : (Finset.univ : Finset I₆_set) = {p6_0, p6_1, p6_2, p6_3, p6_4, p6_5} := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hx' : x ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 12)) := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p6_0, p6_1, p6_2, p6_3, p6_4, p6_5]

def Z₆_set : Finset I₆_set := {p6_0, p6_1, p6_3, p6_4}

lemma Z₆_card : Z₆_set.card = 4 := by decide

noncomputable def l₆_fn : I₆_set →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => if i ∈ Z₆_set then 0 else 1) (by simp)

lemma l₆_apply (i : I₆_set) : l₆_fn i = if i ∈ Z₆_set then 0 else 1 := by simp [l₆_fn]

lemma l₆_sum : ∑ i : I₆_set, l₆_fn i = 2 := by
  rw [I₆_univ]
  simp [l₆_apply, Z₆_set, p6_0, p6_1, p6_2, p6_3, p6_4, p6_5]

def σ₆_perm : Equiv.Perm I₆_set :=
  Equiv.swap p6_0 p6_1 * Equiv.swap p6_1 p6_2 * Equiv.swap p6_2 p6_3 *
    Equiv.swap p6_3 p6_4 * Equiv.swap p6_4 p6_5

lemma σ₆_vals :
    σ₆_perm p6_0 = p6_1 ∧ σ₆_perm p6_1 = p6_2 ∧ σ₆_perm p6_2 = p6_3 ∧
    σ₆_perm p6_3 = p6_4 ∧ σ₆_perm p6_4 = p6_5 ∧ σ₆_perm p6_5 = p6_0 := by
  decide

lemma σ₆_sign : (Equiv.Perm.sign σ₆_perm : ℤ) = -1 := by
  simp only [σ₆_perm, map_mul, Equiv.Perm.sign_swap (by decide : p6_0 ≠ p6_1),
    Equiv.Perm.sign_swap (by decide : p6_1 ≠ p6_2), Equiv.Perm.sign_swap (by decide : p6_2 ≠ p6_3),
    Equiv.Perm.sign_swap (by decide : p6_3 ≠ p6_4), Equiv.Perm.sign_swap (by decide : p6_4 ≠ p6_5)]
  decide

def p1_0 : I₁_set := ⟨0, by decide⟩
def p1_1 : I₁_set := ⟨1, by decide⟩
def p1_2 : I₁_set := ⟨2, by decide⟩
def p1_3 : I₁_set := ⟨3, by decide⟩
def p1_4 : I₁_set := ⟨4, by decide⟩
def p1_5 : I₁_set := ⟨5, by decide⟩
def p1_6 : I₁_set := ⟨6, by decide⟩
def p1_7 : I₁_set := ⟨7, by decide⟩

lemma I₁_univ : (Finset.univ : Finset I₁_set) = {p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7} := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hx' : x ∈ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 12)) := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7]

def Z₁_set : Finset I₁_set := {p1_0, p1_1, p1_3, p1_4, p1_6}

lemma Z₁_card : Z₁_set.card = 5 := by decide

noncomputable def l₁_fn : I₁_set →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => if i ∈ Z₁_set then 0 else 1) (by simp)

lemma l₁_apply (i : I₁_set) : l₁_fn i = if i ∈ Z₁_set then 0 else 1 := by simp [l₁_fn]

lemma l₁_sum : ∑ i : I₁_set, l₁_fn i = 3 := by
  rw [I₁_univ]
  simp [l₁_apply, Z₁_set, p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7]

def σ₁_perm : Equiv.Perm I₁_set :=
  (Equiv.swap p1_0 p1_1 * Equiv.swap p1_1 p1_2) *
    (Equiv.swap p1_3 p1_4 * Equiv.swap p1_4 p1_5) * Equiv.swap p1_6 p1_7

lemma σ₁_vals :
    σ₁_perm p1_0 = p1_1 ∧ σ₁_perm p1_1 = p1_2 ∧ σ₁_perm p1_2 = p1_0 ∧
    σ₁_perm p1_3 = p1_4 ∧ σ₁_perm p1_4 = p1_5 ∧ σ₁_perm p1_5 = p1_3 ∧
    σ₁_perm p1_6 = p1_7 ∧ σ₁_perm p1_7 = p1_6 := by
  decide

lemma σ₁_sign : (Equiv.Perm.sign σ₁_perm : ℤ) = -1 := by
  simp only [σ₁_perm, map_mul, Equiv.Perm.sign_swap (by decide : p1_0 ≠ p1_1),
    Equiv.Perm.sign_swap (by decide : p1_1 ≠ p1_2), Equiv.Perm.sign_swap (by decide : p1_3 ≠ p1_4),
    Equiv.Perm.sign_swap (by decide : p1_4 ≠ p1_5), Equiv.Perm.sign_swap (by decide : p1_6 ≠ p1_7)]
  decide

def p2_0 : I₂_set := ⟨0, by decide⟩
def p2_1 : I₂_set := ⟨1, by decide⟩
def p2_2 : I₂_set := ⟨2, by decide⟩
def p2_3 : I₂_set := ⟨3, by decide⟩
def p2_4 : I₂_set := ⟨4, by decide⟩
def p2_5 : I₂_set := ⟨5, by decide⟩
def p2_8 : I₂_set := ⟨8, by decide⟩
def p2_9 : I₂_set := ⟨9, by decide⟩

lemma I₂_univ : (Finset.univ : Finset I₂_set) = {p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_8, p2_9} := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hx' : x ∈ ({0, 1, 2, 3, 4, 5, 8, 9} : Finset (Fin 12)) := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_8, p2_9]

def Z₂_set : Finset I₂_set := {p2_0, p2_1, p2_3, p2_4, p2_9}

lemma Z₂_card : Z₂_set.card = 5 := by decide

noncomputable def l₂_fn : I₂_set →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => if i ∈ Z₂_set then 0 else 1) (by simp)

lemma l₂_apply (i : I₂_set) : l₂_fn i = if i ∈ Z₂_set then 0 else 1 := by simp [l₂_fn]

lemma l₂_sum : ∑ i : I₂_set, l₂_fn i = 3 := by
  rw [I₂_univ]
  simp [l₂_apply, Z₂_set, p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_8, p2_9]

def σ₂_perm : Equiv.Perm I₂_set :=
  (Equiv.swap p2_0 p2_1 * Equiv.swap p2_1 p2_2) *
    (Equiv.swap p2_3 p2_4 * Equiv.swap p2_4 p2_5) * Equiv.swap p2_8 p2_9

lemma σ₂_vals :
    σ₂_perm p2_0 = p2_1 ∧ σ₂_perm p2_1 = p2_2 ∧ σ₂_perm p2_2 = p2_0 ∧
    σ₂_perm p2_3 = p2_4 ∧ σ₂_perm p2_4 = p2_5 ∧ σ₂_perm p2_5 = p2_3 ∧
    σ₂_perm p2_9 = p2_8 ∧ σ₂_perm p2_8 = p2_9 := by
  decide

lemma σ₂_sign : (Equiv.Perm.sign σ₂_perm : ℤ) = -1 := by
  simp only [σ₂_perm, map_mul, Equiv.Perm.sign_swap (by decide : p2_0 ≠ p2_1),
    Equiv.Perm.sign_swap (by decide : p2_1 ≠ p2_2), Equiv.Perm.sign_swap (by decide : p2_3 ≠ p2_4),
    Equiv.Perm.sign_swap (by decide : p2_4 ≠ p2_5), Equiv.Perm.sign_swap (by decide : p2_8 ≠ p2_9)]
  decide

def p10_0 : I₁₀_set := ⟨0, by decide⟩
def p10_1 : I₁₀_set := ⟨1, by decide⟩
def p10_2 : I₁₀_set := ⟨2, by decide⟩
def p10_3 : I₁₀_set := ⟨3, by decide⟩
def p10_4 : I₁₀_set := ⟨4, by decide⟩
def p10_5 : I₁₀_set := ⟨5, by decide⟩
def p10_6 : I₁₀_set := ⟨6, by decide⟩
def p10_7 : I₁₀_set := ⟨7, by decide⟩
def p10_8 : I₁₀_set := ⟨8, by decide⟩
def p10_9 : I₁₀_set := ⟨9, by decide⟩

lemma I₁₀_univ :
    (Finset.univ : Finset I₁₀_set) =
      {p10_0, p10_1, p10_2, p10_3, p10_4, p10_5, p10_6, p10_7, p10_8, p10_9} := by
  ext ⟨x, hx⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hx' : x ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 12)) := hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p10_0, p10_1, p10_2, p10_3, p10_4, p10_5, p10_6, p10_7, p10_8, p10_9]

def Z₁₀_set : Finset I₁₀_set := {p10_0, p10_1, p10_3, p10_4, p10_6, p10_9}

lemma Z₁₀_card : Z₁₀_set.card = 6 := by decide

noncomputable def l₁₀_fn : I₁₀_set →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun i => if i ∈ Z₁₀_set then 0 else 1) (by simp)

lemma l₁₀_apply (i : I₁₀_set) : l₁₀_fn i = if i ∈ Z₁₀_set then 0 else 1 := by simp [l₁₀_fn]

lemma l₁₀_sum : ∑ i : I₁₀_set, l₁₀_fn i = 4 := by
  rw [I₁₀_univ]
  simp [l₁₀_apply, Z₁₀_set, p10_0, p10_1, p10_2, p10_3, p10_4, p10_5, p10_6, p10_7, p10_8, p10_9]

def σ₁₀_perm : Equiv.Perm I₁₀_set :=
  (Equiv.swap p10_0 p10_1 * Equiv.swap p10_1 p10_2) *
    (Equiv.swap p10_3 p10_4 * Equiv.swap p10_4 p10_5) *
    Equiv.swap p10_6 p10_7 * Equiv.swap p10_8 p10_9

lemma σ₁₀_vals :
    σ₁₀_perm p10_0 = p10_1 ∧ σ₁₀_perm p10_1 = p10_2 ∧ σ₁₀_perm p10_2 = p10_0 ∧
    σ₁₀_perm p10_3 = p10_4 ∧ σ₁₀_perm p10_4 = p10_5 ∧ σ₁₀_perm p10_5 = p10_3 ∧
    σ₁₀_perm p10_6 = p10_7 ∧ σ₁₀_perm p10_7 = p10_6 ∧
    σ₁₀_perm p10_9 = p10_8 ∧ σ₁₀_perm p10_8 = p10_9 := by
  decide

lemma σ₁₀_sign : (Equiv.Perm.sign σ₁₀_perm : ℤ) = 1 := by
  simp only [σ₁₀_perm, map_mul, Equiv.Perm.sign_swap (by decide : p10_0 ≠ p10_1),
    Equiv.Perm.sign_swap (by decide : p10_1 ≠ p10_2), Equiv.Perm.sign_swap (by decide : p10_3 ≠ p10_4),
    Equiv.Perm.sign_swap (by decide : p10_4 ≠ p10_5), Equiv.Perm.sign_swap (by decide : p10_6 ≠ p10_7),
    Equiv.Perm.sign_swap (by decide : p10_8 ≠ p10_9)]
  decide

end ComputableMatrices

noncomputable section

/-! ### Section 1: General algebraic lemmas on `expNil`, `loopDeriv`, and `adjointGroup`-invariance -/

section General

variable (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

lemma isNilpotent_pow_finrank_eq_zero {T : Module.End ℂ 𝔤} (hT : IsNilpotent T) :
    T ^ Module.finrank ℂ 𝔤 = 0 := by
  rcases hT with ⟨m, hm⟩
  have hker : LinearMap.ker (T ^ m) = ⊤ := by
    ext v
    simp [hm]
  have hle : (⊤ : Submodule ℂ 𝔤) ≤ LinearMap.ker (T ^ Module.finrank ℂ 𝔤) := by
    rw [← hker]
    exact Module.End.ker_pow_le_ker_pow_finrank T m
  ext v
  have hv : v ∈ LinearMap.ker (T ^ Module.finrank ℂ 𝔤) := hle trivial
  simpa using hv

lemma isNilpotent_pow_eq_zero_of_ge {T : Module.End ℂ 𝔤} (hT : IsNilpotent T) {k : ℕ}
    (hk : Module.finrank ℂ 𝔤 ≤ k) : T ^ k = 0 := by
  have h0 : T ^ Module.finrank ℂ 𝔤 = 0 := isNilpotent_pow_finrank_eq_zero 𝔤 hT
  rw [← Nat.add_sub_of_le hk, pow_add, h0, zero_mul]

lemma expNil_mul_expNil_neg {T : Module.End ℂ 𝔤} (hT : IsNilpotent T) :
    expNil 𝔤 T * expNil 𝔤 (-T) = 1 := by
  set d := Module.finrank ℂ 𝔤
  have hTge : ∀ k ≥ d, T ^ k = 0 := fun k hk => isNilpotent_pow_eq_zero_of_ge 𝔤 hT hk
  have hneg : ∀ j : ℕ, (-T) ^ j = ((-1 : ℂ) ^ j) • (T ^ j) := by
    intro j
    rw [← neg_one_smul ℂ T, smul_pow]
  unfold expNil
  rw [Finset.sum_mul_sum]
  have hconv :
      (∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        ((Nat.factorial i : ℂ)⁻¹ • T ^ i) * ((Nat.factorial j : ℂ)⁻¹ • (-T) ^ j)) =
      ∑ r ∈ Finset.range (2 * d + 1),
        ∑ i ∈ Finset.range (r + 1),
          ((Nat.factorial i : ℂ)⁻¹ • T ^ i) * ((Nat.factorial (r - i) : ℂ)⁻¹ • (-T) ^ (r - i)) := by
    rw [← Finset.sum_product']
    have hsig :
        (∑ r ∈ Finset.range (2 * d + 1), ∑ i ∈ Finset.range (r + 1),
          ((Nat.factorial i : ℂ)⁻¹ • T ^ i) * ((Nat.factorial (r - i) : ℂ)⁻¹ • (-T) ^ (r - i))) =
        ∑ x ∈ (Finset.range (2 * d + 1)).sigma (fun r => Finset.range (r + 1)),
          ((Nat.factorial x.2 : ℂ)⁻¹ • T ^ x.2) * ((Nat.factorial (x.1 - x.2) : ℂ)⁻¹ • (-T) ^ (x.1 - x.2)) :=
      Finset.sum_sigma' (Finset.range (2 * d + 1)) (fun r => Finset.range (r + 1))
        (fun r i => ((Nat.factorial i : ℂ)⁻¹ • T ^ i) * ((Nat.factorial (r - i) : ℂ)⁻¹ • (-T) ^ (r - i)))
    rw [hsig]
    symm
    refine Finset.sum_bij_ne_zero (fun (x : Σ r : ℕ, ℕ) _ _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro x hx hne
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hi : x.2 ≤ d := by
        by_contra hgt; push Not at hgt
        exact hne (by rw [hTge x.2 (by omega), smul_zero, zero_mul])
      have hj : x.1 - x.2 ≤ d := by
        by_contra hgt; push Not at hgt
        exact hne (by rw [hneg, hTge (x.1 - x.2) (by omega), smul_zero, smul_zero, mul_zero])
      simp [Finset.mem_product, Finset.mem_range, hi, hj]
    · intro x₁ hx₁ _ x₂ hx₂ _ h
      simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      simp only [Prod.mk.injEq] at h
      rcases x₁ with ⟨r₁, i₁⟩; rcases x₂ with ⟨r₂, i₂⟩
      simp only at hx₁ hx₂ h
      have hr : r₁ = r₂ := by omega
      subst hr
      cases h.1
      rfl
    · intro p hp hne
      simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simpa using hne
      · simp
    · intro x _ _
      rfl
  rw [hconv, Finset.sum_range_succ']
  have hzero :
      ∑ r ∈ Finset.range (2 * d),
        ∑ i ∈ Finset.range (r + 1 + 1),
          ((Nat.factorial i : ℂ)⁻¹ • T ^ i) *
            ((Nat.factorial (r + 1 - i) : ℂ)⁻¹ • (-T) ^ (r + 1 - i)) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    set m := r + 1
    have hsimp :
        ∑ i ∈ Finset.range (m + 1),
          ((Nat.factorial i : ℂ)⁻¹ • T ^ i) * ((Nat.factorial (m - i) : ℂ)⁻¹ • (-T) ^ (m - i)) =
        ((Nat.factorial m : ℂ)⁻¹ * ∑ i ∈ Finset.range (m + 1),
          (Nat.choose m i : ℂ) * (-1 : ℂ) ^ (m - i)) • T ^ m := by
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have him : i ≤ m := Nat.lt_succ_iff.mp hi
      rw [hneg (m - i), smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← pow_add, Nat.add_sub_of_le him]
      congr 1
      have hch : (Nat.choose m i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (m - i) : ℂ) =
          (Nat.factorial m : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
      have hfi : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hfmi : (Nat.factorial (m - i) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
      have hch_nz : (Nat.choose m i : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos him).ne'
      rw [← hch]
      field_simp [hfi, hfmi, hch_nz]
    rw [hsimp]
    have hbin : ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℂ) * (-1 : ℂ) ^ (m - i) = 0 := by
      have h := add_pow (1 : ℂ) (-1 : ℂ) m
      simp only [add_neg_cancel, one_pow, one_mul] at h
      have h0 : (0 : ℂ) ^ m = 0 := zero_pow (Nat.succ_ne_zero r)
      rw [h0] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hbin, mul_zero, zero_smul]
  rw [hzero, zero_add]
  simp

lemma expNil_neg_mul_expNil {T : Module.End ℂ 𝔤} (hT : IsNilpotent T) :
    expNil 𝔤 (-T) * expNil 𝔤 T = 1 := by
  have h := expNil_mul_expNil_neg 𝔤 (T := -T) (by
    rcases hT with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [← neg_one_smul ℂ T, smul_pow, hm, smul_zero])
  simpa using h

/-- Construct a unit in `adjointGroup 𝔤` from any ad-nilpotent element `x : 𝔤`. -/
noncomputable def expNilUnit (x : 𝔤) (hx : IsNilpotent (LieAlgebra.ad ℂ 𝔤 x)) :
    (Module.End ℂ 𝔤)ˣ where
  val := expNil 𝔤 (LieAlgebra.ad ℂ 𝔤 x)
  inv := expNil 𝔤 (LieAlgebra.ad ℂ 𝔤 (-x))
  val_inv := by
    rw [map_neg]
    exact expNil_mul_expNil_neg 𝔤 hx
  inv_val := by
    rw [map_neg]
    exact expNil_neg_mul_expNil 𝔤 hx

lemma expNilUnit_mem_adjointGroup (x : 𝔤) (hx : IsNilpotent (LieAlgebra.ad ℂ 𝔤 x)) :
    expNilUnit 𝔤 x hx ∈ adjointGroup 𝔤 := by
  apply Subgroup.subset_closure
  exact ⟨x, hx, rfl⟩

lemma derivation_iterate_mul {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) :
    ∀ (r : ℕ) (p q : A),
      (D^[r]) (p * q) =
        ∑ i ∈ Finset.range (r + 1),
          (Nat.choose r i : ℂ) • ((D^[i]) p * (D^[r - i]) q)
  | 0, p, q => by simp
  | r + 1, p, q => by
    rw [Function.iterate_succ_apply', derivation_iterate_mul D r p q, map_sum]
    simp only [Derivation.map_smul, Derivation.leibniz, smul_eq_mul, smul_add, Finset.sum_add_distrib]
    have h1 :
        ∑ i ∈ Finset.range (r + 1), (Nat.choose r i : ℂ) • ((D^[i]) p * D ((D^[r - i]) q)) =
        ∑ i ∈ Finset.range (r + 1), (Nat.choose r i : ℂ) • ((D^[i]) p * (D^[r + 1 - i]) q) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hsub : r + 1 - i = (r - i) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']
    have h2 :
        ∑ i ∈ Finset.range (r + 1), (Nat.choose r i : ℂ) • ((D^[r - i]) q * D ((D^[i]) p)) =
        ∑ i ∈ Finset.range (r + 1), (Nat.choose r i : ℂ) • ((D^[i + 1]) p * (D^[r - i]) q) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, ← Function.iterate_succ_apply' D i p]
    rw [h1, h2]
    rw [Finset.sum_range_succ' (fun i => (Nat.choose (r + 1) i : ℂ) • ((D^[i]) p * (D^[r + 1 - i]) q)) (r + 1)]
    rw [Finset.sum_range_succ' (fun i => (Nat.choose r i : ℂ) • ((D^[i]) p * (D^[r + 1 - i]) q)) r]
    rw [Finset.sum_range_succ (fun i => (Nat.choose r i : ℂ) • ((D^[i + 1]) p * (D^[r - i]) q)) r]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
    have hmid :
        ∑ i ∈ Finset.range r, (Nat.choose (r + 1) (i + 1) : ℂ) • ((D^[i + 1]) p * (D^[r - i]) q) =
        ∑ i ∈ Finset.range r, (Nat.choose r (i + 1) : ℂ) • ((D^[i + 1]) p * (D^[r - i]) q) +
        ∑ i ∈ Finset.range r, (Nat.choose r i : ℂ) • ((D^[i + 1]) p * (D^[r - i]) q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
    rw [Finset.sum_range_succ (fun i => (Nat.choose (r + 1) (i + 1) : ℂ) • ((D^[i + 1]) p * (D^[r - i]) q)) r]
    simp only [Nat.choose_self, Nat.cast_one, one_smul, Nat.sub_self]
    rw [hmid]
    abel

lemma loopDeriv_zero_X (ξ : 𝔤) (k : ℕ) (j : Fin (Module.finrank ℂ 𝔤)) :
    loopDeriv 𝔤 ξ 0 (MvPolynomial.X (k, j)) =
      ∑ l : Fin (Module.finrank ℂ 𝔤),
        ((Module.finBasis ℂ 𝔤).repr ⁅ξ, Module.finBasis ℂ 𝔤 l⁆ j) •
          MvPolynomial.X (k, l) := by
  simp [loopDeriv, MvPolynomial.mkDerivation_X]

lemma loopDeriv_zero_iterate_X (ξ : 𝔤) (k : ℕ) :
    ∀ (r : ℕ) (j : Fin (Module.finrank ℂ 𝔤)),
      ((loopDeriv 𝔤 ξ 0)^[r]) (MvPolynomial.X (k, j)) =
        ∑ l : Fin (Module.finrank ℂ 𝔤),
          ((Module.finBasis ℂ 𝔤).repr (((LieAlgebra.ad ℂ 𝔤 ξ) ^ r) (Module.finBasis ℂ 𝔤 l)) j) •
            MvPolynomial.X (k, l)
  | 0, j => by
    simp only [Function.iterate_zero, id_eq, pow_zero, Module.End.one_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  | r + 1, j => by
    rw [Function.iterate_succ_apply', loopDeriv_zero_iterate_X ξ k r j, map_sum]
    simp only [Derivation.map_smul, loopDeriv_zero_X, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    set b := Module.finBasis ℂ 𝔤
    set T := LieAlgebra.ad ℂ 𝔤 ξ
    have hlin :
        ∑ l : Fin (Module.finrank ℂ 𝔤),
          (b.repr ((T ^ r) (b l)) j) * (b.repr ⁅ξ, b m⁆ l) =
        b.repr ((T ^ r) (∑ l : Fin (Module.finrank ℂ 𝔤), (b.repr ⁅ξ, b m⁆ l) • b l)) j := by
      rw [map_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rw [hlin, b.sum_repr]
    rfl

lemma evalLoop_expNil_exists_taylor {ξ : 𝔤} (hξ : IsNilpotent (LieAlgebra.ad ℂ 𝔤 ξ))
    (p : AmbientPoly 𝔤) :
    ∃ N : ℕ,
      (∀ r > N, ((loopDeriv 𝔤 ξ 0)^[r]) p = 0) ∧
      (∀ (s : ℂ) (y : ℕ → 𝔤),
        evalLoop 𝔤 (fun k => expNil 𝔤 (s • LieAlgebra.ad ℂ 𝔤 ξ) (y k)) p =
          ∑ r ∈ Finset.range (N + 1),
            (s ^ r * (Nat.factorial r : ℂ)⁻¹) *
              evalLoop 𝔤 y (((loopDeriv 𝔤 ξ 0)^[r]) p)) := by
  set D := loopDeriv 𝔤 ξ 0
  set T := LieAlgebra.ad ℂ 𝔤 ξ
  set d := Module.finrank ℂ 𝔤
  set b := Module.finBasis ℂ 𝔤
  have hmul_step :
      ∀ {p₁ p₂ : AmbientPoly 𝔤} {N₁ N₂ : ℕ},
        (∀ r > N₁, (D^[r]) p₁ = 0) →
        (∀ (s : ℂ) (y : ℕ → 𝔤),
          evalLoop 𝔤 (fun k => expNil 𝔤 (s • T) (y k)) p₁ =
            ∑ r ∈ Finset.range (N₁ + 1), (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) p₁)) →
        (∀ r > N₂, (D^[r]) p₂ = 0) →
        (∀ (s : ℂ) (y : ℕ → 𝔤),
          evalLoop 𝔤 (fun k => expNil 𝔤 (s • T) (y k)) p₂ =
            ∑ r ∈ Finset.range (N₂ + 1), (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) p₂)) →
        (∀ r > N₁ + N₂, (D^[r]) (p₁ * p₂) = 0) ∧
        (∀ (s : ℂ) (y : ℕ → 𝔤),
          evalLoop 𝔤 (fun k => expNil 𝔤 (s • T) (y k)) (p₁ * p₂) =
            ∑ r ∈ Finset.range (N₁ + N₂ + 1),
              (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) (p₁ * p₂))) := by
    intro p₁ p₂ N₁ N₂ h1z h1e h2z h2e
    constructor
    · intro r hr
      rw [derivation_iterate_mul D r p₁ p₂]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hi1 : i > N₁
      · rw [h1z i hi1, zero_mul, smul_zero]
      · have hi2 : r - i > N₂ := by omega
        rw [h2z (r - i) hi2, mul_zero, smul_zero]
    · intro s y
      rw [map_mul, h1e s y, h2e s y]
      have hterm : ∀ r ∈ Finset.range (N₁ + N₂ + 1),
          (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) (p₁ * p₂)) =
          ∑ i ∈ Finset.range (r + 1),
            ((s ^ i * (Nat.factorial i : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[i]) p₁)) *
            ((s ^ (r - i) * (Nat.factorial (r - i) : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r - i]) p₂)) := by
        intro r _
        rw [derivation_iterate_mul D r p₁ p₂, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hir : i ≤ r := Nat.lt_succ_iff.mp hi
        rw [map_smul, smul_eq_mul, map_mul]
        have hch : (Nat.choose r i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (r - i) : ℂ) =
            (Nat.factorial r : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
        have hfi : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hfri : (Nat.factorial (r - i) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - i))
        have hfr : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hch_nz : (Nat.choose r i : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hir).ne'
        have hpow : s ^ r = s ^ i * s ^ (r - i) := by rw [← pow_add, Nat.add_sub_of_le hir]
        have hcoef : (Nat.factorial r : ℂ)⁻¹ * (Nat.choose r i : ℂ) =
            (Nat.factorial i : ℂ)⁻¹ * (Nat.factorial (r - i) : ℂ)⁻¹ := by
          rw [← hch]
          field_simp [hfi, hfri, hch_nz]
        calc (s ^ r * (Nat.factorial r : ℂ)⁻¹) * ((Nat.choose r i : ℂ) * (evalLoop 𝔤 y ((D^[i]) p₁) * evalLoop 𝔤 y ((D^[r - i]) p₂)))
            = s ^ r * ((Nat.factorial r : ℂ)⁻¹ * (Nat.choose r i : ℂ)) * (evalLoop 𝔤 y ((D^[i]) p₁) * evalLoop 𝔤 y ((D^[r - i]) p₂)) := by ring
          _ = (s ^ i * s ^ (r - i)) * ((Nat.factorial i : ℂ)⁻¹ * (Nat.factorial (r - i) : ℂ)⁻¹) * (evalLoop 𝔤 y ((D^[i]) p₁) * evalLoop 𝔤 y ((D^[r - i]) p₂)) := by rw [hpow, hcoef]
          _ = ((s ^ i * (Nat.factorial i : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[i]) p₁)) *
              ((s ^ (r - i) * (Nat.factorial (r - i) : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r - i]) p₂)) := by ring
      rw [Finset.sum_congr rfl hterm]
      set f : ℕ → ℂ := fun i => (s ^ i * (Nat.factorial i : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[i]) p₁)
      set g : ℕ → ℂ := fun j => (s ^ j * (Nat.factorial j : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[j]) p₂)
      have hf0 : ∀ i > N₁, f i = 0 := fun i hi => by simp [f, h1z i hi]
      have hg0 : ∀ j > N₂, g j = 0 := fun j hj => by simp [g, h2z j hj]
      have hconv :
          (∑ i ∈ Finset.range (N₁ + 1), f i) * (∑ j ∈ Finset.range (N₂ + 1), g j) =
          ∑ r ∈ Finset.range (N₁ + N₂ + 1), ∑ i ∈ Finset.range (r + 1), f i * g (r - i) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        have hsig :
            (∑ r ∈ Finset.range (N₁ + N₂ + 1), ∑ i ∈ Finset.range (r + 1), f i * g (r - i)) =
            ∑ x ∈ (Finset.range (N₁ + N₂ + 1)).sigma (fun r => Finset.range (r + 1)),
              f x.2 * g (x.1 - x.2) :=
          Finset.sum_sigma' (Finset.range (N₁ + N₂ + 1)) (fun r => Finset.range (r + 1))
            (fun r i => f i * g (r - i))
        rw [hsig]
        symm
        refine Finset.sum_bij_ne_zero (fun (x : Σ r : ℕ, ℕ) _ _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
        · intro x hx hne
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          have hi : x.2 ≤ N₁ := by
            by_contra hgt; push Not at hgt
            exact hne (by simp [hf0 x.2 hgt])
          have hj : x.1 - x.2 ≤ N₂ := by
            by_contra hgt; push Not at hgt
            exact hne (by simp [hg0 (x.1 - x.2) hgt])
          simp [Finset.mem_product, Finset.mem_range, hi, hj]
        · intro x₁ hx₁ _ x₂ hx₂ _ h
          simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
          simp only [Prod.mk.injEq] at h
          rcases x₁ with ⟨r₁, i₁⟩; rcases x₂ with ⟨r₂, i₂⟩
          simp only at hx₁ hx₂ h
          have hr : r₁ = r₂ := by omega
          subst hr
          cases h.1
          rfl
        · intro p hp hne
          simp only [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff] at hp
          refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · simpa using hne
          · simp
        · intro x _ _
          rfl
      exact hconv
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_, ?_⟩
    · intro r hr
      cases r with
      | zero => omega
      | succ r =>
        rw [Function.iterate_succ_apply, MvPolynomial.derivation_C]
        clear hr
        induction r with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    · intro s y
      simp [evalLoop]
  | add p₁ p₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨N₁, h1z, h1e⟩
    rcases ih₂ with ⟨N₂, h2z, h2e⟩
    refine ⟨max N₁ N₂, ?_, ?_⟩
    · intro r hr
      have hr1 : r > N₁ := lt_of_le_of_lt (le_max_left _ _) hr
      have hr2 : r > N₂ := lt_of_le_of_lt (le_max_right _ _) hr
      have hadd : ∀ n, (D^[n]) (p₁ + p₂) = (D^[n]) p₁ + (D^[n]) p₂ := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply' D m (p₁ + p₂), ih, map_add,
            ← Function.iterate_succ_apply' D m p₁, ← Function.iterate_succ_apply' D m p₂]
      rw [hadd r, h1z r hr1, h2z r hr2, add_zero]
    · intro s y
      have hadd : ∀ n, (D^[n]) (p₁ + p₂) = (D^[n]) p₁ + (D^[n]) p₂ := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply' D m (p₁ + p₂), ih, map_add,
            ← Function.iterate_succ_apply' D m p₁, ← Function.iterate_succ_apply' D m p₂]
      rw [map_add, h1e s y, h2e s y]
      have h1ext :
          ∑ r ∈ Finset.range (N₁ + 1), (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) p₁) =
          ∑ r ∈ Finset.range (max N₁ N₂ + 1), (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) p₁) := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _)))
        intro r _ hr
        rw [Finset.mem_range] at hr
        rw [h1z r (by omega), map_zero, mul_zero]
      have h2ext :
          ∑ r ∈ Finset.range (N₂ + 1), (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) p₂) =
          ∑ r ∈ Finset.range (max N₁ N₂ + 1), (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) p₂) := by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _)))
        intro r _ hr
        rw [Finset.mem_range] at hr
        rw [h2z r (by omega), map_zero, mul_zero]
      rw [h1ext, h2ext, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hadd r, map_add, mul_add]
  | mul_X p₁ q ih₁ =>
    rcases ih₁ with ⟨N₁, h1z, h1e⟩
    have hX :
        (∀ r > d, (D^[r]) (MvPolynomial.X q) = 0) ∧
        (∀ (s : ℂ) (y : ℕ → 𝔤),
          evalLoop 𝔤 (fun k => expNil 𝔤 (s • T) (y k)) (MvPolynomial.X q) =
            ∑ r ∈ Finset.range (d + 1),
              (s ^ r * (Nat.factorial r : ℂ)⁻¹) * evalLoop 𝔤 y ((D^[r]) (MvPolynomial.X q))) := by
      rcases q with ⟨k, j⟩
      constructor
      · intro r hr
        rw [loopDeriv_zero_iterate_X 𝔤 ξ k r j]
        apply Finset.sum_eq_zero
        intro l _
        rw [isNilpotent_pow_eq_zero_of_ge 𝔤 hξ (le_of_lt hr), LinearMap.zero_apply, map_zero,
          Finsupp.zero_apply, zero_smul]
      · intro s y
        simp only [evalLoop, MvPolynomial.aeval_X, expNil, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_pow, map_sum, map_smul, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [loopDeriv_zero_iterate_X 𝔤 ξ k r j, map_sum]
        have hlin :
            b.repr ((T ^ r) (y k)) j =
            ∑ l : Fin (Module.finrank ℂ 𝔤),
              (b.repr ((T ^ r) (b l)) j) * (b.repr (y k) l) := by
          conv_lhs => rw [← b.sum_repr (y k)]
          rw [map_sum, map_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        rw [hlin]
        simp only [map_smul, MvPolynomial.aeval_X, smul_eq_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        ring
    exact ⟨N₁ + d, hmul_step h1z h1e hX.1 hX.2⟩

omit [FiniteDimensional ℂ 𝔤] in
lemma adjointGroup_maps_zariskiClosure (n₀ : 𝔤) {g : (Module.End ℂ 𝔤)ˣ}
    (hg : g ∈ adjointGroup 𝔤) {x : 𝔤} (hx : x ∈ zariskiClosure 𝔤 (adjointOrbit 𝔤 n₀)) :
    (g : Module.End ℂ 𝔤) x ∈ zariskiClosure 𝔤 (adjointOrbit 𝔤 n₀) := by
  intro P hP hP0
  have hcomp : (fun z : 𝔤 => P ((g : Module.End ℂ 𝔤) z)) ∈ polyFuncs 𝔤 := by
    clear hP0
    induction hP using Algebra.adjoin_induction with
    | mem f hf =>
      rcases hf with ⟨a, rfl⟩
      apply Algebra.subset_adjoin
      exact ⟨a.comp (g : Module.End ℂ 𝔤), rfl⟩
    | algebraMap c =>
      exact Subalgebra.algebraMap_mem (polyFuncs 𝔤) c
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      exact Subalgebra.add_mem (polyFuncs 𝔤) ih₁ ih₂
    | mul f₁ f₂ _ _ ih₁ ih₂ =>
      exact Subalgebra.mul_mem (polyFuncs 𝔤) ih₁ ih₂
  apply hx _ hcomp
  intro z hz
  rcases hz with ⟨h, hh, rfl⟩
  apply hP0
  exact ⟨g * h, Subgroup.mul_mem _ hg hh, rfl⟩

lemma evalOnXO_loopDeriv_zero_of_eq_zero (n₀ : 𝔤) {ξ : 𝔤}
    (hξ : IsNilpotent (LieAlgebra.ad ℂ 𝔤 ξ)) {q : AmbientPoly 𝔤}
    (hq : evalOnXO 𝔤 n₀ q = 0) :
    evalOnXO 𝔤 n₀ (loopDeriv 𝔤 ξ 0 q) = 0 := by
  ext y
  change evalLoop 𝔤 y.1 (loopDeriv 𝔤 ξ 0 q) = 0
  rcases evalLoop_expNil_exists_taylor 𝔤 hξ q with ⟨N, hNz, htaylor⟩
  set P : Polynomial ℂ :=
    ∑ r ∈ Finset.range (N + 2),
      Polynomial.monomial r ((Nat.factorial r : ℂ)⁻¹ * evalLoop 𝔤 y.1 (((loopDeriv 𝔤 ξ 0)^[r]) q))
  have hP0 : ∀ s : ℂ, P.eval s = 0 := by
    intro s
    have hsξ : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (s • ξ)) := by
      rw [map_smul]
      rcases hξ with ⟨m, hm⟩
      exact ⟨m, by rw [smul_pow, hm, smul_zero]⟩
    let u := expNilUnit 𝔤 (s • ξ) hsξ
    have hu : u ∈ adjointGroup 𝔤 := expNilUnit_mem_adjointGroup 𝔤 (s • ξ) hsξ
    have hy_mem : (fun k => (u : Module.End ℂ 𝔤) (y.1 k)) ∈ loopSpace 𝔤 n₀ :=
      adjointGroup_maps_zariskiClosure 𝔤 n₀ hu y.2
    have hq_val : evalLoop 𝔤 (fun k => (u : Module.End ℂ 𝔤) (y.1 k)) q = 0 := by
      have := congr_fun hq ⟨_, hy_mem⟩
      simpa [evalOnXO] using this
    have hu_eq : (fun k => (u : Module.End ℂ 𝔤) (y.1 k)) =
        (fun k => expNil 𝔤 (s • LieAlgebra.ad ℂ 𝔤 ξ) (y.1 k)) := by
      ext k
      simp [u, expNilUnit, map_smul]
    rw [hu_eq, htaylor s y.1] at hq_val
    have hPeval : P.eval s =
        ∑ r ∈ Finset.range (N + 2),
          ((Nat.factorial r : ℂ)⁻¹ * evalLoop 𝔤 y.1 (((loopDeriv 𝔤 ξ 0)^[r]) q)) * s ^ r := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact Polynomial.eval_monomial
    rw [hPeval, Finset.sum_range_succ, hNz (N + 1) (by omega), map_zero, mul_zero, zero_mul,
      add_zero, ← hq_val]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hP_zero : P = 0 := by
    by_contra hne
    have hfin : {s : ℂ | P.IsRoot s}.Finite := by
      have hsub : {s : ℂ | P.IsRoot s} ⊆ (P.roots.toFinset : Set ℂ) := by
        intro s _
        simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hP0 s]
      exact (P.roots.toFinset.finite_toSet).subset hsub
    have huniv : {s : ℂ | P.IsRoot s} = Set.univ := by
      ext s; simp [Polynomial.IsRoot, hP0 s]
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  have hc1 : P.coeff 1 = 0 := by rw [hP_zero, Polynomial.coeff_zero]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hc1
  rw [Finset.sum_eq_single 1] at hc1
  · simpa using hc1
  · intro b _ hb; simp [hb]
  · intro h1; exfalso; apply h1; rw [Finset.mem_range]; omega

lemma invariant_under_adjointGroup (n₀ : 𝔤) {f : invariantRing 𝔤 n₀}
    {g : (Module.End ℂ 𝔤)ˣ} (hg : g ∈ adjointGroup 𝔤) (y : loopSpace 𝔤 n₀) :
    f.1.1 ⟨fun k => (g : Module.End ℂ 𝔤) (y.1 k),
      adjointGroup_maps_zariskiClosure 𝔤 n₀ hg y.2⟩ = f.1.1 y := by
  induction hg using Subgroup.closure_induction generalizing y with
  | mem u hu =>
    rcases hu with ⟨ξ, hξ, hu_eq⟩
    rcases f.2 with ⟨p, hp, hdp⟩
    rcases evalLoop_expNil_exists_taylor 𝔤 hξ p with ⟨N, _, htaylor⟩
    have hiter : ∀ r : ℕ, r ≥ 1 → evalOnXO 𝔤 n₀ (((loopDeriv 𝔤 ξ 0)^[r]) p) = 0 := by
      intro r hr
      induction r with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => exact hdp ξ 0
        | succ k =>
          rw [Function.iterate_succ_apply']
          exact evalOnXO_loopDeriv_zero_of_eq_zero 𝔤 n₀ hξ (ih (by omega))
    have h1 : f.1.1 ⟨fun k => (u : Module.End ℂ 𝔤) (y.1 k),
        adjointGroup_maps_zariskiClosure 𝔤 n₀ (Subgroup.subset_closure ⟨ξ, hξ, hu_eq⟩) y.2⟩ =
        evalLoop 𝔤 (fun k => expNil 𝔤 ((1 : ℂ) • LieAlgebra.ad ℂ 𝔤 ξ) (y.1 k)) p := by
      rw [← hp]
      simp [evalOnXO, hu_eq]
    rw [h1, htaylor 1 y.1, Finset.sum_range_succ']
    have hsum0 :
        ∑ r ∈ Finset.range N,
          ((1 : ℂ) ^ (r + 1) * (Nat.factorial (r + 1) : ℂ)⁻¹) *
            evalLoop 𝔤 y.1 (((loopDeriv 𝔤 ξ 0)^[r + 1]) p) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have hr0 : evalLoop 𝔤 y.1 (((loopDeriv 𝔤 ξ 0)^[r + 1]) p) = 0 := by
        have := congr_fun (hiter (r + 1) (by omega)) y
        simpa [evalOnXO] using this
      rw [hr0, mul_zero]
    rw [hsum0, zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, one_mul,
      Function.iterate_zero, id_eq]
    rw [← hp]
    rfl
  | one => rfl
  | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    have hstep := ih₁ ⟨fun k => (g₂ : Module.End ℂ 𝔤) (y.1 k),
      adjointGroup_maps_zariskiClosure 𝔤 n₀ hg₂ y.2⟩
    have hstep2 := ih₂ y
    have heq : (⟨fun k => ((g₁ * g₂ : (Module.End ℂ 𝔤)ˣ) : Module.End ℂ 𝔤) (y.1 k),
        adjointGroup_maps_zariskiClosure 𝔤 n₀ (Subgroup.mul_mem _ hg₁ hg₂) y.2⟩ : loopSpace 𝔤 n₀) =
        ⟨fun k => (g₁ : Module.End ℂ 𝔤) ((g₂ : Module.End ℂ 𝔤) (y.1 k)),
        adjointGroup_maps_zariskiClosure 𝔤 n₀ hg₁
          (adjointGroup_maps_zariskiClosure 𝔤 n₀ hg₂ y.2)⟩ := by
      ext k; rfl
    rw [heq, hstep, hstep2]
  | inv g₁ hg₁ ih₁ =>
    have h := ih₁ ⟨fun k => ((g₁⁻¹ : (Module.End ℂ 𝔤)ˣ) : Module.End ℂ 𝔤) (y.1 k),
      adjointGroup_maps_zariskiClosure 𝔤 n₀ (Subgroup.inv_mem _ hg₁) y.2⟩
    have heq : (⟨fun k => (g₁ : Module.End ℂ 𝔤) (((g₁⁻¹ : (Module.End ℂ 𝔤)ˣ) : Module.End ℂ 𝔤) (y.1 k)),
        adjointGroup_maps_zariskiClosure 𝔤 n₀ hg₁
          (adjointGroup_maps_zariskiClosure 𝔤 n₀ (Subgroup.inv_mem _ hg₁) y.2)⟩ : loopSpace 𝔤 n₀) = y := by
      ext k
      change ((g₁ * g₁⁻¹ : (Module.End ℂ 𝔤)ˣ) : Module.End ℂ 𝔤) (y.1 k) = y.1 k
      simp
    rw [heq] at h
    exact h.symm

end General

/-! ### Section 2: Simplicity of `so (Fin 12) ℂ` and `𝔤₁₂ = skewAdjointMatricesLieSubalgebra B₁₂` -/

section Simplicity

abbrev so12 := LieAlgebra.Orthogonal.so (Fin 12) ℂ

def LMat (i j : Fin 12) : Matrix (Fin 12) (Fin 12) ℂ :=
  Matrix.single i j 1 - Matrix.single j i 1

def L (i j : Fin 12) : so12 :=
  ⟨LMat i j, by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext x y
    simp [LMat, Matrix.single, and_comm]⟩

lemma L_apply (i j x y : Fin 12) :
    (L i j).1 x y = (if i = x ∧ j = y then 1 else 0) - (if j = x ∧ i = y then 1 else 0) := by
  simp [L, LMat, Matrix.single]

lemma bracket_L_apply (A : Matrix (Fin 12) (Fin 12) ℂ) (p q x y : Fin 12) :
    (A * LMat p q - LMat p q * A) x y =
      (if q = y then A x p else 0) - (if p = y then A x q else 0) -
      (if p = x then A q y else 0) + (if q = x then A p y else 0) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, LMat, Matrix.single, Matrix.of_apply]
  have h1 : ∑ k : Fin 12, A x k * ((if p = k ∧ q = y then (1 : ℂ) else 0) -
      (if q = k ∧ p = y then 1 else 0)) =
      (if q = y then A x p else 0) - (if p = y then A x q else 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · by_cases hqy : q = y
      · subst hqy
        simp only [and_true, mul_ite, mul_one, mul_zero, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp
        · intro k _ hkp; simp [Ne.symm hkp]
        · intro h; exact absurd (Finset.mem_univ p) h
      · simp [hqy]
    · by_cases hpy : p = y
      · subst hpy
        simp only [and_true, mul_ite, mul_one, mul_zero, ↓reduceIte]
        rw [Finset.sum_eq_single q]
        · simp
        · intro k _ hkq; simp [Ne.symm hkq]
        · intro h; exact absurd (Finset.mem_univ q) h
      · simp [hpy]
  have h2 : ∑ k : Fin 12, ((if p = x ∧ q = k then (1 : ℂ) else 0) -
      (if q = x ∧ p = k then 1 else 0)) * A k y =
      (if p = x then A q y else 0) - (if q = x then A p y else 0) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · by_cases hpx : p = x
      · subst hpx
        simp only [true_and, ite_mul, one_mul, zero_mul, ↓reduceIte]
        rw [Finset.sum_eq_single q]
        · simp
        · intro k _ hkq; simp [Ne.symm hkq]
        · intro h; exact absurd (Finset.mem_univ q) h
      · simp [hpx]
    · by_cases hqx : q = x
      · subst hqx
        simp only [true_and, ite_mul, one_mul, zero_mul, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp
        · intro k _ hkp; simp [Ne.symm hkp]
        · intro h; exact absurd (Finset.mem_univ p) h
      · simp [hqx]
  rw [h1, h2]
  ring

lemma bracket_L_L (i j k : Fin 12) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅L i j, L j k⁆ = L i k := by
  apply Subtype.ext
  apply Matrix.ext; intro x y
  change (LMat i j * LMat j k - LMat j k * LMat i j) x y = LMat i k x y
  rw [bracket_L_apply]
  simp only [LMat, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
  have hij' : j ≠ i := hij.symm
  have hjk' : k ≠ j := hjk.symm
  have hik' : k ≠ i := hik.symm
  by_cases hix : i = x
  · subst hix
    by_cases hiy : i = y <;> by_cases hjy : j = y <;> by_cases hky : k = y <;>
      simp_all [eq_comm]
  · by_cases hjx : j = x
    · subst hjx
      by_cases hiy : i = y <;> by_cases hjy : j = y <;> by_cases hky : k = y <;>
        simp_all [eq_comm]
    · by_cases hkx : k = x
      · subst hkx
        by_cases hiy : i = y <;> by_cases hjy : j = y <;> by_cases hky : k = y <;>
          simp_all [eq_comm]
      · by_cases hiy : i = y <;> by_cases hjy : j = y <;> by_cases hky : k = y <;>
          simp_all [eq_comm]

lemma fourfold_bracket_so12 (A : so12) (a b c d e : Fin 12)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ⁅⁅⁅⁅A, L b c⁆, L c d⁆, L d e⁆, L a b⁆ = A.1 a b • L b e := by
  have hskew : ∀ u v : Fin 12, A.1 v u = -A.1 u v := by
    intro u v
    have h := congr_fun (congr_fun ((LieAlgebra.Orthogonal.mem_so (Fin 12) ℂ A.1).mp A.2) u) v
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact h
  have hdiag : ∀ u : Fin 12, A.1 u u = 0 := by
    intro u
    have h : (2 : ℂ) * A.1 u u = 0 := by linear_combination hskew u u
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  set B1 := A.1 * LMat b c - LMat b c * A.1
  set B2 := B1 * LMat c d - LMat c d * B1
  set B3 := B2 * LMat d e - LMat d e * B2
  have hB2_ea : B2 e a = 0 := by
    rw [show B2 e a = _ from bracket_L_apply B1 c d e a]
    simp [hce, hde, Ne.symm hac, Ne.symm had]
  have hB2_eb : B2 e b = 0 := by
    rw [show B2 e b = _ from bracket_L_apply B1 c d e b]
    simp [hce, hde, Ne.symm hbc, Ne.symm hbd]
  have hB2_be : B2 b e = 0 := by
    rw [show B2 b e = _ from bracket_L_apply B1 c d b e]
    simp [hce, hde, Ne.symm hbc, Ne.symm hbd]
  have hB2_ae : B2 a e = 0 := by
    rw [show B2 a e = _ from bracket_L_apply B1 c d a e]
    simp [hce, hde, Ne.symm hac, Ne.symm had]
  have hB2_da : B2 d a = -A.1 a b := by
    rw [show B2 d a = _ from bracket_L_apply B1 c d d a]
    simp only [hcd, Ne.symm had, Ne.symm hac, ↓reduceIte, sub_zero, zero_add]
    rw [show B1 c a = _ from bracket_L_apply A.1 b c c a]
    simp [hbc, Ne.symm hab, Ne.symm hac, hskew a b]
  have hB2_db : B2 d b = 0 := by
    rw [show B2 d b = _ from bracket_L_apply B1 c d d b]
    simp only [hcd, Ne.symm hbd, Ne.symm hbc, ↓reduceIte, sub_zero, zero_add]
    rw [show B1 c b = _ from bracket_L_apply A.1 b c c b]
    simp [hbc, Ne.symm hbc, hdiag b, hdiag c]
  have hB2_bd : B2 b d = 0 := by
    rw [show B2 b d = _ from bracket_L_apply B1 c d b d]
    simp only [hcd, Ne.symm hbd, Ne.symm hbc, ↓reduceIte, sub_zero, add_zero]
    rw [show B1 b c = _ from bracket_L_apply A.1 b c b c]
    simp [hbc, Ne.symm hbc, hdiag b, hdiag c]
  have hB2_ad : B2 a d = A.1 a b := by
    rw [show B2 a d = _ from bracket_L_apply B1 c d a d]
    simp only [hcd, Ne.symm had, Ne.symm hac, ↓reduceIte, sub_zero, add_zero]
    rw [show B1 a c = _ from bracket_L_apply A.1 b c a c]
    simp [hbc, Ne.symm hab, Ne.symm hac]
  apply Subtype.ext
  apply Matrix.ext; intro x y
  change (B3 * LMat a b - LMat a b * B3) x y = A.1 a b * LMat b e x y
  rw [bracket_L_apply]
  have hB3_xa : B3 x a = if e = x then -A.1 a b else 0 := by
    rw [show B3 x a = _ from bracket_L_apply B2 d e x a]
    simp [Ne.symm hae, Ne.symm had, hB2_ea, hB2_da]
  have hB3_xb : B3 x b = 0 := by
    rw [show B3 x b = _ from bracket_L_apply B2 d e x b]
    simp [Ne.symm hbe, Ne.symm hbd, hB2_eb, hB2_db]
  have hB3_by : B3 b y = 0 := by
    rw [show B3 b y = _ from bracket_L_apply B2 d e b y]
    simp [Ne.symm hbe, Ne.symm hbd, hB2_bd, hB2_be]
  have hB3_ay : B3 a y = if e = y then A.1 a b else 0 := by
    rw [show B3 a y = _ from bracket_L_apply B2 d e a y]
    simp [Ne.symm hae, Ne.symm had, hB2_ad, hB2_ae]
  rw [hB3_xa, hB3_xb, hB3_by, hB3_ay]
  simp only [LMat, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
  clear hskew hdiag
  by_cases hbx : b = x
  · subst hbx
    by_cases hey : e = y
    · subst hey; simp [hbe, Ne.symm hbe]
    · simp [Ne.symm hbe, hey]
  · by_cases hex : e = x
    · subst hex
      by_cases hby : b = y
      · subst hby; simp [hbe, Ne.symm hbe]
      · simp [hbe, hby]
    · simp [hbx, hex]

lemma L_neg_swap (i j : Fin 12) : L j i = -L i j := by
  apply Subtype.ext
  apply Matrix.ext; intro x y
  simp [L_apply]

lemma so12_eq_sum_L (A : so12) :
    A = ((2 : ℂ)⁻¹) • ∑ i : Fin 12, ∑ j : Fin 12, A.1 i j • L i j := by
  have hskew : ∀ u v : Fin 12, A.1 v u = -A.1 u v := by
    intro u v
    have h := congr_fun (congr_fun ((LieAlgebra.Orthogonal.mem_so (Fin 12) ℂ A.1).mp A.2) u) v
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    exact h
  apply Subtype.ext
  apply Matrix.ext; intro x y
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Matrix.smul_apply,
    Matrix.sum_apply, L_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin 12, ∑ j : Fin 12, (if i = x ∧ j = y then A.1 i j else 0) = A.1 x y := by
    rw [Finset.sum_eq_single x]
    · simp only [true_and]
      rw [Finset.sum_eq_single y]
      · simp
      · intro j _ hjy; simp [hjy]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro i _ hix; simp [hix]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have h2 : ∑ i : Fin 12, ∑ j : Fin 12, (if j = x ∧ i = y then A.1 i j else 0) = A.1 y x := by
    rw [Finset.sum_eq_single y]
    · simp only [and_true]
      rw [Finset.sum_eq_single x]
      · simp
      · intro j _ hjx; simp [hjx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro i _ hiy; simp [hiy]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  rw [h1, h2, hskew x y]
  ring

lemma exists_three_distinct (a b : Fin 12) (hab : a ≠ b) :
    ∃ c d e : Fin 12,
      a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  have hcard : 3 ≤ (Finset.univ.erase a |>.erase b).card := by
    have h1 : (Finset.univ.erase a |>.erase b).card ≥ 12 - 2 := by
      have : (Finset.univ : Finset (Fin 12)).card = 12 := by decide
      have ha : (Finset.univ.erase a).card = 11 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), this]
      have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb, ha]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  rw [Finset.card_eq_three] at hs_card
  rcases hs_card with ⟨c, d, e, hcd, hce, hde, rfl⟩
  have hmem : ∀ z ∈ ({c, d, e} : Finset (Fin 12)), z ≠ b ∧ z ≠ a := by
    intro z hz
    have := hs_sub hz
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at this
    exact this
  have hc := hmem c (by simp)
  have hd := hmem d (by simp)
  have he := hmem e (by simp)
  exact ⟨c, d, e, hc.2.symm, hd.2.symm, he.2.symm, hc.1.symm, hd.1.symm, he.1.symm, hcd, hce, hde⟩

lemma so12_isSimple : LieAlgebra.IsSimple ℂ so12 where
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      have hne : ∃ A ∈ I, A ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext A
        simp only [LieSubmodule.mem_bot]
        exact ⟨h A, fun h0 => h0.symm ▸ I.zero_mem⟩
      rcases hne with ⟨A, hAI, hA0⟩
      have hentry : ∃ a b : Fin 12, A.1 a b ≠ 0 := by
        by_contra h
        push Not at h
        apply hA0
        apply Subtype.ext
        ext a b
        exact h a b
      rcases hentry with ⟨a, b, hab_nz⟩
      have hab : a ≠ b := by
        intro heq
        subst heq
        have h := congr_fun (congr_fun ((LieAlgebra.Orthogonal.mem_so (Fin 12) ℂ A.1).mp A.2) a) a
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        have : A.1 a a = 0 := by
          have : (2 : ℂ) * A.1 a a = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        exact hab_nz this
      have hlie_r : ∀ {X : so12} (Y : so12), X ∈ I → ⁅X, Y⁆ ∈ I := by
        intro X Y hX
        rw [← lie_skew X Y]
        exact I.neg_mem (I.lie_mem hX)
      obtain ⟨c, d, e, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde⟩ :=
        exists_three_distinct a b hab
      have hLbe : L b e ∈ I := by
        have h1 : ⁅⁅⁅⁅A, L b c⁆, L c d⁆, L d e⁆, L a b⁆ ∈ I :=
          hlie_r _ (hlie_r _ (hlie_r _ (hlie_r _ hAI)))
        rw [fourfold_bracket_so12 A a b c d e hab hac had hae hbc hbd hbe hcd hce hde] at h1
        have h2 := I.smul_mem (A.1 a b)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hab_nz, one_smul] at h2
      have hL_all : ∀ p q : Fin 12, L p q ∈ I := by
        have hstep : ∀ {u v w : Fin 12}, u ≠ v → v ≠ w → u ≠ w → L u v ∈ I → L u w ∈ I := by
          intro u v w huv hvw huw hmem
          rw [← bracket_L_L u v w huv hvw huw]
          exact hlie_r _ hmem
        have hL_from_b : ∀ w : Fin 12, L b w ∈ I := by
          intro w
          by_cases hwb : w = b
          · subst hwb
            have : L w w = 0 := by apply Subtype.ext; ext x y; simp [L_apply]
            rw [this]; exact I.zero_mem
          · by_cases hwe : w = e
            · exact hwe ▸ hLbe
            · exact hstep hbe (Ne.symm hwe) (Ne.symm hwb) hLbe
        intro p q
        by_cases hpq : p = q
        · subst hpq
          have : L p p = 0 := by apply Subtype.ext; ext x y; simp [L_apply]
          rw [this]; exact I.zero_mem
        · by_cases hpb : p = b
          · exact hpb ▸ hL_from_b q
          · by_cases hqb : q = b
            · subst hqb
              rw [L_neg_swap q p]
              exact I.neg_mem (hL_from_b p)
            · have hLpb : L p b ∈ I := by
                rw [L_neg_swap b p]
                exact I.neg_mem (hL_from_b p)
              exact hstep hpb (Ne.symm hqb) hpq hLpb
      rw [eq_top_iff]
      intro X _
      rw [so12_eq_sum_L X]
      apply I.smul_mem
      apply I.sum_mem
      intro i _
      apply I.sum_mem
      intro j _
      exact I.smul_mem _ (hL_all i j)
  non_abelian := by
    intro h
    have h0 : ⁅L 0 1, L 1 2⁆ = 0 := h.trivial (L 0 1) (L 1 2)
    rw [bracket_L_L 0 1 2 (by decide) (by decide) (by decide)] at h0
    have h1 := congr_fun (congr_fun (congr_arg Subtype.val h0) 0) 2
    simp [L_apply] at h1

def B₁₂ : Matrix (Fin 12) (Fin 12) ℂ := BZ.map (algebraMap ℤ ℂ)

lemma map_zero_int : (0 : Matrix (Fin 12) (Fin 12) ℤ).map (algebraMap ℤ ℂ) = 0 := by
  ext i j; simp

lemma map_one_int : (1 : Matrix (Fin 12) (Fin 12) ℤ).map (algebraMap ℤ ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

lemma map_zsmul_int (c : ℤ) (M : Matrix (Fin 12) (Fin 12) ℤ) :
    (c • M).map (algebraMap ℤ ℂ) = (c : ℂ) • M.map (algebraMap ℤ ℂ) := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply]
  simp

lemma B₁₂_mul_B₁₂ : B₁₂ * B₁₂ = 1 := by
  rw [B₁₂, ← Matrix.map_mul, BZ_mul_BZ, map_one_int]

lemma B₁₂_transpose : B₁₂ᵀ = B₁₂ := by
  simp only [B₁₂, ← Matrix.transpose_map, BZ_transpose]

def gaussToComplex : GaussianInt →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' z w := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg,
      neg_one_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' z w := by
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Int.cast_add]
    ring

def P₁₂ : Matrix (Fin 12) (Fin 12) ℂ := PG.map gaussToComplex

lemma BG_map_eq_B₁₂ : BG.map gaussToComplex = B₁₂ := by
  rw [BG_eq_BZ_cast]
  ext i j
  simp [B₁₂, gaussToComplex]

lemma P₁₂_transform : P₁₂ᵀ * B₁₂ * P₁₂ = (2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) := by
  rw [← BG_map_eq_B₁₂, P₁₂, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
    PG_transform]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [gaussToComplex]
  · simp [hij, gaussToComplex]

lemma P₁₂_right_transform : P₁₂ * (P₁₂ᵀ * B₁₂) = (2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) := by
  rw [← BG_map_eq_B₁₂, P₁₂, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
    PG_right_transform]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [gaussToComplex]
  · simp [hij, gaussToComplex]

abbrev 𝔤₁₂ : Type := skewAdjointMatricesLieSubalgebra B₁₂

def 𝔤₁₂EquivSo12 : 𝔤₁₂ ≃ₗ⁅ℂ⁆ so12 := by
  have hPinv : Invertible P₁₂ := by
    have hleft : ((2 : ℂ)⁻¹ • (P₁₂ᵀ * B₁₂)) * P₁₂ = 1 := by
      rw [Matrix.smul_mul, P₁₂_transform, smul_smul]
      norm_num
    have hright : P₁₂ * ((2 : ℂ)⁻¹ • (P₁₂ᵀ * B₁₂)) = 1 := by
      rw [Matrix.mul_smul, P₁₂_right_transform, smul_smul]
      norm_num
    exact ⟨((2 : ℂ)⁻¹) • (P₁₂ᵀ * B₁₂), hleft, hright⟩
  have h1 := skewAdjointMatricesLieSubalgebraEquiv B₁₂ P₁₂ hPinv
  rw [P₁₂_transform] at h1
  have hiff : ∀ A : Matrix (Fin 12) (Fin 12) ℂ,
      A ∈ skewAdjointMatricesLieSubalgebra ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ)) ↔ A ∈ so12 := by
    intro A
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, LieAlgebra.Orthogonal.mem_so,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg]
    constructor
    · intro h
      have h2 : (2 : ℂ) • Aᵀ = (2 : ℂ) • (-A) := by simpa using h
      exact smul_right_injective (Matrix (Fin 12) (Fin 12) ℂ) (by norm_num : (2 : ℂ) ≠ 0) h2
    · intro h
      simp [h]
  exact h1.trans
    { toFun := fun A => ⟨A.1, (hiff A.1).mp A.2⟩
      invFun := fun A => ⟨A.1, (hiff A.1).mpr A.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := by intro x y; apply Subtype.ext; rfl }

lemma isSimple_of_lieEquiv {L₁ L₂ : Type} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (h₂ : LieAlgebra.IsSimple ℂ L₂) :
    LieAlgebra.IsSimple ℂ L₁ := by
  refine ⟨?_, ?_⟩
  · intro I
    let J : LieIdeal ℂ L₂ := LieIdeal.comap e.symm.toLieHom I
    have hJ : J = ⊥ ∨ J = ⊤ := h₂.eq_bot_or_eq_top J
    rcases hJ with hbot | htop
    · left
      ext x
      simp only [LieSubmodule.mem_bot]
      constructor
      · intro hx
        have hmem : e x ∈ J := by
          rw [LieIdeal.mem_comap]
          simpa using hx
        rw [hbot, LieSubmodule.mem_bot] at hmem
        exact e.injective (hmem.trans (map_zero e).symm)
      · rintro rfl; exact I.zero_mem
    · right
      rw [eq_top_iff]
      intro x _
      have hmem : e x ∈ J := by rw [htop]; trivial
      rw [LieIdeal.mem_comap] at hmem
      simpa using hmem
  · intro hab
    apply h₂.non_abelian
    refine ⟨fun x y => ?_⟩
    have h0 : ⁅e.symm x, e.symm y⁆ = 0 := hab.trivial (e.symm x) (e.symm y)
    have h1 := congr_arg e h0
    rw [e.map_lie, map_zero, e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1

lemma 𝔤₁₂_isSimple : LieAlgebra.IsSimple ℂ 𝔤₁₂ :=
  isSimple_of_lieEquiv 𝔤₁₂EquivSo12 so12_isSimple

end Simplicity

/-! ### Section 3: Explicit nilpotent orbit `[3, 3, 2, 2, 1, 1]` and sign-flipping element `g` -/

section CounterexampleData

def gSign (i : Fin 12) : ℂ :=
  if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 10 then -1 else 1

def n₀Mat : Matrix (Fin 12) (Fin 12) ℂ := n₀Z.map (algebraMap ℤ ℂ)
def E2Mat : Matrix (Fin 12) (Fin 12) ℂ := E2Z.map (algebraMap ℤ ℂ)
def EMat : Matrix (Fin 12) (Fin 12) ℂ := (2 : ℂ)⁻¹ • E2Mat
def FMat : Matrix (Fin 12) (Fin 12) ℂ := FZ.map (algebraMap ℤ ℂ)
def gMat : Matrix (Fin 12) (Fin 12) ℂ := gZ.map (algebraMap ℤ ℂ)

lemma mem_𝔤₁₂_of_int (M : Matrix (Fin 12) (Fin 12) ℤ) (h : Mᵀ * BZ = -BZ * M) :
    M.map (algebraMap ℤ ℂ) ∈ skewAdjointMatricesLieSubalgebra B₁₂ := by
  simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
    Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, B₁₂, ← Matrix.transpose_map, ← Matrix.map_mul,
    Matrix.mul_neg]
  rw [h, Matrix.neg_mul]
  ext i j
  simp

def n₀ : 𝔤₁₂ := ⟨n₀Mat, mem_𝔤₁₂_of_int n₀Z n₀Z_skew⟩
def E_elt : 𝔤₁₂ := ⟨EMat, Submodule.smul_mem _ (2 : ℂ)⁻¹ (mem_𝔤₁₂_of_int E2Z E2Z_skew)⟩
def F_elt : 𝔤₁₂ := ⟨FMat, mem_𝔤₁₂_of_int FZ FZ_skew⟩

lemma n₀Mat_cube : n₀Mat ^ 3 = 0 := by
  rw [n₀Mat, ← Matrix.map_pow, n₀Z_cube, map_zero_int]

lemma EMat_sq : EMat ^ 2 = 0 := by
  have h2 : E2Mat ^ 2 = 0 := by rw [E2Mat, ← Matrix.map_pow, E2Z_sq, map_zero_int]
  rw [EMat, smul_pow, h2, smul_zero]

lemma FMat_sq : FMat ^ 2 = 0 := by
  rw [FMat, ← Matrix.map_pow, FZ_sq, map_zero_int]

lemma map_add_int (A B : Matrix (Fin 12) (Fin 12) ℤ) :
    (A + B).map (algebraMap ℤ ℂ) = A.map (algebraMap ℤ ℂ) + B.map (algebraMap ℤ ℂ) := by
  ext i j; simp

lemma map_sub_int (A B : Matrix (Fin 12) (Fin 12) ℤ) :
    (A - B).map (algebraMap ℤ ℂ) = A.map (algebraMap ℤ ℂ) - B.map (algebraMap ℤ ℂ) := by
  ext i j; simp

lemma gMat_eq_exp : ((1 + EMat) * (1 - FMat) * (1 + EMat)) ^ 2 = gMat := by
  have hscale : (1 + EMat) = (2 : ℂ)⁻¹ • ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) + E2Mat) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]; rfl
  have hint : (((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) + E2Mat) * (1 - FMat) *
      ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) + E2Mat)) ^ 2 = (16 : ℂ) • gMat := by
    have hcast :
        (((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) + E2Z) * (1 - FZ) *
          ((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) + E2Z)).map (algebraMap ℤ ℂ) =
        ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) + E2Mat) * (1 - FMat) *
          ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) + E2Mat) := by
      simp only [Matrix.map_mul, map_add_int, map_sub_int, map_zsmul_int, map_one_int,
        Int.cast_ofNat, E2Mat, FMat]
    rw [← hcast, ← Matrix.map_pow, gZ_eq_exp, map_zsmul_int]
    simp [gMat]
  rw [hscale, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, hint,
    smul_smul]
  norm_num

lemma gMat_inv_eq_exp : ((1 - EMat) * (1 + FMat) * (1 - EMat)) ^ 2 = gMat := by
  have hscale : (1 - EMat) = (2 : ℂ)⁻¹ • ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) - E2Mat) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]; rfl
  have hint : (((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) - E2Mat) * (1 + FMat) *
      ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) - E2Mat)) ^ 2 = (16 : ℂ) • gMat := by
    have hcast :
        (((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) - E2Z) * (1 + FZ) *
          ((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) - E2Z)).map (algebraMap ℤ ℂ) =
        ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) - E2Mat) * (1 + FMat) *
          ((2 : ℂ) • (1 : Matrix (Fin 12) (Fin 12) ℂ) - E2Mat) := by
      simp only [Matrix.map_mul, map_add_int, map_sub_int, map_zsmul_int, map_one_int,
        Int.cast_ofNat, E2Mat, FMat]
    rw [← hcast, ← Matrix.map_pow, gZ_inv_eq_exp, map_zsmul_int]
    simp [gMat]
  rw [hscale, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_pow, hint,
    smul_smul]
  norm_num

lemma gMat_mul_gMat : gMat * gMat = 1 := by
  rw [gMat, ← Matrix.map_mul, gZ_mul_gZ, map_one_int]

lemma gMat_comm_B₁₂ : gMat * B₁₂ = B₁₂ * gMat := by
  rw [gMat, B₁₂, ← Matrix.map_mul, ← Matrix.map_mul, gZ_comm_BZ]

lemma gMat_conj_n₀Mat : gMat * n₀Mat * gMat = n₀Mat := by
  rw [gMat, n₀Mat, ← Matrix.map_mul, ← Matrix.map_mul, gZ_conj_n₀Z]

lemma gMat_apply (i j : Fin 12) : gMat i j = if i = j then gSign i else 0 := by
  simp only [gMat, Matrix.map_apply, gZ, Matrix.of_apply, gSign]
  split_ifs <;> simp

lemma ad_pow_five_eq_zero_of_cube {A : 𝔤₁₂} (hA : A.1 ^ 3 = 0) :
    (LieAlgebra.ad ℂ 𝔤₁₂ A) ^ 5 = 0 := by
  apply LinearMap.ext; intro Y; apply Subtype.ext
  have h1 : ∀ X : 𝔤₁₂, (LieAlgebra.ad ℂ 𝔤₁₂ A X).1 = A.1 * X.1 - X.1 * A.1 := fun _ => rfl
  change (((LieAlgebra.ad ℂ 𝔤₁₂ A) ^ 5) Y).1 = 0
  have hstep : (((LieAlgebra.ad ℂ 𝔤₁₂ A) ^ 5) Y).1 =
      A.1 ^ 5 * Y.1 - 5 • (A.1 ^ 4 * Y.1 * A.1) + 10 • (A.1 ^ 3 * Y.1 * A.1 ^ 2) -
      10 • (A.1 ^ 2 * Y.1 * A.1 ^ 3) + 5 • (A.1 * Y.1 * A.1 ^ 4) - Y.1 * A.1 ^ 5 := by
    simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply, h1]
    noncomm_ring
  rw [hstep]
  have h4 : A.1 ^ 4 = 0 := by rw [pow_succ, hA, zero_mul]
  have h5 : A.1 ^ 5 = 0 := by rw [pow_succ, h4, zero_mul]
  simp [hA, h4, h5]

lemma ad_pow_three_eq_zero_of_sq {A : 𝔤₁₂} (hA : A.1 ^ 2 = 0) :
    (LieAlgebra.ad ℂ 𝔤₁₂ A) ^ 3 = 0 := by
  apply LinearMap.ext; intro Y; apply Subtype.ext
  have h1 : ∀ X : 𝔤₁₂, (LieAlgebra.ad ℂ 𝔤₁₂ A X).1 = A.1 * X.1 - X.1 * A.1 := fun _ => rfl
  change (((LieAlgebra.ad ℂ 𝔤₁₂ A) ^ 3) Y).1 = 0
  have hstep : (((LieAlgebra.ad ℂ 𝔤₁₂ A) ^ 3) Y).1 =
      A.1 ^ 3 * Y.1 - 3 • (A.1 ^ 2 * Y.1 * A.1) + 3 • (A.1 * Y.1 * A.1 ^ 2) - Y.1 * A.1 ^ 3 := by
    simp only [pow_succ, pow_zero, Module.End.mul_apply, Module.End.one_apply, h1]
    noncomm_ring
  rw [hstep]
  have h3 : A.1 ^ 3 = 0 := by rw [pow_succ, hA, zero_mul]
  simp [hA, h3]

lemma n₀_isNilpotent : IsNilpotent (LieAlgebra.ad ℂ 𝔤₁₂ n₀) :=
  ⟨5, ad_pow_five_eq_zero_of_cube n₀Mat_cube⟩

lemma E_isNilpotent : IsNilpotent (LieAlgebra.ad ℂ 𝔤₁₂ E_elt) :=
  ⟨3, ad_pow_three_eq_zero_of_sq EMat_sq⟩

lemma negF_isNilpotent : IsNilpotent (LieAlgebra.ad ℂ 𝔤₁₂ (-F_elt)) :=
  ⟨3, ad_pow_three_eq_zero_of_sq (by change (-FMat) ^ 2 = 0; rw [neg_sq]; exact FMat_sq)⟩

lemma finrank_𝔤₁₂_ge_three : 3 ≤ Module.finrank ℂ 𝔤₁₂ := by
  have h : Module.finrank ℂ 𝔤₁₂ = Module.finrank ℂ so12 := 𝔤₁₂EquivSo12.toLinearEquiv.finrank_eq
  rw [h]
  have hli : LinearIndependent ℂ (fun k : Fin 3 =>
      match k with | 0 => L 0 1 | 1 => L 0 2 | 2 => L 0 3) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congr_arg Subtype.val hc
    fin_cases k
    · have := congr_fun (congr_fun h0 0) 1; simpa [Fin.sum_univ_three, L_apply] using this
    · have := congr_fun (congr_fun h0 0) 2; simpa [Fin.sum_univ_three, L_apply] using this
    · have := congr_fun (congr_fun h0 0) 3; simpa [Fin.sum_univ_three, L_apply] using this
  simpa using hli.fintype_card_le_finrank

lemma expNil_ad_of_sq_zero {A : 𝔤₁₂} (hA : A.1 ^ 2 = 0) (Y : 𝔤₁₂) :
    (expNil 𝔤₁₂ (LieAlgebra.ad ℂ 𝔤₁₂ A) Y).1 = (1 + A.1) * Y.1 * (1 - A.1) := by
  have h3 : (LieAlgebra.ad ℂ 𝔤₁₂ A) ^ 3 = 0 := ad_pow_three_eq_zero_of_sq hA
  have hge3 : ∀ k ≥ 3, (LieAlgebra.ad ℂ 𝔤₁₂ A) ^ k = 0 := by
    intro k hk
    rw [← Nat.add_sub_of_le hk, pow_add, h3, zero_mul]
  have hexp : expNil 𝔤₁₂ (LieAlgebra.ad ℂ 𝔤₁₂ A) =
      ∑ k ∈ Finset.range 3, ((Nat.factorial k : ℂ)⁻¹) • ((LieAlgebra.ad ℂ 𝔤₁₂ A) ^ k) := by
    unfold expNil
    symm
    apply Finset.sum_subset (Finset.range_mono (by have := finrank_𝔤₁₂_ge_three; omega))
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [hge3 k (by omega), smul_zero]
  rw [hexp]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    LinearMap.add_apply, LinearMap.smul_apply, pow_zero, pow_one, pow_two,
    Module.End.one_apply, Module.End.mul_apply, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul]
  change Y.1 + (A.1 * Y.1 - Y.1 * A.1) +
      (2 : ℂ)⁻¹ • (A.1 * (A.1 * Y.1 - Y.1 * A.1) - (A.1 * Y.1 - Y.1 * A.1) * A.1) =
    (1 + A.1) * Y.1 * (1 - A.1)
  have hsq : A.1 * A.1 = 0 := by simpa [sq] using hA
  have hmid : A.1 * (A.1 * Y.1 - Y.1 * A.1) - (A.1 * Y.1 - Y.1 * A.1) * A.1 =
      (-2 : ℂ) • (A.1 * Y.1 * A.1) := by
    calc A.1 * (A.1 * Y.1 - Y.1 * A.1) - (A.1 * Y.1 - Y.1 * A.1) * A.1
        = (A.1 * A.1) * Y.1 - A.1 * Y.1 * A.1 - A.1 * Y.1 * A.1 + Y.1 * (A.1 * A.1) := by noncomm_ring
      _ = -(A.1 * Y.1 * A.1) - A.1 * Y.1 * A.1 := by rw [hsq]; simp
      _ = (-2 : ℂ) • (A.1 * Y.1 * A.1) := by
          ext i j; simp; ring
  rw [hmid, smul_smul]
  have h2 : (2 : ℂ)⁻¹ * (-2 : ℂ) = -1 := by norm_num
  rw [h2, neg_one_smul]
  noncomm_ring

noncomputable def gUnit : (Module.End ℂ 𝔤₁₂)ˣ :=
  ((expNilUnit 𝔤₁₂ E_elt E_isNilpotent) *
   (expNilUnit 𝔤₁₂ (-F_elt) negF_isNilpotent) *
   (expNilUnit 𝔤₁₂ E_elt E_isNilpotent)) ^ 2

lemma gUnit_mem_adjointGroup : gUnit ∈ adjointGroup 𝔤₁₂ := by
  apply Subgroup.pow_mem
  apply Subgroup.mul_mem
  · apply Subgroup.mul_mem
    · exact expNilUnit_mem_adjointGroup 𝔤₁₂ E_elt E_isNilpotent
    · exact expNilUnit_mem_adjointGroup 𝔤₁₂ (-F_elt) negF_isNilpotent
  · exact expNilUnit_mem_adjointGroup 𝔤₁₂ E_elt E_isNilpotent

lemma neg_F_elt_val : (-F_elt : 𝔤₁₂).1 = -FMat := rfl

lemma gUnit_apply (Y : 𝔤₁₂) : ((gUnit : Module.End ℂ 𝔤₁₂) Y).1 = gMat * Y.1 * gMat := by
  have hE : ∀ Z : 𝔤₁₂, ((expNilUnit 𝔤₁₂ E_elt E_isNilpotent : Module.End ℂ 𝔤₁₂) Z).1 =
      (1 + EMat) * Z.1 * (1 - EMat) := fun Z =>
    expNil_ad_of_sq_zero (A := E_elt) EMat_sq Z
  have hFsq : (-F_elt : 𝔤₁₂).1 ^ 2 = 0 := by
    rw [neg_F_elt_val, neg_sq]; exact FMat_sq
  have hF : ∀ Z : 𝔤₁₂, ((expNilUnit 𝔤₁₂ (-F_elt) negF_isNilpotent : Module.End ℂ 𝔤₁₂) Z).1 =
      (1 - FMat) * Z.1 * (1 + FMat) := by
    intro Z
    have h := expNil_ad_of_sq_zero (A := -F_elt) hFsq Z
    rw [neg_F_elt_val, sub_neg_eq_add, ← sub_eq_add_neg] at h
    exact h
  have hw : ∀ Z : 𝔤₁₂,
      (((expNilUnit 𝔤₁₂ E_elt E_isNilpotent * expNilUnit 𝔤₁₂ (-F_elt) negF_isNilpotent *
        expNilUnit 𝔤₁₂ E_elt E_isNilpotent : (Module.End ℂ 𝔤₁₂)ˣ) : Module.End ℂ 𝔤₁₂) Z).1 =
      ((1 + EMat) * (1 - FMat) * (1 + EMat)) * Z.1 * ((1 - EMat) * (1 + FMat) * (1 - EMat)) := by
    intro Z
    simp only [Units.val_mul, Module.End.mul_apply, hE, hF]
    simp only [Matrix.mul_assoc]
  have hstep : ((gUnit : Module.End ℂ 𝔤₁₂) Y).1 =
      (((1 + EMat) * (1 - FMat) * (1 + EMat)) ^ 2) * Y.1 *
      (((1 - EMat) * (1 + FMat) * (1 - EMat)) ^ 2) := by
    unfold gUnit
    rw [sq, Units.val_mul, Module.End.mul_apply, hw, hw]
    simp only [sq, Matrix.mul_assoc]
  rw [hstep, gMat_eq_exp, gMat_inv_eq_exp]

lemma gUnit_fix_n₀ : (gUnit : Module.End ℂ 𝔤₁₂) n₀ = n₀ := by
  apply Subtype.ext
  rw [gUnit_apply]
  exact gMat_conj_n₀Mat

end CounterexampleData

/-! ### Section 4: Constructing the three invariants `C_6, C_8, C_10` in `negativeInvariantRing` -/

section Invariants

abbrev AP := AmbientPoly 𝔤₁₂

noncomputable def YMat (k : ℕ) : Matrix (Fin 12) (Fin 12) AP := Matrix.of fun i j =>
  ∑ l : Fin (Module.finrank ℂ 𝔤₁₂),
    ((Module.finBasis ℂ 𝔤₁₂ l).1 i j) • MvPolynomial.X (k, l)

lemma evalLoop_YMat (y : ℕ → 𝔤₁₂) (k : ℕ) (i j : Fin 12) :
    evalLoop 𝔤₁₂ y (YMat k i j) = (y k).1 i j := by
  simp only [YMat, Matrix.of_apply, map_sum, map_smul, evalLoop, MvPolynomial.aeval_X, smul_eq_mul]
  set b := Module.finBasis ℂ 𝔤₁₂
  have hy : (∑ l : Fin (Module.finrank ℂ 𝔤₁₂), (b.repr (y k) l) • b l) = y k := b.sum_repr (y k)
  have h := congr_fun (congr_fun (congr_arg Subtype.val hy) i) j
  rw [← h]
  have hcoe : ((∑ l : Fin (Module.finrank ℂ 𝔤₁₂), (b.repr (y k) l) • b l : 𝔤₁₂) :
      Matrix (Fin 12) (Fin 12) ℂ) i j =
      ∑ l : Fin (Module.finrank ℂ 𝔤₁₂), (b.repr (y k) l) * (b l).1 i j := by
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
  rw [hcoe]
  refine Finset.sum_congr rfl fun l _ => mul_comm _ _

lemma loopDeriv_YMat (ξ : 𝔤₁₂) (s k : ℕ) (i j : Fin 12) :
    loopDeriv 𝔤₁₂ ξ s (YMat k i j) =
      if s ≤ k then
        (ξ.1.map (MvPolynomial.C : ℂ → AP) * YMat (k - s) -
          YMat (k - s) * ξ.1.map (MvPolynomial.C : ℂ → AP)) i j
      else 0 := by
  by_cases hsk : s ≤ k
  · simp only [hsk, ↓reduceIte, YMat, Matrix.of_apply, map_sum, Derivation.map_smul, loopDeriv,
      MvPolynomial.mkDerivation_X, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
    have hcomm : ∀ m : Fin (Module.finrank ℂ 𝔤₁₂),
        ∑ l : Fin (Module.finrank ℂ 𝔤₁₂),
          ((Module.finBasis ℂ 𝔤₁₂ l).1 i j *
            (Module.finBasis ℂ 𝔤₁₂).repr ⁅ξ, Module.finBasis ℂ 𝔤₁₂ m⁆ l) •
            (MvPolynomial.X (k - s, m) : AP) =
        ((ξ.1 * (Module.finBasis ℂ 𝔤₁₂ m).1 - (Module.finBasis ℂ 𝔤₁₂ m).1 * ξ.1) i j) •
          (MvPolynomial.X (k - s, m) : AP) := by
      intro m
      rw [← Finset.sum_smul]
      congr 1
      set b := Module.finBasis ℂ 𝔤₁₂
      have hm := b.sum_repr ⁅ξ, b m⁆
      have h := congr_fun (congr_fun (congr_arg Subtype.val hm) i) j
      change _ = (⁅ξ, b m⁆ : 𝔤₁₂).1 i j
      rw [← h]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun l _ => mul_comm _ _
    simp_rw [hcomm]
    simp only [Matrix.sub_apply, Matrix.mul_apply, sub_smul, Finset.sum_sub_distrib,
      Finset.sum_smul, Finset.mul_sum, Finset.sum_mul, MvPolynomial.smul_eq_C_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => ?_
      simp; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => ?_
      simp; ring
  · simp only [hsk, ↓reduceIte, YMat, Matrix.of_apply, map_sum, Derivation.map_smul, loopDeriv,
      MvPolynomial.mkDerivation_X, smul_zero, Finset.sum_const_zero]

def Mps : Matrix (Fin 12) (Fin 12) (PowerSeries AP) :=
  Matrix.of fun i j => PowerSeries.mk (fun k => YMat k i j)

def Pinv (r m : ℕ) : AP :=
  PowerSeries.coeff m ((Mps.charpoly).coeff (12 - r))

/-- Lift a `ℂ`-derivation `D : A → A` to the algebra homomorphism `A → DualNumber A`. -/
def derivToDual {A : Type*} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) :
    A →ₐ[ℂ] DualNumber A where
  toFun p := TrivSqZeroExt.inl p + TrivSqZeroExt.inr (D p)
  map_one' := by simp
  map_mul' p q := by
    simp only [Derivation.leibniz, smul_eq_mul, add_mul, mul_add,
      TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inr_mul_inl,
      TrivSqZeroExt.inr_mul_inr, op_smul_eq_mul, add_zero, TrivSqZeroExt.inr_add]
    rw [mul_comm (D p) q]
    abel
  map_zero' := by simp
  map_add' p q := by
    simp only [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  commutes' c := by
    have h0 : D (algebraMap ℂ A c) = 0 := D.map_algebraMap c
    rw [h0, TrivSqZeroExt.inr_zero, add_zero]
    rfl

lemma charpoly_map_eq_of_conj {R S : Type*} [CommRing R] [CommRing S]
    (M : Matrix (Fin 12) (Fin 12) R) (ψ ψ₀ : R →+* S)
    (U Uinv : Matrix (Fin 12) (Fin 12) S) (hUinvU : Uinv * U = 1)
    (hconj : M.map ψ = U * (M.map ψ₀) * Uinv) :
    (M.charpoly).map ψ = (M.charpoly).map ψ₀ := by
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hconj,
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUinvU, Matrix.one_mul]

lemma snd_coeff_map_eq {R : Type*} [CommRing R] [Algebra ℂ R]
    (D : Derivation ℂ R R) (P : Polynomial (PowerSeries R)) (k m : ℕ)
    (h : P.map (PowerSeries.map (derivToDual D).toRingHom) =
         P.map (PowerSeries.map (TrivSqZeroExt.inlHom R R))) :
    D (PowerSeries.coeff m (P.coeff k)) = 0 := by
  have hcoeff := congr_arg (fun Q => TrivSqZeroExt.snd (PowerSeries.coeff m (Q.coeff k))) h
  simp only [Polynomial.coeff_map, PowerSeries.coeff_map] at hcoeff
  simpa [derivToDual] using hcoeff

lemma loopDeriv_Pinv (ξ : 𝔤₁₂) (s r m : ℕ) :
    loopDeriv 𝔤₁₂ ξ s (Pinv r m) = 0 := by
  set D := loopDeriv 𝔤₁₂ ξ s
  set φ : AP →+* DualNumber AP := (derivToDual D).toRingHom
  set ψ : PowerSeries AP →+* PowerSeries (DualNumber AP) := PowerSeries.map φ
  set ι : AP →+* DualNumber AP := TrivSqZeroExt.inlHom AP AP
  set ψ₀ : PowerSeries AP →+* PowerSeries (DualNumber AP) := PowerSeries.map ι
  let xiEps : Matrix (Fin 12) (Fin 12) (PowerSeries (DualNumber AP)) :=
    Matrix.of fun i j =>
      (PowerSeries.X ^ s) * PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 i j) : AP))
  let U : Matrix (Fin 12) (Fin 12) (PowerSeries (DualNumber AP)) := 1 + xiEps
  let Uinv : Matrix (Fin 12) (Fin 12) (PowerSeries (DualNumber AP)) := 1 - xiEps
  have hxi_sq : xiEps * xiEps = 0 := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.zero_apply, xiEps, Matrix.of_apply]
    apply Finset.sum_eq_zero
    intro k _
    have hmul : PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 i k) : AP)) *
        PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 k j) : AP)) = 0 := by
      rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
    calc (PowerSeries.X ^ s * PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 i k) : AP))) *
          (PowerSeries.X ^ s * PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 k j) : AP)))
        = (PowerSeries.X ^ s * PowerSeries.X ^ s) *
          (PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 i k) : AP)) *
           PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 k j) : AP))) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  have hUinvU : Uinv * U = 1 := by
    calc (1 - xiEps) * (1 + xiEps) = 1 - xiEps * xiEps := by noncomm_ring
      _ = 1 := by rw [hxi_sq, sub_zero]
  have hconj : Mps.map ψ = U * (Mps.map ψ₀) * Uinv := by
    have hexpand : U * (Mps.map ψ₀) * Uinv =
        Mps.map ψ₀ + xiEps * (Mps.map ψ₀) - (Mps.map ψ₀) * xiEps -
          xiEps * (Mps.map ψ₀) * xiEps := by
      dsimp only [U, Uinv]
      noncomm_ring
    have htriple : xiEps * (Mps.map ψ₀) * xiEps = 0 := by
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Matrix.zero_apply, xiEps, Matrix.of_apply]
      apply Finset.sum_eq_zero; intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero; intro l _
      have h0 : PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 i l) : AP)) *
          PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 k j) : AP)) = 0 := by
        rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
      calc (PowerSeries.X ^ s * PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 i l) : AP))) *
            (Mps.map ψ₀) l k *
            (PowerSeries.X ^ s * PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 k j) : AP)))
          = (PowerSeries.X ^ s * PowerSeries.X ^ s * (Mps.map ψ₀) l k) *
            (PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 i l) : AP)) *
             PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 k j) : AP))) := by ring
        _ = 0 := by rw [h0, mul_zero]
    rw [hexpand, htriple, sub_zero]
    apply Matrix.ext; intro i j
    apply PowerSeries.ext
    intro k
    have hleft :
        PowerSeries.coeff k ((xiEps * Mps.map ψ₀) i j) =
        if s ≤ k then
          TrivSqZeroExt.inr ((ξ.1.map (MvPolynomial.C : ℂ → AP) * YMat (k - s)) i j)
        else 0 := by
      simp only [Matrix.mul_apply, map_sum, xiEps, Matrix.of_apply, Matrix.map_apply, Mps, ψ₀]
      have hterm : ∀ l : Fin 12,
          PowerSeries.coeff k
            ((PowerSeries.X ^ s * PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 i l) : AP))) *
              PowerSeries.map ι (PowerSeries.mk fun n => YMat n l j)) =
          if s ≤ k then TrivSqZeroExt.inr ((MvPolynomial.C (ξ.1 i l) : AP) * YMat (k - s) l j) else 0 := by
        intro l
        rw [mul_assoc, mul_comm (PowerSeries.X ^ s), PowerSeries.coeff_mul_X_pow']
        split_ifs with hsk
        · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk]
          change TrivSqZeroExt.inr (MvPolynomial.C (ξ.1 i l) : AP) * TrivSqZeroExt.inl (YMat (k - s) l j) = _
          rw [TrivSqZeroExt.inr_mul_inl, op_smul_eq_mul]
        · rfl
      simp_rw [hterm]
      split_ifs with hsk
      · change ∑ x : Fin 12, (TrivSqZeroExt.inrHom AP AP) ((MvPolynomial.C (ξ.1 i x) : AP) * YMat (k - s) x j) =
          (TrivSqZeroExt.inrHom AP AP) (∑ x : Fin 12, (MvPolynomial.C (ξ.1 i x) : AP) * YMat (k - s) x j)
        rw [map_sum]
      · simp
    have hright :
        PowerSeries.coeff k ((Mps.map ψ₀ * xiEps) i j) =
        if s ≤ k then
          TrivSqZeroExt.inr ((YMat (k - s) * ξ.1.map (MvPolynomial.C : ℂ → AP)) i j)
        else 0 := by
      simp only [Matrix.mul_apply, map_sum, xiEps, Matrix.of_apply, Matrix.map_apply, Mps, ψ₀]
      have hterm : ∀ l : Fin 12,
          PowerSeries.coeff k
            (PowerSeries.map ι (PowerSeries.mk fun n => YMat n i l) *
              (PowerSeries.X ^ s * PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 l j) : AP)))) =
          if s ≤ k then TrivSqZeroExt.inr (YMat (k - s) i l * (MvPolynomial.C (ξ.1 l j) : AP)) else 0 := by
        intro l
        have hre :
            PowerSeries.map ι (PowerSeries.mk fun n => YMat n i l) *
              (PowerSeries.X ^ s * PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 l j) : AP))) =
            (PowerSeries.map ι (PowerSeries.mk fun n => YMat n i l) *
              PowerSeries.C (TrivSqZeroExt.inr (R := AP) (MvPolynomial.C (ξ.1 l j) : AP))) *
              PowerSeries.X ^ s := by ring
        rw [hre, PowerSeries.coeff_mul_X_pow']
        split_ifs with hsk
        · rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_mk]
          change TrivSqZeroExt.inl (YMat (k - s) i l) * TrivSqZeroExt.inr (MvPolynomial.C (ξ.1 l j) : AP) = _
          rw [TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
        · rfl
      simp_rw [hterm]
      split_ifs with hsk
      · change ∑ x : Fin 12, (TrivSqZeroExt.inrHom AP AP) (YMat (k - s) i x * (MvPolynomial.C (ξ.1 x j) : AP)) =
          (TrivSqZeroExt.inrHom AP AP) (∑ x : Fin 12, YMat (k - s) i x * (MvPolynomial.C (ξ.1 x j) : AP))
        rw [map_sum]
      · simp
    simp only [Matrix.sub_apply, Matrix.add_apply, map_sub, map_add]
    rw [hleft, hright]
    simp only [Matrix.map_apply, Mps, Matrix.of_apply, ψ, ψ₀, PowerSeries.coeff_map,
      PowerSeries.coeff_mk]
    change TrivSqZeroExt.inl (YMat k i j) + TrivSqZeroExt.inr (D (YMat k i j)) = _
    rw [loopDeriv_YMat]
    split_ifs with hsk
    · simp only [ι, TrivSqZeroExt.inlHom_apply, Matrix.sub_apply]
      rw [TrivSqZeroExt.inr_sub]
      abel
    · simp only [ι, TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.inr_zero, add_zero, sub_zero]
  have hchar : (Mps.charpoly).map ψ = (Mps.charpoly).map ψ₀ :=
    charpoly_map_eq_of_conj Mps ψ ψ₀ U Uinv hUinvU hconj
  exact snd_coeff_map_eq D Mps.charpoly (12 - r) m hchar

section BihomogGeneric

variable (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

lemma isBihomog_zero (d : ℕ) (w : ℤ) : isBihomog 𝔤 0 d w := by
  intro m hm; simp at hm

lemma isBihomog_add {p q : AmbientPoly 𝔤} {d : ℕ} {w : ℤ}
    (hp : isBihomog 𝔤 p d w) (hq : isBihomog 𝔤 q d w) :
    isBihomog 𝔤 (p + q) d w := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

lemma isBihomog_sum {α : Type*} (s : Finset α) (f : α → AmbientPoly 𝔤) (d : ℕ) (w : ℤ)
    (hf : ∀ a ∈ s, isBihomog 𝔤 (f a) d w) :
    isBihomog 𝔤 (∑ a ∈ s, f a) d w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBihomog_zero 𝔤 d w
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBihomog_add 𝔤 (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isBihomog_smul {p : AmbientPoly 𝔤} {d : ℕ} {w : ℤ} (c : ℂ) (hp : isBihomog 𝔤 p d w) :
    isBihomog 𝔤 (c • p) d w := by
  intro m hm
  apply hp m
  rw [MvPolynomial.mem_support_iff] at hm ⊢
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hm
  exact right_ne_zero_of_mul hm

lemma isBihomog_zsmul {p : AmbientPoly 𝔤} {d : ℕ} {w : ℤ} (c : ℤ) (hp : isBihomog 𝔤 p d w) :
    isBihomog 𝔤 (c • p) d w := by
  have : c • p = (c : ℂ) • p := by rw [← Int.cast_smul_eq_zsmul ℂ c p]
  rw [this]
  exact isBihomog_smul 𝔤 (c : ℂ) hp

lemma isBihomog_one : isBihomog 𝔤 1 0 0 := by
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    simp [Ne.symm hne] at hm
  subst hm0
  simp [firstDeg, secondDeg]

lemma isBihomog_X (k : ℕ) (l : Fin (Module.finrank ℂ 𝔤)) :
    isBihomog 𝔤 (MvPolynomial.X (k, l)) 1 ((k : ℤ) - 1) := by
  intro m hm
  have hm1 : m = Finsupp.single (k, l) 1 := by
    rw [MvPolynomial.support_X] at hm
    exact Finset.mem_singleton.mp hm
  subst hm1
  simp [firstDeg, secondDeg]

lemma isBihomog_mul {p q : AmbientPoly 𝔤} {d₁ d₂ : ℕ} {w₁ w₂ : ℤ}
    (hp : isBihomog 𝔤 p d₁ w₁) (hq : isBihomog 𝔤 q d₂ w₂) :
    isBihomog 𝔤 (p * q) (d₁ + d₂) (w₁ + w₂) := by
  intro m hm
  have hmem := MvPolynomial.support_mul p q hm
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hp m₁ hm₁
  have h2 := hq m₂ hm₂
  constructor
  · change (m₁ + m₂).sum (fun _ e => e) = d₁ + d₂
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact congrArg₂ (· + ·) h1.1 h2.1
  · change (m₁ + m₂).sum (fun p e => (e : ℤ) * ((p.1 : ℤ) - 1)) = w₁ + w₂
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
    exact congrArg₂ (· + ·) h1.2 h2.2

lemma isBihomog_prod {α : Type*} (s : Finset α) (f : α → AmbientPoly 𝔤) (d : α → ℕ) (w : α → ℤ)
    (hf : ∀ a ∈ s, isBihomog 𝔤 (f a) (d a) (w a)) :
    isBihomog 𝔤 (∏ a ∈ s, f a) (∑ a ∈ s, d a) (∑ a ∈ s, w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBihomog_one 𝔤
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact isBihomog_mul 𝔤 (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma isBihomog_charpoly_coeff (M : Matrix (Fin 12) (Fin 12) (PowerSeries (AmbientPoly 𝔤)))
    (hM : ∀ (k : ℕ) (i j : Fin 12), isBihomog 𝔤 (PowerSeries.coeff k (M i j)) 1 ((k : ℤ) - 1))
    (r m : ℕ) (hr : r ≤ 12) :
    isBihomog 𝔤 (PowerSeries.coeff m ((M.charpoly).coeff (12 - r))) r ((m : ℤ) - (r : ℤ)) := by
  have hcard : Fintype.card (Fin 12) = 12 := Fintype.card_fin 12
  have hcp := Matrix.charpoly_coeff_eq_sum_minors M r (by simpa [hcard] using hr)
  simp only [hcard] at hcp
  rw [hcp]
  have hmul : PowerSeries.coeff m
      ((-1 : PowerSeries (AmbientPoly 𝔤)) ^ r *
        ∑ s ∈ Finset.univ.powersetCard r,
          (M.submatrix (Subtype.val : s → Fin 12) (Subtype.val : s → Fin 12)).det) =
      ((-1 : ℂ) ^ r) •
        ∑ s ∈ Finset.univ.powersetCard r,
          PowerSeries.coeff m
            ((M.submatrix (Subtype.val : s → Fin 12) (Subtype.val : s → Fin 12)).det) := by
    have hsign : (-1 : PowerSeries (AmbientPoly 𝔤)) ^ r =
        PowerSeries.C (((-1 : ℂ) ^ r) • (1 : AmbientPoly 𝔤)) := by
      have h1 : (-1 : PowerSeries (AmbientPoly 𝔤)) = PowerSeries.C (-1 : AmbientPoly 𝔤) := by
        simp
      have h2 : (-1 : AmbientPoly 𝔤) ^ r = ((-1 : ℂ) ^ r) • (1 : AmbientPoly 𝔤) := by
        rw [← neg_one_smul ℂ (1 : AmbientPoly 𝔤), smul_pow, one_pow]
      rw [h1, ← RingHom.map_pow, h2]
    rw [hsign, PowerSeries.coeff_C_mul, map_sum, smul_mul_assoc, one_mul]
  rw [hmul]
  apply isBihomog_smul
  apply isBihomog_sum
  intro s hs
  rw [Finset.mem_powersetCard] at hs
  rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
  apply isBihomog_sum
  intro σ _
  rw [Units.smul_def, map_zsmul]
  apply isBihomog_zsmul
  rw [PowerSeries.coeff_prod]
  apply isBihomog_sum
  intro l hl
  rw [Finset.mem_finsuppAntidiag] at hl
  have hprod := isBihomog_prod 𝔤 (Finset.univ : Finset s)
    (fun i => PowerSeries.coeff (l i) (M i.1 (σ i).1))
    (fun _ => 1)
    (fun i => (l i : ℤ) - 1)
    (fun i _ => hM (l i) i.1 (σ i).1)
  have hd : ∑ _i : s, (1 : ℕ) = r := by
    simp [hs.2]
  have hw : ∑ i : s, ((l i : ℤ) - 1) = (m : ℤ) - (r : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hs.2,
      nsmul_eq_mul, mul_one]
    have hsum : ∑ i : s, (l i : ℤ) = (m : ℤ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hl.1
    rw [hsum]
  rwa [hd, hw] at hprod

end BihomogGeneric

lemma isBihomog_YMat (k : ℕ) (i j : Fin 12) :
    isBihomog 𝔤₁₂ (YMat k i j) 1 ((k : ℤ) - 1) := by
  unfold YMat
  simp only [Matrix.of_apply]
  apply isBihomog_sum
  intro l _
  exact isBihomog_smul 𝔤₁₂ _ (isBihomog_X 𝔤₁₂ k l)

lemma isBihomog_Pinv (r m : ℕ) (hr : r ≤ 12) :
    isBihomog 𝔤₁₂ (Pinv r m) r ((m : ℤ) - (r : ℤ)) :=
  isBihomog_charpoly_coeff 𝔤₁₂ Mps (fun k i j => by
    simp only [Mps, Matrix.of_apply, PowerSeries.coeff_mk]
    exact isBihomog_YMat k i j) r m hr

noncomputable def Cinv (r m : ℕ) (hr : r ≤ 12) (hneg : (m : ℤ) - (r : ℤ) < 0) :
    negativeInvariantRing 𝔤₁₂ n₀ :=
  ⟨⟨⟨evalOnXO 𝔤₁₂ n₀ (Pinv r m), ⟨Pinv r m, rfl⟩⟩,
    ⟨Pinv r m, rfl, fun ξ s => by rw [loopDeriv_Pinv ξ s r m, map_zero]⟩⟩,
   Algebra.subset_adjoin ⟨r, (m : ℤ) - (r : ℤ), hneg, Pinv r m, rfl, isBihomog_Pinv r m hr⟩⟩

noncomputable def C₆ : negativeInvariantRing 𝔤₁₂ n₀ := Cinv 6 2 (by omega) (by omega)
noncomputable def C₈ : negativeInvariantRing 𝔤₁₂ n₀ := Cinv 8 3 (by omega) (by omega)
noncomputable def C₁₀ : negativeInvariantRing 𝔤₁₂ n₀ := Cinv 10 4 (by omega) (by omega)

end Invariants

/-! ### Section 5: The injective slice homomorphism and `g`-invariance -/

section Slice

abbrev UpperPair : Type := { p : Fin 12 × Fin 12 // p.1 < p.2 }
abbrev SlicePoly : Type := MvPolynomial (ℕ × UpperPair) ℂ

/-- Skew-symmetric matrix over any ring `R` built from upper-triangular entries `f : UpperPair → R`. -/
def skewOfUpper {R : Type*} [Ring R] (f : UpperPair → R) : Matrix (Fin 12) (Fin 12) R :=
  Matrix.of fun i j =>
    if h : i < j then f ⟨(i, j), h⟩
    else if h' : j < i then -f ⟨(j, i), h'⟩
    else 0

lemma skewOfUpper_transpose {R : Type*} [Ring R] (f : UpperPair → R) :
    (skewOfUpper f)ᵀ = -skewOfUpper f := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewOfUpper, Matrix.of_apply]
  by_cases h1 : i < j
  · have h2 : ¬ j < i := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : j < i
    · simp [h1, h2]
    · simp [h1, h2]

def soBOfUpper (f : UpperPair → ℂ) : 𝔤₁₂ :=
  ⟨B₁₂ * skewOfUpper f, by
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.transpose_mul, B₁₂_transpose,
      skewOfUpper_transpose, Matrix.mul_neg, Matrix.neg_mul]
    rw [Matrix.mul_assoc, B₁₂_mul_B₁₂, Matrix.mul_one, ← Matrix.mul_assoc, B₁₂_mul_B₁₂,
      Matrix.one_mul]⟩

lemma soBOfUpper_surj (X : 𝔤₁₂) :
    ∃ f : UpperPair → ℂ, soBOfUpper f = X := by
  let S := B₁₂ * X.1
  have hS : Sᵀ = -S := by
    have hX := X.2
    simp only [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_neg] at hX
    simp only [S, Matrix.transpose_mul, B₁₂_transpose, hX]
  refine ⟨fun p => S p.1.1 p.1.2, ?_⟩
  apply Subtype.ext
  change B₁₂ * skewOfUpper (fun p => S p.1.1 p.1.2) = X.1
  have hSeq : skewOfUpper (fun p => S p.1.1 p.1.2) = S := by
    ext i j
    simp only [skewOfUpper, Matrix.of_apply]
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp only [h1, ↓reduceDIte, h2]
        have h := congr_fun (congr_fun hS j) i
        simpa using h.symm
      · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hij
        simp only [lt_self_iff_false, ↓reduceDIte]
        have h := congr_fun (congr_fun hS i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        have h2s : (2 : ℂ) * S i i = 0 := by linear_combination h
        exact ((mul_eq_zero.mp h2s).resolve_left (by norm_num)).symm
  rw [hSeq]
  simp only [S, ← Matrix.mul_assoc, B₁₂_mul_B₁₂, Matrix.one_mul]

def Ebasis (p : UpperPair) : 𝔤₁₂ :=
  soBOfUpper (fun q => if q = p then 1 else 0)

lemma soBOfUpper_eq_sum (f : UpperPair → ℂ) :
    soBOfUpper f = ∑ p : UpperPair, f p • Ebasis p := by
  apply Subtype.ext
  apply Matrix.ext; intro i j
  simp only [soBOfUpper, Ebasis, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [skewOfUpper, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single ⟨(k, j), h1⟩]
    · simp [mul_comm]
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single ⟨(j, k), h2⟩]
    · simp [mul_comm]
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp

def sliceSeq (v : ℕ × UpperPair → ℂ) : ℕ → 𝔤₁₂
  | 0 => n₀
  | k + 1 => soBOfUpper (fun p => v (k, p))

lemma n₀_mem_zariskiClosure : n₀ ∈ zariskiClosure 𝔤₁₂ (adjointOrbit 𝔤₁₂ n₀) := by
  intro P _ hP0
  apply hP0
  exact ⟨1, Subgroup.one_mem _, rfl⟩

lemma sliceSeq_mem_loopSpace (v : ℕ × UpperPair → ℂ) :
    sliceSeq v ∈ loopSpace 𝔤₁₂ n₀ :=
  n₀_mem_zariskiClosure

noncomputable def sliceLift : AP →ₐ[ℂ] SlicePoly :=
  MvPolynomial.aeval fun p : ℕ × Fin (Module.finrank ℂ 𝔤₁₂) =>
    match p.1 with
    | 0 => MvPolynomial.C ((Module.finBasis ℂ 𝔤₁₂).repr n₀ p.2)
    | k + 1 => ∑ q : UpperPair, ((Module.finBasis ℂ 𝔤₁₂).repr (Ebasis q) p.2) • MvPolynomial.X (k, q)

lemma eval_sliceLift (v : ℕ × UpperPair → ℂ) (p : AP) :
    MvPolynomial.eval v (sliceLift p) = evalLoop 𝔤₁₂ (sliceSeq v) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [sliceLift, evalLoop]
  | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X p₁ q ih₁ =>
    rw [map_mul, map_mul, map_mul, ih₁]
    congr 1
    rcases q with ⟨k, j⟩
    cases k with
    | zero => simp [sliceLift, evalLoop, sliceSeq]
    | succ k =>
      simp only [sliceLift, evalLoop, MvPolynomial.aeval_X, map_sum, sliceSeq]
      rw [soBOfUpper_eq_sum]
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]

lemma coordRing_exists_poly (f : coordRing 𝔤₁₂ n₀) :
    ∃ p : AP, evalOnXO 𝔤₁₂ n₀ p = f.1 := f.2

noncomputable def sliceHom : coordRing 𝔤₁₂ n₀ →ₐ[ℂ] SlicePoly where
  toFun f := sliceLift (coordRing_exists_poly f).choose
  map_one' := by
    apply MvPolynomial.funext
    intro v
    rw [eval_sliceLift]
    have h := congr_fun (coordRing_exists_poly (1 : coordRing 𝔤₁₂ n₀)).choose_spec
      ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    simpa [evalOnXO] using h
  map_mul' f₁ f₂ := by
    apply MvPolynomial.funext
    intro v
    rw [map_mul, eval_sliceLift, eval_sliceLift, eval_sliceLift]
    have h1 := congr_fun (coordRing_exists_poly f₁).choose_spec ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    have h2 := congr_fun (coordRing_exists_poly f₂).choose_spec ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    have h12 := congr_fun (coordRing_exists_poly (f₁ * f₂)).choose_spec
      ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    simp only [evalOnXO, AlgHom.pi_apply] at h1 h2 h12
    exact h12.trans (congrArg₂ (· * ·) h1.symm h2.symm)
  map_zero' := by
    apply MvPolynomial.funext
    intro v
    rw [eval_sliceLift, map_zero]
    have h := congr_fun (coordRing_exists_poly (0 : coordRing 𝔤₁₂ n₀)).choose_spec
      ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    simpa [evalOnXO] using h
  map_add' f₁ f₂ := by
    apply MvPolynomial.funext
    intro v
    rw [map_add, eval_sliceLift, eval_sliceLift, eval_sliceLift]
    have h1 := congr_fun (coordRing_exists_poly f₁).choose_spec ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    have h2 := congr_fun (coordRing_exists_poly f₂).choose_spec ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    have h12 := congr_fun (coordRing_exists_poly (f₁ + f₂)).choose_spec
      ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    simp only [evalOnXO, AlgHom.pi_apply] at h1 h2 h12
    exact h12.trans (congrArg₂ (· + ·) h1.symm h2.symm)
  commutes' c := by
    apply MvPolynomial.funext
    intro v
    rw [eval_sliceLift]
    have h := congr_fun (coordRing_exists_poly (algebraMap ℂ (coordRing 𝔤₁₂ n₀) c)).choose_spec
      ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
    simpa [evalOnXO] using h

lemma sliceHom_evalOnXO (p : AP) :
    sliceHom ⟨evalOnXO 𝔤₁₂ n₀ p, ⟨p, rfl⟩⟩ = sliceLift p := by
  apply MvPolynomial.funext
  intro v
  change MvPolynomial.eval v (sliceLift _) = MvPolynomial.eval v (sliceLift p)
  rw [eval_sliceLift, eval_sliceLift]
  have h := congr_fun (coordRing_exists_poly ⟨evalOnXO 𝔤₁₂ n₀ p, ⟨p, rfl⟩⟩).choose_spec
    ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
  simpa [evalOnXO] using h

lemma eval_sliceHom (f : coordRing 𝔤₁₂ n₀) (v : ℕ × UpperPair → ℂ) :
    MvPolynomial.eval v (sliceHom f) = f.1 ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩ := by
  rcases coordRing_exists_poly f with ⟨p, hp⟩
  have hf : f = ⟨evalOnXO 𝔤₁₂ n₀ p, ⟨p, rfl⟩⟩ := Subtype.ext hp.symm
  rw [hf, sliceHom_evalOnXO, eval_sliceLift]
  rfl

/-- Composition of `sliceHom` with the inclusion of `negativeInvariantRing` into `coordRing`. -/
noncomputable def sliceNegHom : negativeInvariantRing 𝔤₁₂ n₀ →ₐ[ℂ] SlicePoly :=
  sliceHom.comp ((invariantRing 𝔤₁₂ n₀).val.comp (negativeInvariantRing 𝔤₁₂ n₀).val)

lemma evalLoop_polyFuncs (p : AP) (x : ℕ → 𝔤₁₂) :
    (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r) p) ∈ polyFuncs 𝔤₁₂ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r) (MvPolynomial.C c)) =
        algebraMap ℂ (𝔤₁₂ → ℂ) c := by
      funext m; simp [evalLoop]
    rw [hc]
    exact Subalgebra.algebraMap_mem (polyFuncs 𝔤₁₂) c
  | add p₁ p₂ ih₁ ih₂ =>
    have ha : (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r) (p₁ + p₂)) =
        (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r) p₁) +
        (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r) p₂) := by
      funext m; simp
    rw [ha]
    exact Subalgebra.add_mem (polyFuncs 𝔤₁₂) ih₁ ih₂
  | mul_X p₁ q ih₁ =>
    have hX : (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r)
        (MvPolynomial.X q)) ∈ polyFuncs 𝔤₁₂ := by
      rcases q with ⟨k, j⟩
      cases k with
      | zero =>
        apply Algebra.subset_adjoin
        refine ⟨(Module.finBasis ℂ 𝔤₁₂).coord j, ?_⟩
        funext m
        simp [evalLoop]
      | succ r =>
        have hc : (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r)
            (MvPolynomial.X (r + 1, j))) =
            algebraMap ℂ (𝔤₁₂ → ℂ) ((Module.finBasis ℂ 𝔤₁₂).repr (x r) j) := by
          funext m; simp [evalLoop]
        rw [hc]
        exact Subalgebra.algebraMap_mem (polyFuncs 𝔤₁₂) _
    have hm : (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r)
        (p₁ * MvPolynomial.X q)) =
        (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r) p₁) *
        (fun m : 𝔤₁₂ => evalLoop 𝔤₁₂ (fun k => match k with | 0 => m | r + 1 => x r)
          (MvPolynomial.X q)) := by
      funext m; simp
    rw [hm]
    exact Subalgebra.mul_mem (polyFuncs 𝔤₁₂) ih₁ hX

lemma sliceHom_injective_on_invariant :
    Function.Injective (sliceHom.comp (invariantRing 𝔤₁₂ n₀).val) := by
  intro f₁ f₂ hEq
  apply Subtype.ext
  apply Subtype.ext
  ext y
  suffices hzero : ∀ (f : invariantRing 𝔤₁₂ n₀), sliceHom f.1 = 0 → f.1.1 y = 0 by
    have hdiff : sliceHom (f₁ - f₂).1 = 0 := by
      rw [Subalgebra.coe_sub, map_sub]
      exact sub_eq_zero.mpr hEq
    have := hzero (f₁ - f₂) hdiff
    exact sub_eq_zero.mp this
  intro f hf0
  have hslice : ∀ x : ℕ → 𝔤₁₂,
      f.1.1 ⟨fun k => match k with | 0 => n₀ | r + 1 => x r, n₀_mem_zariskiClosure⟩ = 0 := by
    intro x
    have hch : ∀ r : ℕ, ∃ fr : UpperPair → ℂ, soBOfUpper fr = x r :=
      fun r => soBOfUpper_surj (x r)
    choose fr hfr using hch
    let v : ℕ × UpperPair → ℂ := fun p => fr p.1 p.2
    have hseq : sliceSeq v = fun k => match k with | 0 => n₀ | r + 1 => x r := by
      funext k
      cases k with
      | zero => rfl
      | succ r => exact hfr r
    have hev := eval_sliceHom f.1 v
    rw [hf0, map_zero] at hev
    symm
    convert hev using 2
    exact Subtype.ext hseq.symm
  have horbit : ∀ m (hm : m ∈ adjointOrbit 𝔤₁₂ n₀) (x : ℕ → 𝔤₁₂),
      f.1.1 ⟨fun k => match k with | 0 => m | r + 1 => x r,
        fun P _ hP0 => hP0 m hm⟩ = 0 := by
    intro m hm x
    rcases hm with ⟨g, hg, rfl⟩
    let x' : ℕ → 𝔤₁₂ := fun r => ((g⁻¹ : (Module.End ℂ 𝔤₁₂)ˣ) : Module.End ℂ 𝔤₁₂) (x r)
    have hinv := invariant_under_adjointGroup 𝔤₁₂ n₀ (f := f) hg
      ⟨fun k => match k with | 0 => n₀ | r + 1 => x' r, n₀_mem_zariskiClosure⟩
    have h0 := hslice x'
    rw [h0] at hinv
    convert hinv using 2
    apply Subtype.ext
    funext k
    cases k with
    | zero => rfl
    | succ r =>
      change x r = ((g * g⁻¹ : (Module.End ℂ 𝔤₁₂)ˣ) : Module.End ℂ 𝔤₁₂) (x r)
      simp
  rcases coordRing_exists_poly f.1 with ⟨p, hp⟩
  let x : ℕ → 𝔤₁₂ := fun r => y.1 (r + 1)
  have hy_eq : y = ⟨fun k => match k with | 0 => y.1 0 | r + 1 => x r, y.2⟩ := by
    apply Subtype.ext; funext k; cases k <;> rfl
  rw [hy_eq, ← hp]
  change evalLoop 𝔤₁₂ (fun k => match k with | 0 => y.1 0 | r + 1 => x r) p = 0
  apply y.2 _ (evalLoop_polyFuncs p x)
  intro m hm
  have h1 := horbit m hm x
  rw [← hp] at h1
  exact h1

lemma sliceNegHom_injective : Function.Injective sliceNegHom := by
  intro a b h
  apply Subtype.ext
  exact sliceHom_injective_on_invariant h

/-- Action of `gUnit` on `SlicePoly`, sending `X (k, (i, j))` to `(gSign i * gSign j) * X (k, (i, j))`. -/
noncomputable def gAct : SlicePoly →ₐ[ℂ] SlicePoly :=
  MvPolynomial.aeval fun p : ℕ × UpperPair =>
    (gSign p.2.1.1 * gSign p.2.1.2) • MvPolynomial.X p

lemma gUnit_sliceSeq (v : ℕ × UpperPair → ℂ) :
    (fun k => (gUnit : Module.End ℂ 𝔤₁₂) (sliceSeq v k)) =
      sliceSeq (fun p => (gSign p.2.1.1 * gSign p.2.1.2) * v p) := by
  funext k
  cases k with
  | zero => exact gUnit_fix_n₀
  | succ r =>
    apply Subtype.ext
    rw [gUnit_apply]
    change gMat * (B₁₂ * skewOfUpper (fun p => v (r, p))) * gMat =
      B₁₂ * skewOfUpper (fun p => (gSign p.1.1 * gSign p.1.2) * v (r, p))
    rw [← Matrix.mul_assoc, gMat_comm_B₁₂, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, gMat_apply, skewOfUpper, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        split_ifs <;> ring
      · intro l _ hlj; simp [hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro l _ hli; simp [Ne.symm hli]
    · intro hi; exact absurd (Finset.mem_univ i) hi

lemma gAct_sliceNegHom (f : negativeInvariantRing 𝔤₁₂ n₀) :
    gAct (sliceNegHom f) = sliceNegHom f := by
  apply MvPolynomial.funext
  intro v
  have h1 : MvPolynomial.eval v (gAct (sliceNegHom f)) =
      MvPolynomial.eval (fun p => (gSign p.2.1.1 * gSign p.2.1.2) * v p) (sliceNegHom f) := by
    have hcomp : (MvPolynomial.eval v).comp gAct.toRingHom =
        (MvPolynomial.eval (fun p => (gSign p.2.1.1 * gSign p.2.1.2) * v p)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [gAct]
      · intro p; simp [gAct]
    exact RingHom.congr_fun hcomp (sliceNegHom f)
  rw [h1]
  change MvPolynomial.eval (fun p => (gSign p.2.1.1 * gSign p.2.1.2) * v p) (sliceHom f.1.1) =
    MvPolynomial.eval v (sliceHom f.1.1)
  rw [eval_sliceHom, eval_sliceHom]
  have hinv := invariant_under_adjointGroup 𝔤₁₂ n₀ (f := f.1) gUnit_mem_adjointGroup
    ⟨sliceSeq v, sliceSeq_mem_loopSpace v⟩
  convert hinv using 2
  exact Subtype.ext (gUnit_sliceSeq v).symm

end Slice

/-! ### Section 6: Exact evaluation of `C_6, C_8, C_10` on the slice -/

section SliceEval

noncomputable def Svar (k : ℕ) : Matrix (Fin 12) (Fin 12) SlicePoly :=
  skewOfUpper (fun p => MvPolynomial.X (k, p))

noncomputable def Xvar (k : ℕ) : Matrix (Fin 12) (Fin 12) SlicePoly :=
  B₁₂.map MvPolynomial.C * Svar k

lemma sliceLift_YMat_zero (i j : Fin 12) :
    sliceLift (YMat 0 i j) = MvPolynomial.C (n₀Mat i j) := by
  apply MvPolynomial.funext
  intro v
  rw [eval_sliceLift, evalLoop_YMat]
  simp [sliceSeq, n₀]

lemma sliceLift_YMat_succ (k : ℕ) (i j : Fin 12) :
    sliceLift (YMat (k + 1) i j) = Xvar k i j := by
  apply MvPolynomial.funext
  intro v
  rw [eval_sliceLift, evalLoop_YMat]
  simp only [sliceSeq, soBOfUpper, Xvar, Svar, Matrix.mul_apply, map_sum, map_mul,
    Matrix.map_apply, MvPolynomial.eval_C, skewOfUpper, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  split_ifs <;> simp

noncomputable def Amat : Matrix (Fin 12) (Fin 12) (PowerSeries SlicePoly) :=
  Mps.map (PowerSeries.map sliceLift.toRingHom)

lemma Amat_coeff_zero (i j : Fin 12) :
    PowerSeries.coeff 0 (Amat i j) = MvPolynomial.C (n₀Mat i j) := by
  simp [Amat, Mps, PowerSeries.coeff_map, PowerSeries.coeff_mk, sliceLift_YMat_zero]

lemma Amat_coeff_one (i j : Fin 12) :
    PowerSeries.coeff 1 (Amat i j) = Xvar 0 i j := by
  simp [Amat, Mps, PowerSeries.coeff_map, PowerSeries.coeff_mk, sliceLift_YMat_succ]

lemma sliceLift_Pinv (r m : ℕ) :
    sliceLift (Pinv r m) = PowerSeries.coeff m ((Amat.charpoly).coeff (12 - r)) := by
  unfold Pinv Amat
  rw [Matrix.charpoly_map, Polynomial.coeff_map, PowerSeries.coeff_map]
  rfl

/-- Edge predicate for the 6 nonzero entries of `n₀Mat`. -/
def isEdge (i j : Fin 12) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨
  (i = 4 ∧ j = 5) ∨ (i = 6 ∧ j = 7) ∨ (i = 9 ∧ j = 8)

instance (i j : Fin 12) : Decidable (isEdge i j) := by
  unfold isEdge; infer_instance

lemma n₀Mat_eq_zero_of_not_isEdge {i j : Fin 12} (h : ¬ isEdge i j) :
    n₀Mat i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [isEdge, n₀Mat, n₀Z]

lemma n₀Mat_on_edges :
    n₀Mat 0 1 = 1 ∧ n₀Mat 1 2 = 1 ∧ n₀Mat 3 4 = 1 ∧
    n₀Mat 4 5 = 1 ∧ n₀Mat 6 7 = 1 ∧ n₀Mat 9 8 = -1 := by
  simp [n₀Mat, n₀Z]

/-- Block-counting bound: if `I` has `c` internal edges from `n₀Mat` lying in a permutation `σ`,
then `I.card ≥ c + (# of active blocks)`, which sharply classifies all triples `(I, σ, l)` with
nonzero contribution to `coeff m (charpoly.coeff (12 - r))`. -/
lemma edge_count_bound (I : Finset (Fin 12)) (Z : Finset I)
    (σ : Equiv.Perm I) (hZ : ∀ i ∈ Z, isEdge i.1 (σ i).1) :
    let e01 : ℕ := if ∃ i ∈ Z, i.1 = 0 then 1 else 0
    let e12 : ℕ := if ∃ i ∈ Z, i.1 = 1 then 1 else 0
    let e34 : ℕ := if ∃ i ∈ Z, i.1 = 3 then 1 else 0
    let e45 : ℕ := if ∃ i ∈ Z, i.1 = 4 then 1 else 0
    let e67 : ℕ := if ∃ i ∈ Z, i.1 = 6 then 1 else 0
    let e98 : ℕ := if ∃ i ∈ Z, i.1 = 9 then 1 else 0
    Z.card = e01 + e12 + e34 + e45 + e67 + e98 ∧
    (e01 = 1 → (0 : Fin 12) ∈ I ∧ (1 : Fin 12) ∈ I) ∧
    (e12 = 1 → (1 : Fin 12) ∈ I ∧ (2 : Fin 12) ∈ I) ∧
    (e34 = 1 → (3 : Fin 12) ∈ I ∧ (4 : Fin 12) ∈ I) ∧
    (e45 = 1 → (4 : Fin 12) ∈ I ∧ (5 : Fin 12) ∈ I) ∧
    (e67 = 1 → (6 : Fin 12) ∈ I ∧ (7 : Fin 12) ∈ I) ∧
    (e98 = 1 → (8 : Fin 12) ∈ I ∧ (9 : Fin 12) ∈ I) := by
  intro e01 e12 e34 e45 e67 e98
  have hmem_src : ∀ k : Fin 12,
      (∃ i ∈ Z, i.1 = k) →
      ∃ i ∈ Z, i.1 = k ∧ isEdge k (σ i).1 := fun k ⟨i, hi, hik⟩ => ⟨i, hi, hik, hik ▸ hZ i hi⟩
  have hZsub : (Z.image Subtype.val) ⊆ ({0, 1, 3, 4, 6, 9} : Finset (Fin 12)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have := hZ i hi
    rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hcard_eq : Z.card = (Z.image Subtype.val).card :=
    (Finset.card_image_of_injective Z Subtype.val_injective).symm
  have hcard_sum : (Z.image Subtype.val).card = e01 + e12 + e34 + e45 + e67 + e98 := by
    have hsplit : Z.image Subtype.val =
        ({0, 1, 3, 4, 6, 9} : Finset (Fin 12)).filter (fun k => k ∈ Z.image Subtype.val) := by
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun hk => ⟨hZsub hk, hk⟩, fun hk => hk.2⟩
    rw [hsplit]
    have hcard_filter : ∀ (s : Finset (Fin 12)) (P : Fin 12 → Prop) [DecidablePred P],
        (s.filter P).card = ∑ k ∈ s, if P k then 1 else 0 := fun s P _ => Finset.card_filter P s
    rw [hcard_filter]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.mem_image]
    simp only [e01, e12, e34, e45, e67, e98]
    omega
  refine ⟨hcard_eq.trans hcard_sum, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hex : ∃ i ∈ Z, i.1 = 0 := by dsimp [e01] at h; split_ifs at h with hx; exact hx
    rcases hex with ⟨i, hi, hi0⟩
    have he := hZ i hi
    rw [hi0] at he
    have hσ : (σ i).1 = 1 := by rcases he with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    exact ⟨hi0 ▸ i.2, hσ ▸ (σ i).2⟩
  · intro h
    have hex : ∃ i ∈ Z, i.1 = 1 := by dsimp [e12] at h; split_ifs at h with hx; exact hx
    rcases hex with ⟨i, hi, hi1⟩
    have he := hZ i hi
    rw [hi1] at he
    have hσ : (σ i).1 = 2 := by rcases he with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    exact ⟨hi1 ▸ i.2, hσ ▸ (σ i).2⟩
  · intro h
    have hex : ∃ i ∈ Z, i.1 = 3 := by dsimp [e34] at h; split_ifs at h with hx; exact hx
    rcases hex with ⟨i, hi, hi3⟩
    have he := hZ i hi
    rw [hi3] at he
    have hσ : (σ i).1 = 4 := by rcases he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    exact ⟨hi3 ▸ i.2, hσ ▸ (σ i).2⟩
  · intro h
    have hex : ∃ i ∈ Z, i.1 = 4 := by dsimp [e45] at h; split_ifs at h with hx; exact hx
    rcases hex with ⟨i, hi, hi4⟩
    have he := hZ i hi
    rw [hi4] at he
    have hσ : (σ i).1 = 5 := by rcases he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
    exact ⟨hi4 ▸ i.2, hσ ▸ (σ i).2⟩
  · intro h
    have hex : ∃ i ∈ Z, i.1 = 6 := by dsimp [e67] at h; split_ifs at h with hx; exact hx
    rcases hex with ⟨i, hi, hi6⟩
    have he := hZ i hi
    rw [hi6] at he
    have hσ : (σ i).1 = 7 := by rcases he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
    exact ⟨hi6 ▸ i.2, hσ ▸ (σ i).2⟩
  · intro h
    have hex : ∃ i ∈ Z, i.1 = 9 := by dsimp [e98] at h; split_ifs at h with hx; exact hx
    rcases hex with ⟨i, hi, hi9⟩
    have he := hZ i hi
    rw [hi9] at he
    have hσ : (σ i).1 = 8 := by rcases he with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
    exact ⟨hσ ▸ (σ i).2, hi9 ▸ i.2⟩

/-- Cardinality lower bound from active blocks of `{0,1,2}`, `{3,4,5}`, `{6,7}`, `{8,9}`. -/
lemma card_ge_of_edges (I : Finset (Fin 12)) (e01 e12 e34 e45 e67 e98 : ℕ)
    (he01 : e01 ≤ 1) (he12 : e12 ≤ 1) (he34 : e34 ≤ 1) (he45 : e45 ≤ 1)
    (he67 : e67 ≤ 1) (he98 : e98 ≤ 1)
    (h01 : e01 = 1 → (0 : Fin 12) ∈ I ∧ (1 : Fin 12) ∈ I)
    (h12 : e12 = 1 → (1 : Fin 12) ∈ I ∧ (2 : Fin 12) ∈ I)
    (h34 : e34 = 1 → (3 : Fin 12) ∈ I ∧ (4 : Fin 12) ∈ I)
    (h45 : e45 = 1 → (4 : Fin 12) ∈ I ∧ (5 : Fin 12) ∈ I)
    (h67 : e67 = 1 → (6 : Fin 12) ∈ I ∧ (7 : Fin 12) ∈ I)
    (h98 : e98 = 1 → (8 : Fin 12) ∈ I ∧ (9 : Fin 12) ∈ I) :
    I.card ≥
      (if e01 + e12 > 0 then e01 + e12 + 1 else 0) +
      (if e34 + e45 > 0 then e34 + e45 + 1 else 0) +
      (if e67 > 0 then 2 else 0) +
      (if e98 > 0 then 2 else 0) := by
  let b1 := I ∩ ({0, 1, 2} : Finset (Fin 12))
  let b2 := I ∩ ({3, 4, 5} : Finset (Fin 12))
  let b3 := I ∩ ({6, 7} : Finset (Fin 12))
  let b4 := I ∩ ({8, 9} : Finset (Fin 12))
  have hb1 : b1.card ≥ if e01 + e12 > 0 then e01 + e12 + 1 else 0 := by
    by_cases h1 : e01 = 1 <;> by_cases h2 : e12 = 1
    · have ha := h01 h1; have hb := h12 h2
      have hsub : ({0, 1, 2} : Finset (Fin 12)) ⊆ b1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [b1, ha, hb]
      have := Finset.card_le_card hsub
      simpa [h1, h2] using this
    · have h20 : e12 = 0 := by omega
      have ha := h01 h1
      have hsub : ({0, 1} : Finset (Fin 12)) ⊆ b1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [b1, ha]
      have := Finset.card_le_card hsub
      simpa [h1, h20] using this
    · have h10 : e01 = 0 := by omega
      have hb := h12 h2
      have hsub : ({1, 2} : Finset (Fin 12)) ⊆ b1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [b1, hb]
      have := Finset.card_le_card hsub
      simpa [h10, h2] using this
    · have h10 : e01 = 0 := by omega
      have h20 : e12 = 0 := by omega
      simp [h10, h20]
  have hb2 : b2.card ≥ if e34 + e45 > 0 then e34 + e45 + 1 else 0 := by
    by_cases h1 : e34 = 1 <;> by_cases h2 : e45 = 1
    · have ha := h34 h1; have hb := h45 h2
      have hsub : ({3, 4, 5} : Finset (Fin 12)) ⊆ b2 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [b2, ha, hb]
      have := Finset.card_le_card hsub
      simpa [h1, h2] using this
    · have h20 : e45 = 0 := by omega
      have ha := h34 h1
      have hsub : ({3, 4} : Finset (Fin 12)) ⊆ b2 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [b2, ha]
      have := Finset.card_le_card hsub
      simpa [h1, h20] using this
    · have h10 : e34 = 0 := by omega
      have hb := h45 h2
      have hsub : ({4, 5} : Finset (Fin 12)) ⊆ b2 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [b2, hb]
      have := Finset.card_le_card hsub
      simpa [h10, h2] using this
    · have h10 : e34 = 0 := by omega
      have h20 : e45 = 0 := by omega
      simp [h10, h20]
  have hb3 : b3.card ≥ if e67 > 0 then 2 else 0 := by
    by_cases h : e67 = 1
    · have ha := h67 h
      have hsub : ({6, 7} : Finset (Fin 12)) ⊆ b3 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [b3, ha]
      have := Finset.card_le_card hsub
      simpa [h] using this
    · have h0 : e67 = 0 := by omega
      simp [h0]
  have hb4 : b4.card ≥ if e98 > 0 then 2 else 0 := by
    by_cases h : e98 = 1
    · have ha := h98 h
      have hsub : ({8, 9} : Finset (Fin 12)) ⊆ b4 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp [b4, ha]
      have := Finset.card_le_card hsub
      simpa [h] using this
    · have h0 : e98 = 0 := by omega
      simp [h0]
  have hdisj12 : Disjoint b1 b2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [b1, b2, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1.2 with rfl | rfl | rfl <;> rcases hx2.2 with h | h | h <;> exact absurd h (by decide)
  have hdisj123 : Disjoint (b1 ∪ b2) b3 := by
    rw [Finset.disjoint_left]
    intro x hx12 hx3
    simp only [b1, b2, b3, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton] at hx12 hx3
    rcases hx12 with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases h with rfl | rfl | rfl <;>
      rcases hx3.2 with h' | h' <;> exact absurd h' (by decide)
  have hdisj1234 : Disjoint (b1 ∪ b2 ∪ b3) b4 := by
    rw [Finset.disjoint_left]
    intro x hx123 hx4
    simp only [b1, b2, b3, b4, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton] at hx123 hx4
    rcases hx123 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩
    · rcases h with rfl | rfl | rfl <;> rcases hx4.2 with h' | h' <;> exact absurd h' (by decide)
    · rcases h with rfl | rfl | rfl <;> rcases hx4.2 with h' | h' <;> exact absurd h' (by decide)
    · rcases h with rfl | rfl <;> rcases hx4.2 with h' | h' <;> exact absurd h' (by decide)
  have hsub : b1 ∪ b2 ∪ b3 ∪ b4 ⊆ I := by
    intro x hx
    simp only [b1, b2, b3, b4, Finset.mem_union, Finset.mem_inter] at hx
    tauto
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj1234, Finset.card_union_of_disjoint hdisj123,
    Finset.card_union_of_disjoint hdisj12] at hcard
  omega

/-- Helper: for any `l : I →₀ ℕ` with `∑ i : I, l i = m`, the number of `i` with
`l i = 0` is at least `I.card - m`, and when equality holds, every `i` with `l i ≠ 0` has `l i = 1`. -/
lemma finsupp_sum_zero_count {I : Finset (Fin 12)} {m : ℕ} {l : I →₀ ℕ}
    (hl : ∑ i : I, l i = m) :
    I.card ≤ (Finset.univ.filter (fun i : I => l i = 0)).card + m ∧
    (I.card = (Finset.univ.filter (fun i : I => l i = 0)).card + m →
      ∀ i : I, l i = if i ∈ Finset.univ.filter (fun i : I => l i = 0) then 0 else 1) := by
  set Z := Finset.univ.filter (fun i : I => l i = 0)
  set NZ := Finset.univ.filter (fun i : I => l i ≠ 0)
  have hpart : Z.card + NZ.card = I.card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
      (p := fun i : I => l i = 0)
    simpa [Z, NZ] using this
  have hsum : ∑ i ∈ NZ, l i = m := by
    rw [← hl]
    apply Finset.sum_subset (Finset.subset_univ NZ)
    intro i _ hi
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hge : NZ.card ≤ ∑ i ∈ NZ, l i := by
    calc NZ.card = ∑ _i ∈ NZ, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ NZ, l i := Finset.sum_le_sum fun i hi => by
        simp only [NZ, Finset.mem_filter] at hi
        omega
  constructor
  · omega
  · intro heq i
    have hNZm : NZ.card = m := by omega
    by_cases hi : i ∈ Z
    · simp only [hi, ↓reduceIte]
      simp only [Z, Finset.mem_filter] at hi
      exact hi.2
    · simp only [hi, ↓reduceIte]
      have hiNZ : i ∈ NZ := by
        simp only [NZ, Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      have hge1 : 1 ≤ l i := by simp only [NZ, Finset.mem_filter] at hiNZ; omega
      by_contra hne1
      have hge2 : 2 ≤ l i := by omega
      have hstrict : NZ.card < ∑ j ∈ NZ, l j := by
        calc NZ.card = ∑ _j ∈ NZ, (1 : ℕ) := by simp
          _ < ∑ j ∈ NZ, l j := Finset.sum_lt_sum
              (fun j hj => by simp only [NZ, Finset.mem_filter] at hj; omega)
              ⟨i, hiNZ, by omega⟩
      omega

lemma nonzero_prod_edges {I : Finset (Fin 12)} (σ : Equiv.Perm I) (l : I →₀ ℕ)
    (hne : ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) ≠ 0) :
    ∀ i ∈ Finset.univ.filter (fun i : I => l i = 0), isEdge i.1 (σ i).1 := by
  intro i hi
  by_contra hnot
  apply hne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [Finset.mem_filter] at hi
  rw [hi.2, Amat_coeff_zero, n₀Mat_eq_zero_of_not_isEdge hnot, map_zero]

lemma isEdge_val_eq {a b : Fin 12} (h : isEdge a b) :
    (a = 0 → b = 1) ∧ (a = 1 → b = 2) ∧ (a = 3 → b = 4) ∧
    (a = 4 → b = 5) ∧ (a = 6 → b = 7) ∧ (a = 9 → b = 8) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hh <;> first | rfl | exact absurd hh (by decide)

lemma sum_finsuppAntidiag_kill {I : Finset (Fin 12)} {m : ℕ}
    (l₀ : I →₀ ℕ) (hl₀ : ∑ i : I, l₀ i = m)
    (P : Equiv.Perm I → Prop) [DecidablePred P]
    (hterm : ∀ (σ : Equiv.Perm I) (l : I →₀ ℕ),
      (∑ i : I, l i = m) →
      (∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) ≠ 0) →
      l = l₀ ∧ P σ)
    (σ : Equiv.Perm I) :
    ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I) m,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) =
    if P σ then
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I, PowerSeries.coeff (l₀ i) (Amat i.1 (σ i).1)
    else 0 := by
  have hl₀_mem : l₀ ∈ Finset.finsuppAntidiag (Finset.univ : Finset I) m :=
    Finset.mem_finsuppAntidiag.mpr ⟨hl₀, fun i _ => Finset.mem_univ i⟩
  split_ifs with hσ
  · rw [Finset.sum_eq_single l₀]
    · intro l hl hne
      by_cases hp : ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) = 0
      · rw [hp, smul_zero]
      · exact absurd (hterm σ l (Finset.mem_finsuppAntidiag.mp hl).1 hp).1 hne
    · intro h; exact absurd hl₀_mem h
  · apply Finset.sum_eq_zero; intro l hl
    by_cases hp : ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) = 0
    · rw [hp, smul_zero]
    · exact absurd (hterm σ l (Finset.mem_finsuppAntidiag.mp hl).1 hp).2 hσ

/-- Exact entries of `Xvar 0` at the relevant `(sink, source)` pairs. -/
noncomputable def aVar : SlicePoly := MvPolynomial.X (0, ⟨(0, 3), by decide⟩)
noncomputable def pfVar : SlicePoly :=
  MvPolynomial.X (0, ⟨(0, 3), by decide⟩) * MvPolynomial.X (0, ⟨(6, 9), by decide⟩) -
  MvPolynomial.X (0, ⟨(0, 6), by decide⟩) * MvPolynomial.X (0, ⟨(3, 9), by decide⟩) +
  MvPolynomial.X (0, ⟨(0, 9), by decide⟩) * MvPolynomial.X (0, ⟨(3, 6), by decide⟩)

lemma Xvar0_row2 (j : Fin 12) : Xvar 0 2 j = Svar 0 0 j := by
  simp only [Xvar, Matrix.mul_apply, Matrix.map_apply, B₁₂, BZ, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin 12)]
  · simp
  · intro k _ hk; fin_cases k <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Xvar0_row5 (j : Fin 12) : Xvar 0 5 j = Svar 0 3 j := by
  simp only [Xvar, Matrix.mul_apply, Matrix.map_apply, B₁₂, BZ, Matrix.of_apply]
  rw [Finset.sum_eq_single (3 : Fin 12)]
  · simp
  · intro k _ hk; fin_cases k <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Xvar0_row7 (j : Fin 12) : Xvar 0 7 j = Svar 0 9 j := by
  simp only [Xvar, Matrix.mul_apply, Matrix.map_apply, B₁₂, BZ, Matrix.of_apply]
  rw [Finset.sum_eq_single (9 : Fin 12)]
  · simp
  · intro k _ hk; fin_cases k <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Xvar0_row8 (j : Fin 12) : Xvar 0 8 j = Svar 0 6 j := by
  simp only [Xvar, Matrix.mul_apply, Matrix.map_apply, B₁₂, BZ, Matrix.of_apply]
  rw [Finset.sum_eq_single (6 : Fin 12)]
  · simp
  · intro k _ hk; fin_cases k <;> simp_all
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Svar0_diag (i : Fin 12) : Svar 0 i i = 0 := by
  simp [Svar, skewOfUpper]

lemma Svar0_lt {i j : Fin 12} (h : i < j) :
    Svar 0 i j = MvPolynomial.X (0, ⟨(i, j), h⟩) := by
  simp [Svar, skewOfUpper, h]

lemma Svar0_gt {i j : Fin 12} (h : j < i) :
    Svar 0 i j = -MvPolynomial.X (0, ⟨(j, i), h⟩) := by
  have h' : ¬ i < j := not_lt.mpr h.le
  simp [Svar, skewOfUpper, h, h']

noncomputable def M₃_part1 : Matrix (Fin 3) (Fin 3) SlicePoly :=
  Matrix.of fun a b => Xvar 0 ((![2, 5, 7] : Fin 3 → Fin 12) a) ((![0, 3, 6] : Fin 3 → Fin 12) b)

lemma det3_part1 : -M₃_part1.det = aVar * pfVar := by
  rw [Matrix.det_fin_three]
  simp only [M₃_part1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Xvar0_row2, Xvar0_row5, Xvar0_row7]
  rw [Svar0_diag 0, Svar0_diag 3,
    Svar0_lt (by decide : (0 : Fin 12) < 3), Svar0_gt (by decide : (0 : Fin 12) < 3),
    Svar0_lt (by decide : (0 : Fin 12) < 6), Svar0_lt (by decide : (3 : Fin 12) < 6),
    Svar0_gt (by decide : (0 : Fin 12) < 9), Svar0_gt (by decide : (3 : Fin 12) < 9),
    Svar0_gt (by decide : (6 : Fin 12) < 9)]
  unfold aVar pfVar
  ring

noncomputable def M₃_part2 : Matrix (Fin 3) (Fin 3) SlicePoly :=
  Matrix.of fun a b => Xvar 0 ((![2, 5, 8] : Fin 3 → Fin 12) a) ((![0, 3, 9] : Fin 3 → Fin 12) b)

lemma det3_part2 : M₃_part2.det = aVar * pfVar := by
  rw [Matrix.det_fin_three]
  simp only [M₃_part2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Xvar0_row2, Xvar0_row5, Xvar0_row8]
  rw [Svar0_diag 0, Svar0_diag 3,
    Svar0_lt (by decide : (0 : Fin 12) < 3), Svar0_gt (by decide : (0 : Fin 12) < 3),
    Svar0_lt (by decide : (0 : Fin 12) < 9), Svar0_lt (by decide : (3 : Fin 12) < 9),
    Svar0_gt (by decide : (0 : Fin 12) < 6), Svar0_gt (by decide : (3 : Fin 12) < 6),
    Svar0_lt (by decide : (6 : Fin 12) < 9)]
  unfold aVar pfVar
  ring

noncomputable def M₄_main : Matrix (Fin 4) (Fin 4) SlicePoly :=
  Matrix.of fun a b => Xvar 0 ((![2, 5, 7, 8] : Fin 4 → Fin 12) a) ((![0, 3, 6, 9] : Fin 4 → Fin 12) b)

lemma M₄_main_entries :
    M₄_main 0 0 = 0 ∧ M₄_main 0 1 = MvPolynomial.X (0, ⟨(0, 3), by decide⟩) ∧
    M₄_main 0 2 = MvPolynomial.X (0, ⟨(0, 6), by decide⟩) ∧
    M₄_main 0 3 = MvPolynomial.X (0, ⟨(0, 9), by decide⟩) ∧
    M₄_main 1 0 = -MvPolynomial.X (0, ⟨(0, 3), by decide⟩) ∧ M₄_main 1 1 = 0 ∧
    M₄_main 1 2 = MvPolynomial.X (0, ⟨(3, 6), by decide⟩) ∧
    M₄_main 1 3 = MvPolynomial.X (0, ⟨(3, 9), by decide⟩) ∧
    M₄_main 2 0 = -MvPolynomial.X (0, ⟨(0, 9), by decide⟩) ∧
    M₄_main 2 1 = -MvPolynomial.X (0, ⟨(3, 9), by decide⟩) ∧
    M₄_main 2 2 = -MvPolynomial.X (0, ⟨(6, 9), by decide⟩) ∧ M₄_main 2 3 = 0 ∧
    M₄_main 3 0 = -MvPolynomial.X (0, ⟨(0, 6), by decide⟩) ∧
    M₄_main 3 1 = -MvPolynomial.X (0, ⟨(3, 6), by decide⟩) ∧ M₄_main 3 2 = 0 ∧
    M₄_main 3 3 = MvPolynomial.X (0, ⟨(6, 9), by decide⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Xvar 0 2 0 = 0; rw [Xvar0_row2, Svar0_diag]
  · change Xvar 0 2 3 = _; rw [Xvar0_row2, Svar0_lt (by decide)]
  · change Xvar 0 2 6 = _; rw [Xvar0_row2, Svar0_lt (by decide)]
  · change Xvar 0 2 9 = _; rw [Xvar0_row2, Svar0_lt (by decide)]
  · change Xvar 0 5 0 = _; rw [Xvar0_row5, Svar0_gt (by decide)]
  · change Xvar 0 5 3 = 0; rw [Xvar0_row5, Svar0_diag]
  · change Xvar 0 5 6 = _; rw [Xvar0_row5, Svar0_lt (by decide)]
  · change Xvar 0 5 9 = _; rw [Xvar0_row5, Svar0_lt (by decide)]
  · change Xvar 0 7 0 = _; rw [Xvar0_row7, Svar0_gt (by decide)]
  · change Xvar 0 7 3 = _; rw [Xvar0_row7, Svar0_gt (by decide)]
  · change Xvar 0 7 6 = _; rw [Xvar0_row7, Svar0_gt (by decide)]
  · change Xvar 0 7 9 = 0; rw [Xvar0_row7, Svar0_diag]
  · change Xvar 0 8 0 = _; rw [Xvar0_row8, Svar0_gt (by decide)]
  · change Xvar 0 8 3 = _; rw [Xvar0_row8, Svar0_gt (by decide)]
  · change Xvar 0 8 6 = 0; rw [Xvar0_row8, Svar0_diag]
  · change Xvar 0 8 9 = _; rw [Xvar0_row8, Svar0_lt (by decide)]

lemma det4_main : -M₄_main.det = pfVar ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  have hval : ((0 : Fin 4) : ℕ) = 0 ∧ ((1 : Fin 4) : ℕ) = 1 ∧
      ((2 : Fin 4) : ℕ) = 2 ∧ ((3 : Fin 4) : ℕ) = 3 := by decide
  have hsucc : Fin.succ (0 : Fin 3) = 1 ∧ Fin.succ (1 : Fin 3) = 2 ∧ Fin.succ (2 : Fin 3) = 3 := by
    decide
  have hsa :
      Fin.succAbove (0 : Fin 4) 0 = 1 ∧ Fin.succAbove (0 : Fin 4) 1 = 2 ∧ Fin.succAbove (0 : Fin 4) 2 = 3 ∧
      Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧ Fin.succAbove (1 : Fin 4) 2 = 3 ∧
      Fin.succAbove (2 : Fin 4) 0 = 0 ∧ Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧ Fin.succAbove (3 : Fin 4) 2 = 2 := by
    decide
  simp only [hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, hsucc.1, hsucc.2.1, hsucc.2.2,
    hsa.1, hsa.2.1, hsa.2.2.1, hsa.2.2.2.1, hsa.2.2.2.2.1, hsa.2.2.2.2.2.1,
    hsa.2.2.2.2.2.2.1, hsa.2.2.2.2.2.2.2.1, hsa.2.2.2.2.2.2.2.2.1,
    hsa.2.2.2.2.2.2.2.2.2.1, hsa.2.2.2.2.2.2.2.2.2.2.1, hsa.2.2.2.2.2.2.2.2.2.2.2]
  have hM := M₄_main_entries
  rw [hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2.1,
    hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1,
    hM.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1,
    hM.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  unfold pfVar
  ring

lemma charpoly_coeff_expand_gen (M : Matrix (Fin 12) (Fin 12) (PowerSeries SlicePoly))
    (r m : ℕ) (hr : r ≤ 12) (heven : Even r) :
    PowerSeries.coeff m ((M.charpoly).coeff (12 - r)) =
      ∑ I ∈ (Finset.univ : Finset (Fin 12)).powersetCard r,
        ∑ σ : Equiv.Perm I,
          ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I) m,
            (Equiv.Perm.sign σ : ℤ) •
              ∏ i : I, PowerSeries.coeff (l i) (M i.1 (σ i).1) := by
  have hcard : Fintype.card (Fin 12) = 12 := Fintype.card_fin 12
  have hcp := Matrix.charpoly_coeff_eq_sum_minors M r (by simpa [hcard] using hr)
  simp only [hcard, heven.neg_one_pow, one_mul] at hcp
  rw [hcp, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply, map_sum]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, PowerSeries.coeff_prod, Finset.smul_sum]

lemma charpoly_coeff_expand (r m : ℕ) (hr : r ≤ 12) (heven : Even r) :
    PowerSeries.coeff m ((Amat.charpoly).coeff (12 - r)) =
      ∑ I ∈ (Finset.univ : Finset (Fin 12)).powersetCard r,
        ∑ σ : Equiv.Perm I,
          ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I) m,
            (Equiv.Perm.sign σ : ℤ) •
              ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) :=
  charpoly_coeff_expand_gen Amat r m hr heven

/-- General permutation-sum-to-determinant helper for blocks of size `k`. -/
lemma sum_perm_fix_eq_det {I : Finset (Fin 12)} {k : ℕ}
    (Z : Finset I) (sinks : Fin k → I) (sources : Fin k → I)
    (hsinks_inj : Function.Injective sinks)
    (hZ_disj_sinks : ∀ j : Fin k, sinks j ∉ Z)
    (hcard : Z.card + k = I.card)
    (σ₀ : Equiv.Perm I)
    (hσ₀_sinks : ∀ j : Fin k, σ₀ (sinks j) = sources j)
    (edgePred : Equiv.Perm I → Prop) [DecidablePred edgePred]
    (hpred : ∀ σ : Equiv.Perm I, edgePred σ ↔ ∀ i ∈ Z, σ i = σ₀ i)
    (f : I → I → SlicePoly) :
    (∑ σ : Equiv.Perm I, if edgePred σ then
        (Equiv.Perm.sign σ : ℤ) • ∏ i : I, f i (σ i) else 0) =
      (Equiv.Perm.sign σ₀ : ℤ) •
        ((∏ i ∈ Z, f i (σ₀ i)) *
          (Matrix.of fun a b : Fin k => f (sinks a) (sources b)).det) := by
  let sinkSet : Finset I := Finset.univ.image sinks
  have hcard_sink : sinkSet.card = k := by
    rw [Finset.card_image_of_injective _ hsinks_inj, Finset.card_fin]
  have hdisj : Disjoint sinkSet Z := by
    rw [Finset.disjoint_left]
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact hZ_disj_sinks j
  have hunion : sinkSet ∪ Z = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint hdisj, hcard_sink, Finset.card_univ, Fintype.card_coe]
    omega
  have hsink_compl : ∀ i : I, i ∈ sinkSet ↔ i ∉ Z := by
    intro i
    constructor
    · intro hi; exact Finset.disjoint_left.mp hdisj hi
    · intro hi
      have : i ∈ sinkSet ∪ Z := by rw [hunion]; exact Finset.mem_univ i
      exact (Finset.mem_union.mp this).resolve_right hi
  let emb : Fin k ↪ I := ⟨sinks, hsinks_inj⟩
  let liftPerm : Equiv.Perm (Fin k) → Equiv.Perm I := fun τ => τ.viaFintypeEmbedding emb
  have hlift_sink : ∀ (τ : Equiv.Perm (Fin k)) (j : Fin k), liftPerm τ (sinks j) = sinks (τ j) :=
    fun τ j => Equiv.Perm.viaFintypeEmbedding_apply_image τ emb j
  have hlift_Z : ∀ (τ : Equiv.Perm (Fin k)) (i : I), i ∈ Z → liftPerm τ i = i := by
    intro τ i hi
    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
    intro ⟨j, hj⟩
    exact hZ_disj_sinks j (show sinks j ∈ Z by rwa [show sinks j = emb j from rfl, hj])
  have hlift_sign : ∀ τ : Equiv.Perm (Fin k), Equiv.Perm.sign (liftPerm τ) = Equiv.Perm.sign τ :=
    fun τ => Equiv.Perm.viaFintypeEmbedding_sign τ emb
  rw [← Finset.sum_filter, ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum, Finset.smul_sum]
  symm
  refine Finset.sum_bij (fun (τ : Equiv.Perm (Fin k)) _ => σ₀ * liftPerm τ) ?_ ?_ ?_ ?_
  · intro τ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (hpred _).mpr fun i hi => ?_⟩
    simp [hlift_Z τ i hi]
  · intro τ₁ _ τ₂ _ h
    have hmul : liftPerm τ₁ = liftPerm τ₂ := mul_left_cancel h
    apply Equiv.ext; intro j
    apply hsinks_inj
    have := Equiv.Perm.congr_fun hmul (sinks j)
    simpa [hlift_sink] using this
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hfix : ∀ i ∈ Z, (σ₀⁻¹ * σ) i = i := by
      intro i hi
      simp [(hpred σ).mp hσ.2 i hi]
    have hmaps : ∀ j : Fin k, ∃ j' : Fin k, sinks j' = (σ₀⁻¹ * σ) (sinks j) := by
      intro j
      have hnotZ : (σ₀⁻¹ * σ) (sinks j) ∉ Z := by
        intro hmem
        have h1 := hfix _ hmem
        have h2 : (σ₀⁻¹ * σ) (sinks j) = sinks j := (σ₀⁻¹ * σ).injective h1
        exact hZ_disj_sinks j (h2 ▸ hmem)
      rcases Finset.mem_image.mp ((hsink_compl _).mpr hnotZ) with ⟨j', _, hj'⟩
      exact ⟨j', hj'⟩
    choose fn hfn using hmaps
    have hfn_bij : Function.Bijective fn := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun j₁ j₂ heq => hsinks_inj ((σ₀⁻¹ * σ).injective (by rw [← hfn j₁, ← hfn j₂, heq])), rfl⟩
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective fn hfn_bij
    refine ⟨τ, Finset.mem_univ τ, ?_⟩
    suffices hlift_eq : liftPerm τ = σ₀⁻¹ * σ by
      rw [hlift_eq, mul_inv_cancel_left]
    apply Equiv.ext; intro i
    by_cases hi : i ∈ Z
    · rw [hlift_Z τ i hi, hfix i hi]
    · rcases Finset.mem_image.mp ((hsink_compl i).mpr hi) with ⟨j, _, rfl⟩
      rw [hlift_sink τ j]
      exact hfn j
  · intro τ _
    have hprod :
        (∏ i : I, f i ((σ₀ * liftPerm τ) i)) =
        (∏ i ∈ Z, f i (σ₀ i)) * ∏ a : Fin k, f (sinks a) (sources (τ a)) := by
      rw [← hunion, Finset.prod_union hdisj, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [hlift_Z τ i hi]
      · rw [Finset.prod_image (fun a _ b _ h => hsinks_inj h)]
        refine Finset.prod_congr rfl fun a _ => ?_
        simp [hlift_sink, hσ₀_sinks]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [hprod, map_mul, hlift_sign, Units.val_mul, mul_zsmul, Units.smul_def, mul_smul_comm]

/-- Support characterization for `I₆_set` at order `m = 2`. -/
lemma sliceLift_Pinv_6_2_hterm (σ : Equiv.Perm I₆_set) (l : I₆_set →₀ ℕ)
    (hl : ∑ i : I₆_set, l i = 2)
    (hne : ∏ i : I₆_set, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) ≠ 0) :
    l = l₆_fn ∧ ∀ i ∈ Z₆_set, σ i = σ₆_perm i := by
  have hcnt := finsupp_sum_zero_count hl
  set Z := Finset.univ.filter (fun i : I₆_set => l i = 0)
  have hZedge : ∀ i ∈ Z, isEdge i.1 (σ i).1 := nonzero_prod_edges σ l hne
  have hcard6 : I₆_set.card = 6 := by decide
  have hZge4 : 4 ≤ Z.card := by omega
  have heb := edge_count_bound I₆_set Z σ hZedge
  rcases heb with ⟨hZsum, h01, h12, h34, h45, h67, h98⟩
  set e01 : ℕ := if ∃ i ∈ Z, i.1 = 0 then 1 else 0
  set e12 : ℕ := if ∃ i ∈ Z, i.1 = 1 then 1 else 0
  set e34 : ℕ := if ∃ i ∈ Z, i.1 = 3 then 1 else 0
  set e45 : ℕ := if ∃ i ∈ Z, i.1 = 4 then 1 else 0
  set e67 : ℕ := if ∃ i ∈ Z, i.1 = 6 then 1 else 0
  set e98 : ℕ := if ∃ i ∈ Z, i.1 = 9 then 1 else 0
  have he67 : e67 = 0 := by
    by_contra h; have h1 : e67 = 1 := by dsimp [e67] at h ⊢; split_ifs at h ⊢ <;> omega
    exact absurd (h67 h1).1 (by decide)
  have he98 : e98 = 0 := by
    by_contra h; have h1 : e98 = 1 := by dsimp [e98] at h ⊢; split_ifs at h ⊢ <;> omega
    exact absurd (h98 h1).1 (by decide)
  have hle1 : e01 ≤ 1 ∧ e12 ≤ 1 ∧ e34 ≤ 1 ∧ e45 ≤ 1 := by
    dsimp [e01, e12, e34, e45]; split_ifs <;> omega
  have hall : e01 = 1 ∧ e12 = 1 ∧ e34 = 1 ∧ e45 = 1 := by omega
  have hZeq4 : Z.card = 4 := by omega
  have hZeq : Z = Z₆_set := by
    have hsub : Z₆_set ⊆ Z := by
      intro i hi
      simp only [Z₆_set, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · have : ∃ j ∈ Z, j.1 = 0 := by have := hall.1; dsimp [e01] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p6_0 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 1 := by have := hall.2.1; dsimp [e12] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p6_1 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 3 := by have := hall.2.2.1; dsimp [e34] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p6_3 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 4 := by have := hall.2.2.2; dsimp [e45] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p6_4 := Subtype.ext hj0; exact hjp ▸ hj
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Z₆_card]; omega)).symm
  constructor
  · ext i
    have hli := hcnt.2 (by omega) i
    rw [hZeq] at hli
    simpa [l₆_apply] using hli
  · intro i hi
    have hv := isEdge_val_eq (hZedge i (hZeq ▸ hi))
    simp only [Z₆_set, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · rw [σ₆_vals.1]; exact Subtype.ext (hv.1 rfl)
    · rw [σ₆_vals.2.1]; exact Subtype.ext (hv.2.1 rfl)
    · rw [σ₆_vals.2.2.2.1]; exact Subtype.ext (hv.2.2.1 rfl)
    · rw [σ₆_vals.2.2.2.2.1]; exact Subtype.ext (hv.2.2.2.1 rfl)

lemma sliceLift_Pinv_6_2_main :
    ∑ σ : Equiv.Perm I₆_set, ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I₆_set) 2,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I₆_set, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) =
    aVar ^ 2 := by
  simp_rw [sum_finsuppAntidiag_kill l₆_fn l₆_sum
    (fun σ => ∀ i ∈ Z₆_set, σ i = σ₆_perm i) sliceLift_Pinv_6_2_hterm]
  let sinks₆ : Fin 2 → I₆_set := ![p6_2, p6_5]
  let sources₆ : Fin 2 → I₆_set := ![p6_3, p6_0]
  have hsinks₆_inj : Function.Injective sinks₆ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [sinks₆, p6_2, p6_5]
  have hdisj₆ : ∀ j : Fin 2, sinks₆ j ∉ Z₆_set := by
    intro j; fin_cases j <;> simp [sinks₆, Z₆_set, p6_0, p6_1, p6_2, p6_3, p6_4, p6_5]
  have hσ₆_sinks : ∀ j : Fin 2, σ₆_perm (sinks₆ j) = sources₆ j := by
    intro j; fin_cases j <;> simp [sinks₆, sources₆, σ₆_vals.2.2.1, σ₆_vals.2.2.2.2.2]
  rw [sum_perm_fix_eq_det Z₆_set sinks₆ sources₆ hsinks₆_inj hdisj₆
    (by rw [Z₆_card]; decide) σ₆_perm hσ₆_sinks (fun σ => ∀ i ∈ Z₆_set, σ i = σ₆_perm i)
    (fun _ => Iff.rfl) (fun i j => PowerSeries.coeff (l₆_fn i) (Amat i.1 j.1))]
  have hZprod : ∏ i ∈ Z₆_set, PowerSeries.coeff (l₆_fn i) (Amat i.1 (σ₆_perm i).1) = 1 := by
    simp only [Z₆_set, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Subtype.mk.injEq, Fin.reduceEq, or_self, not_false_eq_true,
      p6_0, p6_1, p6_3, p6_4]
    have hl0 : l₆_fn p6_0 = 0 ∧ l₆_fn p6_1 = 0 ∧ l₆_fn p6_3 = 0 ∧ l₆_fn p6_4 = 0 := by
      simp [l₆_apply, Z₆_set, p6_0, p6_1, p6_3, p6_4]
    change PowerSeries.coeff (l₆_fn p6_0) (Amat p6_0.1 (σ₆_perm p6_0).1) *
      (PowerSeries.coeff (l₆_fn p6_1) (Amat p6_1.1 (σ₆_perm p6_1).1) *
      (PowerSeries.coeff (l₆_fn p6_3) (Amat p6_3.1 (σ₆_perm p6_3).1) *
       PowerSeries.coeff (l₆_fn p6_4) (Amat p6_4.1 (σ₆_perm p6_4).1))) = 1
    rw [hl0.1, hl0.2.1, hl0.2.2.1, hl0.2.2.2,
      σ₆_vals.1, σ₆_vals.2.1, σ₆_vals.2.2.2.1, σ₆_vals.2.2.2.2.1]
    simp [p6_0, p6_1, p6_2, p6_3, p6_4, p6_5, Amat_coeff_zero, n₀Mat_on_edges]
  rw [σ₆_sign, hZprod, one_mul, neg_one_zsmul, Matrix.det_fin_two]
  have hl1 : l₆_fn (sinks₆ 0) = 1 ∧ l₆_fn (sinks₆ 1) = 1 := by
    simp [sinks₆, l₆_apply, Z₆_set, p6_0, p6_1, p6_2, p6_3, p6_4, p6_5]
  simp only [Matrix.of_apply, hl1.1, hl1.2, Amat_coeff_one]
  change -(Xvar 0 2 3 * Xvar 0 5 0 - Xvar 0 2 0 * Xvar 0 5 3) = aVar ^ 2
  simp only [Xvar0_row2, Xvar0_row5]
  rw [Svar0_diag 0, Svar0_diag 3, Svar0_lt (by decide : (0 : Fin 12) < 3),
    Svar0_gt (by decide : (0 : Fin 12) < 3)]
  unfold aVar
  ring

lemma sliceLift_Pinv_6_2_other (I : Finset (Fin 12)) (hcard : I.card = 6) (hne : I ≠ I₆_set) :
    ∑ σ : Equiv.Perm I, ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I) 2,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) = 0 := by
  apply Finset.sum_eq_zero; intro σ _
  apply Finset.sum_eq_zero; intro l hl
  by_cases hprod : ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) = 0
  · rw [hprod, smul_zero]
  · exfalso
    have hcnt := finsupp_sum_zero_count (Finset.mem_finsuppAntidiag.mp hl).1
    set Z := Finset.univ.filter (fun i : I => l i = 0)
    have hZedge : ∀ i ∈ Z, isEdge i.1 (σ i).1 := nonzero_prod_edges σ l hprod
    have hZge4 : 4 ≤ Z.card := by omega
    have heb := edge_count_bound I Z σ hZedge
    rcases heb with ⟨hZsum, h01, h12, h34, h45, h67, h98⟩
    set e01 : ℕ := if ∃ i ∈ Z, i.1 = 0 then 1 else 0
    set e12 : ℕ := if ∃ i ∈ Z, i.1 = 1 then 1 else 0
    set e34 : ℕ := if ∃ i ∈ Z, i.1 = 3 then 1 else 0
    set e45 : ℕ := if ∃ i ∈ Z, i.1 = 4 then 1 else 0
    set e67 : ℕ := if ∃ i ∈ Z, i.1 = 6 then 1 else 0
    set e98 : ℕ := if ∃ i ∈ Z, i.1 = 9 then 1 else 0
    have hle1 : e01 ≤ 1 ∧ e12 ≤ 1 ∧ e34 ≤ 1 ∧ e45 ≤ 1 ∧ e67 ≤ 1 ∧ e98 ≤ 1 := by
      dsimp [e01, e12, e34, e45, e67, e98]; split_ifs <;> omega
    have hbd := card_ge_of_edges I e01 e12 e34 e45 e67 e98
      hle1.1 hle1.2.1 hle1.2.2.1 hle1.2.2.2.1 hle1.2.2.2.2.1 hle1.2.2.2.2.2
      h01 h12 h34 h45 h67 h98
    rw [hcard] at hbd
    have hall : e01 = 1 ∧ e12 = 1 ∧ e34 = 1 ∧ e45 = 1 := by
      split_ifs at hbd <;> omega
    have hsub : I₆_set ⊆ I := by
      intro x hx
      simp only [I₆_set, Finset.mem_insert, Finset.mem_singleton] at hx
      have ha := h01 hall.1; have hb := h12 hall.2.1
      have hc := h34 hall.2.2.1; have hd := h45 hall.2.2.2
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha.1
      · exact ha.2
      · exact hb.2
      · exact hc.1
      · exact hc.2
      · exact hd.2
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm

/-- Evaluate `sliceLift (Pinv 6 2) = aVar ^ 2`. -/
lemma sliceLift_Pinv_6_2 : sliceLift (Pinv 6 2) = aVar ^ 2 := by
  rw [sliceLift_Pinv, charpoly_coeff_expand 6 2 (by decide) (by decide)]
  have hI₆_mem : I₆_set ∈ (Finset.univ : Finset (Fin 12)).powersetCard 6 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
  rw [Finset.sum_eq_single I₆_set]
  · exact sliceLift_Pinv_6_2_main
  · intro I hI hne
    exact sliceLift_Pinv_6_2_other I (Finset.mem_powersetCard.mp hI).2 hne
  · intro h; exact absurd hI₆_mem h

/-- Support characterization for `I₁_set` at order `m = 3`. -/
lemma sliceLift_Pinv_8_3_part1_hterm (σ : Equiv.Perm I₁_set) (l : I₁_set →₀ ℕ)
    (hl : ∑ i : I₁_set, l i = 3)
    (hne : ∏ i : I₁_set, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) ≠ 0) :
    l = l₁_fn ∧ ∀ i ∈ Z₁_set, σ i = σ₁_perm i := by
  have hcnt := finsupp_sum_zero_count hl
  set Z := Finset.univ.filter (fun i : I₁_set => l i = 0)
  have hZedge : ∀ i ∈ Z, isEdge i.1 (σ i).1 := nonzero_prod_edges σ l hne
  have hcard8 : I₁_set.card = 8 := by decide
  have hZge5 : 5 ≤ Z.card := by omega
  have heb := edge_count_bound I₁_set Z σ hZedge
  rcases heb with ⟨hZsum, h01, h12, h34, h45, h67, h98⟩
  set e01 : ℕ := if ∃ i ∈ Z, i.1 = 0 then 1 else 0
  set e12 : ℕ := if ∃ i ∈ Z, i.1 = 1 then 1 else 0
  set e34 : ℕ := if ∃ i ∈ Z, i.1 = 3 then 1 else 0
  set e45 : ℕ := if ∃ i ∈ Z, i.1 = 4 then 1 else 0
  set e67 : ℕ := if ∃ i ∈ Z, i.1 = 6 then 1 else 0
  set e98 : ℕ := if ∃ i ∈ Z, i.1 = 9 then 1 else 0
  have he98 : e98 = 0 := by
    by_contra h; have h1 : e98 = 1 := by dsimp [e98] at h ⊢; split_ifs at h ⊢ <;> omega
    exact absurd (h98 h1).1 (by decide)
  have hle1 : e01 ≤ 1 ∧ e12 ≤ 1 ∧ e34 ≤ 1 ∧ e45 ≤ 1 ∧ e67 ≤ 1 := by
    dsimp [e01, e12, e34, e45, e67]; split_ifs <;> omega
  have hall : e01 = 1 ∧ e12 = 1 ∧ e34 = 1 ∧ e45 = 1 ∧ e67 = 1 := by omega
  have hZeq5 : Z.card = 5 := by omega
  have hZeq : Z = Z₁_set := by
    have hsub : Z₁_set ⊆ Z := by
      intro i hi
      simp only [Z₁_set, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · have : ∃ j ∈ Z, j.1 = 0 := by have := hall.1; dsimp [e01] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p1_0 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 1 := by have := hall.2.1; dsimp [e12] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p1_1 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 3 := by have := hall.2.2.1; dsimp [e34] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p1_3 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 4 := by have := hall.2.2.2.1; dsimp [e45] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p1_4 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 6 := by have := hall.2.2.2.2; dsimp [e67] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p1_6 := Subtype.ext hj0; exact hjp ▸ hj
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Z₁_card]; omega)).symm
  constructor
  · ext i
    have hli := hcnt.2 (by omega) i
    rw [hZeq] at hli
    simpa [l₁_apply] using hli
  · intro i hi
    have hv := isEdge_val_eq (hZedge i (hZeq ▸ hi))
    simp only [Z₁_set, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [σ₁_vals.1]; exact Subtype.ext (hv.1 rfl)
    · rw [σ₁_vals.2.1]; exact Subtype.ext (hv.2.1 rfl)
    · rw [σ₁_vals.2.2.2.1]; exact Subtype.ext (hv.2.2.1 rfl)
    · rw [σ₁_vals.2.2.2.2.1]; exact Subtype.ext (hv.2.2.2.1 rfl)
    · rw [σ₁_vals.2.2.2.2.2.2.1]; exact Subtype.ext (hv.2.2.2.2.1 rfl)

lemma sliceLift_Pinv_8_3_part1 :
    ∑ σ : Equiv.Perm I₁_set, ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I₁_set) 3,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I₁_set, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) =
    aVar * pfVar := by
  simp_rw [sum_finsuppAntidiag_kill l₁_fn l₁_sum
    (fun σ => ∀ i ∈ Z₁_set, σ i = σ₁_perm i) sliceLift_Pinv_8_3_part1_hterm]
  let sinks₁ : Fin 3 → I₁_set := ![p1_2, p1_5, p1_7]
  let sources₁ : Fin 3 → I₁_set := ![p1_0, p1_3, p1_6]
  have hsinks₁_inj : Function.Injective sinks₁ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [sinks₁, p1_2, p1_5, p1_7]
  have hdisj₁ : ∀ j : Fin 3, sinks₁ j ∉ Z₁_set := by
    intro j; fin_cases j <;> simp [sinks₁, Z₁_set, p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7]
  have hσ₁_sinks : ∀ j : Fin 3, σ₁_perm (sinks₁ j) = sources₁ j := by
    intro j; fin_cases j <;> simp [sinks₁, sources₁, σ₁_vals.2.2.1, σ₁_vals.2.2.2.2.2.1,
      σ₁_vals.2.2.2.2.2.2.2]
  rw [sum_perm_fix_eq_det Z₁_set sinks₁ sources₁ hsinks₁_inj hdisj₁
    (by rw [Z₁_card]; decide) σ₁_perm hσ₁_sinks (fun σ => ∀ i ∈ Z₁_set, σ i = σ₁_perm i)
    (fun _ => Iff.rfl) (fun i j => PowerSeries.coeff (l₁_fn i) (Amat i.1 j.1))]
  have hZprod : ∏ i ∈ Z₁_set, PowerSeries.coeff (l₁_fn i) (Amat i.1 (σ₁_perm i).1) = 1 := by
    simp only [Z₁_set, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Subtype.mk.injEq, Fin.reduceEq, or_self, not_false_eq_true,
      p1_0, p1_1, p1_3, p1_4, p1_6]
    have hl0 : l₁_fn p1_0 = 0 ∧ l₁_fn p1_1 = 0 ∧ l₁_fn p1_3 = 0 ∧ l₁_fn p1_4 = 0 ∧ l₁_fn p1_6 = 0 := by
      simp [l₁_apply, Z₁_set, p1_0, p1_1, p1_3, p1_4, p1_6]
    change PowerSeries.coeff (l₁_fn p1_0) (Amat p1_0.1 (σ₁_perm p1_0).1) *
      (PowerSeries.coeff (l₁_fn p1_1) (Amat p1_1.1 (σ₁_perm p1_1).1) *
      (PowerSeries.coeff (l₁_fn p1_3) (Amat p1_3.1 (σ₁_perm p1_3).1) *
      (PowerSeries.coeff (l₁_fn p1_4) (Amat p1_4.1 (σ₁_perm p1_4).1) *
       PowerSeries.coeff (l₁_fn p1_6) (Amat p1_6.1 (σ₁_perm p1_6).1)))) = 1
    rw [hl0.1, hl0.2.1, hl0.2.2.1, hl0.2.2.2.1, hl0.2.2.2.2,
      σ₁_vals.1, σ₁_vals.2.1, σ₁_vals.2.2.2.1, σ₁_vals.2.2.2.2.1, σ₁_vals.2.2.2.2.2.2.1]
    simp [p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7, Amat_coeff_zero, n₀Mat_on_edges]
  rw [σ₁_sign, hZprod, one_mul, neg_one_zsmul]
  have hmat : (Matrix.of fun a b : Fin 3 =>
      PowerSeries.coeff (l₁_fn (sinks₁ a)) (Amat (sinks₁ a).1 (sources₁ b).1)) = M₃_part1 := by
    ext a b
    have hl1 : l₁_fn (sinks₁ a) = 1 := by
      fin_cases a <;> simp [sinks₁, l₁_apply, Z₁_set, p1_0, p1_1, p1_2, p1_3, p1_4, p1_5, p1_6, p1_7]
    have hs : (sinks₁ a).1 = (![2, 5, 7] : Fin 3 → Fin 12) a := by fin_cases a <;> rfl
    have hsrc : (sources₁ b).1 = (![0, 3, 6] : Fin 3 → Fin 12) b := by fin_cases b <;> rfl
    simp only [Matrix.of_apply, M₃_part1, hl1, Amat_coeff_one, hs, hsrc]
  rw [hmat]
  exact det3_part1

/-- Support characterization for `I₂_set` at order `m = 3`. -/
lemma sliceLift_Pinv_8_3_part2_hterm (σ : Equiv.Perm I₂_set) (l : I₂_set →₀ ℕ)
    (hl : ∑ i : I₂_set, l i = 3)
    (hne : ∏ i : I₂_set, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) ≠ 0) :
    l = l₂_fn ∧ ∀ i ∈ Z₂_set, σ i = σ₂_perm i := by
  have hcnt := finsupp_sum_zero_count hl
  set Z := Finset.univ.filter (fun i : I₂_set => l i = 0)
  have hZedge : ∀ i ∈ Z, isEdge i.1 (σ i).1 := nonzero_prod_edges σ l hne
  have hcard8 : I₂_set.card = 8 := by decide
  have hZge5 : 5 ≤ Z.card := by omega
  have heb := edge_count_bound I₂_set Z σ hZedge
  rcases heb with ⟨hZsum, h01, h12, h34, h45, h67, h98⟩
  set e01 : ℕ := if ∃ i ∈ Z, i.1 = 0 then 1 else 0
  set e12 : ℕ := if ∃ i ∈ Z, i.1 = 1 then 1 else 0
  set e34 : ℕ := if ∃ i ∈ Z, i.1 = 3 then 1 else 0
  set e45 : ℕ := if ∃ i ∈ Z, i.1 = 4 then 1 else 0
  set e67 : ℕ := if ∃ i ∈ Z, i.1 = 6 then 1 else 0
  set e98 : ℕ := if ∃ i ∈ Z, i.1 = 9 then 1 else 0
  have he67 : e67 = 0 := by
    by_contra h; have h1 : e67 = 1 := by dsimp [e67] at h ⊢; split_ifs at h ⊢ <;> omega
    exact absurd (h67 h1).1 (by decide)
  have hle1 : e01 ≤ 1 ∧ e12 ≤ 1 ∧ e34 ≤ 1 ∧ e45 ≤ 1 ∧ e98 ≤ 1 := by
    dsimp [e01, e12, e34, e45, e98]; split_ifs <;> omega
  have hall : e01 = 1 ∧ e12 = 1 ∧ e34 = 1 ∧ e45 = 1 ∧ e98 = 1 := by omega
  have hZeq5 : Z.card = 5 := by omega
  have hZeq : Z = Z₂_set := by
    have hsub : Z₂_set ⊆ Z := by
      intro i hi
      simp only [Z₂_set, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · have : ∃ j ∈ Z, j.1 = 0 := by have := hall.1; dsimp [e01] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p2_0 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 1 := by have := hall.2.1; dsimp [e12] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p2_1 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 3 := by have := hall.2.2.1; dsimp [e34] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p2_3 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 4 := by have := hall.2.2.2.1; dsimp [e45] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p2_4 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 9 := by have := hall.2.2.2.2; dsimp [e98] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p2_9 := Subtype.ext hj0; exact hjp ▸ hj
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Z₂_card]; omega)).symm
  constructor
  · ext i
    have hli := hcnt.2 (by omega) i
    rw [hZeq] at hli
    simpa [l₂_apply] using hli
  · intro i hi
    have hv := isEdge_val_eq (hZedge i (hZeq ▸ hi))
    simp only [Z₂_set, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rw [σ₂_vals.1]; exact Subtype.ext (hv.1 rfl)
    · rw [σ₂_vals.2.1]; exact Subtype.ext (hv.2.1 rfl)
    · rw [σ₂_vals.2.2.2.1]; exact Subtype.ext (hv.2.2.1 rfl)
    · rw [σ₂_vals.2.2.2.2.1]; exact Subtype.ext (hv.2.2.2.1 rfl)
    · rw [σ₂_vals.2.2.2.2.2.2.1]; exact Subtype.ext (hv.2.2.2.2.2 rfl)

lemma sliceLift_Pinv_8_3_part2 :
    ∑ σ : Equiv.Perm I₂_set, ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I₂_set) 3,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I₂_set, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) =
    aVar * pfVar := by
  simp_rw [sum_finsuppAntidiag_kill l₂_fn l₂_sum
    (fun σ => ∀ i ∈ Z₂_set, σ i = σ₂_perm i) sliceLift_Pinv_8_3_part2_hterm]
  let sinks₂ : Fin 3 → I₂_set := ![p2_2, p2_5, p2_8]
  let sources₂ : Fin 3 → I₂_set := ![p2_0, p2_3, p2_9]
  have hsinks₂_inj : Function.Injective sinks₂ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [sinks₂, p2_2, p2_5, p2_8]
  have hdisj₂ : ∀ j : Fin 3, sinks₂ j ∉ Z₂_set := by
    intro j; fin_cases j <;> simp [sinks₂, Z₂_set, p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_8, p2_9]
  have hσ₂_sinks : ∀ j : Fin 3, σ₂_perm (sinks₂ j) = sources₂ j := by
    intro j; fin_cases j <;> simp [sinks₂, sources₂, σ₂_vals.2.2.1, σ₂_vals.2.2.2.2.2.1,
      σ₂_vals.2.2.2.2.2.2.2]
  rw [sum_perm_fix_eq_det Z₂_set sinks₂ sources₂ hsinks₂_inj hdisj₂
    (by rw [Z₂_card]; decide) σ₂_perm hσ₂_sinks (fun σ => ∀ i ∈ Z₂_set, σ i = σ₂_perm i)
    (fun _ => Iff.rfl) (fun i j => PowerSeries.coeff (l₂_fn i) (Amat i.1 j.1))]
  have hZprod : ∏ i ∈ Z₂_set, PowerSeries.coeff (l₂_fn i) (Amat i.1 (σ₂_perm i).1) = -1 := by
    simp only [Z₂_set, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Subtype.mk.injEq, Fin.reduceEq, or_self, not_false_eq_true,
      p2_0, p2_1, p2_3, p2_4, p2_9]
    have hl0 : l₂_fn p2_0 = 0 ∧ l₂_fn p2_1 = 0 ∧ l₂_fn p2_3 = 0 ∧ l₂_fn p2_4 = 0 ∧ l₂_fn p2_9 = 0 := by
      simp [l₂_apply, Z₂_set, p2_0, p2_1, p2_3, p2_4, p2_9]
    change PowerSeries.coeff (l₂_fn p2_0) (Amat p2_0.1 (σ₂_perm p2_0).1) *
      (PowerSeries.coeff (l₂_fn p2_1) (Amat p2_1.1 (σ₂_perm p2_1).1) *
      (PowerSeries.coeff (l₂_fn p2_3) (Amat p2_3.1 (σ₂_perm p2_3).1) *
      (PowerSeries.coeff (l₂_fn p2_4) (Amat p2_4.1 (σ₂_perm p2_4).1) *
       PowerSeries.coeff (l₂_fn p2_9) (Amat p2_9.1 (σ₂_perm p2_9).1)))) = -1
    rw [hl0.1, hl0.2.1, hl0.2.2.1, hl0.2.2.2.1, hl0.2.2.2.2,
      σ₂_vals.1, σ₂_vals.2.1, σ₂_vals.2.2.2.1, σ₂_vals.2.2.2.2.1, σ₂_vals.2.2.2.2.2.2.1]
    simp [p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_8, p2_9, Amat_coeff_zero, n₀Mat_on_edges]
  rw [σ₂_sign, hZprod, neg_one_zsmul, neg_one_mul, neg_neg]
  have hmat : (Matrix.of fun a b : Fin 3 =>
      PowerSeries.coeff (l₂_fn (sinks₂ a)) (Amat (sinks₂ a).1 (sources₂ b).1)) = M₃_part2 := by
    ext a b
    have hl1 : l₂_fn (sinks₂ a) = 1 := by
      fin_cases a <;> simp [sinks₂, l₂_apply, Z₂_set, p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_8, p2_9]
    have hs : (sinks₂ a).1 = (![2, 5, 8] : Fin 3 → Fin 12) a := by fin_cases a <;> rfl
    have hsrc : (sources₂ b).1 = (![0, 3, 9] : Fin 3 → Fin 12) b := by fin_cases b <;> rfl
    simp only [Matrix.of_apply, M₃_part2, hl1, Amat_coeff_one, hs, hsrc]
  rw [hmat]
  exact det3_part2

lemma sliceLift_Pinv_8_3_other (I : Finset (Fin 12)) (hcard : I.card = 8)
    (hnot : I ∉ ({I₁_set, I₂_set} : Finset (Finset (Fin 12)))) :
    ∑ σ : Equiv.Perm I, ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I) 3,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) = 0 := by
  apply Finset.sum_eq_zero; intro σ _
  apply Finset.sum_eq_zero; intro l hl
  by_cases hprod : ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) = 0
  · rw [hprod, smul_zero]
  · exfalso
    have hcnt := finsupp_sum_zero_count (Finset.mem_finsuppAntidiag.mp hl).1
    set Z := Finset.univ.filter (fun i : I => l i = 0)
    have hZedge : ∀ i ∈ Z, isEdge i.1 (σ i).1 := nonzero_prod_edges σ l hprod
    have hZge5 : 5 ≤ Z.card := by omega
    have heb := edge_count_bound I Z σ hZedge
    rcases heb with ⟨hZsum, h01, h12, h34, h45, h67, h98⟩
    set e01 : ℕ := if ∃ i ∈ Z, i.1 = 0 then 1 else 0
    set e12 : ℕ := if ∃ i ∈ Z, i.1 = 1 then 1 else 0
    set e34 : ℕ := if ∃ i ∈ Z, i.1 = 3 then 1 else 0
    set e45 : ℕ := if ∃ i ∈ Z, i.1 = 4 then 1 else 0
    set e67 : ℕ := if ∃ i ∈ Z, i.1 = 6 then 1 else 0
    set e98 : ℕ := if ∃ i ∈ Z, i.1 = 9 then 1 else 0
    have hle1 : e01 ≤ 1 ∧ e12 ≤ 1 ∧ e34 ≤ 1 ∧ e45 ≤ 1 ∧ e67 ≤ 1 ∧ e98 ≤ 1 := by
      dsimp [e01, e12, e34, e45, e67, e98]; split_ifs <;> omega
    have hbd := card_ge_of_edges I e01 e12 e34 e45 e67 e98
      hle1.1 hle1.2.1 hle1.2.2.1 hle1.2.2.2.1 hle1.2.2.2.2.1 hle1.2.2.2.2.2
      h01 h12 h34 h45 h67 h98
    rw [hcard] at hbd
    have hcases : (e01 = 1 ∧ e12 = 1 ∧ e34 = 1 ∧ e45 = 1 ∧ e67 = 1) ∨
        (e01 = 1 ∧ e12 = 1 ∧ e34 = 1 ∧ e45 = 1 ∧ e98 = 1) := by
      split_ifs at hbd <;> omega
    apply hnot
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with ⟨ha, hb, hc, hd, he⟩ | ⟨ha, hb, hc, hd, he⟩
    · left
      have hsub : I₁_set ⊆ I := by
        intro x hx; simp only [I₁_set, Finset.mem_insert, Finset.mem_singleton] at hx
        have h1 := h01 ha; have h2 := h12 hb; have h3 := h34 hc; have h4 := h45 hd; have h5 := h67 he
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2
        · exact h2.2
        · exact h3.1
        · exact h3.2
        · exact h4.2
        · exact h5.1
        · exact h5.2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm
    · right
      have hsub : I₂_set ⊆ I := by
        intro x hx; simp only [I₂_set, Finset.mem_insert, Finset.mem_singleton] at hx
        have h1 := h01 ha; have h2 := h12 hb; have h3 := h34 hc; have h4 := h45 hd; have h5 := h98 he
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h1.1
        · exact h1.2
        · exact h2.2
        · exact h3.1
        · exact h3.2
        · exact h4.2
        · exact h5.1
        · exact h5.2
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm

/-- Evaluate `sliceLift (Pinv 8 3) = 2 * aVar * pfVar`. -/
lemma sliceLift_Pinv_8_3 : sliceLift (Pinv 8 3) = 2 * aVar * pfVar := by
  rw [sliceLift_Pinv, charpoly_coeff_expand 8 3 (by decide) (by decide)]
  have hI₁_mem : I₁_set ∈ (Finset.univ : Finset (Fin 12)).powersetCard 8 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
  have hI₂_mem : I₂_set ∈ (Finset.univ : Finset (Fin 12)).powersetCard 8 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
  have hI₁_ne_I₂ : I₁_set ≠ I₂_set := by decide
  have hsub_two : ({I₁_set, I₂_set} : Finset (Finset (Fin 12))) ⊆
      (Finset.univ : Finset (Fin 12)).powersetCard 8 := by
    intro I hI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub_two]
  · rw [Finset.sum_pair hI₁_ne_I₂, sliceLift_Pinv_8_3_part1, sliceLift_Pinv_8_3_part2]
    ring
  · intro I hI hnot
    exact sliceLift_Pinv_8_3_other I (Finset.mem_powersetCard.mp hI).2 hnot

/-- Support characterization for `I₁₀_set` at order `m = 4`. -/
lemma sliceLift_Pinv_10_4_hterm (σ : Equiv.Perm I₁₀_set) (l : I₁₀_set →₀ ℕ)
    (hl : ∑ i : I₁₀_set, l i = 4)
    (hne : ∏ i : I₁₀_set, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) ≠ 0) :
    l = l₁₀_fn ∧ ∀ i ∈ Z₁₀_set, σ i = σ₁₀_perm i := by
  have hcnt := finsupp_sum_zero_count hl
  set Z := Finset.univ.filter (fun i : I₁₀_set => l i = 0)
  have hZedge : ∀ i ∈ Z, isEdge i.1 (σ i).1 := nonzero_prod_edges σ l hne
  have hcard10 : I₁₀_set.card = 10 := by decide
  have hZge6 : 6 ≤ Z.card := by omega
  have heb := edge_count_bound I₁₀_set Z σ hZedge
  rcases heb with ⟨hZsum, h01, h12, h34, h45, h67, h98⟩
  set e01 : ℕ := if ∃ i ∈ Z, i.1 = 0 then 1 else 0
  set e12 : ℕ := if ∃ i ∈ Z, i.1 = 1 then 1 else 0
  set e34 : ℕ := if ∃ i ∈ Z, i.1 = 3 then 1 else 0
  set e45 : ℕ := if ∃ i ∈ Z, i.1 = 4 then 1 else 0
  set e67 : ℕ := if ∃ i ∈ Z, i.1 = 6 then 1 else 0
  set e98 : ℕ := if ∃ i ∈ Z, i.1 = 9 then 1 else 0
  have hle1 : e01 ≤ 1 ∧ e12 ≤ 1 ∧ e34 ≤ 1 ∧ e45 ≤ 1 ∧ e67 ≤ 1 ∧ e98 ≤ 1 := by
    dsimp [e01, e12, e34, e45, e67, e98]; split_ifs <;> omega
  have hall : e01 = 1 ∧ e12 = 1 ∧ e34 = 1 ∧ e45 = 1 ∧ e67 = 1 ∧ e98 = 1 := by omega
  have hZeq6 : Z.card = 6 := by omega
  have hZeq : Z = Z₁₀_set := by
    have hsub : Z₁₀_set ⊆ Z := by
      intro i hi
      simp only [Z₁₀_set, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · have : ∃ j ∈ Z, j.1 = 0 := by have := hall.1; dsimp [e01] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p10_0 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 1 := by have := hall.2.1; dsimp [e12] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p10_1 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 3 := by have := hall.2.2.1; dsimp [e34] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p10_3 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 4 := by have := hall.2.2.2.1; dsimp [e45] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p10_4 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 6 := by have := hall.2.2.2.2.1; dsimp [e67] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p10_6 := Subtype.ext hj0; exact hjp ▸ hj
      · have : ∃ j ∈ Z, j.1 = 9 := by have := hall.2.2.2.2.2; dsimp [e98] at this; split_ifs at this with hx; exact hx
        rcases this with ⟨j, hj, hj0⟩; have hjp : j = p10_9 := Subtype.ext hj0; exact hjp ▸ hj
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Z₁₀_card]; omega)).symm
  constructor
  · ext i
    have hli := hcnt.2 (by omega) i
    rw [hZeq] at hli
    simpa [l₁₀_apply] using hli
  · intro i hi
    have hv := isEdge_val_eq (hZedge i (hZeq ▸ hi))
    simp only [Z₁₀_set, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [σ₁₀_vals.1]; exact Subtype.ext (hv.1 rfl)
    · rw [σ₁₀_vals.2.1]; exact Subtype.ext (hv.2.1 rfl)
    · rw [σ₁₀_vals.2.2.2.1]; exact Subtype.ext (hv.2.2.1 rfl)
    · rw [σ₁₀_vals.2.2.2.2.1]; exact Subtype.ext (hv.2.2.2.1 rfl)
    · rw [σ₁₀_vals.2.2.2.2.2.2.1]; exact Subtype.ext (hv.2.2.2.2.1 rfl)
    · rw [σ₁₀_vals.2.2.2.2.2.2.2.2.1]; exact Subtype.ext (hv.2.2.2.2.2 rfl)

lemma sliceLift_Pinv_10_4_main :
    ∑ σ : Equiv.Perm I₁₀_set, ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I₁₀_set) 4,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I₁₀_set, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) =
    pfVar ^ 2 := by
  simp_rw [sum_finsuppAntidiag_kill l₁₀_fn l₁₀_sum
    (fun σ => ∀ i ∈ Z₁₀_set, σ i = σ₁₀_perm i) sliceLift_Pinv_10_4_hterm]
  let sinks₄ : Fin 4 → I₁₀_set := ![p10_2, p10_5, p10_7, p10_8]
  let sources₄ : Fin 4 → I₁₀_set := ![p10_0, p10_3, p10_6, p10_9]
  have hsinks₄_inj : Function.Injective sinks₄ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [sinks₄, p10_2, p10_5, p10_7, p10_8]
  have hdisj₄ : ∀ j : Fin 4, sinks₄ j ∉ Z₁₀_set := by
    intro j; fin_cases j <;>
      simp [sinks₄, Z₁₀_set, p10_0, p10_1, p10_2, p10_3, p10_4, p10_5, p10_6, p10_7, p10_8, p10_9]
  have hσ₁₀_sinks : ∀ j : Fin 4, σ₁₀_perm (sinks₄ j) = sources₄ j := by
    intro j; fin_cases j <;> simp [sinks₄, sources₄, σ₁₀_vals.2.2.1, σ₁₀_vals.2.2.2.2.2.1,
      σ₁₀_vals.2.2.2.2.2.2.2.1, σ₁₀_vals.2.2.2.2.2.2.2.2.2]
  rw [sum_perm_fix_eq_det Z₁₀_set sinks₄ sources₄ hsinks₄_inj hdisj₄
    (by rw [Z₁₀_card]; decide) σ₁₀_perm hσ₁₀_sinks (fun σ => ∀ i ∈ Z₁₀_set, σ i = σ₁₀_perm i)
    (fun _ => Iff.rfl) (fun i j => PowerSeries.coeff (l₁₀_fn i) (Amat i.1 j.1))]
  have hZprod : ∏ i ∈ Z₁₀_set, PowerSeries.coeff (l₁₀_fn i) (Amat i.1 (σ₁₀_perm i).1) = -1 := by
    simp only [Z₁₀_set, Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.prod_singleton, Subtype.mk.injEq, Fin.reduceEq, or_self, not_false_eq_true,
      p10_0, p10_1, p10_3, p10_4, p10_6, p10_9]
    have hl0 : l₁₀_fn p10_0 = 0 ∧ l₁₀_fn p10_1 = 0 ∧ l₁₀_fn p10_3 = 0 ∧
        l₁₀_fn p10_4 = 0 ∧ l₁₀_fn p10_6 = 0 ∧ l₁₀_fn p10_9 = 0 := by
      simp [l₁₀_apply, Z₁₀_set, p10_0, p10_1, p10_3, p10_4, p10_6, p10_9]
    change PowerSeries.coeff (l₁₀_fn p10_0) (Amat p10_0.1 (σ₁₀_perm p10_0).1) *
      (PowerSeries.coeff (l₁₀_fn p10_1) (Amat p10_1.1 (σ₁₀_perm p10_1).1) *
      (PowerSeries.coeff (l₁₀_fn p10_3) (Amat p10_3.1 (σ₁₀_perm p10_3).1) *
      (PowerSeries.coeff (l₁₀_fn p10_4) (Amat p10_4.1 (σ₁₀_perm p10_4).1) *
      (PowerSeries.coeff (l₁₀_fn p10_6) (Amat p10_6.1 (σ₁₀_perm p10_6).1) *
       PowerSeries.coeff (l₁₀_fn p10_9) (Amat p10_9.1 (σ₁₀_perm p10_9).1))))) = -1
    rw [hl0.1, hl0.2.1, hl0.2.2.1, hl0.2.2.2.1, hl0.2.2.2.2.1, hl0.2.2.2.2.2,
      σ₁₀_vals.1, σ₁₀_vals.2.1, σ₁₀_vals.2.2.2.1, σ₁₀_vals.2.2.2.2.1,
      σ₁₀_vals.2.2.2.2.2.2.1, σ₁₀_vals.2.2.2.2.2.2.2.2.1]
    simp [p10_0, p10_1, p10_2, p10_3, p10_4, p10_5, p10_6, p10_7, p10_8, p10_9,
      Amat_coeff_zero, n₀Mat_on_edges]
  rw [σ₁₀_sign, hZprod, one_zsmul, neg_one_mul]
  have hmat : (Matrix.of fun a b : Fin 4 =>
      PowerSeries.coeff (l₁₀_fn (sinks₄ a)) (Amat (sinks₄ a).1 (sources₄ b).1)) = M₄_main := by
    ext a b
    have hl1 : l₁₀_fn (sinks₄ a) = 1 := by
      fin_cases a <;> simp [sinks₄, l₁₀_apply, Z₁₀_set, p10_0, p10_1, p10_2, p10_3, p10_4,
        p10_5, p10_6, p10_7, p10_8, p10_9]
    have hs : (sinks₄ a).1 = (![2, 5, 7, 8] : Fin 4 → Fin 12) a := by fin_cases a <;> rfl
    have hsrc : (sources₄ b).1 = (![0, 3, 6, 9] : Fin 4 → Fin 12) b := by fin_cases b <;> rfl
    simp only [Matrix.of_apply, M₄_main, hl1, Amat_coeff_one, hs, hsrc]
  rw [hmat]
  exact det4_main

lemma sliceLift_Pinv_10_4_other (I : Finset (Fin 12)) (hcard : I.card = 10) (hne : I ≠ I₁₀_set) :
    ∑ σ : Equiv.Perm I, ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset I) 4,
      (Equiv.Perm.sign σ : ℤ) • ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) = 0 := by
  apply Finset.sum_eq_zero; intro σ _
  apply Finset.sum_eq_zero; intro l hl
  by_cases hprod : ∏ i : I, PowerSeries.coeff (l i) (Amat i.1 (σ i).1) = 0
  · rw [hprod, smul_zero]
  · exfalso
    have hcnt := finsupp_sum_zero_count (Finset.mem_finsuppAntidiag.mp hl).1
    set Z := Finset.univ.filter (fun i : I => l i = 0)
    have hZedge : ∀ i ∈ Z, isEdge i.1 (σ i).1 := nonzero_prod_edges σ l hprod
    have hZge6 : 6 ≤ Z.card := by omega
    have heb := edge_count_bound I Z σ hZedge
    rcases heb with ⟨hZsum, h01, h12, h34, h45, h67, h98⟩
    set e01 : ℕ := if ∃ i ∈ Z, i.1 = 0 then 1 else 0
    set e12 : ℕ := if ∃ i ∈ Z, i.1 = 1 then 1 else 0
    set e34 : ℕ := if ∃ i ∈ Z, i.1 = 3 then 1 else 0
    set e45 : ℕ := if ∃ i ∈ Z, i.1 = 4 then 1 else 0
    set e67 : ℕ := if ∃ i ∈ Z, i.1 = 6 then 1 else 0
    set e98 : ℕ := if ∃ i ∈ Z, i.1 = 9 then 1 else 0
    have hle1 : e01 ≤ 1 ∧ e12 ≤ 1 ∧ e34 ≤ 1 ∧ e45 ≤ 1 ∧ e67 ≤ 1 ∧ e98 ≤ 1 := by
      dsimp [e01, e12, e34, e45, e67, e98]; split_ifs <;> omega
    have hall : e01 = 1 ∧ e12 = 1 ∧ e34 = 1 ∧ e45 = 1 ∧ e67 = 1 ∧ e98 = 1 := by omega
    have hsub : I₁₀_set ⊆ I := by
      intro x hx; simp only [I₁₀_set, Finset.mem_insert, Finset.mem_singleton] at hx
      have h1 := h01 hall.1; have h2 := h12 hall.2.1; have h3 := h34 hall.2.2.1
      have h4 := h45 hall.2.2.2.1; have h5 := h67 hall.2.2.2.2.1; have h6 := h98 hall.2.2.2.2.2
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2
      · exact h2.2
      · exact h3.1
      · exact h3.2
      · exact h4.2
      · exact h5.1
      · exact h5.2
      · exact h6.1
      · exact h6.2
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)).symm

/-- Evaluate `sliceLift (Pinv 10 4) = pfVar ^ 2`. -/
lemma sliceLift_Pinv_10_4 : sliceLift (Pinv 10 4) = pfVar ^ 2 := by
  rw [sliceLift_Pinv, charpoly_coeff_expand 10 4 (by decide) (by decide)]
  have hI₁₀_mem : I₁₀_set ∈ (Finset.univ : Finset (Fin 12)).powersetCard 10 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
  rw [Finset.sum_eq_single I₁₀_set]
  · exact sliceLift_Pinv_10_4_main
  · intro I hI hne
    exact sliceLift_Pinv_10_4_other I (Finset.mem_powersetCard.mp hI).2 hne
  · intro h; exact absurd hI₁₀_mem h

end SliceEval

/-! ### Section 7: UFD contradiction and final disproof -/

section FinalDisproof

lemma prime_aVar : Prime aVar := by
  unfold aVar
  set idx : ℕ × UpperPair := (0, ⟨(0, 3), by decide⟩)
  refine ⟨MvPolynomial.X_ne_zero idx, ?_, ?_⟩
  · intro hu
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
    rcases hu with ⟨c, _, hc⟩
    have h0 := congr_arg (MvPolynomial.eval (fun _ => (0 : ℂ))) hc
    have h1 := congr_arg (MvPolynomial.eval (fun p => if p = idx then (1 : ℂ) else 0)) hc
    simp at h0 h1
    exact absurd (h0.trans h1.symm) (by norm_num)
  · intro p q hdvd
    let killIdx : SlicePoly →ₐ[ℂ] SlicePoly :=
      MvPolynomial.aeval fun p => if p = idx then 0 else MvPolynomial.X p
    have hker : ∀ f : SlicePoly, MvPolynomial.X idx ∣ f ↔ killIdx f = 0 := by
      intro f
      constructor
      · rintro ⟨g, rfl⟩
        simp [killIdx]
      · intro hkf
        have hkill_mon : ∀ (m : (ℕ × UpperPair) →₀ ℕ) (c : ℂ),
            killIdx (MvPolynomial.monomial m c) = if m idx = 0 then MvPolynomial.monomial m c else 0 := by
          intro m c
          rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
          have hC : killIdx (MvPolynomial.C c) = MvPolynomial.C c := by simp [killIdx]
          rw [hC]
          by_cases h0 : m idx = 0
          · simp only [h0, ↓reduceIte]
            congr 1
            refine Finsupp.prod_congr fun p hp => ?_
            have hne : p ≠ idx := by rintro rfl; exact (Finsupp.mem_support_iff.mp hp) h0
            simp [killIdx, hne]
          · simp only [h0, ↓reduceIte]
            have hmem : idx ∈ m.support := Finsupp.mem_support_iff.mpr h0
            have hp0 : (m.prod fun p e => killIdx (MvPolynomial.X p ^ e)) = 0 := by
              rw [Finsupp.prod]
              apply Finset.prod_eq_zero hmem
              simp [killIdx, zero_pow h0]
            rw [hp0, mul_zero]
        have hsupp_pos : ∀ m ∈ f.support, m idx ≠ 0 := by
          intro m hm h0
          have hcf : (killIdx f).coeff m = f.coeff m := by
            conv_lhs => rw [f.as_sum]
            rw [map_sum, MvPolynomial.coeff_sum]
            simp_rw [hkill_mon]
            rw [Finset.sum_eq_single m]
            · simp [h0]
            · intro m' _ hne
              split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]
            · intro h; exact absurd hm h
          rw [hkf, MvPolynomial.coeff_zero] at hcf
          exact (MvPolynomial.mem_support_iff.mp hm) hcf.symm
        refine ⟨∑ m ∈ f.support, MvPolynomial.monomial (m - Finsupp.single idx 1) (f.coeff m), ?_⟩
        conv_lhs => rw [f.as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hpos : 1 ≤ m idx := Nat.pos_of_ne_zero (hsupp_pos m hm)
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e (f.coeff m)) ?_
        ext p
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hp : idx = p
        · subst hp; simp only [↓reduceIte]; omega
        · simp only [if_neg hp, Nat.sub_zero, zero_add]
    rw [hker, map_mul, mul_eq_zero] at hdvd
    rcases hdvd with h | h
    · exact Or.inl ((hker p).mpr h)
    · exact Or.inr ((hker q).mpr h)

lemma sliceNegHom_C₆ : sliceNegHom C₆ = aVar ^ 2 := by
  change sliceHom ⟨evalOnXO 𝔤₁₂ n₀ (Pinv 6 2), _⟩ = aVar ^ 2
  rw [sliceHom_evalOnXO, sliceLift_Pinv_6_2]

lemma sliceNegHom_C₈ : sliceNegHom C₈ = 2 * aVar * pfVar := by
  change sliceHom ⟨evalOnXO 𝔤₁₂ n₀ (Pinv 8 3), _⟩ = 2 * aVar * pfVar
  rw [sliceHom_evalOnXO, sliceLift_Pinv_8_3]

lemma sliceNegHom_C₁₀ : sliceNegHom C₁₀ = pfVar ^ 2 := by
  change sliceHom ⟨evalOnXO 𝔤₁₂ n₀ (Pinv 10 4), _⟩ = pfVar ^ 2
  rw [sliceHom_evalOnXO, sliceLift_Pinv_10_4]

lemma sliceNegHom_mul (x y : negativeInvariantRing 𝔤₁₂ n₀) :
    sliceNegHom (x * y) = sliceNegHom x * sliceNegHom y := sliceNegHom.map_mul' x y

lemma sliceNegHom_add (x y : negativeInvariantRing 𝔤₁₂ n₀) :
    sliceNegHom (x + y) = sliceNegHom x + sliceNegHom y := sliceNegHom.map_add' x y

lemma sliceNegHom_four_C₁₀ :
    sliceNegHom ((C₁₀ + C₁₀) + (C₁₀ + C₁₀)) = 4 * pfVar ^ 2 := by
  have h2 : sliceNegHom (C₁₀ + C₁₀) = pfVar ^ 2 + pfVar ^ 2 :=
    (sliceNegHom_add C₁₀ C₁₀).trans (by rw [sliceNegHom_C₁₀])
  exact (sliceNegHom_add (C₁₀ + C₁₀) (C₁₀ + C₁₀)).trans (by rw [h2]; ring)

lemma C₈_sq_eq : C₈ * C₈ = C₆ * ((C₁₀ + C₁₀) + (C₁₀ + C₁₀)) := by
  apply sliceNegHom_injective
  have h1 : sliceNegHom (C₈ * C₈) = (2 * aVar * pfVar) * (2 * aVar * pfVar) :=
    (sliceNegHom_mul C₈ C₈).trans (by rw [sliceNegHom_C₈])
  have h5 : sliceNegHom (C₆ * ((C₁₀ + C₁₀) + (C₁₀ + C₁₀))) = aVar ^ 2 * (4 * pfVar ^ 2) :=
    (sliceNegHom_mul C₆ ((C₁₀ + C₁₀) + (C₁₀ + C₁₀))).trans
      (by rw [sliceNegHom_C₆, sliceNegHom_four_C₁₀])
  have halg : (2 * aVar * pfVar) * (2 * aVar * pfVar) = aVar ^ 2 * (4 * pfVar ^ 2) := by ring
  exact h1.trans (halg.trans h5.symm)

lemma gAct_aVar : gAct aVar = -aVar := by
  simp [gAct, aVar, gSign]

lemma isUnit_of_dvd_aVar_sq {x : SlicePoly} (hpow : x ∣ aVar ^ 2) (hnd : ¬ aVar ∣ x) : IsUnit x := by
  rcases hpow with ⟨w, hw⟩
  have hsq : x * w = aVar * aVar := by simpa [sq] using hw.symm
  by_contra hnu
  have h2 : aVar ∣ w := (prime_aVar.dvd_or_dvd ⟨aVar, hsq⟩).resolve_left hnd
  rcases h2 with ⟨w₁, rfl⟩
  have h3 : x * w₁ = aVar := mul_left_cancel₀ prime_aVar.ne_zero (by linear_combination hsq)
  have h4 : aVar ∣ w₁ := (prime_aVar.dvd_or_dvd ⟨1, by rw [mul_one]; exact h3⟩).resolve_left hnd
  rcases h4 with ⟨w₂, rfl⟩
  have h5 : x * w₂ = 1 := mul_left_cancel₀ prime_aVar.ne_zero (by linear_combination h3)
  exact hnu (IsUnit.of_mul_eq_one w₂ h5)

lemma isUnit_of_sliceNegHom_isUnit (u : negativeInvariantRing 𝔤₁₂ n₀)
    (hu : IsUnit (sliceNegHom u)) : IsUnit u := by
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hu
  rcases hu with ⟨c, hc_unit, huc⟩
  have hu_eq : u = algebraMap ℂ (negativeInvariantRing 𝔤₁₂ n₀) c := by
    apply sliceNegHom_injective
    rw [AlgHom.commutes, MvPolynomial.algebraMap_eq, huc]
  rw [hu_eq]
  exact hc_unit.map (algebraMap ℂ _)

lemma irreducible_C₆ : Irreducible C₆ := by
  constructor
  · intro hu
    have hunit : IsUnit (aVar ^ 2) := by
      rw [← sliceNegHom_C₆]
      exact hu.map sliceNegHom
    have ha_unit : IsUnit aVar := (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp hunit
    exact prime_aVar.not_isUnit ha_unit
  · intro u v huv
    have hslice : sliceNegHom u * sliceNegHom v = aVar ^ 2 := by
      rw [← map_mul, ← huv, sliceNegHom_C₆]
    by_cases hu : aVar ∣ sliceNegHom u
    · by_cases hv : aVar ∣ sliceNegHom v
      · rcases hu with ⟨p, hp⟩
        rcases hv with ⟨q, hq⟩
        have hpq : p * q = 1 := by
          have h1 : aVar ^ 2 * (p * q) = aVar ^ 2 * 1 := by
            calc aVar ^ 2 * (p * q) = (aVar * p) * (aVar * q) := by ring
              _ = sliceNegHom u * sliceNegHom v := by rw [← hp, ← hq]
              _ = aVar ^ 2 * 1 := by rw [hslice, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero 2 prime_aVar.ne_zero) h1
        have hp_unit : IsUnit p := IsUnit.of_mul_eq_one q hpq
        rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced] at hp_unit
        rcases hp_unit with ⟨c, hc_unit, rfl⟩
        have hc0 : c ≠ 0 := hc_unit.ne_zero
        have hg : gAct (sliceNegHom u) = sliceNegHom u := gAct_sliceNegHom u
        rw [hp, map_mul, gAct_aVar] at hg
        have hgC : gAct (MvPolynomial.C c) = MvPolynomial.C c := by simp [gAct]
        rw [hgC] at hg
        have hzero : (2 : ℂ) • (aVar * MvPolynomial.C c) = 0 := by
          have : -aVar * MvPolynomial.C c = aVar * MvPolynomial.C c := hg
          have hadd : aVar * MvPolynomial.C c + aVar * MvPolynomial.C c = 0 := by
            linear_combination -this
          rw [two_smul]
          exact hadd
        have hzero' : aVar * MvPolynomial.C c = 0 :=
          (smul_eq_zero.mp hzero).resolve_left (by norm_num)
        have hC0 : MvPolynomial.C c = (0 : SlicePoly) :=
          (mul_eq_zero.mp hzero').resolve_left prime_aVar.ne_zero
        exact absurd (MvPolynomial.C_injective _ _ (hC0.trans (map_zero _).symm)) hc0
      · exact Or.inr (isUnit_of_sliceNegHom_isUnit v
          (isUnit_of_dvd_aVar_sq ⟨sliceNegHom u, by rw [mul_comm, hslice]⟩ hv))
    · exact Or.inl (isUnit_of_sliceNegHom_isUnit u
        (isUnit_of_dvd_aVar_sq ⟨sliceNegHom v, hslice.symm⟩ hu))

lemma not_aVar_dvd_two_pfVar : ¬ aVar ∣ 2 * pfVar := by
  rintro ⟨q, hq⟩
  let v₀ : ℕ × UpperPair → ℂ := fun p =>
    if p.1 = 0 ∧ (p.2.1 = (0, 6) ∨ p.2.1 = (3, 9)) then 1 else 0
  have hev := congr_arg (MvPolynomial.eval v₀) hq
  have ha0 : MvPolynomial.eval v₀ aVar = 0 := by
    simp [aVar, v₀]
  have hpf : MvPolynomial.eval v₀ pfVar = -1 := by
    simp [pfVar, v₀]
  rw [map_mul, map_mul, map_ofNat, ha0, hpf, zero_mul] at hev
  norm_num at hev

lemma not_prime_C₆ : ¬ Prime C₆ := by
  intro hprime
  have hdvd : C₆ ∣ C₈ * C₈ := ⟨(C₁₀ + C₁₀) + (C₁₀ + C₁₀), C₈_sq_eq⟩
  have hdvd8 : C₆ ∣ C₈ := (hprime.dvd_or_dvd hdvd).elim id id
  rcases hdvd8 with ⟨w, hw⟩
  have hslice := congr_arg sliceNegHom hw
  rw [sliceNegHom_mul, sliceNegHom_C₈, sliceNegHom_C₆] at hslice
  have hcancel : 2 * pfVar = aVar * sliceNegHom w := by
    apply mul_left_cancel₀ prime_aVar.ne_zero
    linear_combination hslice
  exact not_aVar_dvd_two_pfVar ⟨sliceNegHom w, hcancel⟩

end FinalDisproof

end

end OMA.P_mo_83926

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83926.main) := by
  intro hmain
  have : LieAlgebra.IsSimple ℂ OMA.P_mo_83926.𝔤₁₂ := OMA.P_mo_83926.𝔤₁₂_isSimple
  obtain ⟨e⟩ := hmain OMA.P_mo_83926.𝔤₁₂ OMA.P_mo_83926.n₀ OMA.P_mo_83926.n₀_isNilpotent
  have : UniqueFactorizationMonoid (OMA.S_mo_83926.negativeInvariantRing OMA.P_mo_83926.𝔤₁₂ OMA.P_mo_83926.n₀) :=
    e.toMulEquiv.symm.uniqueFactorizationMonoid (MvPolynomial.uniqueFactorizationMonoid _)
  have hprime : Prime OMA.P_mo_83926.C₆ :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp OMA.P_mo_83926.irreducible_C₆
  exact OMA.P_mo_83926.not_prime_C₆ hprime
