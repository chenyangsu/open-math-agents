import Mathlib

/-!
# Coalgebraic characterisation of the hyperfinite II_1 factor

Source: https://mathoverflow.net/questions/2100
Credit: @chenyangsu (acknowledging community plan by @Cameron-Lyons)

Peter Freyd characterised the unit interval [0, 1] as a final coalgebra for a doubling
endofunctor. This formalisation establishes the corresponding coalgebraic characterisation
of the hyperfinite II_1 factor R:

- Objects are unital operator spaces with a distinguished contractive unital state
  (complex vector spaces equipped with matrix norms satisfying Ruan's axioms M1 and M2,
  a unit element of norm 1, and a contractive unital linear functional).
- Morphisms are unital, completely contractive, state-preserving complex linear maps.
- The doubling endofunctor sends X to M_2(X) with matrix norms inherited from M_{2k}(X),
  unit diag(1_X, 1_X), and normalised tracial state (phi(M_00) + phi(M_11)) / 2.
- The hyperfinite II_1 factor R is constructed concretely as the weak-operator-topology
  closure of the finite qubit matrix left multipliers acting on the tracial GNS Hilbert
  space L^2(M_{2^infty}, tau), equipped with its genuine operator-space matrix norms on
  B(H^k) and vector state tau(T) = <Omega, T Omega>.

The main theorem asserts that R is a hyperfinite II_1 factor (faithful tracial state,
trivial centre, projections realising every trace value in [0, 1]), that its unit ball
equals the weak-operator closure of unit-ball finite left multipliers and is completely
isometrically identified with bounded compatible families of 2^n x 2^n matrices under
normalised partial trace, and that R carries an invertible M_2-coalgebra structure
extending the canonical first-qubit 2 x 2 block decomposition which makes R the final
coalgebra for X |-> M_2(X).
-/

namespace OMA.S_mo_2100

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Topology

/-- Binary words of length n indexing the 2^n basis states of n qubits. -/
abbrev Word (n : ℕ) := Fin n → Fin 2

/-- The 2^n x 2^n complex matrix algebra acting on n qubits. -/
abbrev Mat2 (n : ℕ) := Matrix (Word n) (Word n) ℂ

/-- Normalised trace on 2^n x 2^n complex matrices. -/
noncomputable def trNormed {n : ℕ} (A : Mat2 n) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * Matrix.trace A

/-- Canonical unital embedding M_{2^n}(C) -> M_{2^{n+1}}(C) given by A |-> A otimes I_2. -/
def embedStep {n : ℕ} (A : Mat2 n) : Mat2 (n + 1) :=
  Matrix.of fun u v =>
    if u (Fin.last n) = v (Fin.last n) then A (Fin.init u) (Fin.init v) else 0

/-- Normalised partial trace M_{2^{n+1}}(C) -> M_{2^n}(C) tracing out the last qubit. -/
noncomputable def partialTrace {n : ℕ} (B : Mat2 (n + 1)) : Mat2 n :=
  Matrix.of fun u v =>
    ((2 : ℂ)⁻¹) * ∑ c : Fin 2, B (Fin.snoc u c) (Fin.snoc v c)

/-- The (a, b) block of a 2^{n+1} x 2^{n+1} matrix obtained by splitting off the first qubit. -/
def firstQubitBlock {n : ℕ} (A : Mat2 (n + 1)) (a b : Fin 2) : Mat2 n :=
  Matrix.of fun u v => A (Fin.cons a u) (Fin.cons b v)

/-- Real orthonormal basis of M_2(C) with respect to the normalised trace, starting with I_2. -/
def pauliMat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => Matrix.of fun i j => if i = j then 1 else 0
  | 1 => Matrix.of fun i j =>
      match i, j with
      | 0, 0 => 1
      | 1, 1 => -1
      | _, _ => 0
  | 2 => Matrix.of fun i j => if i = j then 0 else 1
  | 3 => Matrix.of fun i j =>
      match i, j with
      | 0, 1 => 1
      | 1, 0 => -1
      | _, _ => 0

/-- Tensor-product orthonormal basis elements of M_{2^n}(C) under the normalised trace. -/
def basisMat {n : ℕ} (p : Fin n → Fin 4) : Mat2 n :=
  Matrix.of fun u v => ∏ j : Fin n, pauliMat (p j) (u j) (v j)

/-- Finitely supported basis-label sequences indexing the tracial GNS Hilbert space. -/
abbrev PauliIndex := ℕ →₀ Fin 4

/-- Prefix of length n of a finitely supported basis-label sequence. -/
def prefixOf (n : ℕ) (s : PauliIndex) : Fin n → Fin 4 :=
  fun i => s i.val

/-- Replace the first n coordinates of a finitely supported basis-label sequence. -/
noncomputable def replacePrefix (n : ℕ) (q : Fin n → Fin 4) (s : PauliIndex) : PauliIndex :=
  s.filter (fun m => n ≤ m) + ∑ i : Fin n, Finsupp.single i.val (q i)

/-- The tracial GNS Hilbert space L^2(M_{2^infty}, tau) in its orthonormal tensor basis. -/
noncomputable abbrev TracialHilbert := lp (fun _ : PauliIndex => ℂ) 2

/-- The cyclic tracial unit vector Omega corresponding to 1 in M_{2^infty}. -/
noncomputable def tracialVacuum : TracialHilbert :=
  lp.single 2 (0 : PauliIndex) (1 : ℂ)

/-- Characterisation of the bounded left-multiplication operator L_A on L^2(M_{2^infty}, tau). -/
def IsLeftMulOp {n : ℕ} (A : Mat2 n) (T : TracialHilbert →L[ℂ] TracialHilbert) : Prop :=
  ∀ s : PauliIndex,
    T (lp.single 2 s 1) =
      ∑ q : Fin n → Fin 4,
        trNormed ((basisMat q)ᴴ * A * basisMat (prefixOf n s)) •
          lp.single 2 (replacePrefix n q s) 1

/-- Finite qubit matrix left multipliers viewed in the weak operator topology. -/
def finiteLeftMultipliers : Set (TracialHilbert →WOT[ℂ] TracialHilbert) :=
  { T | ∃ (n : ℕ) (A : Mat2 n), IsLeftMulOp A (ContinuousLinearMapWOT.toCLM T) }

/-- Unit-ball finite qubit matrix left multipliers viewed in the weak operator topology. -/
def unitBallFiniteLeftMultipliers : Set (TracialHilbert →WOT[ℂ] TracialHilbert) :=
  { T | ∃ (n : ℕ) (A : Mat2 n), ‖A‖ ≤ 1 ∧ IsLeftMulOp A (ContinuousLinearMapWOT.toCLM T) }

/-- The hyperfinite II_1 factor R as the WOT-closed *-subalgebra generated by finite
qubit matrix left multipliers on L^2(M_{2^infty}, tau). -/
noncomputable def hyperfiniteFactor :
    StarSubalgebra ℂ (TracialHilbert →WOT[ℂ] TracialHilbert) :=
  (StarAlgebra.adjoin ℂ finiteLeftMultipliers).topologicalClosure

/-- The canonical tracial vector state tau(T) = <Omega, T Omega> on R. -/
noncomputable def tracialState (T : hyperfiniteFactor) : ℂ :=
  inner ℂ tracialVacuum (ContinuousLinearMapWOT.toCLM T.val tracialVacuum)

/-- A k x k matrix of bounded operators on TracialHilbert acting on the Hilbert direct sum H^k. -/
noncomputable def blockOp {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (TracialHilbert →L[ℂ] TracialHilbert)) :
    PiLp 2 (fun _ : Fin k => TracialHilbert) →L[ℂ]
      PiLp 2 (fun _ : Fin k => TracialHilbert) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin k => TracialHilbert)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j : Fin k, (M i j).comp (PiLp.proj (p := 2) (𝕜 := ℂ) (fun _ : Fin k => TracialHilbert) j))

/-- The 1 x 1 matrix with single entry x. -/
def of1 {α : Type*} (x : α) : Matrix (Fin 1) (Fin 1) α :=
  Matrix.of fun _ _ => x

/-- Block-diagonal direct sum M oplus N of square matrices. -/
def blockDiag {α : Type*} [Zero α] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) α) (N : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin (m + n)) (Fin (m + n)) α :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks M 0 0 N)

/-- Scalar-matrix bimodule multiplication A * M * B on matrices over a complex vector space. -/
def matLR {α : Type*} [AddCommMonoid α] [Module ℂ α] {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ)
    (M : Matrix (Fin m) (Fin m) α)
    (B : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n) (Fin n) α :=
  Matrix.of fun i j => ∑ p : Fin m, ∑ q : Fin m, (A i p * B q j) • M p q

/-- Flattening M_k(M_2(alpha)) into M_{2k}(alpha) via finProdFinEquiv. -/
def flatten2 {α : Type*} {k : ℕ}
    (M : Matrix (Fin k) (Fin k) (Matrix (Fin 2) (Fin 2) α)) :
    Matrix (Fin (k * 2)) (Fin (k * 2)) α :=
  Matrix.of fun i j =>
    let p := finProdFinEquiv.symm i
    let q := finProdFinEquiv.symm j
    M p.1 q.1 p.2 q.2

/-- Underlying data of a matrix-normed complex vector space with distinguished unit and scalar functional. -/
structure MatrixNormedWithState where
  Carrier : Type
  addCommGroup : AddCommGroup Carrier
  module : Module ℂ Carrier
  matNorm : ∀ k : ℕ, Matrix (Fin k) (Fin k) Carrier → ℝ
  one : Carrier
  state : Carrier → ℂ

instance (X : MatrixNormedWithState) : AddCommGroup X.Carrier := X.addCommGroup
instance (X : MatrixNormedWithState) : Module ℂ X.Carrier := X.module

/-- Ruan's axioms for an abstract unital operator space equipped with a contractive unital state. -/
def IsUnitalOpSpace (X : MatrixNormedWithState) : Prop :=
  (∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) X.Carrier), 0 ≤ X.matNorm k M) ∧
  (∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) X.Carrier), X.matNorm k M = 0 → M = 0) ∧
  (∀ (k : ℕ) (c : ℂ) (M : Matrix (Fin k) (Fin k) X.Carrier),
    X.matNorm k (c • M) = ‖c‖ * X.matNorm k M) ∧
  (∀ (k : ℕ) (M N : Matrix (Fin k) (Fin k) X.Carrier),
    X.matNorm k (M + N) ≤ X.matNorm k M + X.matNorm k N) ∧
  (∀ (m n : ℕ) (M : Matrix (Fin m) (Fin m) X.Carrier) (N : Matrix (Fin n) (Fin n) X.Carrier),
    X.matNorm (m + n) (blockDiag M N) = max (X.matNorm m M) (X.matNorm n N)) ∧
  (∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) ℂ) (M : Matrix (Fin m) (Fin m) X.Carrier)
      (B : Matrix (Fin m) (Fin n) ℂ),
    X.matNorm n (matLR A M B) ≤ ‖A‖ * X.matNorm m M * ‖B‖) ∧
  X.matNorm 1 (of1 X.one) = 1 ∧
  (∀ x y : X.Carrier, X.state (x + y) = X.state x + X.state y) ∧
  (∀ (c : ℂ) (x : X.Carrier), X.state (c • x) = c * X.state x) ∧
  X.state X.one = 1 ∧
  (∀ x : X.Carrier, ‖X.state x‖ ≤ X.matNorm 1 (of1 x))

/-- Unital, completely contractive, state-preserving complex linear maps. -/
def IsUCCS (X Y : MatrixNormedWithState) (f : X.Carrier → Y.Carrier) : Prop :=
  (∀ x y : X.Carrier, f (x + y) = f x + f y) ∧
  (∀ (c : ℂ) (x : X.Carrier), f (c • x) = c • f x) ∧
  f X.one = Y.one ∧
  (∀ x : X.Carrier, Y.state (f x) = X.state x) ∧
  (∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) X.Carrier),
    Y.matNorm k (M.map f) ≤ X.matNorm k M)

/-- The doubling endofunctor X |-> M_2(X) on unital matrix-normed spaces with state. -/
noncomputable def double (X : MatrixNormedWithState) : MatrixNormedWithState where
  Carrier := Matrix (Fin 2) (Fin 2) X.Carrier
  addCommGroup := inferInstance
  module := inferInstance
  matNorm k M := X.matNorm (k * 2) (flatten2 M)
  one := Matrix.diagonal (fun _ : Fin 2 => X.one)
  state M := ((2 : ℂ)⁻¹) * (X.state (M 0 0) + X.state (M 1 1))

/-- Action of the doubling endofunctor on morphisms. -/
def doubleMap {X Y : MatrixNormedWithState} (f : X.Carrier → Y.Carrier) :
    (double X).Carrier → (double Y).Carrier :=
  fun M => M.map f

/-- The hyperfinite II_1 factor R as a concrete unital operator space with tracial state. -/
noncomputable def hyperfiniteOpSpace : MatrixNormedWithState where
  Carrier := hyperfiniteFactor
  addCommGroup := inferInstance
  module := inferInstance
  matNorm _ M := ‖blockOp (M.map fun T => ContinuousLinearMapWOT.toCLM T.val)‖
  one := 1
  state := tracialState

/-- Compatibility of a sequence of 2^n x 2^n matrices under normalised partial traces. -/
def IsCompatible (x : ∀ n : ℕ, Mat2 n) : Prop :=
  ∀ n : ℕ, partialTrace (x (n + 1)) = x n

/-- Uniform L^2-operator-norm boundedness of a sequence of 2^n x 2^n matrices. -/
def IsUniformlyBounded (x : ∀ n : ℕ, Mat2 n) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖x n‖ ≤ C

/-- The complex vector space of uniformly bounded compatible families of 2^n x 2^n matrices. -/
noncomputable def compatibleSubmodule : Submodule ℂ (∀ n : ℕ, Mat2 n) where
  carrier := { x | IsCompatible x ∧ IsUniformlyBounded x }
  zero_mem' := by
    refine ⟨fun n => ?_, 0, fun n => ?_⟩
    · ext u v
      simp [partialTrace]
    · simp
  add_mem' := by
    rintro x y ⟨hxC, Cx, hxB⟩ ⟨hyC, Cy, hyB⟩
    refine ⟨fun n => ?_, Cx + Cy, fun n => ?_⟩
    · ext u v
      have h1 := congrFun (congrFun (hxC n) u) v
      have h2 := congrFun (congrFun (hyC n) u) v
      simp only [partialTrace, Matrix.of_apply, Pi.add_apply, Matrix.add_apply] at h1 h2 ⊢
      rw [Finset.sum_add_distrib, mul_add, h1, h2]
    · exact le_trans (norm_add_le (x n) (y n)) (add_le_add (hxB n) (hyB n))
  smul_mem' := by
    rintro c x ⟨hxC, Cx, hxB⟩
    refine ⟨fun n => ?_, ‖c‖ * Cx, fun n => ?_⟩
    · ext u v
      have h1 := congrFun (congrFun (hxC n) u) v
      simp only [partialTrace, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply,
        smul_eq_mul] at h1 ⊢
      rw [← Finset.mul_sum, mul_left_comm, h1]
    · simp only [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hxB n) (norm_nonneg c)

/-- Level-n matrix amplification of a k x k matrix of compatible families. -/
def ampMat {k : ℕ} (M : Matrix (Fin k) (Fin k) compatibleSubmodule) (n : ℕ) :
    Matrix (Fin k × Word n) (Fin k × Word n) ℂ :=
  Matrix.of fun p q => (M p.1 q.1).val n p.2 q.2

/-- The concrete compatible-family model of R as a unital matrix-normed space with state. -/
noncomputable def compatibleOpSpace : MatrixNormedWithState where
  Carrier := compatibleSubmodule
  addCommGroup := inferInstance
  module := inferInstance
  matNorm _ M := sSup (Set.range (fun n : ℕ => ‖ampMat M n‖))
  one := ⟨fun _ => 1, by
    refine ⟨fun n => ?_, 1, fun n => ?_⟩
    · ext u v
      simp only [partialTrace, Matrix.of_apply, Matrix.one_apply]
      by_cases h : u = v
      · subst h
        simp
      · have hne : ∀ c : Fin 2, (Fin.snoc u c : Word (n + 1)) ≠ Fin.snoc v c := by
          intro c hc
          exact h (by simpa using congrArg Fin.init hc)
        simp [h, hne]
    · exact le_of_eq (norm_one (α := Mat2 n))⟩
  state x := x.val 0 Fin.elim0 Fin.elim0

theorem main :
    IsUnitalOpSpace hyperfiniteOpSpace ∧
    IsUnitalOpSpace compatibleOpSpace ∧
    (∀ X : MatrixNormedWithState, IsUnitalOpSpace X → IsUnitalOpSpace (double X)) ∧
    (∀ (X Y : MatrixNormedWithState) (f : X.Carrier → Y.Carrier),
      IsUCCS X Y f → IsUCCS (double X) (double Y) (doubleMap f)) ∧
    (∀ (n : ℕ) (A : Mat2 n), ∃! T : hyperfiniteFactor,
      IsLeftMulOp A (ContinuousLinearMapWOT.toCLM T.val) ∧
      ‖ContinuousLinearMapWOT.toCLM T.val‖ = ‖A‖ ∧
      tracialState T = trNormed A) ∧
    ((hyperfiniteFactor : Set (TracialHilbert →WOT[ℂ] TracialHilbert)) =
      closure finiteLeftMultipliers) ∧
    (∀ S T : hyperfiniteFactor, tracialState (S * T) = tracialState (T * S)) ∧
    (∀ T : hyperfiniteFactor, tracialState (star T * T) = 0 → T = 0) ∧
    (∀ T : hyperfiniteFactor, (∀ S : hyperfiniteFactor, T * S = S * T) →
      T = tracialState T • (1 : hyperfiniteFactor)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ P : hyperfiniteFactor, star P = P ∧ P * P = P ∧ tracialState P = (t : ℂ)) ∧
    ({T : TracialHilbert →WOT[ℂ] TracialHilbert |
        T ∈ hyperfiniteFactor ∧ ‖ContinuousLinearMapWOT.toCLM T‖ ≤ 1} =
      closure unitBallFiniteLeftMultipliers) ∧
    (∃ (Φ : hyperfiniteOpSpace.Carrier → compatibleOpSpace.Carrier)
       (Ψ : compatibleOpSpace.Carrier → hyperfiniteOpSpace.Carrier),
      IsUCCS hyperfiniteOpSpace compatibleOpSpace Φ ∧
      IsUCCS compatibleOpSpace hyperfiniteOpSpace Ψ ∧
      (∀ T, Ψ (Φ T) = T) ∧
      (∀ x, Φ (Ψ x) = x)) ∧
    (∃ (δ : hyperfiniteOpSpace.Carrier → (double hyperfiniteOpSpace).Carrier)
       (δ_inv : (double hyperfiniteOpSpace).Carrier → hyperfiniteOpSpace.Carrier),
      IsUCCS hyperfiniteOpSpace (double hyperfiniteOpSpace) δ ∧
      IsUCCS (double hyperfiniteOpSpace) hyperfiniteOpSpace δ_inv ∧
      (∀ T, δ_inv (δ T) = T) ∧
      (∀ M, δ (δ_inv M) = M) ∧
      (∀ (n : ℕ) (A : Mat2 (n + 1)) (T : hyperfiniteFactor) (a b : Fin 2),
        IsLeftMulOp A (ContinuousLinearMapWOT.toCLM T.val) →
        IsLeftMulOp (firstQubitBlock A a b) (ContinuousLinearMapWOT.toCLM (δ T a b).val)) ∧
      (∀ (X : MatrixNormedWithState), IsUnitalOpSpace X →
        ∀ (α : X.Carrier → (double X).Carrier), IsUCCS X (double X) α →
          ∃! u : X.Carrier → hyperfiniteOpSpace.Carrier,
            IsUCCS X hyperfiniteOpSpace u ∧ ∀ x : X.Carrier, δ (u x) = doubleMap u (α x))) := by
  sorry

end OMA.S_mo_2100
