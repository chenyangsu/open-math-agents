import Mathlib

/-!
# Numerically finding algebraic structures over finite-dimensional vector spaces

Source: https://mathoverflow.net/questions/379055
Credit: @chenyangsu

Formalizes the mathematical questions of MathOverflow 379055:
1. Representing an arbitrary finite-dimensional real or complex algebraic structure
   (a finite family of linear operators between tensor products of copies of one or more
   finite-dimensional vector spaces satisfying combinatorial diagram-composition axioms,
   covering associative/unital/commutative algebras, representations, Frobenius algebras,
   Hopf algebras, Lie algebras, and multi-sorted tensor structures) in a fixed basis as a
   finite system of coordinate polynomial equations (`PolyExpr`, splitting complex entries
   into real and imaginary parts).
2. A completely explicit, computable, certified finite rational grid-search algorithm
   (`gridSearch`) that takes any finite coordinate polynomial system (and in particular the
   compiled polynomial system of any combinatorial algebraic-structure specification
   `spec : AlgSpec` over `ℝ` or `ℂ`) on any bounded box `[-R, R]^n` at resolution `m`,
   with:
   - Exact coverage at every resolution: every exact structure in `[-R, R]^n` has an
     accepted rational grid point within `ℓ∞` distance `≤ 1 / (m + 1)`.
   - Eventual localization into every open neighborhood: for every open neighborhood `U`
     of the exact solution variety in `[-R, R]^n` (including singular, positive-dimensional,
     non-isolated, or empty varieties), every accepted grid point lies in `U` for all
     sufficiently large `m`.
3. Rigorous fundamental limitations of coordinate-based numerical search:
   - Exponential curse of dimensionality: the search grid has exact size
     `(2 * R * (m + 1) + 1) ^ n`, which for a `d`-dimensional associative algebra
     `assocAlgSpec d` scales as `(2 * R * (m + 1) + 1) ^ (d ^ 3)` over `ℝ` and
     `(2 * R * (m + 1) + 1) ^ (2 * d ^ 3)` over `ℂ`.
   - Uncertifiability from small residual alone (false positives): at every resolution `m`
     and for every tolerance `ε > 0`, there exists a 1-dimensional algebraic-structure
     specification with no exact solution anywhere over `ℝ` (for `R ≥ 1`, via a single
     nonlinear equation `f ∘ f + q • id = 0`) and likewise over `ℂ` (for any `R`, via
     `f = 0` and `f = q • id`), yet `gridSearch` accepts a rational grid point whose every
     compiled axiom residual is strictly less than `ε`.
   - Continuous gauge / basis-change redundancy: the product of general linear groups
     `∏_a GL(d_a, 𝕂)` acts by tensor conjugation on the exact solutions of every
     combinatorial algebraic-structure specification, and for every `d ≥ 2` and `R ≥ 1`,
     there is a single isomorphism class of `d`-dimensional unital commutative associative
     algebras whose `GL(d)`-orbit inside `[-R, R]^N` is infinite (both over `ℝ` and `ℂ`).
-/

namespace OMA.S_mo_379055

/-- Domain and codomain tensor words of a generating linear operator over `s` vector space sorts. -/
structure OperatorType (s : ℕ) where
  dom : List (Fin s)
  cod : List (Fin s)

/-- Combinatorial signature of an algebraic structure on `numSorts` finite-dimensional vector spaces
with dimensions `dims` and `numOps` generating linear operators between tensor products of copies
of those vector spaces. -/
structure AlgSignature where
  numSorts : ℕ
  dims : Fin numSorts → ℕ
  numOps : ℕ
  opType : Fin numOps → OperatorType numSorts

/-- Standard basis multi-index for the iterated tensor product along a word `w : List (Fin s)`. -/
abbrev TensorIdx {s : ℕ} (dims : Fin s → ℕ) : List (Fin s) → Type
  | [] => Unit
  | a :: w => Fin (dims a) × TensorIdx dims w

instance instDecidableEqTensorIdx {s : ℕ} {dims : Fin s → ℕ} :
    (w : List (Fin s)) → DecidableEq (TensorIdx dims w)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: w =>
      letI := instDecidableEqTensorIdx (dims := dims) w
      inferInstanceAs (DecidableEq (Fin _ × TensorIdx dims w))

instance instFintypeTensorIdx {s : ℕ} {dims : Fin s → ℕ} :
    (w : List (Fin s)) → Fintype (TensorIdx dims w)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: w =>
      letI := instFintypeTensorIdx (dims := dims) w
      inferInstanceAs (Fintype (Fin _ × TensorIdx dims w))

/-- Dimension of the iterated tensor product along a word `w`. -/
def wordDim {s : ℕ} (dims : Fin s → ℕ) : List (Fin s) → ℕ
  | [] => 1
  | a :: w => dims a * wordDim dims w

/-- Canonical equivalence between tensor multi-indices and `Fin (wordDim dims w)`. -/
def tensorIdxEquiv {s : ℕ} (dims : Fin s → ℕ) :
    (w : List (Fin s)) → TensorIdx dims w ≃ Fin (wordDim dims w)
  | [] =>
      { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm }
  | a :: w =>
      (Equiv.prodCongr (Equiv.refl (Fin (dims a))) (tensorIdxEquiv dims w)).trans finProdFinEquiv

/-- Computable duplicate-free enumeration of all basis multi-indices for a word `w`. -/
def tensorIdxList {s : ℕ} (dims : Fin s → ℕ) : (w : List (Fin s)) → List (TensorIdx dims w)
  | [] => [()]
  | a :: w =>
      (List.finRange (dims a)).flatMap fun i =>
        (tensorIdxList dims w).map fun rest => (i, rest)

/-- Split a multi-index for `u₁ ++ u₂` into a pair of multi-indices for `u₁` and `u₂`. -/
def splitIdx {s : ℕ} (dims : Fin s → ℕ) :
    (u₁ u₂ : List (Fin s)) → TensorIdx dims (u₁ ++ u₂) →
      TensorIdx dims u₁ × TensorIdx dims u₂
  | [], _, x => ((), x)
  | _ :: u₁, u₂, (i, rest) =>
      let p := splitIdx dims u₁ u₂ rest
      ((i, p.1), p.2)

/-- Concatenate multi-indices for `u₁` and `u₂` into a multi-index for `u₁ ++ u₂`. -/
def appendIdx {s : ℕ} (dims : Fin s → ℕ) :
    (u₁ u₂ : List (Fin s)) → TensorIdx dims u₁ → TensorIdx dims u₂ →
      TensorIdx dims (u₁ ++ u₂)
  | [], _, _, y => y
  | _ :: u₁, u₂, (i, rest), y => (i, appendIdx dims u₁ u₂ rest y)

/-- Kronecker tensor product of two matrices on iterated tensor basis indices. -/
def tensorMat {s : ℕ} {dims : Fin s → ℕ} {𝕂 : Type*} [Mul 𝕂]
    {u₁ v₁ u₂ v₂ : List (Fin s)}
    (A : Matrix (TensorIdx dims v₁) (TensorIdx dims u₁) 𝕂)
    (B : Matrix (TensorIdx dims v₂) (TensorIdx dims u₂) 𝕂) :
    Matrix (TensorIdx dims (v₁ ++ v₂)) (TensorIdx dims (u₁ ++ u₂)) 𝕂 :=
  fun r c =>
    let rp := splitIdx dims v₁ v₂ r
    let cp := splitIdx dims u₁ u₂ c
    A rp.1 cp.1 * B rp.2 cp.2

/-- Symmetry swap operator `V_a ⊗ V_b → V_b ⊗ V_a` in the standard tensor basis. -/
def swapMat {s : ℕ} (dims : Fin s → ℕ) (𝕂 : Type*) [Zero 𝕂] [One 𝕂] (a b : Fin s) :
    Matrix (TensorIdx dims [b, a]) (TensorIdx dims [a, b]) 𝕂 :=
  fun r c =>
    if r.1 = c.2.1 ∧ r.2.1 = c.1 then 1 else 0

/-- Combinatorial diagram expression built from generating operators, identities, tensor swaps,
sequential composition, tensor products, and rational linear combinations. -/
inductive DiagramExpr (sig : AlgSignature) :
    List (Fin sig.numSorts) → List (Fin sig.numSorts) → Type
  | gen (k : Fin sig.numOps) : DiagramExpr sig (sig.opType k).dom (sig.opType k).cod
  | id (w : List (Fin sig.numSorts)) : DiagramExpr sig w w
  | swap (a b : Fin sig.numSorts) : DiagramExpr sig [a, b] [b, a]
  | zero (u v : List (Fin sig.numSorts)) : DiagramExpr sig u v
  | comp {u v w : List (Fin sig.numSorts)} :
      DiagramExpr sig v w → DiagramExpr sig u v → DiagramExpr sig u w
  | tensor {u₁ v₁ u₂ v₂ : List (Fin sig.numSorts)} :
      DiagramExpr sig u₁ v₁ → DiagramExpr sig u₂ v₂ → DiagramExpr sig (u₁ ++ u₂) (v₁ ++ v₂)
  | add {u v : List (Fin sig.numSorts)} :
      DiagramExpr sig u v → DiagramExpr sig u v → DiagramExpr sig u v
  | sub {u v : List (Fin sig.numSorts)} :
      DiagramExpr sig u v → DiagramExpr sig u v → DiagramExpr sig u v
  | qsmul {u v : List (Fin sig.numSorts)} (q : ℚ) :
      DiagramExpr sig u v → DiagramExpr sig u v

/-- An equational law equating two ways of composing generating operators. -/
structure DiagramEq (sig : AlgSignature) where
  dom : List (Fin sig.numSorts)
  cod : List (Fin sig.numSorts)
  lhs : DiagramExpr sig dom cod
  rhs : DiagramExpr sig dom cod

/-- Complete combinatorial specification of a finite-dimensional algebraic structure. -/
structure AlgSpec where
  sig : AlgSignature
  eqs : List (DiagramEq sig)

/-- Assignment of concrete matrices (linear operators in the standard basis) to the generating
operators of a signature over a commutative ring `𝕂`. -/
abbrev OpFamily (sig : AlgSignature) (𝕂 : Type*) : Type _ :=
  ∀ k : Fin sig.numOps,
    Matrix (TensorIdx sig.dims (sig.opType k).cod) (TensorIdx sig.dims (sig.opType k).dom) 𝕂

/-- Evaluate a combinatorial diagram expression as a matrix over `𝕂`. -/
def evalDiagram {sig : AlgSignature} {𝕂 : Type*} [CommRing 𝕂] [Algebra ℚ 𝕂]
    (ops : OpFamily sig 𝕂) :
    {u v : List (Fin sig.numSorts)} → DiagramExpr sig u v →
      Matrix (TensorIdx sig.dims v) (TensorIdx sig.dims u) 𝕂
  | _, _, .gen k => ops k
  | _, _, .id _ => 1
  | _, _, .swap a b => swapMat sig.dims 𝕂 a b
  | _, _, .zero _ _ => 0
  | _, _, .comp f g => evalDiagram ops f * evalDiagram ops g
  | _, _, .tensor f g => tensorMat (evalDiagram ops f) (evalDiagram ops g)
  | _, _, .add f g => evalDiagram ops f + evalDiagram ops g
  | _, _, .sub f g => evalDiagram ops f - evalDiagram ops g
  | _, _, .qsmul q f => algebraMap ℚ 𝕂 q • evalDiagram ops f

/-- An operator family satisfies a combinatorial specification iff every axiom equation holds. -/
def SatisfiesSpec (spec : AlgSpec) {𝕂 : Type*} [CommRing 𝕂] [Algebra ℚ 𝕂]
    (ops : OpFamily spec.sig 𝕂) : Prop :=
  ∀ eq ∈ spec.eqs, evalDiagram ops eq.lhs = evalDiagram ops eq.rhs

/-- Induced matrix action of basis changes `M_a` on the iterated tensor product along `w`. -/
def wordAction {s : ℕ} (dims : Fin s → ℕ) {𝕂 : Type*} [CommRing 𝕂]
    (M : ∀ a : Fin s, Matrix (Fin (dims a)) (Fin (dims a)) 𝕂) :
    (w : List (Fin s)) → Matrix (TensorIdx dims w) (TensorIdx dims w) 𝕂
  | [] => fun _ _ => 1
  | a :: w => fun ⟨i, is⟩ ⟨j, js⟩ => M a i j * wordAction dims M w is js

/-- Basis-change (gauge) action of `∏_a GL(d_a, 𝕂)` on operator families by tensor conjugation. -/
def conjOps {sig : AlgSignature} {𝕂 : Type*} [CommRing 𝕂]
    (g : ∀ a : Fin sig.numSorts, Matrix.GeneralLinearGroup (Fin (sig.dims a)) 𝕂)
    (ops : OpFamily sig 𝕂) : OpFamily sig 𝕂 :=
  fun k =>
    wordAction sig.dims (fun a => (g a).val) (sig.opType k).cod *
    ops k *
    wordAction sig.dims (fun a => (g a).inv) (sig.opType k).dom

/-- Coordinate polynomial expression in `n` real variables with rational coefficients. -/
inductive PolyExpr (n : ℕ) : Type
  | const (q : ℚ) : PolyExpr n
  | var (i : Fin n) : PolyExpr n
  | add (p q : PolyExpr n) : PolyExpr n
  | sub (p q : PolyExpr n) : PolyExpr n
  | mul (p q : PolyExpr n) : PolyExpr n

/-- Exact rational evaluation of a polynomial expression. -/
def PolyExpr.evalQ {n : ℕ} : PolyExpr n → (Fin n → ℚ) → ℚ
  | .const q, _ => q
  | .var i, x => x i
  | .add p q, x => p.evalQ x + q.evalQ x
  | .sub p q, x => p.evalQ x - q.evalQ x
  | .mul p q, x => p.evalQ x * q.evalQ x

/-- Exact real evaluation of a polynomial expression. -/
def PolyExpr.evalR {n : ℕ} : PolyExpr n → (Fin n → ℝ) → ℝ
  | .const q, _ => (q : ℝ)
  | .var i, x => x i
  | .add p q, x => p.evalR x + q.evalR x
  | .sub p q, x => p.evalR x - q.evalR x
  | .mul p q, x => p.evalR x * q.evalR x

/-- Certified rational upper bound on `|p.evalR x|` over the box `[-R, R]^n`. -/
def PolyExpr.valBound {n : ℕ} (R : ℕ) : PolyExpr n → ℚ
  | .const q => |q|
  | .var _ => (R : ℚ)
  | .add p q => p.valBound R + q.valBound R
  | .sub p q => p.valBound R + q.valBound R
  | .mul p q => p.valBound R * q.valBound R

/-- Certified rational `ℓ∞` Lipschitz constant for `p.evalR` over the box `[-R, R]^n`. -/
def PolyExpr.lipBound {n : ℕ} (R : ℕ) : PolyExpr n → ℚ
  | .const _ => 0
  | .var _ => 1
  | .add p q => p.lipBound R + q.lipBound R
  | .sub p q => p.lipBound R + q.lipBound R
  | .mul p q => p.lipBound R * q.valBound R + p.valBound R * q.lipBound R

/-- Sum of a list of polynomial expressions. -/
def polySum {n : ℕ} : List (PolyExpr n) → PolyExpr n
  | [] => .const 0
  | p :: ps => .add p (polySum ps)

/-- Number of scalar entries in the `k`-th generating operator of `sig`. -/
def opCoordCount (sig : AlgSignature) (k : Fin sig.numOps) : ℕ :=
  wordDim sig.dims (sig.opType k).cod * wordDim sig.dims (sig.opType k).dom

/-- Total number of real coordinates for a real operator family of signature `sig`. -/
def realCoordCount (sig : AlgSignature) : ℕ :=
  ∑ k : Fin sig.numOps, opCoordCount sig k

/-- Total number of real coordinates for a complex operator family (real and imaginary parts). -/
abbrev complexCoordCount (sig : AlgSignature) : ℕ :=
  2 * realCoordCount sig

/-- Equivalence enumerating the matrix entries of operator `k`. -/
def opEntryEquiv (sig : AlgSignature) (k : Fin sig.numOps) :
    TensorIdx sig.dims (sig.opType k).cod × TensorIdx sig.dims (sig.opType k).dom ≃
      Fin (opCoordCount sig k) :=
  (Equiv.prodCongr (tensorIdxEquiv sig.dims _) (tensorIdxEquiv sig.dims _)).trans finProdFinEquiv

/-- Global equivalence flattening all matrix entries of all generators of `sig` into `Fin N`. -/
def sigCoordEquiv (sig : AlgSignature) :
    (Σ k : Fin sig.numOps,
      TensorIdx sig.dims (sig.opType k).cod × TensorIdx sig.dims (sig.opType k).dom) ≃
      Fin (realCoordCount sig) :=
  (Equiv.sigmaCongrRight (opEntryEquiv sig)).trans finSigmaFinEquiv

/-- Flatten a real operator family into its coordinate vector in `Fin (realCoordCount sig) → ℝ`. -/
def realOpsToVec (sig : AlgSignature) (ops : OpFamily sig ℝ) :
    Fin (realCoordCount sig) → ℝ :=
  fun idx =>
    let p := (sigCoordEquiv sig).symm idx
    ops p.1 p.2.1 p.2.2

/-- Reconstruct a real operator family from its coordinate vector. -/
def realVecToOps (sig : AlgSignature) (x : Fin (realCoordCount sig) → ℝ) :
    OpFamily sig ℝ :=
  fun k r c => x (sigCoordEquiv sig ⟨k, r, c⟩)

/-- Index of the real part of entry `(k, r, c)` in the complex coordinate flattening. -/
def complexIndexRe (sig : AlgSignature) (k : Fin sig.numOps)
    (r : TensorIdx sig.dims (sig.opType k).cod)
    (c : TensorIdx sig.dims (sig.opType k).dom) : Fin (complexCoordCount sig) :=
  finProdFinEquiv (0, sigCoordEquiv sig ⟨k, r, c⟩)

/-- Index of the imaginary part of entry `(k, r, c)` in the complex coordinate flattening. -/
def complexIndexIm (sig : AlgSignature) (k : Fin sig.numOps)
    (r : TensorIdx sig.dims (sig.opType k).cod)
    (c : TensorIdx sig.dims (sig.opType k).dom) : Fin (complexCoordCount sig) :=
  finProdFinEquiv (1, sigCoordEquiv sig ⟨k, r, c⟩)

/-- Flatten a complex operator family into real and imaginary coordinates. -/
def complexOpsToVec (sig : AlgSignature) (ops : OpFamily sig ℂ) :
    Fin (complexCoordCount sig) → ℝ :=
  fun idx =>
    let b := finProdFinEquiv.symm idx
    let p := (sigCoordEquiv sig).symm b.2
    if b.1 = 0 then (ops p.1 p.2.1 p.2.2).re else (ops p.1 p.2.1 p.2.2).im

/-- Reconstruct a complex operator family from its real and imaginary coordinates. -/
def complexVecToOps (sig : AlgSignature) (x : Fin (complexCoordCount sig) → ℝ) :
    OpFamily sig ℂ :=
  fun k r c => ⟨x (complexIndexRe sig k r c), x (complexIndexIm sig k r c)⟩

/-- Compile a combinatorial diagram expression into a matrix of coordinate polynomials over `ℝ`. -/
def compileDiagramReal {sig : AlgSignature} :
    {u v : List (Fin sig.numSorts)} → DiagramExpr sig u v →
      Matrix (TensorIdx sig.dims v) (TensorIdx sig.dims u) (PolyExpr (realCoordCount sig))
  | _, _, .gen k => fun r c => .var (sigCoordEquiv sig ⟨k, r, c⟩)
  | _, _, .id _ => fun r c => if r = c then .const 1 else .const 0
  | _, _, .swap _ _ => fun r c => if r.1 = c.2.1 ∧ r.2.1 = c.1 then .const 1 else .const 0
  | _, _, .zero _ _ => fun _ _ => .const 0
  | _, _, .comp f g => fun r c =>
      let A := compileDiagramReal f
      let B := compileDiagramReal g
      polySum ((tensorIdxList sig.dims _).map fun k => .mul (A r k) (B k c))
  | _, _, .tensor f g => fun r c =>
      let A := compileDiagramReal f
      let B := compileDiagramReal g
      let rp := splitIdx sig.dims _ _ r
      let cp := splitIdx sig.dims _ _ c
      .mul (A rp.1 cp.1) (B rp.2 cp.2)
  | _, _, .add f g => fun r c => .add (compileDiagramReal f r c) (compileDiagramReal g r c)
  | _, _, .sub f g => fun r c => .sub (compileDiagramReal f r c) (compileDiagramReal g r c)
  | _, _, .qsmul q f => fun r c => .mul (.const q) (compileDiagramReal f r c)

/-- Compile a combinatorial algebraic-structure specification into coordinate polynomial equations
over `ℝ`. -/
def compileSpecReal (spec : AlgSpec) : List (PolyExpr (realCoordCount spec.sig)) :=
  spec.eqs.flatMap fun eq =>
    let L := compileDiagramReal eq.lhs
    let R := compileDiagramReal eq.rhs
    (tensorIdxList spec.sig.dims eq.cod).flatMap fun r =>
      (tensorIdxList spec.sig.dims eq.dom).map fun c =>
        .sub (L r c) (R r c)

/-- Complex arithmetic on pairs `(re, im)` of real polynomial expressions. -/
def cPolyAdd {n : ℕ} (x y : PolyExpr n × PolyExpr n) : PolyExpr n × PolyExpr n :=
  (.add x.1 y.1, .add x.2 y.2)

def cPolySub {n : ℕ} (x y : PolyExpr n × PolyExpr n) : PolyExpr n × PolyExpr n :=
  (.sub x.1 y.1, .sub x.2 y.2)

def cPolyMul {n : ℕ} (x y : PolyExpr n × PolyExpr n) : PolyExpr n × PolyExpr n :=
  (.sub (.mul x.1 y.1) (.mul x.2 y.2), .add (.mul x.1 y.2) (.mul x.2 y.1))

def cPolySum {n : ℕ} : List (PolyExpr n × PolyExpr n) → PolyExpr n × PolyExpr n
  | [] => (.const 0, .const 0)
  | p :: ps => cPolyAdd p (cPolySum ps)

/-- Compile a combinatorial diagram expression into real and imaginary coordinate polynomials
over `ℂ`. -/
def compileDiagramComplex {sig : AlgSignature} :
    {u v : List (Fin sig.numSorts)} → DiagramExpr sig u v →
      Matrix (TensorIdx sig.dims v) (TensorIdx sig.dims u)
        (PolyExpr (complexCoordCount sig) × PolyExpr (complexCoordCount sig))
  | _, _, .gen k => fun r c =>
      (.var (complexIndexRe sig k r c), .var (complexIndexIm sig k r c))
  | _, _, .id _ => fun r c =>
      if r = c then (.const 1, .const 0) else (.const 0, .const 0)
  | _, _, .swap _ _ => fun r c =>
      if r.1 = c.2.1 ∧ r.2.1 = c.1 then (.const 1, .const 0) else (.const 0, .const 0)
  | _, _, .zero _ _ => fun _ _ => (.const 0, .const 0)
  | _, _, .comp f g => fun r c =>
      let A := compileDiagramComplex f
      let B := compileDiagramComplex g
      cPolySum ((tensorIdxList sig.dims _).map fun k => cPolyMul (A r k) (B k c))
  | _, _, .tensor f g => fun r c =>
      let A := compileDiagramComplex f
      let B := compileDiagramComplex g
      let rp := splitIdx sig.dims _ _ r
      let cp := splitIdx sig.dims _ _ c
      cPolyMul (A rp.1 cp.1) (B rp.2 cp.2)
  | _, _, .add f g => fun r c =>
      cPolyAdd (compileDiagramComplex f r c) (compileDiagramComplex g r c)
  | _, _, .sub f g => fun r c =>
      cPolySub (compileDiagramComplex f r c) (compileDiagramComplex g r c)
  | _, _, .qsmul q f => fun r c =>
      let p := compileDiagramComplex f r c
      (.mul (.const q) p.1, .mul (.const q) p.2)

/-- Compile a combinatorial algebraic-structure specification into real coordinate polynomial
equations (real and imaginary parts of each axiom entry) over `ℂ`. -/
def compileSpecComplex (spec : AlgSpec) : List (PolyExpr (complexCoordCount spec.sig)) :=
  spec.eqs.flatMap fun eq =>
    let L := compileDiagramComplex eq.lhs
    let R := compileDiagramComplex eq.rhs
    (tensorIdxList spec.sig.dims eq.cod).flatMap fun r =>
      (tensorIdxList spec.sig.dims eq.dom).flatMap fun c =>
        [.sub (L r c).1 (R r c).1, .sub (L r c).2 (R r c).2]

/-- One-dimensional rational grid coordinate in `[-R, R]` with step size `1 / (m + 1)`. -/
def gridCoord1D (R m : ℕ) (j : Fin (2 * R * (m + 1) + 1)) : ℚ :=
  ((j.val : ℤ) - ((R * (m + 1) : ℕ) : ℤ)) / ((m + 1 : ℕ) : ℚ)

/-- Index type of the uniform rational grid on `[-R, R]^n` at resolution `m`. -/
abbrev GridIndex (n R m : ℕ) : Type := Fin n → Fin (2 * R * (m + 1) + 1)

/-- Rational coordinates of a grid point on `[-R, R]^n` at resolution `m`. -/
def gridPoint (n R m : ℕ) (idx : GridIndex n R m) : Fin n → ℚ :=
  fun i => gridCoord1D R m (idx i)

/-- Real embedding of a rational grid point. -/
def gridPointR (n R m : ℕ) (idx : GridIndex n R m) : Fin n → ℝ :=
  fun i => (gridPoint n R m idx i : ℝ)

/-- Computable certified acceptance test at box radius `R` and resolution `m`:
every polynomial residual is within its Lipschitz rounding bound `lipBound R / (m + 1)`. -/
def gridAccepts {n : ℕ} (sys : List (PolyExpr n)) (R m : ℕ) (x : Fin n → ℚ) : Bool :=
  sys.all fun p => decide (|p.evalQ x| ≤ p.lipBound R / ((m + 1 : ℕ) : ℚ))

/-- Explicit finite rational grid-search algorithm returning all certified candidate grid indices
on `[-R, R]^n` at resolution `m`. -/
def gridSearch {n : ℕ} (sys : List (PolyExpr n)) (R m : ℕ) : Finset (GridIndex n R m) :=
  Finset.univ.filter fun idx => gridAccepts sys R m (gridPoint n R m idx)

/-- Closed `ℓ∞` box `[-R, R]^n` in `ℝ^n`. -/
def Box (n R : ℕ) : Set (Fin n → ℝ) :=
  { x | ∀ i : Fin n, |x i| ≤ (R : ℝ) }

/-- Exact solution set of a polynomial system inside `[-R, R]^n`. -/
def SolSet {n : ℕ} (sys : List (PolyExpr n)) (R : ℕ) : Set (Fin n → ℝ) :=
  { x | x ∈ Box n R ∧ ∀ p ∈ sys, p.evalR x = 0 }

/-- Exact coordinate solution set of a real algebraic-structure specification inside `[-R, R]^N`. -/
def RealSpecSolSet (spec : AlgSpec) (R : ℕ) : Set (Fin (realCoordCount spec.sig) → ℝ) :=
  { x | x ∈ Box (realCoordCount spec.sig) R ∧ SatisfiesSpec spec (realVecToOps spec.sig x) }

/-- Exact coordinate solution set of a complex algebraic-structure specification inside
`[-R, R]^{2N}`. -/
def ComplexSpecSolSet (spec : AlgSpec) (R : ℕ) : Set (Fin (complexCoordCount spec.sig) → ℝ) :=
  { x | x ∈ Box (complexCoordCount spec.sig) R ∧ SatisfiesSpec spec (complexVecToOps spec.sig x) }

/-- Combinatorial specification of an associative algebra `(V, μ : V ⊗ V → V)` of dimension `d`. -/
abbrev assocAlgSpec (d : ℕ) : AlgSpec where
  sig :=
    { numSorts := 1
      dims := fun _ => d
      numOps := 1
      opType := fun _ => { dom := [0, 0], cod := [0] } }
  eqs :=
    [ { dom := [0, 0, 0]
        cod := [0]
        lhs := .comp (.gen 0) (.tensor (.gen 0) (.id [0]))
        rhs := .comp (.gen 0) (.tensor (.id [0]) (.gen 0)) } ]

/-- Combinatorial specification of a `d`-dimensional unital commutative associative algebra
`(V, μ : V ⊗ V → V, η : 𝕂 → V)`. -/
abbrev unitalCommAssocSpec (d : ℕ) : AlgSpec where
  sig :=
    { numSorts := 1
      dims := fun _ => d
      numOps := 2
      opType := fun k =>
        if k.val = 0 then { dom := [0, 0], cod := [0] }
        else { dom := [], cod := [0] } }
  eqs :=
    [ { dom := [0, 0, 0]
        cod := [0]
        lhs := .comp (.gen 0) (.tensor (.gen 0) (.id [0]))
        rhs := .comp (.gen 0) (.tensor (.id [0]) (.gen 0)) }
    , { dom := [0, 0]
        cod := [0]
        lhs := .comp (.gen 0) (.swap 0 0)
        rhs := .gen 0 }
    , { dom := [0]
        cod := [0]
        lhs := .comp (.gen 0) (.tensor (.gen 1) (.id [0]))
        rhs := .id [0] }
    , { dom := [0]
        cod := [0]
        lhs := .comp (.gen 0) (.tensor (.id [0]) (.gen 1))
        rhs := .id [0] } ]

/-- Main theorem answering MathOverflow 379055:
1. Exact polynomial compilation of arbitrary finite-dimensional real and complex algebraic
   structures in a fixed basis.
2. Certified numerical grid-search algorithm with exact coverage at every resolution and eventual
   localization into every open neighborhood of the exact solution variety (both for general
   coordinate polynomial systems and for arbitrary combinatorial algebraic structures over `ℝ`
   and `ℂ`).
3. Fundamental mathematical limitations of numerical coordinate-based search:
   (a) exponential grid complexity in coordinate count (`d^3` real and `2 d^3` complex coordinates
       for `d`-dimensional associative algebras),
   (b) non-zero-residual false positives at every resolution and tolerance (no fixed-resolution
       small residual certifies an exact real or complex structure), and
   (c) continuous `GL` basis-change invariance with infinite bounded gauge orbits of isomorphic
       unital commutative associative algebras for every dimension `d ≥ 2` and box radius `R ≥ 1`. -/
theorem main :
    -- (1) Exact coordinate-polynomial translation over ℝ and ℂ
    (∀ (spec : AlgSpec) (ops : OpFamily spec.sig ℝ),
      SatisfiesSpec spec ops ↔
        ∀ p ∈ compileSpecReal spec, p.evalR (realOpsToVec spec.sig ops) = 0) ∧
    (∀ (spec : AlgSpec) (ops : OpFamily spec.sig ℂ),
      SatisfiesSpec spec ops ↔
        ∀ p ∈ compileSpecComplex spec, p.evalR (complexOpsToVec spec.sig ops) = 0) ∧
    -- (2a) Exact coverage at every resolution for arbitrary polynomial systems
    (∀ (n R m : ℕ) (sys : List (PolyExpr n)) (x : Fin n → ℝ),
      x ∈ SolSet sys R →
      ∃ idx ∈ gridSearch sys R m,
        ∀ i : Fin n, |x i - gridPointR n R m idx i| ≤ 1 / ((m + 1 : ℕ) : ℝ)) ∧
    -- (2b) Eventual localization into every open neighborhood (including singular / empty sets)
    (∀ (n R : ℕ) (sys : List (PolyExpr n)) (U : Set (Fin n → ℝ)),
      IsOpen U → SolSet sys R ⊆ U →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ∀ idx ∈ gridSearch sys R m, gridPointR n R m idx ∈ U) ∧
    -- (2c) Direct guarantees for arbitrary combinatorial algebraic structures over ℝ and ℂ
    (∀ (spec : AlgSpec) (R : ℕ),
      (∀ (m : ℕ) (ops : OpFamily spec.sig ℝ),
        SatisfiesSpec spec ops → realOpsToVec spec.sig ops ∈ Box (realCoordCount spec.sig) R →
        ∃ idx ∈ gridSearch (compileSpecReal spec) R m,
          ∀ i, |realOpsToVec spec.sig ops i - gridPointR (realCoordCount spec.sig) R m idx i| ≤
            1 / ((m + 1 : ℕ) : ℝ)) ∧
      (∀ U : Set (Fin (realCoordCount spec.sig) → ℝ),
        IsOpen U → RealSpecSolSet spec R ⊆ U →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          ∀ idx ∈ gridSearch (compileSpecReal spec) R m,
            gridPointR (realCoordCount spec.sig) R m idx ∈ U) ∧
      (∀ (m : ℕ) (ops : OpFamily spec.sig ℂ),
        SatisfiesSpec spec ops →
        complexOpsToVec spec.sig ops ∈ Box (complexCoordCount spec.sig) R →
        ∃ idx ∈ gridSearch (compileSpecComplex spec) R m,
          ∀ i, |complexOpsToVec spec.sig ops i -
            gridPointR (complexCoordCount spec.sig) R m idx i| ≤
              1 / ((m + 1 : ℕ) : ℝ)) ∧
      (∀ U : Set (Fin (complexCoordCount spec.sig) → ℝ),
        IsOpen U → ComplexSpecSolSet spec R ⊆ U →
        ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          ∀ idx ∈ gridSearch (compileSpecComplex spec) R m,
            gridPointR (complexCoordCount spec.sig) R m idx ∈ U)) ∧
    -- (3a) Limitation 1: exponential grid size and cubic coordinate growth for binary algebras
    (∀ n R m : ℕ, Fintype.card (GridIndex n R m) = (2 * R * (m + 1) + 1) ^ n) ∧
    (∀ d R m : ℕ,
      realCoordCount (assocAlgSpec d).sig = d ^ 3 ∧
      complexCoordCount (assocAlgSpec d).sig = 2 * d ^ 3 ∧
      Fintype.card (GridIndex (realCoordCount (assocAlgSpec d).sig) R m) =
        (2 * R * (m + 1) + 1) ^ (d ^ 3) ∧
      Fintype.card (GridIndex (complexCoordCount (assocAlgSpec d).sig) R m) =
        (2 * R * (m + 1) + 1) ^ (2 * d ^ 3)) ∧
    -- (3b) Limitation 2: small residual at any fixed resolution cannot certify an exact structure
    (∀ (R m : ℕ) (ε : ℝ), 1 ≤ R → 0 < ε →
      ∃ spec : AlgSpec,
        spec.sig.numSorts = 1 ∧ (∀ a, spec.sig.dims a = 1) ∧ spec.eqs.length = 1 ∧
        (∀ ops : OpFamily spec.sig ℝ, ¬ SatisfiesSpec spec ops) ∧
        ∃ idx ∈ gridSearch (compileSpecReal spec) R m,
          ∀ p ∈ compileSpecReal spec,
            |p.evalR (gridPointR (realCoordCount spec.sig) R m idx)| < ε) ∧
    (∀ (R m : ℕ) (ε : ℝ), 0 < ε →
      ∃ spec : AlgSpec,
        spec.sig.numSorts = 1 ∧ (∀ a, spec.sig.dims a = 1) ∧
        (∀ ops : OpFamily spec.sig ℂ, ¬ SatisfiesSpec spec ops) ∧
        ∃ idx ∈ gridSearch (compileSpecComplex spec) R m,
          ∀ p ∈ compileSpecComplex spec,
            |p.evalR (gridPointR (complexCoordCount spec.sig) R m idx)| < ε) ∧
    -- (3c) Limitation 3: GL basis-change invariance and infinite bounded gauge orbits
    (∀ (spec : AlgSpec)
      (g : ∀ a : Fin spec.sig.numSorts, Matrix.GeneralLinearGroup (Fin (spec.sig.dims a)) ℝ)
      (ops : OpFamily spec.sig ℝ),
      SatisfiesSpec spec (conjOps g ops) ↔ SatisfiesSpec spec ops) ∧
    (∀ (spec : AlgSpec)
      (g : ∀ a : Fin spec.sig.numSorts, Matrix.GeneralLinearGroup (Fin (spec.sig.dims a)) ℂ)
      (ops : OpFamily spec.sig ℂ),
      SatisfiesSpec spec (conjOps g ops) ↔ SatisfiesSpec spec ops) ∧
    (∀ (d R : ℕ), 2 ≤ d → 1 ≤ R →
      ∃ ops₀ : OpFamily (unitalCommAssocSpec d).sig ℝ,
        SatisfiesSpec (unitalCommAssocSpec d) ops₀ ∧
        { x : Fin (realCoordCount (unitalCommAssocSpec d).sig) → ℝ |
          x ∈ Box (realCoordCount (unitalCommAssocSpec d).sig) R ∧
          ∃ g : Matrix.GeneralLinearGroup (Fin d) ℝ,
            x = realOpsToVec (unitalCommAssocSpec d).sig (conjOps (fun _ => g) ops₀) }.Infinite) ∧
    (∀ (d R : ℕ), 2 ≤ d → 1 ≤ R →
      ∃ ops₀ : OpFamily (unitalCommAssocSpec d).sig ℂ,
        SatisfiesSpec (unitalCommAssocSpec d) ops₀ ∧
        { x : Fin (complexCoordCount (unitalCommAssocSpec d).sig) → ℝ |
          x ∈ Box (complexCoordCount (unitalCommAssocSpec d).sig) R ∧
          ∃ g : Matrix.GeneralLinearGroup (Fin d) ℂ,
            x = complexOpsToVec (unitalCommAssocSpec d).sig (conjOps (fun _ => g) ops₀) }.Infinite) := by
  sorry

end OMA.S_mo_379055
