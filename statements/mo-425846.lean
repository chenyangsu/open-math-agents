import Mathlib

/-!
# compatibility of Thom classes

Source: https://mathoverflow.net/questions/425846
Credit: @chenyangsu (building on the geometric counterexample blueprint of @meta1529-dev)

MathOverflow 425846 asks whether, for a multiplicative generalized Eilenberg-Steenrod cohomology
theory and orientable rank-r real vector bundles over finite CW complexes, one can choose Thom
classes lambda_E in reduced H^r(Th(E)) simultaneously satisfying the composition rule for Gysin
maps, exterior product multiplicativity, and pullback compatibility lambda_{f^* E} = Th(g)^* lambda_E.

The answer is NO in general, already for ordinary reduced integral singular cohomology H^1(-; Z)
and orientable rank-1 real vector bundles over finite CW complexes, and already for pullback
compatibility alone. Over the finite CW complex I = [0, 1], consider two trivial rank-1 Euclidean
subbundles of I x R^2:
  - A(t) = R * (1, 0),
  - B(t) = R * (cos(pi * t), sin(pi * t)).
At both t = 0 and t = 1, A(t) and B(t) are the exact same physical line R * (1, 0) in R^2 with the
same Euclidean norm, so their canonical set-theoretic fiber-product pullbacks over Unit satisfy
const_0^* A = const_0^* B and const_1^* A = const_1^* B (while const_0^* A != const_1^* A).
Yet continuity along I forces any integral Thom class on A to induce the same orientation at t = 0
and t = 1, whereas any integral Thom class on B induces opposite orientations at t = 0 and t = 1.

We formalize reduced integral singular 1st cohomology H1Red directly from continuous singular
1- and 2-simplices, Thom spaces Th(E) = D(E) / S(E) via the quotient topology collapsing S(E) to
a basepoint, finite CW complexes via Mathlib's Topology.CWComplex.Finite, and Euclidean rank-1
real vector bundles. Theorem `main` packages both non-vacuousness (finite CW structures on Unit
and [0, 1], H1Red(Th(R)) isomorphic to Z, orientability of A and B, satisfiability at each
endpoint separately) and the sharp negative resolution (for both the concrete pair (A, B) with
literal set-theoretic fiber products and universally over all orientable Euclidean rank-1 real
vector bundles over finite CW complexes).
-/

namespace OMA.S_mo_425846

noncomputable section

-- ============================================================================
-- Part 1: Reduced Integral Singular 1st Cohomology H^1_red(X, x_0; Z)
-- ============================================================================

/-- The standard topological 1-simplex Delta^1 in R^2. -/
abbrev Simplex1 : Type := stdSimplex ℝ (Fin 2)

/-- The standard topological 2-simplex Delta^2 in R^3. -/
abbrev Simplex2 : Type := stdSimplex ℝ (Fin 3)

/-- Vertex 0 of Delta^1: (1, 0). -/
def simplex1V0 : Simplex1 :=
  ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩

/-- Vertex 1 of Delta^1: (0, 1). -/
def simplex1V1 : Simplex1 :=
  ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩

/-- Coface map d_0 : Delta^1 -> Delta^2 sending (t_0, t_1) to (0, t_0, t_1). -/
def face0 : C(Simplex1, Simplex2) :=
  ⟨fun s =>
    ⟨fun i => match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => s.1 0 | ⟨2, _⟩ => s.1 1,
      ⟨fun i => by
        fin_cases i
        · exact le_rfl
        · exact s.2.1 0
        · exact s.2.1 1,
      by
        have h := s.2.2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two] at h ⊢
        linarith⟩⟩,
    Continuous.subtype_mk
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact (continuous_apply 0).comp continuous_subtype_val
        · exact (continuous_apply 1).comp continuous_subtype_val) _⟩

/-- Coface map d_1 : Delta^1 -> Delta^2 sending (t_0, t_1) to (t_0, 0, t_1). -/
def face1 : C(Simplex1, Simplex2) :=
  ⟨fun s =>
    ⟨fun i => match i with | ⟨0, _⟩ => s.1 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => s.1 1,
      ⟨fun i => by
        fin_cases i
        · exact s.2.1 0
        · exact le_rfl
        · exact s.2.1 1,
      by
        have h := s.2.2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two] at h ⊢
        linarith⟩⟩,
    Continuous.subtype_mk
      (continuous_pi fun i => by
        fin_cases i
        · exact (continuous_apply 0).comp continuous_subtype_val
        · exact continuous_const
        · exact (continuous_apply 1).comp continuous_subtype_val) _⟩

/-- Coface map d_2 : Delta^1 -> Delta^2 sending (t_0, t_1) to (t_0, t_1, 0). -/
def face2 : C(Simplex1, Simplex2) :=
  ⟨fun s =>
    ⟨fun i => match i with | ⟨0, _⟩ => s.1 0 | ⟨1, _⟩ => s.1 1 | ⟨2, _⟩ => 0,
      ⟨fun i => by
        fin_cases i
        · exact s.2.1 0
        · exact s.2.1 1
        · exact le_rfl,
      by
        have h := s.2.2
        simp only [Fin.sum_univ_three, Fin.sum_univ_two] at h ⊢
        linarith⟩⟩,
    Continuous.subtype_mk
      (continuous_pi fun i => by
        fin_cases i
        · exact (continuous_apply 0).comp continuous_subtype_val
        · exact (continuous_apply 1).comp continuous_subtype_val
        · exact continuous_const) _⟩

/-- Singular 0-coboundary (delta f)(sigma) = f(sigma(v_1)) - f(sigma(v_0)). -/
def coboundary0 {X : Type} [TopologicalSpace X] (f : X → ℤ) (σ : C(Simplex1, X)) : ℤ :=
  f (σ simplex1V1) - f (σ simplex1V0)

/-- Singular 1-coboundary (delta c)(tau) = c(tau o d_0) - c(tau o d_1) + c(tau o d_2). -/
def coboundary1 {X : Type} [TopologicalSpace X]
    (c : C(Simplex1, X) → ℤ) (τ : C(Simplex2, X)) : ℤ :=
  c (τ.comp face0) - c (τ.comp face1) + c (τ.comp face2)

/-- Group of relative integral singular 1-cocycles on (X, x_0). -/
def relCocycles1 (X : Type) [TopologicalSpace X] (x₀ : X) :
    AddSubgroup (C(Simplex1, X) → ℤ) where
  carrier := { c | c (ContinuousMap.const Simplex1 x₀) = 0 ∧
    ∀ τ : C(Simplex2, X), coboundary1 c τ = 0 }
  zero_mem' := ⟨rfl, fun _ => by simp [coboundary1]⟩
  add_mem' := fun {a b} ha hb =>
    ⟨by simp [ha.1, hb.1],
      fun τ => by
        have ha' := ha.2 τ
        have hb' := hb.2 τ
        simp only [coboundary1, Pi.add_apply] at ha' hb' ⊢
        omega⟩
  neg_mem' := fun {a} ha =>
    ⟨by simp [ha.1],
      fun τ => by
        have ha' := ha.2 τ
        simp only [coboundary1, Pi.neg_apply] at ha' ⊢
        omega⟩

/-- Subgroup of relative integral singular 1-coboundaries on (X, x_0). -/
def relCoboundaries1 (X : Type) [TopologicalSpace X] (x₀ : X) :
    AddSubgroup (relCocycles1 X x₀) where
  carrier := { c | ∃ f : X → ℤ, f x₀ = 0 ∧
    ∀ σ : C(Simplex1, X), c.1 σ = coboundary0 f σ }
  zero_mem' := ⟨fun _ => 0, rfl, fun _ => by simp [coboundary0]⟩
  add_mem' := fun {a b} ⟨fa, hfa0, hfa⟩ ⟨fb, hfb0, hfb⟩ =>
    ⟨fun x => fa x + fb x, by simp [hfa0, hfb0],
      fun σ => by
        have h1 := hfa σ
        have h2 := hfb σ
        simp only [AddSubgroup.coe_add, Pi.add_apply, coboundary0] at h1 h2 ⊢
        omega⟩
  neg_mem' := fun {a} ⟨fa, hfa0, hfa⟩ =>
    ⟨fun x => -fa x, by simp [hfa0],
      fun σ => by
        have h1 := hfa σ
        simp only [AddSubgroup.coe_neg, Pi.neg_apply, coboundary0] at h1 ⊢
        omega⟩

/-- Reduced integral singular 1st cohomology H^1_red(X, x_0; Z) = Z^1(X, x_0; Z) / B^1(X, x_0; Z). -/
abbrev H1Red (X : Type) [TopologicalSpace X] (x₀ : X) : Type :=
  relCocycles1 X x₀ ⧸ relCoboundaries1 X x₀

/-- Functorial pullback on H^1_red induced by a pointed continuous map phi : (X, x_0) -> (Y, y_0). -/
def h1Pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (φ : C(X, Y)) (hφ : φ x₀ = y₀) :
    H1Red Y y₀ →+ H1Red X x₀ :=
  QuotientAddGroup.map (relCoboundaries1 Y y₀) (relCoboundaries1 X x₀)
    { toFun := fun c =>
        ⟨fun σ => c.1 (φ.comp σ),
          by
            refine ⟨?_, fun τ => ?_⟩
            · dsimp only
              have hc : φ.comp (ContinuousMap.const Simplex1 x₀) =
                  ContinuousMap.const Simplex1 y₀ := by
                ext s
                exact hφ
              rw [hc]
              exact c.2.1
            · simpa [coboundary1, ContinuousMap.comp_assoc] using c.2.2 (φ.comp τ)⟩
      map_zero' := by
        ext σ
        rfl
      map_add' := fun _ _ => by
        ext σ
        rfl }
    (by
      rintro c ⟨f, hf0, hf⟩
      refine ⟨fun x => f (φ x), by dsimp only; rw [hφ, hf0], fun σ => ?_⟩
      simpa [coboundary0] using hf (φ.comp σ))

/-- Predicate asserting that g generates an infinite cyclic group (i.e. Z -> G, k |-> k * g is an iso). -/
def IsInfiniteCyclicGenerator {G : Type} [AddCommGroup G] (g : G) : Prop :=
  (∀ x : G, ∃ k : ℤ, k • g = x) ∧ (∀ k : ℤ, k • g = 0 → k = 0)

-- ============================================================================
-- Part 2: Finite CW Complexes, Thom Quotients, and Euclidean Real Line Bundles
-- ============================================================================

/-- A topological space X is a finite CW complex if Set.univ admits a finite CW structure. -/
def IsFiniteCW (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (_ : Topology.CWComplex (Set.univ : Set X)), Topology.CWComplex.Finite (Set.univ : Set X)

/-- Equivalence relation on D + Unit collapsing a subset S (the sphere bundle) to inr (). -/
def thomRel {D : Type} (isSphere : D → Prop) : (D ⊕ Unit) → (D ⊕ Unit) → Prop
  | Sum.inl x, Sum.inl y => x = y ∨ (isSphere x ∧ isSphere y)
  | Sum.inl x, Sum.inr () => isSphere x
  | Sum.inr (), Sum.inl y => isSphere y
  | Sum.inr (), Sum.inr () => True

/-- Setoid associated to thomRel. -/
def thomSetoid {D : Type} (isSphere : D → Prop) : Setoid (D ⊕ Unit) where
  r := thomRel isSphere
  iseqv :=
    { refl := fun a => by
        cases a with
        | inl x => exact Or.inl rfl
        | inr u => cases u; trivial
      symm := fun {a b} h => by
        cases a <;> cases b
        · rcases h with rfl | ⟨hx, hy⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hx⟩
        · exact h
        · exact h
        · trivial
      trans := fun {a b c} hab hbc => by
        cases a <;> cases b <;> cases c
        · rcases hab with rfl | ⟨hx, hy⟩
          · exact hbc
          · rcases hbc with rfl | ⟨_, hz⟩
            · exact Or.inr ⟨hx, hy⟩
            · exact Or.inr ⟨hx, hz⟩
        · rcases hab with rfl | ⟨hx, _⟩
          · exact hbc
          · exact hx
        · exact Or.inr ⟨hab, hbc⟩
        · trivial
        · rcases hbc with rfl | ⟨_, hz⟩
          · exact hab
          · exact hz
        · trivial
        · exact hbc
        · trivial }

/-- Topological Thom quotient (D + Unit) / (S u {infty}). -/
abbrev ThomQuot (D : Type) [TopologicalSpace D] (isSphere : D → Prop) : Type :=
  Quotient (thomSetoid isSphere)

/-- The collapsed sphere basepoint infty of ThomQuot. -/
def thomBase {D : Type} [TopologicalSpace D] (isSphere : D → Prop) : ThomQuot D isSphere :=
  Quotient.mk (thomSetoid isSphere) (Sum.inr ())

/-- Pointed continuous map on Thom quotients induced by a continuous map preserving the sphere. -/
def thomQuotMap {D₁ D₂ : Type} [TopologicalSpace D₁] [TopologicalSpace D₂]
    {S₁ : D₁ → Prop} {S₂ : D₂ → Prop}
    (φ : C(D₁, D₂)) (hφ : ∀ x, S₁ x → S₂ (φ x)) :
    C(ThomQuot D₁ S₁, ThomQuot D₂ S₂) :=
  ⟨Quotient.map' (Sum.map φ id) (fun a b hab => by
      cases a <;> cases b
      · rcases hab with rfl | ⟨hx, hy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hφ _ hx, hφ _ hy⟩
      · exact hφ _ hab
      · exact hφ _ hab
      · trivial),
    continuous_coinduced_dom.mpr (continuous_quot_mk.comp (φ.continuous.sumMap continuous_id))⟩

/-- Model unit disk [-1, 1] of the standard real line R. -/
abbrev StdDisk : Type := Set.Icc (-1 : ℝ) 1

/-- Unit sphere {-1, 1} inside [-1, 1]. -/
def stdLineIsSphere (s : StdDisk) : Prop := |s.1| = 1

/-- Thom space Th(R) = [-1, 1] / {-1, 1} of the standard real line. -/
abbrev StdLineThom : Type := ThomQuot StdDisk stdLineIsSphere

/-- A rank-1 Euclidean real vector bundle over X, realized as a locally trivial rank-1 subbundle
    of X x R^dim with the ambient Euclidean norm (no chosen global frame or atlas data). -/
structure EuclideanLineBundle (X : Type) [TopologicalSpace X] where
  dim : ℕ
  fiber : X → Submodule ℝ (EuclideanSpace ℝ (Fin dim))
  locally_trivial : ∀ x₀ : X, ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧
    ∃ s : X → EuclideanSpace ℝ (Fin dim), ContinuousOn s U ∧
      ∀ x ∈ U, ‖s x‖ = 1 ∧ fiber x = Submodule.span ℝ {s x}

/-- Unit disk bundle D(E) = { (x, w) in X x R^dim | w in E_x, ||w|| <= 1 }. -/
abbrev DiskBundle {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X) : Type :=
  { p : X × EuclideanSpace ℝ (Fin E.dim) // p.2 ∈ E.fiber p.1 ∧ ‖p.2‖ ≤ 1 }

/-- Unit sphere bundle predicate S(E) = { (x, w) in D(E) | ||w|| = 1 }. -/
def isSphere {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X)
    (p : DiskBundle E) : Prop :=
  ‖p.1.2‖ = 1

/-- Thom space Th(E) = D(E) / S(E) of a Euclidean real line bundle. -/
abbrev ThomSpace {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X) : Type :=
  ThomQuot (DiskBundle E) (isSphere E)

/-- Unit disk of the fiber E_x over x : X. -/
abbrev FiberDisk {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X) (x : X) : Type :=
  { w : EuclideanSpace ℝ (Fin E.dim) // w ∈ E.fiber x ∧ ‖w‖ ≤ 1 }

/-- Unit sphere predicate in the fiber disk D(E_x). -/
def fiberIsSphere {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X) (x : X)
    (w : FiberDisk E x) : Prop :=
  ‖w.1‖ = 1

/-- Thom space Th(E_x) of a single fiber E_x. -/
abbrev FiberThom {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X) (x : X) : Type :=
  ThomQuot (FiberDisk E x) (fiberIsSphere E x)

/-- Canonical inclusion Th(E_x) -> Th(E) of the fiber Thom space over x. -/
def fiberThomIncl {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X) (x : X) :
    C(FiberThom E x, ThomSpace E) :=
  thomQuotMap
    ⟨fun w => ⟨(x, w.1), w.2.1, w.2.2⟩,
      Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _⟩
    (fun _ hw => hw)

/-- An element u of H^1_red(Th(E), infty; Z) is an integral Thom class if its restriction to every
    fiber Thom space Th(E_x) generates the infinite cyclic group H^1_red(Th(E_x), infty; Z). -/
def IsIntegralThomClass {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X)
    (u : H1Red (ThomSpace E) (thomBase (isSphere E))) : Prop :=
  ∀ x : X, IsInfiniteCyclicGenerator
    (h1Pullback (thomBase (fiberIsSphere E x)) (thomBase (isSphere E)) (fiberThomIncl E x) rfl u)

/-- A Euclidean real line bundle is integrally orientable if it admits an integral Thom class. -/
def IsOrientable {X : Type} [TopologicalSpace X] (E : EuclideanLineBundle X) : Prop :=
  ∃ u : H1Red (ThomSpace E) (thomBase (isSphere E)), IsIntegralThomClass E u

/-- Pullback of a Euclidean real line bundle along a continuous map f : Y -> X. -/
def pullbackBundle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, X)) (E : EuclideanLineBundle X) : EuclideanLineBundle Y where
  dim := E.dim
  fiber y := E.fiber (f y)
  locally_trivial y₀ := by
    rcases E.locally_trivial (f y₀) with ⟨U, hUopen, hfy₀, s, hsCont, hs⟩
    refine ⟨f ⁻¹' U, hUopen.preimage f.continuous, hfy₀, fun y => s (f y),
      hsCont.comp f.continuous.continuousOn (Set.mapsTo_preimage f U),
      fun y hy => hs (f y) hy⟩

/-- Canonical map Th(f^* E) -> Th(E) induced by (y, w) |-> (f y, w). -/
def pullbackThomMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, X)) (E : EuclideanLineBundle X) :
    C(ThomSpace (pullbackBundle f E), ThomSpace E) :=
  thomQuotMap
    ⟨fun p => ⟨(f p.1.1, p.1.2), p.2.1, p.2.2⟩,
      Continuous.subtype_mk
        ((f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _⟩
    (fun _ hp => hp)

-- ============================================================================
-- Part 3: Concrete Counterexample Bundles A and B over [0, 1] and Literal
--         Set-Theoretic Fiber-Product Pullbacks at t = 0 and t = 1
-- ============================================================================

/-- First standard unit basis vector e_0 = (1, 0) in R^2. -/
def e0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Rotating unit vector v(t) = (cos(pi * t), sin(pi * t)) in R^2. -/
def rotVec (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (Real.pi * t), Real.sin (Real.pi * t)]

/-- Constant trivial rank-1 Euclidean line bundle A(t) = R * (1, 0) over [0, 1]. -/
def bundleA : EuclideanLineBundle unitInterval where
  dim := 2
  fiber _ := Submodule.span ℝ {e0}
  locally_trivial _ :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => e0, continuousOn_const, fun _ _ =>
      ⟨by
        rw [EuclideanSpace.norm_eq]
        simp [e0, Fin.sum_univ_two],
        rfl⟩⟩

/-- Rotating trivial rank-1 Euclidean line bundle B(t) = R * (cos(pi * t), sin(pi * t)) over [0, 1]. -/
def bundleB : EuclideanLineBundle unitInterval where
  dim := 2
  fiber t := Submodule.span ℝ {rotVec t.1}
  locally_trivial _ :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun t => rotVec t.1,
      (Continuous.continuousOn (by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
        · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))),
      fun t _ =>
        ⟨by
          rw [EuclideanSpace.norm_eq]
          simp [rotVec, Fin.sum_univ_two, Real.cos_sq_add_sin_sq],
          rfl⟩⟩

/-- Endpoint inclusion Unit -> [0, 1] at t = 0. -/
def pt0 : C(Unit, unitInterval) := ContinuousMap.const Unit 0

/-- Endpoint inclusion Unit -> [0, 1] at t = 1. -/
def pt1 : C(Unit, unitInterval) := ContinuousMap.const Unit 1

/-- Literal set-theoretic fiber product f^* E = { (y, (x, w)) in Y x (X x R^dim) | f y = x and w in E_x }. -/
def FiberProdSet {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(Y, X)) (E : EuclideanLineBundle X) :
    Set (Y × X × EuclideanSpace ℝ (Fin E.dim)) :=
  { q | f q.1 = q.2.1 ∧ q.2.2 ∈ E.fiber q.2.1 }

/-- Common endpoint fiber-product total set { ((), (t, w)) | w in R * e_0 } over Unit. -/
def endpointFiberSet (t : unitInterval) :
    Set (Unit × unitInterval × EuclideanSpace ℝ (Fin 2)) :=
  { q | q.2.1 = t ∧ q.2.2 ∈ Submodule.span ℝ {e0} }

/-- Unit disk bundle of the literal endpoint fiber product at t. -/
abbrev EndpointDisk (t : unitInterval) : Type :=
  { q : Unit × unitInterval × EuclideanSpace ℝ (Fin 2) //
      q ∈ endpointFiberSet t ∧ ‖q.2.2‖ ≤ 1 }

/-- Unit sphere predicate in EndpointDisk t. -/
def endpointIsSphere (t : unitInterval) (q : EndpointDisk t) : Prop :=
  ‖q.1.2.2‖ = 1

/-- Thom space of the literal endpoint fiber product at t. -/
abbrev EndpointThom (t : unitInterval) : Type :=
  ThomQuot (EndpointDisk t) (endpointIsSphere t)

/-- Canonical fiber-product bundle map Th(const_0^* A) -> Th(A), ((), (0, w)) |-> (0, w). -/
def endpointPullbackThomA0 : C(EndpointThom 0, ThomSpace bundleA) :=
  thomQuotMap
    ⟨fun q => ⟨q.1.2, q.2.1.2, q.2.2⟩,
      Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
    (fun _ h => h)

/-- Canonical fiber-product bundle map Th(const_1^* A) -> Th(A), ((), (1, w)) |-> (1, w). -/
def endpointPullbackThomA1 : C(EndpointThom 1, ThomSpace bundleA) :=
  thomQuotMap
    ⟨fun q => ⟨q.1.2, q.2.1.2, q.2.2⟩,
      Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
    (fun _ h => h)

/-- Canonical fiber-product bundle map Th(const_0^* B) -> Th(B), ((), (0, w)) |-> (0, w). -/
def endpointPullbackThomB0 : C(EndpointThom 0, ThomSpace bundleB) :=
  thomQuotMap
    ⟨fun q =>
      ⟨q.1.2,
        by
          change q.1.2.2 ∈ Submodule.span ℝ {rotVec q.1.2.1.1}
          have ht : q.1.2.1 = 0 := q.2.1.1
          have hv : rotVec (0 : ℝ) = e0 := by
            ext i
            fin_cases i <;> simp [rotVec, e0]
          rw [ht]
          change q.1.2.2 ∈ Submodule.span ℝ {rotVec (0 : ℝ)}
          rw [hv]
          exact q.2.1.2,
        q.2.2⟩,
      Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
    (fun _ h => h)

/-- Canonical fiber-product bundle map Th(const_1^* B) -> Th(B), ((), (1, w)) |-> (1, w). -/
def endpointPullbackThomB1 : C(EndpointThom 1, ThomSpace bundleB) :=
  thomQuotMap
    ⟨fun q =>
      ⟨q.1.2,
        by
          change q.1.2.2 ∈ Submodule.span ℝ {rotVec q.1.2.1.1}
          have ht : q.1.2.1 = 1 := q.2.1.1
          have hv : rotVec (1 : ℝ) = -e0 := by
            ext i
            fin_cases i <;> simp [rotVec, e0]
          have hspan : Submodule.span ℝ {rotVec (1 : ℝ)} = Submodule.span ℝ {e0} := by
            rw [hv]
            refine le_antisymm ?_ ?_
            · rw [Submodule.span_le, Set.singleton_subset_iff]
              exact Submodule.neg_mem _ (Submodule.subset_span rfl)
            · rw [Submodule.span_le, Set.singleton_subset_iff]
              simpa using Submodule.neg_mem (Submodule.span ℝ {-e0}) (Submodule.subset_span rfl)
          rw [ht]
          change q.1.2.2 ∈ Submodule.span ℝ {rotVec (1 : ℝ)}
          rw [hspan]
          exact q.2.1.2,
        q.2.2⟩,
      Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _⟩
    (fun _ h => h)

-- ============================================================================
-- Main Theorem (MO 425846: Non-Vacuousness + Negative Resolution)
-- ============================================================================

theorem main :
    IsFiniteCW Unit ∧
    IsFiniteCW unitInterval ∧
    Nonempty (H1Red StdLineThom (thomBase stdLineIsSphere) ≃+ ℤ) ∧
    IsOrientable bundleA ∧
    IsOrientable bundleB ∧
    FiberProdSet pt0 bundleA = endpointFiberSet 0 ∧
    FiberProdSet pt0 bundleB = endpointFiberSet 0 ∧
    FiberProdSet pt1 bundleA = endpointFiberSet 1 ∧
    FiberProdSet pt1 bundleB = endpointFiberSet 1 ∧
    endpointFiberSet 0 ≠ endpointFiberSet 1 ∧
    (∃ uA uB, IsIntegralThomClass bundleA uA ∧ IsIntegralThomClass bundleB uB ∧
      h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
        endpointPullbackThomA0 rfl uA =
      h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
        endpointPullbackThomB0 rfl uB) ∧
    (∃ uA uB, IsIntegralThomClass bundleA uA ∧ IsIntegralThomClass bundleB uB ∧
      h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
        endpointPullbackThomA1 rfl uA =
      h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
        endpointPullbackThomB1 rfl uB) ∧
    (¬ ∃ uA uB, IsIntegralThomClass bundleA uA ∧ IsIntegralThomClass bundleB uB ∧
      h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleA))
        endpointPullbackThomA0 rfl uA =
      h1Pullback (thomBase (endpointIsSphere 0)) (thomBase (isSphere bundleB))
        endpointPullbackThomB0 rfl uB ∧
      h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleA))
        endpointPullbackThomA1 rfl uA =
      h1Pullback (thomBase (endpointIsSphere 1)) (thomBase (isSphere bundleB))
        endpointPullbackThomB1 rfl uB) ∧
    (¬ ∃ choice : ∀ (X : Type) [TopologicalSpace X], IsFiniteCW X →
        (E : EuclideanLineBundle X) → IsOrientable E →
        H1Red (ThomSpace E) (thomBase (isSphere E)),
      (∀ (X : Type) [TopologicalSpace X] (hX : IsFiniteCW X)
        (E : EuclideanLineBundle X) (hE : IsOrientable E),
        IsIntegralThomClass E (choice X hX E hE)) ∧
      (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
        (hX : IsFiniteCW X) (hY : IsFiniteCW Y)
        (f : C(Y, X)) (E : EuclideanLineBundle X)
        (hE : IsOrientable E) (hfE : IsOrientable (pullbackBundle f E)),
        choice Y hY (pullbackBundle f E) hfE =
          h1Pullback (thomBase (isSphere (pullbackBundle f E))) (thomBase (isSphere E))
            (pullbackThomMap f E) rfl (choice X hX E hE))) := by
  sorry

end

end OMA.S_mo_425846
