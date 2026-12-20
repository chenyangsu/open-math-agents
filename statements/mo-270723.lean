import Mathlib

/-!
# Haar measure on PGL(2, Q_p), the local Jacquet-Langlands correspondence, and Ihara's theorem

Source: https://mathoverflow.net/questions/270723
Credit: @chenyangsu

For an odd prime p, let G = PGL(2, Q_p) = GL(2, Q_p) / Z and K = Z * GL(2, Z_p) / Z <= G.
This statement formalizes the exact Haar measure normalizations and product calculation
asked in MathOverflow 270723:
1. Existence of Haar measures on G with prescribed volume on K, strong continuity and
   irreducibility of the Steinberg representation St of G on harmonic alternating l^2
   1-cochains on the Bruhat-Tits tree T_p, and the exact formal degree formula
   d_mu(St) = (p - 1) / (2 * mu(K)), so mu(K) = (p - 1) / 2 iff d_mu(St) = 1.
2. Ihara's theorem and covolume formula for any torsion-free discrete cocompact lattice
   Gamma <= G: the double coset space Gamma \ G / K is finite of cardinality h > 0,
   Gamma is isomorphic to the free group on n = ((p - 1) / 2) * h + 1 generators,
   and covol_nu(Gamma \ G) = h * nu(K) for every Haar measure nu on G (in particular
   h = 2(n - 1)/(p - 1) when nu(K) = 1, and n - 1 when nu(K) = (p - 1)/2).
3. Haar-measure invariance of the product of formal dimension and covolume: for St it
   equals n - 1, and for any discrete series (square-integrable unitary) representation pi
   of G whose formal dimension in the Steinberg=1 normalization equals m, the product
   d_nu(pi) * covol_nu(Gamma \ G) equals m * (n - 1) for every Haar measure nu on G.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_270723

/-- The general linear group GL(2, Q_p). -/
abbrev GL2 (p : ℕ) [Fact p.Prime] :=
  Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]

/-- The projective general linear group PGL(2, Q_p) = GL(2, Q_p) / Z. -/
abbrev PGL2 (p : ℕ) [Fact p.Prime] :=
  GL2 p ⧸ Subgroup.center (GL2 p)

/-- The maximal compact open subgroup K = Z * GL(2, Z_p) / Z inside PGL(2, Q_p). -/
noncomputable def PGL2Int (p : ℕ) [Fact p.Prime] : Subgroup (PGL2 p) :=
  Subgroup.map
    ((QuotientGroup.mk' (Subgroup.center (GL2 p))).comp
      (Matrix.GeneralLinearGroup.map (PadicInt.Coe.ringHom (p := p))))
    ⊤

/-- Vertices of the Bruhat-Tits tree T_p, identified with left cosets PGL(2, Q_p) / K. -/
abbrev BTVertex (p : ℕ) [Fact p.Prime] :=
  PGL2 p ⧸ PGL2Int p

/-- The matrix [[0, 1], [p, 0]] in GL(2, Q_p) representing the edge inversion on T_p. -/
noncomputable def omegaMat (p : ℕ) [Fact p.Prime] : GL2 p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℚ_[p]), 1; (p : ℚ_[p]), 0] (by
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simp [Matrix.det_fin_two, hp])

/-- The image of omegaMat in PGL(2, Q_p). -/
noncomputable def omegaPGL (p : ℕ) [Fact p.Prime] : PGL2 p :=
  QuotientGroup.mk' (Subgroup.center (GL2 p)) (omegaMat p)

/-- Adjacency in the Bruhat-Tits tree T_p: g1 K ~ g2 K iff g1^{-1} g2 in K * omega * K. -/
def btAdj (p : ℕ) [Fact p.Prime] (x y : BTVertex p) : Prop :=
  ∃ g₁ g₂ : PGL2 p,
    (g₁ : BTVertex p) = x ∧ (g₂ : BTVertex p) = y ∧
    ∃ k₁ ∈ PGL2Int p, ∃ k₂ ∈ PGL2Int p,
      g₁⁻¹ * g₂ = k₁ * omegaPGL p * k₂

/-- Oriented edges of the Bruhat-Tits tree T_p. -/
abbrev BTOrientedEdge (p : ℕ) [Fact p.Prime] : Type :=
  { e : BTVertex p × BTVertex p // btAdj p e.1 e.2 }

/-- Reversal of an oriented edge in the Bruhat-Tits tree T_p. -/
noncomputable def BTOrientedEdge.rev (p : ℕ) [Fact p.Prime] (e : BTOrientedEdge p) :
    BTOrientedEdge p :=
  ⟨(e.1.2, e.1.1), by
    rcases e.2 with ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
    refine ⟨g₂, g₁, h₂, h₁, k₂⁻¹, inv_mem hk₂, k₁⁻¹, inv_mem hk₁, ?_⟩
    have hom : (omegaPGL p)⁻¹ = omegaPGL p := by
      rw [inv_eq_iff_mul_eq_one]
      show QuotientGroup.mk' (Subgroup.center (GL2 p)) (omegaMat p * omegaMat p) = 1
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk',
        Matrix.GeneralLinearGroup.center_eq_range_scalar]
      have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      refine ⟨Units.mk0 (p : ℚ_[p]) hp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [omegaMat, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.natCast_apply]
    calc
      g₂⁻¹ * g₁ = (g₁⁻¹ * g₂)⁻¹ := by rw [mul_inv_rev, inv_inv]
      _ = (k₁ * omegaPGL p * k₂)⁻¹ := by rw [hmul]
      _ = k₂⁻¹ * (omegaPGL p)⁻¹ * k₁⁻¹ := by rw [mul_inv_rev, mul_inv_rev, mul_assoc]
      _ = k₂⁻¹ * omegaPGL p * k₁⁻¹ := by rw [hom]⟩

/-- Left action of PGL(2, Q_p) on oriented edges of T_p as permutations. -/
noncomputable def BTOrientedEdge.actEquiv (p : ℕ) [Fact p.Prime] (g : PGL2 p) :
    BTOrientedEdge p ≃ BTOrientedEdge p where
  toFun e := ⟨(g • e.1.1, g • e.1.2), by
    rcases e.2 with ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
    refine ⟨g * g₁, g * g₂, ?_, ?_, k₁, hk₁, k₂, hk₂, ?_⟩
    · rw [← h₁]; rfl
    · rw [← h₂]; rfl
    · rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹, inv_mul_cancel, one_mul]; exact hmul⟩
  invFun e := ⟨(g⁻¹ • e.1.1, g⁻¹ • e.1.2), by
    rcases e.2 with ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
    refine ⟨g⁻¹ * g₁, g⁻¹ * g₂, ?_, ?_, k₁, hk₁, k₂, hk₂, ?_⟩
    · rw [← h₁]; rfl
    · rw [← h₂]; rfl
    · rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc g, mul_inv_cancel, one_mul]; exact hmul⟩
  left_inv e := Subtype.ext (Prod.ext (by simp) (by simp))
  right_inv e := Subtype.ext (Prod.ext (by simp) (by simp))

/-- The complex Hilbert space l^2(E_or(T_p)). -/
noncomputable abbrev BTL2 (p : ℕ) [Fact p.Prime] :=
  lp (fun _ : BTOrientedEdge p => ℂ) 2

/-- Unitary action of g in PGL(2, Q_p) on l^2(E_or(T_p)) by (g . f)(e) = f(g^{-1} . e). -/
noncomputable def btL2Equiv (p : ℕ) [Fact p.Prime] (g : PGL2 p) :
    BTL2 p ≃ₗᵢ[ℂ] BTL2 p where
  toFun f :=
    ⟨fun e => f (BTOrientedEdge.actEquiv p g⁻¹ e), by
      have hf : Memℓp (f : BTOrientedEdge p → ℂ) 2 := lp.memℓp f
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [memℓp_gen_iff h2] at hf
      exact (memℓp_gen_iff h2).mpr
        (((BTOrientedEdge.actEquiv p g⁻¹).summable_iff
          (f := fun e => ‖(f : BTOrientedEdge p → ℂ) e‖ ^ (2 : ℝ≥0∞).toReal)).mpr hf)⟩
  invFun f :=
    ⟨fun e => f (BTOrientedEdge.actEquiv p g e), by
      have hf : Memℓp (f : BTOrientedEdge p → ℂ) 2 := lp.memℓp f
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [memℓp_gen_iff h2] at hf
      exact (memℓp_gen_iff h2).mpr
        (((BTOrientedEdge.actEquiv p g).summable_iff
          (f := fun e => ‖(f : BTOrientedEdge p → ℂ) e‖ ^ (2 : ℝ≥0∞).toReal)).mpr hf)⟩
  left_inv f := by
    ext e
    exact congrArg (f : BTOrientedEdge p → ℂ) (Subtype.ext (Prod.ext
      (show g⁻¹ • (g • e.1.1) = e.1.1 by simp)
      (show g⁻¹ • (g • e.1.2) = e.1.2 by simp)))
  right_inv f := by
    ext e
    exact congrArg (f : BTOrientedEdge p → ℂ) (Subtype.ext (Prod.ext
      (show g • (g⁻¹ • e.1.1) = e.1.1 by simp)
      (show g • (g⁻¹ • e.1.2) = e.1.2 by simp)))
  map_add' _ _ := by ext e; rfl
  map_smul' _ _ := by ext e; rfl
  norm_map' f := by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    congr 1
    exact (BTOrientedEdge.actEquiv p g⁻¹).tsum_eq
      (fun e => ‖(f : BTOrientedEdge p → ℂ) e‖ ^ (2 : ℝ≥0∞).toReal)

/-- The submodule of alternating harmonic l^2 1-cochains on the Bruhat-Tits tree T_p. -/
noncomputable def SteinbergSubmodule (p : ℕ) [Fact p.Prime] : Submodule ℂ (BTL2 p) where
  carrier :=
    { f : BTL2 p |
      (∀ e : BTOrientedEdge p, f (BTOrientedEdge.rev p e) = -f e) ∧
      (∀ v : BTVertex p,
        HasSum (fun w : { w : BTVertex p // btAdj p v w } => f ⟨(v, w.1), w.2⟩) 0) }
  zero_mem' := ⟨fun _ => by simp, fun _ => hasSum_zero⟩
  add_mem' {a b} hf hg :=
    ⟨fun e => by simp [hf.1 e, hg.1 e]; ring,
     fun v => by
       have hsum := (hf.2 v).add (hg.2 v)
       rw [add_zero] at hsum
       exact hsum⟩
  smul_mem' c f hf :=
    ⟨fun e => by simp [hf.1 e],
     fun v => by
       have hsum := (hf.2 v).const_smul c
       rw [smul_zero] at hsum
       exact hsum⟩

/-- The Steinberg Hilbert space (closure of SteinbergSubmodule, which is already closed). -/
noncomputable abbrev SteinbergSpace (p : ℕ) [Fact p.Prime] :=
  (SteinbergSubmodule p).topologicalClosure

/-- The Steinberg unitary representation of PGL(2, Q_p). -/
noncomputable def SteinbergRep (p : ℕ) [Fact p.Prime] :
    PGL2 p →* unitary (SteinbergSpace p →L[ℂ] SteinbergSpace p) where
  toFun g :=
    let mapSub : ∀ h : PGL2 p, ∀ f ∈ SteinbergSpace p, btL2Equiv p h f ∈ SteinbergSpace p :=
      fun h f hf => by
        have hmaps : Set.MapsTo (btL2Equiv p h) (SteinbergSubmodule p : Set (BTL2 p))
            (SteinbergSubmodule p : Set (BTL2 p)) := by
          rintro x ⟨hxalt, hxharm⟩
          refine ⟨fun e => ?_, fun v => ?_⟩
          · exact hxalt (BTOrientedEdge.actEquiv p h⁻¹ e)
          · let equivN : { w : BTVertex p // btAdj p v w } ≃
                { w : BTVertex p // btAdj p (h⁻¹ • v) w } :=
              { toFun := fun w => ⟨h⁻¹ • w.1, by
                  rcases w.2 with ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
                  refine ⟨h⁻¹ * g₁, h⁻¹ * g₂, ?_, ?_, k₁, hk₁, k₂, hk₂, ?_⟩
                  · rw [← h₁]; rfl
                  · rw [← h₂]; rfl
                  · rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc h, mul_inv_cancel, one_mul]
                    exact hmul⟩
                invFun := fun w => ⟨h • w.1, by
                  rcases w.2 with ⟨g₁, g₂, h₁, h₂, k₁, hk₁, k₂, hk₂, hmul⟩
                  refine ⟨h * g₁, h * g₂, ?_, ?_, k₁, hk₁, k₂, hk₂, ?_⟩
                  · change h • (g₁ : BTVertex p) = v
                    rw [h₁, smul_inv_smul]
                  · rw [← h₂]; rfl
                  · rw [mul_inv_rev, mul_assoc, ← mul_assoc h⁻¹, inv_mul_cancel, one_mul]
                    exact hmul⟩
                left_inv := fun w => by ext; simp
                right_inv := fun w => by ext; simp }
            have hfun : (fun w : { w : BTVertex p // btAdj p v w } =>
                (btL2Equiv p h x : BTOrientedEdge p → ℂ) ⟨(v, w.1), w.2⟩) =
                (fun w : { w : BTVertex p // btAdj p v w } =>
                (x : BTOrientedEdge p → ℂ) ⟨(h⁻¹ • v, (equivN w).1), (equivN w).2⟩) := rfl
            rw [hfun]
            exact (equivN.hasSum_iff (f := fun w : { w : BTVertex p // btAdj p (h⁻¹ • v) w } =>
              (x : BTOrientedEdge p → ℂ) ⟨(h⁻¹ • v, w.1), w.2⟩)).mpr (hxharm (h⁻¹ • v))
        exact (hmaps.closure (btL2Equiv p h).continuous) hf
    let e : SteinbergSpace p ≃ₗᵢ[ℂ] SteinbergSpace p :=
      { toFun := fun f => ⟨btL2Equiv p g f.1, mapSub g f.1 f.2⟩
        invFun := fun f => ⟨btL2Equiv p g⁻¹ f.1, mapSub g⁻¹ f.1 f.2⟩
        left_inv := fun f => by
          ext e'
          exact congrArg (f.1 : BTOrientedEdge p → ℂ) (Subtype.ext (Prod.ext
            (show g⁻¹ • (g⁻¹⁻¹ • e'.1.1) = e'.1.1 by simp)
            (show g⁻¹ • (g⁻¹⁻¹ • e'.1.2) = e'.1.2 by simp)))
        right_inv := fun f => by
          ext e'
          exact congrArg (f.1 : BTOrientedEdge p → ℂ) (Subtype.ext (Prod.ext
            (show g⁻¹⁻¹ • (g⁻¹ • e'.1.1) = e'.1.1 by simp)
            (show g⁻¹⁻¹ • (g⁻¹ • e'.1.2) = e'.1.2 by simp)))
        map_add' := fun _ _ => by ext e'; rfl
        map_smul' := fun _ _ => by ext e'; rfl
        norm_map' := fun f => (btL2Equiv p g).norm_map f.1 }
    ⟨(e : SteinbergSpace p →L[ℂ] SteinbergSpace p), by
      rw [Unitary.mem_iff]
      constructor
      · rw [LinearIsometryEquiv.star_eq_symm]
        exact ContinuousLinearMap.ext fun f => e.left_inv f
      · rw [LinearIsometryEquiv.star_eq_symm]
        exact ContinuousLinearMap.ext fun f => e.right_inv f⟩
  map_one' := by
    apply Subtype.ext
    ext f e'
    exact congrArg (f.1 : BTOrientedEdge p → ℂ) (Subtype.ext (Prod.ext
      (show (1 : PGL2 p)⁻¹ • e'.1.1 = e'.1.1 by simp)
      (show (1 : PGL2 p)⁻¹ • e'.1.2 = e'.1.2 by simp)))
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    ext f e'
    exact congrArg (f.1 : BTOrientedEdge p → ℂ) (Subtype.ext (Prod.ext
      (show (g₁ * g₂)⁻¹ • e'.1.1 = g₂⁻¹ • (g₁⁻¹ • e'.1.1) by rw [mul_inv_rev, mul_smul])
      (show (g₁ * g₂)⁻¹ • e'.1.2 = g₂⁻¹ • (g₁⁻¹ • e'.1.2) by rw [mul_inv_rev, mul_smul])))

/-- Strong continuity of a unitary representation. -/
def IsStronglyContinuous {G H : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* unitary (H →L[ℂ] H)) : Prop :=
  ∀ v : H, Continuous (fun g : G => (π g : H →L[ℂ] H) v)

/-- Topological irreducibility of a unitary representation. -/
def IsTopIrreducible {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* unitary (H →L[ℂ] H)) : Prop :=
  Nontrivial H ∧ ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
    (∀ g : G, ∀ w ∈ W, (π g : H →L[ℂ] H) w ∈ W) → W = ⊥ ∨ W = ⊤

/-- Formal degree d > 0 of a discrete series (square-integrable unitary) representation
with respect to a measure mu, defined by Schur orthogonality of matrix coefficients. -/
def HasFormalDegree {G H : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure G) (π : G →* unitary (H →L[ℂ] H)) (d : ℝ) : Prop :=
  0 < d ∧ ∀ v w : H,
    ∫⁻ g, ENNReal.ofReal (‖@inner ℂ H _ ((π g : H →L[ℂ] H) v) w‖ ^ 2) ∂μ =
      ENNReal.ofReal (‖v‖ ^ 2 * ‖w‖ ^ 2 / d)

/-- A torsion-free discrete cocompact lattice Gamma <= PGL(2, Q_p). -/
def IsTorsionFreeLattice (p : ℕ) [Fact p.Prime] (Γ : Subgroup (PGL2 p)) : Prop :=
  DiscreteTopology Γ ∧
  CompactSpace (MulAction.orbitRel.Quotient Γ (PGL2 p)) ∧
  (∀ γ ∈ Γ, ∀ k : ℕ, 0 < k → γ ^ k = 1 → γ = 1)

/-- The double coset space Gamma \ PGL(2, Q_p) / PGL(2, Z_p). -/
abbrev DoubleCosets (p : ℕ) [Fact p.Prime] (Γ : Subgroup (PGL2 p)) :=
  MulAction.orbitRel.Quotient Γ (BTVertex p)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ∀ [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)],
    ((∀ c : ℝ, 0 < c →
        ∃ μ : Measure (PGL2 p), μ.IsHaarMeasure ∧
          μ (PGL2Int p : Set (PGL2 p)) = ENNReal.ofReal c) ∧
     IsStronglyContinuous (SteinbergRep p) ∧
     IsTopIrreducible (SteinbergRep p) ∧
     ∀ (μ : Measure (PGL2 p)) [μ.IsHaarMeasure],
       HasFormalDegree μ (SteinbergRep p)
         (((p : ℝ) - 1) / (2 * (μ (PGL2Int p : Set (PGL2 p))).toReal)) ∧
       (HasFormalDegree μ (SteinbergRep p) 1 ↔
         μ (PGL2Int p : Set (PGL2 p)) = ENNReal.ofReal (((p : ℝ) - 1) / 2))) ∧
    (∀ (Γ : Subgroup (PGL2 p)), IsTorsionFreeLattice p Γ →
      Finite (DoubleCosets p Γ) ∧
      let h := Nat.card (DoubleCosets p Γ)
      let n := (p - 1) / 2 * h + 1
      0 < h ∧
      2 * (n - 1) = (p - 1) * h ∧
      Nonempty (Γ ≃* FreeGroup (Fin n)) ∧
      ∀ (ν : Measure (PGL2 p)) [ν.IsHaarMeasure],
        MeasureTheory.covolume Γ (PGL2 p) ν =
          (h : ℝ≥0∞) * ν (PGL2Int p : Set (PGL2 p)) ∧
        (ν (PGL2Int p : Set (PGL2 p)) = 1 →
          (MeasureTheory.covolume Γ (PGL2 p) ν).toReal =
            2 * ((n : ℝ) - 1) / ((p : ℝ) - 1)) ∧
        (ν (PGL2Int p : Set (PGL2 p)) = ENNReal.ofReal (((p : ℝ) - 1) / 2) →
          (MeasureTheory.covolume Γ (PGL2 p) ν).toReal = (n : ℝ) - 1) ∧
        (((p : ℝ) - 1) / (2 * (ν (PGL2Int p : Set (PGL2 p))).toReal)) *
          (MeasureTheory.covolume Γ (PGL2 p) ν).toReal = (n : ℝ) - 1 ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          [Nontrivial H] (π : PGL2 p →* unitary (H →L[ℂ] H))
          (μ_cms : Measure (PGL2 p)) [μ_cms.IsHaarMeasure]
          (m d_ν : ℝ),
          HasFormalDegree μ_cms (SteinbergRep p) 1 →
          HasFormalDegree μ_cms π m →
          HasFormalDegree ν π d_ν →
          d_ν * (MeasureTheory.covolume Γ (PGL2 p) ν).toReal = m * ((n : ℝ) - 1)) := by
  sorry

end OMA.S_mo_270723
