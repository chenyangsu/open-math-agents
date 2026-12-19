import Mathlib

/-!
# Growth rate of poly-ℤ groups

Source: https://mathoverflow.net/questions/429500
Credit: @chenyangsu

MathOverflow 429500 asks for necessary and sufficient conditions on the automorphisms φᵢ
of a poly-ℤ group
  G = (...((ℤ ⋊_{φ₁} ℤ) ⋊_{φ₂} ℤ) ...) ⋊_{φₙ} ℤ
for G to have polynomial growth, and whether one can read the growth rate from integer
matrices Mᵢ ∈ GL(mᵢ, ℤ) attached to the φᵢ (generalizing the case ℤᵐ ⋊_M ℤ where earlier
automorphisms are trivial).

We formalize:
1. The exact necessary and sufficient characterization and polynomial-vs-exponential
   dichotomy for every poly-ℤ tower T:
   - G has polynomial growth iff G is virtually nilpotent iff at every extension step
     G_{k+1} = G_k ⋊_{φ_k} ℤ, the restriction of φ_k to the characteristic Fitting
     subgroup Fit(G_k) induces a quasi-unipotent integer matrix M_k ∈ GL(m_k, ℤ) on
     the torsion-free abelianization Fit(G_k)^ab / tors (all complex eigenvalues are
     roots of unity).
   - Moreover, G has polynomial growth iff G does not have exponential growth.
2. The special case ℤᵐ ⋊_M ℤ (trivial earlier automorphisms) together with Kronecker's
   equivalent characterizations for M ∈ GL(m, ℤ): all complex eigenvalues are roots of
   unity iff all complex eigenvalues lie on the unit circle iff (M^r - I)^m = 0 for some r > 0.
3. A 4-factor counterexample refuting the naive full-abelianization criterion (where every
   φ_k induces a quasi-unipotent matrix on G_k^ab / tors, yet G has exponential growth).
-/

namespace OMA.S_mo_429500

/-- Action of `Multiplicative ℤ` on a group `G` by integer powers of an automorphism `φ`. -/
def zpowAction {G : Type} [Group G] (φ : MulAut G) : Multiplicative ℤ →* MulAut G where
  toFun z := φ ^ Multiplicative.toAdd z
  map_one' := by simp
  map_mul' x y := by simp [zpow_add]

/-- Data packaged at depth `n` of an iterated split poly-`ℤ` tower. -/
structure PolyZLevel where
  Tower : Type
  Carrier : Tower → Type
  instGroup : ∀ t, Group (Carrier t)

/-- Base level of a poly-`ℤ` tower: the single group `ℤ`. -/
def polyZBase : PolyZLevel where
  Tower := PUnit
  Carrier := fun _ => Multiplicative ℤ
  instGroup := fun _ => inferInstance

/-- One semidirect extension step `G ↦ G ⋊_{φ} ℤ` on a level of poly-`ℤ` towers. -/
def polyZStep (prev : PolyZLevel) : PolyZLevel where
  Tower := Σ t : prev.Tower, @MulAut (prev.Carrier t) (prev.instGroup t).toMul
  Carrier := fun ⟨t, φ⟩ =>
    letI := prev.instGroup t
    prev.Carrier t ⋊[zpowAction φ] Multiplicative ℤ
  instGroup := fun ⟨t, _φ⟩ =>
    letI := prev.instGroup t
    inferInstance

/-- Recursive construction of iterated split poly-`ℤ` towers:
depth `0` is `ℤ`, and depth `n + 1` adjoins a semidirect factor `⋊_{φ} ℤ`. -/
def polyZLevel : ℕ → PolyZLevel
  | 0 => polyZBase
  | n + 1 => polyZStep (polyZLevel n)

/-- A poly-`ℤ` tower with `n` semidirect steps (`n + 1` copies of `ℤ`). -/
abbrev PolyZTower (n : ℕ) : Type := (polyZLevel n).Tower

/-- The group realized by a poly-`ℤ` tower `T`. -/
abbrev TowerGroup {n : ℕ} (T : PolyZTower n) : Type := (polyZLevel n).Carrier T

instance instGroupTowerGroup {n : ℕ} (T : PolyZTower n) : Group (TowerGroup T) :=
  (polyZLevel n).instGroup T

/-- Radius-`r` word ball of a finite set `S` in a group `G`. -/
noncomputable def wordBall {G : Type} [Group G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | r + 1 =>
    letI := Classical.decEq G
    wordBall S r ∪ (wordBall S r).biUnion fun g =>
      (S ∪ S.image Inv.inv).image fun s => g * s

/-- A group `G` has polynomial growth if it admits a finite generating set whose word-ball
cardinalities are bounded by a polynomial in the radius. -/
def HasPolynomialGrowth (G : Type) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
    ∃ C d : ℕ, ∀ r : ℕ, (wordBall S r).card ≤ C * (r + 1) ^ d

/-- A group `G` has exponential growth if it admits a finite generating set whose word-ball
cardinalities grow at least exponentially in the radius. -/
def HasExponentialGrowth (G : Type) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, 2 ^ L ≤ (wordBall S (K * L)).card

/-- The Fitting subgroup of `G`: the supremum of all normal nilpotent subgroups of `G`. -/
def fittingSubgroup (G : Type) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- Every automorphism of `G` restricts to an automorphism of its characteristic Fitting subgroup. -/
def restrictToFitting {G : Type} [Group G] (φ : MulAut G) :
    MulAut (fittingSubgroup G) :=
  let map_mem : ∀ (ψ : MulAut G) {x : G}, x ∈ fittingSubgroup G → ψ x ∈ fittingSubgroup G :=
    fun ψ {x} hx => by
      have hle : fittingSubgroup G ≤ (fittingSubgroup G).comap ψ.toMonoidHom := by
        refine sSup_le fun N hN => ?_
        have hmapN : (N.map ψ.toMonoidHom).Normal := hN.1.map ψ.toMonoidHom ψ.surjective
        have hnil : Group.IsNilpotent (N.map ψ.toMonoidHom) :=
          (Group.isNilpotent_congr (ψ.subgroupMap N)).mp hN.2
        have hsub : N.map ψ.toMonoidHom ≤ fittingSubgroup G :=
          le_sSup (s := {K : Subgroup G | K.Normal ∧ Group.IsNilpotent K}) ⟨hmapN, hnil⟩
        exact Subgroup.map_le_iff_le_comap.mp hsub
      exact hle hx
  { toFun := fun x => ⟨φ x.1, map_mem φ x.2⟩
    invFun := fun x => ⟨φ.symm x.1, map_mem φ.symm x.2⟩
    left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext (φ.apply_symm_apply x.1)
    map_mul' := fun x y => Subtype.ext (φ.map_mul x.1 y.1) }

/-- The torsion-free abelianization `H^ab / tors(H^ab)` of a group `H` as a `ℤ`-module. -/
abbrev TorsionFreeAbelianization (H : Type) [Group H] : Type :=
  Additive (Abelianization H) ⧸ Submodule.torsion ℤ (Additive (Abelianization H))

/-- The `ℤ`-linear automorphism of `H^ab / tors(H^ab)` induced by a group automorphism `ψ` of `H`. -/
def inducedTFAbEquiv {H : Type} [Group H] (ψ : MulAut H) :
    TorsionFreeAbelianization H ≃ₗ[ℤ] TorsionFreeAbelianization H :=
  let eMul : Abelianization H ≃* Abelianization H := MulEquiv.abelianizationCongr ψ
  let eAdd : Additive (Abelianization H) ≃+ Additive (Abelianization H) :=
    { toFun := fun x => Additive.ofMul (eMul (Additive.toMul x))
      invFun := fun x => Additive.ofMul (eMul.symm (Additive.toMul x))
      left_inv := fun x => eMul.symm_apply_apply x
      right_inv := fun x => eMul.apply_symm_apply x
      map_add' := fun x y => eMul.map_mul x y }
  let eLin : Additive (Abelianization H) ≃ₗ[ℤ] Additive (Abelianization H) :=
    eAdd.toIntLinearEquiv
  Submodule.Quotient.equiv (Submodule.torsion ℤ (Additive (Abelianization H)))
    (Submodule.torsion ℤ (Additive (Abelianization H))) eLin <| by
      ext y
      constructor
      · rintro ⟨x, ⟨a, hax⟩, rfl⟩
        refine ⟨a, ?_⟩
        change (a : ℤ) • eLin x = 0
        rw [← map_smul]
        change eLin (a • x) = 0
        rw [hax, map_zero]
      · rintro ⟨a, hay⟩
        refine ⟨eLin.symm y, ⟨a, ?_⟩, eLin.apply_symm_apply y⟩
        change (a : ℤ) • eLin.symm y = 0
        rw [← map_smul]
        change eLin.symm (a • y) = 0
        rw [hay, map_zero]

/-- An integer matrix `M ∈ M_m(ℤ)` is quasi-unipotent if every complex root of its
characteristic polynomial is a root of unity. -/
def IsQuasiUnipotentMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∀ μ : ℂ, (M.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ → ∃ r : ℕ, 0 < r ∧ μ ^ r = 1

/-- A `ℤ`-linear automorphism `f` of a `ℤ`-module `A` admits a finite `ℤ`-basis in which
it is represented by a quasi-unipotent invertible integer matrix `M ∈ GL(m, ℤ)`. -/
def HasQuasiUnipotentMatrix {A : Type} [AddCommGroup A] (f : A ≃ₗ[ℤ] A) : Prop :=
  ∃ (m : ℕ) (b : Module.Basis (Fin m) ℤ A) (M : Matrix (Fin m) (Fin m) ℤ),
    IsUnit M.det ∧
    M = LinearMap.toMatrix b b f.toLinearMap ∧
    IsQuasiUnipotentMatrix M

/-- Exact necessary and sufficient condition on a poly-`ℤ` tower: at every extension step
`G_{k+1} = G_k ⋊_{φ_k} ℤ`, the restriction of `φ_k` to `Fit(G_k)` induces a quasi-unipotent
matrix in `GL(m_k, ℤ)` on `Fit(G_k)^ab / tors`. -/
def TowerQuasiUnipotent : {n : ℕ} → PolyZTower n → Prop
  | 0, _ => True
  | _ + 1, ⟨T, φ⟩ =>
    TowerQuasiUnipotent T ∧
    HasQuasiUnipotentMatrix (inducedTFAbEquiv (restrictToFitting φ))

/-- Naive (insufficient) condition testing quasi-unipotency on the full torsion-free
abelianization `G_k^ab / tors` instead of `Fit(G_k)^ab / tors`. -/
def TowerNaiveAbelianQuasiUnipotent : {n : ℕ} → PolyZTower n → Prop
  | 0, _ => True
  | _ + 1, ⟨T, φ⟩ =>
    TowerNaiveAbelianQuasiUnipotent T ∧
    HasQuasiUnipotentMatrix (inducedTFAbEquiv φ)

/-- The automorphism of `Multiplicative (Fin m → ℤ)` induced by `M ∈ GL(m, ℤ)`. -/
def matrixAut {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    MulAut (Multiplicative (Fin m → ℤ)) where
  toFun v := Multiplicative.ofAdd (Matrix.mulVec M.1 (Multiplicative.toAdd v))
  invFun v := Multiplicative.ofAdd (Matrix.mulVec (M⁻¹).1 (Multiplicative.toAdd v))
  left_inv v := by
    show Multiplicative.ofAdd (Matrix.mulVec (M⁻¹).1 (Matrix.mulVec M.1 (Multiplicative.toAdd v))) = v
    rw [Matrix.mulVec_mulVec]
    have hmul : (M⁻¹).1 * M.1 = 1 := congrArg Units.val (inv_mul_cancel M)
    rw [hmul, Matrix.one_mulVec]
    rfl
  right_inv v := by
    show Multiplicative.ofAdd (Matrix.mulVec M.1 (Matrix.mulVec (M⁻¹).1 (Multiplicative.toAdd v))) = v
    rw [Matrix.mulVec_mulVec]
    have hmul : M.1 * (M⁻¹).1 = 1 := congrArg Units.val (mul_inv_cancel M)
    rw [hmul, Matrix.one_mulVec]
    rfl
  map_mul' u v := by
    show Multiplicative.ofAdd (Matrix.mulVec M.1 (Multiplicative.toAdd u + Multiplicative.toAdd v)) = _
    rw [Matrix.mulVec_add]
    rfl

theorem main :
    (∀ (n : ℕ) (T : PolyZTower n),
      (HasPolynomialGrowth (TowerGroup T) ↔ Group.IsVirtuallyNilpotent (TowerGroup T)) ∧
      (Group.IsVirtuallyNilpotent (TowerGroup T) ↔ TowerQuasiUnipotent T) ∧
      (HasPolynomialGrowth (TowerGroup T) ↔ ¬ HasExponentialGrowth (TowerGroup T))) ∧
    (∀ (m : ℕ) (M : Matrix.GeneralLinearGroup (Fin m) ℤ),
      (HasPolynomialGrowth
          (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) ↔
        IsQuasiUnipotentMatrix (M : Matrix (Fin m) (Fin m) ℤ)) ∧
      (IsQuasiUnipotentMatrix (M : Matrix (Fin m) (Fin m) ℤ) ↔
        ∀ μ : ℂ, ((M : Matrix (Fin m) (Fin m) ℤ).map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ →
          ‖μ‖ = 1) ∧
      (IsQuasiUnipotentMatrix (M : Matrix (Fin m) (Fin m) ℤ) ↔
        ∃ r : ℕ, 0 < r ∧ ((M : Matrix (Fin m) (Fin m) ℤ) ^ r - 1) ^ m = 0)) ∧
    (∃ T : PolyZTower 3,
      TowerNaiveAbelianQuasiUnipotent T ∧
      HasExponentialGrowth (TowerGroup T) ∧
      ¬ HasPolynomialGrowth (TowerGroup T)) := by
  sorry

end OMA.S_mo_429500
