import Mathlib

/-!
# Unramified constituent of Weil representation of U(2)

Source: https://mathoverflow.net/questions/406506
Credit: @chenyangsu

Let E/F be an unramified quadratic extension of non-archimedean local fields of characteristic
zero, with nontrivial Galois involution sigma. Let omega be the quadratic character of F^*
associated to E/F by local class field theory (trivial on norms N_{E/F}(E^*) and -1 off norms),
and let gamma : E^* -> C be an unramified unitary character whose restriction to F^* is omega.

Let W_2 = E^2 be the split 2-dimensional hermitian space over E with hermitian form
H(x, y) = x_0 * sigma(y_1) + x_1 * sigma(y_0), U(W_2) its unitary group, B its upper-triangular
Borel subgroup, and K = U(W_2) intersect GL_2(O_E) its hyperspecial maximal compact subgroup.

Fix an unramified additive character psi of F (conductor O_F) and a trace-zero unit delta in
O_E^* with delta + sigma(delta) = 0. The Weil representation Omega_{2,gamma} of U(W_2) on the
Schwartz space S(E) is characterized by its Schrodinger formulas on the torus, unipotent radical,
and Weyl element. We state that such a Weil representation exists, has an irreducible unramified
subrepresentation containing all K-fixed vectors, and that every irreducible unramified
constituent (subquotient) of Omega_{2,gamma} is isomorphic as a U(W_2)-representation to every
irreducible unramified constituent of the smooth normalized parabolically induced representation
Ind_B^{U(W_2)}(gamma).
-/

namespace OMA.S_mo_406506

open scoped ValuativeRel WithZero

/-- The canonical discrete valuation of a non-archimedean local field valued in `ℤᵐ⁰`. -/
noncomputable def valInt (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : K →*₀ ℤᵐ⁰ :=
  (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toMonoidWithZeroHom.comp
    (ValuativeRel.valuation K).toMonoidWithZeroHom

/-- The normalized non-archimedean absolute value on a local field `K`. -/
noncomputable def absVal (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x : K) : ℝ :=
  match valInt K x with
  | 0 => 0
  | WithZero.coe n => (Nat.card 𝓀[K] : ℝ) ^ (Multiplicative.toAdd n)

open Classical in
/-- The quadratic character of `Fˣ` associated to a quadratic extension `E/F` by local class
field theory: `1` on norms `N_{E/F}(Eˣ)` and `-1` otherwise. -/
noncomputable def quadChar (F E : Type) [Field F] [Field E] [Algebra F E] (x : Fˣ) : ℂ :=
  if ∃ y : Eˣ, Algebra.norm F (y : E) = (x : F) then 1 else -1

/-- The split 2-dimensional hermitian form on `E^2` with respect to `σ : E ≃ₐ[F] E`. -/
def hermForm {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (x y : Fin 2 → E) : E :=
  x 0 * σ (y 1) + x 1 * σ (y 0)

/-- The isometry unitary group `U(W_2)` of the split 2-dimensional hermitian space `W_2 = E^2`. -/
def U2 {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) : Subgroup (GL (Fin 2) E) where
  carrier := { g | ∀ x y : Fin 2 → E,
    hermForm σ (g.1.mulVec x) (g.1.mulVec y) = hermForm σ x y }
  one_mem' := by
    intro x y
    simp [hermForm]
  mul_mem' := by
    intro a b ha hb x y
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (ha (b.1.mulVec x) (b.1.mulVec y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    have h := ha (a⁻¹.1.mulVec x) (a⁻¹.1.mulVec y)
    have hmul : a.1 * a⁻¹.1 = 1 := Units.mul_inv a
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
      Matrix.one_mulVec] at h
    exact h.symm

/-- The upper-triangular Borel subgroup `B` of `U(W_2)` stabilizing the isotropic line `E e_0`. -/
def Borel {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) : Subgroup (U2 σ) where
  carrier := { g | g.1.1 1 0 = 0 }
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) E) 1 0 = 0
    simp
  mul_mem' := by
    intro a b ha hb
    change (a.1.1 * b.1.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    simp
  inv_mem' := by
    intro a ha
    have hmul : a⁻¹.1.1 * a.1.1 = 1 := by
      have h : (a⁻¹ * a).1.1 = (1 : Matrix (Fin 2) (Fin 2) E) := by simp
      exact h
    have h10 : (a⁻¹.1.1 * a.1.1) 1 0 = 0 := by
      rw [hmul]
      simp
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, mul_zero, add_zero] at h10
    have hdet : a.1.1.det ≠ 0 := by
      have h := Matrix.isUnit_det_of_invertible a.1.1
      exact h.ne_zero
    rw [Matrix.det_fin_two, ha, mul_zero, sub_zero] at hdet
    have ha00 : a.1.1 0 0 ≠ 0 := left_ne_zero_of_mul hdet
    exact (mul_eq_zero.mp h10).resolve_right ha00

/-- The diagonal torus projection `B →* Eˣ` taking an upper-triangular element to its `(0, 0)`
entry. -/
noncomputable def borelTopLeft {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) : Borel σ →* Eˣ where
  toFun b := Units.mk0 (b.1.1.1 0 0) (by
    have hdet : b.1.1.1.det ≠ 0 := (Matrix.isUnit_det_of_invertible b.1.1.1).ne_zero
    rw [Matrix.det_fin_two, b.2, mul_zero, sub_zero] at hdet
    exact left_ne_zero_of_mul hdet)
  map_one' := by
    ext
    change (1 : Matrix (Fin 2) (Fin 2) E) 0 0 = 1
    simp
  map_mul' := by
    intro a b
    ext
    change (a.1.1.1 * b.1.1.1) 0 0 = a.1.1.1 0 0 * b.1.1.1 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, b.2, mul_zero, add_zero]

/-- The diagonal torus element `diag(a, σ(a)⁻¹)` in `U(W_2)` for a quadratic involution `σ`. -/
noncomputable def torusElem {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hdeg : Module.finrank F E = 2) (a : Eˣ) : U2 σ := by
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hσ2 : ∀ x : E, σ (σ x) = x := by
    have hfin : Finite (E →ₐ[F] E) := inferInstance
    have hfinAut : Finite (E ≃ₐ[F] E) :=
      Finite.of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
    have hcard : Nat.card (E ≃ₐ[F] E) ≤ 2 := by
      have h1 : Nat.card (E ≃ₐ[F] E) ≤ Nat.card (E →ₐ[F] E) :=
        Nat.card_le_card_of_injective AlgEquiv.toAlgHom AlgEquiv.coe_toAlgHom_injective
      have h2 : Nat.card (E →ₐ[F] E) ≤ Module.finrank F E := by
        simpa [Nat.card_eq_fintype_card] using card_algHom_le_finrank F E E
      omega
    have hpow : σ ^ 2 = 1 := by
      have hdvd : orderOf σ ∣ Nat.card (E ≃ₐ[F] E) := orderOf_dvd_natCard σ
      have hpos : 0 < orderOf σ := orderOf_pos σ
      have hle : orderOf σ ≤ 2 := (Nat.le_of_dvd Nat.card_pos hdvd).trans hcard
      interval_cases h : orderOf σ
      · have h1 : σ = 1 := orderOf_eq_one_iff.mp h
        simp [h1]
      · exact h ▸ pow_orderOf_eq_one σ
    intro x
    have hx := congrArg (fun f : E ≃ₐ[F] E => f x) hpow
    simpa [pow_two] using hx
  refine ⟨⟨Matrix.of ![![(a : E), 0], ![0, (σ (a : E))⁻¹]],
    Matrix.of ![![((a⁻¹ : Eˣ) : E), 0], ![0, σ (a : E)]], ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro x y
    simp only [hermForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
    rw [map_mul, map_mul, map_inv₀, hσ2]
    have ha : (a : E) ≠ 0 := a.ne_zero
    have hσa : σ (a : E) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha
    field_simp [ha, hσa]

/-- The unipotent element `![![1, b], ![0, 1]]` in `U(W_2)` for `b + σ(b) = 0`. -/
def unipElem {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (b : E) (hb : b + σ b = 0) : U2 σ :=
  ⟨⟨Matrix.of ![![1, b], ![0, 1]], Matrix.of ![![1, -b], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    by
      intro x y
      simp only [hermForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, zero_add]
      rw [map_add, map_mul]
      have h : (x 0 + b * x 1) * σ (y 1) + x 1 * (σ (y 0) + σ b * σ (y 1)) =
          x 0 * σ (y 1) + x 1 * σ (y 0) + (b + σ b) * (x 1 * σ (y 1)) := by ring
      rw [h, hb, zero_mul, add_zero]⟩

/-- The Weyl element `![![0, 1], ![1, 0]]` in `U(W_2)`. -/
def weylElem {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) : U2 σ :=
  ⟨⟨Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![1, 0]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    by
      intro x y
      simp only [hermForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul,
        zero_add, add_zero]
      exact add_comm _ _⟩

/-- The hyperspecial maximal compact subgroup `K = U(W_2) ∩ GL_2(𝒪[E])`. -/
def K_U2 {F E : Type} [Field F] [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃ₐ[F] E) : Subgroup (U2 σ) where
  carrier := { g | (∀ i j, g.1.1 i j ∈ 𝒪[E]) ∧ (∀ i j, g⁻¹.1.1 i j ∈ 𝒪[E]) }
  one_mem' := by
    constructor <;> intro i j <;>
    · change (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ 𝒪[E]
      fin_cases i <;> fin_cases j <;> simp
  mul_mem' := by
    intro a b ha hb
    constructor
    · intro i j
      change (a.1.1 * b.1.1) i j ∈ 𝒪[E]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact add_mem (mul_mem (ha.1 i 0) (hb.1 0 j)) (mul_mem (ha.1 i 1) (hb.1 1 j))
    · intro i j
      have h : (a * b)⁻¹.1.1 = b⁻¹.1.1 * a⁻¹.1.1 := by simp [mul_inv_rev]
      rw [h, Matrix.mul_apply, Fin.sum_univ_two]
      exact add_mem (mul_mem (hb.2 i 0) (ha.2 0 j)) (mul_mem (hb.2 i 1) (ha.2 1 j))
  inv_mem' := by
    intro a ha
    exact ⟨ha.2, by intro i j; simpa using ha.1 i j⟩

/-- The compact open ring of integers `𝒪[E]` as a `PositiveCompacts E`. -/
noncomputable def compactInt (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : TopologicalSpace.PositiveCompacts E where
  carrier := (𝒪[E] : Set E)
  isCompact' := IsNonarchimedeanLocalField.isCompact_closedBall E 1
  interior_nonempty' := by
    let _ := IsTopologicalAddGroup.rightUniformSpace E
    have _ := isUniformAddGroup_of_addCommGroup (G := E)
    have hopen : IsOpen (𝒪[E] : Set E) := Valued.isOpen_integer E
    rw [hopen.interior_eq]
    exact ⟨0, zero_mem 𝒪[E]⟩

/-- The normalized additive Haar integral on `E` assigning measure `1` to `𝒪[E]`. -/
noncomputable def haarIntegral (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (f : E → ℂ) : ℂ :=
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  ∫ z : E, f z ∂(MeasureTheory.Measure.addHaarMeasure (compactInt E))

/-- The Schwartz space `S(E)` of locally constant compactly supported `ℂ`-valued functions on `E`. -/
def Schwartz (E : Type) [TopologicalSpace E] : Submodule ℂ (E → ℂ) where
  carrier := { f | IsLocallyConstant f ∧ HasCompactSupport f }
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := fun c _ hf => ⟨IsLocallyConstant.comp hf.1 (c • ·), hf.2.smul_left⟩

/-- Underlying space of the smooth normalized parabolically induced representation
`Ind_B^{U(W_2)}(γ)`. -/
def ParabolicIndSpace {F E : Type} [Field F] [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃ₐ[F] E) (γ : Eˣ →* ℂ) : Submodule ℂ (U2 σ → ℂ) where
  carrier := { Φ |
    (∀ (b : Borel σ) (g : U2 σ),
      Φ (b.1 * g) =
        γ (borelTopLeft σ b) *
          ((Real.sqrt (absVal E (borelTopLeft σ b : E)) : ℝ) : ℂ) * Φ g) ∧
    (∃ U : Subgroup (U2 σ), IsOpen (U : Set (U2 σ)) ∧ ∀ g : U2 σ, ∀ u ∈ U, Φ (g * u) = Φ g) }
  zero_mem' := ⟨fun _ _ => by simp, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩⟩
  add_mem' := by
    intro Φ₁ Φ₂ h₁ h₂
    refine ⟨fun b g => ?_, ?_⟩
    · simp [Pi.add_apply, h₁.1 b g, h₂.1 b g, mul_add]
    · rcases h₁.2 with ⟨U₁, hU₁, hinv₁⟩
      rcases h₂.2 with ⟨U₂, hU₂, hinv₂⟩
      exact ⟨U₁ ⊓ U₂, hU₁.inter hU₂, fun g u hu => by
        simp [Pi.add_apply, hinv₁ g u hu.1, hinv₂ g u hu.2]⟩
  smul_mem' := by
    intro c Φ hΦ
    refine ⟨fun b g => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hΦ.1 b g]
      ring
    · rcases hΦ.2 with ⟨U, hU, hinv⟩
      exact ⟨U, hU, fun g u hu => by simp [Pi.smul_apply, hinv g u hu]⟩

/-- The smooth normalized parabolically induced representation `Ind_B^{U(W_2)}(γ)`, acting by
right translation. -/
noncomputable def parabolicInd {F E : Type} [Field F] [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃ₐ[F] E) (γ : Eˣ →* ℂ) :
    Representation ℂ (U2 σ) (ParabolicIndSpace σ γ) where
  toFun h :=
    { toFun := fun Φ => ⟨fun g => Φ.1 (g * h),
        ⟨fun b g => by simpa [mul_assoc] using Φ.2.1 b (g * h), by
          rcases Φ.2.2 with ⟨U, hU, hinv⟩
          let V : Subgroup (U2 σ) := U.comap (MulAut.conj h⁻¹).toMonoidHom
          have hV : IsOpen (V : Set (U2 σ)) := by
            have hcont : Continuous (fun x : U2 σ => h⁻¹ * x * h) :=
              (continuous_const.mul continuous_id).mul continuous_const
            exact hU.preimage hcont
          refine ⟨V, hV, fun g u hu => ?_⟩
          have hu' : h⁻¹ * u * h ∈ U := hu
          have hmul : g * u * h = (g * h) * (h⁻¹ * u * h) := by group
          dsimp only
          rw [hmul, hinv (g * h) (h⁻¹ * u * h) hu']⟩⟩
      map_add' := fun Φ₁ Φ₂ => by ext g; rfl
      map_smul' := fun c Φ => by ext g; rfl }
  map_one' := by
    ext Φ g
    simp
  map_mul' := by
    intro h₁ h₂
    ext Φ g
    simp [mul_assoc]

/-- The defining Schrodinger-model characterization of the Weil representation `Ω_{2,γ}` of
`U(W_2)` on `S(E)` associated to `γ`, `ψ`, and `δ`. -/
def IsWeilRep {F E : Type} [Field F] [Field E] [Algebra F E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (σ : E ≃ₐ[F] E) (hdeg : Module.finrank F E = 2)
    (ψ : AddChar F ℂ) (δ : E) (γ : Eˣ →* ℂ)
    (Ω : Representation ℂ (U2 σ) (Schwartz E)) : Prop :=
  (∀ (a : Eˣ) (f : Schwartz E) (y : E),
    (Ω (torusElem σ hdeg a) f).1 y =
      γ a * ((Real.sqrt (absVal E (a : E)) : ℝ) : ℂ) * f.1 (σ a * y)) ∧
  (∀ (b : E) (hb : b + σ b = 0) (f : Schwartz E) (y : E),
    (Ω (unipElem σ b hb) f).1 y =
      ψ ((2 : F)⁻¹ * Algebra.trace F E (δ * b * (y * σ y))) * f.1 y) ∧
  (∀ (f : Schwartz E) (y : E),
    (Ω (weylElem σ) f).1 y =
      haarIntegral E (fun z => f.1 z * ψ (-Algebra.trace F E (δ * y * σ z))))

/-- The quotient representation on a subquotient `U / L` of `ρ`. -/
noncomputable def subquotientRep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (L U : Subrepresentation ρ) (_ : L ≤ U) :
    Representation ℂ G (U.toSubmodule ⧸ L.toSubmodule.comap U.toSubmodule.subtype) :=
  U.toRepresentation.quotient (L.toSubmodule.comap U.toSubmodule.subtype) (fun g x hx => by
    simpa [Subrepresentation.toRepresentation] using L.apply_mem_toSubmodule g hx)

/-- `U / L` is an irreducible unramified (`K`-spherical) constituent of `ρ`. -/
def IsUnramifiedConstituent {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (K : Subgroup G) (ρ : Representation ℂ G V)
    (L U : Subrepresentation ρ) (hLU : L ≤ U) : Prop :=
  Representation.IsIrreducible (subquotientRep L U hLU) ∧
  ∃ v : U.toSubmodule ⧸ L.toSubmodule.comap U.toSubmodule.subtype,
    v ≠ 0 ∧ ∀ k : K, subquotientRep L U hLU k.1 v = v

theorem main :
    ∀ (F E : Type)
      [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [Algebra F E]
      (hdeg : Module.finrank F E = 2)
      (_ : ∀ x : F, valInt E (algebraMap F E x) = valInt F x)
      (σ : E ≃ₐ[F] E) (_ : σ ≠ AlgEquiv.refl)
      (ψ : AddChar F ℂ)
      (_ : ∀ x : F, x ∈ 𝒪[F] → ψ x = 1)
      (_ : ∃ x : F, valInt F x = WithZero.coe (Multiplicative.ofAdd (1 : ℤ)) ∧ ψ x ≠ 1)
      (δ : E) (_ : δ + σ δ = 0) (_ : valInt E δ = 1)
      (γ : Eˣ →* ℂ)
      (_ : ∀ a : Eˣ, ‖γ a‖ = 1)
      (_ : ∀ a : Eˣ, valInt E (a : E) = 1 → γ a = 1)
      (_ : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = quadChar F E x),
      (∃ Ω : Representation ℂ (U2 σ) (Schwartz E), IsWeilRep σ hdeg ψ δ γ Ω) ∧
      ∀ (Ω : Representation ℂ (U2 σ) (Schwartz E)), IsWeilRep σ hdeg ψ δ γ Ω →
        (∃ (W : Subrepresentation Ω),
          IsUnramifiedConstituent (K_U2 σ) Ω ⊥ W bot_le ∧
          ∀ f : Schwartz E, (∀ k : K_U2 σ, Ω k.1 f = f) → f ∈ W) ∧
        (∃ (L U : Subrepresentation (parabolicInd σ γ)) (hLU : L ≤ U),
          IsUnramifiedConstituent (K_U2 σ) (parabolicInd σ γ) L U hLU) ∧
        (∀ (L₁ U₁ : Subrepresentation Ω) (h₁ : L₁ ≤ U₁)
           (L₂ U₂ : Subrepresentation (parabolicInd σ γ)) (h₂ : L₂ ≤ U₂),
          IsUnramifiedConstituent (K_U2 σ) Ω L₁ U₁ h₁ →
          IsUnramifiedConstituent (K_U2 σ) (parabolicInd σ γ) L₂ U₂ h₂ →
          Nonempty ((subquotientRep L₁ U₁ h₁).Equiv (subquotientRep L₂ U₂ h₂))) := by
  sorry

end OMA.S_mo_406506
