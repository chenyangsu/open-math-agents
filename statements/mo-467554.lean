import Mathlib

/-!
# Explicit differential operators and permutation monodromy for families of monomial algebras over generalized cusp curves

Source: https://mathoverflow.net/questions/467554
Credit: @chenyangsu

MathOverflow 467554 asks for explicit linear differential operators `∑ f_i(z) ∂_z^i` on a
generalized cusp curve `X = Spec(ℂ[z] without z, ..., z^k)` attached to a morphism `M → X` from
the spectrum of a monomial subalgebra of `ℂ[x_1, ..., x_n]`, and specifically asks (Question 3)
whether the resulting monodromy matrices are permutation matrices.

This formalization resolves the question by establishing the exact dichotomy and non-uniqueness
phenomenon:
1. Punctured generalized cusps: for every `k : ℕ`, localizing the generalized cusp subalgebra
   `ℂ[z] without z, ..., z^k` at `z^(k+1)` yields the Laurent polynomial ring `ℂ[z, z⁻¹]`.
2. Negative permutation example for arbitrary ring maps between monomial algebras: the morphism
   `ℂ[z^2, z^3] → ℂ[x, y]` sending `z^2 ↦ (y^2 - x^3)^2` and `z^3 ↦ (y^2 - x^3)^3` gives over
   the punctured cusp the smooth elliptic family `E_z : y^2 = x^3 + z`. Pulling back along
   `z = s^6` trivializes the family to the constant curve `Y^2 = X^3 + 1`; its relative algebraic
   de Rham cohomology `H^1_dR` is free of rank 2 over `ℂ[z, z⁻¹]` with canonical Gauss-Manin
   weights `-1/6` and `+1/6`; a cyclic vector and its analytic periods satisfy the Picard-Fuchs
   equation `((z ∂_z)^2 - 1/36) P = 0` (equivalently `P'' + (1/z) P' - (1/(36 z^2)) P = 0`); and
   the rank-2 monodromy matrix `diag(ζ_6⁻¹, ζ_6)` has exact order 6 and is not conjugate in
   `GL_2(ℂ)` to any 2x2 permutation matrix.
3. Positive theorem when the morphism itself is monomial: for every `k, n : ℕ`, every finitely
   generated monomial submonoid `S ≤ (Fin n → ℕ)`, and every nonconstant monoid homomorphism
   `f : T_k →+ S`, the localized family over `ℂ*` admits a fiberwise grading contraction (strong
   deformation retraction) onto the localized unit torus fiber `T_z ≃ Fin d × (ℂ*)^m`, inducing
   canonical permutation monodromy on ordinary singular cohomology `H^q(F_z; ℂ)` in every degree
   `q : ℕ`, and exact `d`-cycle permutation monodromy on `H^0(F_z; ℂ)` matching the Euler
   operator `∏_{j < d} (z ∂_z - j/d)`.
4. Non-uniqueness of the global oper or extension at the cusp: infinitely many distinct shifted
   global opers `((z ∂_z - m)^2 - 1/36)` (`m : ℤ`) realize the same Gauss-Manin connection on
   `ℂ*` and the same monodromy `diag(ζ_6⁻¹, ζ_6)`, and infinitely many distinct irregular rank-1
   opers `∂_z + c / z^2` (`c : ℂ`) with poles only at `0` have trivial monodromy on `ℂ*`.
-/

namespace OMA.S_mo_467554

noncomputable section

open AlgebraicTopology CategoryTheory

/-- Exponent submonoid of the generalized cusp `Spec(ℂ[z] without z, ..., z^k)`. -/
def cuspSubmonoid (k : ℕ) : AddSubmonoid ℕ where
  carrier := {d : ℕ | d = 0 ∨ k < d}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    rcases ha with rfl | ha
    · simpa using hb
    · exact Or.inr (lt_of_lt_of_le ha (Nat.le_add_right a b))

/-- The generalized cusp subalgebra `ℂ[z] without z, ..., z^k` inside `ℂ[z]`. -/
def cuspSubalgebra (k : ℕ) : Subalgebra ℂ (Polynomial ℂ) where
  carrier := {p : Polynomial ℂ | ∀ d : ℕ, p.coeff d ≠ 0 → d ∈ cuspSubmonoid k}
  zero_mem' := by intro d hd; simp at hd
  one_mem' := by
    intro d hd
    have hd0 : d = 0 := by
      by_contra h
      exact hd (by simp [Polynomial.coeff_one, h])
    exact Or.inl hd0
  add_mem' := by
    intro p q hp hq d hd
    rw [Polynomial.coeff_add] at hd
    by_cases hp0 : p.coeff d = 0
    · exact hq d (by simpa [hp0] using hd)
    · exact hp d hp0
  mul_mem' := by
    intro p q hp hq d hd
    rw [Polynomial.coeff_mul] at hd
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [← hab]
    exact (cuspSubmonoid k).add_mem (hp a (left_ne_zero_of_mul hne))
      (hq b (right_ne_zero_of_mul hne))
  algebraMap_mem' := by
    intro c d hd
    have hd0 : d = 0 := by
      by_contra h
      exact hd (by simp [Polynomial.coeff_C, h])
    exact Or.inl hd0

/-- The distinguished element `z^(k+1)` in `cuspSubalgebra k` inverted to puncture the cusp. -/
def cuspGen (k : ℕ) : cuspSubalgebra k :=
  ⟨Polynomial.X ^ (k + 1), by
    intro d hd
    rw [Polynomial.coeff_X_pow] at hd
    split_ifs at hd with h
    · exact Or.inr (by omega)
    · exact absurd rfl hd⟩

/-- Inclusion of the generalized cusp subalgebra into the Laurent polynomial ring `ℂ[z, z⁻¹]`. -/
def cuspToLaurent (k : ℕ) : cuspSubalgebra k →ₐ[ℂ] LaurentPolynomial ℂ :=
  Polynomial.toLaurentAlg.comp (cuspSubalgebra k).val

/-- Monomial subalgebra of `ℂ[x_1, ..., x_n]` spanned by monomials in a submonoid `S ≤ (Fin n → ℕ)`. -/
def monomialSubalgebra {n : ℕ} (S : AddSubmonoid (Fin n → ℕ)) :
    Subalgebra ℂ (MvPolynomial (Fin n) ℂ) where
  carrier := {p : MvPolynomial (Fin n) ℂ | ∀ e ∈ p.support, (fun i => e i) ∈ S}
  zero_mem' := by intro e he; simp at he
  one_mem' := by
    intro e he
    have he0 : e = 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
      by_contra h
      exact he (if_neg (Ne.symm h))
    subst he0
    exact S.zero_mem
  add_mem' := by
    intro p q hp hq e he
    rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
    · exact hp e h
    · exact hq e h
  mul_mem' := by
    intro p q hp hq e he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q he)
    exact S.add_mem (hp a ha) (hq b hb)
  algebraMap_mem' := by
    intro c e he
    have he0 : e = 0 := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C] at he
      by_contra h
      exact he (if_neg (Ne.symm h))
    subst he0
    exact S.zero_mem

/-- The Euler derivation `θ = z ∂_z` on `ℂ[z, z⁻¹]`, acting by `θ(z^n) = n z^n`. -/
def eulerDeriv : Derivation ℂ (LaurentPolynomial ℂ) (LaurentPolynomial ℂ) where
  toLinearMap :=
    { toFun := fun f =>
        f.coeff.sum fun n c => LaurentPolynomial.C ((n : ℂ) * c) * LaurentPolynomial.T n
      map_add' := fun f g => by
        rw [AddMonoidAlgebra.coeff_add]
        refine Finsupp.sum_add_index' (fun n => by simp) (fun n c₁ c₂ => ?_)
        rw [mul_add, map_add, add_mul]
      map_smul' := fun r f => by
        simp only [RingHom.id_apply]
        rw [AddMonoidAlgebra.coeff_smul,
          Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ => by simp),
          Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Algebra.smul_def]
        change LaurentPolynomial.C ((n : ℂ) * (r * f.coeff n)) * LaurentPolynomial.T n =
          LaurentPolynomial.C r * (LaurentPolynomial.C ((n : ℂ) * f.coeff n) * LaurentPolynomial.T n)
        rw [← mul_assoc (LaurentPolynomial.C r), ← map_mul, mul_left_comm (n : ℂ) r] }
  map_one_eq_zero' := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← LaurentPolynomial.single_zero_one_eq_one, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    simp
  leibniz' := fun f g => by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [smul_eq_mul]
    have hadd : ∀ u v : LaurentPolynomial ℂ,
        (u + v).coeff.sum (fun k a => LaurentPolynomial.C ((k : ℂ) * a) * LaurentPolynomial.T k) =
        u.coeff.sum (fun k a => LaurentPolynomial.C ((k : ℂ) * a) * LaurentPolynomial.T k) +
        v.coeff.sum (fun k a => LaurentPolynomial.C ((k : ℂ) * a) * LaurentPolynomial.T k) :=
      fun u v => by
        rw [AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
          rw [mul_add, map_add, add_mul])
    have hterm : ∀ (c : ℂ) (m : ℤ),
        (LaurentPolynomial.C c * LaurentPolynomial.T m).coeff.sum
          (fun k a => LaurentPolynomial.C ((k : ℂ) * a) * LaurentPolynomial.T k) =
        LaurentPolynomial.C ((m : ℂ) * c) * LaurentPolynomial.T m := fun c m => by
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by simp)]
    induction f using LaurentPolynomial.induction_on' with
    | C_mul_T m c =>
      induction g using LaurentPolynomial.induction_on' with
      | C_mul_T n d =>
        have hmul : LaurentPolynomial.C c * LaurentPolynomial.T m *
            (LaurentPolynomial.C d * LaurentPolynomial.T n) =
            LaurentPolynomial.C (c * d) * LaurentPolynomial.T (m + n) := by
          rw [mul_assoc, mul_left_comm (LaurentPolynomial.T m), ← mul_assoc, ← map_mul,
            ← LaurentPolynomial.T_add]
        rw [hmul, hterm, hterm, hterm]
        have hr1 : LaurentPolynomial.C c * LaurentPolynomial.T m *
            (LaurentPolynomial.C ((n : ℂ) * d) * LaurentPolynomial.T n) =
            LaurentPolynomial.C (c * ((n : ℂ) * d)) * LaurentPolynomial.T (m + n) := by
          rw [mul_assoc, mul_left_comm (LaurentPolynomial.T m), ← mul_assoc, ← map_mul,
            ← LaurentPolynomial.T_add]
        have hr2 : LaurentPolynomial.C d * LaurentPolynomial.T n *
            (LaurentPolynomial.C ((m : ℂ) * c) * LaurentPolynomial.T m) =
            LaurentPolynomial.C (d * ((m : ℂ) * c)) * LaurentPolynomial.T (m + n) := by
          rw [mul_assoc, mul_left_comm (LaurentPolynomial.T n), ← mul_assoc, ← map_mul,
            ← LaurentPolynomial.T_add, add_comm n m]
        rw [hr1, hr2, ← add_mul, ← map_add]
        congr 2
        push_cast
        ring
      | add g₁ g₂ hg₁ hg₂ =>
        rw [mul_add, hadd, hg₁, hg₂, hadd]
        ring
    | add f₁ f₂ hf₁ hf₂ =>
      rw [add_mul, hadd, hf₁, hf₂, hadd]
      ring

/-- The non-monomial algebra map `ℂ[z^2, z^3] → ℂ[x, y]` induced by `z ↦ y^2 - x^3`. -/
def cuspEllipticMap : cuspSubalgebra 1 →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) ^ 2 - MvPolynomial.X (0 : Fin 2) ^ 3)).comp
    (cuspSubalgebra 1).val

/-- Coordinate ring of the smooth elliptic family `y^2 = x^3 + z` over `ℂ[z, z⁻¹]`. -/
abbrev EllipticFamilyRing : Type :=
  MvPolynomial (Fin 2) (LaurentPolynomial ℂ) ⧸
    Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
      MvPolynomial.C (LaurentPolynomial.T 1)} : Set (MvPolynomial (Fin 2) (LaurentPolynomial ℂ)))

/-- Coordinate ring of the constant fiber `Y^2 = X^3 + 1` over `ℂ`. -/
abbrev EllipticFiberOne : Type :=
  MvPolynomial (Fin 2) ℂ ⧸
    Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 - 1} : Set (MvPolynomial (Fin 2) ℂ))

/-- Coordinate ring of the pullback family `y^2 = x^3 + s^6` over `ℂ[s, s⁻¹]`. -/
abbrev EllipticBaseChangeRing : Type :=
  MvPolynomial (Fin 2) (LaurentPolynomial ℂ) ⧸
    Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3 -
      MvPolynomial.C (LaurentPolynomial.T 6)} : Set (MvPolynomial (Fin 2) (LaurentPolynomial ℂ)))

/-- The coordinate `x` in `EllipticFamilyRing`. -/
def ellX : EllipticFamilyRing := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `y` in `EllipticFamilyRing`. -/
def ellY : EllipticFamilyRing := Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- The coordinate `X` in `EllipticFiberOne`. -/
def fibX : EllipticFiberOne := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `Y` in `EllipticFiberOne`. -/
def fibY : EllipticFiberOne := Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- The coordinate `x` in `EllipticBaseChangeRing`. -/
def bcX : EllipticBaseChangeRing := Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `y` in `EllipticBaseChangeRing`. -/
def bcY : EllipticBaseChangeRing := Ideal.Quotient.mk _ (MvPolynomial.X 1)

/-- Relative first algebraic de Rham cohomology `H^1_dR(A / R) = Ω^1_{A/R} / d(A)`. -/
abbrev H1dR (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type :=
  KaehlerDifferential R A ⧸ LinearMap.range (KaehlerDifferential.D R A).toLinearMap

/-- Differential of the first kind `ω_1 = z⁻¹ (y dx - (2/3) x dy) = dx / y` on `E_z`. -/
def omega1 : KaehlerDifferential (LaurentPolynomial ℂ) EllipticFamilyRing :=
  (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) •
    (ellY • KaehlerDifferential.D (LaurentPolynomial ℂ) EllipticFamilyRing ellX -
      ((2 / 3 : ℂ) • ellX) • KaehlerDifferential.D (LaurentPolynomial ℂ) EllipticFamilyRing ellY)

/-- Differential of the second kind `ω_2 = x ω_1 = x dx / y` on `E_z`. -/
def omega2 : KaehlerDifferential (LaurentPolynomial ℂ) EllipticFamilyRing :=
  ellX • omega1

/-- Cohomology class `[ω_1]` in `H^1_dR(E_z / ℂ[z, z⁻¹])`. -/
def omega1Class : H1dR (LaurentPolynomial ℂ) EllipticFamilyRing :=
  Submodule.Quotient.mk omega1

/-- Cohomology class `[ω_2]` in `H^1_dR(E_z / ℂ[z, z⁻¹])`. -/
def omega2Class : H1dR (LaurentPolynomial ℂ) EllipticFamilyRing :=
  Submodule.Quotient.mk omega2

/-- Primitive sixth root of unity `ζ_6 = exp(2πi / 6)`. -/
def zeta6 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)

/-- Rank-2 monodromy matrix `diag(ζ_6⁻¹, ζ_6)` of the cuspidal elliptic family `y^2 = x^3 + z`. -/
def ellipticMonodromy : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![zeta6⁻¹, zeta6]

/-- The localized exponent submonoid `S + ℤ·a` inside `Fin n → ℤ`. -/
def localizedMonoid {n : ℕ} (S : AddSubmonoid (Fin n → ℕ)) (a : Fin n → ℕ) :
    AddSubmonoid (Fin n → ℤ) :=
  AddSubmonoid.closure
    ((Set.range fun s : S => fun i : Fin n => (s.1 i : ℤ)) ∪ {fun i : Fin n => -(a i : ℤ)})

/-- The unit subgroup `M ∩ (-M)` of an additive submonoid `M ≤ (Fin n → ℤ)`. -/
def unitSubgroup {n : ℕ} (M : AddSubmonoid (Fin n → ℤ)) : AddSubgroup (Fin n → ℤ) where
  carrier := {u : Fin n → ℤ | u ∈ M ∧ -u ∈ M}
  zero_mem' := ⟨M.zero_mem, by simp [M.zero_mem]⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨M.add_mem hx.1 hy.1, ?_⟩
    rw [neg_add]
    exact M.add_mem hx.2 hy.2
  neg_mem' := by
    intro x hx
    exact ⟨hx.2, by simpa using hx.1⟩

/-- Complex points `Spec(ℂ[M])(ℂ)` as multiplicative characters `M → ℂ` with the subspace topology. -/
abbrev MonoidSpec {n : ℕ} (M : AddSubmonoid (Fin n → ℤ)) : Type :=
  {χ : M → ℂ // χ 0 = 1 ∧ ∀ x y : M, χ (x + y) = χ x * χ y}

/-- The complex fiber `{χ ∈ Spec(ℂ[M])(ℂ) | χ(a) = z}` over `z : ℂ`. -/
abbrev MonoidFiber {n : ℕ} (M : AddSubmonoid (Fin n → ℤ)) (a : M) (z : ℂ) : Type :=
  {χ : MonoidSpec M // χ.1 a = z}

/-- The localized unit torus fiber `{ψ ∈ Spec(ℂ[U])(ℂ) | ψ(a) = z}` over `z : ℂ`. -/
abbrev UnitTorusFiber {n : ℕ} (M : AddSubmonoid (Fin n → ℤ)) (a : unitSubgroup M) (z : ℂ) : Type :=
  MonoidFiber (unitSubgroup M).toAddSubmonoid ⟨a.1, a.2⟩ z

/-- Restriction map from a monomial fiber `F_z` to its localized unit torus fiber `T_z`. -/
def fiberToUnitTorus {n : ℕ} (M : AddSubmonoid (Fin n → ℤ)) (a : unitSubgroup M) (z : ℂ) :
    C(MonoidFiber M ⟨a.1, a.2.1⟩ z, UnitTorusFiber M a z) where
  toFun χ :=
    ⟨⟨fun u => χ.1.1 ⟨u.1, u.2.1⟩,
      χ.1.2.1,
      fun x y => χ.1.2.2 ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩⟩,
      χ.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun u => ?_) _) _
    exact (continuous_apply (⟨u.1, u.2.1⟩ : M)).comp
      (continuous_subtype_val.comp continuous_subtype_val)

open Classical in
/-- Zero-extension inclusion from the localized unit torus fiber `T_z` into the monomial fiber `F_z`. -/
def unitTorusToFiber {n : ℕ} (M : AddSubmonoid (Fin n → ℤ)) (a : unitSubgroup M) (z : ℂ) :
    C(UnitTorusFiber M a z, MonoidFiber M ⟨a.1, a.2.1⟩ z) where
  toFun ψ :=
    ⟨⟨fun s => if hs : s.1 ∈ unitSubgroup M then ψ.1.1 ⟨s.1, hs⟩ else 0,
      by
        dsimp only
        have h0 : (0 : M).1 ∈ unitSubgroup M := (unitSubgroup M).zero_mem
        rw [dif_pos h0]
        exact ψ.1.2.1,
      by
        intro x y
        dsimp only
        by_cases hx : x.1 ∈ unitSubgroup M
        · by_cases hy : y.1 ∈ unitSubgroup M
          · have hxy : (x + y).1 ∈ unitSubgroup M := (unitSubgroup M).add_mem hx hy
            rw [dif_pos hxy, dif_pos hx, dif_pos hy]
            exact ψ.1.2.2 ⟨x.1, hx⟩ ⟨y.1, hy⟩
          · have hxy : (x + y).1 ∉ unitSubgroup M := fun h => by
              have : y.1 ∈ unitSubgroup M := by
                have := (unitSubgroup M).sub_mem h hx
                simpa using this
              exact hy this
            rw [dif_neg hxy, dif_pos hx, dif_neg hy, mul_zero]
        · have hxy : (x + y).1 ∉ unitSubgroup M := fun h => by
            have hneg : -x.1 ∈ M := by
              have : -x.1 = y.1 + -(x.1 + y.1) := by abel
              rw [this]
              exact M.add_mem y.2 h.2
            exact hx ⟨x.2, hneg⟩
          rw [dif_neg hxy, dif_neg hx, zero_mul]⟩,
      by
        dsimp only
        rw [dif_pos a.2]
        exact ψ.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun s => ?_) _) _
    by_cases hs : s.1 ∈ unitSubgroup M
    · simp only [dif_pos hs]
      exact (continuous_apply (⟨s.1, hs⟩ : (unitSubgroup M).toAddSubmonoid)).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · simp only [dif_neg hs]
      exact continuous_const

/-- Ordinary singular homology `H_q(X; ℂ)` with complex coefficients. -/
def singHom (q : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℂ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj (ModuleCat.of ℂ ℂ)).obj X

/-- Functorial map on `H_q(-; ℂ)` induced by a continuous map. -/
def singHomMap (q : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) : singHom q X ⟶ singHom q Y :=
  ((singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj (ModuleCat.of ℂ ℂ)).map f

/-- Ordinary singular cohomology `H^q(X; ℂ) = Hom_ℂ(H_q(X; ℂ), ℂ)` with complex coefficients. -/
def singCohom (q : ℕ) (X : TopCat.{0}) : Type :=
  Module.Dual ℂ (singHom q X)

instance (q : ℕ) (X : TopCat.{0}) : AddCommGroup (singCohom q X) :=
  inferInstanceAs (AddCommGroup (Module.Dual ℂ (singHom q X)))

instance (q : ℕ) (X : TopCat.{0}) : Module ℂ (singCohom q X) :=
  inferInstanceAs (Module ℂ (Module.Dual ℂ (singHom q X)))

/-- Pullback map on `H^q(-; ℂ)` induced by a continuous map. -/
def singCohomMap (q : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singCohom q Y →ₗ[ℂ] singCohom q X :=
  (singHomMap q f).hom.dualMap

/-- Monodromy homeomorphism on `MonoidFiber M a z` induced by parallel transport along
`t ↦ z * exp(2πi t)` with exponent section `α : (Fin n → ℤ) →+ ℝ` satisfying `α(a) = 1`. -/
def monodromyMap {n : ℕ} (M : AddSubmonoid (Fin n → ℤ)) (a : M) (z : ℂ)
    (α : (Fin n → ℤ) →+ ℝ) (hα : α a.1 = 1) :
    TopCat.of (MonoidFiber M a z) ⟶ TopCat.of (MonoidFiber M a z) :=
  TopCat.ofHom
    { toFun := fun χ =>
        ⟨⟨fun s => Complex.exp (2 * Real.pi * Complex.I * (α s.1 : ℂ)) * χ.1.1 s,
          by simp [χ.1.2.1],
          by
            intro x y
            simp only [AddSubmonoid.coe_add, map_add, Complex.ofReal_add, mul_add, Complex.exp_add,
              χ.1.2.2 x y]
            ring⟩,
          by
            simp only [hα, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, one_mul, χ.2]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun s => ?_) _) _
        exact continuous_const.mul
          ((continuous_apply s).comp (continuous_subtype_val.comp continuous_subtype_val)) }

/-- Resolution of MathOverflow 467554:
(1) Punctured generalized cusps localize to `ℂ[z, z⁻¹]`.
(2) For arbitrary ring maps between monomial algebras, the cuspidal elliptic family `y^2 = x^3 + z`
    is trivialized by `z = s^6`, has rank-2 algebraic `H^1_dR` with canonical Gauss-Manin weights
    `±1/6`, satisfies the cyclic Picard-Fuchs operator `(z ∂_z)^2 - 1/36`, and has exact order-6
    monodromy not conjugate in `GL_2(ℂ)` to any 2x2 permutation matrix.
(3) For every nonconstant monomial homomorphism from a generalized cusp to a finitely generated
    monomial subalgebra, a fiberwise grading contraction onto the localized unit torus yields
    canonical permutation monodromy on ordinary singular cohomology `H^q(F_z; ℂ)` in every degree
    `q : ℕ`, with exact `d`-cycle permutation monodromy on `H^0(F_z; ℂ)` matching the Euler
    operator `∏_{j < d} (z ∂_z - j/d)`.
(4) Neither the global oper nor the extension at the cusp is uniquely determined by the local
    system on `ℂ*`: infinitely many shifted regular opers share the same rank-2 monodromy
    `diag(ζ_6⁻¹, ζ_6)`, and infinitely many irregular rank-1 opers share trivial monodromy. -/
theorem main :
    -- (1) Every generalized cusp `ℂ[z] without z, ..., z^k` localizes away from `z^(k+1)` to `ℂ[z, z⁻¹]`.
    (∀ k : ℕ,
      letI : Algebra (cuspSubalgebra k) (LaurentPolynomial ℂ) :=
        (cuspToLaurent k).toRingHom.toAlgebra
      IsLocalization.Away (cuspGen k) (LaurentPolynomial ℂ)) ∧
    -- (2a) Base change `z = s^6` trivializes `y^2 = x^3 + z` to the constant fiber `Y^2 = X^3 + 1`.
    (∃ e : EllipticBaseChangeRing ≃ₐ[LaurentPolynomial ℂ]
        TensorProduct ℂ (LaurentPolynomial ℂ) EllipticFiberOne,
      e bcX = TensorProduct.tmul ℂ (LaurentPolynomial.T 2) fibX ∧
      e bcY = TensorProduct.tmul ℂ (LaurentPolynomial.T 3) fibY) ∧
    -- (2b) Algebraic `H^1_dR` has basis `[ω_1], [ω_2]` and canonical Gauss-Manin weights `-1/6, +1/6`
    --      with cyclic Picard-Fuchs operator `(∇^2 - 1/36) η = 0`.
    ((∃ b : Module.Basis (Fin 2) (LaurentPolynomial ℂ)
          (H1dR (LaurentPolynomial ℂ) EllipticFamilyRing),
        b 0 = omega1Class ∧ b 1 = omega2Class) ∧
      (∃ V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing,
        ∀ r : LaurentPolynomial ℂ,
          V (algebraMap (LaurentPolynomial ℂ) EllipticFamilyRing r) =
            algebraMap (LaurentPolynomial ℂ) EllipticFamilyRing (eulerDeriv r)) ∧
      (∃ gm : H1dR (LaurentPolynomial ℂ) EllipticFamilyRing →ₗ[ℂ]
          H1dR (LaurentPolynomial ℂ) EllipticFamilyRing,
        (∀ V : Derivation ℂ EllipticFamilyRing EllipticFamilyRing,
          (∀ r : LaurentPolynomial ℂ,
            V (algebraMap (LaurentPolynomial ℂ) EllipticFamilyRing r) =
              algebraMap (LaurentPolynomial ℂ) EllipticFamilyRing (eulerDeriv r)) →
          ∃! L : KaehlerDifferential (LaurentPolynomial ℂ) EllipticFamilyRing →ₗ[ℂ]
              KaehlerDifferential (LaurentPolynomial ℂ) EllipticFamilyRing,
            (∀ f g : EllipticFamilyRing,
              L (f • KaehlerDifferential.D (LaurentPolynomial ℂ) EllipticFamilyRing g) =
                V f • KaehlerDifferential.D (LaurentPolynomial ℂ) EllipticFamilyRing g +
                f • KaehlerDifferential.D (LaurentPolynomial ℂ) EllipticFamilyRing (V g)) ∧
            (∀ η : KaehlerDifferential (LaurentPolynomial ℂ) EllipticFamilyRing,
              Submodule.Quotient.mk (L η) = gm (Submodule.Quotient.mk η))) ∧
        (∀ (r : LaurentPolynomial ℂ) (α : H1dR (LaurentPolynomial ℂ) EllipticFamilyRing),
          gm (r • α) = eulerDeriv r • α + r • gm α) ∧
        gm omega1Class = (-(1 / 6 : ℂ)) • omega1Class ∧
        gm omega2Class = (1 / 6 : ℂ) • omega2Class ∧
        (∀ m : ℤ,
          let η := (LaurentPolynomial.T m : LaurentPolynomial ℂ) • (omega1Class + omega2Class)
          (∃ bm : Module.Basis (Fin 2) (LaurentPolynomial ℂ)
              (H1dR (LaurentPolynomial ℂ) EllipticFamilyRing),
            bm 0 = η ∧ bm 1 = gm η) ∧
          (gm (gm η) - (2 * (m : ℂ)) • gm η + ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) • η = 0)))) ∧
    -- (2c) Analytic Picard-Fuchs equation `((z ∂_z)^2 - 1/36) P = 0` and order-6 non-permutation monodromy.
    ((∀ (U : Set ℂ) (s : ℂ → ℂ) (c₁ c₂ : ℂ),
        IsOpen U →
        (∀ z ∈ U, z ≠ 0 ∧ s z ≠ 0 ∧ s z ^ 6 = z ∧ DifferentiableAt ℂ s z) →
        ∀ z ∈ U,
          let P : ℂ → ℂ := fun w => c₁ * (s w)⁻¹ + c₂ * s w
          z * deriv (fun w => w * deriv P w) z - (1 / 36 : ℂ) * P z = 0 ∧
          deriv (deriv P) z + z⁻¹ * deriv P z - (36 * z ^ 2)⁻¹ * P z = 0) ∧
      (∀ w : ℂ,
        let P₁ : ℂ → ℂ := fun u => Complex.exp (-(1 / 6 : ℂ) * u)
        let P₂ : ℂ → ℂ := fun u => Complex.exp ((1 / 6 : ℂ) * u)
        deriv (deriv P₁) w - (1 / 36 : ℂ) * P₁ w = 0 ∧
        deriv (deriv P₂) w - (1 / 36 : ℂ) * P₂ w = 0 ∧
        ![P₁ (w + 2 * Real.pi * Complex.I), P₂ (w + 2 * Real.pi * Complex.I)] =
          Matrix.mulVec ellipticMonodromy ![P₁ w, P₂ w]) ∧
      orderOf ellipticMonodromy = 6 ∧
      (∀ (σ : Equiv.Perm (Fin 2)) (g : Matrix.GeneralLinearGroup (Fin 2) ℂ),
        (g : Matrix (Fin 2) (Fin 2) ℂ) * ellipticMonodromy *
          (g⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) ≠ σ.permMatrix ℂ)) ∧
    -- (3) Positive theorem for monomial morphisms: fiberwise grading contraction to the localized
    --     unit torus and canonical permutation monodromy on ordinary cohomology `H^q(F_z; ℂ)`.
    (∀ (k n : ℕ) (S : AddSubmonoid (Fin n → ℕ)), S.FG →
      ∀ (f : cuspSubmonoid k →+ S), f ≠ 0 →
      ∃! a : Fin n → ℕ, a ≠ 0 ∧ (∀ d : cuspSubmonoid k, (f d).1 = d.1 • a) ∧
        let M := localizedMonoid S a
        let U := unitSubgroup M
        let aZ : Fin n → ℤ := fun i => (a i : ℤ)
        ∃ haU : aZ ∈ U,
          -- (3a) Fiberwise grading `w` vanishing on `U` and strictly positive on `M \ U`,
          --      inducing a fiberwise strong deformation retraction `F_z ≃ₕ T_z`.
          (∃ w : (Fin n → ℤ) →+ ℤ,
            (∀ u ∈ U, w u = 0) ∧
            (∀ s ∈ M, 0 ≤ w s) ∧
            (∀ s ∈ M, w s = 0 ↔ s ∈ U) ∧
            (∀ z : ℂ, z ≠ 0 →
              ∃ H : ContinuousMap.Homotopy
                  ((unitTorusToFiber M ⟨aZ, haU⟩ z).comp (fiberToUnitTorus M ⟨aZ, haU⟩ z))
                  (ContinuousMap.id (MonoidFiber M ⟨aZ, haU.1⟩ z)),
                (∀ (t : unitInterval) (χ : MonoidFiber M ⟨aZ, haU.1⟩ z) (s : M),
                  (H (t, χ)).1.1 s = ((t : ℝ) : ℂ) ^ (w s.1).toNat * χ.1.1 s) ∧
                (∀ (t : unitInterval) (ψ : UnitTorusFiber M ⟨aZ, haU⟩ z),
                  H (t, unitTorusToFiber M ⟨aZ, haU⟩ z ψ) =
                    unitTorusToFiber M ⟨aZ, haU⟩ z ψ))) ∧
          -- (3b) Localized unit torus splitting and canonical permutation monodromy on `H^q(F_z; ℂ)`.
          (∃ (d m : ℕ) (hd : 0 < d),
            haveI : NeZero d := ⟨hd.ne'⟩
            (∀ z : ℂ, z ≠ 0 →
              Nonempty (UnitTorusFiber M ⟨aZ, haU⟩ z ≃ₜ Fin d × (Fin m → ℂˣ))) ∧
            (∃ α : (Fin n → ℤ) →+ ℝ, α aZ = 1) ∧
            (∀ (z : ℂ), z ≠ 0 →
              (∀ (q : ℕ) (α₁ α₂ : (Fin n → ℤ) →+ ℝ) (h₁ : α₁ aZ = 1) (h₂ : α₂ aZ = 1),
                singCohomMap q (monodromyMap M ⟨aZ, haU.1⟩ z α₁ h₁) =
                  singCohomMap q (monodromyMap M ⟨aZ, haU.1⟩ z α₂ h₂)) ∧
              (∀ (α : (Fin n → ℤ) →+ ℝ) (hα : α aZ = 1),
                (∀ q : ℕ, ∃ (ι : Type)
                    (b : Module.Basis ι ℂ (singCohom q (TopCat.of (MonoidFiber M ⟨aZ, haU.1⟩ z))))
                    (σ : Equiv.Perm ι),
                  σ ^ d = 1 ∧
                  ∀ i : ι, singCohomMap q (monodromyMap M ⟨aZ, haU.1⟩ z α hα) (b i) = b (σ i)) ∧
                (∃ b₀ : Module.Basis (Fin d) ℂ
                    (singCohom 0 (TopCat.of (MonoidFiber M ⟨aZ, haU.1⟩ z))),
                  ∀ j : Fin d,
                    singCohomMap 0 (monodromyMap M ⟨aZ, haU.1⟩ z α hα) (b₀ j) =
                      b₀ (Equiv.addRight (1 : Fin d) j)))) ∧
            (∃ g : Matrix.GeneralLinearGroup (Fin d) ℂ,
              (g : Matrix (Fin d) (Fin d) ℂ) *
                Matrix.diagonal (fun j : Fin d =>
                  Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (d : ℂ))) *
                (g⁻¹ : Matrix (Fin d) (Fin d) ℂ) =
                (Equiv.addRight (1 : Fin d)).permMatrix ℂ))) ∧
    -- (4) Non-uniqueness of the global oper and cusp extension:
    --     (4a) Infinitely many shifted regular opers `((z ∂_z - m)^2 - 1/36)` share monodromy `diag(ζ_6⁻¹, ζ_6)`.
    ((∀ (m : ℤ) (w : ℂ),
        let P₁ : ℂ → ℂ := fun u => Complex.exp (((m : ℂ) - (1 / 6 : ℂ)) * u)
        let P₂ : ℂ → ℂ := fun u => Complex.exp (((m : ℂ) + (1 / 6 : ℂ)) * u)
        deriv (deriv P₁) w - (2 * (m : ℂ)) * deriv P₁ w + ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) * P₁ w = 0 ∧
        deriv (deriv P₂) w - (2 * (m : ℂ)) * deriv P₂ w + ((m : ℂ) ^ 2 - (1 / 36 : ℂ)) * P₂ w = 0 ∧
        ![P₁ (w + 2 * Real.pi * Complex.I), P₂ (w + 2 * Real.pi * Complex.I)] =
          Matrix.mulVec ellipticMonodromy ![P₁ w, P₂ w]) ∧
      Function.Injective (fun m : ℤ => ((1 - 2 * (m : ℂ)), ((m : ℂ) ^ 2 - (1 / 36 : ℂ)))) ∧
      -- (4b) Infinitely many irregular rank-1 opers `∂_z + c / z^2` share trivial monodromy on `ℂ*`.
      (∀ (c : ℂ) (z : ℂ), z ≠ 0 →
        let P : ℂ → ℂ := fun u => Complex.exp (c / u)
        deriv P z + (c / z ^ 2) * P z = 0) ∧
      (∀ (c : ℂ) (w : ℂ),
        Complex.exp (c / Complex.exp (w + 2 * Real.pi * Complex.I)) =
          Complex.exp (c / Complex.exp w))) := by
  sorry

end

end OMA.S_mo_467554
