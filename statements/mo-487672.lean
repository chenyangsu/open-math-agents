import Mathlib

/-!
# Computing determinants of endomorphisms of Drinfeld Modules

Source: https://mathoverflow.net/questions/487672
Credit: @chenyangsu

Let `ℓ, r` be prime numbers, `Fq` a finite field of cardinality `q`, and `k` a finite field
extension of `Fq` of cardinality `q^(r * ℓ)`. Let `k' = {x ∈ k | x^(q^ℓ) = x}` be the subfield
of cardinality `q^ℓ`, and let `α ∈ k'` generate `k'` over `Fq` (since `ℓ` is prime, this holds
whenever `α ∈ k' \ Fq`, in particular for every `α ∈ k'` not lying in any proper subfield of `k'`).

Let `φ : Fq[T] → k{τ}` be the rank-`r` Drinfeld module sending `T ↦ α + τ^r =: φ_T`, where
`k{τ}` is the skew polynomial ring with commutation relation `τ * c = c^q * τ`.
The endomorphism ring `End(φ)` is the centralizer `{u ∈ k{τ} | u * φ_T = φ_T * u}`.
Each skew polynomial `u = ∑ c_i τ^i` acts as a linearized polynomial `x ↦ ∑ c_i x^(q^i)` on
an algebraic closure of `k`, defining for every monic irreducible `p ∈ Fq[T]` different from
the characteristic `m_α = minpoly Fq α` the `p`-adic Tate module
  `T_p(φ) = lim_← φ[p^n] ≅ Fq[T]_p^r`
over the `p`-adic completion `Fq[T]_p = AdicCompletion (Ideal.span {p}) (Polynomial Fq)`.

MathOverflow 487672 asks for an explicit method to compute the determinant of any endomorphism
`u ∈ End(φ)` acting on `T_p(φ)`, and specifically asks for an explicit formula for
  `u = λ + φ_T * μ * τ^ℓ + φ_{T^2 + 1} * τ^(2 * ℓ)`
for general `λ, μ ∈ F_{q^r}`, generalizing the author's example `u = λ + τ^ℓ` whose
characteristic polynomial is `m_λ(X) - m_α(T)`.

We formalize the complete resolution for all primes `ℓ, r`:
1. For every monic irreducible `p ≠ m_α`, `T_p(φ)` is a free `Fq[T]_p`-module of rank `r`.
2. When `ℓ ≠ r`:
   - `φ(m_α) = τ^(r * ℓ)` and `End(φ) = ⨁_{j=0}^{r-1} k_r[φ_T] · τ^(j * ℓ)` uniquely.
   - The `r × r` cyclic matrix `cyclicMatOfCoeffs α ℓ r a` over `k_r[T]` has characteristic
     polynomial in `(Fq[T])[X]` and determinant in `Fq[T]`, which coincide with the
     characteristic polynomial and determinant of `u` in every rank-`r` `Fq[T]`-linear
     representation over any integral domain `R` with `m_α ≠ 0` in `R`, and in particular
     with `LinearMap.det` on `T_p(φ)` for every prime `p ≠ m_α`.
   - For `u = λ + τ^ℓ` (`λ ∈ k_r`), `det(u) = N_{k_r/Fq}(λ) - (-1)^r * m_α(T)`, and if
     `λ ∉ Fq`, `charpoly(u) = m_λ(X) - m_α(T)`.
   - For `u = λ + φ_T * μ * τ^ℓ + φ_{T^2 + 1} * τ^(2 * ℓ)` (`λ, μ ∈ k_r`), explicit closed
     formulas hold for `r = 2`, `r = 3`, and general `r ≥ 3` via the 3-band cyclic matrix.
3. When `ℓ = r`:
   - `End(φ) = k_r[φ_T]` is commutative, and for every `u = a(φ_T)` (`a ∈ k_r[T]`),
     `det(u | T_p(φ)) = ∏_{i=0}^{r-1} Frob_q^i(a) ∈ Fq[T]`, with explicit specialization to
     `u = λ + φ_T * μ * τ^r + φ_{T^2 + 1} * τ^(2 * r)` via `τ^r = φ_T - α`.
-/

namespace OMA.S_mo_487672

/-- The `n`-th iterate of the `q`-Frobenius `Fq`-algebra endomorphism `x ↦ x ^ (|Fq| ^ n)` on
an `Fq`-algebra `R`. -/
def frobPow (Fq R : Type) [Field Fq] [Fintype Fq] [CommRing R] [Algebra Fq R] :
    ℕ → (R →ₐ[Fq] R)
  | 0 => AlgHom.id Fq R
  | n + 1 => (FiniteField.frobeniusAlgHom Fq R).comp (frobPow Fq R n)

/-- The skew (Ore) polynomial ring `k{τ}` over a field extension `k` of a finite field `Fq`,
with underlying additive group `ℕ →₀ k` and multiplication determined by
`τ * c = c ^ |Fq| * τ`. -/
structure SkewPoly (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] where
  toFinsupp : ℕ →₀ k

namespace SkewPoly

/-- Constant skew polynomial `c ∈ k{τ}`. -/
noncomputable def C (Fq : Type) {k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (a : k) : SkewPoly Fq k :=
  ⟨Finsupp.single 0 a⟩

/-- The Frobenius indeterminate `τ ∈ k{τ}`. -/
noncomputable def tau (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    SkewPoly Fq k :=
  ⟨Finsupp.single 1 1⟩

instance instZero {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    Zero (SkewPoly Fq k) :=
  ⟨⟨0⟩⟩

noncomputable instance instOne {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    One (SkewPoly Fq k) :=
  ⟨⟨Finsupp.single 0 1⟩⟩

noncomputable instance instAdd {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    Add (SkewPoly Fq k) :=
  ⟨fun f g => ⟨f.toFinsupp + g.toFinsupp⟩⟩

noncomputable instance instNeg {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    Neg (SkewPoly Fq k) :=
  ⟨fun f => ⟨-f.toFinsupp⟩⟩

noncomputable instance instSub {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    Sub (SkewPoly Fq k) :=
  ⟨fun f g => ⟨f.toFinsupp - g.toFinsupp⟩⟩

noncomputable instance instMul {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    Mul (SkewPoly Fq k) :=
  ⟨fun f g =>
    ⟨f.toFinsupp.sum fun i a =>
      g.toFinsupp.sum fun j b =>
        Finsupp.single (i + j) (a * frobPow Fq k i b)⟩⟩

noncomputable instance instRing {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    Ring (SkewPoly Fq k) := by
  have hcomp : ∀ (m n : ℕ) (x : k),
      frobPow Fq k m (frobPow Fq k n x) = frobPow Fq k (m + n) x := by
    intro m n x
    induction m with
    | zero => simp [frobPow]
    | succ m ih =>
      simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply] at ih ⊢
      rw [ih, Nat.succ_add]
      rfl
  have hsum_single : ∀ (f : ℕ →₀ k),
      (f.sum fun i a => Finsupp.single i a) = f := fun f => Finsupp.sum_single f
  have hmul_sum_left : ∀ (f : ℕ →₀ k) (g : ℕ → k → ℕ →₀ k) (h : ℕ → k → ℕ →₀ k),
      (∀ i, h i 0 = 0) → (∀ i a b, h i (a + b) = h i a + h i b) →
      (f.sum g).sum h = f.sum fun i a => (g i a).sum h := by
    intro f g h h0 hadd
    exact Finsupp.sum_sum_index h0 hadd
  refine
    { add := (· + ·)
      add_assoc := fun f g h => congrArg SkewPoly.mk (add_assoc f.toFinsupp g.toFinsupp h.toFinsupp)
      zero := 0
      zero_add := fun f => congrArg SkewPoly.mk (zero_add f.toFinsupp)
      add_zero := fun f => congrArg SkewPoly.mk (add_zero f.toFinsupp)
      neg := Neg.neg
      sub := (· - ·)
      sub_eq_add_neg := fun f g =>
        congrArg SkewPoly.mk (sub_eq_add_neg f.toFinsupp g.toFinsupp)
      neg_add_cancel := fun f => congrArg SkewPoly.mk (neg_add_cancel f.toFinsupp)
      add_comm := fun f g => congrArg SkewPoly.mk (add_comm f.toFinsupp g.toFinsupp)
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul := (· * ·)
      one := 1
      left_distrib := fun f g h => by
        apply congrArg SkewPoly.mk
        change (f.toFinsupp.sum fun i a =>
            (g.toFinsupp + h.toFinsupp).sum fun j b =>
              Finsupp.single (i + j) (a * frobPow Fq k i b)) =
          (f.toFinsupp.sum fun i a =>
            g.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b)) +
          (f.toFinsupp.sum fun i a =>
            h.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b))
        rw [← Finsupp.sum_add]
        refine Finsupp.sum_congr fun i _ => ?_
        exact Finsupp.sum_add_index' (fun _ => by simp)
          (fun j b₁ b₂ => by simp [map_add, mul_add, Finsupp.single_add])
      right_distrib := fun f g h => by
        apply congrArg SkewPoly.mk
        change ((f.toFinsupp + g.toFinsupp).sum fun i a =>
            h.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b)) =
          (f.toFinsupp.sum fun i a =>
            h.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b)) +
          (g.toFinsupp.sum fun i a =>
            h.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b))
        exact Finsupp.sum_add_index' (fun _ => by simp)
          (fun i a₁ a₂ => by
            rw [← Finsupp.sum_add]
            refine Finsupp.sum_congr fun j _ => ?_
            simp [add_mul, Finsupp.single_add])
      zero_mul := fun f => by
        apply congrArg SkewPoly.mk
        change ((0 : ℕ →₀ k).sum fun i a =>
            f.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b)) = 0
        exact Finsupp.sum_zero_index
      mul_zero := fun f => by
        apply congrArg SkewPoly.mk
        change (f.toFinsupp.sum fun i a =>
            (0 : ℕ →₀ k).sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b)) = 0
        simp
      one_mul := fun f => by
        apply congrArg SkewPoly.mk
        change ((Finsupp.single 0 (1 : k)).sum fun i a =>
            f.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b)) = f.toFinsupp
        rw [Finsupp.sum_single_index (by simp)]
        simp [frobPow]
      mul_one := fun f => by
        apply congrArg SkewPoly.mk
        change (f.toFinsupp.sum fun i a =>
            (Finsupp.single 0 (1 : k)).sum fun j b =>
              Finsupp.single (i + j) (a * frobPow Fq k i b)) = f.toFinsupp
        have h1 : ∀ i (a : k),
            ((Finsupp.single 0 (1 : k)).sum fun j b =>
              Finsupp.single (i + j) (a * frobPow Fq k i b)) = Finsupp.single i a := by
          intro i a
          rw [Finsupp.sum_single_index (by simp)]
          simp
        simp_rw [h1]
        exact hsum_single f.toFinsupp
      mul_assoc := fun f g h => by
        apply congrArg SkewPoly.mk
        change ((f.toFinsupp.sum fun i a =>
            g.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b)).sum
              fun m d => h.toFinsupp.sum fun l c => Finsupp.single (m + l) (d * frobPow Fq k m c)) =
          (f.toFinsupp.sum fun i a =>
            (g.toFinsupp.sum fun j b =>
              h.toFinsupp.sum fun l c => Finsupp.single (j + l) (b * frobPow Fq k j c)).sum
                fun m d => Finsupp.single (i + m) (a * frobPow Fq k i d))
        rw [hmul_sum_left f.toFinsupp _ _ (fun _ => by simp)
          (fun m d₁ d₂ => by
            rw [← Finsupp.sum_add]
            refine Finsupp.sum_congr fun l _ => ?_
            simp [add_mul, Finsupp.single_add])]
        refine Finsupp.sum_congr fun i _ => ?_
        rw [hmul_sum_left g.toFinsupp _ _ (fun _ => by simp)
          (fun m d₁ d₂ => by
            rw [← Finsupp.sum_add]
            refine Finsupp.sum_congr fun l _ => ?_
            simp [add_mul, Finsupp.single_add])]
        rw [hmul_sum_left g.toFinsupp _ _ (fun _ => by simp)
          (fun m d₁ d₂ => by simp [map_add, mul_add, Finsupp.single_add])]
        refine Finsupp.sum_congr fun j _ => ?_
        rw [Finsupp.sum_single_index (by simp)]
        rw [hmul_sum_left h.toFinsupp _ _ (fun _ => by simp)
          (fun m d₁ d₂ => by simp [map_add, mul_add, Finsupp.single_add])]
        refine Finsupp.sum_congr fun l _ => ?_
        rw [Finsupp.sum_single_index (by simp)]
        rw [add_assoc, map_mul, hcomp i j, mul_assoc] }

/-- Inclusion of `Fq` into the center of `k{τ}` as constant skew polynomials. -/
noncomputable def ofFqHom (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k] :
    Fq →+* SkewPoly Fq k where
  toFun c := C Fq (algebraMap Fq k c)
  map_one' := by
    apply congrArg SkewPoly.mk
    change Finsupp.single 0 (algebraMap Fq k 1) = Finsupp.single 0 (1 : k)
    rw [map_one]
  map_mul' x y := by
    apply congrArg SkewPoly.mk
    change Finsupp.single 0 (algebraMap Fq k (x * y)) =
      ((Finsupp.single 0 (algebraMap Fq k x)).sum fun i a =>
        (Finsupp.single 0 (algebraMap Fq k y)).sum fun j b =>
          Finsupp.single (i + j) (a * frobPow Fq k i b))
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [frobPow]
  map_zero' := by
    apply congrArg SkewPoly.mk
    change Finsupp.single 0 (algebraMap Fq k 0) = 0
    simp
  map_add' x y := by
    apply congrArg SkewPoly.mk
    change Finsupp.single 0 (algebraMap Fq k (x + y)) =
      Finsupp.single 0 (algebraMap Fq k x) + Finsupp.single 0 (algebraMap Fq k y)
    rw [map_add, Finsupp.single_add]

noncomputable instance instAlgebraFq {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] : Algebra Fq (SkewPoly Fq k) where
  algebraMap := ofFqHom Fq k
  smul c f := ofFqHom Fq k c * f
  smul_def' _ _ := rfl
  commutes' c f := by
    apply congrArg SkewPoly.mk
    change ((Finsupp.single 0 (algebraMap Fq k c)).sum fun i a =>
        f.toFinsupp.sum fun j b => Finsupp.single (i + j) (a * frobPow Fq k i b)) =
      (f.toFinsupp.sum fun i a =>
        (Finsupp.single 0 (algebraMap Fq k c)).sum fun j b =>
          Finsupp.single (i + j) (a * frobPow Fq k i b))
    rw [Finsupp.sum_single_index (by simp)]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    simp [frobPow, AlgHom.commutes, mul_comm]

end SkewPoly

/-- The defining skew polynomial `φ_T = α + τ^r ∈ k{τ}` of the Drinfeld module `φ`. -/
noncomputable def phiT {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) : SkewPoly Fq k :=
  SkewPoly.C Fq α + (SkewPoly.tau Fq k) ^ r

/-- The Drinfeld module `φ : Fq[T] →ₐ[Fq] k{τ}` sending `T ↦ α + τ^r`. -/
noncomputable def drinfeldPhi {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) : Polynomial Fq →ₐ[Fq] SkewPoly Fq k :=
  Polynomial.aeval (phiT (Fq := Fq) α r)

/-- The endomorphism ring `End(φ) = {u ∈ k{τ} | u * φ_T = φ_T * u}` as an `Fq`-subalgebra
of `k{τ}`. -/
noncomputable def EndPhi (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) : Subalgebra Fq (SkewPoly Fq k) :=
  Subalgebra.centralizer Fq {phiT (Fq := Fq) α r}

/-- The Drinfeld module `φ` corestricted to a ring homomorphism `Fq[T] →+* End(φ)`. -/
noncomputable def drinfeldPhiEnd {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] (α : k) (r : ℕ) : Polynomial Fq →+* EndPhi Fq k α r where
  toFun a := ⟨drinfeldPhi (Fq := Fq) α r a, by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      dsimp only [drinfeldPhi]
      rw [Polynomial.aeval_C, Polynomial.aeval_X]
      have hc : phiT (Fq := Fq) α r * algebraMap Fq (SkewPoly Fq k) c =
          algebraMap Fq (SkewPoly Fq k) c * phiT (Fq := Fq) α r := (Algebra.commutes c _).symm
      rw [← mul_assoc, hc, mul_assoc, ← pow_succ', pow_succ, mul_assoc]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

noncomputable instance instAlgebraPolyEndPhi {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] {α : k} {r : ℕ} :
    Algebra (Polynomial Fq) (EndPhi Fq k α r) where
  algebraMap := drinfeldPhiEnd (Fq := Fq) α r
  smul a u := drinfeldPhiEnd (Fq := Fq) α r a * u
  smul_def' _ _ := rfl
  commutes' a u := Subtype.ext <| by
    have hu : u.1 * phiT (Fq := Fq) α r = phiT (Fq := Fq) α r * u.1 :=
      (u.2 (phiT (Fq := Fq) α r) (Set.mem_singleton _)).symm
    change drinfeldPhi (Fq := Fq) α r a * u.1 = u.1 * drinfeldPhi (Fq := Fq) α r a
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, add_mul, mul_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      dsimp only [drinfeldPhi]
      rw [Polynomial.aeval_C, Polynomial.aeval_X]
      have hc : algebraMap Fq (SkewPoly Fq k) c * u.1 = u.1 * algebraMap Fq (SkewPoly Fq k) c :=
        Algebra.commutes c u.1
      have hpow : phiT (Fq := Fq) α r ^ n * u.1 = u.1 * phiT (Fq := Fq) α r ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, mul_assoc, ← hu, ← mul_assoc, ih, mul_assoc]
      calc
        algebraMap Fq (SkewPoly Fq k) c * phiT (Fq := Fq) α r ^ n * u.1
            = algebraMap Fq (SkewPoly Fq k) c * (phiT (Fq := Fq) α r ^ n * u.1) := mul_assoc _ _ _
        _ = algebraMap Fq (SkewPoly Fq k) c * (u.1 * phiT (Fq := Fq) α r ^ n) := by rw [hpow]
        _ = algebraMap Fq (SkewPoly Fq k) c * u.1 * phiT (Fq := Fq) α r ^ n := (mul_assoc _ _ _).symm
        _ = u.1 * algebraMap Fq (SkewPoly Fq k) c * phiT (Fq := Fq) α r ^ n := by rw [hc]
        _ = u.1 * (algebraMap Fq (SkewPoly Fq k) c * phiT (Fq := Fq) α r ^ n) := mul_assoc _ _ _

/-- The fixed subfield `{x ∈ k | x ^ (|Fq| ^ n) = x}` of the `n`-th power of the `q`-Frobenius,
as an intermediate field between `Fq` and `k`. -/
def frobField (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (n : ℕ) : IntermediateField Fq k where
  carrier := {x : k | frobPow Fq k n x = x}
  mul_mem' := fun {a b} ha hb => by
    change frobPow Fq k n a = a at ha
    change frobPow Fq k n b = b at hb
    change frobPow Fq k n (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
  add_mem' := fun {a b} ha hb => by
    change frobPow Fq k n a = a at ha
    change frobPow Fq k n b = b at hb
    change frobPow Fq k n (a + b) = a + b
    rw [map_add, ha, hb]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
  algebraMap_mem' := fun c => by simp only [Set.mem_ofPred_eq, AlgHom.commutes]
  inv_mem' := fun {a} ha => by
    change frobPow Fq k n a = a at ha
    change frobPow Fq k n a⁻¹ = a⁻¹
    rw [map_inv₀, ha]

/-- The `q^m`-Frobenius ring endomorphism `x ↦ x ^ (|Fq| ^ m)` restricted to `frobField Fq k r`. -/
def frobPowHom {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (r m : ℕ) : frobField Fq k r →+* frobField Fq k r where
  toFun x := ⟨frobPow Fq k m x.1, by
    change frobPow Fq k r (frobPow Fq k m x.1) = frobPow Fq k m x.1
    have hcomm : ∀ (a b : ℕ) (y : k),
        frobPow Fq k a (frobPow Fq k b y) = frobPow Fq k b (frobPow Fq k a y) := by
      have hcomp : ∀ (a b : ℕ) (y : k),
          frobPow Fq k a (frobPow Fq k b y) = frobPow Fq k (a + b) y := by
        intro a b y
        induction a with
        | zero => simp [frobPow]
        | succ a ih =>
          simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply] at ih ⊢
          rw [ih, Nat.succ_add]
          rfl
      intro a b y
      rw [hcomp, hcomp, add_comm]
    rw [hcomm r m x.1, x.2]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- Evaluation of a polynomial `a ∈ k_r[T]` at `φ_T` inside `k{τ}`, sending `∑ c_d T^d` to
`∑ C(c_d) * φ_T^d`. -/
noncomputable def evalPhiT {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (a : Polynomial (frobField Fq k r)) : SkewPoly Fq k :=
  a.sum fun d c => SkewPoly.C Fq c.1 * (phiT (Fq := Fq) α r) ^ d

/-- The `r × r` cyclic matrix over `k_r[T]` associated with an `r`-tuple of polynomials
`a : Fin r → k_r[T]` representing `∑ j, a_j(φ_T) * τ^(j * ℓ)`:
entry `(i, j)` is `Frob_{q^ℓ}^i(a_{j - i})` when `i ≤ j`, and
`m_α(T) * Frob_{q^ℓ}^i(a_{r + j - i})` when `j < i`. -/
noncomputable def cyclicMatOfCoeffs {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (ℓ r : ℕ) (a : Fin r → Polynomial (frobField Fq k r)) :
    Matrix (Fin r) (Fin r) (Polynomial (frobField Fq k r)) :=
  fun i j =>
    let mAlpha : Polynomial (frobField Fq k r) :=
      (minpoly Fq α).map (algebraMap Fq (frobField Fq k r))
    let σi : Polynomial (frobField Fq k r) →+* Polynomial (frobField Fq k r) :=
      Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r (i.1 * ℓ))
    if h : i.1 ≤ j.1 then
      σi (a ⟨j.1 - i.1, by omega⟩)
    else
      mAlpha * σi (a ⟨r + j.1 - i.1, by omega⟩)

/-- Action of a skew polynomial `u = ∑ c_i τ^i ∈ k{τ}` as a linearized polynomial
`x ↦ ∑ c_i x ^ (|Fq| ^ i)` on the algebraic closure of `k`. -/
noncomputable def evalLin {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (u : SkewPoly Fq k) (x : AlgebraicClosure k) : AlgebraicClosure k :=
  u.toFinsupp.sum fun i c =>
    algebraMap k (AlgebraicClosure k) c * x ^ (Fintype.card Fq ^ i)

/-- The `p`-adic Tate module `T_p(φ) = lim_← φ[p^n]` of the Drinfeld module `φ`, consisting of
sequences `(x_n)_{n ≥ 0}` in `AlgebraicClosure k` with `x_0 = 0` and `φ_p(x_{n+1}) = x_n`. -/
structure TateModule (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq) where
  val : ℕ → AlgebraicClosure k
  val_zero : val 0 = 0
  val_succ : ∀ n : ℕ, evalLin (drinfeldPhi (Fq := Fq) α r p) (val (n + 1)) = val n

noncomputable instance instZeroTateModule {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] {α : k} {r : ℕ} {p : Polynomial Fq} :
    Zero (TateModule Fq k α r p) :=
  ⟨{ val := 0
     val_zero := rfl
     val_succ := fun _ => by
       unfold evalLin
       have h0 : ∀ i : ℕ, (0 : AlgebraicClosure k) ^ (Fintype.card Fq ^ i) = 0 := fun i =>
         zero_pow (pow_ne_zero i Fintype.card_pos.ne')
       simp [h0] }⟩

noncomputable instance instAddTateModule {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] {α : k} {r : ℕ} {p : Polynomial Fq} :
    Add (TateModule Fq k α r p) :=
  ⟨fun x y =>
    { val := x.val + y.val
      val_zero := by simp [x.val_zero, y.val_zero]
      val_succ := fun n => by
        let : Algebra Fq (AlgebraicClosure k) :=
          RingHom.toAlgebra ((algebraMap k (AlgebraicClosure k)).comp (algebraMap Fq k))
        have hfrob : ∀ (i : ℕ) (z : AlgebraicClosure k),
            frobPow Fq (AlgebraicClosure k) i z = z ^ (Fintype.card Fq ^ i) := by
          intro i z
          induction i with
          | zero => simp [frobPow]
          | succ i ih =>
            simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply, ih,
              ← pow_mul, ← pow_succ]
        have heval_add : ∀ (u : SkewPoly Fq k) (z w : AlgebraicClosure k),
            evalLin u (z + w) = evalLin u z + evalLin u w := by
          intro u z w
          unfold evalLin
          rw [← Finsupp.sum_add]
          refine Finsupp.sum_congr fun i _ => ?_
          rw [← hfrob, map_add, hfrob, hfrob, mul_add]
        simp only [Pi.add_apply, heval_add, x.val_succ, y.val_succ] }⟩

noncomputable instance instNegTateModule {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] {α : k} {r : ℕ} {p : Polynomial Fq} :
    Neg (TateModule Fq k α r p) :=
  ⟨fun x =>
    { val := -x.val
      val_zero := by simp [x.val_zero]
      val_succ := fun n => by
        let : Algebra Fq (AlgebraicClosure k) :=
          RingHom.toAlgebra ((algebraMap k (AlgebraicClosure k)).comp (algebraMap Fq k))
        have hfrob : ∀ (i : ℕ) (z : AlgebraicClosure k),
            frobPow Fq (AlgebraicClosure k) i z = z ^ (Fintype.card Fq ^ i) := by
          intro i z
          induction i with
          | zero => simp [frobPow]
          | succ i ih =>
            simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply, ih,
              ← pow_mul, ← pow_succ]
        have heval_zero : ∀ u : SkewPoly Fq k, evalLin u (0 : AlgebraicClosure k) = 0 := by
          intro u
          unfold evalLin
          have h0 : ∀ i : ℕ, (0 : AlgebraicClosure k) ^ (Fintype.card Fq ^ i) = 0 := fun i =>
            zero_pow (pow_ne_zero i Fintype.card_pos.ne')
          simp [h0]
        have heval_add : ∀ (u : SkewPoly Fq k) (z w : AlgebraicClosure k),
            evalLin u (z + w) = evalLin u z + evalLin u w := by
          intro u z w
          unfold evalLin
          rw [← Finsupp.sum_add]
          refine Finsupp.sum_congr fun i _ => ?_
          rw [← hfrob, map_add, hfrob, hfrob, mul_add]
        have heval_neg : ∀ (u : SkewPoly Fq k) (z : AlgebraicClosure k),
            evalLin u (-z) = -evalLin u z := by
          intro u z
          have h := heval_add u z (-z)
          rw [add_neg_cancel, heval_zero] at h
          exact eq_neg_of_add_eq_zero_right h.symm
        simp only [Pi.neg_apply, heval_neg, x.val_succ] }⟩

noncomputable instance instSubTateModule {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] {α : k} {r : ℕ} {p : Polynomial Fq} :
    Sub (TateModule Fq k α r p) :=
  ⟨fun x y => x + -y⟩

noncomputable instance instAddCommGroupTateModule {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] {α : k} {r : ℕ} {p : Polynomial Fq} :
    AddCommGroup (TateModule Fq k α r p) := by
  have hmk : ∀ (x y : TateModule Fq k α r p), x.val = y.val → x = y := by
    intro x y h
    cases x; cases y; cases h; rfl
  refine
    { zero := 0
      add := (· + ·)
      neg := Neg.neg
      sub := (· - ·)
      add_assoc := fun x y z => hmk _ _ (add_assoc x.val y.val z.val)
      zero_add := fun x => hmk _ _ (zero_add x.val)
      add_zero := fun x => hmk _ _ (add_zero x.val)
      sub_eq_add_neg := fun _ _ => rfl
      neg_add_cancel := fun x => hmk _ _ (neg_add_cancel x.val)
      add_comm := fun x y => hmk _ _ (add_comm x.val y.val)
      nsmul := nsmulRec
      zsmul := zsmulRec }

noncomputable instance instModuleAdicTateModule {Fq k : Type} [Field Fq] [Fintype Fq]
    [Field k] [Algebra Fq k] {α : k} {r : ℕ} {p : Polynomial Fq} :
    Module (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) (TateModule Fq k α r p) := by
  letI : Algebra Fq (AlgebraicClosure k) :=
    RingHom.toAlgebra ((algebraMap k (AlgebraicClosure k)).comp (algebraMap Fq k))
  have hfrob : ∀ (i : ℕ) (x : AlgebraicClosure k),
      frobPow Fq (AlgebraicClosure k) i x = x ^ (Fintype.card Fq ^ i) := by
    intro i x
    induction i with
    | zero => simp [frobPow]
    | succ i ih =>
      simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply, ih,
        ← pow_mul, ← pow_succ]
  have hfrob_k : ∀ (i : ℕ) (c : k),
      frobPow Fq k i c = c ^ (Fintype.card Fq ^ i) := by
    intro i c
    induction i with
    | zero => simp [frobPow]
    | succ i ih =>
      simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply, ih,
        ← pow_mul, ← pow_succ]
  have heval_zero_arg : ∀ u : SkewPoly Fq k, evalLin u (0 : AlgebraicClosure k) = 0 := by
    intro u
    unfold evalLin
    have h0 : ∀ i : ℕ, (0 : AlgebraicClosure k) ^ (Fintype.card Fq ^ i) = 0 := fun i =>
      zero_pow (pow_ne_zero i Fintype.card_pos.ne')
    simp [h0]
  have heval_add_arg : ∀ (u : SkewPoly Fq k) (x y : AlgebraicClosure k),
      evalLin u (x + y) = evalLin u x + evalLin u y := by
    intro u x y
    unfold evalLin
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [← hfrob, map_add, hfrob, hfrob, mul_add]
  have heval_zero_op : ∀ x : AlgebraicClosure k, evalLin (0 : SkewPoly Fq k) x = 0 := by
    intro x
    change (0 : ℕ →₀ k).sum _ = 0
    exact Finsupp.sum_zero_index
  have heval_one_op : ∀ x : AlgebraicClosure k, evalLin (1 : SkewPoly Fq k) x = x := by
    intro x
    change (Finsupp.single 0 (1 : k)).sum _ = x
    rw [Finsupp.sum_single_index (by simp)]
    simp
  have heval_add_op : ∀ (u v : SkewPoly Fq k) (x : AlgebraicClosure k),
      evalLin (u + v) x = evalLin u x + evalLin v x := by
    intro u v x
    change (u.toFinsupp + v.toFinsupp).sum _ = _
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])
  have heval_sub_op : ∀ (u v : SkewPoly Fq k) (x : AlgebraicClosure k),
      evalLin (u - v) x = evalLin u x - evalLin v x := by
    intro u v x
    have h := heval_add_op (u - v) v x
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  have heval_mul_op : ∀ (u v : SkewPoly Fq k) (x : AlgebraicClosure k),
      evalLin (u * v) x = evalLin u (evalLin v x) := by
    intro u v x
    have hfrob_sum : ∀ (i : ℕ) (f : ℕ →₀ k) (g : ℕ → k → AlgebraicClosure k),
        frobPow Fq (AlgebraicClosure k) i (f.sum g) =
          f.sum fun j b => frobPow Fq (AlgebraicClosure k) i (g j b) := by
      intro i f g
      unfold Finsupp.sum
      exact map_sum (frobPow Fq (AlgebraicClosure k) i) _ _
    change ((u.toFinsupp.sum fun i a =>
        v.toFinsupp.sum fun j b =>
          Finsupp.single (i + j) (a * frobPow Fq k i b)).sum fun m d =>
        algebraMap k (AlgebraicClosure k) d * x ^ (Fintype.card Fq ^ m)) =
      u.toFinsupp.sum fun i a =>
        algebraMap k (AlgebraicClosure k) a *
          (v.toFinsupp.sum fun j b =>
            algebraMap k (AlgebraicClosure k) b * x ^ (Fintype.card Fq ^ j)) ^
              (Fintype.card Fq ^ i)
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
    rw [← hfrob, hfrob_sum, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    rw [hfrob, map_mul, mul_pow, ← pow_mul, ← pow_add, hfrob_k, map_pow, mul_assoc, add_comm i j]
  have hpow_vanish : ∀ (x : TateModule Fq k α r p) (n : ℕ),
      evalLin (drinfeldPhi (Fq := Fq) α r (p ^ n)) (x.val n) = 0 := by
    intro x n
    induction n with
    | zero =>
      rw [pow_zero, map_one, heval_one_op, x.val_zero]
    | succ n ih =>
      rw [pow_succ, map_mul, heval_mul_op, x.val_succ, ih]
  have hwd : ∀ (x : TateModule Fq k α r p) (n : ℕ) (a b : Polynomial Fq),
      Ideal.Quotient.mk ((Ideal.span {p}) ^ n) a = Ideal.Quotient.mk ((Ideal.span {p}) ^ n) b →
      evalLin (drinfeldPhi (Fq := Fq) α r a) (x.val n) =
        evalLin (drinfeldPhi (Fq := Fq) α r b) (x.val n) := by
    intro x n a b hab
    rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hab
    rcases hab with ⟨g, hg⟩
    have hdiff : evalLin (drinfeldPhi (Fq := Fq) α r a) (x.val n) -
        evalLin (drinfeldPhi (Fq := Fq) α r b) (x.val n) = 0 := by
      rw [← heval_sub_op, ← map_sub, hg, mul_comm, map_mul, heval_mul_op, hpow_vanish,
        heval_zero_arg]
    exact sub_eq_zero.mp hdiff
  let smulFn : AdicCompletion (Ideal.span {p}) (Polynomial Fq) →
      TateModule Fq k α r p → TateModule Fq k α r p := fun c x =>
    { val := fun n =>
        evalLin (drinfeldPhi (Fq := Fq) α r
          (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c))) (x.val n)
      val_zero := by rw [x.val_zero, heval_zero_arg]
      val_succ := fun n => by
        rw [← heval_mul_op, ← map_mul, mul_comm p, map_mul, heval_mul_op, x.val_succ]
        refine hwd x n _ _ ?_
        have htr : AdicCompletion.transitionMap (Ideal.span {p}) (Polynomial Fq) (Nat.le_succ n)
            (AdicCompletion.eval (Ideal.span {p}) (Polynomial Fq) (n + 1) c) =
            AdicCompletion.eval (Ideal.span {p}) (Polynomial Fq) n c := c.property (Nat.le_succ n)
        have h1 : AdicCompletion.eval (Ideal.span {p}) (Polynomial Fq) (n + 1) c =
            Submodule.Quotient.mk (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) (n + 1) c)) := by
          rw [← AdicCompletion.factor_evalₐ_eq_eval (Ideal.span {p}) c (by simp)]
          conv_lhs => rw [← Quotient.out_eq (AdicCompletion.evalₐ (Ideal.span {p}) (n + 1) c)]
          rfl
        have h0 : AdicCompletion.eval (Ideal.span {p}) (Polynomial Fq) n c =
            Submodule.Quotient.mk (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c)) := by
          rw [← AdicCompletion.factor_evalₐ_eq_eval (Ideal.span {p}) c (by simp)]
          conv_lhs => rw [← Quotient.out_eq (AdicCompletion.evalₐ (Ideal.span {p}) n c)]
          rfl
        rw [h1, h0] at htr
        have hsub : Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) (n + 1) c) -
            Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c) ∈ (Ideal.span {p}) ^ n := by
          have htr' : (Submodule.Quotient.mk
              (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) (n + 1) c)) :
              Polynomial Fq ⧸ ((Ideal.span {p}) ^ n •
                (⊤ : Submodule (Polynomial Fq) (Polynomial Fq)))) =
              Submodule.Quotient.mk
                (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c)) := htr
          rw [Submodule.Quotient.eq] at htr'
          simpa [smul_eq_mul, Ideal.mul_top] using htr'
        exact Ideal.Quotient.eq.mpr hsub }
  have hmk_out : ∀ {n : ℕ} (q : Polynomial Fq ⧸ (Ideal.span {p}) ^ n),
      Ideal.Quotient.mk ((Ideal.span {p}) ^ n) (Quotient.out q) = q :=
    fun q => Quotient.out_eq q
  have hmk : ∀ (x y : TateModule Fq k α r p), x.val = y.val → x = y := by
    intro x y h
    cases x; cases y; cases h; rfl
  refine
    { smul := smulFn
      one_smul := fun x => by
        apply hmk; funext n
        change evalLin (drinfeldPhi (Fq := Fq) α r
          (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n 1))) (x.val n) = x.val n
        have h1 : Ideal.Quotient.mk ((Ideal.span {p}) ^ n)
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n 1)) =
            Ideal.Quotient.mk ((Ideal.span {p}) ^ n) 1 := by
          rw [hmk_out, map_one, map_one]
        rw [hwd x n _ 1 h1, map_one, heval_one_op]
      mul_smul := fun c d x => by
        apply hmk; funext n
        change evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n (c * d)))) (x.val n) =
          evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c)))
            (evalLin (drinfeldPhi (Fq := Fq) α r
              (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n d))) (x.val n))
        have hmul : Ideal.Quotient.mk ((Ideal.span {p}) ^ n)
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n (c * d))) =
            Ideal.Quotient.mk ((Ideal.span {p}) ^ n)
              (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c) *
                Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n d)) := by
          rw [hmk_out, map_mul, map_mul, hmk_out, hmk_out]
        rw [hwd x n _ _ hmul, map_mul, heval_mul_op]
      smul_zero := fun c => by
        apply hmk; funext n
        change evalLin (drinfeldPhi (Fq := Fq) α r
          (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c))) 0 = 0
        exact heval_zero_arg _
      smul_add := fun c x y => by
        apply hmk; funext n
        change evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c))) (x.val n + y.val n) =
          evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c))) (x.val n) +
          evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c))) (y.val n)
        exact heval_add_arg _ _ _
      add_smul := fun c d x => by
        apply hmk; funext n
        change evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n (c + d)))) (x.val n) =
          evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c))) (x.val n) +
          evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n d))) (x.val n)
        have hadd : Ideal.Quotient.mk ((Ideal.span {p}) ^ n)
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n (c + d))) =
            Ideal.Quotient.mk ((Ideal.span {p}) ^ n)
              (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c) +
                Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n d)) := by
          rw [hmk_out, map_add, map_add, hmk_out, hmk_out]
        rw [hwd x n _ _ hadd, map_add, heval_add_op]
      zero_smul := fun x => by
        apply hmk; funext n
        change evalLin (drinfeldPhi (Fq := Fq) α r
          (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n 0))) (x.val n) = 0
        have h0 : Ideal.Quotient.mk ((Ideal.span {p}) ^ n)
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n 0)) =
            Ideal.Quotient.mk ((Ideal.span {p}) ^ n) 0 := by
          rw [hmk_out, map_zero, map_zero]
        rw [hwd x n _ 0 h0, map_zero, heval_zero_op] }

/-- The `Fq[T]_p`-linear action of an endomorphism `u ∈ End(φ)` on the `p`-adic Tate module
`T_p(φ)`, acting coordinatewise by the linearized polynomial `evalLin u`. -/
noncomputable def tateAction {Fq k : Type} [Field Fq] [Fintype Fq] [Field k] [Algebra Fq k]
    (α : k) (r : ℕ) (p : Polynomial Fq) (u : EndPhi Fq k α r) :
    TateModule Fq k α r p →ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
      TateModule Fq k α r p := by
  letI : Algebra Fq (AlgebraicClosure k) :=
    RingHom.toAlgebra ((algebraMap k (AlgebraicClosure k)).comp (algebraMap Fq k))
  have hfrob : ∀ (i : ℕ) (x : AlgebraicClosure k),
      frobPow Fq (AlgebraicClosure k) i x = x ^ (Fintype.card Fq ^ i) := by
    intro i x
    induction i with
    | zero => simp [frobPow]
    | succ i ih =>
      simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply, ih,
        ← pow_mul, ← pow_succ]
  have hfrob_k : ∀ (i : ℕ) (c : k),
      frobPow Fq k i c = c ^ (Fintype.card Fq ^ i) := by
    intro i c
    induction i with
    | zero => simp [frobPow]
    | succ i ih =>
      simp only [frobPow, AlgHom.comp_apply, FiniteField.frobeniusAlgHom_apply, ih,
        ← pow_mul, ← pow_succ]
  have heval_zero_arg : ∀ v : SkewPoly Fq k, evalLin v (0 : AlgebraicClosure k) = 0 := by
    intro v
    unfold evalLin
    have h0 : ∀ i : ℕ, (0 : AlgebraicClosure k) ^ (Fintype.card Fq ^ i) = 0 := fun i =>
      zero_pow (pow_ne_zero i Fintype.card_pos.ne')
    simp [h0]
  have heval_add_arg : ∀ (v : SkewPoly Fq k) (x y : AlgebraicClosure k),
      evalLin v (x + y) = evalLin v x + evalLin v y := by
    intro v x y
    unfold evalLin
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [← hfrob, map_add, hfrob, hfrob, mul_add]
  have heval_mul_op : ∀ (v w : SkewPoly Fq k) (x : AlgebraicClosure k),
      evalLin (v * w) x = evalLin v (evalLin w x) := by
    intro v w x
    have hfrob_sum : ∀ (i : ℕ) (f : ℕ →₀ k) (g : ℕ → k → AlgebraicClosure k),
        frobPow Fq (AlgebraicClosure k) i (f.sum g) =
          f.sum fun j b => frobPow Fq (AlgebraicClosure k) i (g j b) := by
      intro i f g
      unfold Finsupp.sum
      exact map_sum (frobPow Fq (AlgebraicClosure k) i) _ _
    change ((v.toFinsupp.sum fun i a =>
        w.toFinsupp.sum fun j b =>
          Finsupp.single (i + j) (a * frobPow Fq k i b)).sum fun m d =>
        algebraMap k (AlgebraicClosure k) d * x ^ (Fintype.card Fq ^ m)) =
      v.toFinsupp.sum fun i a =>
        algebraMap k (AlgebraicClosure k) a *
          (w.toFinsupp.sum fun j b =>
            algebraMap k (AlgebraicClosure k) b * x ^ (Fintype.card Fq ^ j)) ^
              (Fintype.card Fq ^ i)
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.sum_sum_index (fun _ => by simp) (fun _ _ _ => by simp [map_add, add_mul])]
    rw [← hfrob, hfrob_sum, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    rw [hfrob, map_mul, mul_pow, ← pow_mul, ← pow_add, hfrob_k, map_pow, mul_assoc, add_comm i j]
  have hcomm_u : ∀ a : Polynomial Fq,
      drinfeldPhi (Fq := Fq) α r a * u.1 = u.1 * drinfeldPhi (Fq := Fq) α r a := fun a =>
    congrArg Subtype.val (instAlgebraPolyEndPhi.commutes' a u)
  have hmk : ∀ (x y : TateModule Fq k α r p), x.val = y.val → x = y := by
    intro x y h
    cases x; cases y; cases h; rfl
  refine
    { toFun := fun x =>
        { val := fun n => evalLin u.1 (x.val n)
          val_zero := by rw [x.val_zero, heval_zero_arg]
          val_succ := fun n => by
            rw [← heval_mul_op, hcomm_u p, heval_mul_op, x.val_succ] }
      map_add' := fun x y => by
        apply hmk; funext n
        exact heval_add_arg _ _ _
      map_smul' := fun c x => by
        apply hmk; funext n
        dsimp only [RingHom.id_apply]
        change evalLin u.1 (evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c))) _) =
          evalLin (drinfeldPhi (Fq := Fq) α r
            (Quotient.out (AdicCompletion.evalₐ (Ideal.span {p}) n c))) (evalLin u.1 _)
        rw [← heval_mul_op, ← hcomm_u, heval_mul_op] }

theorem main :
    ∀ (Fq k : Type) [Field Fq] [Fintype Fq] [Field k] [Fintype k] [Algebra Fq k]
      (ℓ r : ℕ), Nat.Prime ℓ → Nat.Prime r →
      Fintype.card k = Fintype.card Fq ^ (r * ℓ) →
      ∀ (α : k), α ^ (Fintype.card Fq ^ ℓ) = α →
      (∀ c : Fq, algebraMap Fq k c ≠ α) →
      (∀ p : Polynomial Fq, p.Monic → Irreducible p → p ≠ minpoly Fq α →
        Nonempty (TateModule Fq k α r p ≃ₗ[AdicCompletion (Ideal.span {p}) (Polynomial Fq)]
          (Fin r → AdicCompletion (Ideal.span {p}) (Polynomial Fq)))) ∧
      (ℓ ≠ r →
        drinfeldPhi (Fq := Fq) α r (minpoly Fq α) = (SkewPoly.tau Fq k) ^ (r * ℓ) ∧
        (∀ u : EndPhi Fq k α r, ∃! a : Fin r → Polynomial (frobField Fq k r),
          u.1 = ∑ j : Fin r, evalPhiT (Fq := Fq) α r (a j) * (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) ∧
        (∀ a : Fin r → Polynomial (frobField Fq k r),
          ∃ (hmem : (∑ j : Fin r, evalPhiT (Fq := Fq) α r (a j) *
              (SkewPoly.tau Fq k) ^ (j.1 * ℓ)) ∈ EndPhi Fq k α r)
            (P : Polynomial (Polynomial Fq)) (D : Polynomial Fq),
            (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).charpoly =
              P.map (Polynomial.mapRingHom (algebraMap Fq (frobField Fq k r))) ∧
            (cyclicMatOfCoeffs (Fq := Fq) α ℓ r a).det =
              D.map (algebraMap Fq (frobField Fq k r)) ∧
            (∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
              algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
              ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
                (π ⟨_, hmem⟩).charpoly = P.map (algebraMap (Polynomial Fq) R) ∧
                (π ⟨_, hmem⟩).det = algebraMap (Polynomial Fq) R D) ∧
            (∀ p : Polynomial Fq, p.Monic → Irreducible p → p ≠ minpoly Fq α →
              LinearMap.det (tateAction (Fq := Fq) α r p ⟨_, hmem⟩) =
                algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) D)) ∧
        (∀ lam : frobField Fq k r,
          ∃ hmem : (SkewPoly.C Fq lam.1 + (SkewPoly.tau Fq k) ^ ℓ) ∈ EndPhi Fq k α r,
            (∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
              algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
              ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
                (π ⟨_, hmem⟩).det = algebraMap (Polynomial Fq) R
                  (Polynomial.C (Algebra.norm Fq lam) - (-1 : Polynomial Fq) ^ r * minpoly Fq α) ∧
                ((∀ c : Fq, algebraMap Fq k c ≠ lam.1) →
                  (π ⟨_, hmem⟩).charpoly =
                    ((minpoly Fq lam.1).map Polynomial.C - Polynomial.C (minpoly Fq α)).map
                      (algebraMap (Polynomial Fq) R))) ∧
            (∀ p : Polynomial Fq, p.Monic → Irreducible p → p ≠ minpoly Fq α →
              LinearMap.det (tateAction (Fq := Fq) α r p ⟨_, hmem⟩) =
                algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq))
                  (Polynomial.C (Algebra.norm Fq lam) - (-1 : Polynomial Fq) ^ r * minpoly Fq α))) ∧
        (∀ lam mu : frobField Fq k r,
          let uEx : SkewPoly Fq k :=
            SkewPoly.C Fq lam.1 +
            phiT (Fq := Fq) α r * SkewPoly.C Fq mu.1 * (SkewPoly.tau Fq k) ^ ℓ +
            drinfeldPhi (Fq := Fq) α r (Polynomial.X ^ 2 + 1) * (SkewPoly.tau Fq k) ^ (2 * ℓ)
          ∃ hmem : uEx ∈ EndPhi Fq k α r,
            (r = 2 →
              let D2 : Polynomial Fq :=
                Polynomial.C (Algebra.norm Fq lam) +
                Polynomial.C (Algebra.trace Fq (frobField Fq k r) lam) *
                  ((Polynomial.X : Polynomial Fq) ^ 2 + 1) * minpoly Fq α +
                ((Polynomial.X : Polynomial Fq) ^ 2 + 1) ^ 2 * (minpoly Fq α) ^ 2 -
                minpoly Fq α * (Polynomial.X : Polynomial Fq) ^ 2 * Polynomial.C (Algebra.norm Fq mu)
              (∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
                algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
                ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
                  (π ⟨uEx, hmem⟩).det = algebraMap (Polynomial Fq) R D2) ∧
              (∀ p : Polynomial Fq, p.Monic → Irreducible p → p ≠ minpoly Fq α →
                LinearMap.det (tateAction (Fq := Fq) α r p ⟨uEx, hmem⟩) =
                  algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) D2)) ∧
            (r = 3 →
              let D3 : Polynomial Fq :=
                Polynomial.C (Algebra.norm Fq lam) +
                minpoly Fq α * (Polynomial.X : Polynomial Fq) ^ 3 * Polynomial.C (Algebra.norm Fq mu) +
                (minpoly Fq α) ^ 2 * ((Polynomial.X : Polynomial Fq) ^ 2 + 1) ^ 3 -
                minpoly Fq α * (Polynomial.X : Polynomial Fq) * ((Polynomial.X : Polynomial Fq) ^ 2 + 1) *
                  Polynomial.C (Algebra.trace Fq (frobField Fq k r)
                    (lam * mu ^ (Fintype.card Fq ^ ℓ)))
              (∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
                algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
                ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
                  (π ⟨uEx, hmem⟩).det = algebraMap (Polynomial Fq) R D3) ∧
              (∀ p : Polynomial Fq, p.Monic → Irreducible p → p ≠ minpoly Fq α →
                LinearMap.det (tateAction (Fq := Fq) α r p ⟨uEx, hmem⟩) =
                  algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) D3)) ∧
            (3 ≤ r →
              let aEx : Fin r → Polynomial (frobField Fq k r) := fun j =>
                if j.1 = 0 then Polynomial.C lam
                else if j.1 = 1 then (Polynomial.X : Polynomial (frobField Fq k r)) * Polynomial.C mu
                else if j.1 = 2 then (Polynomial.X : Polynomial (frobField Fq k r)) ^ 2 + 1
                else 0
              ∃ D : Polynomial Fq,
                (cyclicMatOfCoeffs (Fq := Fq) α ℓ r aEx).det =
                  D.map (algebraMap Fq (frobField Fq k r)) ∧
                (∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (Polynomial Fq) R],
                  algebraMap (Polynomial Fq) R (minpoly Fq α) ≠ 0 →
                  ∀ π : EndPhi Fq k α r →ₐ[Polynomial Fq] Matrix (Fin r) (Fin r) R,
                    (π ⟨uEx, hmem⟩).det = algebraMap (Polynomial Fq) R D) ∧
                (∀ p : Polynomial Fq, p.Monic → Irreducible p → p ≠ minpoly Fq α →
                  LinearMap.det (tateAction (Fq := Fq) α r p ⟨uEx, hmem⟩) =
                    algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) D)))) ∧
      (ℓ = r →
        (∀ u : EndPhi Fq k α r, ∃! a : Polynomial (frobField Fq k r),
          u.1 = evalPhiT (Fq := Fq) α r a) ∧
        (∀ a : Polynomial (frobField Fq k r),
          ∃ (hmem : evalPhiT (Fq := Fq) α r a ∈ EndPhi Fq k α r) (D : Polynomial Fq),
            (∏ i : Fin r, (Polynomial.mapRingHom (frobPowHom (Fq := Fq) (k := k) r i.1)) a) =
              D.map (algebraMap Fq (frobField Fq k r)) ∧
            (∀ p : Polynomial Fq, p.Monic → Irreducible p → p ≠ minpoly Fq α →
              LinearMap.det (tateAction (Fq := Fq) α r p ⟨_, hmem⟩) =
                algebraMap (Polynomial Fq) (AdicCompletion (Ideal.span {p}) (Polynomial Fq)) D)) ∧
        (∀ lam mu : frobField Fq k r,
          ∃ hα : frobPow Fq k r α = α,
            let α' : frobField Fq k r := ⟨α, hα⟩
            let uEx : SkewPoly Fq k :=
              SkewPoly.C Fq lam.1 +
              phiT (Fq := Fq) α r * SkewPoly.C Fq mu.1 * (SkewPoly.tau Fq k) ^ r +
              drinfeldPhi (Fq := Fq) α r (Polynomial.X ^ 2 + 1) * (SkewPoly.tau Fq k) ^ (2 * r)
            let aEx : Polynomial (frobField Fq k r) :=
              Polynomial.C lam +
              (Polynomial.X : Polynomial (frobField Fq k r)) * Polynomial.C mu *
                ((Polynomial.X : Polynomial (frobField Fq k r)) - Polynomial.C α') +
              ((Polynomial.X : Polynomial (frobField Fq k r)) ^ 2 + 1) *
                ((Polynomial.X : Polynomial (frobField Fq k r)) - Polynomial.C α') ^ 2
            uEx = evalPhiT (Fq := Fq) α r aEx)) := by
  sorry

end OMA.S_mo_487672
