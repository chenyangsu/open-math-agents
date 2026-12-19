import Mathlib

/-!
# Hochschild cohomology algebra of a function field of infinite transcendence degree

Source: https://mathoverflow.net/questions/490678
Credit: @chenyangsu

MathOverflow 490678 (asked by Fernando Muro) asks for the Hochschild cohomology algebra
`HH^*(F, F) = Ext^*_{F ⊗_k F}(F, F)` of the function field
`F = k(x_0, x_1, x_2, ...)` of countably infinite transcendence degree over a perfect field `k`,
and in particular whether there exist non-nilpotent elements of positive degree.

We formalize:
1. `FunctionFieldInf k := FractionRing (MvPolynomial ℕ k)`, the field `k(x_0, x_1, ...)`.
2. `diagModule k F : ModuleCat.{0} (F ⊗[k] F)`, the field `F` viewed as an `(F ⊗[k] F)`-module
   via the multiplication map `Algebra.TensorProduct.lmul' k : F ⊗[k] F →ₐ[k] F`.
3. `HH k F := ⨁ n : ℕ, Ext (diagModule k F) (diagModule k F) n`, the Hochschild cohomology
   graded `F`-algebra equipped with the Yoneda product `Ext.comp`.
4. `AltAlg F (KaehlerDifferential k F) := ⨁ n : ℕ, (Ω[F⁄k] [⋀^Fin n]→ₗ[F] F)`, the graded
   `F`-algebra of alternating multilinear forms on the module of Kaehler differentials equipped
   with the shuffle exterior product built from `AlternatingMap.domCoprod`.

The main theorem asserts that for every perfect field `k`, setting `F = FunctionFieldInf k`:
- `HH k F` is isomorphic as a graded `F`-algebra to `AltAlg F (KaehlerDifferential k F)`;
- `HH k F` contains a non-nilpotent element of positive degree (`x 0 = 0`) if and only if
  `CharZero k` (in particular, yes for `k = ℚ` and no for `k = ZMod p`).
-/

namespace OMA.S_mo_490678

open CategoryTheory CategoryTheory.Abelian DirectSum
open scoped TensorProduct

/-- The function field `k(x_0, x_1, ...)` of countably infinite transcendence degree over `k`. -/
abbrev FunctionFieldInf (k : Type) [Field k] : Type :=
  FractionRing (MvPolynomial ℕ k)

/-- The field `F` regarded as an `(F ⊗[k] F)`-module via multiplication `F ⊗[k] F →ₐ[k] F`. -/
noncomputable def diagModule (k F : Type) [Field k] [Field F] [Algebra k F] :
    ModuleCat.{0} (F ⊗[k] F) :=
  letI : Module (F ⊗[k] F) F :=
    Module.compHom F (Algebra.TensorProduct.lmul' k (S := F)).toRingHom
  ModuleCat.of (F ⊗[k] F) F

/-- The degree-`n` Hochschild cohomology group `Ext^n_{F ⊗_k F}(F, F)`. -/
abbrev HHComponent (k F : Type) [Field k] [Field F] [Algebra k F] (n : ℕ) : Type :=
  Ext (diagModule k F) (diagModule k F) n

noncomputable instance instGOneHH (k F : Type) [Field k] [Field F] [Algebra k F] :
    GradedMonoid.GOne (HHComponent k F) where
  one := Ext.mk₀ (𝟙 (diagModule k F))

noncomputable instance instGMulHH (k F : Type) [Field k] [Field F] [Algebra k F] :
    GradedMonoid.GMul (HHComponent k F) where
  mul a b := a.comp b rfl

noncomputable instance instGRingHH (k F : Type) [Field k] [Field F] [Algebra k F] :
    DirectSum.GRing (HHComponent k F) where
  mul_zero a := Ext.comp_zero a _ _ _ rfl
  zero_mul b := Ext.zero_comp _ _ b _ rfl
  mul_add a b c := Ext.comp_add a b c rfl
  add_mul a b c := Ext.add_comp a b c rfl
  one_mul := by
    rintro ⟨n, x⟩
    change GradedMonoid.mk (0 + n) ((Ext.mk₀ (𝟙 (diagModule k F))).comp x rfl) =
      GradedMonoid.mk n x
    have hmk : ∀ {a b : ℕ} (hab : a = b) (y : HHComponent k F a) (z : HHComponent k F b),
        (hab ▸ y) = z → GradedMonoid.mk a y = GradedMonoid.mk b z := by
      rintro a _ rfl y z rfl; rfl
    apply hmk (zero_add n)
    have hcomp : ∀ (m : ℕ) (hm : 0 + n = m),
        (hm ▸ (Ext.mk₀ (𝟙 (diagModule k F))).comp x rfl) =
          (Ext.mk₀ (𝟙 (diagModule k F))).comp x hm := by
      rintro m rfl; rfl
    rw [hcomp n (zero_add n)]
    exact Ext.mk₀_id_comp x
  mul_one := by
    rintro ⟨n, x⟩
    change GradedMonoid.mk (n + 0) (x.comp (Ext.mk₀ (𝟙 (diagModule k F))) rfl) =
      GradedMonoid.mk n x
    have hmk : ∀ {a b : ℕ} (hab : a = b) (y : HHComponent k F a) (z : HHComponent k F b),
        (hab ▸ y) = z → GradedMonoid.mk a y = GradedMonoid.mk b z := by
      rintro a _ rfl y z rfl; rfl
    apply hmk (add_zero n)
    have hcomp : ∀ (m : ℕ) (hm : n + 0 = m),
        (hm ▸ x.comp (Ext.mk₀ (𝟙 (diagModule k F))) rfl) =
          x.comp (Ext.mk₀ (𝟙 (diagModule k F))) hm := by
      rintro m rfl; rfl
    rw [hcomp n (add_zero n)]
    exact Ext.comp_mk₀_id x
  mul_assoc := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    change GradedMonoid.mk ((a + b) + c) ((x.comp y rfl).comp z rfl) =
      GradedMonoid.mk (a + (b + c)) (x.comp (y.comp z rfl) rfl)
    have hmk : ∀ {m n : ℕ} (hmn : m = n) (u : HHComponent k F m) (v : HHComponent k F n),
        (hmn ▸ u) = v → GradedMonoid.mk m u = GradedMonoid.mk n v := by
      rintro m _ rfl u v rfl; rfl
    apply hmk (add_assoc a b c)
    have hcomp : ∀ (m : ℕ) (hm : (a + b) + c = m),
        (hm ▸ ((x.comp y rfl).comp z rfl)) = (x.comp y rfl).comp z hm := by
      rintro m rfl; rfl
    rw [hcomp (a + (b + c)) (add_assoc a b c)]
    exact Ext.comp_assoc x y z rfl rfl (add_assoc a b c)
  natCast n := (n : ℕ) • Ext.mk₀ (𝟙 (diagModule k F))
  natCast_zero := zero_smul ℕ _
  natCast_succ n := succ_nsmul _ n
  intCast n := (n : ℤ) • Ext.mk₀ (𝟙 (diagModule k F))
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

noncomputable instance instGAlgebraHH (k F : Type) [Field k] [Field F] [Algebra k F] :
    DirectSum.GAlgebra F (HHComponent k F) where
  toFun :=
    { toFun := fun r => r • Ext.mk₀ (𝟙 (diagModule k F))
      map_zero' := zero_smul F _
      map_add' := fun r s => add_smul r s _ }
  map_one := one_smul F _
  map_mul r s := by
    refine Sigma.ext (zero_add 0).symm ?_
    have h : (r • Ext.mk₀ (𝟙 (diagModule k F))).comp (s • Ext.mk₀ (𝟙 (diagModule k F))) rfl =
        (r * s) • Ext.mk₀ (𝟙 (diagModule k F)) := by
      rw [Ext.smul_comp, Ext.comp_smul, Ext.mk₀_id_comp, smul_smul]
    exact heq_of_eq h.symm
  commutes r := by
    rintro ⟨n, x⟩
    change GradedMonoid.mk (0 + n) ((r • Ext.mk₀ (𝟙 (diagModule k F))).comp x rfl) =
      GradedMonoid.mk (n + 0) (x.comp (r • Ext.mk₀ (𝟙 (diagModule k F))) rfl)
    have hL : GradedMonoid.mk (0 + n) ((Ext.mk₀ (𝟙 (diagModule k F))).comp x rfl) =
        GradedMonoid.mk n x := (instGRingHH k F).one_mul ⟨n, x⟩
    have hR : GradedMonoid.mk (n + 0) (x.comp (Ext.mk₀ (𝟙 (diagModule k F))) rfl) =
        GradedMonoid.mk n x := (instGRingHH k F).mul_one ⟨n, x⟩
    rw [Ext.smul_comp, Ext.comp_smul]
    change r • GradedMonoid.mk (0 + n) ((Ext.mk₀ (𝟙 (diagModule k F))).comp x rfl) =
      r • GradedMonoid.mk (n + 0) (x.comp (Ext.mk₀ (𝟙 (diagModule k F))) rfl)
    rw [hL, hR]
  smul_def r := by
    rintro ⟨n, x⟩
    change GradedMonoid.mk n (r • x) =
      GradedMonoid.mk (0 + n) ((r • Ext.mk₀ (𝟙 (diagModule k F))).comp x rfl)
    have hL : GradedMonoid.mk (0 + n) ((Ext.mk₀ (𝟙 (diagModule k F))).comp x rfl) =
        GradedMonoid.mk n x := (instGRingHH k F).one_mul ⟨n, x⟩
    rw [Ext.smul_comp]
    change r • GradedMonoid.mk n x =
      r • GradedMonoid.mk (0 + n) ((Ext.mk₀ (𝟙 (diagModule k F))).comp x rfl)
    rw [hL]

/-- The Hochschild cohomology algebra `HH^*(F, F) = ⨁_n Ext^n_{F ⊗_k F}(F, F)`. -/
abbrev HH (k F : Type) [Field k] [Field F] [Algebra k F] : Type :=
  ⨁ n : ℕ, HHComponent k F n

/-- The space of alternating `n`-linear forms on an `F`-module `V`. -/
abbrev AltComponent (F V : Type) [CommRing F] [AddCommGroup V] [Module F V] (n : ℕ) : Type :=
  V [⋀^Fin n]→ₗ[F] F

/-- The unit `0`-form with constant value `1`. -/
noncomputable def altOne (F V : Type) [CommRing F] [AddCommGroup V] [Module F V] :
    AltComponent F V 0 :=
  AlternatingMap.constOfIsEmpty F V (Fin 0) (1 : F)

/-- The shuffle exterior product of alternating multilinear forms. -/
noncomputable def altMul {F V : Type} [CommRing F] [AddCommGroup V] [Module F V] {p q : ℕ}
    (a : AltComponent F V p) (b : AltComponent F V q) : AltComponent F V (p + q) :=
  ((LinearMap.mul' F F).compAlternatingMap (a.domCoprod b)).domDomCongr finSumFinEquiv

noncomputable instance instGOneAlt (F V : Type) [CommRing F] [AddCommGroup V] [Module F V] :
    GradedMonoid.GOne (AltComponent F V) where
  one := altOne F V

noncomputable instance instGMulAlt (F V : Type) [CommRing F] [AddCommGroup V] [Module F V] :
    GradedMonoid.GMul (AltComponent F V) where
  mul := altMul

set_option maxHeartbeats 800000 in
noncomputable instance instGRingAlt (F V : Type) [CommRing F] [AddCommGroup V] [Module F V] :
    DirectSum.GRing (AltComponent F V) where
  mul_zero a := by
    ext v
    change (LinearMap.mul' F F) (AlternatingMap.domCoprod' (a ⊗ₜ[F] (0 : AltComponent F V _)) _) = 0
    simp
  zero_mul b := by
    ext v
    change (LinearMap.mul' F F) (AlternatingMap.domCoprod' ((0 : AltComponent F V _) ⊗ₜ[F] b) _) = 0
    simp
  mul_add a b c := by
    ext v
    change (LinearMap.mul' F F) (AlternatingMap.domCoprod' (a ⊗ₜ[F] (b + c)) _) =
      (LinearMap.mul' F F) (AlternatingMap.domCoprod' (a ⊗ₜ[F] b) _) +
      (LinearMap.mul' F F) (AlternatingMap.domCoprod' (a ⊗ₜ[F] c) _)
    simp [TensorProduct.tmul_add]
  add_mul a b c := by
    ext v
    change (LinearMap.mul' F F) (AlternatingMap.domCoprod' ((a + b) ⊗ₜ[F] c) _) =
      (LinearMap.mul' F F) (AlternatingMap.domCoprod' (a ⊗ₜ[F] c) _) +
      (LinearMap.mul' F F) (AlternatingMap.domCoprod' (b ⊗ₜ[F] c) _)
    simp [TensorProduct.add_tmul]
  one_mul := by
    rintro ⟨n, a⟩
    have hmk : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : AltComponent F V m₁) (y : AltComponent F V m₂),
        (∀ v : Fin m₁ → V, x v = y (v ∘ (finCongr h).symm)) →
        GradedMonoid.mk m₁ x = GradedMonoid.mk m₂ y := by
      rintro m₁ _ rfl x y hxy
      congr 1; ext v; exact hxy v
    apply hmk (zero_add n)
    intro v
    change altMul (altOne F V) a v = a (v ∘ (finCongr (zero_add n)).symm)
    have hsub : Subsingleton (Equiv.Perm.ModSumCongr (Fin 0) (Fin n)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Quotient.inductionOn' with
      | h σ =>
        induction y using Quotient.inductionOn' with
        | h τ =>
          rw [Quotient.eq'']
          rw [QuotientGroup.leftRel_apply]
          have hmem : ∀ π : Equiv.Perm (Fin 0 ⊕ Fin n),
              π ∈ (Equiv.Perm.sumCongrHom (Fin 0) (Fin n)).range := by
            intro π
            let e : Fin 0 ⊕ Fin n ≃ Fin n := Equiv.emptySum (Fin 0) (Fin n)
            refine ⟨(1, e.permCongr π), ?_⟩
            ext x
            rcases x with i | j
            · exact Fin.elim0 i
            · rcases h : π (.inr j) with i' | j'
              · exact Fin.elim0 i'
              · simp [e, Equiv.Perm.sumCongrHom_apply, h]
          exact hmem (σ⁻¹ * τ)
    have huniq : (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin 0) (Fin n))) =
        {Quotient.mk'' (1 : Equiv.Perm (Fin 0 ⊕ Fin n))} := by
      ext x; simp [Subsingleton.elim x (Quotient.mk'' 1)]
    simp only [altMul, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
      AlternatingMap.domCoprod_apply, huniq, Finset.sum_singleton,
      AlternatingMap.domCoprod.summand_mk'', Equiv.Perm.sign_one, one_smul,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Equiv.Perm.coe_one,
      LinearMap.mul'_apply]
    have h1 : altOne F V (fun i => (v ∘ finSumFinEquiv) (id (.inl i))) = 1 := rfl
    rw [h1, one_mul]
    congr 1; ext j
    simp only [Function.comp_apply, id_eq, finSumFinEquiv_apply_right]
    congr 1; ext; simp [finCongr_symm]
  mul_one := by
    rintro ⟨n, a⟩
    have hmk : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : AltComponent F V m₁) (y : AltComponent F V m₂),
        (∀ v : Fin m₁ → V, x v = y (v ∘ (finCongr h).symm)) →
        GradedMonoid.mk m₁ x = GradedMonoid.mk m₂ y := by
      rintro m₁ _ rfl x y hxy
      congr 1; ext v; exact hxy v
    apply hmk (add_zero n)
    intro v
    change altMul a (altOne F V) v = a (v ∘ (finCongr (add_zero n)).symm)
    have hsub : Subsingleton (Equiv.Perm.ModSumCongr (Fin n) (Fin 0)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Quotient.inductionOn' with
      | h σ =>
        induction y using Quotient.inductionOn' with
        | h τ =>
          rw [Quotient.eq'', QuotientGroup.leftRel_apply]
          have hmem : ∀ π : Equiv.Perm (Fin n ⊕ Fin 0),
              π ∈ (Equiv.Perm.sumCongrHom (Fin n) (Fin 0)).range := by
            intro π
            let e : Fin n ⊕ Fin 0 ≃ Fin n := Equiv.sumEmpty (Fin n) (Fin 0)
            refine ⟨(e.permCongr π, 1), ?_⟩
            ext x
            rcases x with i | j
            · rcases h : π (.inl i) with i' | j'
              · simp [e, Equiv.Perm.sumCongrHom_apply, h]
              · exact Fin.elim0 j'
            · exact Fin.elim0 j
          exact hmem (σ⁻¹ * τ)
    have huniq : (Finset.univ : Finset (Equiv.Perm.ModSumCongr (Fin n) (Fin 0))) =
        {Quotient.mk'' (1 : Equiv.Perm (Fin n ⊕ Fin 0))} := by
      ext x; simp [Subsingleton.elim x (Quotient.mk'' 1)]
    simp only [altMul, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
      AlternatingMap.domCoprod_apply, huniq, Finset.sum_singleton,
      AlternatingMap.domCoprod.summand_mk'', Equiv.Perm.sign_one, one_smul,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap, Equiv.Perm.coe_one,
      LinearMap.mul'_apply]
    have h1 : altOne F V (fun j => (v ∘ finSumFinEquiv) (id (.inr j))) = 1 := rfl
    rw [h1, mul_one]
    exact congrArg a (funext fun i => by
      simp only [Function.comp_apply, id_eq, finSumFinEquiv_apply_left]
      rfl)
  mul_assoc := by
    classical
    rintro ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩
    have hmk : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : AltComponent F V m₁) (y : AltComponent F V m₂),
        (∀ v : Fin m₁ → V, x v = y (v ∘ (finCongr h).symm)) →
        GradedMonoid.mk m₁ x = GradedMonoid.mk m₂ y := by
      rintro m₁ _ rfl x y hxy
      congr 1; ext v; exact hxy v
    apply hmk (add_assoc p q r)
    intro v
    change altMul (altMul a b) c v = altMul a (altMul b c) (v ∘ (finCongr (add_assoc p q r)).symm)
    have hinv : ∀ {α β : Type} (e : α ≃ β) (σ : Equiv.Perm α),
        (e.permCongr σ)⁻¹ = e.permCongr σ⁻¹ := fun e σ => by ext y; rfl
    let eL : (Fin p ⊕ Fin q) ⊕ Fin r ≃ Fin (p + q) ⊕ Fin r :=
      Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin r))
    let eR : Fin p ⊕ (Fin q ⊕ Fin r) ≃ Fin p ⊕ Fin (q + r) :=
      Equiv.sumCongr (Equiv.refl (Fin p)) finSumFinEquiv
    let eAssoc : (Fin p ⊕ Fin q) ⊕ Fin r ≃ Fin p ⊕ (Fin q ⊕ Fin r) :=
      Equiv.sumAssoc (Fin p) (Fin q) (Fin r)
    let wL : (Fin p ⊕ Fin q) ⊕ Fin r → V := v ∘ finSumFinEquiv ∘ eL
    let wR : Fin p ⊕ (Fin q ⊕ Fin r) → V :=
      (v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv ∘ eR
    have hw : ∀ x : (Fin p ⊕ Fin q) ⊕ Fin r, wR (eAssoc x) = wL x := by
      intro x
      rcases x with (i | j) | k <;>
        simp [wL, wR, eL, eR, eAssoc, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          finCongr_symm] <;>
        congr 1 <;> ext <;> simp <;> omega
    let φL : (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) × Equiv.Perm (Fin r) →*
        Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) :=
      (Equiv.Perm.sumCongrHom (Fin p ⊕ Fin q) (Fin r)).comp
        ((Equiv.Perm.sumCongrHom (Fin p) (Fin q)).prodMap (MonoidHom.id _))
    let KL : Subgroup (Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r)) :=
      (Equiv.Perm.sumCongrHom (Fin p ⊕ Fin q) (Fin r)).range
    let LL : Subgroup (Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r)) := φL.range
    have hLLKL : LL ≤ KL := by
      rintro _ ⟨⟨⟨σp, σq⟩, σr⟩, rfl⟩
      exact ⟨(Equiv.Perm.sumCongrHom (Fin p) (Fin q) (σp, σq), σr), rfl⟩
    let TL : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ LL → F :=
      fun u => Quotient.liftOn' u
        (fun σ => Equiv.Perm.sign σ •
          (a (fun i => wL (σ (.inl (.inl i)))) *
           b (fun j => wL (σ (.inl (.inr j)))) *
           c (fun k => wL (σ (.inr k)))))
        (fun σ₁ σ₂ h => by
          rw [QuotientGroup.leftRel_apply] at h
          obtain ⟨⟨⟨sp, sq⟩, sr⟩, hσ⟩ := h
          have hσ' : σ₂ = σ₁ * φL ((sp, sq), sr) := inv_mul_eq_iff_eq_mul.mp hσ.symm
          rw [hσ']
          change Equiv.Perm.sign σ₁ • (a (fun i => wL (σ₁ (.inl (.inl i)))) *
              b (fun j => wL (σ₁ (.inl (.inr j)))) * c (fun k => wL (σ₁ (.inr k)))) =
            Equiv.Perm.sign (σ₁ * Equiv.Perm.sumCongrHom _ _ (Equiv.Perm.sumCongrHom _ _ (sp, sq), sr)) •
              (a (fun i => wL (σ₁ (.inl (.inl (sp i))))) *
               b (fun j => wL (σ₁ (.inl (.inr (sq j))))) *
               c (fun k => wL (σ₁ (.inr (sr k)))))
          simp only [map_mul, mul_smul]
          have ha : a (fun i => wL (σ₁ (.inl (.inl (sp i))))) =
              Equiv.Perm.sign sp • a (fun i => wL (σ₁ (.inl (.inl i)))) :=
            a.map_perm (fun i => wL (σ₁ (.inl (.inl i)))) sp
          have hb : b (fun j => wL (σ₁ (.inl (.inr (sq j))))) =
              Equiv.Perm.sign sq • b (fun j => wL (σ₁ (.inl (.inr j)))) :=
            b.map_perm (fun j => wL (σ₁ (.inl (.inr j)))) sq
          have hc : c (fun k => wL (σ₁ (.inr (sr k)))) =
              Equiv.Perm.sign sr • c (fun k => wL (σ₁ (.inr k))) :=
            c.map_perm (fun k => wL (σ₁ (.inr k))) sr
          rw [ha, hb, hc]
          rcases Int.units_eq_one_or (Equiv.Perm.sign sp) with hp | hp <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign sq) with hq | hq <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign sr) with hr | hr <;>
            simp [hp, hq, hr, Units.smul_def, zsmul_eq_mul])
    let φR : Equiv.Perm (Fin p) × (Equiv.Perm (Fin q) × Equiv.Perm (Fin r)) →*
        Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) :=
      (Equiv.Perm.sumCongrHom (Fin p) (Fin q ⊕ Fin r)).comp
        ((MonoidHom.id _).prodMap (Equiv.Perm.sumCongrHom (Fin q) (Fin r)))
    let KR : Subgroup (Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r))) :=
      (Equiv.Perm.sumCongrHom (Fin p) (Fin q ⊕ Fin r)).range
    let LR : Subgroup (Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r))) := φR.range
    have hLRKR : LR ≤ KR := by
      rintro _ ⟨⟨σp, ⟨σq, σr⟩⟩, rfl⟩
      exact ⟨(σp, Equiv.Perm.sumCongrHom (Fin q) (Fin r) (σq, σr)), rfl⟩
    let TR : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ LR → F :=
      fun u => Quotient.liftOn' u
        (fun σ => Equiv.Perm.sign σ •
          (a (fun i => wR (σ (.inl i))) *
           b (fun j => wR (σ (.inr (.inl j)))) *
           c (fun k => wR (σ (.inr (.inr k))))))
        (fun σ₁ σ₂ h => by
          rw [QuotientGroup.leftRel_apply] at h
          obtain ⟨⟨sp, ⟨sq, sr⟩⟩, hσ⟩ := h
          have hσ' : σ₂ = σ₁ * φR (sp, (sq, sr)) := inv_mul_eq_iff_eq_mul.mp hσ.symm
          rw [hσ']
          change Equiv.Perm.sign σ₁ • (a (fun i => wR (σ₁ (.inl i))) *
              b (fun j => wR (σ₁ (.inr (.inl j)))) * c (fun k => wR (σ₁ (.inr (.inr k))))) =
            Equiv.Perm.sign (σ₁ * Equiv.Perm.sumCongrHom _ _ (sp, Equiv.Perm.sumCongrHom _ _ (sq, sr))) •
              (a (fun i => wR (σ₁ (.inl (sp i)))) *
               b (fun j => wR (σ₁ (.inr (.inl (sq j))))) *
               c (fun k => wR (σ₁ (.inr (.inr (sr k))))))
          simp only [map_mul, mul_smul]
          have ha : a (fun i => wR (σ₁ (.inl (sp i)))) =
              Equiv.Perm.sign sp • a (fun i => wR (σ₁ (.inl i))) :=
            a.map_perm (fun i => wR (σ₁ (.inl i))) sp
          have hb : b (fun j => wR (σ₁ (.inr (.inl (sq j))))) =
              Equiv.Perm.sign sq • b (fun j => wR (σ₁ (.inr (.inl j)))) :=
            b.map_perm (fun j => wR (σ₁ (.inr (.inl j)))) sq
          have hc : c (fun k => wR (σ₁ (.inr (.inr (sr k))))) =
              Equiv.Perm.sign sr • c (fun k => wR (σ₁ (.inr (.inr k)))) :=
            c.map_perm (fun k => wR (σ₁ (.inr (.inr k)))) sr
          rw [ha, hb, hc]
          rcases Int.units_eq_one_or (Equiv.Perm.sign sp) with hp | hp <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign sq) with hq | hq <;>
            rcases Int.units_eq_one_or (Equiv.Perm.sign sr) with hr | hr <;>
            simp [hp, hq, hr, Units.smul_def, zsmul_eq_mul])
    have hLHS : altMul (altMul a b) c v = ∑ u : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ LL, TL u := by
      let projL : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ LL →
          Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ KL :=
        Quotient.map' id (fun _ _ h => by
          rw [QuotientGroup.leftRel_apply] at h ⊢
          exact hLLKL h)
      have hfib : ∑ u : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ LL, TL u =
          ∑ s : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ KL,
            ∑ u ∈ Finset.univ.filter (fun u => projL u = s), TL u :=
        (Finset.sum_fiberwise_of_maps_to (g := projL) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) TL).symm
      rw [hfib]
      let eqK : Equiv.Perm.ModSumCongr (Fin (p + q)) (Fin r) ≃
          Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ KL :=
        Equiv.ofBijective
          (Quotient.map' (fun σ => eL.symm.permCongr σ) (fun σ₁ σ₂ h => by
            rw [QuotientGroup.leftRel_apply] at h ⊢
            obtain ⟨⟨s1, s2⟩, hs⟩ := h
            refine ⟨(finSumFinEquiv.symm.permCongr s1, s2), ?_⟩
            rw [hinv]
            ext x
            have hx := Equiv.congr_fun hs (eL x)
            rcases x with (i | j) | k <;>
              simpa [eL, Equiv.Perm.sumCongrHom_apply] using
                (congrArg eL.symm hx)))
          ⟨fun x y hxy => by
            induction x using Quotient.inductionOn' with
            | h σ₁ =>
              induction y using Quotient.inductionOn' with
              | h σ₂ =>
                rw [Quotient.map'_mk'', Quotient.map'_mk'', Quotient.eq'',
                  QuotientGroup.leftRel_apply] at hxy
                rw [Quotient.eq'', QuotientGroup.leftRel_apply]
                obtain ⟨⟨s1, s2⟩, hs⟩ := hxy
                rw [hinv] at hs
                refine ⟨(finSumFinEquiv.permCongr s1, s2), ?_⟩
                ext x
                have hx := Equiv.congr_fun hs (eL.symm x)
                rcases x with i | k <;>
                  simpa [eL, Equiv.Perm.sumCongrHom_apply] using
                    (congrArg eL hx)
          , fun y => by
            induction y using Quotient.inductionOn' with
            | h σ =>
              refine ⟨Quotient.mk'' (eL.permCongr σ), ?_⟩
              change Quotient.mk'' (eL.symm.permCongr (eL.permCongr σ)) = Quotient.mk'' σ
              congr 1; ext x; simp⟩
      simp only [altMul, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
        AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
      refine Fintype.sum_equiv eqK _ _ (fun s => ?_)
      induction s using Quotient.inductionOn' with
      | h σ =>
        let σ' : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) := eL.symm.permCongr σ
        change (LinearMap.mul' F F)
            (AlternatingMap.domCoprod.summand (altMul a b) c (Quotient.mk'' σ)
              (v ∘ finSumFinEquiv)) =
          ∑ u ∈ Finset.univ.filter (fun u => projL u = Quotient.mk'' σ'), TL u
        have hsignσ : Equiv.Perm.sign σ = Equiv.Perm.sign σ' := by
          simp [σ', Equiv.Perm.sign_permCongr]
        rw [AlternatingMap.domCoprod.summand_mk'']
        change (LinearMap.mul' F F)
            (Equiv.Perm.sign σ •
              ((altMul a b (fun i => (v ∘ finSumFinEquiv) (σ (.inl i)))) ⊗ₜ[F]
                c (fun k => (v ∘ finSumFinEquiv) (σ (.inr k))))) = _
        rw [hsignσ, Units.smul_def, map_zsmul, LinearMap.mul'_apply]
        simp only [altMul, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
          AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum, Finset.sum_mul,
          Finset.smul_sum]
        let fibMap : Equiv.Perm.ModSumCongr (Fin p) (Fin q) →
            Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ LL :=
          fun t => Quotient.liftOn' t
            (fun τ => Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (τ, 1)))
            (fun τ₁ τ₂ h => by
              rw [QuotientGroup.leftRel_apply] at h
              obtain ⟨⟨sp, sq⟩, hτ⟩ := h
              rw [Quotient.eq'', QuotientGroup.leftRel_apply]
              refine ⟨((sp, sq), 1), ?_⟩
              have hτ' : Equiv.Perm.sumCongrHom _ _ (sp, sq) = τ₁⁻¹ * τ₂ := hτ
              change Equiv.Perm.sumCongrHom _ _ (Equiv.Perm.sumCongrHom _ _ (sp, sq), (1 : Equiv.Perm (Fin r))) =
                (σ' * Equiv.Perm.sumCongrHom _ _ (τ₁, 1))⁻¹ * (σ' * Equiv.Perm.sumCongrHom _ _ (τ₂, 1))
              rw [hτ', mul_inv_rev, mul_assoc, ← mul_assoc σ'⁻¹, inv_mul_cancel, one_mul,
                ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul])
        refine Finset.sum_nbij fibMap ?_ ?_ ?_ ?_
        · intro t _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          induction t using Quotient.inductionOn' with
          | h τ =>
            change Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (τ, 1)) = Quotient.mk'' σ'
            rw [Quotient.eq'', QuotientGroup.leftRel_apply]
            exact ⟨(τ⁻¹, 1), by simp [mul_assoc]⟩
        · intro t₁ _ t₂ _ ht
          induction t₁ using Quotient.inductionOn' with
          | h τ₁ =>
            induction t₂ using Quotient.inductionOn' with
            | h τ₂ =>
              change Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (τ₁, 1)) =
                Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (τ₂, 1)) at ht
              rw [Quotient.eq'', QuotientGroup.leftRel_apply] at ht
              rw [Quotient.eq'', QuotientGroup.leftRel_apply]
              obtain ⟨⟨⟨sp, sq⟩, sr⟩, hEq⟩ := ht
              refine ⟨(sp, sq), ?_⟩
              ext x
              have hx := Equiv.congr_fun hEq (.inl x)
              simpa [φL, Equiv.Perm.sumCongrHom_apply, mul_assoc] using hx
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_filter] at hu
          obtain ⟨_, hu⟩ := hu
          induction u using Quotient.inductionOn' with
          | h γ =>
            change Quotient.mk'' γ = Quotient.mk'' σ' at hu
            rw [Quotient.eq'', QuotientGroup.leftRel_apply] at hu
            obtain ⟨⟨τ, ρ⟩, hγ⟩ := hu
            refine ⟨Quotient.mk'' τ⁻¹, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            change Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (τ⁻¹, 1)) = Quotient.mk'' γ
            rw [Quotient.eq'', QuotientGroup.leftRel_apply]
            refine ⟨((1, 1), ρ⁻¹), ?_⟩
            have hγ' : σ'⁻¹ * γ = Equiv.Perm.sumCongrHom _ _ (τ⁻¹, ρ⁻¹) := by
              have h1 := congrArg Inv.inv hγ.symm
              simpa [← map_inv] using h1
            change Equiv.Perm.sumCongrHom _ _ (Equiv.Perm.sumCongrHom _ _ ((1 : Equiv.Perm (Fin p)), (1 : Equiv.Perm (Fin q))), ρ⁻¹) =
              (σ' * Equiv.Perm.sumCongrHom _ _ (τ⁻¹, 1))⁻¹ * γ
            rw [mul_inv_rev, mul_assoc, hγ', ← map_inv, ← map_mul]
            simp
        · intro t _
          induction t using Quotient.inductionOn' with
          | h τ =>
            let γ : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) :=
              σ' * Equiv.Perm.sumCongrHom (Fin p ⊕ Fin q) (Fin r) (τ, 1)
            rw [AlternatingMap.domCoprod.summand_mk'']
            change ((Equiv.Perm.sign σ' : ℤ) : ℤ) •
                ((LinearMap.mul' F F)
                  (Equiv.Perm.sign τ •
                    (a (fun i => (v ∘ finSumFinEquiv) (σ (.inl (finSumFinEquiv (τ (.inl i)))))) ⊗ₜ[F]
                     b (fun j => (v ∘ finSumFinEquiv) (σ (.inl (finSumFinEquiv (τ (.inr j)))))))) *
                  c (fun k => (v ∘ finSumFinEquiv) (σ (.inr k)))) =
              TL (Quotient.mk'' γ)
            have hsign : Equiv.Perm.sign γ = Equiv.Perm.sign σ' * Equiv.Perm.sign τ := by
              simp [γ, Equiv.Perm.sumCongrHom_apply]
            have h1 : (fun i => (v ∘ finSumFinEquiv) (σ (.inl (finSumFinEquiv (τ (.inl i)))))) =
                (fun i => wL (γ (.inl (.inl i)))) := by
              ext i; simp [γ, wL, σ', eL, Equiv.Perm.sumCongrHom_apply]
            have h2 : (fun j => (v ∘ finSumFinEquiv) (σ (.inl (finSumFinEquiv (τ (.inr j)))))) =
                (fun j => wL (γ (.inl (.inr j)))) := by
              ext j; simp [γ, wL, σ', eL, Equiv.Perm.sumCongrHom_apply]
            have h3 : (fun k => (v ∘ finSumFinEquiv) (σ (.inr k))) =
                (fun k => wL (γ (.inr k))) := by
              ext k; simp [γ, wL, σ', eL, Equiv.Perm.sumCongrHom_apply]
            simp only [TL, Quotient.liftOn'_mk'', hsign, Units.smul_def, map_zsmul,
              LinearMap.mul'_apply]
            simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul, h1, h2, h3]
            ring
    have hRHS : altMul a (altMul b c) (v ∘ (finCongr (add_assoc p q r)).symm) =
        ∑ u : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ LR, TR u := by
      let projR : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ LR →
          Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ KR :=
        Quotient.map' id (fun _ _ h => by
          rw [QuotientGroup.leftRel_apply] at h ⊢
          exact hLRKR h)
      have hfib : ∑ u : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ LR, TR u =
          ∑ s : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ KR,
            ∑ u ∈ Finset.univ.filter (fun u => projR u = s), TR u :=
        (Finset.sum_fiberwise_of_maps_to (g := projR) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _) TR).symm
      rw [hfib]
      let eqK : Equiv.Perm.ModSumCongr (Fin p) (Fin (q + r)) ≃
          Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ KR :=
        Equiv.ofBijective
          (Quotient.map' (fun σ => eR.symm.permCongr σ) (fun σ₁ σ₂ h => by
            rw [QuotientGroup.leftRel_apply] at h ⊢
            obtain ⟨⟨s1, s2⟩, hs⟩ := h
            refine ⟨(s1, finSumFinEquiv.symm.permCongr s2), ?_⟩
            rw [hinv]
            ext x
            have hx := Equiv.congr_fun hs (eR x)
            rcases x with i | (j | k) <;>
              simpa [eR, Equiv.Perm.sumCongrHom_apply] using
                (congrArg eR.symm hx)))
          ⟨fun x y hxy => by
            induction x using Quotient.inductionOn' with
            | h σ₁ =>
              induction y using Quotient.inductionOn' with
              | h σ₂ =>
                rw [Quotient.map'_mk'', Quotient.map'_mk'', Quotient.eq'',
                  QuotientGroup.leftRel_apply] at hxy
                rw [Quotient.eq'', QuotientGroup.leftRel_apply]
                obtain ⟨⟨s1, s2⟩, hs⟩ := hxy
                rw [hinv] at hs
                refine ⟨(s1, finSumFinEquiv.permCongr s2), ?_⟩
                ext x
                have hx := Equiv.congr_fun hs (eR.symm x)
                rcases x with i | jk <;>
                  simpa [eR, Equiv.Perm.sumCongrHom_apply] using
                    (congrArg eR hx)
          , fun y => by
            induction y using Quotient.inductionOn' with
            | h σ =>
              refine ⟨Quotient.mk'' (eR.permCongr σ), ?_⟩
              change Quotient.mk'' (eR.symm.permCongr (eR.permCongr σ)) = Quotient.mk'' σ
              congr 1; ext x; simp⟩
      simp only [altMul, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
        AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
      refine Fintype.sum_equiv eqK _ _ (fun s => ?_)
      induction s using Quotient.inductionOn' with
      | h σ =>
        let σ' : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) := eR.symm.permCongr σ
        change (LinearMap.mul' F F)
            (AlternatingMap.domCoprod.summand a (altMul b c) (Quotient.mk'' σ)
              ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv)) =
          ∑ u ∈ Finset.univ.filter (fun u => projR u = Quotient.mk'' σ'), TR u
        have hsignσ : Equiv.Perm.sign σ = Equiv.Perm.sign σ' := by
          simp [σ', Equiv.Perm.sign_permCongr]
        rw [AlternatingMap.domCoprod.summand_mk'']
        change (LinearMap.mul' F F)
            (Equiv.Perm.sign σ •
              (a (fun i => ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv) (σ (.inl i))) ⊗ₜ[F]
                altMul b c (fun jk => ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv) (σ (.inr jk))))) = _
        rw [hsignσ, Units.smul_def, map_zsmul, LinearMap.mul'_apply]
        simp only [altMul, AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
          AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum, Finset.mul_sum,
          Finset.smul_sum]
        let fibMap : Equiv.Perm.ModSumCongr (Fin q) (Fin r) →
            Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ LR :=
          fun t => Quotient.liftOn' t
            (fun τ => Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (1, τ)))
            (fun τ₁ τ₂ h => by
              rw [QuotientGroup.leftRel_apply] at h
              obtain ⟨⟨sq, sr⟩, hτ⟩ := h
              rw [Quotient.eq'', QuotientGroup.leftRel_apply]
              refine ⟨(1, (sq, sr)), ?_⟩
              have hτ' : Equiv.Perm.sumCongrHom _ _ (sq, sr) = τ₁⁻¹ * τ₂ := hτ
              change Equiv.Perm.sumCongrHom _ _ ((1 : Equiv.Perm (Fin p)), Equiv.Perm.sumCongrHom _ _ (sq, sr)) =
                (σ' * Equiv.Perm.sumCongrHom _ _ (1, τ₁))⁻¹ * (σ' * Equiv.Perm.sumCongrHom _ _ (1, τ₂))
              rw [hτ', mul_inv_rev, mul_assoc, ← mul_assoc σ'⁻¹, inv_mul_cancel, one_mul,
                ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul])
        refine Finset.sum_nbij fibMap ?_ ?_ ?_ ?_
        · intro t _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          induction t using Quotient.inductionOn' with
          | h τ =>
            change Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (1, τ)) = Quotient.mk'' σ'
            rw [Quotient.eq'', QuotientGroup.leftRel_apply]
            exact ⟨(1, τ⁻¹), by simp [mul_assoc]⟩
        · intro t₁ _ t₂ _ ht
          induction t₁ using Quotient.inductionOn' with
          | h τ₁ =>
            induction t₂ using Quotient.inductionOn' with
            | h τ₂ =>
              change Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (1, τ₁)) =
                Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (1, τ₂)) at ht
              rw [Quotient.eq'', QuotientGroup.leftRel_apply] at ht
              rw [Quotient.eq'', QuotientGroup.leftRel_apply]
              obtain ⟨⟨sp, ⟨sq, sr⟩⟩, hEq⟩ := ht
              refine ⟨(sq, sr), ?_⟩
              ext x
              have hx := Equiv.congr_fun hEq (.inr x)
              simpa [φR, Equiv.Perm.sumCongrHom_apply, mul_assoc] using hx
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_filter] at hu
          obtain ⟨_, hu⟩ := hu
          induction u using Quotient.inductionOn' with
          | h γ =>
            change Quotient.mk'' γ = Quotient.mk'' σ' at hu
            rw [Quotient.eq'', QuotientGroup.leftRel_apply] at hu
            obtain ⟨⟨ρ, τ⟩, hγ⟩ := hu
            refine ⟨Quotient.mk'' τ⁻¹, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            change Quotient.mk'' (σ' * Equiv.Perm.sumCongrHom _ _ (1, τ⁻¹)) = Quotient.mk'' γ
            rw [Quotient.eq'', QuotientGroup.leftRel_apply]
            refine ⟨(ρ⁻¹, (1, 1)), ?_⟩
            have hγ' : σ'⁻¹ * γ = Equiv.Perm.sumCongrHom _ _ (ρ⁻¹, τ⁻¹) := by
              have h1 := congrArg Inv.inv hγ.symm
              simpa [← map_inv] using h1
            change Equiv.Perm.sumCongrHom _ _ (ρ⁻¹, Equiv.Perm.sumCongrHom _ _ ((1 : Equiv.Perm (Fin q)), (1 : Equiv.Perm (Fin r)))) =
              (σ' * Equiv.Perm.sumCongrHom _ _ (1, τ⁻¹))⁻¹ * γ
            rw [mul_inv_rev, mul_assoc, hγ', ← map_inv, ← map_mul]
            simp
        · intro t _
          induction t using Quotient.inductionOn' with
          | h τ =>
            let γ : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) :=
              σ' * Equiv.Perm.sumCongrHom (Fin p) (Fin q ⊕ Fin r) (1, τ)
            rw [AlternatingMap.domCoprod.summand_mk'']
            change ((Equiv.Perm.sign σ' : ℤ) : ℤ) •
                (a (fun i => ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv) (σ (.inl i))) *
                  (LinearMap.mul' F F)
                    (Equiv.Perm.sign τ •
                      (b (fun j => ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv) (σ (.inr (finSumFinEquiv (τ (.inl j)))))) ⊗ₜ[F]
                       c (fun k => ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv) (σ (.inr (finSumFinEquiv (τ (.inr k))))))))) =
              TR (Quotient.mk'' γ)
            have hsign : Equiv.Perm.sign γ = Equiv.Perm.sign σ' * Equiv.Perm.sign τ := by
              simp [γ, Equiv.Perm.sumCongrHom_apply]
            have h1 : (fun i => ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv) (σ (.inl i))) =
                (fun i => wR (γ (.inl i))) := by
              ext i; simp [γ, wR, σ', eR, Equiv.Perm.sumCongrHom_apply]
            have h2 : (fun j => ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv) (σ (.inr (finSumFinEquiv (τ (.inl j)))))) =
                (fun j => wR (γ (.inr (.inl j)))) := by
              ext j; simp [γ, wR, σ', eR, Equiv.Perm.sumCongrHom_apply]
            have h3 : (fun k => ((v ∘ (finCongr (add_assoc p q r)).symm) ∘ finSumFinEquiv) (σ (.inr (finSumFinEquiv (τ (.inr k)))))) =
                (fun k => wR (γ (.inr (.inr k)))) := by
              ext k; simp [γ, wR, σ', eR, Equiv.Perm.sumCongrHom_apply]
            simp only [TR, Quotient.liftOn'_mk'', hsign, Units.smul_def, map_zsmul,
              LinearMap.mul'_apply]
            simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul, h1, h2, h3]
            ring
    rw [hLHS, hRHS]
    let eqLR : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r) ⧸ LL ≃
        Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)) ⧸ LR :=
      Equiv.ofBijective
        (Quotient.map' (fun σ => eAssoc.permCongr σ) (fun σ₁ σ₂ h => by
          rw [QuotientGroup.leftRel_apply] at h ⊢
          obtain ⟨⟨⟨sp, sq⟩, sr⟩, hs⟩ := h
          refine ⟨(sp, (sq, sr)), ?_⟩
          rw [hinv]
          ext x
          have hx := Equiv.congr_fun hs (eAssoc.symm x)
          rcases x with i | (j | k) <;>
            simpa [φL, φR, eAssoc, Equiv.Perm.sumCongrHom_apply] using
              (congrArg eAssoc hx)))
        ⟨fun x y hxy => by
          induction x using Quotient.inductionOn' with
          | h σ₁ =>
            induction y using Quotient.inductionOn' with
            | h σ₂ =>
              rw [Quotient.map'_mk'', Quotient.map'_mk'', Quotient.eq'',
                QuotientGroup.leftRel_apply] at hxy
              rw [Quotient.eq'', QuotientGroup.leftRel_apply]
              obtain ⟨⟨sp, ⟨sq, sr⟩⟩, hs⟩ := hxy
              rw [hinv] at hs
              refine ⟨((sp, sq), sr), ?_⟩
              ext x
              have hx := Equiv.congr_fun hs (eAssoc x)
              rcases x with (i | j) | k <;>
                simpa [φL, φR, eAssoc, Equiv.Perm.sumCongrHom_apply] using
                  (congrArg eAssoc.symm hx)
        , fun y => by
          induction y using Quotient.inductionOn' with
          | h σ =>
            refine ⟨Quotient.mk'' (eAssoc.symm.permCongr σ), ?_⟩
            change Quotient.mk'' (eAssoc.permCongr (eAssoc.symm.permCongr σ)) = Quotient.mk'' σ
            congr 1; ext x; simp⟩
    refine Fintype.sum_equiv eqLR _ _ (fun u => ?_)
    induction u using Quotient.inductionOn' with
    | h σ =>
      change TL (Quotient.mk'' σ) = TR (Quotient.mk'' (eAssoc.permCongr σ))
      simp only [TL, TR, Quotient.liftOn'_mk'', Equiv.Perm.sign_permCongr]
      congr 1
      have h1 : (fun i => wR ((eAssoc.permCongr σ) (.inl i))) =
          (fun i => wL (σ (.inl (.inl i)))) := by
        ext i; simpa [eAssoc] using hw (σ (.inl (.inl i)))
      have h2 : (fun j => wR ((eAssoc.permCongr σ) (.inr (.inl j)))) =
          (fun j => wL (σ (.inl (.inr j)))) := by
        ext j; simpa [eAssoc] using hw (σ (.inl (.inr j)))
      have h3 : (fun k => wR ((eAssoc.permCongr σ) (.inr (.inr k)))) =
          (fun k => wL (σ (.inr k))) := by
        ext k; simpa [eAssoc] using hw (σ (.inr k))
      rw [h1, h2, h3]
  natCast n := (n : ℕ) • altOne F V
  natCast_zero := zero_smul ℕ _
  natCast_succ n := succ_nsmul _ n
  intCast n := (n : ℤ) • altOne F V
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

noncomputable instance instGAlgebraAlt (F V : Type) [CommRing F] [AddCommGroup V] [Module F V] :
    DirectSum.GAlgebra F (AltComponent F V) where
  toFun :=
    { toFun := fun r => r • altOne F V
      map_zero' := zero_smul F _
      map_add' := fun r s => add_smul r s _ }
  map_one := one_smul F _
  map_mul r s := by
    refine Sigma.ext (zero_add 0).symm ?_
    have h : altMul (r • altOne F V) (s • altOne F V) = (r * s) • altOne F V := by
      have h1 : altMul (altOne F V) (altOne F V) = altOne F V := by
        have h' := (instGRingAlt F V).one_mul ⟨0, altOne F V⟩
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
      ext v
      have hsmul : ∀ (c d : F) (x : AltComponent F V 0) (y : AltComponent F V 0),
          altMul (c • x) (d • y) = (c * d) • altMul x y := by
        intro c d x y; ext u
        change (LinearMap.mul' F F) (AlternatingMap.domCoprod' ((c • x) ⊗ₜ[F] (d • y)) _) =
          (c * d) * (LinearMap.mul' F F) (AlternatingMap.domCoprod' (x ⊗ₜ[F] y) _)
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
          AlternatingMap.smul_apply, AlternatingMap.smul_apply, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [hsmul, h1]
    exact heq_of_eq h.symm
  commutes r := by
    rintro ⟨n, a⟩
    have hsmulL : altMul (r • altOne F V) a = r • altMul (altOne F V) a := by
      ext u
      change (LinearMap.mul' F F) (AlternatingMap.domCoprod' ((r • altOne F V) ⊗ₜ[F] a) _) =
        r * (LinearMap.mul' F F) (AlternatingMap.domCoprod' (altOne F V ⊗ₜ[F] a) _)
      rw [← TensorProduct.smul_tmul', map_smul, AlternatingMap.smul_apply, map_smul, smul_eq_mul]
    have hsmulR : altMul a (r • altOne F V) = r • altMul a (altOne F V) := by
      ext u
      change (LinearMap.mul' F F) (AlternatingMap.domCoprod' (a ⊗ₜ[F] (r • altOne F V)) _) =
        r * (LinearMap.mul' F F) (AlternatingMap.domCoprod' (a ⊗ₜ[F] altOne F V) _)
      rw [TensorProduct.tmul_smul, map_smul, AlternatingMap.smul_apply, map_smul, smul_eq_mul]
    have h1 : GradedMonoid.mk (0 + n) (altMul (altOne F V) a) = GradedMonoid.mk n a :=
      (instGRingAlt F V).one_mul ⟨n, a⟩
    have h2 : GradedMonoid.mk (n + 0) (altMul a (altOne F V)) = GradedMonoid.mk n a :=
      (instGRingAlt F V).mul_one ⟨n, a⟩
    change GradedMonoid.mk (0 + n) (altMul (r • altOne F V) a) =
      GradedMonoid.mk (n + 0) (altMul a (r • altOne F V))
    rw [hsmulL, hsmulR]
    change r • GradedMonoid.mk (0 + n) (altMul (altOne F V) a) =
      r • GradedMonoid.mk (n + 0) (altMul a (altOne F V))
    rw [h1, h2]
  smul_def r := by
    rintro ⟨n, a⟩
    have hsmulL : altMul (r • altOne F V) a = r • altMul (altOne F V) a := by
      ext u
      change (LinearMap.mul' F F) (AlternatingMap.domCoprod' ((r • altOne F V) ⊗ₜ[F] a) _) =
        r * (LinearMap.mul' F F) (AlternatingMap.domCoprod' (altOne F V ⊗ₜ[F] a) _)
      rw [← TensorProduct.smul_tmul', map_smul, AlternatingMap.smul_apply, map_smul, smul_eq_mul]
    have h1 : GradedMonoid.mk (0 + n) (altMul (altOne F V) a) = GradedMonoid.mk n a :=
      (instGRingAlt F V).one_mul ⟨n, a⟩
    change r • GradedMonoid.mk n a = GradedMonoid.mk (0 + n) (altMul (r • altOne F V) a)
    rw [hsmulL]
    change r • GradedMonoid.mk n a = r • GradedMonoid.mk (0 + n) (altMul (altOne F V) a)
    rw [h1]

/-- The graded `F`-algebra `⨁_n Alt^n_F(V, F)` of alternating multilinear forms on `V`. -/
abbrev AltAlg (F V : Type) [CommRing F] [AddCommGroup V] [Module F V] : Type :=
  ⨁ n : ℕ, AltComponent F V n

/-- Main theorem for MathOverflow 490678: for any perfect field `k` and the function field
`F = k(x_0, x_1, ...)` of countably infinite transcendence degree over `k`, the Hochschild
cohomology algebra `HH^*(F, F) = ⨁_n Ext^n_{F ⊗_k F}(F, F)` is isomorphic as a graded
`F`-algebra to the algebra `⨁_n Alt^n_F(Ω^1_{F/k}, F)` of alternating multilinear forms on
Kaehler differentials with the shuffle exterior product, and `HH^*(F, F)` contains a
non-nilpotent element of positive degree (`x 0 = 0`) if and only if `CharZero k`. -/
theorem main :
    ∀ (k : Type) [Field k] [PerfectField k],
      let F := FunctionFieldInf k
      (∃ e : HH k F ≃ₐ[F] AltAlg F (KaehlerDifferential k F),
        ∀ (n : ℕ) (x : HHComponent k F n),
          ∃ y : AltComponent F (KaehlerDifferential k F) n,
            e (DirectSum.of (HHComponent k F) n x) =
              DirectSum.of (AltComponent F (KaehlerDifferential k F)) n y) ∧
      ((∃ x : HH k F, x 0 = 0 ∧ ¬ IsNilpotent x) ↔ CharZero k) := by
  sorry

end OMA.S_mo_490678
