import OMAStatements.S_mo_476738

/-!
# Proof of the algebraic Picard-moduli obstruction for MathOverflow 476738

Complete Lean 4 proof of the algebraic obstruction observed by @alecdibble (note #1694933)
to interpolating between the de Rham moduli (`E^natural`, universal vector extension of an
elliptic curve) and the Betti moduli (`(G_m)^2`) by a flat finite-type scheme over a complete
DVR or over `A^1_k`:

1. `OMAProofA`: smoothness of `E^natural -> Spec k`, `Gamma(E^natural, O) = k` via explicit
   Catalan-like Laurent series expansion and formal residue obstruction, nonconstancy and
   integrality of `(G_m)^2_L`, and existence of a `k`-point on `E^natural`.
2. `OMAProofB`: general complete-DVR global-section rigidity theorem (lifting a smooth `k`-point
   via `Algebra.IsSmoothAt.of_formallySmooth_fiber` and `IsAdicComplete` formal-smoothness lifting,
   integrality descent from flat generic fiber, uniformizer divisibility via flat affine base
   change, Krull intersection theorem, and qcqs flat base change of global sections).
3. `OMAProofCD`: transport to the complete-DVR obstruction and reduction of the `A^1_k` case to
   `PowerSeries k` via base change and tensor-product overfield construction.
-/

universe u

namespace OMAProofA

open OMA.S_mo_476738 AlgebraicGeometry CategoryTheory Limits

/-! ### Part A.1: Torus `(G_m)^2` -/

lemma torus2_isDomain (L : Type u) [Field L] : IsDomain (Torus2Ring L) := by
  have hne : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : L))) h
    simp at h0
  have hle : Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L) ≤
      nonZeroDivisors (MvPolynomial (Fin 2) L) := by
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n hne
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _ hle

lemma torus2_isIntegral (L : Type u) [Field L] : IsIntegral (torus2 L) := by
  have : IsDomain (Torus2Ring L) := torus2_isDomain L
  change IsIntegral (Spec (.of (Torus2Ring L)))
  infer_instance

lemma torus2_not_surjective (L : Type u) [Field L] :
    ¬ Function.Surjective (torus2Hom L).appTop := by
  intro hsurj
  have hne : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L) ≠ 0 := by
    intro h
    have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : L))) h
    simp at h0
  have hle : Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L) ≤
      nonZeroDivisors (MvPolynomial (Fin 2) L) := by
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero n hne
  have hsurj' : Function.Surjective (algebraMap L (Torus2Ring L)) := by
    intro r
    obtain ⟨c, hc⟩ := hsurj ((Scheme.ΓSpecIso (.of (Torus2Ring L))).inv r)
    refine ⟨(Scheme.ΓSpecIso (.of L)).hom c, ?_⟩
    have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap L (Torus2Ring L)))
    have h1 := congrArg (fun f => f c) hnat
    change algebraMap L (Torus2Ring L) ((Scheme.ΓSpecIso (.of L)).hom c) = r
    have h2 : (Scheme.ΓSpecIso (.of (Torus2Ring L))).hom ((torus2Hom L).appTop c) = r := by
      rw [hc]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of (Torus2Ring L))).inv_hom_id r
    exact h1.symm.trans h2
  obtain ⟨c, hc⟩ := hsurj' (algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.X 0))
  have hc' : algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.C c) =
      algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.X 0) := by
    simpa [IsScalarTower.algebraMap_apply L (MvPolynomial (Fin 2) L) (Torus2Ring L)] using hc
  have hpoly : (MvPolynomial.C c : MvPolynomial (Fin 2) L) = MvPolynomial.X 0 :=
    IsLocalization.injective (Torus2Ring L) hle hc'
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : L))) hpoly
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (1 : L))) hpoly
  simp at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

/-! ### Part A.2: Smoothness and `k`-point of `E^natural` -/

lemma uveChart0Ring_finitePresentation (k : Type u) [CommRing k] :
    Algebra.FinitePresentation k (UveChart0Ring k) := by
  have : Algebra.FinitePresentation k (MvPolynomial (Fin 3) k) := inferInstance
  exact Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)

lemma uveChart1Ring_finitePresentation (k : Type u) [CommRing k] :
    Algebra.FinitePresentation k (UveChart1Ring k) := by
  have : Algebra.FinitePresentation k (MvPolynomial (Fin 3) k) := inferInstance
  exact Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)

lemma uveChart0Ring_formallySmooth (k : Type u) [Field k] [CharZero k] :
    Algebra.FormallySmooth k (UveChart0Ring k) := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI g
  obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (g (uveX k))
  obtain ⟨b0, hb0⟩ := Ideal.Quotient.mk_surjective (g (uveY k))
  obtain ⟨c0, hc0⟩ := Ideal.Quotient.mk_surjective (g (uveZ0 k))
  let eps : B := b0 ^ 2 - a0 ^ 3 + a0
  have heps_mem : eps ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk I (b0 ^ 2 - a0 ^ 3 + a0) = 0
    rw [map_add, map_sub, map_pow, map_pow, ha0, hb0]
    have hrel : uveY k ^ 2 - uveX k ^ 3 + uveX k = 0 := by
      change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    simpa only [map_add, map_sub, map_pow, map_zero] using congrArg g hrel
  have heps2 : eps * eps = 0 := by
    have hmem : eps * eps ∈ I ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul heps_mem heps_mem
    rw [hI] at hmem
    exact Ideal.mem_bot.mp hmem
  let inv2 : B := algebraMap k B (2 : k)⁻¹
  have h2inv : (2 : B) * inv2 = 1 := by
    have h : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    dsimp [inv2]
    rw [← map_ofNat (algebraMap k B) 2, ← map_mul, h, map_one]
  let a : B := a0 - inv2 * (2 - 3 * a0 ^ 2) * eps
  let b : B := b0 + 9 * inv2 * inv2 * a0 * b0 * eps
  have hrelB : b ^ 2 - a ^ 3 + a = 0 := by
    have h1 : b ^ 2 - a ^ 3 + a =
        eps * (1 - inv2 * (2 - 3 * a0 ^ 2) * (1 - 3 * a0 ^ 2) + 18 * inv2 * inv2 * a0 * b0 ^ 2) +
        (eps * eps) * (81 * inv2 ^ 4 * a0 ^ 2 * b0 ^ 2 - 3 * a0 * inv2 ^ 2 * (2 - 3 * a0 ^ 2) ^ 2 +
          inv2 ^ 3 * (2 - 3 * a0 ^ 2) ^ 3 * eps) := by
      dsimp [a, b, eps]
      ring
    have h2' : 4 * (1 - inv2 * (2 - 3 * a0 ^ 2) * (1 - 3 * a0 ^ 2) + 18 * inv2 * inv2 * a0 * b0 ^ 2) =
        18 * a0 * eps := by
      dsimp [eps]
      linear_combination
        (-(2 - 3 * a0 ^ 2) * (1 - 3 * a0 ^ 2) * 2 + 18 * a0 * b0 ^ 2 * (1 + 2 * inv2)) * h2inv
    have h2'' : 1 - inv2 * (2 - 3 * a0 ^ 2) * (1 - 3 * a0 ^ 2) + 18 * inv2 * inv2 * a0 * b0 ^ 2 =
        18 * inv2 * inv2 * a0 * eps := by
      calc 1 - inv2 * (2 - 3 * a0 ^ 2) * (1 - 3 * a0 ^ 2) + 18 * inv2 * inv2 * a0 * b0 ^ 2
          = (2 * inv2) * (2 * inv2) * (1 - inv2 * (2 - 3 * a0 ^ 2) * (1 - 3 * a0 ^ 2) +
              18 * inv2 * inv2 * a0 * b0 ^ 2) := by rw [h2inv, one_mul, one_mul]
        _ = inv2 * inv2 * (4 * (1 - inv2 * (2 - 3 * a0 ^ 2) * (1 - 3 * a0 ^ 2) +
              18 * inv2 * inv2 * a0 * b0 ^ 2)) := by ring
        _ = inv2 * inv2 * (18 * a0 * eps) := by rw [h2']
        _ = 18 * inv2 * inv2 * a0 * eps := by ring
    rw [h1, h2'', heps2]
    linear_combination 18 * inv2 * inv2 * a0 * heps2
  let f : UveChart0Ring k →ₐ[k] B :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![a, b, c0]) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_add, map_sub, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hrelB, zero_mul])
  refine ⟨f, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change Ideal.Quotient.mk I (f (uveX k)) = g (uveX k)
    have hf : f (uveX k) = a := by
      change (MvPolynomial.aeval ![a, b, c0]) (MvPolynomial.X 0) = a
      simp
    rw [hf]
    dsimp [a]
    rw [map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr heps_mem, mul_zero, sub_zero, ha0]
  · change Ideal.Quotient.mk I (f (uveY k)) = g (uveY k)
    have hf : f (uveY k) = b := by
      change (MvPolynomial.aeval ![a, b, c0]) (MvPolynomial.X 1) = b
      simp
    rw [hf]
    dsimp [b]
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr heps_mem, mul_zero, add_zero, hb0]
  · change Ideal.Quotient.mk I (f (uveZ0 k)) = g (uveZ0 k)
    have hf : f (uveZ0 k) = c0 := by
      change (MvPolynomial.aeval ![a, b, c0]) (MvPolynomial.X 2) = c0
      simp
    rw [hf, hc0]

lemma uveChart1Ring_formallySmooth (k : Type u) [CommRing k] :
    Algebra.FormallySmooth k (UveChart1Ring k) := by
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro B _ _ I hI g
  obtain ⟨u0, hu0⟩ := Ideal.Quotient.mk_surjective (g (uveU k))
  obtain ⟨w0, hw0⟩ := Ideal.Quotient.mk_surjective (g (uveW k))
  obtain ⟨c0, hc0⟩ := Ideal.Quotient.mk_surjective (g (uveZ1 k))
  let eps : B := u0 ^ 3 - u0 * w0 ^ 2 - w0
  have heps_mem : eps ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk I (u0 ^ 3 - u0 * w0 ^ 2 - w0) = 0
    rw [map_sub, map_sub, map_mul, map_pow, map_pow, hu0, hw0]
    have hrel : uveU k ^ 3 - uveU k * uveW k ^ 2 - uveW k = 0 := by
      change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    simpa only [map_sub, map_mul, map_pow, map_zero] using congrArg g hrel
  have heps2 : eps * eps = 0 := by
    have hmem : eps * eps ∈ I ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul heps_mem heps_mem
    rw [hI] at hmem
    exact Ideal.mem_bot.mp hmem
  let u : B := u0 + u0 ^ 2 * eps
  let w : B := w0 + (u0 * w0 + 1) * eps
  have hrelB : u ^ 3 - u * w ^ 2 - w = 0 := by
    have hcalc : u ^ 3 - u * w ^ 2 - w =
        (eps * eps) * (3 * u0 + 3 * u0 ^ 5 - u0 * (u0 * w0 + 1) ^ 2 -
          2 * u0 ^ 2 * w0 * (u0 * w0 + 1) +
          (u0 ^ 6 - u0 ^ 2 * (u0 * w0 + 1) ^ 2) * eps) := by
      dsimp [u, w, eps]
      ring
    rw [hcalc, heps2, zero_mul]
  let f : UveChart1Ring k →ₐ[k] B :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![u, w, c0]) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_sub, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hrelB, zero_mul])
  refine ⟨f, ?_⟩
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · change Ideal.Quotient.mk I (f (uveU k)) = g (uveU k)
    have hf : f (uveU k) = u := by
      change (MvPolynomial.aeval ![u, w, c0]) (MvPolynomial.X 0) = u
      simp
    rw [hf]
    dsimp [u]
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr heps_mem, mul_zero, add_zero, hu0]
  · change Ideal.Quotient.mk I (f (uveW k)) = g (uveW k)
    have hf : f (uveW k) = w := by
      change (MvPolynomial.aeval ![u, w, c0]) (MvPolynomial.X 1) = w
      simp
    rw [hf]
    dsimp [w]
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr heps_mem, mul_zero, add_zero, hw0]
  · change Ideal.Quotient.mk I (f (uveZ1 k)) = g (uveZ1 k)
    have hf : f (uveZ1 k) = c0 := by
      change (MvPolynomial.aeval ![u, w, c0]) (MvPolynomial.X 2) = c0
      simp
    rw [hf, hc0]

lemma uve_smooth (k : Type u) [Field k] [CharZero k] :
    Smooth (universalVectorExtensionHom k) := by
  have : Algebra.Smooth k (UveChart0Ring k) :=
    ⟨uveChart0Ring_formallySmooth k, uveChart0Ring_finitePresentation k⟩
  have : Algebra.Smooth k (UveChart1Ring k) :=
    ⟨uveChart1Ring_formallySmooth k, uveChart1Ring_finitePresentation k⟩
  have h0 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (UveChart0Ring k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have h1 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (UveChart1Ring k)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hopen : Smooth (uveGlueLeft k) := by
    rw [uveGlueLeft, HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact RingHom.smooth_algebraMap.mpr inferInstance
  let 𝒰 : (universalVectorExtension k).OpenCover :=
    Scheme.IsLocallyDirected.openCover (span (uveGlueLeft k) (uveGlueRight k))
  have : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun i => by
    rcases i with (_ | _ | _) <;> exact inferInstanceAs (IsAffine (Spec _))
  refine HasRingHomProperty.of_source_openCover (P := @Smooth.{u}) 𝒰 fun i => ?_
  have hsm : Smooth (𝒰.f i ≫ universalVectorExtensionHom k) := by
    rcases i with (_ | _ | _)
    · have hcomm : (𝒰.f .zero : Spec (CommRingCat.of (UveOverlap0Ring k)) ⟶ universalVectorExtension k) =
          uveGlueLeft k ≫ Limits.pushout.inl (uveGlueLeft k) (uveGlueRight k) :=
        (colimit.w (span (uveGlueLeft k) (uveGlueRight k)) WalkingSpan.Hom.fst).symm
      have h2 : (uveGlueLeft k ≫ Limits.pushout.inl (uveGlueLeft k) (uveGlueRight k)) ≫
            universalVectorExtensionHom k =
          uveGlueLeft k ≫ Spec.map (CommRingCat.ofHom (algebraMap k (UveChart0Ring k))) := by
        unfold universalVectorExtensionHom
        rw [Category.assoc, Limits.pushout.inl_desc]
      have heq : (𝒰.f .zero : Spec (CommRingCat.of (UveOverlap0Ring k)) ⟶ universalVectorExtension k) ≫
            universalVectorExtensionHom k =
          uveGlueLeft k ≫ Spec.map (CommRingCat.ofHom (algebraMap k (UveChart0Ring k))) :=
        Eq.trans (congrArg (fun (g : Spec (CommRingCat.of (UveOverlap0Ring k)) ⟶ universalVectorExtension k) =>
          g ≫ universalVectorExtensionHom k) hcomm) h2
      change Smooth ((𝒰.f .zero : Spec (CommRingCat.of (UveOverlap0Ring k)) ⟶ universalVectorExtension k) ≫
        universalVectorExtensionHom k)
      rw [heq]
      exact MorphismProperty.comp_mem @Smooth _ _ hopen h0
    · have heq : 𝒰.f .left ≫ universalVectorExtensionHom k =
          Spec.map (CommRingCat.ofHom (algebraMap k (UveChart0Ring k))) := by
        unfold universalVectorExtensionHom
        change Limits.pushout.inl (uveGlueLeft k) (uveGlueRight k) ≫ _ = _
        exact Limits.pushout.inl_desc _ _ _
      rw [heq]
      exact h0
    · have heq : 𝒰.f .right ≫ universalVectorExtensionHom k =
          Spec.map (CommRingCat.ofHom (algebraMap k (UveChart1Ring k))) := by
        unfold universalVectorExtensionHom
        change Limits.pushout.inr (uveGlueLeft k) (uveGlueRight k) ≫ _ = _
        exact Limits.pushout.inr_desc _ _ _
      rw [heq]
      exact h1
  exact HasRingHomProperty.appTop (P := @Smooth.{u}) _ hsm

lemma uve_has_k_point (k : Type u) [CommRing k] :
    ∃ x₀ : Spec (.of k) ⟶ universalVectorExtension k,
      x₀ ≫ universalVectorExtensionHom k = 𝟙 (Spec (.of k)) := by
  let pt0 : UveChart0Ring k →+* k :=
    Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom (RingHom.id k) ![0, 0, 0]) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp)
  refine ⟨Spec.map (CommRingCat.ofHom pt0) ≫ Limits.pushout.inl (uveGlueLeft k) (uveGlueRight k), ?_⟩
  unfold universalVectorExtension universalVectorExtensionHom
  rw [Category.assoc, Limits.pushout.inl_desc, ← Spec.map_comp]
  have hid : CommRingCat.ofHom (algebraMap k (UveChart0Ring k)) ≫ CommRingCat.ofHom pt0 =
      𝟙 (CommRingCat.of k) := by
    apply CommRingCat.hom_ext
    ext c
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.comp_apply,
      RingHom.id_apply]
    change pt0 (Ideal.Quotient.mk _ (MvPolynomial.C c)) = c
    simp [pt0]
  rw [hid, Spec.map_id]

/-! ### Part A.3: Global sections of `E^natural` are constant (`Gamma(E^natural, O) = k`) -/

noncomputable def catalanWSeq (k : Type u) [CommRing k] : ℕ → k
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | n + 4 => - ∑ i ∈ (Finset.range (n + 4)).attach,
      catalanWSeq k i.1 * catalanWSeq k (n + 3 - i.1)
termination_by n => n
decreasing_by
  · exact Finset.mem_range.mp i.2
  · have hi := Finset.mem_range.mp i.2; omega

lemma catalanWSeq_succ4 (k : Type u) [CommRing k] (n : ℕ) :
    catalanWSeq k (n + 4) = - ∑ i ∈ Finset.range (n + 4),
      catalanWSeq k i * catalanWSeq k (n + 3 - i) := by
  rw [catalanWSeq, Finset.sum_attach (Finset.range (n + 4))
    (fun i => catalanWSeq k i * catalanWSeq k (n + 3 - i))]

lemma catalanWSeq_even (k : Type u) [CommRing k] : ∀ n : ℕ, Even n → catalanWSeq k n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hev
    match n with
    | 0 => rw [catalanWSeq]
    | 1 => exact absurd hev (by decide)
    | 2 => rw [catalanWSeq]
    | 3 => exact absurd hev (by decide)
    | m + 4 =>
      rw [catalanWSeq_succ4, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hilt : i < m + 4 := Finset.mem_range.mp hi
      by_cases hie : Even i
      · rw [ih i hilt hie, zero_mul]
      · have hje : Even (m + 3 - i) := by
          obtain ⟨r, hr⟩ := hev
          rw [Nat.not_even_iff_odd] at hie
          obtain ⟨s, hs⟩ := hie
          refine ⟨r - s - 1, ?_⟩
          omega
        rw [ih (m + 3 - i) (by omega) hje, mul_zero]

noncomputable def catalanW (k : Type u) [CommRing k] : PowerSeries k :=
  PowerSeries.mk (catalanWSeq k)

noncomputable def catalanU (k : Type u) [CommRing k] : PowerSeries k :=
  PowerSeries.mk (fun n => catalanWSeq k (n + 3))

lemma catalanW_eq_X3_mul_U (k : Type u) [CommRing k] :
    catalanW k = PowerSeries.X ^ 3 * catalanU k := by
  ext n
  match n with
  | 0 => simp [catalanW, catalanWSeq, PowerSeries.coeff_X_pow_mul']
  | 1 => simp [catalanW, catalanWSeq, PowerSeries.coeff_X_pow_mul']
  | 2 => simp [catalanW, catalanWSeq, PowerSeries.coeff_X_pow_mul']
  | m + 3 => simp [catalanW, catalanU, PowerSeries.coeff_X_pow_mul']

lemma catalanU_isUnit (k : Type u) [CommRing k] : IsUnit (catalanU k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (catalanU k) = 1 := by
    simp [catalanU, catalanWSeq]
  rw [h]
  exact isUnit_one

lemma catalanW_relation (k : Type u) [CommRing k] :
    catalanW k + PowerSeries.X * catalanW k ^ 2 = PowerSeries.X ^ 3 := by
  ext n
  rw [map_add, sq]
  match n with
  | 0 =>
    simp [catalanW, catalanWSeq, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_X_pow]
  | 1 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (catalanW k) * PowerSeries.coeff b (catalanW k))]
    simp [catalanW, catalanWSeq, PowerSeries.coeff_X_pow]
  | 2 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (catalanW k) * PowerSeries.coeff b (catalanW k))]
    simp [catalanW, catalanWSeq, Finset.sum_range_succ, PowerSeries.coeff_X_pow]
  | 3 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (catalanW k) * PowerSeries.coeff b (catalanW k))]
    simp [catalanW, catalanWSeq, Finset.sum_range_succ, PowerSeries.coeff_X_pow]
  | m + 4 =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (catalanW k) * PowerSeries.coeff b (catalanW k)),
      PowerSeries.coeff_X_pow, if_neg (by omega)]
    simp only [catalanW, PowerSeries.coeff_mk]
    rw [catalanWSeq_succ4]
    ring

noncomputable def UinvP (k : Type u) [CommRing k] : PowerSeries k :=
  ((catalanU_isUnit k).unit⁻¹ : (PowerSeries k)ˣ)

lemma catalanU_mul_UinvP (k : Type u) [CommRing k] :
    catalanU k * UinvP k = 1 :=
  (catalanU_isUnit k).mul_val_inv

lemma constantCoeff_UinvP (k : Type u) [CommRing k] :
    PowerSeries.constantCoeff (UinvP k) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (catalanU_mul_UinvP k)
  rw [map_mul, map_one] at h
  have hu : PowerSeries.constantCoeff (catalanU k) = 1 := by simp [catalanU, catalanWSeq]
  rw [hu, one_mul] at h
  exact h

noncomputable def denP (k : Type u) [CommRing k] : PowerSeries k :=
  1 + 2 * PowerSeries.X * catalanW k

lemma denP_isUnit (k : Type u) [CommRing k] : IsUnit (denP k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (denP k) = 1 := by simp [denP]
  rw [h]
  exact isUnit_one

noncomputable def omegaP (k : Type u) [CommRing k] : PowerSeries k :=
  ((denP_isUnit k).unit⁻¹ : (PowerSeries k)ˣ)

lemma denP_mul_omegaP (k : Type u) [CommRing k] :
    denP k * omegaP k = 1 :=
  (denP_isUnit k).mul_val_inv

lemma constantCoeff_omegaP (k : Type u) [CommRing k] :
    PowerSeries.constantCoeff (omegaP k) = 1 := by
  have h := congrArg PowerSeries.constantCoeff (denP_mul_omegaP k)
  rw [map_mul, map_one] at h
  have hd : PowerSeries.constantCoeff (denP k) = 1 := by simp [denP]
  rw [hd, one_mul] at h
  exact h

noncomputable def TL (k : Type u) [CommRing k] : LaurentSeries k :=
  HahnSeries.single 1 1

noncomputable def WL (k : Type u) [CommRing k] : LaurentSeries k :=
  HahnSeries.ofPowerSeries ℤ k (catalanW k)

noncomputable def UL (k : Type u) [CommRing k] : LaurentSeries k :=
  HahnSeries.ofPowerSeries ℤ k (catalanU k)

noncomputable def UinvL (k : Type u) [CommRing k] : LaurentSeries k :=
  HahnSeries.ofPowerSeries ℤ k (UinvP k)

noncomputable def omegaL (k : Type u) [CommRing k] : LaurentSeries k :=
  HahnSeries.ofPowerSeries ℤ k (omegaP k)

noncomputable def xL (k : Type u) [CommRing k] : LaurentSeries k :=
  HahnSeries.single (-2) 1 * UinvL k

noncomputable def yL (k : Type u) [CommRing k] : LaurentSeries k :=
  HahnSeries.single (-3) 1 * UinvL k

noncomputable def etaL (k : Type u) [CommRing k] : LaurentSeries k :=
  (xL k ^ 2 - 1) * WL k

lemma ofPowerSeries_coeff_neg (k : Type u) [CommRing k] (P : PowerSeries k) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ k P).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_notin_image_support
  rintro ⟨m, -, hm⟩
  change (m : ℤ) = n at hm
  omega

lemma ofPowerSeries_X_eq_TL (k : Type u) [CommRing k] :
    HahnSeries.ofPowerSeries ℤ k PowerSeries.X = TL k := by
  simp [TL, HahnSeries.ofPowerSeries_X]

lemma WL_eq_single3_mul_UL (k : Type u) [CommRing k] :
    WL k = HahnSeries.single 3 1 * UL k := by
  rw [WL, catalanW_eq_X3_mul_U, map_mul, map_pow, ofPowerSeries_X_eq_TL, UL]
  simp [TL, HahnSeries.single_pow]

lemma UL_mul_UinvL (k : Type u) [CommRing k] : UL k * UinvL k = 1 := by
  rw [UL, UinvL, ← map_mul, catalanU_mul_UinvP, map_one]

lemma xL_mul_WL (k : Type u) [CommRing k] : xL k * WL k = TL k := by
  rw [xL, WL_eq_single3_mul_UL]
  calc HahnSeries.single (-2 : ℤ) (1 : k) * UinvL k * (HahnSeries.single 3 1 * UL k)
      = (HahnSeries.single (-2 : ℤ) (1 : k) * HahnSeries.single 3 1) * (UL k * UinvL k) := by ring
    _ = HahnSeries.single 1 1 * 1 := by
        rw [HahnSeries.single_mul_single, UL_mul_UinvL]; norm_num
    _ = TL k := by rw [mul_one]; rfl

lemma yL_mul_WL (k : Type u) [CommRing k] : yL k * WL k = 1 := by
  rw [yL, WL_eq_single3_mul_UL]
  calc HahnSeries.single (-3 : ℤ) (1 : k) * UinvL k * (HahnSeries.single 3 1 * UL k)
      = (HahnSeries.single (-3 : ℤ) (1 : k) * HahnSeries.single 3 1) * (UL k * UinvL k) := by ring
    _ = HahnSeries.single 0 1 * 1 := by
        rw [HahnSeries.single_mul_single, UL_mul_UinvL]; norm_num
    _ = 1 := by rw [mul_one]; rfl

lemma WL_relation (k : Type u) [CommRing k] : WL k + TL k * WL k ^ 2 = TL k ^ 3 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ k) (catalanW_relation k)
  simp only [map_add, map_mul, map_pow, ofPowerSeries_X_eq_TL] at h
  exact h

lemma xL_eq_TL_mul_yL (k : Type u) [CommRing k] : xL k = TL k * yL k := by
  rw [xL, yL, TL, ← mul_assoc, HahnSeries.single_mul_single]
  norm_num

lemma yL_sq_rel (k : Type u) [CommRing k] : yL k ^ 2 - xL k ^ 3 + xL k = 0 := by
  rw [xL_eq_TL_mul_yL]
  have hrel := WL_relation k
  have hyw := yL_mul_WL k
  have h1 : yL k ^ 2 - (TL k * yL k) ^ 3 + TL k * yL k =
      (WL k + TL k * WL k ^ 2 - TL k ^ 3) * yL k ^ 3 +
      (1 - yL k * WL k) * (yL k ^ 2 + TL k * yL k * (1 + yL k * WL k)) := by ring
  rw [h1, hyw, sub_self, zero_mul, add_zero, hrel, sub_self, zero_mul]

lemma denL_mul_omegaL (k : Type u) [CommRing k] :
    (1 + 2 * TL k * WL k) * omegaL k = 1 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ k) (denP_mul_omegaP k)
  simpa only [denP, map_mul, map_add, map_one, map_ofNat, ofPowerSeries_X_eq_TL, WL, omegaL] using h

lemma single_one_mul_coeff (k : Type u) [CommRing k] (d : ℤ) (F : LaurentSeries k) (n : ℤ) :
    (HahnSeries.single d (1 : k) * F).coeff n = F.coeff (n - d) := by
  rw [HahnSeries.coeff_mul]
  by_cases hF : F.coeff (n - d) = 0
  · rw [hF]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    have hmem := Finset.mem_antidiagonal.mp hab
    have ha : a = d := by
      have hsupp := hmem.1
      rw [HahnSeries.mem_support, HahnSeries.coeff_single] at hsupp
      by_contra hne
      exact hsupp (if_neg hne)
    have hb : b = n - d := by omega
    rw [hb, hF, mul_zero]
  · have hmem : (d, n - d) ∈ Finset.antidiagonal (HahnSeries.single d (1 : k)).isPWO_support
        F.isPWO_support n := by
      rw [Finset.mem_antidiagonal]
      refine ⟨?_, ?_, by ring⟩
      · rw [HahnSeries.mem_support, HahnSeries.coeff_single_same]
        intro h10
        exact hF (by rw [← mul_one (F.coeff (n - d)), h10, mul_zero])
      · rwa [HahnSeries.mem_support]
    rw [Finset.sum_eq_single (d, n - d)]
    · simp
    · rintro ⟨a, b⟩ hab hne
      have hmem' := Finset.mem_antidiagonal.mp hab
      have ha : a = d := by
        have hsupp := hmem'.1
        rw [HahnSeries.mem_support, HahnSeries.coeff_single] at hsupp
        by_contra hne'
        exact hsupp (if_neg hne')
      have hb : b = n - d := by omega
      exact absurd (Prod.ext ha hb) hne
    · intro hnot
      exact absurd hmem hnot

lemma single_mul_ofPowerSeries_coeff (k : Type u) [CommRing k] (d : ℤ) (P : PowerSeries k) (n : ℤ) :
    (HahnSeries.single d (1 : k) * HahnSeries.ofPowerSeries ℤ k P).coeff n =
      if 0 ≤ n - d then PowerSeries.coeff (n - d).toNat P else 0 := by
  rw [single_one_mul_coeff]
  by_cases h : 0 ≤ n - d
  · rw [if_pos h]
    have hEq : n - d = ((n - d).toNat : ℤ) := (Int.toNat_of_nonneg h).symm
    conv_lhs => rw [hEq]
    exact HahnSeries.ofPowerSeries_apply_coeff P (n - d).toNat
  · rw [if_neg h]
    exact ofPowerSeries_coeff_neg k P (by omega)

lemma etaL_mul_omegaL_coeff_neg_one (k : Type u) [CommRing k] :
    (etaL k * omegaL k).coeff (-1) = 1 := by
  have heta : etaL k * omegaL k =
      HahnSeries.single (-1 : ℤ) 1 *
        HahnSeries.ofPowerSeries ℤ k ((1 - PowerSeries.X ^ 4 * catalanU k ^ 2) * UinvP k * omegaP k) := by
    rw [etaL, xL, WL_eq_single3_mul_UL]
    simp only [map_mul, map_sub, map_one, map_pow, ofPowerSeries_X_eq_TL]
    change ((HahnSeries.single (-2 : ℤ) (1 : k) * UinvL k) ^ 2 - 1) *
        (HahnSeries.single 3 1 * UL k) * omegaL k =
      HahnSeries.single (-1 : ℤ) 1 * ((1 - TL k ^ 4 * UL k ^ 2) * UinvL k * omegaL k)
    have hmul1 : HahnSeries.single (-2 : ℤ) (1 : k) ^ 2 * HahnSeries.single 3 1 =
        HahnSeries.single (-1 : ℤ) 1 := by
      rw [sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single]; norm_num
    have hmul2 : TL k ^ 4 * HahnSeries.single (-1 : ℤ) 1 = HahnSeries.single 3 1 := by
      rw [TL, HahnSeries.single_pow, HahnSeries.single_mul_single]; norm_num
    have hcalc : ((HahnSeries.single (-2 : ℤ) (1 : k) * UinvL k) ^ 2 - 1) *
          (HahnSeries.single 3 1 * UL k) * omegaL k =
        (HahnSeries.single (-2 : ℤ) (1 : k) ^ 2 * HahnSeries.single 3 1) * (UL k * UinvL k) *
          UinvL k * omegaL k -
        HahnSeries.single 3 1 * UL k * omegaL k := by ring
    rw [hcalc, hmul1, UL_mul_UinvL, mul_one]
    have hcalc2 : HahnSeries.single (-1 : ℤ) 1 *
          ((1 - TL k ^ 4 * UL k ^ 2) * UinvL k * omegaL k) =
        HahnSeries.single (-1 : ℤ) 1 * UinvL k * omegaL k -
        (TL k ^ 4 * HahnSeries.single (-1 : ℤ) 1) * UL k * (UL k * UinvL k) * omegaL k := by ring
    rw [hcalc2, hmul2, UL_mul_UinvL, mul_one]
  rw [heta, single_mul_ofPowerSeries_coeff]
  simp [constantCoeff_UinvP, constantCoeff_omegaP]

noncomputable def sigmaSignFun (k : Type u) [CommRing k] (F : LaurentSeries k) : LaurentSeries k :=
  { coeff := fun n => if Even n then F.coeff n else - F.coeff n
    isPWO_support' := F.isPWO_support'.mono fun n hn => by
      simp only [Function.mem_support, ne_eq] at hn ⊢
      split_ifs at hn <;> simp_all }

noncomputable def sigmaSign (k : Type u) [CommRing k] : LaurentSeries k →+* LaurentSeries k where
  toFun := sigmaSignFun k
  map_one' := by
    ext n
    change (if Even n then (1 : LaurentSeries k).coeff n else - (1 : LaurentSeries k).coeff n) =
      (1 : LaurentSeries k).coeff n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [HahnSeries.coeff_one, hn]
  map_mul' F G := by
    ext n
    change (if Even n then (F * G).coeff n else - (F * G).coeff n) =
      (sigmaSignFun k F * sigmaSignFun k G).coeff n
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
    have hanti : Finset.antidiagonal (sigmaSignFun k F).isPWO_support
        (sigmaSignFun k G).isPWO_support n =
        Finset.antidiagonal F.isPWO_support G.isPWO_support n := by
      ext ⟨a, b⟩
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq]
      change ((if Even a then F.coeff a else -F.coeff a) ≠ 0 ∧
        (if Even b then G.coeff b else -G.coeff b) ≠ 0 ∧ a + b = n) ↔ _
      constructor <;> rintro ⟨ha, hb, hab⟩ <;> refine ⟨?_, ?_, hab⟩ <;>
        (try split_ifs at ha <;> simp_all) <;> (try split_ifs at hb <;> simp_all) <;>
        (try split_ifs <;> simp_all)
    rw [hanti]
    by_cases hn : Even n
    · rw [if_pos hn]
      apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ hab
      have hsum : a + b = n := (Finset.mem_antidiagonal.mp hab).2.2
      have hiff : Even a ↔ Even b := by
        rw [← hsum, Int.even_add] at hn
        exact hn
      change F.coeff a * G.coeff b =
        (if Even a then F.coeff a else -F.coeff a) * (if Even b then G.coeff b else -G.coeff b)
      by_cases ha : Even a
      · have hb : Even b := hiff.mp ha
        simp [ha, hb]
      · have hb : ¬ Even b := fun hb => ha (hiff.mpr hb)
        simp [ha, hb]
    · rw [if_neg hn, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ hab
      have hsum : a + b = n := (Finset.mem_antidiagonal.mp hab).2.2
      have hiff : ¬ (Even a ↔ Even b) := by
        rw [← hsum, Int.even_add] at hn
        exact hn
      change -(F.coeff a * G.coeff b) =
        (if Even a then F.coeff a else -F.coeff a) * (if Even b then G.coeff b else -G.coeff b)
      by_cases ha : Even a
      · have hb : ¬ Even b := fun hb => hiff ⟨fun _ => hb, fun _ => ha⟩
        simp [ha, hb]
      · have hb : Even b := by
          by_contra hb
          exact hiff ⟨fun h => absurd h ha, fun h => absurd h hb⟩
        simp [ha, hb]
  map_zero' := by
    ext n
    change (if Even n then (0 : LaurentSeries k).coeff n else - (0 : LaurentSeries k).coeff n) = 0
    simp
  map_add' F G := by
    ext n
    change (if Even n then (F + G).coeff n else - (F + G).coeff n) =
      (sigmaSignFun k F).coeff n + (sigmaSignFun k G).coeff n
    change (if Even n then F.coeff n + G.coeff n else -(F.coeff n + G.coeff n)) =
      (if Even n then F.coeff n else -F.coeff n) + (if Even n then G.coeff n else -G.coeff n)
    split_ifs <;> ring

lemma sigmaSign_C (k : Type u) [CommRing k] (c : k) :
    sigmaSign k (HahnSeries.C c) = HahnSeries.C c := by
  ext n
  change (if Even n then (HahnSeries.C c : LaurentSeries k).coeff n
    else - (HahnSeries.C c : LaurentSeries k).coeff n) = (HahnSeries.C c : LaurentSeries k).coeff n
  by_cases hn : n = 0
  · subst hn; simp
  · simp [HahnSeries.C_apply, hn]

lemma sigmaSign_TL (k : Type u) [CommRing k] : sigmaSign k (TL k) = - TL k := by
  ext n
  change (if Even n then (TL k).coeff n else - (TL k).coeff n) = - (TL k).coeff n
  by_cases hn : n = 1
  · subst hn; simp [TL]
  · simp [TL, hn]

lemma sigmaSign_WL (k : Type u) [CommRing k] : sigmaSign k (WL k) = - WL k := by
  ext n
  change (if Even n then (WL k).coeff n else - (WL k).coeff n) = - (WL k).coeff n
  by_cases hev : Even n
  · rw [if_pos hev]
    have hz : (WL k).coeff n = 0 := by
      by_cases hneg : n < 0
      · exact ofPowerSeries_coeff_neg k (catalanW k) hneg
      · have hnonneg : 0 ≤ n := by omega
        have hEq : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hnonneg).symm
        rw [hEq, WL, HahnSeries.ofPowerSeries_apply_coeff, catalanW, PowerSeries.coeff_mk]
        apply catalanWSeq_even
        obtain ⟨r, hr⟩ := hev
        refine ⟨r.toNat, ?_⟩
        omega
    rw [hz, neg_zero]
  · rw [if_neg hev]

lemma sigmaSign_yL (k : Type u) [Field k] : sigmaSign k (yL k) = - yL k := by
  have h1 : sigmaSign k (yL k) * sigmaSign k (WL k) = 1 := by
    rw [← map_mul, yL_mul_WL, map_one]
  rw [sigmaSign_WL] at h1
  have hne : WL k ≠ 0 := by
    intro h
    have h3 := congrArg (fun F : LaurentSeries k => F.coeff 3) h
    rw [WL, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff] at h3
    simp [catalanW, catalanWSeq] at h3
  have h2 : (- yL k) * (- WL k) = 1 := by rw [neg_mul_neg, yL_mul_WL]
  exact mul_right_cancel₀ (neg_ne_zero.mpr hne) (h1.trans h2.symm)

lemma sigmaSign_xL (k : Type u) [Field k] : sigmaSign k (xL k) = xL k := by
  rw [xL_eq_TL_mul_yL, map_mul, sigmaSign_TL, sigmaSign_yL, neg_mul_neg]

lemma sigmaSign_omegaL (k : Type u) [Field k] : sigmaSign k (omegaL k) = omegaL k := by
  have h1 : sigmaSign k (1 + 2 * TL k * WL k) * sigmaSign k (omegaL k) = 1 := by
    rw [← map_mul, denL_mul_omegaL, map_one]
  have hden : sigmaSign k (1 + 2 * TL k * WL k) = 1 + 2 * TL k * WL k := by
    simp only [map_add, map_one, map_mul, map_ofNat, sigmaSign_TL, sigmaSign_WL]
    ring
  rw [hden] at h1
  have hne : (1 + 2 * TL k * WL k) ≠ 0 := by
    intro h
    have h0 := congrArg (fun F : LaurentSeries k => F.coeff 0) h
    have hden' : (1 + 2 * TL k * WL k) = HahnSeries.ofPowerSeries ℤ k (denP k) := by
      rw [denP, map_add, map_one, map_mul, map_mul, map_ofNat, ofPowerSeries_X_eq_TL, WL]
    rw [hden', show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff] at h0
    simp [denP] at h0
  exact mul_left_cancel₀ hne (h1.trans (denL_mul_omegaL k).symm)

lemma coeff_neg_one_eq_zero_of_sigmaSign_eq {k : Type u} [Field k] [CharZero k]
    {F : LaurentSeries k} (hF : sigmaSign k F = F) : F.coeff (-1) = 0 := by
  have h := congrArg (fun G : LaurentSeries k => G.coeff (-1)) hF
  change (if Even (-1 : ℤ) then F.coeff (-1) else - F.coeff (-1)) = F.coeff (-1) at h
  have hodd : ¬ Even (-1 : ℤ) := by decide
  rw [if_neg hodd] at h
  have h2 : (2 : k) * F.coeff (-1) = 0 := by
    calc (2 : k) * F.coeff (-1) = F.coeff (-1) + F.coeff (-1) := by ring
      _ = - F.coeff (-1) + F.coeff (-1) := by nth_rw 1 [← h]
      _ = 0 := neg_add_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! #### Formal derivative on `LaurentSeries k` -/

noncomputable def laurentDerivFun (k : Type u) [CommRing k] (F : LaurentSeries k) :
    LaurentSeries k :=
  { coeff := fun n => ((n + 1 : ℤ) : k) * F.coeff (n + 1)
    isPWO_support' := by
      have hsub : Function.support (fun n : ℤ => ((n + 1 : ℤ) : k) * F.coeff (n + 1)) ⊆
          (fun m : ℤ => m - 1) '' F.support := by
        intro n hn
        simp only [Function.mem_support, ne_eq] at hn
        refine ⟨n + 1, ?_, by ring⟩
        simp only [HahnSeries.mem_support, ne_eq]
        intro h0
        exact hn (by rw [h0, mul_zero])
      exact (F.isPWO_support'.image_of_monotone (fun a b hab => by omega)).mono hsub }

noncomputable def laurentDeriv (k : Type u) [CommRing k] :
    LaurentSeries k →+ LaurentSeries k where
  toFun := laurentDerivFun k
  map_zero' := by ext n; change ((n + 1 : ℤ) : k) * 0 = 0; ring
  map_add' F G := by
    ext n
    change ((n + 1 : ℤ) : k) * (F.coeff (n + 1) + G.coeff (n + 1)) =
      ((n + 1 : ℤ) : k) * F.coeff (n + 1) + ((n + 1 : ℤ) : k) * G.coeff (n + 1)
    ring

lemma laurentDeriv_coeff_neg_one (k : Type u) [CommRing k] (F : LaurentSeries k) :
    (laurentDeriv k F).coeff (-1) = 0 := by
  change (((-1 + 1 : ℤ) : k)) * F.coeff (-1 + 1) = 0
  simp

lemma laurentDeriv_mul (k : Type u) [CommRing k] (F G : LaurentSeries k) :
    laurentDeriv k (F * G) = laurentDeriv k F * G + F * laurentDeriv k G := by
  ext n
  change ((n + 1 : ℤ) : k) * (F * G).coeff (n + 1) =
    (laurentDeriv k F * G).coeff n + (F * laurentDeriv k G).coeff n
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  have hsplit : ∑ ij ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support (n + 1),
      ((n + 1 : ℤ) : k) * (F.coeff ij.1 * G.coeff ij.2) =
      (∑ ij ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support (n + 1),
        ((ij.1 : ℤ) : k) * F.coeff ij.1 * G.coeff ij.2) +
      (∑ ij ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support (n + 1),
        F.coeff ij.1 * (((ij.2 : ℤ) : k) * G.coeff ij.2)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    have hsum : a + b = n + 1 := (Finset.mem_antidiagonal.mp hab).2.2
    rw [← hsum, Int.cast_add]
    ring
  rw [hsplit]
  congr 1
  · symm
    refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1 + 1, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab hnz
      rw [Finset.mem_antidiagonal] at hab ⊢
      refine ⟨?_, hab.2.1, by omega⟩
      rw [HahnSeries.mem_support]
      intro h0
      exact hnz (by change ((a + 1 : ℤ) : k) * F.coeff (a + 1) * G.coeff b = 0; rw [h0, mul_zero, zero_mul])
    · rintro ⟨a1, b1⟩ _ _ ⟨a2, b2⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    · rintro ⟨a, b⟩ hab hnz
      refine ⟨(a - 1, b), ?_, ?_, by simp⟩
      · rw [Finset.mem_antidiagonal] at hab ⊢
        refine ⟨?_, hab.2.1, by omega⟩
        rw [HahnSeries.mem_support]
        change ((a - 1 + 1 : ℤ) : k) * F.coeff (a - 1 + 1) ≠ 0
        rw [sub_add_cancel]
        intro h0
        exact hnz (by rw [h0, zero_mul])
      · change ((a - 1 + 1 : ℤ) : k) * F.coeff (a - 1 + 1) * G.coeff b ≠ 0
        rw [sub_add_cancel]
        exact hnz
    · rintro ⟨a, b⟩ _ _
      rfl
  · symm
    refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1, p.2 + 1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab hnz
      rw [Finset.mem_antidiagonal] at hab ⊢
      refine ⟨hab.1, ?_, by omega⟩
      rw [HahnSeries.mem_support]
      intro h0
      exact hnz (by change F.coeff a * (((b + 1 : ℤ) : k) * G.coeff (b + 1)) = 0; rw [h0, mul_zero, mul_zero])
    · rintro ⟨a1, b1⟩ _ _ ⟨a2, b2⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · rintro ⟨a, b⟩ hab hnz
      refine ⟨(a, b - 1), ?_, ?_, by simp⟩
      · rw [Finset.mem_antidiagonal] at hab ⊢
        refine ⟨hab.1, ?_, by omega⟩
        rw [HahnSeries.mem_support]
        change ((b - 1 + 1 : ℤ) : k) * G.coeff (b - 1 + 1) ≠ 0
        rw [sub_add_cancel]
        intro h0
        exact hnz (by rw [h0, mul_zero])
      · change F.coeff a * (((b - 1 + 1 : ℤ) : k) * G.coeff (b - 1 + 1)) ≠ 0
        rw [sub_add_cancel]
        exact hnz
    · rintro ⟨a, b⟩ _ _
      rfl

lemma laurentDeriv_C (k : Type u) [CommRing k] (c : k) :
    laurentDeriv k (HahnSeries.C c) = 0 := by
  ext n
  change ((n + 1 : ℤ) : k) * (HahnSeries.C c : LaurentSeries k).coeff (n + 1) = 0
  by_cases hn : n + 1 = 0
  · rw [hn]; simp
  · simp [HahnSeries.C_apply, hn]

lemma laurentDeriv_TL (k : Type u) [CommRing k] : laurentDeriv k (TL k) = 1 := by
  ext n
  change ((n + 1 : ℤ) : k) * (TL k).coeff (n + 1) = (1 : LaurentSeries k).coeff n
  by_cases hn : n = 0
  · subst hn; simp [TL]
  · have hn1 : n + 1 ≠ 1 := by omega
    simp [TL, HahnSeries.coeff_one, hn, hn1]

lemma laurentDeriv_pow (k : Type u) [CommRing k] (F : LaurentSeries k) (m : ℕ) :
    laurentDeriv k (F ^ (m + 1)) = HahnSeries.C ((m + 1 : ℕ) : k) * (F ^ m * laurentDeriv k F) := by
  induction m with
  | zero =>
    simp [pow_one]
  | succ m ih =>
    rw [pow_succ, laurentDeriv_mul, ih, pow_succ]
    have hcast : (HahnSeries.C (((m + 1 + 1 : ℕ) : k)) : LaurentSeries k) =
        HahnSeries.C (((m + 1 : ℕ) : k)) + 1 := by
      rw [Nat.cast_succ, map_add, map_one]
    rw [hcast]
    ring

lemma laurentDeriv_xL_relation (k : Type u) [Field k] [CharZero k] :
    yL k * omegaL k = HahnSeries.C (-(2 : k)⁻¹) * laurentDeriv k (xL k) := by
  have h1 : laurentDeriv k (WL k + TL k * WL k ^ 2) = laurentDeriv k (TL k ^ 3) :=
    congrArg (laurentDeriv k) (WL_relation k)
  have hW' : (1 + 2 * TL k * WL k) * laurentDeriv k (WL k) = 3 * TL k ^ 2 - WL k ^ 2 := by
    rw [map_add, laurentDeriv_mul, laurentDeriv_TL, one_mul] at h1
    have hW2 : laurentDeriv k (WL k ^ 2) = 2 * WL k * laurentDeriv k (WL k) := by
      rw [sq, laurentDeriv_mul]; ring
    have hT3 : laurentDeriv k (TL k ^ 3) = 3 * TL k ^ 2 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, laurentDeriv_mul, sq, laurentDeriv_mul,
        laurentDeriv_TL]; ring
    rw [hW2, hT3] at h1
    linear_combination h1
  have hxW : laurentDeriv k (xL k) * WL k + xL k * laurentDeriv k (WL k) = 1 := by
    have h := congrArg (laurentDeriv k) (xL_mul_WL k)
    rw [laurentDeriv_mul, laurentDeriv_TL] at h
    exact h
  have hkey : laurentDeriv k (xL k) * WL k * (1 + 2 * TL k * WL k) = -2 := by
    have hcalc : laurentDeriv k (xL k) * WL k * (1 + 2 * TL k * WL k) * WL k =
        (laurentDeriv k (xL k) * WL k + xL k * laurentDeriv k (WL k)) * (1 + 2 * TL k * WL k) * WL k -
        (xL k * WL k) * ((1 + 2 * TL k * WL k) * laurentDeriv k (WL k)) := by ring
    rw [hxW, one_mul, xL_mul_WL, hW'] at hcalc
    have hcalc2 : (1 + 2 * TL k * WL k) * WL k - TL k * (3 * TL k ^ 2 - WL k ^ 2) =
        -2 * WL k - 3 * (TL k ^ 3 - WL k - TL k * WL k ^ 2) := by ring
    rw [hcalc2] at hcalc
    have hrel0 : TL k ^ 3 - WL k - TL k * WL k ^ 2 = 0 := by
      linear_combination -(WL_relation k)
    rw [hrel0, mul_zero, sub_zero] at hcalc
    have hWne : WL k ≠ 0 := by
      intro h
      have h3 := congrArg (fun F : LaurentSeries k => F.coeff 3) h
      rw [WL, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, HahnSeries.ofPowerSeries_apply_coeff] at h3
      simp [catalanW, catalanWSeq] at h3
    exact mul_right_cancel₀ hWne hcalc
  have h2inv : HahnSeries.C (-(2 : k)⁻¹) * (-2 : LaurentSeries k) = 1 := by
    rw [show (-2 : LaurentSeries k) = HahnSeries.C (-2 : k) by rw [map_neg, map_ofNat], ← map_mul]
    have h : (-(2 : k)⁻¹) * (-2 : k) = 1 := by
      rw [neg_mul_neg, inv_mul_cancel₀ (by norm_num)]
    rw [h, map_one]
  calc yL k * omegaL k
      = HahnSeries.C (-(2 : k)⁻¹) * (-2 : LaurentSeries k) * (yL k * omegaL k) := by
          rw [h2inv, one_mul]
    _ = HahnSeries.C (-(2 : k)⁻¹) * (laurentDeriv k (xL k) * WL k * (1 + 2 * TL k * WL k)) *
          (yL k * omegaL k) := by rw [hkey]
    _ = HahnSeries.C (-(2 : k)⁻¹) * laurentDeriv k (xL k) * (yL k * WL k) *
          ((1 + 2 * TL k * WL k) * omegaL k) := by ring
    _ = HahnSeries.C (-(2 : k)⁻¹) * laurentDeriv k (xL k) := by
          rw [yL_mul_WL, denL_mul_omegaL, mul_one, mul_one]

lemma xL_pow_mul_yL_mul_omegaL_coeff_neg_one (k : Type u) [Field k] [CharZero k] (m : ℕ) :
    (xL k ^ m * yL k * omegaL k).coeff (-1) = 0 := by
  have h : xL k ^ m * yL k * omegaL k =
      laurentDeriv k (HahnSeries.C (-(2 * ((m + 1 : ℕ) : k))⁻¹) * xL k ^ (m + 1)) := by
    rw [laurentDeriv_mul, laurentDeriv_C, zero_mul, zero_add, laurentDeriv_pow, ← mul_assoc,
      ← map_mul]
    have hc : (-(2 * ((m + 1 : ℕ) : k))⁻¹) * ((m + 1 : ℕ) : k) = -(2 : k)⁻¹ := by
      have hm : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      field_simp [hm]
    rw [hc, mul_assoc, mul_left_comm (HahnSeries.C (-(2 : k)⁻¹)), ← laurentDeriv_xL_relation]
  rw [h, laurentDeriv_coeff_neg_one]

/-! #### Pole-order separation and residue vanishing for `P(xL) + Q(xL) yL` -/

lemma xL_pow_eq (k : Type u) [CommRing k] (m : ℕ) :
    xL k ^ m = HahnSeries.single (-(2 * (m : ℤ))) 1 * HahnSeries.ofPowerSeries ℤ k (UinvP k ^ m) := by
  rw [xL, mul_pow, HahnSeries.single_pow, UinvL, ← map_pow]
  have hneg : (m : ℕ) • (-2 : ℤ) = -(2 * (m : ℤ)) := by simp; ring
  rw [hneg, one_pow]

lemma xL_pow_mul_yL_eq (k : Type u) [CommRing k] (m : ℕ) :
    xL k ^ m * yL k =
      HahnSeries.single (-(2 * (m : ℤ) + 3)) 1 * HahnSeries.ofPowerSeries ℤ k (UinvP k ^ (m + 1)) := by
  rw [xL_pow_eq, yL, UinvL]
  calc HahnSeries.single (-(2 * (m : ℤ))) (1 : k) * HahnSeries.ofPowerSeries ℤ k (UinvP k ^ m) *
        (HahnSeries.single (-3) 1 * HahnSeries.ofPowerSeries ℤ k (UinvP k))
      = (HahnSeries.single (-(2 * (m : ℤ))) (1 : k) * HahnSeries.single (-3) 1) *
        (HahnSeries.ofPowerSeries ℤ k (UinvP k ^ m) * HahnSeries.ofPowerSeries ℤ k (UinvP k)) := by ring
    _ = HahnSeries.single (-(2 * (m : ℤ) + 3)) 1 *
        HahnSeries.ofPowerSeries ℤ k (UinvP k ^ (m + 1)) := by
        rw [HahnSeries.single_mul_single, ← map_mul, ← pow_succ, mul_one]
        congr 2; ring

lemma C_mul_coeff (k : Type u) [CommRing k] (c : k) (F : LaurentSeries k) (n : ℤ) :
    (HahnSeries.C c * F).coeff n = c * F.coeff n := by
  have h : HahnSeries.C c * F = c • F := by
    ext r; simp [HahnSeries.C_apply, HahnSeries.coeff_smul]
  rw [h, HahnSeries.coeff_smul, smul_eq_mul]

lemma poly_xL_coeff_leading (k : Type u) [Field k] (P : Polynomial k) (hP : P ≠ 0) :
    (Polynomial.eval₂RingHom HahnSeries.C (xL k) P).coeff (-(2 * (P.natDegree : ℤ))) = P.leadingCoeff := by
  have hsum : Polynomial.eval₂RingHom HahnSeries.C (xL k) P =
      ∑ i ∈ P.support, HahnSeries.C (P.coeff i) * xL k ^ i := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  rw [hsum, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single P.natDegree]
  · rw [C_mul_coeff, xL_pow_eq, single_mul_ofPowerSeries_coeff, sub_self, if_pos le_rfl]
    simp only [Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_UinvP, one_pow, mul_one, Polynomial.coeff_natDegree]
  · intro i hi hne
    have hlt : i < P.natDegree := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i hi) hne
    rw [C_mul_coeff, xL_pow_eq, single_mul_ofPowerSeries_coeff, if_neg (by omega), mul_zero]
  · intro hnot
    exact absurd (Polynomial.natDegree_mem_support_of_nonzero hP) hnot

lemma poly_xL_mul_yL_coeff_leading (k : Type u) [Field k] (Q : Polynomial k) (hQ : Q ≠ 0) :
    (Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k).coeff (-(2 * (Q.natDegree : ℤ) + 3)) =
      Q.leadingCoeff := by
  have hsum : Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k =
      ∑ i ∈ Q.support, HahnSeries.C (Q.coeff i) * (xL k ^ i * yL k) := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow Q]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      mul_assoc]
  rw [hsum, HahnSeries.coeff_sum]
  rw [Finset.sum_eq_single Q.natDegree]
  · rw [C_mul_coeff, xL_pow_mul_yL_eq, single_mul_ofPowerSeries_coeff, sub_self, if_pos le_rfl]
    simp only [Int.toNat_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_UinvP, one_pow, mul_one, Polynomial.coeff_natDegree]
  · intro i hi hne
    have hlt : i < Q.natDegree := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp i hi) hne
    rw [C_mul_coeff, xL_pow_mul_yL_eq, single_mul_ofPowerSeries_coeff, if_neg (by omega), mul_zero]
  · intro hnot
    exact absurd (Polynomial.natDegree_mem_support_of_nonzero hQ) hnot

lemma sigmaSign_poly_xL (k : Type u) [Field k] (P : Polynomial k) :
    sigmaSign k (Polynomial.eval₂RingHom HahnSeries.C (xL k) P) =
      Polynomial.eval₂RingHom HahnSeries.C (xL k) P := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
  conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow P]
  simp only [map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, sigmaSign_C, sigmaSign_xL]

lemma ell0_pair_eq_zero {k : Type u} [Field k] [CharZero k] (P Q : Polynomial k)
    (h : Polynomial.eval₂RingHom HahnSeries.C (xL k) P +
      Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k = 0) :
    P = 0 ∧ Q = 0 := by
  have hsig : Polynomial.eval₂RingHom HahnSeries.C (xL k) P -
      Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k = 0 := by
    have h' := congrArg (sigmaSign k) h
    rw [map_add, map_mul, sigmaSign_poly_xL, sigmaSign_poly_xL, sigmaSign_yL, map_zero] at h'
    simpa [sub_eq_add_neg] using h'
  have hP0 : Polynomial.eval₂RingHom HahnSeries.C (xL k) P = 0 := by
    have h2 : (2 : LaurentSeries k) * Polynomial.eval₂RingHom HahnSeries.C (xL k) P = 0 := by
      linear_combination h + hsig
    have h2ne : (2 : LaurentSeries k) ≠ 0 := by
      intro h0
      have hc := congrArg (fun F : LaurentSeries k => F.coeff 0) h0
      have h2' : (2 : LaurentSeries k) = HahnSeries.C (2 : k) := by rw [map_ofNat]
      rw [h2'] at hc
      simp [HahnSeries.C_apply] at hc
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hQ0 : Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k = 0 := by
    linear_combination h - hP0
  constructor
  · by_contra hPne
    have hlead := poly_xL_coeff_leading k P hPne
    rw [hP0] at hlead
    exact Polynomial.leadingCoeff_ne_zero.mpr hPne hlead.symm
  · by_contra hQne
    have hlead := poly_xL_mul_yL_coeff_leading k Q hQne
    rw [hQ0] at hlead
    exact Polynomial.leadingCoeff_ne_zero.mpr hQne hlead.symm

lemma ell0_pair_const_of_nonneg {k : Type u} [Field k] [CharZero k] (P Q : Polynomial k)
    (h : ∀ n : ℤ, n < 0 → (Polynomial.eval₂RingHom HahnSeries.C (xL k) P +
      Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k).coeff n = 0) :
    ∃ c : k, Polynomial.eval₂RingHom HahnSeries.C (xL k) P +
      Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k = HahnSeries.C c := by
  let F := Polynomial.eval₂RingHom HahnSeries.C (xL k) P +
    Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k
  have hsig : ∀ n : ℤ, n < 0 → (sigmaSign k F).coeff n = 0 := by
    intro n hn
    change (if Even n then F.coeff n else - F.coeff n) = 0
    rw [h n hn]
    simp
  have hF_sig : sigmaSign k F = Polynomial.eval₂RingHom HahnSeries.C (xL k) P -
      Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k := by
    change sigmaSign k (Polynomial.eval₂RingHom HahnSeries.C (xL k) P +
      Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k) = _
    rw [map_add, map_mul, sigmaSign_poly_xL, sigmaSign_poly_xL, sigmaSign_yL]
    ring
  have hPneg : ∀ n : ℤ, n < 0 → (Polynomial.eval₂RingHom HahnSeries.C (xL k) P).coeff n = 0 := by
    intro n hn
    have h2 : (2 : k) * (Polynomial.eval₂RingHom HahnSeries.C (xL k) P).coeff n = 0 := by
      have heq : (2 : LaurentSeries k) * Polynomial.eval₂RingHom HahnSeries.C (xL k) P =
          F + sigmaSign k F := by rw [hF_sig]; dsimp [F]; ring
      have hc := congrArg (fun G : LaurentSeries k => G.coeff n) heq
      rw [show (2 : LaurentSeries k) = HahnSeries.C (2 : k) by rw [map_ofNat], C_mul_coeff,
        HahnSeries.coeff_add, h n hn, hsig n hn, add_zero] at hc
      exact hc
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hQneg : ∀ n : ℤ, n < 0 →
      (Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k).coeff n = 0 := by
    intro n hn
    have h2 : (2 : k) * (Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k).coeff n = 0 := by
      have heq : (2 : LaurentSeries k) * (Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k) =
          F - sigmaSign k F := by rw [hF_sig]; dsimp [F]; ring
      have hc := congrArg (fun G : LaurentSeries k => G.coeff n) heq
      rw [show (2 : LaurentSeries k) = HahnSeries.C (2 : k) by rw [map_ofNat], C_mul_coeff,
        HahnSeries.coeff_sub, h n hn, hsig n hn, sub_zero] at hc
      exact hc
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hQ0 : Q = 0 := by
    by_contra hQne
    have hlead := poly_xL_mul_yL_coeff_leading k Q hQne
    rw [hQneg _ (by omega)] at hlead
    exact Polynomial.leadingCoeff_ne_zero.mpr hQne hlead.symm
  have hPdeg : P.natDegree = 0 := by
    by_contra hpos
    have hPne : P ≠ 0 := fun h0 => hpos (by simp [h0])
    have hlead := poly_xL_coeff_leading k P hPne
    rw [hPneg _ (by omega)] at hlead
    exact Polynomial.leadingCoeff_ne_zero.mpr hPne hlead.symm
  refine ⟨P.coeff 0, ?_⟩
  rw [hQ0, map_zero, zero_mul, add_zero, Polynomial.eq_C_of_natDegree_eq_zero hPdeg]
  simp

lemma ell0_pair_mul_omegaL_coeff_neg_one (k : Type u) [Field k] [CharZero k] (P Q : Polynomial k) :
    ((Polynomial.eval₂RingHom HahnSeries.C (xL k) P +
      Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k) * omegaL k).coeff (-1) = 0 := by
  rw [add_mul, HahnSeries.coeff_add]
  have h1 : (Polynomial.eval₂RingHom HahnSeries.C (xL k) P * omegaL k).coeff (-1) = 0 := by
    apply coeff_neg_one_eq_zero_of_sigmaSign_eq
    rw [map_mul, sigmaSign_poly_xL, sigmaSign_omegaL]
  have h2 : (Polynomial.eval₂RingHom HahnSeries.C (xL k) Q * yL k * omegaL k).coeff (-1) = 0 := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow Q]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul, HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    simp only [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_assoc (HahnSeries.C (Q.coeff i)), mul_assoc (HahnSeries.C (Q.coeff i)),
      C_mul_coeff, xL_pow_mul_yL_mul_omegaL_coeff_neg_one, mul_zero]
  rw [h1, h2, add_zero]

/-! #### Normal form of `UveChart0Ring k` and evaluation into `Polynomial (LaurentSeries k)` -/

noncomputable def evalChart0 (k : Type u) [CommRing k] :
    UveChart0Ring k →+* Polynomial (LaurentSeries k) :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom (Polynomial.C.comp HahnSeries.C)
      ![Polynomial.C (xL k), Polynomial.C (yL k), Polynomial.X])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_add, map_sub, map_pow, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← map_pow, ← map_pow, ← map_sub, ← map_add, yL_sq_rel, map_zero, zero_mul])

noncomputable def evalChart1 (k : Type u) [CommRing k] :
    UveChart1Ring k →+* Polynomial (LaurentSeries k) :=
  Ideal.Quotient.lift _
    (MvPolynomial.eval₂Hom (Polynomial.C.comp HahnSeries.C)
      ![Polynomial.C (TL k), Polynomial.C (WL k), Polynomial.X])
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_sub, map_pow, MvPolynomial.eval₂Hom_X',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrel : TL k ^ 3 - TL k * WL k ^ 2 - WL k = 0 := by
        linear_combination -(WL_relation k)
      rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, ← map_sub, hrel, map_zero, zero_mul])

noncomputable def evalOverlap0 (k : Type u) [CommRing k] :
    UveOverlap0Ring k →+* Polynomial (LaurentSeries k) :=
  IsLocalization.Away.lift (uveY k) (S := UveOverlap0Ring k) (g := evalChart0 k) (by
    have hval : evalChart0 k (uveY k) = Polynomial.C (yL k) := by
      simp [evalChart0, uveY]
    rw [hval, isUnit_iff_exists_inv]
    exact ⟨Polynomial.C (WL k), by rw [← map_mul, yL_mul_WL, map_one]⟩)

lemma evalOverlap0_uveFwd (k : Type u) [CommRing k] (f1 : UveChart1Ring k) :
    evalOverlap0 k (uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) f1)) =
      (evalChart1 k f1).comp (Polynomial.X + Polynomial.C (etaL k)) := by
  have heq : ((evalOverlap0 k).comp (uveFwd k)).comp
        (algebraMap (UveChart1Ring k) (UveOverlap1Ring k)) =
      (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (etaL k))).comp
        (evalChart1 k) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [uveFwd, IsLocalization.Away.lift_eq]
      simp only [uveFwdBase, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        evalOverlap0, IsLocalization.Away.lift_eq]
      change evalChart0 k (Ideal.Quotient.mk _ (MvPolynomial.C c)) =
        Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (etaL k))
          (evalChart1 k (Ideal.Quotient.mk _ (MvPolynomial.C c)))
      simp [evalChart0, evalChart1]
    · intro i
      have hwinv : evalOverlap0 k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)) =
          Polynomial.C (WL k) := by
        have hmul : evalOverlap0 k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k)) *
            evalOverlap0 k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)) = 1 := by
          rw [← map_mul, IsLocalization.Away.mul_invSelf (S := UveOverlap0Ring k), map_one]
        have hy : evalOverlap0 k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveY k)) =
            Polynomial.C (yL k) := by
          rw [evalOverlap0, IsLocalization.Away.lift_eq]
          simp [evalChart0, uveY]
        rw [hy] at hmul
        calc evalOverlap0 k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k))
            = (Polynomial.C (WL k) * Polynomial.C (yL k)) *
                evalOverlap0 k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k)) := by
                  rw [← map_mul, mul_comm (WL k) (yL k), yL_mul_WL, map_one, one_mul]
          _ = Polynomial.C (WL k) * (Polynomial.C (yL k) *
                evalOverlap0 k (IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k))) := by
                  rw [mul_assoc]
          _ = Polynomial.C (WL k) := by rw [hmul, mul_one]
      have hx : evalOverlap0 k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k)) =
          Polynomial.C (xL k) := by
        rw [evalOverlap0, IsLocalization.Away.lift_eq]; simp [evalChart0, uveX]
      have hz0 : evalOverlap0 k (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveZ0 k)) =
          Polynomial.X := by
        rw [evalOverlap0, IsLocalization.Away.lift_eq]; simp [evalChart0, uveZ0]
      fin_cases i
      · simp only [RingHom.comp_apply]
        change evalOverlap0 k (uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveU k))) =
          Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (etaL k))
            (evalChart1 k (uveU k))
        rw [uveFwd, IsLocalization.Away.lift_eq]
        have hu1 : uveFwdBase k (uveU k) =
            algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k) *
              IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
          simp [uveFwdBase, uveU]
        have hu2 : evalChart1 k (uveU k) = Polynomial.C (TL k) := by simp [evalChart1, uveU]
        rw [hu1, hu2, map_mul, hx, hwinv, ← map_mul, xL_mul_WL]
        simp
      · simp only [RingHom.comp_apply]
        change evalOverlap0 k (uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveW k))) =
          Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (etaL k))
            (evalChart1 k (uveW k))
        rw [uveFwd, IsLocalization.Away.lift_eq]
        have hw1 : uveFwdBase k (uveW k) =
            IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
          simp [uveFwdBase, uveW]
        have hw2 : evalChart1 k (uveW k) = Polynomial.C (WL k) := by simp [evalChart1, uveW]
        rw [hw1, hw2, hwinv]
        simp
      · simp only [RingHom.comp_apply]
        change evalOverlap0 k (uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (uveZ1 k))) =
          Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C (etaL k))
            (evalChart1 k (uveZ1 k))
        rw [uveFwd, IsLocalization.Away.lift_eq]
        have hz1 : uveFwdBase k (uveZ1 k) =
            algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveZ0 k) +
              (algebraMap (UveChart0Ring k) (UveOverlap0Ring k) (uveX k) ^ 2 - 1) *
                IsLocalization.Away.invSelf (S := UveOverlap0Ring k) (uveY k) := by
          simp [uveFwdBase, uveZ1]
        have hz2 : evalChart1 k (uveZ1 k) = Polynomial.X := by simp [evalChart1, uveZ1]
        rw [hz1, hz2, map_add, map_mul, map_sub, map_pow, map_one, hz0, hx, hwinv]
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        simp [etaL]
  exact congrArg (fun φ => φ f1) heq

noncomputable def uve0Repr (k : Type u) [CommRing k]
    (P Q : Polynomial (Polynomial k)) : UveChart0Ring k :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap k (UveChart0Ring k)) (uveX k))
      (uveZ0 k) P +
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap k (UveChart0Ring k)) (uveX k))
      (uveZ0 k) Q * uveY k

lemma uve0Repr_surjective (k : Type u) [CommRing k] (f0 : UveChart0Ring k) :
    ∃ P Q : Polynomial (Polynomial k), f0 = uve0Repr k P Q := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f0
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C (Polynomial.C c), 0, ?_⟩
    simp [uve0Repr]
    rfl
  | add p q ihp ihq =>
    obtain ⟨P1, Q1, h1⟩ := ihp
    obtain ⟨P2, Q2, h2⟩ := ihq
    refine ⟨P1 + P2, Q1 + Q2, ?_⟩
    rw [map_add, h1, h2]
    simp only [uve0Repr, map_add]
    ring
  | mul_X p i ih =>
    obtain ⟨P, Q, hp⟩ := ih
    rw [map_mul, hp]
    fin_cases i
    · refine ⟨P * Polynomial.C Polynomial.X, Q * Polynomial.C Polynomial.X, ?_⟩
      change uve0Repr k P Q * uveX k = _
      simp only [uve0Repr, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X]
      ring
    · refine ⟨Q * Polynomial.C (Polynomial.X ^ 3 - Polynomial.X), P, ?_⟩
      change uve0Repr k P Q * uveY k = _
      have hy2 : uveY k ^ 2 = uveX k ^ 3 - uveX k := by
        have hrel : uveY k ^ 2 - uveX k ^ 3 + uveX k = 0 := by
          change Ideal.Quotient.mk _ _ = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
        linear_combination hrel
      simp only [uve0Repr, map_mul]
      have hC : Polynomial.eval₂RingHom
          (Polynomial.eval₂RingHom (algebraMap k (UveChart0Ring k)) (uveX k)) (uveZ0 k)
          (Polynomial.C (Polynomial.X ^ 3 - Polynomial.X)) = uveX k ^ 3 - uveX k := by
        simp [Polynomial.eval₂_C, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rw [hC]
      linear_combination (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (algebraMap k (UveChart0Ring k)) (uveX k)) (uveZ0 k) Q) * hy2
    · refine ⟨P * Polynomial.X, Q * Polynomial.X, ?_⟩
      change uve0Repr k P Q * uveZ0 k = _
      simp only [uve0Repr, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      ring

lemma evalChart0_uve0Repr_coeff (k : Type u) [CommRing k]
    (P Q : Polynomial (Polynomial k)) (j : ℕ) :
    (evalChart0 k (uve0Repr k P Q)).coeff j =
      Polynomial.eval₂RingHom HahnSeries.C (xL k) (P.coeff j) +
      Polynomial.eval₂RingHom HahnSeries.C (xL k) (Q.coeff j) * yL k := by
  have heval_base : ∀ R : Polynomial (Polynomial k),
      evalChart0 k (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom (algebraMap k (UveChart0Ring k)) (uveX k)) (uveZ0 k) R) =
      Polynomial.map (Polynomial.eval₂RingHom HahnSeries.C (xL k)) R := by
    intro R
    induction R using Polynomial.induction_on' with
    | add r1 r2 ih1 ih2 => rw [map_add, map_add, Polynomial.map_add, ih1, ih2]
    | monomial m a =>
      have hz : evalChart0 k (uveZ0 k) = Polynomial.X := by simp [evalChart0, uveZ0]
      have ha : evalChart0 k (Polynomial.eval₂RingHom (algebraMap k (UveChart0Ring k)) (uveX k) a) =
          Polynomial.C (Polynomial.eval₂RingHom HahnSeries.C (xL k) a) := by
        induction a using Polynomial.induction_on' with
        | add a1 a2 iha1 iha2 => rw [map_add, map_add, map_add, map_add, iha1, iha2]
        | monomial d c =>
          simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow]
          have hc : evalChart0 k (algebraMap k (UveChart0Ring k) c) =
              Polynomial.C (HahnSeries.C c) := by
            change evalChart0 k (Ideal.Quotient.mk _ (MvPolynomial.C c)) = _
            simp [evalChart0]
          have hx : evalChart0 k (uveX k) = Polynomial.C (xL k) := by simp [evalChart0, uveX]
          rw [hc, hx]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, Polynomial.map_monomial,
        map_mul, map_pow, hz, ha, Polynomial.C_mul_X_pow_eq_monomial]
  have hy : evalChart0 k (uveY k) = Polynomial.C (yL k) := by simp [evalChart0, uveY]
  rw [uve0Repr, map_add, map_mul, heval_base P, heval_base Q, hy, Polynomial.coeff_add,
    Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coeff_map]

lemma evalChart0_injective (k : Type u) [Field k] [CharZero k] :
    Function.Injective (evalChart0 k) := by
  rw [injective_iff_map_eq_zero]
  intro f0 hf0
  obtain ⟨P, Q, rfl⟩ := uve0Repr_surjective k f0
  have hPQ : P = 0 ∧ Q = 0 := by
    constructor
    · apply Polynomial.ext
      intro j
      have hj := congrArg (fun g => g.coeff j) hf0
      rw [evalChart0_uve0Repr_coeff, Polynomial.coeff_zero] at hj
      simpa using (ell0_pair_eq_zero (P.coeff j) (Q.coeff j) hj).1
    · apply Polynomial.ext
      intro j
      have hj := congrArg (fun g => g.coeff j) hf0
      rw [evalChart0_uve0Repr_coeff, Polynomial.coeff_zero] at hj
      simpa using (ell0_pair_eq_zero (P.coeff j) (Q.coeff j) hj).2
  rw [hPQ.1, hPQ.2]
  simp [uve0Repr]

lemma evalChart1_coeff_nonneg (k : Type u) [CommRing k] (f1 : UveChart1Ring k) (j : ℕ) :
    ∃ P : PowerSeries k, (evalChart1 k f1).coeff j = HahnSeries.ofPowerSeries ℤ k P := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f1
  have hrange : ∀ p : MvPolynomial (Fin 3) k, ∃ G : Polynomial (PowerSeries k),
      evalChart1 k (Ideal.Quotient.mk _ p) = Polynomial.map (HahnSeries.ofPowerSeries ℤ k) G := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨Polynomial.C (PowerSeries.C c), ?_⟩
      simp [evalChart1, HahnSeries.ofPowerSeries_C]
    | add p q ihp ihq =>
      obtain ⟨Gp, hp⟩ := ihp
      obtain ⟨Gq, hq⟩ := ihq
      refine ⟨Gp + Gq, ?_⟩
      rw [map_add, map_add, hp, hq, Polynomial.map_add]
    | mul_X p i ih =>
      obtain ⟨Gp, hp⟩ := ih
      rw [map_mul, map_mul, hp]
      fin_cases i
      · refine ⟨Gp * Polynomial.C PowerSeries.X, ?_⟩
        have hu : evalChart1 k (uveU k) = Polynomial.C (TL k) := by simp [evalChart1, uveU]
        change _ * evalChart1 k (uveU k) = _
        rw [hu, Polynomial.map_mul, Polynomial.map_C, ofPowerSeries_X_eq_TL]
      · refine ⟨Gp * Polynomial.C (catalanW k), ?_⟩
        have hw : evalChart1 k (uveW k) = Polynomial.C (WL k) := by simp [evalChart1, uveW]
        change _ * evalChart1 k (uveW k) = _
        rw [hw, Polynomial.map_mul, Polynomial.map_C, WL]
      · refine ⟨Gp * Polynomial.X, ?_⟩
        have hz : evalChart1 k (uveZ1 k) = Polynomial.X := by simp [evalChart1, uveZ1]
        change _ * evalChart1 k (uveZ1 k) = _
        rw [hz, Polynomial.map_mul, Polynomial.map_X]
  obtain ⟨G, hG⟩ := hrange p
  refine ⟨G.coeff j, ?_⟩
  rw [hG, Polynomial.coeff_map]

/-! #### `uveW k` is a non-zero-divisor in `UveChart1Ring k` -/

lemma uveW_mem_nonZeroDivisors (k : Type u) [Field k] :
    uveW k ∈ nonZeroDivisors (UveChart1Ring k) := by
  let Rwz := MvPolynomial (Fin 2) k
  let g : Polynomial Rwz :=
    Polynomial.X ^ 3 - Polynomial.C (MvPolynomial.X 0 ^ 2) * Polynomial.X -
      Polynomial.C (MvPolynomial.X 0)
  have hg_monic : g.Monic := by
    have h1 : (Polynomial.X ^ 3 : Polynomial Rwz).degree = 3 := Polynomial.degree_X_pow 3
    have h2 : (Polynomial.C (MvPolynomial.X 0 ^ 2) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 0) : Polynomial Rwz).degree < 3 := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
      · refine lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hsub : g = Polynomial.X ^ 3 -
        (Polynomial.C (MvPolynomial.X 0 ^ 2) * Polynomial.X + Polynomial.C (MvPolynomial.X 0)) := by
      dsimp [g]; ring
    rw [hsub]
    exact (Polynomial.monic_X_pow 3).sub_of_left (by rwa [h1])
  let toAR : UveChart1Ring k →+* AdjoinRoot g :=
    Ideal.Quotient.lift _
      (MvPolynomial.eval₂Hom ((AdjoinRoot.of g).comp MvPolynomial.C)
        ![AdjoinRoot.root g, AdjoinRoot.of g (MvPolynomial.X 0),
          AdjoinRoot.of g (MvPolynomial.X 1)])
      (by
        intro p hp
        rw [Ideal.mem_span_singleton] at hp
        obtain ⟨q, rfl⟩ := hp
        simp only [map_mul, map_sub, map_pow, MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have hroot : AdjoinRoot.root g ^ 3 - AdjoinRoot.root g * AdjoinRoot.of g (MvPolynomial.X 0) ^ 2 -
            AdjoinRoot.of g (MvPolynomial.X 0) = 0 := by
          have hr := AdjoinRoot.eval₂_root g
          simp only [g, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
            Polynomial.eval₂_mul, Polynomial.eval₂_C, map_pow] at hr
          linear_combination hr
        rw [hroot, zero_mul])
  let fromAR : AdjoinRoot g →+* UveChart1Ring k :=
    AdjoinRoot.lift
      (MvPolynomial.eval₂Hom (algebraMap k (UveChart1Ring k)) ![uveW k, uveZ1 k])
      (uveU k)
      (by
        simp only [g, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_mul, Polynomial.eval₂_C, map_pow]
        have h0 : (MvPolynomial.eval₂Hom (algebraMap k (UveChart1Ring k)) ![uveW k, uveZ1 k])
            (MvPolynomial.X 0) = uveW k := by simp
        rw [h0]
        have hrel : uveU k ^ 3 - uveU k * uveW k ^ 2 - uveW k = 0 := by
          change Ideal.Quotient.mk _ _ = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
        linear_combination hrel)
  have hleft : fromAR.comp toAR = RingHom.id (UveChart1Ring k) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, toAR, Ideal.Quotient.lift_mk,
        MvPolynomial.eval₂Hom_C, fromAR, AdjoinRoot.lift_of]
      rw [MvPolynomial.eval₂Hom_C]
      rfl
    · intro i
      fin_cases i
      · simp [toAR, fromAR, uveU]
      · simp [toAR, fromAR, uveW]
        change (MvPolynomial.eval₂Hom (algebraMap k (UveChart1Ring k)) ![uveW k, uveZ1 k])
          (MvPolynomial.X 0) = uveW k
        simp
      · simp [toAR, fromAR, uveZ1]
        change (MvPolynomial.eval₂Hom (algebraMap k (UveChart1Ring k)) ![uveW k, uveZ1 k])
          (MvPolynomial.X 1) = uveZ1 k
        simp
  rw [mem_nonZeroDivisors_iff_left]
  intro a ha
  have h1 : toAR (uveW k * a) = 0 := by rw [ha, map_zero]
  rw [map_mul] at h1
  have hw : toAR (uveW k) = AdjoinRoot.of g (MvPolynomial.X 0) := by simp [toAR, uveW]
  rw [hw] at h1
  let pb := AdjoinRoot.powerBasis' hg_monic
  have hsmul : (MvPolynomial.X 0 : Rwz) • toAR a = 0 := by
    simpa [Algebra.smul_def] using h1
  have hX0 : (MvPolynomial.X 0 : Rwz) ≠ 0 := MvPolynomial.X_ne_zero 0
  have hrepr : ∀ i, pb.basis.repr (toAR a) i = 0 := by
    intro i
    have h0 := congrArg (fun v => pb.basis.repr v i) hsmul
    simp only [map_smul, map_zero, Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hX0
  have htoAR0 : toAR a = 0 := by
    apply pb.basis.repr.injective
    apply Finsupp.ext
    intro i
    simpa using hrepr i
  have ha0 : fromAR (toAR a) = a := congrArg (fun φ => φ a) hleft
  rw [← ha0, htoAR0, map_zero]

/-! #### Main theorem of Part A.3: `Gamma(E^natural, O) = k` -/

lemma poly_comp_X_add_C_coeff_sub_one {K : Type u} [Field K] (F : Polynomial K) (η : K)
    (hd : 1 ≤ F.natDegree) :
    (F.comp (Polynomial.X + Polynomial.C η)).coeff (F.natDegree - 1) =
      F.coeff (F.natDegree - 1) + ((F.natDegree : K) * F.leadingCoeff) * η := by
  set d := F.natDegree
  have hEq : d - 1 + 1 = d := Nat.sub_add_cancel hd
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow F]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  have hsplit : ∑ i ∈ Finset.range (d + 1),
      F.coeff i * ((Polynomial.X + Polynomial.C η) ^ i).coeff (d - 1) =
      (∑ i ∈ Finset.range (d - 1),
        F.coeff i * ((Polynomial.X + Polynomial.C η) ^ i).coeff (d - 1)) +
      F.coeff (d - 1) * ((Polynomial.X + Polynomial.C η) ^ (d - 1)).coeff (d - 1) +
      F.coeff d * ((Polynomial.X + Polynomial.C η) ^ d).coeff (d - 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    conv_lhs => arg 1; rw [← hEq]
    rw [Finset.sum_range_succ]
  rw [hsplit]
  have hprev : ∑ i ∈ Finset.range (d - 1),
      F.coeff i * ((Polynomial.X + Polynomial.C η) ^ i).coeff (d - 1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hilt : i < d - 1 := Finset.mem_range.mp hi
    have hdeg : ((Polynomial.X + Polynomial.C η) ^ i).natDegree ≤ i := by
      calc ((Polynomial.X + Polynomial.C η) ^ i).natDegree
          ≤ i * (Polynomial.X + Polynomial.C η).natDegree := Polynomial.natDegree_pow_le
        _ = i * 1 := by rw [Polynomial.natDegree_X_add_C]
        _ = i := mul_one i
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hilt), mul_zero]
  have hmid : ((Polynomial.X + Polynomial.C η) ^ (d - 1)).coeff (d - 1) = 1 := by
    have hmon : ((Polynomial.X + Polynomial.C η) ^ (d - 1)).Monic :=
      (Polynomial.monic_X_add_C η).pow (d - 1)
    have hdeg : ((Polynomial.X + Polynomial.C η) ^ (d - 1)).natDegree = d - 1 := by
      rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C η),
        Polynomial.natDegree_X_add_C, mul_one]
    have hlc : ((Polynomial.X + Polynomial.C η) ^ (d - 1)).leadingCoeff = 1 := hmon.leadingCoeff
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  have htop : ((Polynomial.X + Polynomial.C η) ^ d).coeff (d - 1) = (d : K) * η := by
    rw [add_pow, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (d - 1)]
    · rw [show d - (d - 1) = 1 by omega, pow_one, mul_assoc, ← Polynomial.C_eq_natCast,
        ← map_mul, mul_comm (Polynomial.X ^ (d - 1)), Polynomial.coeff_C_mul_X_pow, if_pos rfl,
        Nat.choose_symm_of_eq_add (by omega : d = (d - 1) + 1), Nat.choose_one_right, mul_comm]
    · intro i _ hne
      rw [mul_assoc, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← map_mul,
        mul_comm (Polynomial.X ^ i), Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hne)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega : d - 1 < d + 1)) hnot
  rw [hprev, zero_add, hmid, mul_one, htop]
  change F.coeff (d - 1) + F.leadingCoeff * ((d : K) * η) = _
  ring

lemma uve_global_sections_bijective (k : Type u) [Field k] [CharZero k] :
    Function.Bijective (universalVectorExtensionHom k).appTop := by
  constructor
  · obtain ⟨x0, hx0⟩ := uve_has_k_point k
    intro a b hab
    have hcomp : (universalVectorExtensionHom k).appTop ≫ x0.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, hx0, Scheme.Hom.id_appTop]
    have ha := ConcreteCategory.congr_hom hcomp a
    have hb := ConcreteCategory.congr_hom hcomp b
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  · intro s
    let inl : Spec (.of (UveChart0Ring k)) ⟶ universalVectorExtension k :=
      Limits.pushout.inl (uveGlueLeft k) (uveGlueRight k)
    let inr : Spec (.of (UveChart1Ring k)) ⟶ universalVectorExtension k :=
      Limits.pushout.inr (uveGlueLeft k) (uveGlueRight k)
    let f0 : UveChart0Ring k := (Scheme.ΓSpecIso (.of (UveChart0Ring k))).hom (inl.appTop s)
    let f1 : UveChart1Ring k := (Scheme.ΓSpecIso (.of (UveChart1Ring k))).hom (inr.appTop s)
    have hglue : algebraMap (UveChart0Ring k) (UveOverlap0Ring k) f0 =
        uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) f1) := by
      have hcond : uveGlueLeft k ≫ inl = uveGlueRight k ≫ inr :=
        Limits.pushout.condition
      have happ := congrArg (fun g => (Scheme.ΓSpecIso (.of (UveOverlap0Ring k))).hom (g.appTop s)) hcond
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at happ
      have hl : (Scheme.ΓSpecIso (.of (UveOverlap0Ring k))).hom ((uveGlueLeft k).appTop (inl.appTop s)) =
          algebraMap (UveChart0Ring k) (UveOverlap0Ring k) f0 := by
        have hnat := Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (algebraMap (UveChart0Ring k) (UveOverlap0Ring k)))
        exact ConcreteCategory.congr_hom hnat (inl.appTop s)
      have hr : (Scheme.ΓSpecIso (.of (UveOverlap0Ring k))).hom ((uveGlueRight k).appTop (inr.appTop s)) =
          uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) f1) := by
        have hdef : (uveGlueRight k).appTop =
            (Spec.map (CommRingCat.ofHom (algebraMap (UveChart1Ring k) (UveOverlap1Ring k)))).appTop ≫
            (Spec.map (CommRingCat.ofHom (uveTransitionEquiv k).toRingHom)).appTop := by
          unfold uveGlueRight
          rw [Scheme.Hom.comp_appTop]
        rw [hdef]
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        have hnat1 := Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (uveTransitionEquiv k).toRingHom)
        have hnat2 := Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (algebraMap (UveChart1Ring k) (UveOverlap1Ring k)))
        have h1 := ConcreteCategory.congr_hom hnat1
          ((Spec.map (CommRingCat.ofHom (algebraMap (UveChart1Ring k) (UveOverlap1Ring k)))).appTop
            (inr.appTop s))
        have h2 := ConcreteCategory.congr_hom hnat2 (inr.appTop s)
        exact h1.trans (congrArg (uveFwd k) h2)
      exact hl.symm.trans (happ.trans hr)
    have heval : evalChart0 k f0 = (evalChart1 k f1).comp (Polynomial.X + Polynomial.C (etaL k)) := by
      have h1 := congrArg (evalOverlap0 k) hglue
      rw [evalOverlap0, IsLocalization.Away.lift_eq] at h1
      exact h1.trans (evalOverlap0_uveFwd k f1)
    obtain ⟨P0, Q0, hf0_repr⟩ := uve0Repr_surjective k f0
    have hcoeff0 : ∀ j : ℕ, (evalChart0 k f0).coeff j =
        Polynomial.eval₂RingHom HahnSeries.C (xL k) (P0.coeff j) +
        Polynomial.eval₂RingHom HahnSeries.C (xL k) (Q0.coeff j) * yL k := by
      intro j
      rw [hf0_repr, evalChart0_uve0Repr_coeff]
    have hdeg_eq : (evalChart0 k f0).natDegree = (evalChart1 k f1).natDegree := by
      rw [heval, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
    have hlead_eq : (evalChart0 k f0).leadingCoeff = (evalChart1 k f1).leadingCoeff := by
      rw [heval, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
        (Polynomial.monic_X_add_C (etaL k)).leadingCoeff, one_pow, mul_one]
    have hlead_const : ∃ c : k, (evalChart1 k f1).leadingCoeff = HahnSeries.C c := by
      obtain ⟨P, hP⟩ := evalChart1_coeff_nonneg k f1 (evalChart1 k f1).natDegree
      have hEq : Polynomial.eval₂RingHom HahnSeries.C (xL k) (P0.coeff (evalChart0 k f0).natDegree) +
          Polynomial.eval₂RingHom HahnSeries.C (xL k) (Q0.coeff (evalChart0 k f0).natDegree) * yL k =
          HahnSeries.ofPowerSeries ℤ k P := by
        rw [← hcoeff0, ← Polynomial.leadingCoeff, hlead_eq, Polynomial.leadingCoeff, hP]
      obtain ⟨c, hc⟩ := ell0_pair_const_of_nonneg (P0.coeff (evalChart0 k f0).natDegree)
        (Q0.coeff (evalChart0 k f0).natDegree) (fun n hn => by rw [hEq]; exact ofPowerSeries_coeff_neg k P hn)
      exact ⟨c, by rw [← hlead_eq, Polynomial.leadingCoeff, hcoeff0, hc]⟩
    obtain ⟨c, hc_lead⟩ := hlead_const
    have hd0 : (evalChart1 k f1).natDegree = 0 := by
      by_contra hdne
      have hd1 : 1 ≤ (evalChart1 k f1).natDegree := Nat.one_le_iff_ne_zero.mpr hdne
      have hf1_ne : evalChart1 k f1 ≠ 0 := fun h0 => hdne (by simp [h0])
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hlc0 : (evalChart1 k f1).leadingCoeff = 0 := by rw [hc_lead, hc0, map_zero]
        exact Polynomial.leadingCoeff_ne_zero.mpr hf1_ne hlc0
      have hsub1 := congrArg (fun g => g.coeff ((evalChart1 k f1).natDegree - 1)) heval
      rw [poly_comp_X_add_C_coeff_sub_one (evalChart1 k f1) (etaL k) hd1, hc_lead] at hsub1
      obtain ⟨P1, hP1⟩ := evalChart1_coeff_nonneg k f1 ((evalChart1 k f1).natDegree - 1)
      have hres := congrArg (fun F : LaurentSeries k => (F * omegaL k).coeff (-1)) hsub1
      have hresL : ((evalChart0 k f0).coeff ((evalChart1 k f1).natDegree - 1) * omegaL k).coeff (-1) = 0 := by
        rw [hcoeff0]
        exact ell0_pair_mul_omegaL_coeff_neg_one k _ _
      have hresR1 : ((evalChart1 k f1).coeff ((evalChart1 k f1).natDegree - 1) * omegaL k).coeff (-1) = 0 := by
        rw [hP1, omegaL, ← map_mul]
        exact ofPowerSeries_coeff_neg k (P1 * omegaP k) (by omega)
      have hresR2 : (((((evalChart1 k f1).natDegree : LaurentSeries k) * HahnSeries.C c) * etaL k) *
          omegaL k).coeff (-1) = ((evalChart1 k f1).natDegree : k) * c := by
        have hcast : ((evalChart1 k f1).natDegree : LaurentSeries k) * HahnSeries.C c =
            HahnSeries.C (((evalChart1 k f1).natDegree : k) * c) := by
          rw [map_mul, map_natCast]
        rw [hcast, mul_assoc, C_mul_coeff, etaL_mul_omegaL_coeff_neg_one, mul_one]
      rw [hresL, add_mul, HahnSeries.coeff_add, hresR1, zero_add, hresR2] at hres
      have hmul0 : ((evalChart1 k f1).natDegree : k) * c = 0 := hres.symm
      exact (mul_eq_zero.mp hmul0).elim (Nat.cast_ne_zero.mpr hdne) hc_ne
    have hf0_const : f0 = algebraMap k (UveChart0Ring k) c := by
      apply evalChart0_injective k
      have hdeg0 : (evalChart0 k f0).natDegree = 0 := hdeg_eq.trans hd0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have hlc : (evalChart0 k f0).coeff 0 = HahnSeries.C c := by
        rw [← hdeg0, ← Polynomial.leadingCoeff, hlead_eq, hc_lead]
      rw [hlc]
      change Polynomial.C (HahnSeries.C c) = evalChart0 k (Ideal.Quotient.mk _ (MvPolynomial.C c))
      simp [evalChart0]
    have hf1_const : f1 = algebraMap k (UveChart1Ring k) c := by
      have h1 : algebraMap (UveChart1Ring k) (UveOverlap1Ring k) f1 =
          algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (algebraMap k (UveChart1Ring k) c) := by
        apply (uveTransitionEquiv k).injective
        change uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) f1) =
          uveFwd k (algebraMap (UveChart1Ring k) (UveOverlap1Ring k) (algebraMap k (UveChart1Ring k) c))
        rw [← hglue, hf0_const, uveFwd, IsLocalization.Away.lift_eq]
        change (algebraMap (UveChart0Ring k) (UveOverlap0Ring k)) (algebraMap k (UveChart0Ring k) c) =
          uveFwdBase k (Ideal.Quotient.mk _ (MvPolynomial.C c))
        simp [uveFwdBase]
      have hle : Submonoid.powers (uveW k) ≤ nonZeroDivisors (UveChart1Ring k) := by
        rintro _ ⟨n, rfl⟩
        exact Submonoid.pow_mem (nonZeroDivisors (UveChart1Ring k)) (uveW_mem_nonZeroDivisors k) n
      exact IsLocalization.injective (UveOverlap1Ring k) hle h1
    refine ⟨(Scheme.ΓSpecIso (.of k)).inv c, ?_⟩
    let t := (universalVectorExtensionHom k).appTop ((Scheme.ΓSpecIso (.of k)).inv c)
    have h_inl : inl.appTop t = inl.appTop s := by
      apply (Scheme.ΓSpecIso (.of (UveChart0Ring k))).commRingCatIsoToRingEquiv.injective
      change (Scheme.ΓSpecIso (.of (UveChart0Ring k))).hom (inl.appTop t) = f0
      rw [hf0_const]
      have hcomp : inl ≫ universalVectorExtensionHom k =
          Spec.map (CommRingCat.ofHom (algebraMap k (UveChart0Ring k))) := by
        unfold universalVectorExtensionHom
        exact Limits.pushout.inl_desc _ _ _
      have happ : inl.appTop t = (Spec.map (CommRingCat.ofHom (algebraMap k (UveChart0Ring k)))).appTop
          ((Scheme.ΓSpecIso (.of k)).inv c) := by
        dsimp [t]
        rw [← hcomp, Scheme.Hom.comp_appTop]
        rfl
      rw [happ]
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (algebraMap k (UveChart0Ring k)))
      have h1 := ConcreteCategory.congr_hom hnat ((Scheme.ΓSpecIso (.of k)).inv c)
      have h2 : (Scheme.ΓSpecIso (.of k)).hom ((Scheme.ΓSpecIso (.of k)).inv c) = c :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id c
      exact h1.trans (by
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
        rw [h2])
    have h_inr : inr.appTop t = inr.appTop s := by
      apply (Scheme.ΓSpecIso (.of (UveChart1Ring k))).commRingCatIsoToRingEquiv.injective
      change (Scheme.ΓSpecIso (.of (UveChart1Ring k))).hom (inr.appTop t) = f1
      rw [hf1_const]
      have hcomp : inr ≫ universalVectorExtensionHom k =
          Spec.map (CommRingCat.ofHom (algebraMap k (UveChart1Ring k))) := by
        unfold universalVectorExtensionHom
        exact Limits.pushout.inr_desc _ _ _
      have happ : inr.appTop t = (Spec.map (CommRingCat.ofHom (algebraMap k (UveChart1Ring k)))).appTop
          ((Scheme.ΓSpecIso (.of k)).inv c) := by
        dsimp [t]
        rw [← hcomp, Scheme.Hom.comp_appTop]
        rfl
      rw [happ]
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (algebraMap k (UveChart1Ring k)))
      have h1 := ConcreteCategory.congr_hom hnat ((Scheme.ΓSpecIso (.of k)).inv c)
      have h2 : (Scheme.ΓSpecIso (.of k)).hom ((Scheme.ΓSpecIso (.of k)).inv c) = c :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of k)).inv_hom_id c
      exact h1.trans (by
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
        rw [h2])
    let 𝒰 : (universalVectorExtension k).OpenCover :=
      Scheme.IsLocallyDirected.openCover (span (uveGlueLeft k) (uveGlueRight k))
    apply (universalVectorExtension k).IsSheaf.section_ext
    intro x _
    obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x
    refine ⟨(𝒰.f i) ''ᵁ ⊤, le_top, ⟨y, trivial, hy⟩, ?_⟩
    have htop : (𝒰.f i).appTop t = (𝒰.f i).appTop s := by
      rcases i with (_ | _ | _)
      · have hcomm : 𝒰.f .zero = uveGlueLeft k ≫ inl := by
          change colimit.ι (span (uveGlueLeft k) (uveGlueRight k)) .zero =
            uveGlueLeft k ≫ colimit.ι (span (uveGlueLeft k) (uveGlueRight k)) .left
          exact (colimit.w (span (uveGlueLeft k) (uveGlueRight k)) WalkingSpan.Hom.fst).symm
        change (𝒰.f .zero).appTop t = (𝒰.f .zero).appTop s
        rw [hcomm, Scheme.Hom.comp_appTop]
        change (uveGlueLeft k).appTop (inl.appTop t) = (uveGlueLeft k).appTop (inl.appTop s)
        rw [h_inl]
      · exact h_inl
      · exact h_inr
    have hfac : (universalVectorExtension k).presheaf.map (homOfLE le_top).op ≫
        ((𝒰.f i).appIso ⊤).hom = (𝒰.f i).appTop := by
      rw [Scheme.Hom.appIso_hom, ← Category.assoc, Scheme.Hom.naturality, Category.assoc,
        ← Functor.map_comp, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE,
        Category.assoc, ← Functor.map_comp]
      congr 1
    apply ((𝒰.f i).appIso ⊤).commRingCatIsoToRingEquiv.injective
    change ((universalVectorExtension k).presheaf.map (homOfLE le_top).op ≫
        ((𝒰.f i).appIso ⊤).hom) t =
      ((universalVectorExtension k).presheaf.map (homOfLE le_top).op ≫
        ((𝒰.f i).appIso ⊤).hom) s
    rw [hfac]
    exact htop

end OMAProofA

namespace OMAProofB

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct


lemma le_preimage_top {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens) : U ≤ f ⁻¹ᵁ ⊤ :=
  le_top.trans_eq (Scheme.Hom.preimage_top f).symm

lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) (h : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop := by
  rw [Scheme.Hom.appTop]
  change f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl = f.app ⊤
  exact Scheme.Hom.appLE_eq_app f

lemma isIso_inr_of_isPushout {C : Type*} [Category C] {A B D E : C}
    {f : A ⟶ B} {g : A ⟶ D} {inl : B ⟶ E} {inr : D ⟶ E}
    (hP : IsPushout f g inl inr) [IsIso f] : IsIso inr := by
  refine ⟨⟨hP.desc (inv f ≫ g) (𝟙 D) (by simp), ?_, ?_⟩⟩
  · exact hP.inr_desc _ _ _
  · apply hP.hom_ext
    · rw [hP.inl_desc_assoc, Category.assoc, ← hP.w, IsIso.inv_hom_id_assoc, Category.comp_id]
    · rw [hP.inr_desc_assoc, Category.id_comp, Category.comp_id]

lemma includeLeftRingHom_injective {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Flat R A] (hb : Function.Injective (algebraMap R B)) :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B) := by
  have hlin : Function.Injective (LinearMap.lTensor A (Algebra.linearMap R B)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (Algebra.linearMap R B) hb
  intro x y hxy
  have h1 : LinearMap.lTensor A (Algebra.linearMap R B) (x ⊗ₜ[R] (1 : R)) =
      LinearMap.lTensor A (Algebra.linearMap R B) (y ⊗ₜ[R] (1 : R)) := by
    simpa using hxy
  have h2 := congrArg (TensorProduct.rid R A) (hlin h1)
  simpa using h2

section LocalResidue

/-- For a local ring `R`, the quotient residue field `IsLocalRing.ResidueField R` is canonically
isomorphic to `Ideal.ResidueField (IsLocalRing.maximalIdeal R)`. -/
noncomputable def localResidueEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    IsLocalRing.ResidueField R ≃+* (IsLocalRing.maximalIdeal R).ResidueField := by
  let m := IsLocalRing.maximalIdeal R
  have hinj : Function.Injective (algebraMap (R ⧸ m) m.ResidueField) :=
    m.injective_algebraMap_quotient_residueField
  have hsurj : Function.Surjective (algebraMap (R ⧸ m) m.ResidueField) := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl z
    have hsu : IsUnit s := IsLocalRing.notMem_maximalIdeal.mp hs
    obtain ⟨u, rfl⟩ := hsu
    refine ⟨Ideal.Quotient.mk m (a * (u⁻¹ : Rˣ)), ?_⟩
    rw [Ideal.algebraMap_quotient_residueField_mk]
    rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime m) m.ResidueField]
    congr 1
    rw [IsLocalization.eq_mk'_iff_mul_eq]
    simp [← map_mul, mul_assoc]
  exact RingEquiv.ofBijective (algebraMap (R ⧸ m) m.ResidueField) ⟨hinj, hsurj⟩

lemma localResidueEquiv_residue (R : Type u) [CommRing R] [IsLocalRing R] (r : R) :
    localResidueEquiv R (IsLocalRing.residue R r) =
      algebraMap R (IsLocalRing.maximalIdeal R).ResidueField r := by
  change algebraMap (R ⧸ IsLocalRing.maximalIdeal R) _ (Ideal.Quotient.mk _ r) = _
  exact Ideal.algebraMap_quotient_residueField_mk (IsLocalRing.maximalIdeal R) r

end LocalResidue

section StepB1

/-- Lift a `k`-point of a smooth special fiber over a complete DVR `R` to an `R`-section
factoring through an affine open neighborhood `U` of the image point. -/
lemma exists_section_of_smooth_special_fiber
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of R))
    [Flat f] [LocallyOfFiniteType f]
    (hsm : Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))))
    (x₀ : Spec (.of (IsLocalRing.ResidueField R)) ⟶
      Limits.pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))))
    (hx₀ : x₀ ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) =
      𝟙 (Spec (.of (IsLocalRing.ResidueField R)))) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (s : Spec (.of R) ⟶ X) (σ : Γ(X, U) →+* R),
      Nonempty U ∧
      s ≫ f = 𝟙 (Spec (.of R)) ∧
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) ≫ s =
        x₀ ≫ Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) ∧
      (∀ r : R, σ (f.appLE ⊤ U (le_preimage_top f U) ((Scheme.ΓSpecIso (.of R)).inv r)) = r) := by
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let res : Spec (.of k) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let X_k := Limits.pullback f res
  let i_k : X_k ⟶ X := Limits.pullback.fst f res
  let f_k : X_k ⟶ Spec (.of k) := Limits.pullback.snd f res
  have : IsLocallyNoetherian (Spec (.of R)) := inferInstance
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  -- Image of the closed point of Spec k in X
  let pt : X := (x₀ ≫ i_k) (IsLocalRing.closedPoint k)
  let j := X.affineCover.idx pt
  let U : X.Opens := (X.affineCover.f j).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (X.affineCover.f j)
  have hptU : pt ∈ U := X.affineCover.covers pt
  have hUne : Nonempty U := ⟨⟨pt, hptU⟩⟩
  let A := Γ(X, U)
  -- Express hU.fromSpec ≫ f as Spec.map φ
  have hfrom_appTop : hU.fromSpec.appTop =
      X.presheaf.map (homOfLE le_top).op ≫ (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [← appLE_top_top hU.fromSpec (le_preimage_top hU.fromSpec ⊤)]
    dsimp only [Scheme.Hom.appLE]
    rw [hU.fromSpec_app_of_le ⊤ le_top]
    simp only [Category.assoc, ← Functor.map_comp]
    have hid : (Spec Γ(X, U)).presheaf.map
        ((homOfLE (le_top : hU.fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op ≫
          (homOfLE (le_preimage_top hU.fromSpec ⊤)).op) = 𝟙 _ := by
      rw [Subsingleton.elim
        ((homOfLE (le_top : hU.fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op ≫
          (homOfLE (le_preimage_top hU.fromSpec ⊤)).op)
        (𝟙 (Opposite.op ⊤))]
      exact CategoryTheory.Functor.map_id _ _
    rw [hid, Category.comp_id]
  have hfrom_app : (hU.fromSpec ≫ f).appTop =
      f.appLE ⊤ U (le_preimage_top f U) ≫ (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.comp_appTop, hfrom_appTop, ← Category.assoc,
      ← appLE_top_top f (le_preimage_top f ⊤), Scheme.Hom.appLE_map]
  let φ : CommRingCat.of R ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U (le_preimage_top f U)
  have hfrom_eq : hU.fromSpec ≫ f = Spec.map φ := by
    obtain ⟨ψ₀, hψ₀⟩ := Spec.map_surjective (hU.fromSpec ≫ f)
    have hψ₀_eq : ψ₀ = φ := by
      have h1 : ψ₀ = ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec.map ψ₀).appTop) ≫
          (Scheme.ΓSpecIso Γ(X, U)).hom := by
        rw [← Scheme.ΓSpecIso_inv_naturality ψ₀, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h1, hψ₀, hfrom_app, ← Category.assoc, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [← hψ₀, hψ₀_eq]
  let : Algebra R A := φ.hom.toAlgebra
  have hφ_eq : φ = CommRingCat.ofHom (algebraMap R A) := rfl
  -- Flat and FinitePresentation of A over R
  have hflatA : Module.Flat R A := by
    have hfU : Flat (hU.fromSpec ≫ f) := inferInstance
    rw [hfrom_eq, hφ_eq, HasRingHomProperty.Spec_iff (P := @Flat)] at hfU
    exact RingHom.flat_algebraMap_iff.mp hfU
  have hfpA : Algebra.FinitePresentation R A := by
    have hfU : LocallyOfFinitePresentation (hU.fromSpec ≫ f) := inferInstance
    rw [hfrom_eq, hφ_eq, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)] at hfU
    exact RingHom.finitePresentation_algebraMap.mp hfU
  -- Smoothness of the fiber m.Fiber A over m.ResidueField
  let p_m : PrimeSpectrum R := ⟨m, inferInstance⟩
  have hsm_fib_f : Smooth (f.fiberToSpecResidueField p_m) := by
    let eR : (Spec (.of R)).residueField p_m ≅ CommRingCat.of k :=
      Scheme.Spec.residueFieldIso (.of R) p_m ≪≫ (localResidueEquiv R).symm.toCommRingCatIso
    have heR_comm : Spec.map eR.hom ≫ (Spec (.of R)).fromSpecResidueField p_m = res := by
      rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p_m,
        ← Spec.map_comp_assoc]
      dsimp [eR, res]
      rw [Iso.inv_hom_id_assoc, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      ext r
      change (localResidueEquiv R).symm (algebraMap R m.ResidueField r) = IsLocalRing.residue R r
      rw [← localResidueEquiv_residue R r, RingEquiv.symm_apply_apply]
    have hpb1 : IsPullback (f.fiberι p_m) (f.fiberToSpecResidueField p_m)
        f ((Spec (.of R)).fromSpecResidueField p_m) :=
      IsPullback.of_hasPullback f ((Spec (.of R)).fromSpecResidueField p_m)
    have hpb2 : IsPullback i_k (f_k ≫ Spec.map eR.hom)
        f ((Spec (.of R)).fromSpecResidueField p_m) := by
      refine IsPullback.of_iso (IsPullback.of_hasPullback f res) (Iso.refl _) (Iso.refl _)
        (Scheme.Spec.mapIso eR.op) (Iso.refl _) ?_ ?_ (by simp) ?_
      · simp [i_k]
      · simp [f_k]; rfl
      · change res ≫ 𝟙 _ = Spec.map eR.hom ≫ (Spec (.of R)).fromSpecResidueField p_m
        rw [Category.comp_id, heR_comm]
    let e_fib : f.fiber p_m ≅ X_k := hpb1.isoIsPullback _ _ hpb2
    have htri : e_fib.hom ≫ (f_k ≫ Spec.map eR.hom) = f.fiberToSpecResidueField p_m :=
      hpb1.isoIsPullback_hom_snd _ _ hpb2
    rw [← htri]
    have : Smooth f_k := hsm
    have : IsIso (Spec.map eR.hom) := inferInstance
    exact MorphismProperty.comp_mem @Smooth.{u} _ _ inferInstance
      (MorphismProperty.comp_mem @Smooth.{u} _ _ hsm inferInstance)
  have hsm_fib_A : Algebra.FormallySmooth m.ResidueField (m.Fiber A) := by
    have hsm_U : Smooth ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiberToSpecResidueField p_m) := by
      rw [← hφ_eq, ← hfrom_eq]
      dsimp only [Scheme.Hom.fiberToSpecResidueField]
      rw [← pullbackRightPullbackFstIso_inv_snd_snd]
      have hsm_snd : Smooth (Limits.pullback.snd f ((Spec (.of R)).fromSpecResidueField p_m)) :=
        hsm_fib_f
      have hsm_inv : Smooth (pullbackRightPullbackFstIso f
          ((Spec (.of R)).fromSpecResidueField p_m) hU.fromSpec).inv :=
        inferInstanceAs (Smooth _)
      exact MorphismProperty.comp_mem @Smooth.{u} _ _ hsm_inv
        (MorphismProperty.comp_mem @Smooth.{u} _ _ inferInstance hsm_snd)
    rw [← RingHom.formallySmooth_algebraMap]
    refine RingHom.Smooth.formallySmooth ?_
    rw [← CommRingCat.hom_ofHom (algebraMap m.ResidueField (m.Fiber A)),
      ← HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
    let e := Spec.fiberToSpecResidueFieldIso R A p_m
    have hw : e.inv.left ≫ ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiberToSpecResidueField p_m) ≫
        e.hom.right = Spec.map (CommRingCat.ofHom (algebraMap m.ResidueField (m.Fiber A))) := by
      have h1 : e.hom.left ≫ Spec.map (CommRingCat.ofHom (algebraMap m.ResidueField (m.Fiber A))) =
          ((Spec.map (CommRingCat.ofHom (algebraMap R A))).fiberToSpecResidueField p_m) ≫ e.hom.right :=
        e.hom.w
      rw [← h1, ← Category.assoc]
      have h2 : e.inv.left ≫ e.hom.left = 𝟙 _ := congrArg CommaMorphism.left e.inv_hom_id
      rw [h2, Category.id_comp]
    rw [← hw]
    have : IsIso e.inv.left := (Arrow.leftFunc.mapIso e.symm).isIso_hom
    have : IsIso e.hom.right := (Arrow.rightFunc.mapIso e).isIso_hom
    exact MorphismProperty.comp_mem @Smooth.{u} _ _ inferInstance
      (MorphismProperty.comp_mem @Smooth.{u} _ _ hsm_U inferInstance)
  -- Factor x₀ ≫ i_k through hU.fromSpec
  have hrange : Set.range (x₀ ≫ i_k) ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨z, rfl⟩
    rw [hU.range_fromSpec]
    have hz : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [hz]
    exact hptU
  let x_U : Spec (.of k) ⟶ Spec Γ(X, U) := IsOpenImmersion.lift hU.fromSpec (x₀ ≫ i_k) hrange
  have hx_U : x_U ≫ hU.fromSpec = x₀ ≫ i_k := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨ψ_cat, hψ_cat⟩ := Spec.map_surjective x_U
  have hψ_comp : ψ_cat.hom.comp (algebraMap R A) = IsLocalRing.residue R := by
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap R A) ≫ ψ_cat) = res := by
      rw [Spec.map_comp, hψ_cat, ← hφ_eq, ← hfrom_eq, ← Category.assoc, hx_U,
        Category.assoc, Limits.pullback.condition, ← Category.assoc, hx₀, Category.id_comp]
    have h2 : CommRingCat.ofHom (algebraMap R A) ≫ ψ_cat =
        CommRingCat.ofHom (IsLocalRing.residue R) := Spec.map_inj.mp h1
    exact congrArg CommRingCat.Hom.hom h2
  let ψₐ : A →ₐ[R] R ⧸ m :=
    { toRingHom := ψ_cat.hom
      commutes' := fun r => by
        change ψ_cat.hom (algebraMap R A r) = IsLocalRing.residue R r
        exact congrArg (fun g => g r) hψ_comp }
  -- Smoothness at q = ker ψₐ, lift to R via completeness
  let q : Ideal A := RingHom.ker ψₐ.toRingHom
  have : q.IsPrime := RingHom.ker_isPrime ψₐ.toRingHom
  have : q.LiesOver m := by
    constructor
    ext r
    change r ∈ m ↔ ψₐ (algebraMap R A r) = 0
    rw [ψₐ.commutes]
    exact (IsLocalRing.residue_eq_zero_iff r).symm
  have : Algebra.IsSmoothAt R q :=
    Algebra.IsSmoothAt.of_formallySmooth_fiber (R := R) (S := A) m q
  obtain ⟨g, hgq, hsm_g⟩ := Algebra.IsSmoothAt.exists_notMem_smooth (R := R) (A := A) q
  have hψg_unit : IsUnit (ψₐ g) := by
    let : Field (R ⧸ m) := Ideal.Quotient.field m
    have hne : ψₐ g ≠ 0 := hgq
    exact isUnit_iff_exists_inv.mpr ⟨(ψₐ g)⁻¹, mul_inv_cancel₀ hne⟩
  let ψ' : Localization.Away g →ₐ[R] R ⧸ m :=
    IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := ψₐ) (by
      rintro ⟨_, n, rfl⟩
      simpa only [map_pow] using hψg_unit.pow n)
  have : Algebra.FormallySmooth R (Localization.Away g) := hsm_g.formallySmooth
  obtain ⟨σ', hσ'⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := m) ψ'
  let σ : A →ₐ[R] R := σ'.comp (IsScalarTower.toAlgHom R A (Localization.Away g))
  have hσ_mod : (Ideal.Quotient.mkₐ R m).comp σ = ψₐ := by
    ext a
    change Ideal.Quotient.mk m (σ' (algebraMap A (Localization.Away g) a)) = ψₐ a
    have h1 := AlgHom.congr_fun hσ' (algebraMap A (Localization.Away g) a)
    change Ideal.Quotient.mk m (σ' (algebraMap A (Localization.Away g) a)) =
      ψ' (algebraMap A (Localization.Away g) a) at h1
    rw [h1]
    dsimp only [ψ']
    rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
    rfl
  -- Build section s : Spec R ⟶ X
  let s : Spec (.of R) ⟶ X := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ hU.fromSpec
  refine ⟨U, hU, s, σ.toRingHom, hUne, ?_, ?_, fun r => σ.commutes r⟩
  · dsimp [s]
    rw [Category.assoc, hfrom_eq, hφ_eq, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom (σ : A →+* R) = 𝟙 _ := by
      apply CommRingCat.hom_ext
      ext r
      exact σ.commutes r
    rw [hcomp, Spec.map_id]
  · dsimp [s, res]
    rw [← Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (σ : A →+* R) ≫ CommRingCat.ofHom (IsLocalRing.residue R) =
        ψ_cat := by
      apply CommRingCat.hom_ext
      ext a
      exact AlgHom.congr_fun hσ_mod a
    rw [hcomp, hψ_cat, hx_U]

end StepB1

section StepB2

/-- Flatness + injective `R → L` + integral `L`-fiber implies `X` is integral. -/
lemma isIntegral_of_flat_of_isIntegral_fiber
    (R : Type u) [CommRing R]
    (L : Type u) [CommRing L] [Algebra R L] (hL : Function.Injective (algebraMap R L))
    (X : Scheme.{u}) (f : X ⟶ Spec (.of R)) [Flat f]
    [hInt : IsIntegral (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L))))] :
    IsIntegral X := by
  let gL : Spec (.of L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let X_L := Limits.pullback f gL
  let i_L : X_L ⟶ X := Limits.pullback.fst f gL
  let f_L : X_L ⟶ Spec (.of L) := Limits.pullback.snd f gL
  have hH : IsPullback i_L f_L f gL := IsPullback.of_hasPullback f gL
  -- Step 1: On every affine open V of X, i_L.app V is injective.
  have hinj_aff : ∀ (V : X.Opens) (hV : IsAffineOpen V), Function.Injective (i_L.app V) := by
    intro V hV
    have htopR : IsAffineOpen (⊤ : (Spec (.of R)).Opens) := isAffineOpen_top _
    have htopL : IsAffineOpen (⊤ : (Spec (.of L)).Opens) := isAffineOpen_top _
    have hUY : i_L ⁻¹ᵁ V ⊓ f_L ⁻¹ᵁ ⊤ = i_L ⁻¹ᵁ V := by simp
    have hIso : IsIso (pushoutSection hH (le_preimage_top gL ⊤) (le_preimage_top f V) hUY.symm) :=
      isIso_pushoutSection_of_isAffineOpen hH (le_preimage_top gL ⊤) (le_preimage_top f V) hUY.symm htopR htopL hV
    have hP : IsPushout (f.appLE ⊤ V (le_preimage_top f V)) (gL.appLE ⊤ ⊤ (le_preimage_top gL ⊤))
        (i_L.appLE V (i_L ⁻¹ᵁ V) le_rfl) (f_L.appLE ⊤ (i_L ⁻¹ᵁ V) (le_preimage_top f_L _)) :=
      (isIso_pushoutSection_iff hH (le_preimage_top gL ⊤) (le_preimage_top f V) hUY.symm).mp hIso
    -- Transport to R → Γ(X, V) and R → L via ΓSpecIso
    let φV : CommRingCat.of R ⟶ Γ(X, V) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V (le_preimage_top f V)
    let : Algebra R Γ(X, V) := φV.hom.toAlgebra
    have hflatV : Module.Flat R Γ(X, V) := by
      have hfV : (f.appLE ⊤ V (le_preimage_top f V)).hom.Flat :=
        f.flat_appLE htopR hV (le_preimage_top f V)
      have h1 : RingHom.Flat φV.hom :=
        RingHom.Flat.comp (RingHom.Flat.of_bijective (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective) hfV
      exact RingHom.flat_algebraMap_iff.mp h1
    have hP_std : IsPushout (CommRingCat.ofHom (algebraMap R Γ(X, V)))
        (CommRingCat.ofHom (algebraMap R L))
        (i_L.appLE V (i_L ⁻¹ᵁ V) le_rfl)
        ((Scheme.ΓSpecIso (.of L)).inv ≫ f_L.appLE ⊤ (i_L ⁻¹ᵁ V) (le_preimage_top f_L _)) := by
      refine IsPushout.of_iso hP (Scheme.ΓSpecIso (.of R)) (Iso.refl _)
        (Scheme.ΓSpecIso (.of L)) (Iso.refl _) ?_ ?_ (by simp) ?_
      · rw [Iso.refl_hom, Category.comp_id]
        change f.appLE ⊤ V (le_preimage_top f V) =
          (Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv ≫
            f.appLE ⊤ V (le_preimage_top f V)
        rw [Iso.hom_inv_id_assoc]
      ·         rw [appLE_top_top, ← Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · simp
    have hP_tp : IsPushout (CommRingCat.ofHom (algebraMap R Γ(X, V)))
        (CommRingCat.ofHom (algebraMap R L))
        (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(X, V) →+* Γ(X, V) ⊗[R] L))
        (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : L →+* Γ(X, V) ⊗[R] L)) :=
      CommRingCat.isPushout_tensorProduct R Γ(X, V) L
    let e := hP_tp.isoIsPushout _ _ hP_std
    have hinl : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : Γ(X, V) →+* Γ(X, V) ⊗[R] L) ≫
        e.hom = i_L.appLE V (i_L ⁻¹ᵁ V) le_rfl :=
      hP_tp.inl_isoIsPushout_hom _ _ hP_std
    have hinj_tp : Function.Injective (Algebra.TensorProduct.includeLeftRingHom : Γ(X, V) →+* Γ(X, V) ⊗[R] L) :=
      includeLeftRingHom_injective hL
    have hinj_le : Function.Injective (i_L.appLE V (i_L ⁻¹ᵁ V) le_rfl) := by
      rw [← hinl]
      exact e.commRingCatIsoToRingEquiv.injective.comp hinj_tp
    simpa [Scheme.Hom.appLE_eq_app] using hinj_le
  -- Step 2: By sheaf property, i_L.app W is injective for every open W.
  have hinj_all : ∀ (W : X.Opens), Function.Injective (i_L.app W) := by
    intro W a b hab
    apply X.IsSheaf.section_ext
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
    have hVW' : V ≤ W := hVW
    refine ⟨V, hVW', hxV, ?_⟩
    apply hinj_aff V hV
    have hnat := ConcreteCategory.congr_hom (i_L.naturality (homOfLE hVW').op)
    have ha := hnat a
    have hb := hnat b
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at ha hb
    change i_L.app V (X.presheaf.map (homOfLE hVW').op a) =
      X_L.presheaf.map ((TopologicalSpace.Opens.map i_L.base).map (homOfLE hVW')).op (i_L.app W a) at ha
    change i_L.app V (X.presheaf.map (homOfLE hVW').op b) =
      X_L.presheaf.map ((TopologicalSpace.Opens.map i_L.base).map (homOfLE hVW')).op (i_L.app W b) at hb
    rw [ha, hb, hab]
  -- Step 3: Deduce IsIntegral X
  refine ⟨⟨i_L (Classical.arbitrary X_L)⟩, fun W hW => ?_⟩
  have hntW : Nontrivial Γ(X, W) := by
    obtain ⟨⟨x, hx⟩⟩ := hW
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
    have hVne : Nonempty (Spec Γ(X, V)) := by
      have hx_im : x ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hxV
      obtain ⟨y, _⟩ := hx_im
      exact ⟨y⟩
    have hntV : Nontrivial Γ(X, V) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      obtain ⟨y⟩ := hVne
      exact (PrimeSpectrum.isEmpty_iff_subsingleton.mpr hsub).false y
    by_contra hsubW
    rw [not_nontrivial_iff_subsingleton] at hsubW
    have h01 : (0 : Γ(X, W)) = 1 := Subsingleton.elim _ _
    have := congrArg (X.presheaf.map (homOfLE (hVW : V ≤ W)).op) h01
    simp at this
  have hntWL : Nontrivial Γ(X_L, i_L ⁻¹ᵁ W) := (hinj_all W).nontrivial
  have hWL_ne : Nonempty (i_L ⁻¹ᵁ W) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hbot : i_L ⁻¹ᵁ W = ⊥ := eq_bot_iff.mpr fun x hx => (hemp.false ⟨x, hx⟩).elim
    have : Subsingleton Γ(X_L, i_L ⁻¹ᵁ W) := by
      rw [hbot]
      exact inferInstance
    exact not_subsingleton Γ(X_L, i_L ⁻¹ᵁ W) inferInstance
  have : IsDomain Γ(X_L, i_L ⁻¹ᵁ W) := hInt.component_integral (i_L ⁻¹ᵁ W)
  exact Function.Injective.isDomain (i_L.app W).hom (hinj_all W)

end StepB2

section StepB3

/-- If a global section `a` of `X` restricts to `0` on the special fiber `X_k` (over `R / (t)`),
then `a = t_X * b` for some global section `b` of `X`. -/
lemma exists_mul_uniformizer_of_appTop_fiber_eq_zero
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (L : Type u) [Field L] [Algebra R L] (hL : Function.Injective (algebraMap R L))
    (X : Scheme.{u}) (f : X ⟶ Spec (.of R)) [Flat f]
    [hInt : IsIntegral (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L))))]
    (t : R) (ht_ne : t ≠ 0) (hm_eq : IsLocalRing.maximalIdeal R = Ideal.span {t})
    (a : Γ(X, ⊤))
    (ha : (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).appTop a = 0) :
    ∃ b : Γ(X, ⊤), a = f.appTop ((Scheme.ΓSpecIso (.of R)).inv t) * b := by
  let m := IsLocalRing.maximalIdeal R
  let k := IsLocalRing.ResidueField R
  let res : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let X_k := Limits.pullback f res
  let i_k : X_k ⟶ X := Limits.pullback.fst f res
  let f_k : X_k ⟶ Spec (.of k) := Limits.pullback.snd f res
  let gL : Spec (.of L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let X_L := Limits.pullback f gL
  let i_L : X_L ⟶ X := Limits.pullback.fst f gL
  let f_L : X_L ⟶ Spec (.of L) := Limits.pullback.snd f gL
  have : IsIntegral X := isIntegral_of_flat_of_isIntegral_fiber R L hL X f
  let tW (W : X.Opens) : Γ(X, W) :=
    f.appLE ⊤ W (le_preimage_top f W) ((Scheme.ΓSpecIso (.of R)).inv t)
  have htW_res : ∀ (W₁ W₂ : X.Opens) (h : W₁ ≤ W₂),
      X.presheaf.map (homOfLE h).op (tW W₂) = tW W₁ := by
    intro W₁ W₂ h
    change (f.appLE ⊤ W₂ (le_preimage_top f W₂) ≫ X.presheaf.map (homOfLE h).op)
      ((Scheme.ΓSpecIso (.of R)).inv t) = _
    rw [Scheme.Hom.appLE_map]
  -- Left multiplication by tW is injective on every open W
  have htW_inj : ∀ (W : X.Opens), Function.Injective (fun x : Γ(X, W) => tW W * x) := by
    intro W x y hxy
    by_cases hW : Nonempty W
    · have : IsDomain Γ(X, W) := IsIntegral.component_integral W
      have htW_ne : tW W ≠ 0 := by
        intro hzero
        have h1 : i_L.app W (tW W) = 0 := by rw [hzero, map_zero]
        have h2 : i_L.app W (tW W) =
            f_L.appLE ⊤ (i_L ⁻¹ᵁ W) (le_preimage_top f_L _) ((Scheme.ΓSpecIso (.of L)).inv (algebraMap R L t)) := by
          have hcomm : f.appLE ⊤ W (le_preimage_top f W) ≫ i_L.appLE W (i_L ⁻¹ᵁ W) le_rfl =
              gL.appLE ⊤ ⊤ (le_preimage_top gL ⊤) ≫ f_L.appLE ⊤ (i_L ⁻¹ᵁ W) (le_preimage_top f_L _) := by
            rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
            dsimp only [i_L, f_L]
            simp only [Limits.pullback.condition]
          have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R L))
          have h3 : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ W (le_preimage_top f W) ≫ i_L.app W =
              CommRingCat.ofHom (algebraMap R L) ≫ (Scheme.ΓSpecIso (.of L)).inv ≫
                f_L.appLE ⊤ (i_L ⁻¹ᵁ W) (le_preimage_top f_L _) := by
            rw [← Scheme.Hom.appLE_eq_app (f := i_L) (U := W), hcomm, ← Category.assoc,
              ← Category.assoc]
            congr 1
            rw [appLE_top_top]
            exact hnat.symm
          exact ConcreteCategory.congr_hom h3 t
        rw [h2] at h1
        have hunitL : IsUnit (algebraMap R L t) :=
          isUnit_iff_ne_zero.mpr (fun h => ht_ne (hL (h.trans (map_zero _).symm)))
        have hunitW : IsUnit (f_L.appLE ⊤ (i_L ⁻¹ᵁ W) (le_preimage_top f_L _) ((Scheme.ΓSpecIso (.of L)).inv (algebraMap R L t))) :=
          hunitL.map ((Scheme.ΓSpecIso (.of L)).inv ≫ f_L.appLE ⊤ (i_L ⁻¹ᵁ W) (le_preimage_top f_L _)).hom
        rw [h1] at hunitW
        obtain ⟨⟨x, hx⟩⟩ := hW
        obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
        have hVne : Nonempty V := ⟨⟨x, hxV⟩⟩
        have : IsDomain Γ(X, V) := IsIntegral.component_integral V
        have h01W : (0 : Γ(X_L, i_L ⁻¹ᵁ W)) = 1 := isUnit_zero_iff.mp hunitW
        have h01V : (0 : Γ(X_L, i_L ⁻¹ᵁ V)) = 1 := by
          have := congrArg (X_L.presheaf.map ((TopologicalSpace.Opens.map i_L.base).map (homOfLE (hVW : V ≤ W))).op) h01W
          simpa only [map_zero, map_one] using this
        have hH : IsPullback i_L f_L f gL := IsPullback.of_hasPullback f gL
        have hUY : i_L ⁻¹ᵁ V ⊓ f_L ⁻¹ᵁ ⊤ = i_L ⁻¹ᵁ V := by simp
        have hIso := isIso_pushoutSection_of_isAffineOpen hH (le_preimage_top gL ⊤) (le_preimage_top f V) hUY.symm
          (isAffineOpen_top _) (isAffineOpen_top _) hV
        have hP := (isIso_pushoutSection_iff hH (le_preimage_top gL ⊤) (le_preimage_top f V) hUY.symm).mp hIso
        let φV : CommRingCat.of R ⟶ Γ(X, V) :=
          (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V (le_preimage_top f V)
        let : Algebra R Γ(X, V) := φV.hom.toAlgebra
        have hflatV : Module.Flat R Γ(X, V) := by
          have hfV : (f.appLE ⊤ V (le_preimage_top f V)).hom.Flat :=
            f.flat_appLE (isAffineOpen_top _) hV (le_preimage_top f V)
          exact RingHom.flat_algebraMap_iff.mp (RingHom.Flat.comp
            (RingHom.Flat.of_bijective (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective) hfV)
        have hP_std : IsPushout (CommRingCat.ofHom (algebraMap R Γ(X, V)))
            (CommRingCat.ofHom (algebraMap R L))
            (i_L.appLE V (i_L ⁻¹ᵁ V) le_rfl)
            ((Scheme.ΓSpecIso (.of L)).inv ≫ f_L.appLE ⊤ (i_L ⁻¹ᵁ V) (le_preimage_top f_L _)) := by
          refine IsPushout.of_iso hP (Scheme.ΓSpecIso (.of R)) (Iso.refl _)
            (Scheme.ΓSpecIso (.of L)) (Iso.refl _) ?_ ?_ (by simp) (by simp)
          · rw [Iso.refl_hom, Category.comp_id]
            change f.appLE ⊤ V (le_preimage_top f V) =
              (Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv ≫
                f.appLE ⊤ V (le_preimage_top f V)
            rw [Iso.hom_inv_id_assoc]
          ·             rw [appLE_top_top, ← Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
              Category.assoc, Iso.inv_hom_id, Category.comp_id]
        let e := (CommRingCat.isPushout_tensorProduct R Γ(X, V) L).isoIsPushout _ _ hP_std
        have hinl := (CommRingCat.isPushout_tensorProduct R Γ(X, V) L).inl_isoIsPushout_hom _ _ hP_std
        have hinj_tp : Function.Injective (Algebra.TensorProduct.includeLeftRingHom : Γ(X, V) →+* Γ(X, V) ⊗[R] L) :=
          includeLeftRingHom_injective hL
        have hinjV : Function.Injective (i_L.appLE V (i_L ⁻¹ᵁ V) le_rfl) := by
          rw [← hinl]
          exact e.commRingCatIsoToRingEquiv.injective.comp hinj_tp
        exact zero_ne_one (hinjV (by rw [map_zero, map_one, h01V]))
      exact mul_left_cancel₀ htW_ne hxy
    · rw [not_nonempty_iff] at hW
      have hbot : W = ⊥ := eq_bot_iff.mpr fun z hz => (hW.false ⟨z, hz⟩).elim
      have : Subsingleton Γ(X, W) := by
        rw [hbot]
        exact inferInstance
      exact Subsingleton.elim x y
  -- Local divisibility on every affine open V
  have hloc : ∀ (V : X.Opens) (hV : IsAffineOpen V),
      ∃ bV : Γ(X, V), X.presheaf.map (homOfLE le_top).op a = tW V * bV := by
    intro V hV
    have hH : IsPullback i_k f_k f res := IsPullback.of_hasPullback f res
    have hUY : i_k ⁻¹ᵁ V ⊓ f_k ⁻¹ᵁ ⊤ = i_k ⁻¹ᵁ V := by simp
    have hIso := isIso_pushoutSection_of_isAffineOpen hH (le_preimage_top res ⊤) (le_preimage_top f V) hUY.symm
      (isAffineOpen_top _) (isAffineOpen_top _) hV
    have hP := (isIso_pushoutSection_iff hH (le_preimage_top res ⊤) (le_preimage_top f V) hUY.symm).mp hIso
    let φV : CommRingCat.of R ⟶ Γ(X, V) :=
      (Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ V (le_preimage_top f V)
    let : Algebra R Γ(X, V) := φV.hom.toAlgebra
    have hP_std : IsPushout (CommRingCat.ofHom (algebraMap R Γ(X, V)))
        (CommRingCat.ofHom (algebraMap R (R ⧸ m)))
        (i_k.appLE V (i_k ⁻¹ᵁ V) le_rfl)
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f_k.appLE ⊤ (i_k ⁻¹ᵁ V) (le_preimage_top f_k _)) := by
      refine IsPushout.of_iso hP (Scheme.ΓSpecIso (.of R)) (Iso.refl _)
        (Scheme.ΓSpecIso (.of k)) (Iso.refl _) ?_ ?_ (by simp) ?_
      · rw [Iso.refl_hom, Category.comp_id]
        change f.appLE ⊤ V (le_preimage_top f V) =
          (Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv ≫
            f.appLE ⊤ V (le_preimage_top f V)
        rw [Iso.hom_inv_id_assoc]
      · change res.appLE ⊤ ⊤ (le_preimage_top res ⊤) ≫ (Scheme.ΓSpecIso (.of k)).hom =
          (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom (IsLocalRing.residue R)
        rw [appLE_top_top, ← Iso.inv_comp_eq, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
          Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · rw [Iso.refl_hom, Category.comp_id]
        change f_k.appLE ⊤ (i_k ⁻¹ᵁ V) (le_preimage_top f_k _) =
          (Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv ≫
            f_k.appLE ⊤ (i_k ⁻¹ᵁ V) (le_preimage_top f_k _)
        rw [Iso.hom_inv_id_assoc]
    let e := (CommRingCat.isPushout_tensorProduct R Γ(X, V) (R ⧸ m)).isoIsPushout _ _ hP_std
    have hinl := (CommRingCat.isPushout_tensorProduct R Γ(X, V) (R ⧸ m)).inl_isoIsPushout_hom _ _ hP_std
    let aV : Γ(X, V) := X.presheaf.map (homOfLE le_top).op a
    have haV_zero : i_k.appLE V (i_k ⁻¹ᵁ V) le_rfl aV = 0 := by
      rw [Scheme.Hom.appLE_eq_app]
      have hnat := ConcreteCategory.congr_hom (i_k.naturality (homOfLE (le_top : V ≤ ⊤)).op) a
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
      change i_k.app V aV =
        X_k.presheaf.map ((TopologicalSpace.Opens.map i_k.base).map (homOfLE le_top)).op (i_k.app ⊤ a) at hnat
      rw [hnat]
      have ha' : i_k.app ⊤ a = 0 := ha
      rw [ha', map_zero]
    rw [← hinl] at haV_zero
    have htmul_zero : (aV ⊗ₜ[R] (1 : R ⧸ m)) = 0 :=
      e.commRingCatIsoToRingEquiv.injective (by rw [map_zero]; exact haV_zero)
    have hq_zero : Ideal.Quotient.mk (m.map (algebraMap R Γ(X, V))) aV = 0 := by
      have h1 := congrArg (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(X, V) m).symm htmul_zero
      rwa [map_zero, ← Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk,
        AlgEquiv.symm_apply_apply] at h1
    rw [Ideal.Quotient.eq_zero_iff_mem] at hq_zero
    dsimp only [m] at hq_zero
    rw [hm_eq, Ideal.map_span, Set.image_singleton] at hq_zero
    obtain ⟨bV, hbV⟩ := Ideal.mem_span_singleton.mp hq_zero
    exact ⟨bV, hbV⟩
  -- Glue bV across X.affineCover
  let 𝒰 := X.affineCover
  let V : 𝒰.I₀ → X.Opens := fun i => (𝒰.f i).opensRange
  have hV_aff : ∀ i, IsAffineOpen (V i) := fun i => isAffineOpen_opensRange (𝒰.f i)
  choose b hb using fun i => hloc (V i) (hV_aff i)
  have hcomp : ∀ i j : 𝒰.I₀,
      X.presheaf.map (homOfLE inf_le_left).op (b i) =
        X.presheaf.map (homOfLE inf_le_right).op (b j) := by
    intro i j
    apply htW_inj (V i ⊓ V j)
    dsimp only
    calc tW (V i ⊓ V j) * X.presheaf.map (homOfLE inf_le_left).op (b i)
        = X.presheaf.map (homOfLE inf_le_left).op (tW (V i) * b i) := by
            rw [map_mul, htW_res]
      _ = X.presheaf.map (homOfLE inf_le_left).op (X.presheaf.map (homOfLE le_top).op a) := by
            rw [← hb i]
      _ = X.presheaf.map (homOfLE inf_le_right).op (X.presheaf.map (homOfLE le_top).op a) := by
            change (X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.map (homOfLE inf_le_left).op) a =
              (X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.map (homOfLE inf_le_right).op) a
            rw [← Functor.map_comp, ← Functor.map_comp]
            rfl
      _ = X.presheaf.map (homOfLE inf_le_right).op (tW (V j) * b j) := by
            rw [hb j]
      _ = tW (V i ⊓ V j) * X.presheaf.map (homOfLE inf_le_right).op (b j) := by
            rw [map_mul, htW_res]
  obtain ⟨b_glob, hb_glob, _⟩ := X.sheaf.existsUnique_gluing' V ⊤ (fun i => homOfLE le_top)
    (by rw [𝒰.iSup_opensRange]) b hcomp
  let b_glob' : Γ(X, ⊤) := b_glob
  refine ⟨b_glob', ?_⟩
  apply X.IsSheaf.section_ext
  intro x _
  let i := 𝒰.idx x
  refine ⟨V i, le_top, 𝒰.covers x, ?_⟩
  rw [map_mul]
  have hres_t : X.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of R)).inv t)) = tW (V i) := by
    have : f.appTop ((Scheme.ΓSpecIso (.of R)).inv t) = tW ⊤ := by
      dsimp [tW]
      rw [appLE_top_top]
    rw [this, htW_res (V i) ⊤ le_top]
  have hres_b : X.presheaf.map (homOfLE le_top).op b_glob' = b i := hb_glob i
  rw [hres_t, hres_b, hb i]

end StepB3

section StepB45

/-- General complete-DVR global-section rigidity (Conjunct 1 of the main theorem). -/
theorem complete_dvr_global_section_rigidity
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (L : Type u) [Field L] [Algebra R L]
    (hL : Function.Injective (algebraMap R L))
    (X : Scheme.{u}) (f : X ⟶ Spec (.of R))
    [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hsm : Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))))
    (hx₀_ex : ∃ x₀ : Spec (.of (IsLocalRing.ResidueField R)) ⟶
        Limits.pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))),
      x₀ ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) =
        𝟙 (Spec (.of (IsLocalRing.ResidueField R))))
    (hInt : IsIntegral (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))))
    (hf_k_surj : Function.Surjective
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).appTop) :
    Function.Bijective
      (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R L)))).appTop := by
  let k := IsLocalRing.ResidueField R
  let res : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let X_k := Limits.pullback f res
  let i_k : X_k ⟶ X := Limits.pullback.fst f res
  let f_k : X_k ⟶ Spec (.of k) := Limits.pullback.snd f res
  let gL : Spec (.of L) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R L))
  let X_L := Limits.pullback f gL
  let i_L : X_L ⟶ X := Limits.pullback.fst f gL
  let f_L : X_L ⟶ Spec (.of L) := Limits.pullback.snd f gL
  obtain ⟨x₀, hx₀⟩ := hx₀_ex
  obtain ⟨U, hU, s, σ, hUne, hsf, hres_s, hσ⟩ :=
    exists_section_of_smooth_special_fiber R X f hsm x₀ hx₀
  have : IsIntegral X := isIntegral_of_flat_of_isIntegral_fiber R L hL X f
  have : IsLocallyNoetherian (Spec (.of R)) := inferInstance
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := IsLocallyNoetherian.quasiSeparatedSpace
  obtain ⟨t, ht_irred⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ht_ne : t ≠ 0 := ht_irred.ne_zero
  have ht_nu : ¬ IsUnit t := ht_irred.not_isUnit
  have hm_eq : IsLocalRing.maximalIdeal R = Ideal.span {t} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht_irred
  let tX : Γ(X, ⊤) := f.appTop ((Scheme.ΓSpecIso (.of R)).inv t)
  -- Step 4: f.appTop is bijective (hence IsIso)
  have hf_bij : Function.Bijective f.appTop := by
    have hsf_top : f.appTop ≫ s.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, hsf, Scheme.Hom.id_appTop]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := congrArg s.appTop hxy
      simpa [← ConcreteCategory.comp_apply, hsf_top] using this
    · intro h
      let c := s.appTop h
      let a := h - f.appTop c
      have hsa : s.appTop a = 0 := by
        dsimp [a, c]
        rw [map_sub]
        have h1 : s.appTop (f.appTop (s.appTop h)) = s.appTop h := by
          change (f.appTop ≫ s.appTop) (s.appTop h) = s.appTop h
          rw [hsf_top]; rfl
        rw [h1, sub_self]
      -- By induction, a is divisible by tX^n for every n
      have hdiv : ∀ n : ℕ, ∃ a_n : Γ(X, ⊤), a = tX ^ n * a_n ∧ s.appTop a_n = 0 := by
        intro n
        induction n with
        | zero => exact ⟨a, by simp, hsa⟩
        | succ n ih =>
          obtain ⟨a_n, ha_n, hsan⟩ := ih
          obtain ⟨lam, hlam⟩ := hf_k_surj (i_k.appTop a_n)
          have hlam0 : lam = 0 := by
            have hx0_top : f_k.appTop ≫ x₀.appTop = 𝟙 _ := by
              rw [← Scheme.Hom.comp_appTop, hx₀, Scheme.Hom.id_appTop]
            have h1 : x₀.appTop (f_k.appTop lam) = lam := by
              change (f_k.appTop ≫ x₀.appTop) lam = lam
              rw [hx0_top]; rfl
            rw [← h1, hlam]
            have h2 : x₀.appTop (i_k.appTop a_n) = (x₀ ≫ i_k).appTop a_n := by
              rw [Scheme.Hom.comp_appTop]; rfl
            rw [h2, ← hres_s, Scheme.Hom.comp_appTop]
            change res.appTop (s.appTop a_n) = 0
            rw [hsan, map_zero]
          have hik0 : i_k.appTop a_n = 0 := by rw [← hlam, hlam0, map_zero]
          obtain ⟨a', ha'⟩ :=
            exists_mul_uniformizer_of_appTop_fiber_eq_zero R L hL X f t ht_ne hm_eq a_n hik0
          have hsa' : s.appTop a' = 0 := by
            have hstX : s.appTop tX = (Scheme.ΓSpecIso (.of R)).inv t := by
              change (f.appTop ≫ s.appTop) ((Scheme.ΓSpecIso (.of R)).inv t) = _
              rw [hsf_top]; rfl
            have hmul : (Scheme.ΓSpecIso (.of R)).inv t * s.appTop a' = 0 := by
              rw [← hstX, ← map_mul, ← ha', hsan]
            have hmulR : t * (Scheme.ΓSpecIso (.of R)).hom (s.appTop a') = 0 := by
              have := congrArg (Scheme.ΓSpecIso (.of R)).hom hmul
              simp only [map_mul, map_zero] at this
              have hinv : (Scheme.ΓSpecIso (.of R)).hom ((Scheme.ΓSpecIso (.of R)).inv t) = t := by
                change ((Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.ΓSpecIso (.of R)).hom) t = t
                rw [Iso.inv_hom_id]; rfl
              rwa [hinv] at this
            have hzeroR : (Scheme.ΓSpecIso (.of R)).hom (s.appTop a') = 0 :=
              (mul_eq_zero.mp hmulR).resolve_left ht_ne
            exact (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.injective
              (hzeroR.trans (map_zero _).symm)
          exact ⟨a', by rw [ha_n, ha', pow_succ, mul_assoc], hsa'⟩
      -- Restrict to affine open U: Krull intersection theorem gives a|_U = 0
      let aU : Γ(X, U) := X.presheaf.map (homOfLE le_top).op a
      let tU : Γ(X, U) := f.appLE ⊤ U (le_preimage_top f U) ((Scheme.ΓSpecIso (.of R)).inv t)
      have htU_res : X.presheaf.map (homOfLE le_top).op tX = tU := by
        change (f.appTop ≫ X.presheaf.map (homOfLE le_top).op) ((Scheme.ΓSpecIso (.of R)).inv t) = _
        rw [← appLE_top_top f (le_preimage_top f ⊤), Scheme.Hom.appLE_map]
      have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
      have : IsDomain Γ(X, U) := IsIntegral.component_integral U
      have hI_ne_top : Ideal.span ({tU} : Set Γ(X, U)) ≠ ⊤ := by
        intro htop
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
        obtain ⟨u, hu⟩ := htop
        have h1 : σ (tU * u) = σ 1 := congrArg σ hu.symm
        rw [map_mul, map_one, hσ t] at h1
        exact ht_nu (isUnit_iff_exists_inv.mpr ⟨σ u, h1⟩)
      have haU_mem : aU ∈ ⨅ n : ℕ, (Ideal.span ({tU} : Set Γ(X, U))) ^ n := by
        rw [Ideal.mem_iInf]
        intro n
        obtain ⟨a_n, ha_n, _⟩ := hdiv n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        refine ⟨X.presheaf.map (homOfLE le_top).op a_n, ?_⟩
        dsimp [aU]
        rw [ha_n, map_mul, map_pow, htU_res]
      rw [Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span ({tU} : Set Γ(X, U))) hI_ne_top,
        Ideal.mem_bot] at haU_mem
      -- Irreducibility + reducedness of X gives a = 0 globally
      have : IsReduced X := inferInstance
      have : IrreducibleSpace X := inferInstance
      have ha_zero : a = 0 := by
        apply eq_zero_of_basicOpen_eq_bot
        by_contra hne
        have hne_set : (X.basicOpen a : Set X).Nonempty := by
          rw [Set.nonempty_iff_ne_empty]
          intro hemp
          exact hne (TopologicalSpace.Opens.ext hemp)
        have hU_set : (U : Set X).Nonempty := by
          obtain ⟨⟨u, hu⟩⟩ := hUne
          exact ⟨u, hu⟩
        obtain ⟨z, -, hzU, hza⟩ :=
          PreirreducibleSpace.isPreirreducible_univ U (X.basicOpen a) U.isOpen (X.basicOpen a).isOpen
            (by simpa using hU_set) (by simpa using hne_set)
        have hz_res : z ∈ X.basicOpen aU := by
          rw [Scheme.basicOpen_res]
          exact ⟨hzU, hza⟩
        rw [haU_mem, Scheme.basicOpen_zero] at hz_res
        exact hz_res
      refine ⟨c, ?_⟩
      exact (sub_eq_zero.mp ha_zero).symm
  have hIso_f : IsIso f.appTop :=
    (RingEquiv.ofBijective f.appTop.hom hf_bij).toCommRingCatIso.isIso_hom
  -- Step 5: Flat base change of global sections along Spec L → Spec R
  have hflat_L : Flat gL := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    change (algebraMap R L).Flat
    rw [RingHom.flat_algebraMap_iff]
    let K := FractionRing R
    let liftKL : K →+* L := IsLocalization.lift (M := nonZeroDivisors R) (g := algebraMap R L) (fun y =>
      isUnit_iff_ne_zero.mpr (fun h =>
        nonZeroDivisors.ne_zero y.2 (hL (h.trans (map_zero _).symm))))
    let : Algebra K L := liftKL.toAlgebra
    have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' (by
      ext r
      change algebraMap R L r = liftKL (algebraMap R K r)
      exact (IsLocalization.lift_eq _ r).symm)
    have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
    have : Module.Flat K L := inferInstance
    exact Module.Flat.trans R K L
  have hH : IsPullback i_L f_L f gL := IsPullback.of_hasPullback f gL
  have hUY : i_L ⁻¹ᵁ ⊤ ⊓ f_L ⁻¹ᵁ ⊤ = (⊤ : X_L.Opens) := by simp
  have hIso_ps := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right hH
    (le_preimage_top gL ⊤) (le_preimage_top f ⊤) hUY.symm
    (isAffineOpen_top _) (isAffineOpen_top _) isCompact_univ isQuasiSeparated_univ
  have hP := (isIso_pushoutSection_iff hH (le_preimage_top gL ⊤) (le_preimage_top f ⊤) hUY.symm).mp hIso_ps
  have : IsIso (f.appLE ⊤ ⊤ (le_preimage_top f ⊤)) := by
    rw [appLE_top_top]
    exact hIso_f
  have hIso_fL_le : IsIso (f_L.appLE ⊤ ⊤ (le_preimage_top f_L ⊤)) := isIso_inr_of_isPushout hP
  have hIso_fL : IsIso f_L.appTop := by
    rwa [appLE_top_top] at hIso_fL_le
  exact (asIso f_L.appTop).commRingCatIsoToRingEquiv.bijective

end StepB45

end OMAProofB

namespace OMAProofCD

open AlgebraicGeometry CategoryTheory Limits OMA.S_mo_476738
open scoped TensorProduct


/-- `IsIntegral` is preserved under scheme isomorphisms. -/
lemma isIntegral_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) [hY : IsIntegral Y] : IsIntegral X := by
  refine ⟨⟨e.inv (Classical.arbitrary Y)⟩, fun U hU => ?_⟩
  have hne : Nonempty (e.hom ''ᵁ U) := by
    obtain ⟨⟨x, hx⟩⟩ := hU
    exact ⟨⟨e.hom x, ⟨x, hx, rfl⟩⟩⟩
  have : IsDomain Γ(Y, e.hom ''ᵁ U) := hY.component_integral (e.hom ''ᵁ U)
  exact MulEquiv.isDomain Γ(Y, e.hom ''ᵁ U)
    (e.hom.appIso U).symm.commRingCatIsoToRingEquiv.toMulEquiv

lemma bijective_appTop_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    Function.Bijective e.hom.appTop := by
  have h1 : e.hom.appTop ≫ e.inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  have h2 : e.inv.appTop ≫ e.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  exact ⟨fun a b hab => by
    have := congrArg e.inv.appTop hab
    simpa [← ConcreteCategory.comp_apply, h1] using this,
    fun b => ⟨e.inv.appTop b, by
      change (e.inv.appTop ≫ e.hom.appTop) b = b
      rw [h2]; rfl⟩⟩

/-- Explicit base-change ring isomorphism `Torus2Ring L ⊗[L] L' ≃+* Torus2Ring L'`. -/
noncomputable def torus2BaseChangeEquiv (L L' : Type u) [CommRing L] [CommRing L'] [Algebra L L'] :
    Torus2Ring L ⊗[L] L' ≃+* Torus2Ring L' := by
  let mvMap : MvPolynomial (Fin 2) L →+* Torus2Ring L' :=
    (algebraMap (MvPolynomial (Fin 2) L') (Torus2Ring L')).comp
      (MvPolynomial.map (algebraMap L L'))
  have hunit_fwd : IsUnit (mvMap (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
    dsimp only [mvMap, RingHom.comp_apply]
    rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_X]
    exact IsLocalization.Away.algebraMap_isUnit (S := Torus2Ring L')
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L')
  let leftMap : Torus2Ring L →+* Torus2Ring L' :=
    IsLocalization.Away.lift (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L)
      (S := Torus2Ring L) (g := mvMap) hunit_fwd
  have hP := CommRingCat.isPushout_tensorProduct L (Torus2Ring L) L'
  have hcomm_fwd : CommRingCat.ofHom (algebraMap L (Torus2Ring L)) ≫ CommRingCat.ofHom leftMap =
      CommRingCat.ofHom (algebraMap L L') ≫ CommRingCat.ofHom (algebraMap L' (Torus2Ring L')) := by
    apply CommRingCat.hom_ext
    ext c
    change leftMap (algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.C c)) =
      algebraMap (MvPolynomial (Fin 2) L') (Torus2Ring L') (MvPolynomial.C (algebraMap L L' c))
    dsimp only [leftMap]
    rw [IsLocalization.Away.lift_eq]
    simp [mvMap]
  let fwdCat : CommRingCat.of (Torus2Ring L ⊗[L] L') ⟶ CommRingCat.of (Torus2Ring L') :=
    hP.desc (CommRingCat.ofHom leftMap) (CommRingCat.ofHom (algebraMap L' (Torus2Ring L'))) hcomm_fwd
  let fwd : Torus2Ring L ⊗[L] L' →+* Torus2Ring L' := fwdCat.hom
  have hfwd_inl : ∀ a : Torus2Ring L, fwd (a ⊗ₜ[L] 1) = leftMap a := fun a =>
    ConcreteCategory.congr_hom (hP.inl_desc _ _ _) a
  have hfwd_inr : ∀ y : L', fwd (1 ⊗ₜ[L] y) = algebraMap L' (Torus2Ring L') y := fun y =>
    ConcreteCategory.congr_hom (hP.inr_desc _ _ _) y
  let mvBwd : MvPolynomial (Fin 2) L' →+* Torus2Ring L ⊗[L] L' :=
    MvPolynomial.eval₂Hom Algebra.TensorProduct.includeRight.toRingHom
      (fun i => algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.X i) ⊗ₜ[L] (1 : L'))
  have hunit_bwd : IsUnit (mvBwd (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨IsLocalization.Away.invSelf (S := Torus2Ring L)
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L) ⊗ₜ[L] (1 : L'), ?_⟩
    have hval : mvBwd (MvPolynomial.X 0 * MvPolynomial.X 1) =
        algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L)
          (MvPolynomial.X 0 * MvPolynomial.X 1) ⊗ₜ[L] (1 : L') := by
      rw [map_mul]
      simp only [mvBwd, MvPolynomial.eval₂Hom_X', Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← map_mul]
    rw [hval, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      IsLocalization.Away.mul_invSelf (S := Torus2Ring L)]
    rfl
  let bwd : Torus2Ring L' →+* Torus2Ring L ⊗[L] L' :=
    IsLocalization.Away.lift (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L')
      (S := Torus2Ring L') (g := mvBwd) hunit_bwd
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext
      (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L'))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply]
      change fwd (bwd (algebraMap (MvPolynomial (Fin 2) L') (Torus2Ring L') (MvPolynomial.C c))) = _
      dsimp only [bwd]
      rw [IsLocalization.Away.lift_eq]
      simp only [mvBwd, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply]
      rw [hfwd_inr c]
      rfl
    · intro i
      simp only [RingHom.comp_apply, RingHom.id_apply]
      change fwd (bwd (algebraMap (MvPolynomial (Fin 2) L') (Torus2Ring L') (MvPolynomial.X i))) = _
      dsimp only [bwd]
      rw [IsLocalization.Away.lift_eq]
      simp only [mvBwd, MvPolynomial.eval₂Hom_X']
      rw [hfwd_inl]
      dsimp only [leftMap]
      rw [IsLocalization.Away.lift_eq]
      simp [mvMap]
  · have hcat : fwdCat ≫ CommRingCat.ofHom bwd = 𝟙 _ := by
      apply hP.hom_ext
      · rw [Category.comp_id, hP.inl_desc_assoc]
        apply CommRingCat.hom_ext
        apply IsLocalization.ringHom_ext
          (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) L))
        apply MvPolynomial.ringHom_ext
        · intro c
          change bwd (leftMap (algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.C c))) =
            algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.C c) ⊗ₜ[L] (1 : L')
          dsimp only [leftMap]
          rw [IsLocalization.Away.lift_eq]
          simp only [mvMap, RingHom.comp_apply, MvPolynomial.map_C]
          dsimp only [bwd]
          rw [IsLocalization.Away.lift_eq]
          simp only [mvBwd, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Algebra.TensorProduct.includeRight_apply]
          rw [← mul_one (algebraMap L L' c), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one]
          rfl
        · intro i
          change bwd (leftMap (algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.X i))) =
            algebraMap (MvPolynomial (Fin 2) L) (Torus2Ring L) (MvPolynomial.X i) ⊗ₜ[L] (1 : L')
          dsimp only [leftMap]
          rw [IsLocalization.Away.lift_eq]
          simp only [mvMap, RingHom.comp_apply, MvPolynomial.map_X]
          dsimp only [bwd]
          rw [IsLocalization.Away.lift_eq]
          simp [mvBwd]
      · rw [Category.comp_id, hP.inr_desc_assoc]
        apply CommRingCat.hom_ext
        ext y
        change bwd (algebraMap (MvPolynomial (Fin 2) L') (Torus2Ring L') (MvPolynomial.C y)) =
          1 ⊗ₜ[L] y
        dsimp only [bwd]
        rw [IsLocalization.Away.lift_eq]
        simp [mvBwd]
    exact congrArg CommRingCat.Hom.hom hcat

lemma torus2BaseChangeEquiv_one_tmul (L L' : Type u) [CommRing L] [CommRing L'] [Algebra L L']
    (y : L') :
    torus2BaseChangeEquiv L L' (1 ⊗ₜ[L] y) = algebraMap L' (Torus2Ring L') y := by
  dsimp [torus2BaseChangeEquiv]
  exact ConcreteCategory.congr_hom
    ((CommRingCat.isPushout_tensorProduct L (Torus2Ring L) L').inr_desc _ _ _) y

/-- Base change of `torus2 L` along `L →+* L'` is isomorphic over `Spec L'` to `torus2 L'`. -/
lemma torus2_baseChange_iso (L L' : Type u) [CommRing L] [CommRing L'] [Algebra L L'] :
    ∃ e : Limits.pullback (torus2Hom L) (Spec.map (CommRingCat.ofHom (algebraMap L L'))) ≅
        torus2 L',
      e.hom ≫ torus2Hom L' =
        Limits.pullback.snd (torus2Hom L) (Spec.map (CommRingCat.ofHom (algebraMap L L'))) := by
  let e_ring : Torus2Ring L ⊗[L] L' ≃+* Torus2Ring L' := torus2BaseChangeEquiv L L'
  let e1 : Limits.pullback (torus2Hom L) (Spec.map (CommRingCat.ofHom (algebraMap L L'))) ≅
      Spec (.of (Torus2Ring L ⊗[L] L')) :=
    pullbackSpecIso L (Torus2Ring L) L'
  let e2 : Spec (.of (Torus2Ring L ⊗[L] L')) ≅ torus2 L' :=
    Scheme.Spec.mapIso e_ring.symm.toCommRingCatIso.op
  refine ⟨e1 ≪≫ e2, ?_⟩
  rw [Iso.trans_hom, Category.assoc]
  have h2 : e2.hom ≫ torus2Hom L' =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        L' →+* Torus2Ring L ⊗[L] L')) := by
    change Spec.map e_ring.symm.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap L' (Torus2Ring L'))) = _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext y
    change e_ring.symm (algebraMap L' (Torus2Ring L') y) = 1 ⊗ₜ[L] y
    rw [← torus2BaseChangeEquiv_one_tmul L L' y]
    exact e_ring.symm_apply_apply (1 ⊗ₜ[L] y)
  rw [h2]
  exact pullbackSpecIso_hom_snd L (Torus2Ring L) L'

/-- Residue field equivalence `IsLocalRing.ResidueField (PowerSeries k) ≃+* k`. -/
noncomputable def powerSeriesResidueEquiv (k : Type u) [Field k] :
    IsLocalRing.ResidueField (PowerSeries k) ≃+* k := by
  have hsurj : Function.Surjective (PowerSeries.constantCoeff (R := k)) :=
    fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩
  let e1 := RingHom.quotientKerEquivOfSurjective hsurj
  let e2 : IsLocalRing.ResidueField (PowerSeries k) ≃+*
      PowerSeries k ⧸ RingHom.ker (PowerSeries.constantCoeff (R := k)) :=
    Ideal.quotEquivOfEq PowerSeries.ker_coeff_eq_max_ideal.symm
  exact e2.trans e1

lemma powerSeriesResidueEquiv_residue (k : Type u) [Field k] (p : PowerSeries k) :
    powerSeriesResidueEquiv k (IsLocalRing.residue (PowerSeries k) p) =
      PowerSeries.constantCoeff p := rfl

section Conjunct3And4

variable
  (hRigid :
    ∀ (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
      (L : Type u) [Field L] [Algebra R L],
      Function.Injective (algebraMap R L) →
      ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of R))
        [Flat f] [LocallyOfFiniteType f] [QuasiCompact f],
        let k := IsLocalRing.ResidueField R
        let f_k := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
        let f_L := Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R L)))
        Smooth f_k →
        (∃ x₀ : Spec (.of k) ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))),
          x₀ ≫ f_k = 𝟙 (Spec (.of k))) →
        IsIntegral (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))) →
        Function.Surjective f_k.appTop →
        Function.Bijective f_L.appTop)
  (hUveSmooth : ∀ (k : Type u) [Field k] [CharZero k], Smooth (universalVectorExtensionHom k))
  (hUveBijective : ∀ (k : Type u) [Field k] [CharZero k],
    Function.Bijective (universalVectorExtensionHom k).appTop)
  (hUvePoint : ∀ (k : Type u) [Field k] [CharZero k],
    ∃ x : Spec (.of k) ⟶ universalVectorExtension k, x ≫ universalVectorExtensionHom k = 𝟙 (Spec (.of k)))
  (hTorusNotSurj : ∀ (L : Type u) [Field L], ¬ Function.Surjective (torus2Hom L).appTop)
  (hTorusInt : ∀ (L : Type u) [Field L], IsIntegral (torus2 L))

include hRigid hUveSmooth hUveBijective hUvePoint hTorusNotSurj hTorusInt in
/-- Conjunct 3: No flat finite-type scheme over a complete DVR `R` with char-0 residue field `k`
interpolates between `E^natural` and `(G_m)^2_L`. -/
theorem complete_dvr_obstruction
    (k : Type u) [Field k] [CharZero k]
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (ek : IsLocalRing.ResidueField R ≃+* k)
    (L : Type u) [Field L] [Algebra R L]
    (hL : Function.Injective (algebraMap R L)) :
    ¬ ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of R))
        (_ : Flat f) (_ : LocallyOfFiniteType f) (_ : QuasiCompact f),
        (∃ e₀ : Limits.pullback f (Spec.map (CommRingCat.ofHom (ek.toRingHom.comp (IsLocalRing.residue R)))) ≅
            universalVectorExtension k,
          e₀.hom ≫ universalVectorExtensionHom k =
            Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (ek.toRingHom.comp (IsLocalRing.residue R))))) ∧
        (∃ e₁ : Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L))) ≅ torus2 L,
          e₁.hom ≫ torus2Hom L =
            Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R L)))) := by
  rintro ⟨X, f, hflat, hlft, hqc, ⟨e₀, he₀⟩, ⟨e₁, he₁⟩⟩
  let res : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  let res_k : Spec (.of k) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (ek.toRingHom.comp (IsLocalRing.residue R)))
  let ekIso : Spec (.of k) ≅ Spec (.of (IsLocalRing.ResidueField R)) :=
    Scheme.Spec.mapIso ek.toCommRingCatIso.op
  have hek_comp : ekIso.hom ≫ res = res_k := by
    dsimp [ekIso, res, res_k]
    rw [← Spec.map_comp]
    rfl
  -- Compare pullback f res with pullback f res_k
  have hpb_res : IsPullback (Limits.pullback.fst f res) (Limits.pullback.snd f res) f res :=
    IsPullback.of_hasPullback f res
  have hpb_resk : IsPullback (Limits.pullback.fst f res_k)
      (Limits.pullback.snd f res_k ≫ ekIso.hom) f res := by
    refine IsPullback.of_iso (IsPullback.of_hasPullback f res_k) (Iso.refl _) (Iso.refl _)
      ekIso (Iso.refl _) (by simp) (by simp) (by simp) ?_
    simp [hek_comp]
  let e_res : Limits.pullback f res ≅ Limits.pullback f res_k :=
    hpb_res.isoIsPullback _ _ hpb_resk
  have he_res_snd : e_res.hom ≫ Limits.pullback.snd f res_k ≫ ekIso.hom =
      Limits.pullback.snd f res :=
    hpb_res.isoIsPullback_hom_snd _ _ hpb_resk
  let e_uve : Limits.pullback f res ≅ universalVectorExtension k := e_res ≪≫ e₀
  have he_uve_snd : e_uve.hom ≫ universalVectorExtensionHom k ≫ ekIso.hom =
      Limits.pullback.snd f res := by
    dsimp [e_uve]
    rw [Category.assoc, ← Category.assoc e₀.hom, he₀, he_res_snd]
  -- Transfer smoothness, k-point, and surjectivity on global sections from E^natural
  have hsm_fk : Smooth (Limits.pullback.snd f res) := by
    rw [← he_uve_snd]
    have : Smooth (universalVectorExtensionHom k) := hUveSmooth k
    exact MorphismProperty.comp_mem @Smooth.{u} _ _ inferInstance
      (MorphismProperty.comp_mem @Smooth.{u} _ _ this inferInstance)
  have hx0_fk : ∃ x₀ : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Limits.pullback f res,
      x₀ ≫ Limits.pullback.snd f res = 𝟙 (Spec (.of (IsLocalRing.ResidueField R))) := by
    obtain ⟨x_uve, hx_uve⟩ := hUvePoint k
    refine ⟨ekIso.inv ≫ x_uve ≫ e_uve.inv, ?_⟩
    rw [← he_uve_snd, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc x_uve, hx_uve, Category.id_comp, Iso.inv_hom_id]
  have hsurj_fk : Function.Surjective (Limits.pullback.snd f res).appTop := by
    rw [← he_uve_snd, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    have h1 : Function.Surjective e_uve.hom.appTop := (bijective_appTop_of_iso e_uve).2
    have h2 : Function.Surjective (universalVectorExtensionHom k).appTop :=
      (hUveBijective k).2
    have h3 : Function.Surjective ekIso.hom.appTop := (bijective_appTop_of_iso ekIso).2
    exact h1.comp (h2.comp h3)
  -- Transfer integrality from torus2 L
  have hInt_L : IsIntegral (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))) :=
    have : IsIntegral (torus2 L) := hTorusInt L
    isIntegral_of_iso e₁
  -- Apply rigidity theorem
  have hbij_L := hRigid R L hL X f hsm_fk hx0_fk hInt_L hsurj_fk
  -- Contradict torus2_not_surjective
  have hsurj_torus : Function.Surjective (torus2Hom L).appTop := by
    have hcomp : (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R L)))).appTop =
        (torus2Hom L).appTop ≫ e₁.hom.appTop := by
      rw [← he₁, Scheme.Hom.comp_appTop]
    intro s
    obtain ⟨t, ht⟩ := hbij_L.2 (e₁.hom.appTop s)
    refine ⟨t, ?_⟩
    have h1 : e₁.hom.appTop ((torus2Hom L).appTop t) = e₁.hom.appTop s := by
      rw [← ConcreteCategory.comp_apply, ← hcomp]
      exact ht
    have hinj : Function.Injective e₁.hom.appTop := (bijective_appTop_of_iso e₁).1
    exact hinj h1
  exact hTorusNotSurj L hsurj_torus

include hRigid hUveSmooth hUveBijective hUvePoint hTorusNotSurj hTorusInt in
/-- Conjunct 4: No flat finite-type scheme over `A^1_k = Spec k[t]` interpolates between
`E^natural` over `0` and `(G_m)^2_L` over a field `L` extending `k[t]`. -/
theorem affine_line_obstruction
    (k : Type u) [Field k] [CharZero k]
    (L : Type u) [Field L] [Algebra (Polynomial k) L]
    (hL : Function.Injective (algebraMap (Polynomial k) L)) :
    ¬ ∃ (X : Scheme.{u}) (f : X ⟶ Spec (.of (Polynomial k)))
        (_ : Flat f) (_ : LocallyOfFiniteType f) (_ : QuasiCompact f),
        (∃ e₀ : Limits.pullback f (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))) ≅
            universalVectorExtension k,
          e₀.hom ≫ universalVectorExtensionHom k =
            Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k))))) ∧
        (∃ e₁ : Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) L))) ≅ torus2 L,
          e₁.hom ≫ torus2Hom L =
            Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) L)))) := by
  rintro ⟨X, f, hflat, hlft, hqc, ⟨e₀, he₀⟩, ⟨e₁, he₁⟩⟩
  let R := PowerSeries k
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact inferInstance
  let ek : IsLocalRing.ResidueField R ≃+* k := powerSeriesResidueEquiv k
  -- Construct a common overfield L' of L and PowerSeries k over Polynomial k
  let K₀ := FractionRing (Polynomial k)
  let K₁ := FractionRing R
  have hinj_coe : Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := k)) := by
    intro p q hpq
    ext n
    have := congrArg (PowerSeries.coeff n) hpq
    simpa [Polynomial.coeToPowerSeries.ringHom_apply] using this
  have hinj_poly_K1 : Function.Injective
      ((algebraMap R K₁).comp (Polynomial.coeToPowerSeries.ringHom (R := k))) :=
    (IsFractionRing.injective R K₁).comp hinj_coe
  let liftL : K₀ →+* L := IsLocalization.lift (M := nonZeroDivisors (Polynomial k))
    (g := algebraMap (Polynomial k) L) (fun y =>
      isUnit_iff_ne_zero.mpr (fun h =>
        nonZeroDivisors.ne_zero y.2 (hL (h.trans (map_zero _).symm))))
  let liftK1 : K₀ →+* K₁ := IsLocalization.lift (M := nonZeroDivisors (Polynomial k))
    (g := (algebraMap R K₁).comp (Polynomial.coeToPowerSeries.ringHom (R := k))) (fun y =>
      isUnit_iff_ne_zero.mpr (fun h =>
        nonZeroDivisors.ne_zero y.2 (hinj_poly_K1 (h.trans (map_zero _).symm))))
  let : Algebra K₀ L := liftL.toAlgebra
  let : Algebra K₀ K₁ := liftK1.toAlgebra
  have hnt_tp : Nontrivial (L ⊗[K₀] K₁) := by
    have hinj_left : Function.Injective
        (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[K₀] K₁) := by
      have hlin := Module.Flat.lTensor_preserves_injective_linearMap (M := L)
        (Algebra.linearMap K₀ K₁) (RingHom.injective (algebraMap K₀ K₁))
      intro a b hab
      have h1 : LinearMap.lTensor L (Algebra.linearMap K₀ K₁) (a ⊗ₜ[K₀] (1 : K₀)) =
          LinearMap.lTensor L (Algebra.linearMap K₀ K₁) (b ⊗ₜ[K₀] (1 : K₀)) := by
        simpa using hab
      have h2 := congrArg (TensorProduct.rid K₀ L) (hlin h1)
      simpa using h2
    exact hinj_left.nontrivial
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (L ⊗[K₀] K₁)
  let L' : Type u := (L ⊗[K₀] K₁) ⧸ 𝔪
  let : Field L' := Ideal.Quotient.field 𝔪
  let ιL : L →+* L' := (Ideal.Quotient.mk 𝔪).comp Algebra.TensorProduct.includeLeftRingHom
  let ιK1 : K₁ →+* L' := (Ideal.Quotient.mk 𝔪).comp Algebra.TensorProduct.includeRight.toRingHom
  let ιR : R →+* L' := ιK1.comp (algebraMap R K₁)
  let : Algebra R L' := ιR.toAlgebra
  let : Algebra L L' := ιL.toAlgebra
  have hL'_inj : Function.Injective (algebraMap R L') :=
    (RingHom.injective ιK1).comp (IsFractionRing.injective R K₁)
  have hsq_ring : ιR.comp (Polynomial.coeToPowerSeries.ringHom (R := k)) =
      ιL.comp (algebraMap (Polynomial k) L) := by
    apply RingHom.ext
    intro p
    have hp1 : (algebraMap R K₁) (Polynomial.coeToPowerSeries.ringHom p) =
        algebraMap K₀ K₁ (algebraMap (Polynomial k) K₀ p) := by
      change ((algebraMap R K₁).comp (Polynomial.coeToPowerSeries.ringHom (R := k))) p =
        liftK1 (algebraMap (Polynomial k) K₀ p)
      exact (IsLocalization.lift_eq _ p).symm
    have hp2 : algebraMap (Polynomial k) L p =
        algebraMap K₀ L (algebraMap (Polynomial k) K₀ p) := by
      change algebraMap (Polynomial k) L p = liftL (algebraMap (Polynomial k) K₀ p)
      exact (IsLocalization.lift_eq _ p).symm
    change Ideal.Quotient.mk 𝔪 (1 ⊗ₜ[K₀] ((algebraMap R K₁) (Polynomial.coeToPowerSeries.ringHom p))) =
      Ideal.Quotient.mk 𝔪 ((algebraMap (Polynomial k) L p) ⊗ₜ[K₀] 1)
    rw [hp1, hp2]
    congr 1
    rw [← mul_one (algebraMap K₀ K₁ _), ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
  -- Base-change f along j : Spec R ⟶ Spec k[t]
  let j : Spec (.of R) ⟶ Spec (.of (Polynomial k)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.coeToPowerSeries.ringHom (R := k)))
  let X' : Scheme.{u} := Limits.pullback f j
  let f' : X' ⟶ Spec (.of R) := Limits.pullback.snd f j
  have hflat' : Flat f' := inferInstance
  have hlft' : LocallyOfFiniteType f' := inferInstance
  have hqc' : QuasiCompact f' := inferInstance
  -- Identify special fiber of f' with E^natural
  let res_k : Spec (.of k) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (ek.toRingHom.comp (IsLocalRing.residue R)))
  let ev0 : Spec (.of k) ⟶ Spec (.of (Polynomial k)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
  have hres_j : res_k ≫ j = ev0 := by
    dsimp [res_k, j, ev0]
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change ek (IsLocalRing.residue R (Polynomial.coeToPowerSeries.ringHom p)) = Polynomial.eval 0 p
    rw [powerSeriesResidueEquiv_residue, Polynomial.coeToPowerSeries.ringHom_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
  have he₀' : ∃ e₀' : Limits.pullback f' res_k ≅ universalVectorExtension k,
      e₀'.hom ≫ universalVectorExtensionHom k = Limits.pullback.snd f' res_k := by
    have hpb1 : IsPullback (Limits.pullback.fst f' res_k ≫ Limits.pullback.fst f j)
        (Limits.pullback.snd f' res_k) f ev0 := by
      rw [← hres_j]
      exact (IsPullback.of_hasPullback f' res_k).paste_horiz (IsPullback.of_hasPullback f j)
    let e_paste : Limits.pullback f' res_k ≅ Limits.pullback f ev0 :=
      hpb1.isoIsPullback _ _ (IsPullback.of_hasPullback f ev0)
    have hpaste_snd : e_paste.hom ≫ Limits.pullback.snd f ev0 = Limits.pullback.snd f' res_k :=
      hpb1.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback f ev0)
    refine ⟨e_paste ≪≫ e₀, ?_⟩
    rw [Iso.trans_hom, Category.assoc, he₀, hpaste_snd]
  -- Identify L'-fiber of f' with torus2 L'
  let gL : Spec (.of L) ⟶ Spec (.of (Polynomial k)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) L))
  let gL' : Spec (.of L') ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R L'))
  let gLL' : Spec (.of L') ⟶ Spec (.of L) :=
    Spec.map (CommRingCat.ofHom (algebraMap L L'))
  have hsq_spec : gL' ≫ j = gLL' ≫ gL := by
    dsimp [gL', j, gLL', gL]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact hsq_ring
  have he₁' : ∃ e₁' : Limits.pullback f' gL' ≅ torus2 L',
      e₁'.hom ≫ torus2Hom L' = Limits.pullback.snd f' gL' := by
    have hpb_left : IsPullback (Limits.pullback.fst f' gL' ≫ Limits.pullback.fst f j)
        (Limits.pullback.snd f' gL') f (gL' ≫ j) :=
      (IsPullback.of_hasPullback f' gL').paste_horiz (IsPullback.of_hasPullback f j)
    have hpb_right : IsPullback
        (Limits.pullback.fst (Limits.pullback.snd f gL) gLL' ≫ Limits.pullback.fst f gL)
        (Limits.pullback.snd (Limits.pullback.snd f gL) gLL') f (gL' ≫ j) := by
      rw [hsq_spec]
      exact (IsPullback.of_hasPullback (Limits.pullback.snd f gL) gLL').paste_horiz
        (IsPullback.of_hasPullback f gL)
    let e_a : Limits.pullback f' gL' ≅ Limits.pullback (Limits.pullback.snd f gL) gLL' :=
      hpb_left.isoIsPullback _ _ hpb_right
    have he_a_snd : e_a.hom ≫ Limits.pullback.snd (Limits.pullback.snd f gL) gLL' =
        Limits.pullback.snd f' gL' :=
      hpb_left.isoIsPullback_hom_snd _ _ hpb_right
    have hpb_tor1 : IsPullback
        (Limits.pullback.fst (Limits.pullback.snd f gL) gLL' ≫ e₁.hom)
        (Limits.pullback.snd (Limits.pullback.snd f gL) gLL')
        (torus2Hom L) gLL' := by
      refine IsPullback.of_iso (IsPullback.of_hasPullback (Limits.pullback.snd f gL) gLL')
        (Iso.refl _) e₁ (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
      simp [he₁]; rfl
    let e_b : Limits.pullback (Limits.pullback.snd f gL) gLL' ≅
        Limits.pullback (torus2Hom L) gLL' :=
      hpb_tor1.isoIsPullback _ _ (IsPullback.of_hasPullback (torus2Hom L) gLL')
    have he_b_snd : e_b.hom ≫ Limits.pullback.snd (torus2Hom L) gLL' =
        Limits.pullback.snd (Limits.pullback.snd f gL) gLL' :=
      hpb_tor1.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback (torus2Hom L) gLL')
    obtain ⟨e_c, he_c⟩ := torus2_baseChange_iso L L'
    refine ⟨e_a ≪≫ e_b ≪≫ e_c, ?_⟩
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, he_c, he_b_snd, he_a_snd]
  exact complete_dvr_obstruction hRigid hUveSmooth hUveBijective hUvePoint hTorusNotSurj hTorusInt
    k R ek L' hL'_inj ⟨X', f', hflat', hlft', hqc', he₀', he₁'⟩

end Conjunct3And4

end OMAProofCD

theorem OMA.solution : type_of% @OMA.S_mo_476738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ _ _ L _ _ hL X f _ _ _ _ _ _ hsm hx0 hInt hsurj
    exact OMAProofB.complete_dvr_global_section_rigidity R L hL X f hsm hx0 hInt hsurj
  · intro k _ _
    exact ⟨OMAProofA.uve_smooth k,
      OMAProofA.uve_global_sections_bijective k,
      OMAProofA.torus2_not_surjective k⟩
  · intro k _ _ R _ _ _ _ ek L _ _ hL
    exact OMAProofCD.complete_dvr_obstruction
      (fun R _ _ _ _ L _ _ hL X f _ _ _ hsm hx0 hInt hsurj =>
        OMAProofB.complete_dvr_global_section_rigidity R L hL X f hsm hx0 hInt hsurj)
      (fun k _ _ => OMAProofA.uve_smooth k)
      (fun k _ _ => OMAProofA.uve_global_sections_bijective k)
      (fun k _ _ => OMAProofA.uve_has_k_point k)
      (fun L _ => OMAProofA.torus2_not_surjective L)
      (fun L _ => OMAProofA.torus2_isIntegral L)
      k R ek L hL
  · intro k _ _ L _ _ hL
    exact OMAProofCD.affine_line_obstruction
      (fun R _ _ _ _ L _ _ hL X f _ _ _ hsm hx0 hInt hsurj =>
        OMAProofB.complete_dvr_global_section_rigidity R L hL X f hsm hx0 hInt hsurj)
      (fun k _ _ => OMAProofA.uve_smooth k)
      (fun k _ _ => OMAProofA.uve_global_sections_bijective k)
      (fun k _ _ => OMAProofA.uve_has_k_point k)
      (fun L _ => OMAProofA.torus2_not_surjective L)
      (fun L _ => OMAProofA.torus2_isIntegral L)
      k L hL
