import OMAStatements.S_mo_19408

namespace OMA.P_mo_19408

open OMA.S_mo_19408
open scoped Polynomial

section Section1

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

lemma monicPoly_tail_degree_lt {n : ℕ} [Nontrivial R] (c : Fin n → R) :
    (∑ j : Fin n, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).degree < (n : WithBot ℕ) := by
  cases n with
  | zero =>
    simp
  | succ m =>
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sup_le (a := (m : WithBot ℕ)) ?_) ?_
    · intro j _
      calc (Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)).degree
          ≤ (Polynomial.C (c j)).degree + (Polynomial.X ^ (j : ℕ)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + ((j : ℕ) : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
        _ = ((j : ℕ) : WithBot ℕ) := zero_add _
        _ ≤ (m : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp j.isLt)
    · exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)

lemma monicPoly_monic {n : ℕ} (c : Fin n → R) : (monicPoly c).Monic := by
  nontriviality R
  rw [monicPoly]
  exact (Polynomial.monic_X_pow n).add_of_left (by
    rw [Polynomial.degree_X_pow]
    exact monicPoly_tail_degree_lt c)

lemma monicPoly_degree [Nontrivial R] {n : ℕ} (c : Fin n → R) :
    (monicPoly c).degree = (n : WithBot ℕ) := by
  rw [monicPoly, Polynomial.degree_add_eq_left_of_degree_lt]
  · exact Polynomial.degree_X_pow n
  · rw [Polynomial.degree_X_pow]
    exact monicPoly_tail_degree_lt c

lemma monicPoly_natDegree [Nontrivial R] {n : ℕ} (c : Fin n → R) :
    (monicPoly c).natDegree = n := by
  rw [Polynomial.natDegree_eq_of_degree_eq_some (monicPoly_degree c)]

lemma monicPoly_map {n : ℕ} (g : R →+* S) (c : Fin n → R) :
    (monicPoly c).map g = monicPoly (g ∘ c) := by
  simp [monicPoly, Polynomial.map_sum]

lemma cyclicLift_map {d n : ℕ} (g : R →ₐ[k] S) (a : Fin d → Fin n → R)
    (f : MvPolynomial (Fin (d + 1)) k) :
    (cyclicLift (k := k) a f).map g.toRingHom =
      cyclicLift (k := k) (fun i j => g (a i j)) f := by
  have h : (Polynomial.mapRingHom g.toRingHom).comp (cyclicLift (k := k) a).toRingHom =
      (cyclicLift (k := k) (fun i j => g (a i j))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        cyclicLift, MvPolynomial.aeval_C, Polynomial.algebraMap_apply]
      change Polynomial.map g.toRingHom (Polynomial.C (algebraMap k R r)) =
        Polynomial.C (algebraMap k S r)
      rw [Polynomial.map_C]
      exact congr_arg Polynomial.C (g.commutes r)
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [cyclicLift]
      · simp [cyclicLift, Polynomial.map_sum]
  exact RingHom.congr_fun h f

lemma cyclicRem_map {d n : ℕ} (g : R →ₐ[k] S) (c : Fin n → R) (a : Fin d → Fin n → R)
    (f : MvPolynomial (Fin (d + 1)) k) :
    (cyclicRem (k := k) c a f).map g.toRingHom =
      cyclicRem (k := k) (g ∘ c) (fun i j => g (a i j)) f := by
  rw [cyclicRem, Polynomial.map_modByMonic _ (monicPoly_monic c),
    monicPoly_map, cyclicLift_map, cyclicRem]
  rfl

lemma aeval_cyclicChartEq {d n : ℕ} (c : Fin n → R) (a : Fin d → Fin n → R)
    (f : MvPolynomial (Fin (d + 1)) k) (r : Fin n) :
    MvPolynomial.aeval (Sum.elim c (Function.uncurry a)) (cyclicChartEq n f r) =
      (cyclicRem (k := k) c a f).coeff r := by
  set g : MvPolynomial (CyclicVar d n) k →ₐ[k] R :=
    MvPolynomial.aeval (Sum.elim c (Function.uncurry a))
  have h := cyclicRem_map (k := k) g (fun j : Fin n => MvPolynomial.X (Sum.inl j))
    (fun i j => MvPolynomial.X (Sum.inr (i, j))) f
  have hc : (g ∘ fun j : Fin n => MvPolynomial.X (Sum.inl j)) = c := by
    ext j; simp [g]
  have ha : (fun i j => g (MvPolynomial.X (Sum.inr (i, j)))) = a := by
    ext i j; simp [g]
  rw [hc, ha] at h
  have hcoeff := congr_arg (fun p => p.coeff r) h
  simpa [cyclicChartEq, Polynomial.coeff_map, g] using hcoeff

lemma cyclicRem_eq_zero_iff_coeff {d n : ℕ} (c : Fin n → R) (a : Fin d → Fin n → R)
    (f : MvPolynomial (Fin (d + 1)) k) :
    cyclicRem (k := k) c a f = 0 ↔ ∀ r : Fin n, (cyclicRem (k := k) c a f).coeff r = 0 := by
  constructor
  · intro h r; simp [h]
  · intro h
    nontriviality R
    ext m
    by_cases hm : m < n
    · exact h ⟨m, hm⟩
    · apply Polynomial.coeff_eq_zero_of_degree_lt
      have hlt : (cyclicRem (k := k) c a f).degree < (monicPoly c).degree :=
        Polynomial.degree_modByMonic_lt _ (monicPoly_monic c)
      rw [monicPoly_degree] at hlt
      exact lt_of_lt_of_le hlt (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm))

lemma mk_C_mul_eq_smul {d : ℕ} (J : Ideal (MvPolynomial (Fin (d + 1)) R)) (r : R)
    (p : MvPolynomial (Fin (d + 1)) R) :
    Ideal.Quotient.mk J (MvPolynomial.C r) * Ideal.Quotient.mk J p =
      r • Ideal.Quotient.mk J p := by
  rw [← map_mul, ← MvPolynomial.smul_eq_C_mul]
  rfl

/-- Exact `R`-algebra isomorphism `R[x_0, ..., x_d] / cyclicFamilyIdeal c a ≃ₐ[R] AdjoinRoot (monicPoly c)`. -/
noncomputable def cyclicQuotEquivAdjoinRoot {d n : ℕ}
    (c : Fin n → R) (a : Fin d → Fin n → R) :
    (MvPolynomial (Fin (d + 1)) R ⧸ cyclicFamilyIdeal c a) ≃ₐ[R] AdjoinRoot (monicPoly c) := by
  let toA : MvPolynomial (Fin (d + 1)) R →ₐ[R] AdjoinRoot (monicPoly c) :=
    MvPolynomial.aeval <| Fin.cases (AdjoinRoot.root (monicPoly c))
      (fun i => ∑ j : Fin n, AdjoinRoot.of (monicPoly c) (a i j) *
        (AdjoinRoot.root (monicPoly c)) ^ (j : ℕ))
  have htoA : cyclicFamilyIdeal c a ≤ RingHom.ker toA.toRingHom := by
    rw [cyclicFamilyIdeal, Ideal.span_le]
    rintro p (hp | ⟨i, rfl⟩)
    · simp only [Set.mem_singleton_iff] at hp
      subst hp
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_add, map_pow, map_sum, map_mul, toA, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Fin.cases_zero]
      have hroot : Polynomial.eval₂ (AdjoinRoot.of (monicPoly c))
          (AdjoinRoot.root (monicPoly c)) (monicPoly c) = 0 :=
        AdjoinRoot.eval₂_root (monicPoly c)
      conv at hroot => arg 1; arg 3; unfold monicPoly
      rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_finsetSum] at hroot
      simpa [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        using hroot
    · simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, map_sum, map_mul, map_pow, toA, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Fin.cases_succ, Fin.cases_zero]
      exact sub_self _
  let fwd : (MvPolynomial (Fin (d + 1)) R ⧸ cyclicFamilyIdeal c a) →ₐ[R] AdjoinRoot (monicPoly c) :=
    Ideal.Quotient.liftₐ (cyclicFamilyIdeal c a) toA htoA
  let mkQ : MvPolynomial (Fin (d + 1)) R →ₐ[R] (MvPolynomial (Fin (d + 1)) R ⧸ cyclicFamilyIdeal c a) :=
    Ideal.Quotient.mkₐ R (cyclicFamilyIdeal c a)
  have hmk_root : Polynomial.aeval (mkQ (MvPolynomial.X 0)) (monicPoly c) = 0 := by
    have hmem : MvPolynomial.X 0 ^ n +
        ∑ j : Fin n, MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (j : ℕ) ∈ cyclicFamilyIdeal c a :=
      Ideal.subset_span (Or.inl rfl)
    have h0 : mkQ (MvPolynomial.X 0 ^ n +
        ∑ j : Fin n, MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (j : ℕ)) = 0 := by
      simpa [mkQ] using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    simpa [monicPoly, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      mkQ] using h0
  let bwd : AdjoinRoot (monicPoly c) →ₐ[R] (MvPolynomial (Fin (d + 1)) R ⧸ cyclicFamilyIdeal c a) :=
    AdjoinRoot.liftAlgHom (monicPoly c) (Algebra.ofId R _) (mkQ (MvPolynomial.X 0)) hmk_root
  have hfwd_mk : ∀ p, fwd (Ideal.Quotient.mk (cyclicFamilyIdeal c a) p) = toA p := fun _ => rfl
  have hbwd_root : bwd (AdjoinRoot.root (monicPoly c)) = mkQ (MvPolynomial.X 0) := by
    dsimp only [bwd]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change fwd (bwd (AdjoinRoot.root (monicPoly c))) = AdjoinRoot.root (monicPoly c)
    rw [hbwd_root]
    change fwd (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
    rw [hfwd_mk]
    simp [toA]
  · apply Ideal.Quotient.algHom_ext R
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change bwd (fwd (Ideal.Quotient.mk _ (MvPolynomial.X 0))) = mkQ (MvPolynomial.X 0)
      rw [hfwd_mk]
      simp [toA, hbwd_root]
    · have hmem : MvPolynomial.X i.succ -
          ∑ j : Fin n, MvPolynomial.C (a i j) * MvPolynomial.X 0 ^ (j : ℕ) ∈
            cyclicFamilyIdeal c a :=
        Ideal.subset_span (Or.inr ⟨i, rfl⟩)
      have h0 : mkQ (MvPolynomial.X i.succ -
          ∑ j : Fin n, MvPolynomial.C (a i j) * MvPolynomial.X 0 ^ (j : ℕ)) = 0 := by
        simpa [mkQ] using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
      have heq : mkQ (MvPolynomial.X i.succ) =
          ∑ j : Fin n, (algebraMap R _ (a i j)) * (mkQ (MvPolynomial.X 0)) ^ (j : ℕ) := by
        rw [map_sub, sub_eq_zero] at h0
        simpa [map_sum, map_mul, map_pow] using h0
      change bwd (fwd (Ideal.Quotient.mk _ (MvPolynomial.X i.succ))) = mkQ (MvPolynomial.X i.succ)
      rw [hfwd_mk, heq]
      simp only [toA, MvPolynomial.aeval_X, Fin.cases_succ, map_sum, map_mul, map_pow,
        hbwd_root]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      change bwd (algebraMap R (AdjoinRoot (monicPoly c)) (a i j)) = _
      exact bwd.commutes (a i j)

lemma cyclicQuotEquivAdjoinRoot_mk_X0 {d n : ℕ}
    (c : Fin n → R) (a : Fin d → Fin n → R) :
    cyclicQuotEquivAdjoinRoot c a
      (Ideal.Quotient.mk (cyclicFamilyIdeal c a) (MvPolynomial.X 0)) =
      AdjoinRoot.root (monicPoly c) := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
  simp

lemma isCyclicBasis_cyclicFamilyIdeal {d n : ℕ}
    (c : Fin n → R) (a : Fin d → Fin n → R) :
    IsCyclicBasis (cyclicFamilyIdeal c a) n := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have : Subsingleton (MvPolynomial (Fin (d + 1)) R ⧸ cyclicFamilyIdeal c a) :=
      Module.subsingleton R _
    exact ⟨linearIndependent_of_subsingleton, Subsingleton.elim _ _⟩
  · let e := cyclicQuotEquivAdjoinRoot (d := d) c a
    let pb := AdjoinRoot.powerBasis' (monicPoly_monic c)
    have hdim : pb.dim = n := by
      simp [pb, AdjoinRoot.powerBasis'_dim, monicPoly_natDegree]
    let b : Module.Basis (Fin n) R (MvPolynomial (Fin (d + 1)) R ⧸ cyclicFamilyIdeal c a) :=
      (pb.basis.reindex (finCongr hdim)).map e.symm.toLinearEquiv
    have hb : ∀ j : Fin n,
        b j = Ideal.Quotient.mk (cyclicFamilyIdeal c a) (MvPolynomial.X 0 ^ (j : ℕ)) := by
      intro j
      have he : e (Ideal.Quotient.mk (cyclicFamilyIdeal c a) (MvPolynomial.X 0 ^ (j : ℕ))) =
          (AdjoinRoot.root (monicPoly c)) ^ (j : ℕ) := by
        rw [map_pow, map_pow, cyclicQuotEquivAdjoinRoot_mk_X0]
      have hpb : (pb.basis.reindex (finCongr hdim)) j =
          (AdjoinRoot.root (monicPoly c)) ^ (j : ℕ) := by
        simp [pb, AdjoinRoot.powerBasis'_gen]
      change e.symm ((pb.basis.reindex (finCongr hdim)) j) = _
      rw [hpb, ← he, e.symm_apply_apply]
    refine ⟨?_, ?_⟩
    · convert b.linearIndependent using 1
      ext j; exact (hb j).symm
    · convert b.span_eq using 2
      ext x; simp [hb]

lemma cyclicQuotEquivAdjoinRoot_map {d n : ℕ}
    (c : Fin n → R) (a : Fin d → Fin n → R) (f : MvPolynomial (Fin (d + 1)) k) :
    cyclicQuotEquivAdjoinRoot c a
      (Ideal.Quotient.mk (cyclicFamilyIdeal c a) (MvPolynomial.map (algebraMap k R) f)) =
      AdjoinRoot.mk (monicPoly c) (cyclicLift (k := k) a f) := by
  have h :
      ((cyclicQuotEquivAdjoinRoot c a).toRingHom.comp
        ((Ideal.Quotient.mk (cyclicFamilyIdeal c a)).comp
          (MvPolynomial.map (algebraMap k R)))) =
      (AdjoinRoot.mk (monicPoly c)).comp (cyclicLift (k := k) a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, cyclicLift, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        AdjoinRoot.mk_C]
      change cyclicQuotEquivAdjoinRoot c a
          (algebraMap R (MvPolynomial (Fin (d + 1)) R ⧸ cyclicFamilyIdeal c a) (algebraMap k R r)) =
        algebraMap R (AdjoinRoot (monicPoly c)) (algebraMap k R r)
      exact (cyclicQuotEquivAdjoinRoot c a).commutes (algebraMap k R r)
    · intro j
      simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, cyclicLift, MvPolynomial.aeval_X]
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [Fin.cases_zero]
        change cyclicQuotEquivAdjoinRoot c a
            (Ideal.Quotient.mk (cyclicFamilyIdeal c a) (MvPolynomial.X 0)) =
          AdjoinRoot.mk (monicPoly c) Polynomial.X
        rw [cyclicQuotEquivAdjoinRoot_mk_X0]; rfl
      · rw [Fin.cases_succ]
        change MvPolynomial.aeval _ (MvPolynomial.X i.succ) =
          AdjoinRoot.mk (monicPoly c) (∑ j : Fin n, Polynomial.C (a i j) * Polynomial.X ^ (j : ℕ))
        simp [map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  exact RingHom.congr_fun h f

lemma map_mem_cyclicFamilyIdeal_iff {d n : ℕ}
    (c : Fin n → R) (a : Fin d → Fin n → R) (f : MvPolynomial (Fin (d + 1)) k) :
    MvPolynomial.map (algebraMap k R) f ∈ cyclicFamilyIdeal c a ↔
      ∀ r : Fin n, (cyclicRem (k := k) c a f).coeff r = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h0 : Ideal.Quotient.mk (cyclicFamilyIdeal c a) (MvPolynomial.map (algebraMap k R) f) = 0 ↔
      cyclicQuotEquivAdjoinRoot c a
        (Ideal.Quotient.mk (cyclicFamilyIdeal c a) (MvPolynomial.map (algebraMap k R) f)) = 0 :=
    (map_eq_zero_iff (cyclicQuotEquivAdjoinRoot c a) (cyclicQuotEquivAdjoinRoot c a).injective).symm
  rw [h0, cyclicQuotEquivAdjoinRoot_map, AdjoinRoot.mk_eq_zero,
    ← Polynomial.modByMonic_eq_zero_iff_dvd (monicPoly_monic c)]
  exact cyclicRem_eq_zero_iff_coeff (k := k) c a f

lemma chartHomToIdeal_spec {d n : ℕ} {I : Ideal (MvPolynomial (Fin (d + 1)) k)}
    (φ : CyclicChartRing n I →ₐ[k] R) :
    I.map (MvPolynomial.map (algebraMap k R)) ≤ chartHomToIdeal φ ∧
    IsCyclicBasis (chartHomToIdeal φ) n := by
  set c : Fin n → R := fun j => φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j)))
  set a : Fin d → Fin n → R := fun i j => φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, j))))
  refine ⟨?_, isCyclicBasis_cyclicFamilyIdeal c a⟩
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, chartHomToIdeal, map_mem_cyclicFamilyIdeal_iff (k := k) c a f]
  intro r
  have hcomp : φ.comp (Ideal.Quotient.mkₐ k (cyclicChartIdeal n I)) =
      MvPolynomial.aeval (Sum.elim c (Function.uncurry a)) := by
    apply MvPolynomial.algHom_ext
    rintro (j | ⟨i, j⟩) <;> simp [c, a]
  have h0 := congr_arg (fun ψ => ψ (cyclicChartEq n f r)) hcomp
  have hmem : cyclicChartEq n f r ∈ cyclicChartIdeal n I :=
    Ideal.subset_span ⟨f, hf, r, rfl⟩
  have hzero : Ideal.Quotient.mk (cyclicChartIdeal n I) (cyclicChartEq n f r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hzero, map_zero,
    aeval_cyclicChartEq (k := k) c a f r] at h0
  exact h0.symm

lemma chartHomToIdeal_injective {d n : ℕ} {I : Ideal (MvPolynomial (Fin (d + 1)) k)} :
    Function.Injective (chartHomToIdeal (k := k) (R := R) (I := I) (n := n)) := by
  intro φ₁ φ₂ h
  set c₁ := fun j : Fin n => φ₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j)))
  set a₁ := fun (i : Fin d) (j : Fin n) => φ₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, j))))
  set c₂ := fun j : Fin n => φ₂ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j)))
  set a₂ := fun (i : Fin d) (j : Fin n) => φ₂ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, j))))
  set J := chartHomToIdeal φ₁
  have hbasis := isCyclicBasis_cyclicFamilyIdeal c₁ a₁
  have hli : LinearIndependent R (fun j : Fin n => Ideal.Quotient.mk J (MvPolynomial.X 0 ^ (j : ℕ))) :=
    hbasis.1
  have hJ₂ : chartHomToIdeal φ₂ = J := h.symm
  have hc : c₁ = c₂ := by
    have h1 : MvPolynomial.X 0 ^ n +
        ∑ j : Fin n, MvPolynomial.C (c₁ j) * MvPolynomial.X 0 ^ (j : ℕ) ∈ J :=
      Ideal.subset_span (Or.inl rfl)
    have h2 : MvPolynomial.X 0 ^ n +
        ∑ j : Fin n, MvPolynomial.C (c₂ j) * MvPolynomial.X 0 ^ (j : ℕ) ∈ J := by
      rw [← hJ₂]; exact Ideal.subset_span (Or.inl rfl)
    have hsub : ∑ j : Fin n, MvPolynomial.C (c₁ j - c₂ j) * MvPolynomial.X 0 ^ (j : ℕ) ∈ J := by
      have hdiff := J.sub_mem h1 h2
      convert hdiff using 1
      simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul, map_sub]
    have hsum : ∑ j : Fin n, (c₁ j - c₂ j) • Ideal.Quotient.mk J (MvPolynomial.X 0 ^ (j : ℕ)) = 0 := by
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsub
      rw [map_sum] at h0
      refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans h0
      rw [map_mul, mk_C_mul_eq_smul]
    ext j
    have h0 := Fintype.linearIndependent_iff.mp hli (fun j => c₁ j - c₂ j) hsum j
    exact sub_eq_zero.mp h0
  have ha : a₁ = a₂ := by
    ext i j
    have h1 : MvPolynomial.X i.succ -
        ∑ j : Fin n, MvPolynomial.C (a₁ i j) * MvPolynomial.X 0 ^ (j : ℕ) ∈ J :=
      Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have h2 : MvPolynomial.X i.succ -
        ∑ j : Fin n, MvPolynomial.C (a₂ i j) * MvPolynomial.X 0 ^ (j : ℕ) ∈ J := by
      rw [← hJ₂]; exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have hsub : ∑ j : Fin n, MvPolynomial.C (a₂ i j - a₁ i j) * MvPolynomial.X 0 ^ (j : ℕ) ∈ J := by
      have hdiff := J.sub_mem h1 h2
      convert hdiff using 1
      simp only [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← sub_mul, map_sub]
    have hsum : ∑ j : Fin n, (a₂ i j - a₁ i j) • Ideal.Quotient.mk J (MvPolynomial.X 0 ^ (j : ℕ)) = 0 := by
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hsub
      rw [map_sum] at h0
      refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans h0
      rw [map_mul, mk_C_mul_eq_smul]
    have h0 := Fintype.linearIndependent_iff.mp hli (fun j => a₂ i j - a₁ i j) hsum j
    exact (sub_eq_zero.mp h0).symm
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  rintro (j | ⟨i, j⟩)
  · exact congr_fun hc j
  · exact congr_fun (congr_fun ha i) j

lemma chartHomToIdeal_surjective {d n : ℕ} {I : Ideal (MvPolynomial (Fin (d + 1)) k)}
    (J : Ideal (MvPolynomial (Fin (d + 1)) R))
    (hI : I.map (MvPolynomial.map (algebraMap k R)) ≤ J)
    (hB : IsCyclicBasis J n) :
    ∃ φ : CyclicChartRing n I →ₐ[k] R, chartHomToIdeal φ = J := by
  let b : Module.Basis (Fin n) R (MvPolynomial (Fin (d + 1)) R ⧸ J) :=
    Module.Basis.mk hB.1 (le_of_eq hB.2.symm)
  let c : Fin n → R := fun j => -(b.repr (Ideal.Quotient.mk J (MvPolynomial.X 0 ^ n)) j)
  let a : Fin d → Fin n → R := fun i j => b.repr (Ideal.Quotient.mk J (MvPolynomial.X i.succ)) j
  have hle : cyclicFamilyIdeal c a ≤ J := by
    rw [cyclicFamilyIdeal, Ideal.span_le]
    rintro p (hp | ⟨i, rfl⟩)
    · simp only [Set.mem_singleton_iff] at hp; subst hp
      rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
      have hrep := b.sum_repr (Ideal.Quotient.mk J (MvPolynomial.X 0 ^ n))
      simp only [b, Module.Basis.mk_apply] at hrep
      rw [map_add, map_sum]
      have hterm : ∑ j : Fin n, Ideal.Quotient.mk J (MvPolynomial.C (c j) * MvPolynomial.X 0 ^ (j : ℕ)) =
          -(∑ j : Fin n, (b.repr (Ideal.Quotient.mk J (MvPolynomial.X 0 ^ n)) j) •
            Ideal.Quotient.mk J (MvPolynomial.X 0 ^ (j : ℕ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, mk_C_mul_eq_smul, neg_smul]
      rw [hterm, hrep, add_neg_cancel]
    · rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
      have hrep := b.sum_repr (Ideal.Quotient.mk J (MvPolynomial.X i.succ))
      simp only [b, Module.Basis.mk_apply] at hrep
      rw [map_sub, map_sum]
      have hterm : ∑ j : Fin n, Ideal.Quotient.mk J (MvPolynomial.C (a i j) * MvPolynomial.X 0 ^ (j : ℕ)) =
          ∑ j : Fin n, (b.repr (Ideal.Quotient.mk J (MvPolynomial.X i.succ)) j) •
            Ideal.Quotient.mk J (MvPolynomial.X 0 ^ (j : ℕ)) :=
        Finset.sum_congr rfl fun j _ => by rw [map_mul, mk_C_mul_eq_smul]
      rw [hterm, hrep, sub_self]
  have heq : cyclicFamilyIdeal c a = J := by
    refine le_antisymm hle ?_
    intro g hg
    have hspan := (isCyclicBasis_cyclicFamilyIdeal c a).2
    have hmem : Ideal.Quotient.mk (cyclicFamilyIdeal c a) g ∈
        Submodule.span R (Set.range (fun j : Fin n =>
          Ideal.Quotient.mk (cyclicFamilyIdeal c a) (MvPolynomial.X 0 ^ (j : ℕ)))) := by
      rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hdiff : g - ∑ j : Fin n, MvPolynomial.C (r j) * MvPolynomial.X 0 ^ (j : ℕ) ∈
        cyclicFamilyIdeal c a := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, ← hr]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, mk_C_mul_eq_smul]
    have hsumJ : ∑ j : Fin n, MvPolynomial.C (r j) * MvPolynomial.X 0 ^ (j : ℕ) ∈ J := by
      have := J.sub_mem hg (hle hdiff)
      simpa using this
    have h0 : ∑ j : Fin n, r j • Ideal.Quotient.mk J (MvPolynomial.X 0 ^ (j : ℕ)) = 0 := by
      have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hsumJ
      rw [map_sum] at hq
      refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hq
      rw [map_mul, mk_C_mul_eq_smul]
    have hr0 : ∀ j : Fin n, r j = 0 := Fintype.linearIndependent_iff.mp hB.1 r h0
    simpa [hr0] using hdiff
  have hker : cyclicChartIdeal n I ≤
      RingHom.ker (MvPolynomial.aeval (Sum.elim c (Function.uncurry a))).toRingHom := by
    rw [cyclicChartIdeal, Ideal.span_le]
    rintro p ⟨f, hf, r, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_cyclicChartEq (k := k) c a f r]
    have hfJ : MvPolynomial.map (algebraMap k R) f ∈ cyclicFamilyIdeal c a := by
      rw [heq]; exact hI (Ideal.mem_map_of_mem _ hf)
    exact (map_mem_cyclicFamilyIdeal_iff (k := k) c a f).mp hfJ r
  refine ⟨Ideal.Quotient.liftₐ (cyclicChartIdeal n I)
    (MvPolynomial.aeval (Sum.elim c (Function.uncurry a))) hker, ?_⟩
  rw [chartHomToIdeal]
  convert heq using 2
  · ext j; change MvPolynomial.aeval (Sum.elim c (Function.uncurry a)) (MvPolynomial.X (Sum.inl j)) = c j
    simp
  · ext i j
    change MvPolynomial.aeval (Sum.elim c (Function.uncurry a)) (MvPolynomial.X (Sum.inr (i, j))) = a i j
    simp

lemma chartHomToIdeal_baseChange {d n : ℕ} {I : Ideal (MvPolynomial (Fin (d + 1)) k)}
    (g : R →ₐ[k] S) (φ : CyclicChartRing n I →ₐ[k] R) :
    (chartHomToIdeal φ).map (MvPolynomial.map g.toRingHom) = chartHomToIdeal (g.comp φ) := by
  rw [chartHomToIdeal, chartHomToIdeal, cyclicFamilyIdeal, cyclicFamilyIdeal, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨q, rfl | ⟨i, rfl⟩, rfl⟩
    · left
      simp [map_add, map_pow, map_sum, map_mul]
    · right
      exact ⟨i, by simp [map_sub, map_sum, map_mul, map_pow]⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨_, Or.inl rfl, by simp [map_add, map_pow, map_sum, map_mul]⟩
    · exact ⟨_, Or.inr ⟨i, rfl⟩, by simp [map_sub, map_sum, map_mul, map_pow]⟩

-- Companion matrix multiplication operators
lemma aeval_commute_self {A : Type*} [Ring A] [Algebra R A] (x : A) (p : Polynomial R) :
    Commute (Polynomial.aeval x p) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]; exact hp.add_left hq
  | monomial n r =>
    rw [Polynomial.aeval_monomial]
    have hr : Commute (algebraMap R A r) x := Algebra.commutes r x
    exact hr.mul_left (Commute.pow_left (Commute.refl x) n)

lemma companionMatrix_mulVec_single_lt {n : ℕ} (c : Fin (n + 1) → R)
    (j : Fin (n + 1)) (hj : j.val + 1 < n + 1) :
    (companionMatrix c).mulVec (Pi.single j 1) = Pi.single ⟨j.val + 1, hj⟩ 1 := by
  ext r
  rw [Matrix.mulVec_single]
  simp only [Pi.smul_apply, Matrix.col_apply, companionMatrix,
    Matrix.of_apply, Pi.single_apply, MulOpposite.smul_eq_mul_unop]
  have hne : j.val + 1 ≠ n + 1 := ne_of_lt hj
  simp only [hne, ↓reduceIte]
  by_cases hr : r = ⟨j.val + 1, hj⟩
  · subst hr; simp
  · have hne' : r.val ≠ j.val + 1 := fun h => hr (Fin.ext h)
    simp [hr, hne']

lemma companionMatrix_mulVec_last {n : ℕ} (c : Fin (n + 1) → R) :
    (companionMatrix c).mulVec (Pi.single ⟨n, Nat.lt_succ_self n⟩ 1) = -c := by
  ext r
  rw [Matrix.mulVec_single]
  simp [companionMatrix]

lemma companionMatrix_pow_mulVec_zero {n : ℕ} (c : Fin (n + 1) → R) (j : Fin (n + 1)) :
    (companionMatrix c ^ (j : ℕ)).mulVec (Pi.single 0 1) = Pi.single j 1 := by
  rcases j with ⟨j, hj⟩
  induction j with
  | zero =>
    ext r; simp [Matrix.one_apply, Pi.single_apply]
  | succ m ih =>
    have hm : m < n + 1 := Nat.lt_of_succ_lt hj
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih hm]
    exact companionMatrix_mulVec_single_lt c ⟨m, hm⟩ hj

lemma companionMatrix_aeval_monicPoly {n : ℕ} (c : Fin (n + 1) → R) :
    Polynomial.aeval (companionMatrix c) (monicPoly c) = 0 := by
  have h0 : (Polynomial.aeval (companionMatrix c) (monicPoly c)).mulVec (Pi.single 0 1) = 0 := by
    simp only [monicPoly, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, Matrix.add_mulVec, Matrix.sum_mulVec]
    have hpow : (companionMatrix c ^ (n + 1)).mulVec (Pi.single 0 1) = -c := by
      rw [pow_succ', ← Matrix.mulVec_mulVec,
        companionMatrix_pow_mulVec_zero c ⟨n, Nat.lt_succ_self n⟩,
        companionMatrix_mulVec_last c]
    rw [hpow]
    ext r
    simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.zero_apply]
    have hterm : ∀ j : Fin (n + 1),
        ((algebraMap R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) (c j)) *
          companionMatrix c ^ (j : ℕ)).mulVec (Pi.single 0 1) r =
        if r = j then c j else 0 := by
      intro j
      rw [← Matrix.mulVec_mulVec, companionMatrix_pow_mulVec_zero c j,
        Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
      simp [Pi.single_apply]
    simp [hterm]
  ext r j
  have hcomm : Commute (Polynomial.aeval (companionMatrix c) (monicPoly c))
      (companionMatrix c ^ (j : ℕ)) :=
    (aeval_commute_self (companionMatrix c) (monicPoly c)).pow_right (j : ℕ)
  have hcol : (Polynomial.aeval (companionMatrix c) (monicPoly c)).mulVec (Pi.single j 1) = 0 := by
    rw [← companionMatrix_pow_mulVec_zero c j, Matrix.mulVec_mulVec, hcomm.eq,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have := congr_fun hcol r
  simpa [Matrix.mulVec_single] using this

lemma companionMatrix_aeval_mulVec_zero {n : ℕ} (c : Fin (n + 1) → R) (p : Polynomial R)
    (r : Fin (n + 1)) :
    (Polynomial.aeval (companionMatrix c) p).mulVec (Pi.single 0 1) r =
      (p %ₘ monicPoly c).coeff r := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · set q := p /ₘ monicPoly c
    set rem := p %ₘ monicPoly c
    have hdiv : p = monicPoly c * q + rem :=
      (Polynomial.modByMonic_add_div p (monicPoly c)).symm.trans (add_comm _ _)
    have haeval : Polynomial.aeval (companionMatrix c) p =
        Polynomial.aeval (companionMatrix c) rem := by
      conv_lhs => rw [hdiv]
      rw [map_add, map_mul, companionMatrix_aeval_monicPoly, zero_mul, zero_add]
    rw [haeval]
    have hdeg : rem.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      rw [← monicPoly_degree c]
      exact Polynomial.degree_modByMonic_lt p (monicPoly_monic c)
    have hrem : rem = ∑ j : Fin (n + 1), Polynomial.C (rem.coeff j) * Polynomial.X ^ (j : ℕ) := by
      ext m
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hm : m < n + 1
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro j _ hj
          have hne : m ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg
            (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)))
        · intro j _
          have hne : m ≠ (j : ℕ) := fun h => hm (h ▸ j.isLt)
          simp [hne]
    conv_lhs => rw [hrem]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Matrix.sum_mulVec, Finset.sum_apply]
    have hterm : ∀ j : Fin (n + 1),
        (algebraMap R (Matrix (Fin (n + 1)) (Fin (n + 1)) R) (rem.coeff j) *
          companionMatrix c ^ (j : ℕ)).mulVec (Pi.single 0 1) r =
        if r = j then rem.coeff j else 0 := by
      intro j
      rw [← Matrix.mulVec_mulVec, companionMatrix_pow_mulVec_zero c j,
        Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
      simp [Pi.single_apply]
    simp [hterm]

lemma companionMatrix_aeval_eq_zero_iff {n : ℕ} (c : Fin (n + 1) → R) (p : Polynomial R) :
    Polynomial.aeval (companionMatrix c) p = 0 ↔
      ∀ r : Fin (n + 1), (p %ₘ monicPoly c).coeff r = 0 := by
  constructor
  · intro h r
    rw [← companionMatrix_aeval_mulVec_zero c p r, h, Matrix.zero_mulVec, Pi.zero_apply]
  · intro h
    have h0 : (Polynomial.aeval (companionMatrix c) p).mulVec (Pi.single 0 1) = 0 := by
      ext r
      rw [companionMatrix_aeval_mulVec_zero c p r, h r, Pi.zero_apply]
    ext r j
    have hcomm : Commute (Polynomial.aeval (companionMatrix c) p)
        (companionMatrix c ^ (j : ℕ)) :=
      (aeval_commute_self (companionMatrix c) p).pow_right (j : ℕ)
    have hcol : (Polynomial.aeval (companionMatrix c) p).mulVec (Pi.single j 1) = 0 := by
      rw [← companionMatrix_pow_mulVec_zero c j, Matrix.mulVec_mulVec, hcomm.eq,
        ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have := congr_fun hcol r
    simpa [Matrix.mulVec_single] using this

lemma cyclicChartIdeal_span {d n : ℕ} (G : Set (MvPolynomial (Fin (d + 1)) k)) :
    cyclicChartIdeal (n + 1) (Ideal.span G) =
      Ideal.span { p | ∃ g ∈ G, ∃ r : Fin (n + 1), p = cyclicChartEq (n + 1) g r } := by
  set J_G : Ideal (MvPolynomial (CyclicVar d (n + 1)) k) :=
    Ideal.span { p | ∃ g ∈ G, ∃ r : Fin (n + 1), p = cyclicChartEq (n + 1) g r }
  refine le_antisymm ?_ ?_
  · rw [cyclicChartIdeal, Ideal.span_le]
    rintro p ⟨f, hf, r, rfl⟩
    set B := MvPolynomial (CyclicVar d (n + 1)) k ⧸ J_G
    set mkB : MvPolynomial (CyclicVar d (n + 1)) k →ₐ[k] B := Ideal.Quotient.mkₐ k J_G
    set cB : Fin (n + 1) → B := fun j => mkB (MvPolynomial.X (Sum.inl j))
    set aB : Fin d → Fin (n + 1) → B := fun i j => mkB (MvPolynomial.X (Sum.inr (i, j)))
    have hcomp : MvPolynomial.aeval (Sum.elim cB (Function.uncurry aB)) = mkB := by
      apply MvPolynomial.algHom_ext
      rintro (j | ⟨i, j⟩) <;> simp [cB, aB]
    have hG_le : G ⊆ RingHom.ker ((AdjoinRoot.mk (monicPoly cB)).comp
        (cyclicLift (k := k) aB).toRingHom) := by
      intro g hg
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, AdjoinRoot.mk_eq_zero,
        ← Polynomial.modByMonic_eq_zero_iff_dvd (monicPoly_monic cB)]
      change cyclicRem (k := k) cB aB g = 0
      rw [cyclicRem_eq_zero_iff_coeff (k := k) cB aB g]
      intro s
      rw [← aeval_cyclicChartEq (k := k) cB aB g s, hcomp, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨g, hg, s, rfl⟩
    have hI_le : Ideal.span G ≤ RingHom.ker ((AdjoinRoot.mk (monicPoly cB)).comp
        (cyclicLift (k := k) aB).toRingHom) :=
      Ideal.span_le.mpr hG_le
    have hf0 := hI_le hf
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd (monicPoly_monic cB)] at hf0
    change cyclicRem (k := k) cB aB f = 0 at hf0
    rw [cyclicRem_eq_zero_iff_coeff (k := k) cB aB f] at hf0
    have hr0 := hf0 r
    rw [← aeval_cyclicChartEq (k := k) cB aB f r, hcomp, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem] at hr0
    exact hr0
  · rw [Ideal.span_le]
    rintro p ⟨g, hg, r, rfl⟩
    exact Ideal.subset_span ⟨g, Ideal.subset_span hg, r, rfl⟩

lemma length_two_chart_covering {K : Type*} [Field K] {d : ℕ}
    (J : Ideal (MvPolynomial (Fin (d + 1)) K))
    (hfin : Module.finrank K (MvPolynomial (Fin (d + 1)) K ⧸ J) = 2) :
    ∃ m : Fin (d + 1),
      LinearIndependent K (fun j : Fin 2 => Ideal.Quotient.mk J (MvPolynomial.X m ^ (j : ℕ))) ∧
      Submodule.span K
        (Set.range (fun j : Fin 2 => Ideal.Quotient.mk J (MvPolynomial.X m ^ (j : ℕ)))) = ⊤ := by
  set A := MvPolynomial (Fin (d + 1)) K ⧸ J
  change Module.finrank K A = 2 at hfin
  have hnt : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.finrank K A = 0 := Module.finrank_zero_of_subsingleton
    omega
  have h1ne : (1 : A) ≠ 0 := one_ne_zero
  have hex : ∃ m : Fin (d + 1),
      Ideal.Quotient.mk J (MvPolynomial.X m) ∉ Submodule.span K ({(1 : A)} : Set A) := by
    by_contra hall
    push Not at hall
    have hall_p : ∀ p : MvPolynomial (Fin (d + 1)) K,
        Ideal.Quotient.mk J p ∈ Submodule.span K ({(1 : A)} : Set A) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r =>
        have hC : Ideal.Quotient.mk J (MvPolynomial.C r) = r • (1 : A) := by
          simpa using mk_C_mul_eq_smul J r 1
        rw [hC]
        exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
      | add p q hp hq =>
        rw [map_add]
        exact Submodule.add_mem _ hp hq
      | mul_X p m hp =>
        rw [map_mul]
        rw [Submodule.mem_span_singleton] at hp
        obtain ⟨c₁, hc₁⟩ := hp
        have hm := hall m
        rw [Submodule.mem_span_singleton] at hm
        obtain ⟨c₂, hc₂⟩ := hm
        rw [← hc₁, ← hc₂, smul_mul_smul_comm, mul_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hle : (⊤ : Submodule K A) ≤ Submodule.span K ({(1 : A)} : Set A) := by
      intro x _
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact hall_p p
    have hcard : Module.finrank K A ≤ 1 := by
      calc Module.finrank K A = Module.finrank K (⊤ : Submodule K A) := (finrank_top K A).symm
        _ ≤ Module.finrank K (Submodule.span K ({(1 : A)} : Set A)) := Submodule.finrank_mono hle
        _ ≤ ({(1 : A)} : Finset A).card := by
          simpa using finrank_span_le_card ({(1 : A)} : Set A)
        _ = 1 := Finset.card_singleton _
    omega
  obtain ⟨m, hm⟩ := hex
  let v : Fin 2 → A := fun j => Ideal.Quotient.mk J (MvPolynomial.X m ^ (j : ℕ))
  have hv0 : v 0 = 1 := by simp [v]
  have hv1 : v 1 = Ideal.Quotient.mk J (MvPolynomial.X m) := by simp [v]
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two, hv0, hv1] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have : Ideal.Quotient.mk J (MvPolynomial.X m) = (-(g 1)⁻¹ * g 0) • (1 : A) := by
        have h' : g 1 • Ideal.Quotient.mk J (MvPolynomial.X m) = (-g 0) • (1 : A) := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
        have := congr_arg ((g 1)⁻¹ • ·) h'
        simpa [smul_smul, inv_mul_cancel₀ h1] using this
      exact hm (this ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero, smul_eq_zero] at hg
      exact hg.resolve_right h1ne
    intro j
    fin_cases j
    · exact hg0
    · exact hg1
  have hfd : FiniteDimensional K A :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K A)
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hfin]
  exact ⟨m, hli, hspan⟩

end Section1

-- ============================================================================
-- SECTION 2: Dual Numbers, Localization Cotangent Space, and Distinct Pairs
-- ============================================================================

section Section2

open DualNumber TrivSqZeroExt

lemma aeval_dualNumber {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (pt w : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i => (TrivSqZeroExt.inl (pt i) + TrivSqZeroExt.inr (w i) : DualNumber R)) p =
      TrivSqZeroExt.inl (MvPolynomial.eval pt p) + TrivSqZeroExt.inr (differentialAt pt p w) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C, differentialAt, MvPolynomial.pderiv_C,
      map_zero, zero_mul, Finset.sum_const_zero, LinearMap.coe_mk, AddHom.coe_mk, inr_zero,
      add_zero]
    rfl
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext
    · simp
    · simp [differentialAt, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, hp, MvPolynomial.aeval_X]
    ext
    · simp
    · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
        snd_inr, zero_add, map_mul, MvPolynomial.eval_X]
      simp only [differentialAt, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.pderiv_mul,
        map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X, Pi.single_apply]
      have hterm : ∀ i : σ,
          (MvPolynomial.eval pt (MvPolynomial.pderiv i p) * pt j +
            MvPolynomial.eval pt p *
              MvPolynomial.eval pt (if j = i then (1 : MvPolynomial σ R) else 0)) * w i =
          (MvPolynomial.eval pt (MvPolynomial.pderiv i p) * w i) * pt j +
            if j = i then MvPolynomial.eval pt p * w i else 0 := by
        intro i
        by_cases hij : j = i
        · subst hij; simp; ring
        · simp [hij]; ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_mul]
      simp [add_comm]

lemma zariskiTangentSpace_mem_iff {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (J : Ideal (MvPolynomial σ K)) (pt w : σ → K) :
    w ∈ zariskiTangentSpace J pt ↔ ∀ p ∈ J, differentialAt pt p w = 0 := by
  simp [zariskiTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker]

lemma zariskiTangentSpace_span {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (G : Set (MvPolynomial σ K)) (pt : σ → K)
    (hG : ∀ g ∈ G, MvPolynomial.eval pt g = 0) :
    zariskiTangentSpace (Ideal.span G) pt = ⨅ g ∈ G, LinearMap.ker (differentialAt pt g) := by
  ext w
  simp only [zariskiTangentSpace_mem_iff, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h g hg
    exact h g (Ideal.subset_span hg)
  · intro h p hp
    have hker : Ideal.span G ≤
        RingHom.ker (MvPolynomial.aeval
          (fun i => (TrivSqZeroExt.inl (pt i) + TrivSqZeroExt.inr (w i) : DualNumber K))).toRingHom := by
      rw [Ideal.span_le]
      intro g hg
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_dualNumber, hG g hg, h g hg]
      simp
    have hp0 := hker hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_dualNumber] at hp0
    have hsnd := congr_arg TrivSqZeroExt.snd hp0
    simpa using hsnd

/-- Helper: construct a `K`-algebra hom `L →ₐ[K] DualNumber K` from a linear functional on the
cotangent space of a local `K`-algebra `L` with residue evaluation `evL : L →ₐ[K] K`. -/
noncomputable def dualNumberHomOfCotangentDual {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    [IsLocalRing L] (evL : L →ₐ[K] K) (hker : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L)
    (lam : Module.Dual K (IsLocalRing.CotangentSpace L)) : L →ₐ[K] DualNumber K where
  toFun x :=
    have hx : x - algebraMap K L (evL x) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, evL.commutes]; exact sub_self _
    TrivSqZeroExt.inl (evL x) +
      TrivSqZeroExt.inr (lam ((IsLocalRing.maximalIdeal L).toCotangent ⟨x - algebraMap K L (evL x), hx⟩))
  map_one' := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_one]
      have h0 : (⟨(1 : L) - algebraMap K L (evL 1), by
        rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          map_sub, evL.commutes]; exact sub_self _⟩ : IsLocalRing.maximalIdeal L) = 0 := by
        apply Subtype.ext; simp
      rw [h0, map_zero, map_zero]
  map_mul' x y := by
    have hx : x - algebraMap K L (evL x) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, evL.commutes]; exact sub_self _
    have hy : y - algebraMap K L (evL y) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, evL.commutes]; exact sub_self _
    have hxy : x * y - algebraMap K L (evL (x * y)) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, evL.commutes]; exact sub_self _
    set mx : IsLocalRing.maximalIdeal L := ⟨x - algebraMap K L (evL x), hx⟩
    set my : IsLocalRing.maximalIdeal L := ⟨y - algebraMap K L (evL y), hy⟩
    set mxy : IsLocalRing.maximalIdeal L := ⟨x * y - algebraMap K L (evL (x * y)), hxy⟩
    have hdiff : (mxy : L) - (algebraMap K L (evL x) • (my : L) + algebraMap K L (evL y) • (mx : L)) ∈
        (IsLocalRing.maximalIdeal L) ^ 2 := by
      have heq : (mxy : L) - (algebraMap K L (evL x) • (my : L) + algebraMap K L (evL y) • (mx : L)) =
          (mx : L) * (my : L) := by
        simp only [mxy, mx, my, smul_eq_mul, map_mul]
        ring
      rw [heq, pow_two]
      exact Ideal.mul_mem_mul hx hy
    have hcot : (IsLocalRing.maximalIdeal L).toCotangent mxy =
        evL x • (IsLocalRing.maximalIdeal L).toCotangent my +
        evL y • (IsLocalRing.maximalIdeal L).toCotangent mx := by
      rw [← sub_eq_zero, ← algebraMap_smul L (evL x), ← algebraMap_smul L (evL y),
        ← map_smul, ← map_smul, ← map_add, ← map_sub, Ideal.toCotangent_eq_zero]
      exact hdiff
    ext
    · simp [map_mul]
    · simp only [DualNumber.snd_mul, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
        snd_inr, zero_add]
      change lam ((IsLocalRing.maximalIdeal L).toCotangent mxy) =
        evL x * lam ((IsLocalRing.maximalIdeal L).toCotangent my) +
        lam ((IsLocalRing.maximalIdeal L).toCotangent mx) * evL y
      rw [hcot, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  map_zero' := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_zero]
      have h0 : (⟨(0 : L) - algebraMap K L (evL 0), by
        rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          map_sub, evL.commutes]; exact sub_self _⟩ : IsLocalRing.maximalIdeal L) = 0 := by
        apply Subtype.ext; simp
      rw [h0, map_zero, map_zero]
  map_add' x y := by
    have hx : x - algebraMap K L (evL x) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, evL.commutes]; exact sub_self _
    have hy : y - algebraMap K L (evL y) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, evL.commutes]; exact sub_self _
    have hxy : x + y - algebraMap K L (evL (x + y)) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, evL.commutes]; exact sub_self _
    have heq : (⟨x + y - algebraMap K L (evL (x + y)), hxy⟩ : IsLocalRing.maximalIdeal L) =
        ⟨x - algebraMap K L (evL x), hx⟩ + ⟨y - algebraMap K L (evL y), hy⟩ := by
      apply Subtype.ext; simp [map_add]; ring
    ext
    · simp [map_add]
    · simp only [snd_add, snd_inl, snd_inr, zero_add]
      change lam ((IsLocalRing.maximalIdeal L).toCotangent
        ⟨x + y - algebraMap K L (evL (x + y)), hxy⟩) =
        lam ((IsLocalRing.maximalIdeal L).toCotangent ⟨x - algebraMap K L (evL x), hx⟩) +
        lam ((IsLocalRing.maximalIdeal L).toCotangent ⟨y - algebraMap K L (evL y), hy⟩)
      rw [heq, map_add, map_add]
  commutes' r := by
    ext
    · simp [Algebra.algebraMap_eq_smul_one]
    · simp only [snd_add, snd_inl, snd_inr, zero_add]
      have h0 : (⟨algebraMap K L r - algebraMap K L (evL (algebraMap K L r)), by
        rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          map_sub, evL.commutes]; simp⟩ : IsLocalRing.maximalIdeal L) = 0 := by
        apply Subtype.ext; simp
      rw [h0, map_zero, map_zero]
      change (0 : K) = (TrivSqZeroExt.inl r : DualNumber K).snd
      simp

lemma dualNumberHomOfCotangentDual_fst {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    [IsLocalRing L] (evL : L →ₐ[K] K) (hker : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L)
    (lam : Module.Dual K (IsLocalRing.CotangentSpace L)) (x : L) :
    (dualNumberHomOfCotangentDual evL hker lam x).fst = evL x := by
  change (TrivSqZeroExt.inl (evL x) + TrivSqZeroExt.inr _ : DualNumber K).fst = evL x
  simp

lemma dualNumberHomOfCotangentDual_snd {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    [IsLocalRing L] (evL : L →ₐ[K] K) (hker : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L)
    (lam : Module.Dual K (IsLocalRing.CotangentSpace L)) (x : L)
    (hx : x - algebraMap K L (evL x) ∈ IsLocalRing.maximalIdeal L) :
    (dualNumberHomOfCotangentDual evL hker lam x).snd =
      lam ((IsLocalRing.maximalIdeal L).toCotangent ⟨x - algebraMap K L (evL x), hx⟩) := by
  change (TrivSqZeroExt.inl (evL x) +
    TrivSqZeroExt.inr (lam ((IsLocalRing.maximalIdeal L).toCotangent ⟨x - algebraMap K L (evL x), _⟩)) : DualNumber K).snd = _
  simp

/-- Helper: extract a linear functional on `CotangentSpace L` from a dual-number hom `ψL : L →ₐ[K] DualNumber K`
lifting `evL`. -/
noncomputable def cotangentDualOfDualNumberHom {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    [IsLocalRing L] (evL : L →ₐ[K] K) (hker : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L)
    (ψL : L →ₐ[K] DualNumber K) (hfst : ∀ x : L, (ψL x).fst = evL x) :
    Module.Dual K (IsLocalRing.CotangentSpace L) := by
  let linMax : IsLocalRing.maximalIdeal L →ₗ[K] K :=
    { toFun := fun x => (ψL x.1).snd
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by
        change (ψL (r • x.1)).snd = r * (ψL x.1).snd
        rw [Algebra.smul_def, map_mul, ψL.commutes]
        change (TrivSqZeroExt.inl r * ψL x.1).snd = r * (ψL x.1).snd
        simp }
  have hker_sq : ∀ x : IsLocalRing.maximalIdeal L,
      (IsLocalRing.maximalIdeal L).toCotangent x = 0 → linMax x = 0 := by
    intro x hx
    rw [Ideal.toCotangent_eq_zero] at hx
    change (ψL x.1).snd = 0
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul, DualNumber.snd_mul, hfst a, hfst b]
      have ha0 : evL a = 0 := by rwa [← hker] at ha
      have hb0 : evL b = 0 := by rwa [← hker] at hb
      simp [ha0, hb0]
    · intro a b ha hb
      rw [map_add, snd_add, ha, hb, add_zero]
  let s := Function.surjInv (IsLocalRing.maximalIdeal L).toCotangent_surjective
  have hs : ∀ y, (IsLocalRing.maximalIdeal L).toCotangent (s y) = y :=
    Function.surjInv_eq (IsLocalRing.maximalIdeal L).toCotangent_surjective
  refine
    { toFun := fun y => linMax (s y)
      map_add' := fun y₁ y₂ => by
        have h0 : linMax (s (y₁ + y₂) - (s y₁ + s y₂)) = 0 := by
          apply hker_sq
          rw [map_sub, map_add, hs, hs, hs, sub_self]
        rw [map_sub, map_add, sub_eq_zero] at h0
        exact h0
      map_smul' := fun r y => by
        have h0 : linMax (s (r • y) - r • s y) = 0 := by
          apply hker_sq
          rw [map_sub, hs, ← algebraMap_smul L r (s y), map_smul, hs, algebraMap_smul, sub_self]
        rw [map_sub, map_smul, sub_eq_zero] at h0
        exact h0 }

lemma cotangentDualOfDualNumberHom_toCotangent {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    [IsLocalRing L] (evL : L →ₐ[K] K) (hker : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L)
    (ψL : L →ₐ[K] DualNumber K) (hfst : ∀ x : L, (ψL x).fst = evL x)
    (x : IsLocalRing.maximalIdeal L) :
    cotangentDualOfDualNumberHom evL hker ψL hfst ((IsLocalRing.maximalIdeal L).toCotangent x) =
      (ψL x.1).snd := by
  let s := Function.surjInv (IsLocalRing.maximalIdeal L).toCotangent_surjective
  have hs : (IsLocalRing.maximalIdeal L).toCotangent (s ((IsLocalRing.maximalIdeal L).toCotangent x)) =
      (IsLocalRing.maximalIdeal L).toCotangent x :=
    Function.surjInv_eq (IsLocalRing.maximalIdeal L).toCotangent_surjective _
  have hdiff : (s ((IsLocalRing.maximalIdeal L).toCotangent x) - x : IsLocalRing.maximalIdeal L).1 ∈
      (IsLocalRing.maximalIdeal L) ^ 2 := by
    rw [← Ideal.toCotangent_eq_zero, map_sub, hs, sub_self]
  change (ψL (s ((IsLocalRing.maximalIdeal L).toCotangent x)).1).snd = (ψL x.1).snd
  rw [← sub_eq_zero, ← snd_sub, ← map_sub]
  have hmem2 : (s ((IsLocalRing.maximalIdeal L).toCotangent x)).1 - x.1 ∈
      IsLocalRing.maximalIdeal L * IsLocalRing.maximalIdeal L := by
    simpa [pow_two] using hdiff
  have hmul : ∀ z ∈ IsLocalRing.maximalIdeal L * IsLocalRing.maximalIdeal L, (ψL z).snd = 0 := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [map_mul, DualNumber.snd_mul, hfst a, hfst b]
      have ha0 : evL a = 0 := by rwa [← hker] at ha
      have hb0 : evL b = 0 := by rwa [← hker] at hb
      simp [ha0, hb0]
    · intro a b ha hb
      rw [map_add, snd_add, ha, hb, add_zero]
  exact hmul _ hmem2

/-- Helper: lift a Zariski tangent vector `w ∈ zariskiTangentSpace J pt` to a `K`-algebra hom
`Localization.AtPrime mA →ₐ[K] DualNumber K`. -/
noncomputable def liftTangentToDualNumber {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (J : Ideal (MvPolynomial σ K)) (pt : σ → K) (hpt : ∀ p ∈ J, MvPolynomial.eval pt p = 0)
    (evA : (MvPolynomial σ K ⧸ J) →ₐ[K] K)
    (hevA : ∀ p : MvPolynomial σ K, evA (Ideal.Quotient.mk J p) = MvPolynomial.eval pt p)
    [hprime : (RingHom.ker evA.toRingHom).IsPrime]
    (w : zariskiTangentSpace J pt) :
    Localization.AtPrime (RingHom.ker evA.toRingHom) →ₐ[K] DualNumber K := by
  let ψP : MvPolynomial σ K →ₐ[K] DualNumber K :=
    MvPolynomial.aeval (fun i => (TrivSqZeroExt.inl (pt i) + TrivSqZeroExt.inr (w.1 i) : DualNumber K))
  have hψP : J ≤ RingHom.ker ψP.toRingHom := by
    intro p hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    change MvPolynomial.aeval _ p = 0
    rw [aeval_dualNumber, hpt p hp, (zariskiTangentSpace_mem_iff J pt w.1).mp w.2 p hp]
    simp
  let ψA : (MvPolynomial σ K ⧸ J) →ₐ[K] DualNumber K := Ideal.Quotient.liftₐ J ψP hψP
  have hψA_fst : ∀ a, (ψA a).fst = evA a := fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hevA p]
    change (ψP p).fst = MvPolynomial.eval pt p
    simp only [ψP, aeval_dualNumber, fst_add, fst_inl, fst_inr, add_zero]
  exact IsLocalization.liftAlgHom (M := (RingHom.ker evA.toRingHom).primeCompl)
    (S := Localization.AtPrime (RingHom.ker evA.toRingHom)) (f := ψA)
    (fun s => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by rw [hψA_fst]; exact isUnit_iff_ne_zero.mpr s.2))

lemma liftTangentToDualNumber_mk {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (J : Ideal (MvPolynomial σ K)) (pt : σ → K) (hpt : ∀ p ∈ J, MvPolynomial.eval pt p = 0)
    (evA : (MvPolynomial σ K ⧸ J) →ₐ[K] K)
    (hevA : ∀ p : MvPolynomial σ K, evA (Ideal.Quotient.mk J p) = MvPolynomial.eval pt p)
    [hprime : (RingHom.ker evA.toRingHom).IsPrime]
    (w : zariskiTangentSpace J pt) (p : MvPolynomial σ K) :
    liftTangentToDualNumber J pt hpt evA hevA w
      (algebraMap (MvPolynomial σ K ⧸ J) (Localization.AtPrime (RingHom.ker evA.toRingHom))
        (Ideal.Quotient.mk J p)) =
      TrivSqZeroExt.inl (MvPolynomial.eval pt p) + TrivSqZeroExt.inr (differentialAt pt p w.1) := by
  rw [← aeval_dualNumber pt w.1 p]
  dsimp only [liftTangentToDualNumber]
  exact IsLocalization.lift_eq _ (Ideal.Quotient.mk J p)

/-- Helper: extract a Zariski tangent vector from a linear functional on the cotangent space
of an abstract local `K`-algebra `L` equipped with `toL : (K[X] / J) →ₐ[K] L`. -/
noncomputable def fromDualCotangent {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    [IsLocalRing L] {σ : Type*} [Fintype σ]
    (J : Ideal (MvPolynomial σ K)) (pt : σ → K)
    (toL : (MvPolynomial σ K ⧸ J) →ₐ[K] L)
    (evL : L →ₐ[K] K)
    (hevL_mk : ∀ p : MvPolynomial σ K, evL (toL (Ideal.Quotient.mk J p)) = MvPolynomial.eval pt p)
    (hker_evL : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L)
    (lam : Module.Dual K (IsLocalRing.CotangentSpace L)) :
    zariskiTangentSpace J pt := by
  let φ := dualNumberHomOfCotangentDual evL hker_evL lam
  let w : σ → K := fun i => (φ (toL (Ideal.Quotient.mk J (MvPolynomial.X i)))).snd
  refine ⟨w, (zariskiTangentSpace_mem_iff J pt w).mpr ?_⟩
  have hcomp : φ.comp (toL.comp (Ideal.Quotient.mkₐ K J)) =
      MvPolynomial.aeval (fun i => (TrivSqZeroExt.inl (pt i) + TrivSqZeroExt.inr (w i) : DualNumber K)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    ext
    · simp only [fst_add, fst_inl, fst_inr, add_zero, φ, dualNumberHomOfCotangentDual_fst]
      rw [Ideal.Quotient.mkₐ_eq_mk, hevL_mk, MvPolynomial.eval_X]
    · simp only [snd_add, snd_inl, snd_inr, zero_add]
      rfl
  intro p hp
  have h0 := congr_arg (fun ψ => (ψ p).snd) hcomp
  have hmk : Ideal.Quotient.mk J p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  change (φ (toL (Ideal.Quotient.mk J p))).snd =
    (MvPolynomial.aeval (fun i => (TrivSqZeroExt.inl (pt i) + TrivSqZeroExt.inr (w i) : DualNumber K)) p).snd at h0
  rw [hmk, map_zero, map_zero, snd_zero, aeval_dualNumber, snd_add, snd_inl, snd_inr, zero_add] at h0
  exact h0.symm

lemma fromDualCotangent_apply {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    [IsLocalRing L] {σ : Type*} [Fintype σ]
    (J : Ideal (MvPolynomial σ K)) (pt : σ → K)
    (toL : (MvPolynomial σ K ⧸ J) →ₐ[K] L)
    (evL : L →ₐ[K] K)
    (hevL_mk : ∀ p : MvPolynomial σ K, evL (toL (Ideal.Quotient.mk J p)) = MvPolynomial.eval pt p)
    (hker_evL : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L)
    (lam : Module.Dual K (IsLocalRing.CotangentSpace L)) (i : σ) :
    (fromDualCotangent J pt toL evL hevL_mk hker_evL lam).1 i =
      (dualNumberHomOfCotangentDual evL hker_evL lam (toL (Ideal.Quotient.mk J (MvPolynomial.X i)))).snd := rfl

/-- Step 1 of local cotangent dimension: when `evL : L →ₐ[K] K` has kernel `maximalIdeal L`,
the `ResidueField L`-finrank of `CotangentSpace L` equals its `K`-finrank. -/
lemma finrank_cotangentSpace_residueField_eq {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    [IsLocalRing L] [IsNoetherianRing L]
    (evL : L →ₐ[K] K) (hker_evL : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L) :
    Module.finrank (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L) =
      Module.finrank K (IsLocalRing.CotangentSpace L) := by
  have hevL_surj : Function.Surjective evL := fun r =>
    ⟨algebraMap K L r, by rw [evL.commutes]; rfl⟩
  let resRingEquiv : IsLocalRing.ResidueField L ≃+* K :=
    ((Ideal.quotientEquivAlgOfEq K hker_evL.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hevL_surj)).toRingEquiv
  have hsmul_res : ∀ (r : IsLocalRing.ResidueField L) (x : IsLocalRing.CotangentSpace L),
      r • x = (resRingEquiv r) • x := by
    intro r x
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
    have hsub : y - algebraMap K L (evL y) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker_evL, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, evL.commutes]; exact sub_self _
    have hmk : IsLocalRing.residue L y = IsLocalRing.residue L (algebraMap K L (evL y)) :=
      Ideal.Quotient.eq.mpr hsub
    have hres : resRingEquiv (IsLocalRing.residue L y) = evL y := rfl
    rw [hres, hmk]
    change (IsLocalRing.residue L (algebraMap K L (evL y))) • x = (evL y) • x
    rw [← algebraMap_smul L (evL y) x]
    rfl
  have hfd_res : FiniteDimensional (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L) :=
    inferInstance
  have hfd_K : FiniteDimensional K (IsLocalRing.CotangentSpace L) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := IsLocalRing.ResidueField L)
      (M := IsLocalRing.CotangentSpace L)
    change Module.Finite K (IsLocalRing.CotangentSpace L)
    rw [Module.finite_def]
    refine ⟨s, eq_top_iff.mpr fun x _ => ?_⟩
    have hx : x ∈ Submodule.span (IsLocalRing.ResidueField L) (s : Set _) := by rw [hs]; trivial
    refine Submodule.span_induction (fun _ hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun r y _ hy => by rw [hsmul_res]; exact Submodule.smul_mem _ _ hy) hx
  let bK := Module.finBasis K (IsLocalRing.CotangentSpace L)
  have hli : LinearIndependent (IsLocalRing.ResidueField L) bK := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ i, (resRingEquiv (g i)) • bK i = 0 := by
      simpa [hsmul_res] using hg
    have h0 := Fintype.linearIndependent_iff.mp bK.linearIndependent (fun i => resRingEquiv (g i)) hg'
    intro i
    exact resRingEquiv.injective (by rw [h0 i, map_zero])
  have hsp : Submodule.span (IsLocalRing.ResidueField L) (Set.range bK) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range bK) := by rw [bK.span_eq]; trivial
    refine Submodule.span_induction (fun _ hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun c y _ hy => by
        have hc : c • y = (resRingEquiv.symm c) • y := by
          rw [hsmul_res, resRingEquiv.apply_symm_apply]
        rw [hc]
        exact Submodule.smul_mem _ _ hy) hx
  let bRes : Module.Basis (Fin (Module.finrank K (IsLocalRing.CotangentSpace L)))
      (IsLocalRing.ResidueField L) (IsLocalRing.CotangentSpace L) :=
    Module.Basis.mk hli (le_of_eq hsp.symm)
  rw [Module.finrank_eq_card_basis bRes, Fintype.card_fin]

/-- Step 2 of local cotangent dimension over an abstract local `K`-algebra `L`. -/
lemma finrank_cotangentSpace_eq_zariskiTangent_of_local {K L : Type*} [Field K] [CommRing L]
    [Algebra K L] [IsLocalRing L] {σ : Type*} [Fintype σ]
    (J : Ideal (MvPolynomial σ K)) (pt : σ → K)
    (toL : (MvPolynomial σ K ⧸ J) →ₐ[K] L)
    (htol_ext : ∀ φ ψ : L →ₐ[K] DualNumber K,
      (∀ p : MvPolynomial σ K, φ (toL (Ideal.Quotient.mk J p)) = ψ (toL (Ideal.Quotient.mk J p))) →
      φ = ψ)
    (evL : L →ₐ[K] K)
    (hevL_mk : ∀ p : MvPolynomial σ K, evL (toL (Ideal.Quotient.mk J p)) = MvPolynomial.eval pt p)
    (hker_evL : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L)
    (liftTan : zariskiTangentSpace J pt → (L →ₐ[K] DualNumber K))
    (hliftTan_fst : ∀ (w : zariskiTangentSpace J pt) (x : L), (liftTan w x).fst = evL x)
    (hliftTan_mk : ∀ (w : zariskiTangentSpace J pt) (p : MvPolynomial σ K),
      liftTan w (toL (Ideal.Quotient.mk J p)) =
        TrivSqZeroExt.inl (MvPolynomial.eval pt p) + TrivSqZeroExt.inr (differentialAt pt p w.1)) :
    Module.finrank K (IsLocalRing.CotangentSpace L) = Module.finrank K (zariskiTangentSpace J pt) := by
  let toDualFun : zariskiTangentSpace J pt → Module.Dual K (IsLocalRing.CotangentSpace L) := fun w =>
    cotangentDualOfDualNumberHom evL hker_evL (liftTan w) (hliftTan_fst w)
  let fromDualFun : Module.Dual K (IsLocalRing.CotangentSpace L) → zariskiTangentSpace J pt :=
    fromDualCotangent J pt toL evL hevL_mk hker_evL
  have hleft : Function.LeftInverse fromDualFun toDualFun := by
    intro w
    apply Subtype.ext; ext i
    dsimp only [fromDualFun]
    rw [fromDualCotangent_apply]
    let xi : L := toL (Ideal.Quotient.mk J (MvPolynomial.X i))
    have hxi : evL xi = pt i := by
      dsimp only [xi]; rw [hevL_mk, MvPolynomial.eval_X]
    have hsub : xi - algebraMap K L (evL xi) =
        toL (Ideal.Quotient.mk J (MvPolynomial.X i - MvPolynomial.C (pt i))) := by
      dsimp only [xi]; rw [hxi, map_sub, map_sub, ← toL.commutes]; rfl
    have hmem_xi : xi - algebraMap K L (evL xi) ∈ IsLocalRing.maximalIdeal L := by
      rw [← hker_evL, RingHom.mem_ker]
      change evL (xi - algebraMap K L (evL xi)) = 0
      rw [map_sub, evL.commutes]; exact sub_self _
    have hsnd := dualNumberHomOfCotangentDual_snd evL hker_evL (toDualFun w) xi hmem_xi
    change (dualNumberHomOfCotangentDual evL hker_evL (toDualFun w) xi).snd = w.1 i
    rw [hsnd]
    dsimp only [toDualFun]
    rw [cotangentDualOfDualNumberHom_toCotangent]
    simp only [hsub, hliftTan_mk, snd_add, snd_inl, snd_inr, zero_add]
    classical
    simp [differentialAt, MvPolynomial.pderiv_X, Pi.single_apply]
  have hright : Function.RightInverse fromDualFun toDualFun := by
    intro lam
    ext y
    obtain ⟨x, rfl⟩ := (IsLocalRing.maximalIdeal L).toCotangent_surjective y
    set w := fromDualFun lam
    have hhom : liftTan w = dualNumberHomOfCotangentDual evL hker_evL lam := by
      apply htol_ext
      intro p
      have hhomP : (liftTan w).comp (toL.comp (Ideal.Quotient.mkₐ K J)) =
          (dualNumberHomOfCotangentDual evL hker_evL lam).comp (toL.comp (Ideal.Quotient.mkₐ K J)) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hliftTan_mk]
        ext
        · simp only [fst_add, fst_inl, fst_inr, add_zero, MvPolynomial.eval_X,
            dualNumberHomOfCotangentDual_fst, hevL_mk]
        · simp only [snd_add, snd_inl, snd_inr, zero_add]
          classical
          have hdiff : differentialAt pt (MvPolynomial.X i) w.1 = w.1 i := by
            simp [differentialAt, MvPolynomial.pderiv_X, Pi.single_apply]
          rw [hdiff]
          exact fromDualCotangent_apply J pt toL evL hevL_mk hker_evL lam i
      exact AlgHom.congr_fun hhomP p
    dsimp only [toDualFun]
    rw [cotangentDualOfDualNumberHom_toCotangent, hhom]
    have hker_mem : ∀ z : L, evL z = 0 → z ∈ IsLocalRing.maximalIdeal L := fun z hz => by
      rw [← hker_evL]; exact hz
    have hxmem : x.1 - algebraMap K L (evL x.1) ∈ IsLocalRing.maximalIdeal L :=
      hker_mem _ (by rw [map_sub, evL.commutes]; exact sub_self _)
    rw [dualNumberHomOfCotangentDual_snd evL hker_evL lam x.1 hxmem]
    have hx0 : evL x.1 = 0 := by
      have hx : x.1 ∈ RingHom.ker evL.toRingHom := hker_evL.symm ▸ x.2
      exact hx
    congr 2; apply Subtype.ext; simp [hx0]
  have hmem_X : ∀ i : σ,
      toL (Ideal.Quotient.mk J (MvPolynomial.X i)) -
        algebraMap K L (evL (toL (Ideal.Quotient.mk J (MvPolynomial.X i)))) ∈
      IsLocalRing.maximalIdeal L := fun i => by
    rw [← hker_evL, RingHom.mem_ker]
    change evL (toL (Ideal.Quotient.mk J (MvPolynomial.X i)) -
      algebraMap K L (evL (toL (Ideal.Quotient.mk J (MvPolynomial.X i))))) = 0
    rw [map_sub, evL.commutes]; exact sub_self _
  let equivDual : Module.Dual K (IsLocalRing.CotangentSpace L) ≃ₗ[K] zariskiTangentSpace J pt :=
    { toFun := fromDualFun
      invFun := toDualFun
      left_inv := hright
      right_inv := hleft
      map_add' := fun lam₁ lam₂ => by
        apply Subtype.ext; ext i
        change (fromDualFun (lam₁ + lam₂)).1 i = (fromDualFun lam₁).1 i + (fromDualFun lam₂).1 i
        dsimp only [fromDualFun]
        rw [fromDualCotangent_apply, fromDualCotangent_apply, fromDualCotangent_apply,
          dualNumberHomOfCotangentDual_snd evL hker_evL (lam₁ + lam₂) _ (hmem_X i),
          dualNumberHomOfCotangentDual_snd evL hker_evL lam₁ _ (hmem_X i),
          dualNumberHomOfCotangentDual_snd evL hker_evL lam₂ _ (hmem_X i)]
        rfl
      map_smul' := fun c lam => by
        apply Subtype.ext; ext i
        change (fromDualFun (c • lam)).1 i = c * (fromDualFun lam).1 i
        dsimp only [fromDualFun]
        rw [fromDualCotangent_apply, fromDualCotangent_apply,
          dualNumberHomOfCotangentDual_snd evL hker_evL (c • lam) _ (hmem_X i),
          dualNumberHomOfCotangentDual_snd evL hker_evL lam _ (hmem_X i)]
        rfl }
  rw [← LinearEquiv.finrank_eq equivDual, Subspace.dual_finrank_eq]

/-- Helper: local-ring cotangent dimension formula with `evA` and `hmA` as parameters. -/
lemma finrank_cotangentSpace_eq_zariskiTangent_aux {K : Type*} [Field K]
    {σ : Type*} [Fintype σ] (J : Ideal (MvPolynomial σ K)) (pt : σ → K)
    (hpt : ∀ p ∈ J, MvPolynomial.eval pt p = 0)
    (evA : (MvPolynomial σ K ⧸ J) →ₐ[K] K)
    (hevA_mk : ∀ p : MvPolynomial σ K, evA (Ideal.Quotient.mk J p) = MvPolynomial.eval pt p)
    [hmA : (RingHom.ker evA.toRingHom).IsPrime] :
    Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime (RingHom.ker evA.toRingHom)))
      (IsLocalRing.CotangentSpace (Localization.AtPrime (RingHom.ker evA.toRingHom))) =
      Module.finrank K (zariskiTangentSpace J pt) := by
  let A := MvPolynomial σ K ⧸ J
  let mA : Ideal A := RingHom.ker evA.toRingHom
  let L := Localization.AtPrime mA
  have hevA_units : ∀ s : mA.primeCompl, IsUnit (evA s.1) := fun s => isUnit_iff_ne_zero.mpr s.2
  let evL : L →ₐ[K] K := IsLocalization.liftAlgHom (M := mA.primeCompl) (S := L)
    (f := evA) hevA_units
  have hevL_comp : ∀ a : A, evL (algebraMap A L a) = evA a := fun a =>
    IsLocalization.lift_eq hevA_units a
  have hevL_surj : Function.Surjective evL := fun r =>
    ⟨algebraMap K L r, by rw [evL.commutes]; rfl⟩
  have hker_evL : RingHom.ker evL.toRingHom = IsLocalRing.maximalIdeal L :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective evL.toRingHom hevL_surj)
  have hNoethA : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing J
  have hNoethL : IsNoetherianRing L := IsLocalization.isNoetherianRing mA.primeCompl L hNoethA
  rw [finrank_cotangentSpace_residueField_eq evL hker_evL]
  let toL : A →ₐ[K] L := IsScalarTower.toAlgHom K A L
  have htol_ext : ∀ φ ψ : L →ₐ[K] DualNumber K,
      (∀ p : MvPolynomial σ K, φ (toL (Ideal.Quotient.mk J p)) = ψ (toL (Ideal.Quotient.mk J p))) →
      φ = ψ := by
    intro φ ψ h
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext mA.primeCompl
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro p
    exact h p
  have hevL_mk : ∀ p : MvPolynomial σ K, evL (toL (Ideal.Quotient.mk J p)) = MvPolynomial.eval pt p :=
    fun p => by change evL (algebraMap A L (Ideal.Quotient.mk J p)) = _; rw [hevL_comp, hevA_mk]
  have hliftTan_fst : ∀ (w : zariskiTangentSpace J pt) (x : L),
      (liftTangentToDualNumber J pt hpt evA hevA_mk w x).fst = evL x := by
    intro w
    have hhom : (TrivSqZeroExt.fstHom K K K).toRingHom.comp
        (liftTangentToDualNumber J pt hpt evA hevA_mk w).toRingHom = evL.toRingHom := by
      apply IsLocalization.ringHom_ext mA.primeCompl
      apply RingHom.ext
      intro a
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      change (liftTangentToDualNumber J pt hpt evA hevA_mk w (algebraMap A L (Ideal.Quotient.mk J p))).fst =
        evL (algebraMap A L (Ideal.Quotient.mk J p))
      rw [liftTangentToDualNumber_mk, hevL_comp, hevA_mk]
      simp
    intro x
    exact RingHom.congr_fun hhom x
  exact finrank_cotangentSpace_eq_zariskiTangent_of_local J pt toL htol_ext evL hevL_mk hker_evL
    (liftTangentToDualNumber J pt hpt evA hevA_mk) hliftTan_fst
    (fun w p => liftTangentToDualNumber_mk J pt hpt evA hevA_mk w p)

/-- Universal local-ring cotangent dimension formula: for any ideal `J ⊆ ker (eval pt)`
in `K[X_i]`, the dimension of the Zariski cotangent space `m / m^2` of the actual localization
`Localization.AtPrime (ker ev_pt)` equals `finrank K (zariskiTangentSpace J pt)`. -/
lemma finrank_cotangentSpace_localization_eq_zariskiTangent {K : Type*} [Field K]
    {σ : Type*} [Fintype σ] (J : Ideal (MvPolynomial σ K)) (pt : σ → K)
    (hpt : ∀ p ∈ J, MvPolynomial.eval pt p = 0) :
    let evA : (MvPolynomial σ K ⧸ J) →ₐ[K] K :=
      Ideal.Quotient.liftₐ J (MvPolynomial.aeval pt)
        (fun p hp => by simpa [MvPolynomial.aeval_eq_eval] using hpt p hp)
    haveI : (RingHom.ker evA.toRingHom).IsPrime := RingHom.ker_isPrime evA.toRingHom
    Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime (RingHom.ker evA.toRingHom)))
      (IsLocalRing.CotangentSpace (Localization.AtPrime (RingHom.ker evA.toRingHom))) =
      Module.finrank K (zariskiTangentSpace J pt) := by
  intro evA
  exact finrank_cotangentSpace_eq_zariskiTangent_aux J pt hpt evA (fun p => by simp [evA])
    (hmA := RingHom.ker_isPrime evA.toRingHom)

lemma cotangentDim_eq_finrank_zariskiTangent {K : Type*} [Field K] {d n : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K)) (pt : CyclicVar d n → K)
    (hpt : IsChartPoint I pt) :
    cotangentDim I pt hpt = Module.finrank K (zariskiTangentSpace (cyclicChartIdeal n I) pt) :=
  finrank_cotangentSpace_localization_eq_zariskiTangent (cyclicChartIdeal n I) pt hpt

-- Distinct pair decomposition
lemma cyclicRem_deg2_eq {R : Type*} [CommRing R] (c : Fin 2 → R) (p : Polynomial R) :
    p %ₘ monicPoly c =
      Polynomial.C ((p %ₘ monicPoly c).coeff 0) +
      Polynomial.C ((p %ₘ monicPoly c).coeff 1) * Polynomial.X := by
  nontriviality R
  ext m
  have hdeg : (p %ₘ monicPoly c).degree < ((2 : ℕ) : WithBot ℕ) := by
    rw [← monicPoly_degree c]
    exact Polynomial.degree_modByMonic_lt p (monicPoly_monic c)
  match m with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, zero_add]
    have h0 : (p %ₘ monicPoly c).coeff (m + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg
        (WithBot.coe_le_coe.mpr (Nat.le_add_left 2 m)))
    simp [h0]

lemma distinctPairPt_isChartPoint {K : Type*} [Field K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K)) (p q : Fin (d + 1) → K)
    (hp : ∀ f ∈ I, MvPolynomial.eval p f = 0)
    (hq : ∀ f ∈ I, MvPolynomial.eval q f = 0)
    (hne : p 0 ≠ q 0) :
    IsChartPoint I (distinctPairPt p q) := by
  set pt := distinctPairPt p q
  set c : Fin 2 → K := fun j => pt (Sum.inl j)
  set a : Fin d → Fin 2 → K := fun i j => pt (Sum.inr (i, j))
  have hsub : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr hne
  have hP_p : (monicPoly c).eval (p 0) = 0 := by
    simp [monicPoly, Fin.sum_univ_two, c, pt, distinctPairPt]
    ring
  have hP_q : (monicPoly c).eval (q 0) = 0 := by
    simp [monicPoly, Fin.sum_univ_two, c, pt, distinctPairPt]
    ring
  have hev_p : ∀ f : MvPolynomial (Fin (d + 1)) K,
      (cyclicLift (k := K) a f).eval (p 0) = MvPolynomial.eval p f := by
    intro f
    have hhom : (Polynomial.aeval (p 0)).comp (cyclicLift (k := K) a) = MvPolynomial.aeval p := by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [cyclicLift]
      · simp [cyclicLift, Fin.sum_univ_two, a, pt, distinctPairPt]
        field_simp [hsub]
        ring
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, MvPolynomial.aeval_eq_eval] using
      AlgHom.congr_fun hhom f
  have hev_q : ∀ f : MvPolynomial (Fin (d + 1)) K,
      (cyclicLift (k := K) a f).eval (q 0) = MvPolynomial.eval q f := by
    intro f
    have hhom : (Polynomial.aeval (q 0)).comp (cyclicLift (k := K) a) = MvPolynomial.aeval q := by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [cyclicLift]
      · simp [cyclicLift, Fin.sum_univ_two, a, pt, distinctPairPt]
        field_simp [hsub]
        ring
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, MvPolynomial.aeval_eq_eval] using
      AlgHom.congr_fun hhom f
  have hker : cyclicChartIdeal 2 I ≤ RingHom.ker (MvPolynomial.aeval pt).toRingHom := by
    rw [cyclicChartIdeal, Ideal.span_le]
    rintro g ⟨f, hf, r, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    have hpt_eq : pt = Sum.elim c (Function.uncurry a) := by
      ext (j | ⟨i, j⟩) <;> rfl
    rw [hpt_eq, aeval_cyclicChartEq (k := K) c a f r]
    set rem := cyclicRem (k := K) c a f
    have hdiv := Polynomial.modByMonic_add_div (cyclicLift (k := K) a f) (monicPoly c)
    have hrp : rem.eval (p 0) = 0 := by
      have h1 := congr_arg (fun u => u.eval (p 0)) hdiv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hP_p, zero_mul, add_zero,
        hev_p f, hp f hf] at h1
      exact h1
    have hrq : rem.eval (q 0) = 0 := by
      have h1 := congr_arg (fun u => u.eval (q 0)) hdiv
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hP_q, zero_mul, add_zero,
        hev_q f, hq f hf] at h1
      exact h1
    have hrem_eq := cyclicRem_deg2_eq c (cyclicLift (k := K) a f)
    change rem = Polynomial.C (rem.coeff 0) + Polynomial.C (rem.coeff 1) * Polynomial.X at hrem_eq
    rw [hrem_eq] at hrp hrq
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hrp hrq
    have h1 : rem.coeff 1 = 0 := by
      have hdiff : rem.coeff 1 * (p 0 - q 0) = 0 := by linear_combination hrp - hrq
      exact (mul_eq_zero.mp hdiff).resolve_right hsub
    have h0 : rem.coeff 0 = 0 := by rw [h1, zero_mul, add_zero] at hrp; exact hrp
    fin_cases r
    · exact h0
    · exact h1
  intro g hg
  have := hker hg
  simpa [MvPolynomial.aeval_eq_eval] using this

/-- Ambient tangent-space isomorphism at a distinct pair `{p, q}` with `p 0 ≠ q 0`. -/
noncomputable def distinctPairTangentEquiv {K : Type*} [Field K] {d : ℕ}
    (p q : Fin (d + 1) → K) (hne : p 0 ≠ q 0) :
    (CyclicVar d 2 → K) ≃ₗ[K] (Fin (d + 1) → K) × (Fin (d + 1) → K) :=
  let hsub : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr hne
  let dp0 : (CyclicVar d 2 → K) → K := fun w =>
    -(p 0 * w (Sum.inl 1) + w (Sum.inl 0)) / (p 0 - q 0)
  let dq0 : (CyclicVar d 2 → K) → K := fun w =>
    (q 0 * w (Sum.inl 1) + w (Sum.inl 0)) / (p 0 - q 0)
  let a1 : Fin d → K := fun i => (p i.succ - q i.succ) / (p 0 - q 0)
  { toFun := fun w =>
      (Fin.cons (dp0 w) (fun i => a1 i * dp0 w + p 0 * w (Sum.inr (i, 1)) + w (Sum.inr (i, 0))),
       Fin.cons (dq0 w) (fun i => a1 i * dq0 w + q 0 * w (Sum.inr (i, 1)) + w (Sum.inr (i, 0))))
    invFun := fun ⟨δp, δq⟩ x => match x with
      | Sum.inl ⟨0, _⟩ => p 0 * δq 0 + q 0 * δp 0
      | Sum.inl ⟨1, _⟩ => -(δp 0 + δq 0)
      | Sum.inr (i, ⟨0, _⟩) =>
          (p 0 * (δq i.succ - a1 i * δq 0) - q 0 * (δp i.succ - a1 i * δp 0)) / (p 0 - q 0)
      | Sum.inr (i, ⟨1, _⟩) =>
          ((δp i.succ - a1 i * δp 0) - (δq i.succ - a1 i * δq 0)) / (p 0 - q 0)
    map_add' := fun w₁ w₂ => by
      ext j <;> refine Fin.cases ?_ (fun i => ?_) j <;> simp [dp0, dq0] <;> ring
    map_smul' := fun r w => by
      ext j <;> refine Fin.cases ?_ (fun i => ?_) j <;> simp [dp0, dq0] <;> ring
    left_inv := fun w => by
      ext x
      rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩)
      · match j with
        | 0 => simp [dp0, dq0]; field_simp [hsub]; ring
        | 1 => simp [dp0, dq0]; field_simp [hsub]; ring
      · match j with
        | 0 => simp; field_simp [hsub]; ring
        | 1 => simp; field_simp [hsub]; ring
    right_inv := fun ⟨δp, δq⟩ => by
      ext j <;> refine Fin.cases ?_ (fun i => ?_) j
      · simp [dp0]; field_simp [hsub]; ring
      · simp [dp0]; field_simp [hsub]; ring
      · simp [dq0]; field_simp [hsub]; ring
      · simp [dq0]; field_simp [hsub]; ring }

lemma distinctPair_cotangentDim {K : Type*} [Field K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K)) (p q : Fin (d + 1) → K)
    (hp : ∀ f ∈ I, MvPolynomial.eval p f = 0)
    (hq : ∀ f ∈ I, MvPolynomial.eval q f = 0)
    (hne : p 0 ≠ q 0) :
    ∃ hpt : IsChartPoint I (distinctPairPt p q),
      cotangentDim I (distinctPairPt p q) hpt =
        Module.finrank K (zariskiTangentSpace I p) +
        Module.finrank K (zariskiTangentSpace I q) := by
  have hpt := distinctPairPt_isChartPoint I p q hp hq hne
  refine ⟨hpt, ?_⟩
  rw [cotangentDim_eq_finrank_zariskiTangent]
  set pt := distinctPairPt p q
  have hsub : p 0 - q 0 ≠ 0 := sub_ne_zero.mpr hne
  let Φ := distinctPairTangentEquiv p q hne
  have hmem : ∀ w : CyclicVar d 2 → K,
      w ∈ zariskiTangentSpace (cyclicChartIdeal 2 I) pt ↔
        Φ w ∈ (zariskiTangentSpace I p).prod (zariskiTangentSpace I q) := by
    intro w
    rw [cyclicChartIdeal, zariskiTangentSpace_span _ pt (by
      rintro g ⟨f, hf, r, rfl⟩
      exact hpt _ (Ideal.subset_span ⟨f, hf, r, rfl⟩))]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_prod,
      zariskiTangentSpace_mem_iff]
    let cε : Fin 2 → DualNumber K := fun j =>
      TrivSqZeroExt.inl (pt (Sum.inl j)) + TrivSqZeroExt.inr (w (Sum.inl j))
    let aε : Fin d → Fin 2 → DualNumber K := fun i j =>
      TrivSqZeroExt.inl (pt (Sum.inr (i, j))) + TrivSqZeroExt.inr (w (Sum.inr (i, j)))
    let dp0w : K := -(p 0 * w (Sum.inl 1) + w (Sum.inl 0)) / (p 0 - q 0)
    let dq0w : K := (q 0 * w (Sum.inl 1) + w (Sum.inl 0)) / (p 0 - q 0)
    let p0ε : DualNumber K := TrivSqZeroExt.inl (p 0) + TrivSqZeroExt.inr dp0w
    let q0ε : DualNumber K := TrivSqZeroExt.inl (q 0) + TrivSqZeroExt.inr dq0w
    have hΦ1_0 : (Φ w).1 0 = dp0w := rfl
    have hΦ2_0 : (Φ w).2 0 = dq0w := rfl
    have hΦ1_s : ∀ i : Fin d, (Φ w).1 i.succ =
        ((p i.succ - q i.succ) / (p 0 - q 0)) * dp0w + p 0 * w (Sum.inr (i, 1)) + w (Sum.inr (i, 0)) :=
      fun _ => rfl
    have hΦ2_s : ∀ i : Fin d, (Φ w).2 i.succ =
        ((p i.succ - q i.succ) / (p 0 - q 0)) * dq0w + q 0 * w (Sum.inr (i, 1)) + w (Sum.inr (i, 0)) :=
      fun _ => rfl
    have hPε_p : (monicPoly cε).eval p0ε = 0 := by
      have heval : (monicPoly cε).eval p0ε = p0ε * p0ε + cε 0 + cε 1 * p0ε := by
        simp [monicPoly, Fin.sum_univ_two, pow_two]; ring
      rw [heval]
      ext
      · simp [cε, p0ε, pt, distinctPairPt]; ring
      · simp only [snd_add, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, snd_inl, snd_inr,
          add_zero, zero_add, cε, p0ε, pt, distinctPairPt, dp0w, snd_zero]
        field_simp [hsub]; ring
    have hPε_q : (monicPoly cε).eval q0ε = 0 := by
      have heval : (monicPoly cε).eval q0ε = q0ε * q0ε + cε 0 + cε 1 * q0ε := by
        simp [monicPoly, Fin.sum_univ_two, pow_two]; ring
      rw [heval]
      ext
      · simp [cε, q0ε, pt, distinctPairPt]; ring
      · simp only [snd_add, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, snd_inl, snd_inr,
          add_zero, zero_add, cε, q0ε, pt, distinctPairPt, dq0w, snd_zero]
        field_simp [hsub]; ring
    have hl_p : ∀ f : MvPolynomial (Fin (d + 1)) K,
        (cyclicLift (k := K) aε f).eval p0ε =
          TrivSqZeroExt.inl (MvPolynomial.eval p f) +
          TrivSqZeroExt.inr (differentialAt p f (Φ w).1) := by
      intro f
      rw [← aeval_dualNumber p (Φ w).1 f]
      have hhom : ((Polynomial.aeval p0ε).restrictScalars K).comp (cyclicLift (k := K) aε) =
          MvPolynomial.aeval (fun j => (TrivSqZeroExt.inl (p j) + TrivSqZeroExt.inr ((Φ w).1 j) : DualNumber K)) := by
        apply MvPolynomial.algHom_ext
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [cyclicLift, p0ε, hΦ1_0]
        · have heq : ((Polynomial.aeval p0ε).restrictScalars K) (cyclicLift (k := K) aε (MvPolynomial.X i.succ)) =
              aε i 0 + aε i 1 * p0ε := by
            simp [cyclicLift, Fin.sum_univ_two]
          rw [AlgHom.comp_apply, heq, MvPolynomial.aeval_X, hΦ1_s i]
          ext
          · simp only [aε, p0ε, pt, distinctPairPt, fst_add, fst_mul, fst_inl, fst_inr, add_zero]
            field_simp [hsub]; ring
          · simp only [aε, p0ε, pt, distinctPairPt, snd_add, DualNumber.snd_mul,
              fst_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add]
            ring
      have hf := AlgHom.congr_fun hhom f
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hf
    have hl_q : ∀ f : MvPolynomial (Fin (d + 1)) K,
        (cyclicLift (k := K) aε f).eval q0ε =
          TrivSqZeroExt.inl (MvPolynomial.eval q f) +
          TrivSqZeroExt.inr (differentialAt q f (Φ w).2) := by
      intro f
      rw [← aeval_dualNumber q (Φ w).2 f]
      have hhom : ((Polynomial.aeval q0ε).restrictScalars K).comp (cyclicLift (k := K) aε) =
          MvPolynomial.aeval (fun j => (TrivSqZeroExt.inl (q j) + TrivSqZeroExt.inr ((Φ w).2 j) : DualNumber K)) := by
        apply MvPolynomial.algHom_ext
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [cyclicLift, q0ε, hΦ2_0]
        · have heq : ((Polynomial.aeval q0ε).restrictScalars K) (cyclicLift (k := K) aε (MvPolynomial.X i.succ)) =
              aε i 0 + aε i 1 * q0ε := by
            simp [cyclicLift, Fin.sum_univ_two]
          rw [AlgHom.comp_apply, heq, MvPolynomial.aeval_X, hΦ2_s i]
          ext
          · simp only [aε, q0ε, pt, distinctPairPt, fst_add, fst_mul, fst_inl, fst_inr, add_zero]
            field_simp [hsub]; ring
          · simp only [aε, q0ε, pt, distinctPairPt, snd_add, DualNumber.snd_mul,
              fst_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add]
            ring
      have hf := AlgHom.congr_fun hhom f
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hf
    have hrel : ∀ f ∈ I,
        differentialAt p f (Φ w).1 =
          differentialAt pt (cyclicChartEq 2 f 0) w +
          differentialAt pt (cyclicChartEq 2 f 1) w * p 0 ∧
        differentialAt q f (Φ w).2 =
          differentialAt pt (cyclicChartEq 2 f 0) w +
          differentialAt pt (cyclicChartEq 2 f 1) w * q 0 := by
      intro f hf
      set remε := cyclicRem (k := K) cε aε f
      have hcoeff : ∀ r : Fin 2, remε.coeff r =
          TrivSqZeroExt.inr (differentialAt pt (cyclicChartEq 2 f r) w) := by
        intro r
        have h1 := aeval_cyclicChartEq (k := K) cε aε f r
        have helim : Sum.elim cε (Function.uncurry aε) =
            fun x => (TrivSqZeroExt.inl (pt x) + TrivSqZeroExt.inr (w x) : DualNumber K) := by
          ext (j | ⟨i, j⟩) <;> rfl
        rw [helim, aeval_dualNumber, hpt _ (Ideal.subset_span ⟨f, hf, r, rfl⟩)] at h1
        simpa [remε] using h1.symm
      have hc0 : remε.coeff 0 = TrivSqZeroExt.inr (differentialAt pt (cyclicChartEq 2 f 0) w) :=
        hcoeff 0
      have hc1 : remε.coeff 1 = TrivSqZeroExt.inr (differentialAt pt (cyclicChartEq 2 f 1) w) :=
        hcoeff 1
      have hdiv := Polynomial.modByMonic_add_div (cyclicLift (k := K) aε f) (monicPoly cε)
      have hrem_eq := cyclicRem_deg2_eq cε (cyclicLift (k := K) aε f)
      change remε = Polynomial.C (remε.coeff 0) + Polynomial.C (remε.coeff 1) * Polynomial.X at hrem_eq
      constructor
      · have he := congr_arg (fun u => (u.eval p0ε).snd) hdiv
        rw [Polynomial.eval_add, Polynomial.eval_mul, hPε_p, zero_mul, add_zero, hl_p f] at he
        change (remε.eval p0ε).snd = _ at he
        rw [hrem_eq, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, hc0, hc1] at he
        simpa [p0ε, DualNumber.snd_mul] using he.symm
      · have he := congr_arg (fun u => (u.eval q0ε).snd) hdiv
        rw [Polynomial.eval_add, Polynomial.eval_mul, hPε_q, zero_mul, add_zero, hl_q f] at he
        change (remε.eval q0ε).snd = _ at he
        rw [hrem_eq, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, hc0, hc1] at he
        simpa [q0ε, DualNumber.snd_mul] using he.symm
    constructor
    · intro h
      refine ⟨fun f hf => ?_, fun f hf => ?_⟩
      · rw [(hrel f hf).1, h _ ⟨f, hf, 0, rfl⟩, h _ ⟨f, hf, 1, rfl⟩]; ring
      · rw [(hrel f hf).2, h _ ⟨f, hf, 0, rfl⟩, h _ ⟨f, hf, 1, rfl⟩]; ring
    · rintro ⟨h1, h2⟩ g ⟨f, hf, r, rfl⟩
      have he1 : differentialAt pt (cyclicChartEq 2 f 0) w +
          differentialAt pt (cyclicChartEq 2 f 1) w * p 0 = 0 := by
        rw [← (hrel f hf).1, h1 f hf]
      have he2 : differentialAt pt (cyclicChartEq 2 f 0) w +
          differentialAt pt (cyclicChartEq 2 f 1) w * q 0 = 0 := by
        rw [← (hrel f hf).2, h2 f hf]
      have hr1 : differentialAt pt (cyclicChartEq 2 f 1) w = 0 := by
        have hdiff : differentialAt pt (cyclicChartEq 2 f 1) w * (p 0 - q 0) = 0 := by
          linear_combination he1 - he2
        exact (mul_eq_zero.mp hdiff).resolve_right hsub
      have hr0 : differentialAt pt (cyclicChartEq 2 f 0) w = 0 := by
        rw [hr1, zero_mul, add_zero] at he1; exact he1
      fin_cases r
      · exact hr0
      · exact hr1
  have hmap : Submodule.map Φ.toLinearMap (zariskiTangentSpace (cyclicChartIdeal 2 I) pt) =
      (zariskiTangentSpace I p).prod (zariskiTangentSpace I q) := by
    ext x
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (hmem w).mp hw
    · intro hx
      refine ⟨Φ.symm x, (hmem (Φ.symm x)).mpr (by simpa using hx), Φ.apply_symm_apply x⟩
  have hfin_eq : Module.finrank K (zariskiTangentSpace (cyclicChartIdeal 2 I) pt) =
      Module.finrank K ((zariskiTangentSpace I p).prod (zariskiTangentSpace I q)) := by
    rw [← hmap]
    exact LinearEquiv.finrank_eq (Φ.submoduleMap (zariskiTangentSpace (cyclicChartIdeal 2 I) pt))
  let eProd : ↥((zariskiTangentSpace I p).prod (zariskiTangentSpace I q)) ≃ₗ[K]
      ↥(zariskiTangentSpace I p) × ↥(zariskiTangentSpace I q) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [hfin_eq, LinearEquiv.finrank_eq eProd, Module.finrank_prod]

end Section2

-- ============================================================================
-- SECTION 3: First-Order Expansion at Punctual Double Points & Two Rank Formulas
-- ============================================================================

section Section3

open DualNumber TrivSqZeroExt

lemma dual_pow_add_of_sq_zero {A : Type*} [CommRing A] {y e : A} (he : e * e = 0) (m : ℕ) :
    (y + e) ^ m = y ^ m + (m : A) * y ^ (m - 1) * e := by
  induction m with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ, ih]
      simp only [Nat.add_sub_cancel]
      have h1 : (y ^ (k + 1) + ((k + 1 : ℕ) : A) * y ^ k * e) * (y + e) =
          y ^ (k + 1) * y + (((k + 1 : ℕ) : A) * y ^ (k + 1) + y ^ (k + 1)) * e +
            ((k + 1 : ℕ) : A) * y ^ k * (e * e) := by ring
      rw [h1, he, mul_zero, add_zero, ← pow_succ]
      push_cast
      ring

lemma prod_add_of_mul_eq_zero {ι A : Type*} [DecidableEq ι] [CommRing A] (s : Finset ι)
    (y e : ι → A) (he : ∀ i j, e i * e j = 0) :
    ∏ i ∈ s, (y i + e i) =
      (∏ i ∈ s, y i) + ∑ i ∈ s, (∏ j ∈ s.erase i, y j) * e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : (y a + e a) * ((∏ i ∈ t, y i) + ∑ i ∈ t, (∏ j ∈ t.erase i, y j) * e i) =
        y a * (∏ i ∈ t, y i) + (∏ i ∈ t, y i) * e a +
        ∑ i ∈ t, (y a * ∏ j ∈ t.erase i, y j) * e i +
        ∑ i ∈ t, (∏ j ∈ t.erase i, y j) * (e a * e i) := by
      rw [add_mul, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hs1 : ∑ i ∈ t, y a * ((∏ j ∈ t.erase i, y j) * e i) =
          ∑ i ∈ t, (y a * ∏ j ∈ t.erase i, y j) * e i :=
        Finset.sum_congr rfl fun i _ => by ring
      have hs2 : ∑ i ∈ t, e a * ((∏ j ∈ t.erase i, y j) * e i) =
          ∑ i ∈ t, (∏ j ∈ t.erase i, y j) * (e a * e i) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hs1, hs2]
      ring
    rw [hmul]
    have hzero : ∑ i ∈ t, (∏ j ∈ t.erase i, y j) * (e a * e i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [he a i, mul_zero]
    rw [hzero, add_zero, Finset.erase_insert ha]
    have hsum : ∑ i ∈ t, (∏ j ∈ (insert a t).erase i, y j) * e i =
        ∑ i ∈ t, (y a * ∏ j ∈ t.erase i, y j) * e i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    rw [hsum]
    ring

lemma adjoinRoot_monicPoly_dual_powers {K : Type*} [Field K] (δv δu : K) :
    let Pε : Polynomial (DualNumber K) := monicPoly ![TrivSqZeroExt.inr δv, TrivSqZeroExt.inr δu]
    let t : AdjoinRoot Pε := AdjoinRoot.root Pε
    (t ^ 2 = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) -
        AdjoinRoot.of Pε (TrivSqZeroExt.inr δu) * t) ∧
    (∀ c : K, AdjoinRoot.of Pε (TrivSqZeroExt.inr c) * t ^ 2 = 0) ∧
    (∀ c : K, ∀ m : ℕ, 2 ≤ m → AdjoinRoot.of Pε (TrivSqZeroExt.inr c) * t ^ m = 0) ∧
    (t ^ 3 = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) * t) ∧
    (∀ m : ℕ, 4 ≤ m → t ^ m = 0) := by
  intro Pε t
  have hP0 : t ^ 2 + AdjoinRoot.of Pε (TrivSqZeroExt.inr δv) +
      AdjoinRoot.of Pε (TrivSqZeroExt.inr δu) * t = 0 := by
    have hP_eq : Pε = Polynomial.X ^ 2 + Polynomial.C (TrivSqZeroExt.inr δv) +
        Polynomial.C (TrivSqZeroExt.inr δu) * Polynomial.X := by
      simp [Pε, monicPoly, Fin.sum_univ_two, add_assoc]
    have hroot : Polynomial.eval₂ (AdjoinRoot.of Pε) t
        (Polynomial.X ^ 2 + Polynomial.C (TrivSqZeroExt.inr δv) +
          Polynomial.C (TrivSqZeroExt.inr δu) * Polynomial.X) = 0 := by
      rw [← hP_eq]; exact AdjoinRoot.eval₂_root Pε
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] using hroot
  have ht2 : t ^ 2 = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) -
      AdjoinRoot.of Pε (TrivSqZeroExt.inr δu) * t := by
    linear_combination hP0
  have hinr_mul : ∀ a b : K,
      AdjoinRoot.of Pε (TrivSqZeroExt.inr a) * AdjoinRoot.of Pε (TrivSqZeroExt.inr b) = 0 := by
    intro a b
    rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  have hct2 : ∀ c : K, AdjoinRoot.of Pε (TrivSqZeroExt.inr c) * t ^ 2 = 0 := by
    intro c
    rw [ht2, mul_sub, mul_neg, hinr_mul, neg_zero, ← mul_assoc, hinr_mul, zero_mul, sub_zero]
  have hctm : ∀ c : K, ∀ m : ℕ, 2 ≤ m → AdjoinRoot.of Pε (TrivSqZeroExt.inr c) * t ^ m = 0 := by
    intro c m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, ← mul_assoc, hct2, zero_mul]
  have ht3 : t ^ 3 = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) * t := by
    calc t ^ 3 = t ^ 2 * t := by ring
      _ = (-(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) -
            AdjoinRoot.of Pε (TrivSqZeroExt.inr δu) * t) * t := by rw [ht2]
      _ = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) * t -
            AdjoinRoot.of Pε (TrivSqZeroExt.inr δu) * t ^ 2 := by ring
      _ = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) * t := by rw [hct2, sub_zero]
  have htm : ∀ m : ℕ, 4 ≤ m → t ^ m = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have ht4 : t ^ 4 = 0 := by
      calc t ^ 4 = t ^ 3 * t := by ring
        _ = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv) * t ^ 2) := by rw [ht3]; ring
        _ = 0 := by rw [hct2, neg_zero]
    rw [pow_add, ht4, zero_mul]
  exact ⟨ht2, hct2, hctm, ht3, htm⟩

lemma eval_pderiv_zero_eq_homogeneousComponent_one {K : Type*} [CommRing K] {d : ℕ}
    (dir : Fin d → K) (f : MvPolynomial (Fin (d + 1)) K) :
    MvPolynomial.eval (Fin.cons (1 : K) dir) (MvPolynomial.homogeneousComponent 1 f) =
      MvPolynomial.eval 0 (MvPolynomial.pderiv 0 f) +
      ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ f) * dir i := by
  classical
  have h1 : MvPolynomial.homogeneousComponent 1 f =
      ∑ j : Fin (d + 1), MvPolynomial.C (MvPolynomial.eval 0 (MvPolynomial.pderiv j f)) *
        MvPolynomial.X j := by
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hs : s.degree = 1
    · rw [if_pos hs]
      have hex : ∃ j : Fin (d + 1), s = Finsupp.single j 1 := by
        rw [Finsupp.degree_apply] at hs
        have hne : s.support.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          simp [h] at hs
        obtain ⟨j, hj⟩ := hne
        have hsj_pos : 0 < s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hle : s j ≤ ∑ i ∈ s.support, s i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
        have hsj1 : s j = 1 := by omega
        refine ⟨j, ?_⟩
        ext i
        by_cases hij : i = j
        · subst hij; simp [hsj1]
        · rw [Finsupp.single_eq_of_ne hij]
          by_contra hi0
          have hi : i ∈ s.support := Finsupp.mem_support_iff.mpr hi0
          have hsi_pos : 0 < s i := Nat.pos_of_ne_zero hi0
          have hpair : s i + s j ≤ ∑ l ∈ s.support, s l := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (f := fun l => s l)
              (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
              (fun _ _ _ => Nat.zero_le _)
            simpa [Finset.sum_pair hij] using this
          omega
      obtain ⟨j, rfl⟩ := hex
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]
      · intro i _ hij
        have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h =>
          hij (by have := congr_fun (congr_arg DFunLike.coe h) i; simp [hij] at this)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    · rw [if_neg hs]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : Finsupp.single j 1 ≠ s := fun h => hs (by rw [← h]; simp [Finsupp.degree_single])
      simp [hne]
  rw [h1, map_sum, Fin.sum_univ_succ]
  simp [MvPolynomial.eval_X]

lemma adjoinRoot_mk_eq_iff_coeffs_deg2 {R : Type*} [CommRing R] (c : Fin 2 → R)
    (p : Polynomial R) (r₀ r₁ : R) :
    AdjoinRoot.mk (monicPoly c) p =
      AdjoinRoot.of (monicPoly c) r₀ + AdjoinRoot.of (monicPoly c) r₁ * AdjoinRoot.root (monicPoly c) ↔
      (p %ₘ monicPoly c).coeff 0 = r₀ ∧ (p %ₘ monicPoly c).coeff 1 = r₁ := by
  have hmod : AdjoinRoot.mk (monicPoly c) p =
      AdjoinRoot.of (monicPoly c) ((p %ₘ monicPoly c).coeff 0) +
      AdjoinRoot.of (monicPoly c) ((p %ₘ monicPoly c).coeff 1) * AdjoinRoot.root (monicPoly c) := by
    have hdiv := Polynomial.modByMonic_add_div p (monicPoly c)
    have hmk : AdjoinRoot.mk (monicPoly c) p = AdjoinRoot.mk (monicPoly c) (p %ₘ monicPoly c) := by
      conv_lhs => rw [← hdiv]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [hmk, cyclicRem_deg2_eq c p]
    simp [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [hmod]
  constructor
  · intro h
    nontriviality R
    have hdiff : AdjoinRoot.mk (monicPoly c)
        (Polynomial.C ((p %ₘ monicPoly c).coeff 0 - r₀) +
         Polynomial.C ((p %ₘ monicPoly c).coeff 1 - r₁) * Polynomial.X) = 0 := by
      simp only [map_add, map_mul, map_sub, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      linear_combination h
    rw [AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd (monicPoly_monic c)] at hdiff
    have hlt : (Polynomial.C ((p %ₘ monicPoly c).coeff 0 - r₀) +
        Polynomial.C ((p %ₘ monicPoly c).coeff 1 - r₁) * Polynomial.X).degree < (monicPoly c).degree := by
      rw [monicPoly_degree c]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨lt_of_le_of_lt Polynomial.degree_C_le (by decide), ?_⟩
      calc (Polynomial.C ((p %ₘ monicPoly c).coeff 1 - r₁) * Polynomial.X).degree
          ≤ (Polynomial.C ((p %ₘ monicPoly c).coeff 1 - r₁)).degree + Polynomial.X.degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := by gcongr; exact Polynomial.degree_C_le; rw [Polynomial.degree_X]
        _ < (2 : ℕ) := by decide
    rw [(Polynomial.modByMonic_eq_self_iff (monicPoly_monic c)).mpr hlt] at hdiff
    constructor
    · have h0 := congr_arg (fun q => q.coeff 0) hdiff
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_mul_X_zero,
        add_zero, Polynomial.coeff_zero] at h0
      exact sub_eq_zero.mp h0
    · have h1 := congr_arg (fun q => q.coeff 1) hdiff
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul_X,
        zero_add, Polynomial.coeff_zero] at h1
      exact sub_eq_zero.mp h1
  · rintro ⟨h0, h1⟩
    rw [h0, h1]

/-- Linearized evaluation of a monomial `MvPolynomial.monomial s r` on first-order punctual
dual-number coordinates `xε`. -/
lemma aeval_monomial_linearized {K : Type*} [Field K] {d : ℕ}
    (dir : Fin d → K) (w : CyclicVar d 2 → K) (s : Fin (d + 1) →₀ ℕ) (r : K) :
    let v : Fin (d + 1) → K := Fin.cons (1 : K) dir
    let δv := w (Sum.inl 0)
    let δu := w (Sum.inl 1)
    let δb : Fin d → K := fun i => w (Sum.inr (i, 0))
    let δa : Fin d → K := fun i => w (Sum.inr (i, 1))
    let Pε : Polynomial (DualNumber K) := monicPoly ![TrivSqZeroExt.inr δv, TrivSqZeroExt.inr δu]
    let t : AdjoinRoot Pε := AdjoinRoot.root Pε
    let xε : Fin (d + 1) → AdjoinRoot Pε :=
      Fin.cases t (fun i =>
        AdjoinRoot.of Pε (TrivSqZeroExt.inl (dir i) + TrivSqZeroExt.inr (δa i)) * t +
        AdjoinRoot.of Pε (TrivSqZeroExt.inr (δb i)))
    let m : ℕ := ∑ j : Fin (d + 1), s j
    MvPolynomial.aeval xε (MvPolynomial.monomial s r) =
      AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval v (MvPolynomial.monomial s r))) * t ^ m +
      ∑ i : Fin d, AdjoinRoot.of Pε (TrivSqZeroExt.inl
        (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
        t ^ (m - 1) * (AdjoinRoot.of Pε (TrivSqZeroExt.inr (δa i)) * t +
          AdjoinRoot.of Pε (TrivSqZeroExt.inr (δb i))) := by
  classical
  intro v δv δu δb δa Pε t xε m
  let y : Fin (d + 1) → AdjoinRoot Pε := fun j => AdjoinRoot.of Pε (TrivSqZeroExt.inl (v j)) * t
  let e : Fin (d + 1) → AdjoinRoot Pε := Fin.cases 0 (fun i =>
    AdjoinRoot.of Pε (TrivSqZeroExt.inr (δa i)) * t + AdjoinRoot.of Pε (TrivSqZeroExt.inr (δb i)))
  have hxε : ∀ j : Fin (d + 1), xε j = y j + e j := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [xε, y, e, v]
    · simp [xε, y, e, v, map_add, add_mul, add_assoc]
  have hee : ∀ i j : Fin (d + 1), e i * e j = 0 := by
    have hinr : ∀ a b : K,
        AdjoinRoot.of Pε (TrivSqZeroExt.inr a) * AdjoinRoot.of Pε (TrivSqZeroExt.inr b) = 0 := by
      intro a b; rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [e]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp [e]
      · simp only [e, Fin.cases_succ]
        have h1 : (AdjoinRoot.of Pε (inr (δa i')) * t + AdjoinRoot.of Pε (inr (δb i'))) *
            (AdjoinRoot.of Pε (inr (δa j')) * t + AdjoinRoot.of Pε (inr (δb j'))) =
            (AdjoinRoot.of Pε (inr (δa i')) * AdjoinRoot.of Pε (inr (δa j'))) * t ^ 2 +
            (AdjoinRoot.of Pε (inr (δa i')) * AdjoinRoot.of Pε (inr (δb j'))) * t +
            (AdjoinRoot.of Pε (inr (δb i')) * AdjoinRoot.of Pε (inr (δa j'))) * t +
            (AdjoinRoot.of Pε (inr (δb i')) * AdjoinRoot.of Pε (inr (δb j'))) := by ring
        rw [h1, hinr, hinr, hinr, hinr]
        ring
  have he_pow : ∀ j : Fin (d + 1), (y j + e j) ^ (s j) =
      y j ^ (s j) + ((s j : ℕ) : AdjoinRoot Pε) * y j ^ (s j - 1) * e j :=
    fun j => dual_pow_add_of_sq_zero (hee j j) (s j)
  have hee_scaled : ∀ i j : Fin (d + 1),
      (((s i : ℕ) : AdjoinRoot Pε) * y i ^ (s i - 1) * e i) *
      (((s j : ℕ) : AdjoinRoot Pε) * y j ^ (s j - 1) * e j) = 0 := by
    intro i j
    calc _ = ((s i : ℕ) : AdjoinRoot Pε) * y i ^ (s i - 1) *
          (((s j : ℕ) : AdjoinRoot Pε) * y j ^ (s j - 1)) * (e i * e j) := by ring
      _ = 0 := by rw [hee i j, mul_zero]
  have haeval_mon : MvPolynomial.aeval xε (MvPolynomial.monomial s r) =
      AdjoinRoot.of Pε (TrivSqZeroExt.inl r) *
      ((∏ j : Fin (d + 1), y j ^ (s j)) +
       ∑ j : Fin (d + 1), (∏ l ∈ Finset.univ.erase j, y l ^ (s l)) *
         (((s j : ℕ) : AdjoinRoot Pε) * y j ^ (s j - 1) * e j)) := by
    rw [MvPolynomial.aeval_monomial]
    have hprod : s.prod (fun j n => xε j ^ n) = ∏ j : Fin (d + 1), (y j + e j) ^ (s j) := by
      rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _) (fun j n => xε j ^ n) (fun _ _ => pow_zero _)]
      refine Finset.prod_congr rfl fun j _ => by rw [hxε]
    rw [hprod]
    have hprod2 : ∏ j : Fin (d + 1), (y j + e j) ^ (s j) =
        ∏ j : Fin (d + 1), (y j ^ (s j) + ((s j : ℕ) : AdjoinRoot Pε) * y j ^ (s j - 1) * e j) :=
      Finset.prod_congr rfl fun j _ => he_pow j
    rw [hprod2, prod_add_of_mul_eq_zero _ _ _ hee_scaled]
    rfl
  have hinl_pow : ∀ (a : K) (n : ℕ), (TrivSqZeroExt.inl a : DualNumber K) ^ n = TrivSqZeroExt.inl (a ^ n) :=
    fun a n => ((TrivSqZeroExt.inlHom K K).map_pow a n).symm
  have hinl_prod : ∀ (u : Finset (Fin (d + 1))) (g : Fin (d + 1) → K),
      ∏ i ∈ u, (TrivSqZeroExt.inl (g i) : DualNumber K) = TrivSqZeroExt.inl (∏ i ∈ u, g i) :=
    fun u g => (map_prod (TrivSqZeroExt.inlHom K K) g u).symm
  have hmain : AdjoinRoot.of Pε (TrivSqZeroExt.inl r) * (∏ j : Fin (d + 1), y j ^ (s j)) =
      AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval v (MvPolynomial.monomial s r))) * t ^ m := by
    have hy_prod : ∏ j : Fin (d + 1), y j ^ (s j) =
        AdjoinRoot.of Pε (TrivSqZeroExt.inl (∏ j : Fin (d + 1), v j ^ (s j))) * t ^ m := by
      have h1 : ∀ j : Fin (d + 1), y j ^ (s j) =
          AdjoinRoot.of Pε (TrivSqZeroExt.inl (v j ^ (s j))) * t ^ (s j) := by
        intro j; simp only [y, mul_pow, ← map_pow, hinl_pow]
      rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_mul_distrib,
        ← map_prod, hinl_prod Finset.univ (fun x => v x ^ s x), Finset.prod_pow_eq_pow_sum]
    rw [hy_prod, ← mul_assoc, ← map_mul, TrivSqZeroExt.inl_mul_inl, MvPolynomial.eval_monomial,
      Finsupp.prod_of_support_subset s (Finset.subset_univ _) (fun j n => v j ^ n) (fun _ _ => pow_zero _)]
  have hderiv_term : ∀ j : Fin (d + 1),
      AdjoinRoot.of Pε (TrivSqZeroExt.inl r) *
        ((∏ l ∈ Finset.univ.erase j, y l ^ (s l)) *
          (((s j : ℕ) : AdjoinRoot Pε) * y j ^ (s j - 1) * e j)) =
      AdjoinRoot.of Pε (TrivSqZeroExt.inl
        (MvPolynomial.eval v (MvPolynomial.pderiv j (MvPolynomial.monomial s r)))) *
        t ^ (m - 1) * e j := by
    intro j
    by_cases hsj : s j = 0
    · simp [hsj, MvPolynomial.pderiv_monomial]
    · have hsj_pos : 1 ≤ s j := Nat.one_le_iff_ne_zero.mpr hsj
      have hsub : s j - 1 + ∑ l ∈ Finset.univ.erase j, s l = m - 1 := by
        have hsum := Finset.add_sum_erase Finset.univ (fun l => s l) (Finset.mem_univ j)
        omega
      have hprod_y : (∏ l ∈ Finset.univ.erase j, y l ^ (s l)) * y j ^ (s j - 1) =
          AdjoinRoot.of Pε (TrivSqZeroExt.inl
            ((∏ l ∈ Finset.univ.erase j, v l ^ (s l)) * v j ^ (s j - 1))) * t ^ (m - 1) := by
        have h1 : ∀ l : Fin (d + 1), y l ^ (s l) =
            AdjoinRoot.of Pε (TrivSqZeroExt.inl (v l ^ (s l))) * t ^ (s l) := fun l => by
          simp only [y, mul_pow, ← map_pow, hinl_pow]
        rw [Finset.prod_congr rfl (fun l _ => h1 l), Finset.prod_mul_distrib,
          ← map_prod, hinl_prod (Finset.univ.erase j) (fun x => v x ^ s x), Finset.prod_pow_eq_pow_sum]
        have h2 : y j ^ (s j - 1) =
            AdjoinRoot.of Pε (TrivSqZeroExt.inl (v j ^ (s j - 1))) * t ^ (s j - 1) := by
          simp only [y, mul_pow, ← map_pow, hinl_pow]
        rw [h2]
        calc _ = (AdjoinRoot.of Pε (inl (∏ x ∈ Finset.univ.erase j, v x ^ s x)) *
              AdjoinRoot.of Pε (inl (v j ^ (s j - 1)))) *
              (t ^ (∑ x ∈ Finset.univ.erase j, s x) * t ^ (s j - 1)) := by ring
          _ = AdjoinRoot.of Pε (inl ((∏ x ∈ Finset.univ.erase j, v x ^ s x) * v j ^ (s j - 1))) *
              t ^ (m - 1) := by
            rw [← map_mul, TrivSqZeroExt.inl_mul_inl, ← pow_add,
              add_comm (∑ x ∈ Finset.univ.erase j, s x) (s j - 1), hsub]
      have hpderiv_eval : MvPolynomial.eval v (MvPolynomial.pderiv j (MvPolynomial.monomial s r)) =
          r * (s j : K) * ((∏ l ∈ Finset.univ.erase j, v l ^ (s l)) * v j ^ (s j - 1)) := by
        rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial]
        rw [Finsupp.prod_of_support_subset (s - Finsupp.single j 1) (Finset.subset_univ _)
          (fun l n => v l ^ n) (fun _ _ => pow_zero _)]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hrest : ∏ x ∈ Finset.univ.erase j, v x ^ ((s - Finsupp.single j 1 : Fin (d + 1) →₀ ℕ) x) =
            ∏ x ∈ Finset.univ.erase j, v x ^ s x := by
          refine Finset.prod_congr rfl fun l hl => ?_
          have hne : l ≠ j := Finset.ne_of_mem_erase hl
          simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne]
        rw [hrest]
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        ring
      have hnat : ((s j : ℕ) : AdjoinRoot Pε) = AdjoinRoot.of Pε (TrivSqZeroExt.inl (s j : K)) := by
        simp
      calc AdjoinRoot.of Pε (inl r) * ((∏ l ∈ Finset.univ.erase j, y l ^ s l) *
            (((s j : ℕ) : AdjoinRoot Pε) * y j ^ (s j - 1) * e j))
          = AdjoinRoot.of Pε (inl r) * ((s j : ℕ) : AdjoinRoot Pε) *
            ((∏ l ∈ Finset.univ.erase j, y l ^ s l) * y j ^ (s j - 1)) * e j := by ring
        _ = AdjoinRoot.of Pε (inl r) * AdjoinRoot.of Pε (inl (s j : K)) *
            (AdjoinRoot.of Pε (inl ((∏ l ∈ Finset.univ.erase j, v l ^ s l) * v j ^ (s j - 1))) *
              t ^ (m - 1)) * e j := by rw [hnat, hprod_y]
        _ = AdjoinRoot.of Pε (inl (r * (s j : K) *
              ((∏ l ∈ Finset.univ.erase j, v l ^ s l) * v j ^ (s j - 1)))) * t ^ (m - 1) * e j := by
            rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inl_mul_inl, inl_mul_inl]
            ring
        _ = _ := by rw [hpderiv_eval]
  rw [haeval_mon, mul_add, hmain, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => hderiv_term j), Fin.sum_univ_succ]
  simp only [e, Fin.cases_zero, mul_zero, zero_add, Fin.cases_succ]

/-- Monomial case of the first-order expansion at the origin punctual double point `(0, dir)`. -/
lemma punctual_zero_monomial_expansion {K : Type*} [Field K] {d : ℕ}
    (dir : Fin d → K) (w : CyclicVar d 2 → K) (s : Fin (d + 1) →₀ ℕ) (r : K) :
    let v : Fin (d + 1) → K := Fin.cons (1 : K) dir
    let δv := w (Sum.inl 0)
    let δu := w (Sum.inl 1)
    let δb : Fin d → K := fun i => w (Sum.inr (i, 0))
    let δa : Fin d → K := fun i => w (Sum.inr (i, 1))
    let Pε : Polynomial (DualNumber K) := monicPoly ![TrivSqZeroExt.inr δv, TrivSqZeroExt.inr δu]
    let t : AdjoinRoot Pε := AdjoinRoot.root Pε
    let xε : Fin (d + 1) → AdjoinRoot Pε :=
      Fin.cases t (fun i =>
        AdjoinRoot.of Pε (TrivSqZeroExt.inl (dir i) + TrivSqZeroExt.inr (δa i)) * t +
        AdjoinRoot.of Pε (TrivSqZeroExt.inr (δb i)))
    let g := MvPolynomial.monomial s r
    let g₁ := MvPolynomial.homogeneousComponent 1 g
    let g₂ := MvPolynomial.homogeneousComponent 2 g
    let g₃ := MvPolynomial.homogeneousComponent 3 g
    MvPolynomial.aeval xε g =
      AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval 0 g) +
        TrivSqZeroExt.inr (-(MvPolynomial.eval v g₂) * δv +
          ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ g) * δb i)) +
      AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval v g₁) +
        TrivSqZeroExt.inr (-(MvPolynomial.eval v g₂) * δu - MvPolynomial.eval v g₃ * δv +
          ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ g) * δa i +
          ∑ i : Fin d, MvPolynomial.eval v (MvPolynomial.pderiv i.succ g₂) * δb i)) * t := by
  classical
  intro v δv δu δb δa Pε t xε g g₁ g₂ g₃
  have hpow := adjoinRoot_monicPoly_dual_powers δv δu
  change (t ^ 2 = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) -
      AdjoinRoot.of Pε (TrivSqZeroExt.inr δu) * t) ∧
    (∀ c : K, AdjoinRoot.of Pε (TrivSqZeroExt.inr c) * t ^ 2 = 0) ∧
    (∀ c : K, ∀ m : ℕ, 2 ≤ m → AdjoinRoot.of Pε (TrivSqZeroExt.inr c) * t ^ m = 0) ∧
    (t ^ 3 = -(AdjoinRoot.of Pε (TrivSqZeroExt.inr δv)) * t) ∧
    (∀ m : ℕ, 4 ≤ m → t ^ m = 0) at hpow
  obtain ⟨ht2, hct2, hctm, ht3, htm⟩ := hpow
  dsimp only [g, g₁, g₂, g₃]
  set m : ℕ := ∑ j : Fin (d + 1), s j
  have hdeg_s : s.degree = m := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => Finsupp.notMem_support_iff.mp hx)
  have hinr_sum : ∀ (u : Finset (Fin d)) (h : Fin d → K),
      ∑ i ∈ u, (TrivSqZeroExt.inr (h i) : DualNumber K) = TrivSqZeroExt.inr (∑ i ∈ u, h i) :=
    fun u h => (map_sum (TrivSqZeroExt.inrHom K K) h u).symm
  rw [aeval_monomial_linearized dir w s r]
  change AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval v (MvPolynomial.monomial s r))) * t ^ m +
      ∑ i : Fin d, AdjoinRoot.of Pε (TrivSqZeroExt.inl
        (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
        t ^ (m - 1) * (AdjoinRoot.of Pε (TrivSqZeroExt.inr (δa i)) * t +
          AdjoinRoot.of Pε (TrivSqZeroExt.inr (δb i))) = _
  have hhom_eq : ∀ n : ℕ, MvPolynomial.homogeneousComponent n (MvPolynomial.monomial s r) =
      if m = n then MvPolynomial.monomial s r else 0 := by
    intro n
    rw [← hdeg_s]
    ext u
    rw [MvPolynomial.coeff_homogeneousComponent]
    by_cases hsn : s.degree = n
    · rw [if_pos hsn]
      by_cases hu : u = s
      · subst hu; simp [hsn]
      · simp [MvPolynomial.coeff_monomial, Ne.symm hu]
    · rw [if_neg hsn, MvPolynomial.coeff_zero]
      by_cases hu : u = s
      · subst hu; simp [hsn]
      · simp [MvPolynomial.coeff_monomial, Ne.symm hu]
  have h0_eval : MvPolynomial.eval 0 (MvPolynomial.monomial s r) = if m = 0 then r else 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_monomial]
    by_cases hs0 : s = 0
    · subst hs0; simp [m]
    · have hm0 : m ≠ 0 := by
        intro hm
        apply hs0; ext j
        have := Finset.sum_eq_zero_iff.mp hm j (Finset.mem_univ j)
        exact this
      simp [hs0, hm0]
  have hp0_eval : ∀ i : Fin d,
      MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)) =
      if m = 1 then MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)) else 0 := by
    intro i
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      MvPolynomial.coeff_monomial]
    by_cases hs1 : s - Finsupp.single i.succ 1 = 0
    · by_cases hsi : s i.succ = 0
      · have hs0 : s = 0 := by
          ext j; have := congr_fun (congr_arg DFunLike.coe hs1) j
          by_cases hj : j = i.succ
          · subst hj; exact hsi
          · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj] using this
        subst hs0; simp [m]
      · have hseq : s = Finsupp.single i.succ 1 := by
          ext j
          have h := congr_fun (congr_arg DFunLike.coe hs1) j
          by_cases hj : j = i.succ
          · subst hj
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h
            simp only [Finsupp.single_eq_same]
            omega
          · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj] using h
        have hm1 : m = 1 := by
          dsimp only [m]
          rw [hseq, Finset.sum_eq_single i.succ]
          · simp
          · intro j _ hj; simp [Finsupp.single_eq_of_ne hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [if_pos hs1, if_pos hm1, MvPolynomial.eval_monomial]
        simp [hs1]
    · rw [if_neg hs1]
      by_cases hm1 : m = 1
      · rw [if_pos hm1]
        have hsi0 : s i.succ = 0 := by
          by_contra hsi
          apply hs1; ext j
          by_cases hj : j = i.succ
          · subst hj
            have hle : s i.succ ≤ m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply]
            omega
          · have hpair : s j + s i.succ ≤ m := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (s := {j, i.succ}) (f := fun l => s l)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ => Nat.zero_le _)
              simpa [Finset.sum_pair hj] using this
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj, tsub_zero,
              Finsupp.coe_zero, Pi.zero_apply]
            omega
        simp [hsi0]
      · rw [if_neg hm1]
  match hm_eq : m with
  | 0 =>
    have hs0 : s = 0 := by
      ext j; exact Finset.sum_eq_zero_iff.mp hm_eq j (Finset.mem_univ j)
    subst hs0
    rw [hhom_eq 1, hhom_eq 2, hhom_eq 3]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide,
      show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide, pow_zero, mul_one,
      MvPolynomial.monomial_zero', MvPolynomial.pderiv_C, MvPolynomial.eval_C,
      map_zero, neg_zero, zero_mul, sub_zero, Finset.sum_const_zero, add_zero,
      TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero]
  | 1 =>
    simp only [hhom_eq, h0_eval, hp0_eval, Nat.one_ne_zero, ↓reduceIte,
      show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
      Nat.sub_self, pow_zero, pow_one, map_zero, mul_one, neg_zero, zero_mul, sub_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    have hterm1 : ∀ i : Fin d,
        AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
          (AdjoinRoot.of Pε (inr (δa i)) * t + AdjoinRoot.of Pε (inr (δb i))) =
        AdjoinRoot.of Pε (inr (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)) * δb i)) +
        AdjoinRoot.of Pε (inr (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)) * δa i)) * t := by
      intro i
      rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, TrivSqZeroExt.inl_mul_inr,
        TrivSqZeroExt.inl_mul_inr, smul_eq_mul, smul_eq_mul, add_comm]
    rw [Finset.sum_congr rfl (fun i _ => hterm1 i), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← map_sum, ← map_sum,
      hinr_sum Finset.univ (fun i => MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)) * δb i),
      hinr_sum Finset.univ (fun i => MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)) * δa i)]
    simp only [TrivSqZeroExt.inl_zero, zero_add, map_add, add_mul]
    ring
  | 2 =>
    simp only [hhom_eq, h0_eval, hp0_eval, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, show (2 : ℕ) - 1 = 1 by decide, pow_one,
      map_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]
    have hterm2 : ∀ i : Fin d,
        AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
          t * (AdjoinRoot.of Pε (inr (δa i)) * t + AdjoinRoot.of Pε (inr (δb i))) =
        AdjoinRoot.of Pε (inr (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)) * δb i)) * t := by
      intro i
      have h1 : AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
          t * (AdjoinRoot.of Pε (inr (δa i)) * t + AdjoinRoot.of Pε (inr (δb i))) =
          AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
            (AdjoinRoot.of Pε (inr (δa i)) * t ^ 2) +
          (AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
            AdjoinRoot.of Pε (inr (δb i))) * t := by ring
      rw [h1, hct2, mul_zero, zero_add, ← map_mul, TrivSqZeroExt.inl_mul_inr, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun i _ => hterm2 i), ← Finset.sum_mul, ← map_sum,
      hinr_sum Finset.univ (fun i => MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)) * δb i), ht2]
    have hmul_t2 :
        AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.monomial s r))) *
          (-AdjoinRoot.of Pε (inr δv) - AdjoinRoot.of Pε (inr δu) * t) =
        AdjoinRoot.of Pε (inr (-(MvPolynomial.eval v (MvPolynomial.monomial s r)) * δv)) +
        AdjoinRoot.of Pε (inr (-(MvPolynomial.eval v (MvPolynomial.monomial s r)) * δu)) * t := by
      rw [mul_sub, mul_neg, ← mul_assoc, ← map_mul, ← map_mul,
        TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, smul_eq_mul,
        sub_eq_add_neg, ← neg_mul, ← map_neg (AdjoinRoot.of Pε), ← map_neg (AdjoinRoot.of Pε),
        ← TrivSqZeroExt.inr_neg, ← TrivSqZeroExt.inr_neg, neg_mul, neg_mul]
    rw [hmul_t2]
    simp only [TrivSqZeroExt.inl_zero, zero_add, TrivSqZeroExt.inr_add, map_add, add_mul]
    ring
  | 3 =>
    simp only [hhom_eq, h0_eval, hp0_eval, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, show (3 : ℕ) - 1 = 2 by decide,
      map_zero, neg_zero, zero_mul, zero_sub, Finset.sum_const_zero, add_zero]
    have hterm3 : ∀ i : Fin d,
        AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
          t ^ 2 * (AdjoinRoot.of Pε (inr (δa i)) * t + AdjoinRoot.of Pε (inr (δb i))) = 0 := by
      intro i
      have h1 : AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
          t ^ 2 * (AdjoinRoot.of Pε (inr (δa i)) * t + AdjoinRoot.of Pε (inr (δb i))) =
          AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
            (AdjoinRoot.of Pε (inr (δa i)) * t ^ 3 + AdjoinRoot.of Pε (inr (δb i)) * t ^ 2) := by ring
      rw [h1, hctm (δa i) 3 (by decide), hct2, add_zero, mul_zero]
    rw [Finset.sum_congr rfl (fun i _ => hterm3 i), Finset.sum_const_zero, add_zero, ht3]
    rw [← mul_assoc, mul_neg, ← map_mul, TrivSqZeroExt.inl_mul_inr, smul_eq_mul,
      ← map_neg (AdjoinRoot.of Pε), ← TrivSqZeroExt.inr_neg]
    simp only [TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, zero_add, map_zero]
  | k + 4 =>
    have hne0 : k + 4 ≠ 0 := by omega
    have hne1 : k + 4 ≠ 1 := by omega
    have hne2 : k + 4 ≠ 2 := by omega
    have hne3 : k + 4 ≠ 3 := by omega
    rw [hhom_eq 1, hhom_eq 2, hhom_eq 3, h0_eval, if_neg hne0, if_neg hne1, if_neg hne2, if_neg hne3]
    simp only [hp0_eval, if_neg hne1, map_zero, neg_zero, zero_mul, sub_zero,
      Finset.sum_const_zero, add_zero, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero]
    rw [htm (k + 4) (by omega), mul_zero, zero_add]
    have hterm4 : ∀ i : Fin d,
        AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
          t ^ (k + 4 - 1) * (AdjoinRoot.of Pε (inr (δa i)) * t + AdjoinRoot.of Pε (inr (δb i))) = 0 := by
      intro i
      have hsub3 : k + 4 - 1 = k + 3 := by omega
      rw [hsub3, mul_add]
      have ha4 : AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
          t ^ (k + 3) * (AdjoinRoot.of Pε (inr (δa i)) * t) =
          AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
            (AdjoinRoot.of Pε (inr (δa i)) * t ^ (k + 4)) := by
        rw [pow_succ]; ring
      have hb3 : AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
          t ^ (k + 3) * AdjoinRoot.of Pε (inr (δb i)) =
          AdjoinRoot.of Pε (inl (MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.monomial s r)))) *
            (AdjoinRoot.of Pε (inr (δb i)) * t ^ (k + 3)) := by ring
      rw [ha4, hb3, hctm (δa i) (k + 4) (by omega), hctm (δb i) (k + 3) (by omega), mul_zero,
        add_zero]
    rw [Finset.sum_congr rfl (fun i _ => hterm4 i), Finset.sum_const_zero]

/-- Master exact first-order expansion at the origin punctual double point `(0, dir)` in ALL
characteristics (including characteristic two). -/
lemma punctual_zero_first_order_expansion {K : Type*} [Field K] {d : ℕ}
    (dir : Fin d → K) (w : CyclicVar d 2 → K) (f : MvPolynomial (Fin (d + 1)) K) :
    let v : Fin (d + 1) → K := Fin.cons (1 : K) dir
    let f₁ := MvPolynomial.homogeneousComponent 1 f
    let f₂ := MvPolynomial.homogeneousComponent 2 f
    let f₃ := MvPolynomial.homogeneousComponent 3 f
    let δv := w (Sum.inl 0)
    let δu := w (Sum.inl 1)
    let δb : Fin d → K := fun i => w (Sum.inr (i, 0))
    let δa : Fin d → K := fun i => w (Sum.inr (i, 1))
    (MvPolynomial.eval (punctualPt 0 dir) (cyclicChartEq 2 f 0) = MvPolynomial.eval 0 f) ∧
    (MvPolynomial.eval (punctualPt 0 dir) (cyclicChartEq 2 f 1) = MvPolynomial.eval v f₁) ∧
    (differentialAt (punctualPt 0 dir) (cyclicChartEq 2 f 0) w =
      -(MvPolynomial.eval v f₂) * δv + ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ f) * δb i) ∧
    (differentialAt (punctualPt 0 dir) (cyclicChartEq 2 f 1) w =
      -(MvPolynomial.eval v f₂) * δu - MvPolynomial.eval v f₃ * δv +
      ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ f) * δa i +
      ∑ i : Fin d, MvPolynomial.eval v (MvPolynomial.pderiv i.succ f₂) * δb i) := by
  classical
  intro v f₁ f₂ f₃ δv δu δb δa
  set pt := punctualPt (0 : Fin (d + 1) → K) dir
  set cε : Fin 2 → DualNumber K := ![TrivSqZeroExt.inr δv, TrivSqZeroExt.inr δu]
  set aε : Fin d → Fin 2 → DualNumber K := fun i =>
    ![TrivSqZeroExt.inr (δb i), TrivSqZeroExt.inl (dir i) + TrivSqZeroExt.inr (δa i)]
  have helim : Sum.elim cε (Function.uncurry aε) =
      fun x => (TrivSqZeroExt.inl (pt x) + TrivSqZeroExt.inr (w x) : DualNumber K) := by
    funext x
    rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩)
    · match j with
      | 0 => simp [cε, pt, punctualPt, δv]
      | 1 => simp [cε, pt, punctualPt, δu]
    · match j with
      | 0 => simp [aε, pt, punctualPt, δb]
      | 1 => simp [aε, pt, punctualPt, δa]
  have hcoeff : ∀ r : Fin 2, (cyclicRem (k := K) cε aε f).coeff r =
      TrivSqZeroExt.inl (MvPolynomial.eval pt (cyclicChartEq 2 f r)) +
      TrivSqZeroExt.inr (differentialAt pt (cyclicChartEq 2 f r) w) := by
    intro r
    rw [← aeval_cyclicChartEq (k := K) cε aε f r, helim, aeval_dualNumber]
  set Pε := monicPoly cε
  set t : AdjoinRoot Pε := AdjoinRoot.root Pε
  let xε : Fin (d + 1) → AdjoinRoot Pε :=
    Fin.cases t (fun i =>
      AdjoinRoot.of Pε (TrivSqZeroExt.inl (dir i) + TrivSqZeroExt.inr (δa i)) * t +
      AdjoinRoot.of Pε (TrivSqZeroExt.inr (δb i)))
  have hmk_eq : ∀ g : MvPolynomial (Fin (d + 1)) K,
      AdjoinRoot.mk Pε (cyclicLift (k := K) aε g) = MvPolynomial.aeval xε g := by
    intro g
    have hhom : (AdjoinRoot.mk Pε).comp (cyclicLift (k := K) aε).toRingHom =
        (MvPolynomial.aeval xε).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          cyclicLift, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, AdjoinRoot.mk_C]
        rfl
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [cyclicLift, xε, t, AdjoinRoot.mk_X]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            cyclicLift, MvPolynomial.aeval_X, Fin.cases_succ, Fin.sum_univ_two, Fin.val_zero,
            Fin.val_one, pow_zero, mul_one, pow_one, map_add, map_mul, AdjoinRoot.mk_C,
            AdjoinRoot.mk_X, aε, xε, t, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
    exact RingHom.congr_fun hhom g
  have hfull : AdjoinRoot.mk Pε (cyclicLift (k := K) aε f) =
      AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval 0 f) +
        TrivSqZeroExt.inr (-(MvPolynomial.eval v f₂) * δv +
          ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ f) * δb i)) +
      AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval v f₁) +
        TrivSqZeroExt.inr (-(MvPolynomial.eval v f₂) * δu - MvPolynomial.eval v f₃ * δv +
          ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ f) * δa i +
          ∑ i : Fin d, MvPolynomial.eval v (MvPolynomial.pderiv i.succ f₂) * δb i)) * t := by
    rw [hmk_eq f]
    have hall : ∀ g : MvPolynomial (Fin (d + 1)) K,
        MvPolynomial.aeval xε g =
        AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval 0 g) +
          TrivSqZeroExt.inr (-(MvPolynomial.eval v (MvPolynomial.homogeneousComponent 2 g)) * δv +
            ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ g) * δb i)) +
        AdjoinRoot.of Pε (TrivSqZeroExt.inl (MvPolynomial.eval v (MvPolynomial.homogeneousComponent 1 g)) +
          TrivSqZeroExt.inr (-(MvPolynomial.eval v (MvPolynomial.homogeneousComponent 2 g)) * δu -
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 g) * δv +
            ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ g) * δa i +
            ∑ i : Fin d, MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.homogeneousComponent 2 g)) * δb i)) * t := by
      intro g
      induction g using MvPolynomial.induction_on' with
      | monomial s r => exact punctual_zero_monomial_expansion dir w s r
      | add p q hp hq =>
        rw [map_add, hp, hq]
        have hadd1 : ∀ (a₁ b₁ a₂ b₂ : K),
            AdjoinRoot.of Pε (inl (a₁ + a₂) + inr (b₁ + b₂)) =
              AdjoinRoot.of Pε (inl a₁ + inr b₁) + AdjoinRoot.of Pε (inl a₂ + inr b₂) := fun a₁ b₁ a₂ b₂ => by
          rw [TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add, ← map_add]; congr 1; ring
        have hev0 : MvPolynomial.eval 0 (p + q) = MvPolynomial.eval 0 p + MvPolynomial.eval 0 q := map_add _ p q
        have hh1 : MvPolynomial.eval v (MvPolynomial.homogeneousComponent 1 (p + q)) =
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent 1 p) +
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent 1 q) := by rw [map_add, map_add]
        have hh2 : MvPolynomial.eval v (MvPolynomial.homogeneousComponent 2 (p + q)) =
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent 2 p) +
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent 2 q) := by rw [map_add, map_add]
        have hh3 : MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 (p + q)) =
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 p) +
            MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 q) := by rw [map_add, map_add]
        have hsb : ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ (p + q)) * δb i =
            (∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ p) * δb i) +
            (∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ q) * δb i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
        have hsa : ∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ (p + q)) * δa i =
            (∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ p) * δa i) +
            (∑ i : Fin d, MvPolynomial.eval 0 (MvPolynomial.pderiv i.succ q) * δa i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, add_mul]
        have hs2 : ∑ i : Fin d, MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.homogeneousComponent 2 (p + q))) * δb i =
            (∑ i : Fin d, MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.homogeneousComponent 2 p)) * δb i) +
            (∑ i : Fin d, MvPolynomial.eval v (MvPolynomial.pderiv i.succ (MvPolynomial.homogeneousComponent 2 q)) * δb i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_add, map_add, add_mul]
        rw [hev0, hh1, hh2, hh3, hsb, hsa, hs2]
        have hcomb1 : ∀ (x₁ x₂ y₁ y₂ : K), -(x₁ + x₂) * δv + (y₁ + y₂) = (-x₁ * δv + y₁) + (-x₂ * δv + y₂) :=
          fun _ _ _ _ => by ring
        have hcomb2 : ∀ (x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ : K),
            -(x₁ + x₂) * δu - (z₁ + z₂) * δv + (a₁ + a₂) + (b₁ + b₂) =
            (-x₁ * δu - z₁ * δv + a₁ + b₁) + (-x₂ * δu - z₂ * δv + a₂ + b₂) :=
          fun _ _ _ _ _ _ _ _ => by ring
        rw [hcomb1, hcomb2, hadd1, hadd1]
        ring
    exact hall f
  have hpair := (adjoinRoot_mk_eq_iff_coeffs_deg2 cε (cyclicLift (k := K) aε f) _ _).mp hfull
  obtain ⟨h0, h1⟩ := hpair
  change (cyclicRem (k := K) cε aε f).coeff 0 = _ at h0
  change (cyclicRem (k := K) cε aε f).coeff 1 = _ at h1
  have hc0 : (cyclicRem (k := K) cε aε f).coeff 0 =
      TrivSqZeroExt.inl (MvPolynomial.eval pt (cyclicChartEq 2 f 0)) +
      TrivSqZeroExt.inr (differentialAt pt (cyclicChartEq 2 f 0) w) := hcoeff 0
  have hc1 : (cyclicRem (k := K) cε aε f).coeff 1 =
      TrivSqZeroExt.inl (MvPolynomial.eval pt (cyclicChartEq 2 f 1)) +
      TrivSqZeroExt.inr (differentialAt pt (cyclicChartEq 2 f 1) w) := hcoeff 1
  rw [hc0] at h0
  rw [hc1] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using congr_arg TrivSqZeroExt.fst h0
  · simpa using congr_arg TrivSqZeroExt.fst h1
  · simpa using congr_arg TrivSqZeroExt.snd h0
  · simpa using congr_arg TrivSqZeroExt.snd h1

/-- Linear shift of tangent vectors centering a punctual double point `(p, dir)` at `(0, dir)`. -/
def punctualShiftTangentEquiv {K : Type*} [CommRing K] {d : ℕ} (p0 : K) :
    (CyclicVar d 2 → K) ≃ₗ[K] (CyclicVar d 2 → K) where
  toFun w x := match x with
    | Sum.inl ⟨0, _⟩ => w (Sum.inl 0) + p0 * w (Sum.inl 1)
    | Sum.inl ⟨1, _⟩ => w (Sum.inl 1)
    | Sum.inr (i, ⟨0, _⟩) => w (Sum.inr (i, 0)) + p0 * w (Sum.inr (i, 1))
    | Sum.inr (i, ⟨1, _⟩) => w (Sum.inr (i, 1))
  invFun w x := match x with
    | Sum.inl ⟨0, _⟩ => w (Sum.inl 0) - p0 * w (Sum.inl 1)
    | Sum.inl ⟨1, _⟩ => w (Sum.inl 1)
    | Sum.inr (i, ⟨0, _⟩) => w (Sum.inr (i, 0)) - p0 * w (Sum.inr (i, 1))
    | Sum.inr (i, ⟨1, _⟩) => w (Sum.inr (i, 1))
  map_add' w₁ w₂ := by
    ext x; rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩) <;> (match j with | 0 => simp; ring | 1 => simp)
  map_smul' r w := by
    ext x; rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩) <;> (match j with | 0 => simp; ring | 1 => simp)
  left_inv w := by
    ext x; rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩) <;> (match j with | 0 => simp | 1 => simp)
  right_inv w := by
    ext x; rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩) <;> (match j with | 0 => simp | 1 => simp)

/-- Reduction of evaluation and differentials at any punctual double point `(p, dir)`
to the centered polynomial `translatePoly p f` at `(0, dir)`. -/
lemma punctual_translate_reduction {K : Type*} [Field K] {d : ℕ}
    (p : Fin (d + 1) → K) (dir : Fin d → K) (w : CyclicVar d 2 → K)
    (f : MvPolynomial (Fin (d + 1)) K) :
    let w' := punctualShiftTangentEquiv (p 0) w
    let fp := translatePoly p f
    (MvPolynomial.eval (punctualPt p dir) (cyclicChartEq 2 f 0) +
        p 0 * MvPolynomial.eval (punctualPt p dir) (cyclicChartEq 2 f 1) =
      MvPolynomial.eval (punctualPt 0 dir) (cyclicChartEq 2 fp 0)) ∧
    (MvPolynomial.eval (punctualPt p dir) (cyclicChartEq 2 f 1) =
      MvPolynomial.eval (punctualPt 0 dir) (cyclicChartEq 2 fp 1)) ∧
    (differentialAt (punctualPt p dir) (cyclicChartEq 2 f 0) w +
        p 0 * differentialAt (punctualPt p dir) (cyclicChartEq 2 f 1) w =
      differentialAt (punctualPt 0 dir) (cyclicChartEq 2 fp 0) w') ∧
    (differentialAt (punctualPt p dir) (cyclicChartEq 2 f 1) w =
      differentialAt (punctualPt 0 dir) (cyclicChartEq 2 fp 1) w') := by
  intro w' fp
  set pt := punctualPt p dir
  set pt0 := punctualPt (0 : Fin (d + 1) → K) dir
  set cε : Fin 2 → DualNumber K := fun j =>
    TrivSqZeroExt.inl (pt (Sum.inl j)) + TrivSqZeroExt.inr (w (Sum.inl j))
  set aε : Fin d → Fin 2 → DualNumber K := fun i j =>
    TrivSqZeroExt.inl (pt (Sum.inr (i, j))) + TrivSqZeroExt.inr (w (Sum.inr (i, j)))
  set c'ε : Fin 2 → DualNumber K := fun j =>
    TrivSqZeroExt.inl (pt0 (Sum.inl j)) + TrivSqZeroExt.inr (w' (Sum.inl j))
  set a'ε : Fin d → Fin 2 → DualNumber K := fun i j =>
    TrivSqZeroExt.inl (pt0 (Sum.inr (i, j))) + TrivSqZeroExt.inr (w' (Sum.inr (i, j)))
  have hP_comp : (monicPoly cε).comp (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (p 0))) =
      monicPoly c'ε := by
    simp only [monicPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Polynomial.add_comp,
      Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      pow_zero, mul_one, pow_one]
    have hlhs : (Polynomial.X + Polynomial.C (inl (p 0))) ^ 2 +
        (Polynomial.C (cε 0) + Polynomial.C (cε 1) * (Polynomial.X + Polynomial.C (inl (p 0)))) =
        Polynomial.X ^ 2 +
          Polynomial.C (cε 1 + 2 * inl (p 0)) * Polynomial.X +
          Polynomial.C (cε 0 + cε 1 * inl (p 0) + inl (p 0) ^ 2) := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
      ring
    have hrhs : Polynomial.X ^ 2 + (Polynomial.C (c'ε 0) + Polynomial.C (c'ε 1) * Polynomial.X) =
        Polynomial.X ^ 2 + Polynomial.C (c'ε 1) * Polynomial.X + Polynomial.C (c'ε 0) := by ring
    rw [hlhs, hrhs]
    have hc1 : cε 1 + 2 * inl (p 0) = c'ε 1 := by
      have h2 : (2 : DualNumber K) * inl (p 0) = inl (2 * p 0) := by
        rw [two_mul, two_mul, TrivSqZeroExt.inl_add]
      rw [h2]
      ext
      · simp [cε, c'ε, pt, pt0, punctualPt]
      · simp [cε, c'ε, w', punctualShiftTangentEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    have hc0 : cε 0 + cε 1 * inl (p 0) + inl (p 0) ^ 2 = c'ε 0 := by
      ext
      · simp [cε, c'ε, pt, pt0, punctualPt, pow_two]; ring
      · simp only [cε, c'ε, pt, pt0, punctualPt, w', punctualShiftTangentEquiv, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, snd_add, DualNumber.snd_mul, fst_add, fst_inl, fst_inr,
          snd_inl, snd_inr, add_zero, zero_add, pow_two]
        ring
    rw [hc0, hc1]
  have hlift_comp : (cyclicLift (k := K) aε f).comp (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (p 0))) =
      cyclicLift (k := K) a'ε fp := by
    let shiftAlg : Polynomial (DualNumber K) →ₐ[K] Polynomial (DualNumber K) :=
      (Polynomial.aeval (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (p 0)))).restrictScalars K
    have hshift : ∀ g : Polynomial (DualNumber K),
        shiftAlg g = g.comp (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (p 0))) := fun g => by
      simp [shiftAlg, Polynomial.aeval_def, Polynomial.comp]
    rw [← hshift]
    have hhom : shiftAlg.comp (cyclicLift (k := K) aε) =
        (cyclicLift (k := K) a'ε).comp (MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (p j))) := by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [shiftAlg, cyclicLift, Polynomial.algebraMap_apply]
        rfl
      · simp only [AlgHom.comp_apply, cyclicLift, MvPolynomial.aeval_X, Fin.cases_succ,
          Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one, map_add,
          map_mul, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.aeval_C, shiftAlg,
          AlgHom.coe_restrictScalars', Polynomial.algebraMap_eq]
        have hC : Polynomial.C (aε i 0) + Polynomial.C (aε i 1) * (Polynomial.X + Polynomial.C (inl (p 0))) =
            Polynomial.C (aε i 0 + aε i 1 * inl (p 0)) + Polynomial.C (aε i 1) * Polynomial.X := by
          simp only [map_add, map_mul]; ring
        have hR : Polynomial.C (a'ε i 0) + Polynomial.C (a'ε i 1) * Polynomial.X +
            Polynomial.C (inl (p i.succ)) =
            Polynomial.C (a'ε i 0 + inl (p i.succ)) + Polynomial.C (a'ε i 1) * Polynomial.X := by
          simp only [map_add]; ring
        have halg : (algebraMap K (Polynomial (DualNumber K))) (p i.succ) =
            Polynomial.C (inl (p i.succ)) := rfl
        rw [halg, hC, hR]
        have hb : aε i 0 + aε i 1 * inl (p 0) = a'ε i 0 + inl (p i.succ) := by
          ext
          · simp [aε, a'ε, pt, pt0, punctualPt]
          · simp only [aε, a'ε, pt, pt0, punctualPt, w', punctualShiftTangentEquiv, LinearEquiv.coe_mk,
              LinearMap.coe_mk, AddHom.coe_mk, snd_add, DualNumber.snd_mul, fst_add, fst_inl,
              fst_inr, snd_inl, snd_inr, add_zero, zero_add]
            ring
        have ha : aε i 1 = a'ε i 1 := by
          ext <;> simp [aε, a'ε, pt, pt0, punctualPt, w', punctualShiftTangentEquiv,
            LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hb, ha]
    exact AlgHom.congr_fun hhom f
  -- Compare remainders under `comp (X + C (inl (p 0)))`
  set rem := cyclicRem (k := K) cε aε f
  set rem' := cyclicRem (k := K) c'ε a'ε fp
  have hrem_eq : rem' = Polynomial.C (rem.coeff 0 + rem.coeff 1 * TrivSqZeroExt.inl (p 0)) +
      Polynomial.C (rem.coeff 1) * Polynomial.X := by
    have hdiv := Polynomial.modByMonic_add_div (cyclicLift (k := K) aε f) (monicPoly cε)
    have hcomp := congr_arg (fun g => g.comp (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (p 0)))) hdiv
    rw [Polynomial.add_comp, Polynomial.mul_comp, hP_comp, hlift_comp] at hcomp
    have hrem_comp : rem.comp (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (p 0))) =
        Polynomial.C (rem.coeff 0 + rem.coeff 1 * TrivSqZeroExt.inl (p 0)) +
        Polynomial.C (rem.coeff 1) * Polynomial.X := by
      dsimp only [rem, cyclicRem]
      conv_lhs => rw [cyclicRem_deg2_eq cε (cyclicLift (k := K) aε f)]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
        map_add, map_mul]
      ring
    change rem.comp _ + _ = _ at hcomp
    rw [hrem_comp] at hcomp
    have hdeg_lt : (Polynomial.C (rem.coeff 0 + rem.coeff 1 * TrivSqZeroExt.inl (p 0)) +
        Polynomial.C (rem.coeff 1) * Polynomial.X).degree < (monicPoly c'ε).degree := by
      rw [monicPoly_degree c'ε]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨lt_of_le_of_lt Polynomial.degree_C_le (by decide), ?_⟩
      calc (Polynomial.C (rem.coeff 1) * Polynomial.X).degree
          ≤ (Polynomial.C (rem.coeff 1)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := by gcongr; exact Polynomial.degree_C_le; rw [Polynomial.degree_X]
        _ < (2 : ℕ) := by decide
    have hmod := congr_arg (fun g => g %ₘ monicPoly c'ε) hcomp
    have hmul0 : (monicPoly c'ε *
        ((cyclicLift (k := K) aε f /ₘ monicPoly cε).comp
          (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl (p 0))))) %ₘ monicPoly c'ε = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (monicPoly_monic c'ε)).mpr (dvd_mul_right _ _)
    rw [Polynomial.add_modByMonic, hmul0, add_zero,
      (Polynomial.modByMonic_eq_self_iff (monicPoly_monic c'ε)).mpr hdeg_lt] at hmod
    exact hmod.symm
  have hc : ∀ r : Fin 2, rem.coeff r =
      TrivSqZeroExt.inl (MvPolynomial.eval pt (cyclicChartEq 2 f r)) +
      TrivSqZeroExt.inr (differentialAt pt (cyclicChartEq 2 f r) w) := by
    intro r
    have helim : Sum.elim cε (Function.uncurry aε) =
        fun x => (TrivSqZeroExt.inl (pt x) + TrivSqZeroExt.inr (w x) : DualNumber K) := by
      funext x; rcases x with (j | ⟨i, j⟩) <;> rfl
    rw [← aeval_cyclicChartEq (k := K) cε aε f r, helim, aeval_dualNumber]
  have hc' : ∀ r : Fin 2, rem'.coeff r =
      TrivSqZeroExt.inl (MvPolynomial.eval pt0 (cyclicChartEq 2 fp r)) +
      TrivSqZeroExt.inr (differentialAt pt0 (cyclicChartEq 2 fp r) w') := by
    intro r
    have helim : Sum.elim c'ε (Function.uncurry a'ε) =
        fun x => (TrivSqZeroExt.inl (pt0 x) + TrivSqZeroExt.inr (w' x) : DualNumber K) := by
      funext x; rcases x with (j | ⟨i, j⟩) <;> rfl
    rw [← aeval_cyclicChartEq (k := K) c'ε a'ε fp r, helim, aeval_dualNumber]
  have h0 : rem'.coeff 0 = rem.coeff 0 + rem.coeff 1 * TrivSqZeroExt.inl (p 0) := by
    have := congr_arg (fun g => g.coeff 0) hrem_eq
    simpa using this
  have h1 : rem'.coeff 1 = rem.coeff 1 := by
    have := congr_arg (fun g => g.coeff 1) hrem_eq
    simpa using this
  have hc0 : rem.coeff 0 = _ := hc 0
  have hc1 : rem.coeff 1 = _ := hc 1
  have hc'0 : rem'.coeff 0 = _ := hc' 0
  have hc'1 : rem'.coeff 1 = _ := hc' 1
  rw [hc0, hc1, hc'0] at h0
  rw [hc1, hc'1] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congr_arg TrivSqZeroExt.fst h0
    simp only [fst_add, fst_mul, fst_inl, fst_inr, add_zero] at this
    rw [this]; ring
  · simpa using (congr_arg TrivSqZeroExt.fst h1).symm
  · have := congr_arg TrivSqZeroExt.snd h0
    simp only [snd_add, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, snd_inl, snd_inr,
      add_zero, zero_add, mul_zero] at this
    rw [this]; ring
  · simpa using (congr_arg TrivSqZeroExt.snd h1).symm

lemma eval_zero_translatePoly {K : Type*} [CommRing K] {d : ℕ}
    (p : Fin (d + 1) → K) (f : MvPolynomial (Fin (d + 1)) K) :
    MvPolynomial.eval 0 (translatePoly p f) = MvPolynomial.eval p f := by
  have hhom : (MvPolynomial.aeval (0 : Fin (d + 1) → K)).comp
      (MvPolynomial.aeval (fun j => MvPolynomial.X j + MvPolynomial.C (p j))) =
      MvPolynomial.aeval p := by
    apply MvPolynomial.algHom_ext; intro j; simp
  have h := AlgHom.congr_fun hhom f
  simpa [translatePoly, MvPolynomial.aeval_eq_eval] using h

lemma eval_pderiv_zero_translatePoly {K : Type*} [Field K] {d : ℕ}
    (p : Fin (d + 1) → K) (f : MvPolynomial (Fin (d + 1)) K) (j : Fin (d + 1)) :
    MvPolynomial.eval 0 (MvPolynomial.pderiv j (translatePoly p f)) =
      MvPolynomial.eval p (MvPolynomial.pderiv j f) := by
  have h1 := aeval_dualNumber (0 : Fin (d + 1) → K) (Pi.single j (1 : K)) (translatePoly p f)
  have h2 := aeval_dualNumber p (Pi.single j (1 : K)) f
  have heq : MvPolynomial.aeval
      (fun i => (TrivSqZeroExt.inl ((0 : Fin (d + 1) → K) i) + TrivSqZeroExt.inr (Pi.single j 1 i) : DualNumber K))
      (translatePoly p f) =
      MvPolynomial.aeval
      (fun i => (TrivSqZeroExt.inl (p i) + TrivSqZeroExt.inr (Pi.single j 1 i) : DualNumber K)) f := by
    dsimp only [translatePoly]
    rw [← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp [add_comm]
    rfl
  rw [heq, h2] at h1
  have hsnd := congr_arg TrivSqZeroExt.snd h1
  simp only [snd_add, snd_inl, snd_inr, zero_add, differentialAt, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsnd
  exact hsnd.symm

/-- Exact evaluation and first-order differentials at ANY punctual double point `(p, dir)`
in ALL characteristics. -/
lemma punctual_general_first_order {K : Type*} [Field K] {d : ℕ}
    (p : Fin (d + 1) → K) (dir : Fin d → K) (w : CyclicVar d 2 → K)
    (f : MvPolynomial (Fin (d + 1)) K) :
    let w' := punctualShiftTangentEquiv (p 0) w
    let fp := translatePoly p f
    let v : Fin (d + 1) → K := Fin.cons (1 : K) dir
    let f₁ := MvPolynomial.homogeneousComponent 1 fp
    let f₂ := MvPolynomial.homogeneousComponent 2 fp
    let f₃ := MvPolynomial.homogeneousComponent 3 fp
    (MvPolynomial.eval (punctualPt p dir) (cyclicChartEq 2 f 0) +
        p 0 * MvPolynomial.eval (punctualPt p dir) (cyclicChartEq 2 f 1) =
      MvPolynomial.eval p f) ∧
    (MvPolynomial.eval (punctualPt p dir) (cyclicChartEq 2 f 1) = MvPolynomial.eval v f₁) ∧
    (differentialAt (punctualPt p dir) (cyclicChartEq 2 f 0) w +
        p 0 * differentialAt (punctualPt p dir) (cyclicChartEq 2 f 1) w =
      -(MvPolynomial.eval v f₂) * w' (Sum.inl 0) +
      ∑ i : Fin d, MvPolynomial.eval p (MvPolynomial.pderiv i.succ f) * w' (Sum.inr (i, 0))) ∧
    (differentialAt (punctualPt p dir) (cyclicChartEq 2 f 1) w =
      -(MvPolynomial.eval v f₂) * w' (Sum.inl 1) - MvPolynomial.eval v f₃ * w' (Sum.inl 0) +
      ∑ i : Fin d, MvPolynomial.eval p (MvPolynomial.pderiv i.succ f) * w' (Sum.inr (i, 1)) +
      ∑ i : Fin d, MvPolynomial.eval v (MvPolynomial.pderiv i.succ f₂) * w' (Sum.inr (i, 0))) := by
  intro w' fp v f₁ f₂ f₃
  have hred := punctual_translate_reduction p dir w f
  have hexp := punctual_zero_first_order_expansion dir w' fp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hred.1, hexp.1, eval_zero_translatePoly]
  · rw [hred.2.1, hexp.2.1]
  · rw [hred.2.2.1, hexp.2.2.1]
    simp only [fp, eval_pderiv_zero_translatePoly]
    rfl
  · rw [hred.2.2.2, hexp.2.2.2]
    simp only [fp, eval_pderiv_zero_translatePoly]
    rfl

/-- Part 3: Full first-order rank formulas (off-cone and on-cone) at any punctual double point
supported at a minimally embedded singular point `p ∈ V(I)` (valid in ALL characteristics). -/
lemma punctual_singular_rank_formulas {K : Type*} [Field K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K)) (p : Fin (d + 1) → K) (dir : Fin d → K)
    (hp : ∀ f ∈ I, MvPolynomial.eval p f = 0)
    (hsing : ∀ f ∈ I, ∀ j : Fin (d + 1), MvPolynomial.eval p (MvPolynomial.pderiv j f) = 0) :
    ∃ hpt : IsChartPoint I (punctualPt p dir),
      ((∃ f ∈ I,
          MvPolynomial.eval (Fin.cons (1 : K) dir)
            (MvPolynomial.homogeneousComponent 2 (translatePoly p f)) ≠ 0) →
        cotangentDim I (punctualPt p dir) hpt + offConeRank I p dir = 2 * d + 1) ∧
      ((∀ f ∈ I,
          MvPolynomial.eval (Fin.cons (1 : K) dir)
            (MvPolynomial.homogeneousComponent 2 (translatePoly p f)) = 0) →
        cotangentDim I (punctualPt p dir) hpt + onConeRank I p dir = 2 * d + 2) := by
  set pt := punctualPt p dir
  have hpt : IsChartPoint I pt := by
    have hker : cyclicChartIdeal 2 I ≤ RingHom.ker (MvPolynomial.aeval pt).toRingHom := by
      rw [cyclicChartIdeal, Ideal.span_le]
      rintro g ⟨f, hf, r, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_eq_eval]
      have hgen := punctual_general_first_order p dir 0 f
      have hf1 : MvPolynomial.eval (Fin.cons (1 : K) dir)
          (MvPolynomial.homogeneousComponent 1 (translatePoly p f)) = 0 := by
        rw [eval_pderiv_zero_eq_homogeneousComponent_one]
        simp only [eval_pderiv_zero_translatePoly, hsing f hf, zero_mul, Finset.sum_const_zero, add_zero]
      have h1 : MvPolynomial.eval pt (cyclicChartEq 2 f 1) = 0 := by rw [hgen.2.1, hf1]
      have h0 : MvPolynomial.eval pt (cyclicChartEq 2 f 0) = 0 := by
        have := hgen.1; rw [h1, mul_zero, add_zero, hp f hf] at this; exact this
      fin_cases r
      · exact h0
      · exact h1
    intro g hg
    simpa [MvPolynomial.aeval_eq_eval] using hker hg
  refine ⟨hpt, ?_, ?_⟩
  · -- Case 1: off the quadratic tangent cone
    rintro ⟨f₀, hf₀, hf₀_ne⟩
    rw [cotangentDim_eq_finrank_zariskiTangent]
    let eShift := punctualShiftTangentEquiv (p 0) (K := K) (d := d)
    -- Map `w ↦ (w' (inl 0), w' (inl 1), w' (inr (·, 0)), w' (inr (·, 1)))`
    let splitEquiv : (CyclicVar d 2 → K) ≃ₗ[K] K × (Fin (d + 1) → K) × (Fin d → K) :=
      eShift.trans
        { toFun := fun w' =>
            (w' (Sum.inl 0), Fin.cons (w' (Sum.inl 1)) (fun i => w' (Sum.inr (i, 0))),
              fun i => w' (Sum.inr (i, 1)))
          invFun := fun ⟨dv, ub, a⟩ x => match x with
            | Sum.inl ⟨0, _⟩ => dv
            | Sum.inl ⟨1, _⟩ => ub 0
            | Sum.inr (i, ⟨0, _⟩) => ub i.succ
            | Sum.inr (i, ⟨1, _⟩) => a i
          map_add' := fun _ _ => by
            ext
            · rfl
            · rename_i j; refine Fin.cases (by simp) (fun _ => by simp) j
            · rfl
          map_smul' := fun _ _ => by
            ext
            · rfl
            · rename_i j; refine Fin.cases (by simp) (fun _ => by simp) j
            · rfl
          left_inv := fun w' => by
            ext x; rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩) <;> (match j with | 0 => rfl | 1 => rfl)
          right_inv := fun ⟨dv, ub, a⟩ => by
            ext
            · rfl
            · rename_i j; refine Fin.cases rfl (fun _ => rfl) j
            · rfl }
    -- Characterize `splitEquiv '' zariskiTangentSpace`
    let W_off : Submodule K (Fin (d + 1) → K) :=
      Submodule.span K (offConeVec p dir '' (I : Set _))
    let annOff : Submodule K (Fin (d + 1) → K) :=
      { carrier := { u | ∀ y ∈ W_off, ∑ j : Fin (d + 1), y j * u j = 0 }
        add_mem' := fun ha hb y hy => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha y hy, hb y hy, add_zero]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c u ha y hy => by
          calc ∑ j : Fin (d + 1), y j * (c • u) j
              = c * ∑ j : Fin (d + 1), y j * u j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
            _ = 0 := by rw [ha y hy, mul_zero] }
    have hmem : ∀ w : CyclicVar d 2 → K,
        w ∈ zariskiTangentSpace (cyclicChartIdeal 2 I) pt ↔
          (splitEquiv w).1 = 0 ∧ (splitEquiv w).2.1 ∈ annOff := by
      intro w
      rw [cyclicChartIdeal, zariskiTangentSpace_span _ pt (by
        rintro g ⟨f, hf, r, rfl⟩; exact hpt _ (Ideal.subset_span ⟨f, hf, r, rfl⟩))]
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      have hdiff_iff : ∀ f ∈ I,
          (differentialAt pt (cyclicChartEq 2 f 0) w = 0 ∧
           differentialAt pt (cyclicChartEq 2 f 1) w = 0) ↔
          (-(MvPolynomial.eval (Fin.cons 1 dir) (MvPolynomial.homogeneousComponent 2 (translatePoly p f))) *
              (splitEquiv w).1 = 0 ∧
           -(MvPolynomial.eval (Fin.cons 1 dir) (MvPolynomial.homogeneousComponent 2 (translatePoly p f))) *
              (splitEquiv w).2.1 0 -
            MvPolynomial.eval (Fin.cons 1 dir) (MvPolynomial.homogeneousComponent 3 (translatePoly p f)) *
              (splitEquiv w).1 +
            ∑ i : Fin d, MvPolynomial.eval (Fin.cons 1 dir)
              (MvPolynomial.pderiv i.succ (MvPolynomial.homogeneousComponent 2 (translatePoly p f))) *
              (splitEquiv w).2.1 i.succ = 0) := by
        intro f hf
        have hgen := punctual_general_first_order p dir w f
        have hs0 : ∀ i : Fin d, MvPolynomial.eval p (MvPolynomial.pderiv i.succ f) = 0 :=
          fun i => hsing f hf i.succ
        simp only [hs0, zero_mul, Finset.sum_const_zero, add_zero] at hgen
        have h0_eq : differentialAt pt (cyclicChartEq 2 f 0) w +
            p 0 * differentialAt pt (cyclicChartEq 2 f 1) w =
            -(MvPolynomial.eval (Fin.cons 1 dir) (MvPolynomial.homogeneousComponent 2 (translatePoly p f))) *
              (splitEquiv w).1 := hgen.2.2.1
        have h1_eq : differentialAt pt (cyclicChartEq 2 f 1) w =
            -(MvPolynomial.eval (Fin.cons 1 dir) (MvPolynomial.homogeneousComponent 2 (translatePoly p f))) *
              (splitEquiv w).2.1 0 -
            MvPolynomial.eval (Fin.cons 1 dir) (MvPolynomial.homogeneousComponent 3 (translatePoly p f)) *
              (splitEquiv w).1 +
            ∑ i : Fin d, MvPolynomial.eval (Fin.cons 1 dir)
              (MvPolynomial.pderiv i.succ (MvPolynomial.homogeneousComponent 2 (translatePoly p f))) *
              (splitEquiv w).2.1 i.succ := hgen.2.2.2
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨by rw [← h0_eq, ha, hb, mul_zero, add_zero], by rw [← h1_eq, hb]⟩
        · rintro ⟨ha, hb⟩
          have hb' : differentialAt pt (cyclicChartEq 2 f 1) w = 0 := by rw [h1_eq]; exact hb
          have ha' : differentialAt pt (cyclicChartEq 2 f 0) w = 0 := by
            rw [hb', mul_zero, add_zero] at h0_eq; rw [h0_eq]; exact ha
          exact ⟨ha', hb'⟩
      constructor
      · intro h
        have hall : ∀ f ∈ I, _ := fun f hf =>
          (hdiff_iff f hf).mp ⟨h _ ⟨f, hf, 0, rfl⟩, h _ ⟨f, hf, 1, rfl⟩⟩
        have hdv0 : (splitEquiv w).1 = 0 := by
          have := (hall f₀ hf₀).1
          exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hf₀_ne)
        refine ⟨hdv0, ?_⟩
        intro y hy
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
          (fun c a _ ha => by simp [mul_assoc, ← Finset.mul_sum, ha]) hy
        rintro _ ⟨f, hf, rfl⟩
        have h2 := (hall f hf).2
        rw [hdv0, mul_zero, sub_zero] at h2
        simpa [offConeVec, Fin.sum_univ_succ] using h2
      · rintro ⟨hdv0, hann⟩ g ⟨f, hf, r, rfl⟩
        have hpair : differentialAt pt (cyclicChartEq 2 f 0) w = 0 ∧
            differentialAt pt (cyclicChartEq 2 f 1) w = 0 := by
          rw [hdiff_iff f hf]
          refine ⟨by rw [hdv0, mul_zero], ?_⟩
          rw [hdv0, mul_zero, sub_zero]
          have hmem_y : offConeVec p dir f ∈ W_off := Submodule.subset_span ⟨f, hf, rfl⟩
          simpa [offConeVec, Fin.sum_univ_succ] using hann _ hmem_y
        fin_cases r
        · exact hpair.1
        · exact hpair.2
    -- Compute `finrank (zariskiTangentSpace) = finrank annOff + d` and `finrank annOff + finrank W_off = d + 1`
    let eTan : ↥(zariskiTangentSpace (cyclicChartIdeal 2 I) pt) ≃ₗ[K] ↥annOff × (Fin d → K) :=
      { toFun := fun w => (⟨(splitEquiv w.1).2.1, ((hmem w.1).mp w.2).2⟩, (splitEquiv w.1).2.2)
        invFun := fun ⟨u, a⟩ => ⟨splitEquiv.symm (0, u.1, a), (hmem _).mpr (by simp [u.2])⟩
        left_inv := fun w => by
          apply Subtype.ext
          dsimp only
          have h0 : (splitEquiv w.1).1 = 0 := ((hmem w.1).mp w.2).1
          have htrip : ((0 : K), (splitEquiv w.1).2.1, (splitEquiv w.1).2.2) = splitEquiv w.1 := by
            ext <;> simp [h0]
          rw [htrip, splitEquiv.symm_apply_apply]
        right_inv := fun ⟨u, a⟩ => by ext <;> simp
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    have hfin_tan : Module.finrank K (zariskiTangentSpace (cyclicChartIdeal 2 I) pt) =
        Module.finrank K annOff + d := by
      rw [LinearEquiv.finrank_eq eTan, Module.finrank_prod, Module.finrank_fin_fun]
    -- Rank-nullity: `finrank annOff + finrank W_off = d + 1`
    let dotDual : (Fin (d + 1) → K) →ₗ[K] Module.Dual K W_off :=
      { toFun := fun u =>
          { toFun := fun y => ∑ j : Fin (d + 1), y.1 j * u j
            map_add' := fun y₁ y₂ => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun c y => by simp [mul_assoc, ← Finset.mul_sum] }
        map_add' := fun u₁ u₂ => by ext y; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by ext y; simp [mul_left_comm, ← Finset.mul_sum] }
    have hker_dot : LinearMap.ker dotDual = annOff := by
      ext u; simp [dotDual, annOff, LinearMap.ext_iff]
    have hsurj_dot : Function.Surjective dotDual := by
      intro φ
      obtain ⟨Φ, hΦ⟩ := φ.exists_extend
      refine ⟨fun j => Φ (Pi.single j 1), ?_⟩
      ext y
      have hy : y.1 = ∑ j : Fin (d + 1), y.1 j • Pi.single j (1 : K) := by
        ext l; simp [Pi.single_apply]
      change ∑ j : Fin (d + 1), y.1 j * Φ (Pi.single j 1) = φ y
      have h1 : ∑ j : Fin (d + 1), y.1 j * Φ (Pi.single j 1) = Φ y.1 := by
        conv_rhs => rw [hy]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [h1]
      exact LinearMap.congr_fun hΦ y
    have hrank_ann : Module.finrank K annOff + offConeRank I p dir = d + 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker dotDual
      rw [hker_dot, LinearMap.range_eq_top.mpr hsurj_dot, finrank_top, Subspace.dual_finrank_eq,
        Module.finrank_fin_fun] at hrn
      change offConeRank I p dir + Module.finrank K annOff = d + 1 at hrn
      omega
    omega
  · -- Case 2: on the quadratic tangent cone
    intro hon
    rw [cotangentDim_eq_finrank_zariskiTangent]
    let eShift := punctualShiftTangentEquiv (p 0) (K := K) (d := d)
    let splitEquiv : (CyclicVar d 2 → K) ≃ₗ[K] K × (Fin (d + 1) → K) × (Fin d → K) :=
      eShift.trans
        { toFun := fun w' =>
            (w' (Sum.inl 1), Fin.cons (w' (Sum.inl 0)) (fun i => w' (Sum.inr (i, 0))),
              fun i => w' (Sum.inr (i, 1)))
          invFun := fun ⟨du, vb, a⟩ x => match x with
            | Sum.inl ⟨0, _⟩ => vb 0
            | Sum.inl ⟨1, _⟩ => du
            | Sum.inr (i, ⟨0, _⟩) => vb i.succ
            | Sum.inr (i, ⟨1, _⟩) => a i
          map_add' := fun _ _ => by
            ext
            · rfl
            · rename_i j; refine Fin.cases (by simp) (fun _ => by simp) j
            · rfl
          map_smul' := fun _ _ => by
            ext
            · rfl
            · rename_i j; refine Fin.cases (by simp) (fun _ => by simp) j
            · rfl
          left_inv := fun w' => by
            ext x; rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩) <;> (match j with | 0 => rfl | 1 => rfl)
          right_inv := fun ⟨du, vb, a⟩ => by
            ext
            · rfl
            · rename_i j; refine Fin.cases rfl (fun _ => rfl) j
            · rfl }
    let W_on : Submodule K (Fin (d + 1) → K) :=
      Submodule.span K (onConeVec p dir '' (I : Set _))
    let annOn : Submodule K (Fin (d + 1) → K) :=
      { carrier := { u | ∀ y ∈ W_on, ∑ j : Fin (d + 1), y j * u j = 0 }
        add_mem' := fun ha hb y hy => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha y hy, hb y hy, add_zero]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c u ha y hy => by
          calc ∑ j : Fin (d + 1), y j * (c • u) j
              = c * ∑ j : Fin (d + 1), y j * u j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp; ring
            _ = 0 := by rw [ha y hy, mul_zero] }
    have hmem : ∀ w : CyclicVar d 2 → K,
        w ∈ zariskiTangentSpace (cyclicChartIdeal 2 I) pt ↔ (splitEquiv w).2.1 ∈ annOn := by
      intro w
      rw [cyclicChartIdeal, zariskiTangentSpace_span _ pt (by
        rintro g ⟨f, hf, r, rfl⟩; exact hpt _ (Ideal.subset_span ⟨f, hf, r, rfl⟩))]
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      have hdiff_iff : ∀ f ∈ I,
          (differentialAt pt (cyclicChartEq 2 f 0) w = 0 ∧
           differentialAt pt (cyclicChartEq 2 f 1) w = 0) ↔
          (-(MvPolynomial.eval (Fin.cons 1 dir) (MvPolynomial.homogeneousComponent 3 (translatePoly p f))) *
              (splitEquiv w).2.1 0 +
            ∑ i : Fin d, MvPolynomial.eval (Fin.cons 1 dir)
              (MvPolynomial.pderiv i.succ (MvPolynomial.homogeneousComponent 2 (translatePoly p f))) *
              (splitEquiv w).2.1 i.succ = 0) := by
        intro f hf
        have hgen := punctual_general_first_order p dir w f
        have hs0 : ∀ i : Fin d, MvPolynomial.eval p (MvPolynomial.pderiv i.succ f) = 0 :=
          fun i => hsing f hf i.succ
        have hf2 : MvPolynomial.eval (Fin.cons 1 dir)
            (MvPolynomial.homogeneousComponent 2 (translatePoly p f)) = 0 := hon f hf
        simp only [hs0, hf2, neg_zero, zero_mul, zero_sub, Finset.sum_const_zero, add_zero] at hgen
        have h0_eq : differentialAt pt (cyclicChartEq 2 f 0) w +
            p 0 * differentialAt pt (cyclicChartEq 2 f 1) w = 0 := hgen.2.2.1
        have h1_eq : differentialAt pt (cyclicChartEq 2 f 1) w =
            -(MvPolynomial.eval (Fin.cons 1 dir) (MvPolynomial.homogeneousComponent 3 (translatePoly p f))) *
              (splitEquiv w).2.1 0 +
            ∑ i : Fin d, MvPolynomial.eval (Fin.cons 1 dir)
              (MvPolynomial.pderiv i.succ (MvPolynomial.homogeneousComponent 2 (translatePoly p f))) *
              (splitEquiv w).2.1 i.succ := by
          have hsp0 : (splitEquiv w).2.1 0 = punctualShiftTangentEquiv (p 0) w (Sum.inl 0) := rfl
          have hspi : ∀ i : Fin d, (splitEquiv w).2.1 i.succ =
              punctualShiftTangentEquiv (p 0) w (Sum.inr (i, 0)) := fun _ => rfl
          simp only [hsp0, hspi]
          simpa [neg_mul] using hgen.2.2.2
        constructor
        · rintro ⟨_, hb⟩; rw [← h1_eq, hb]
        · intro hb
          have hb' : differentialAt pt (cyclicChartEq 2 f 1) w = 0 := by rw [h1_eq]; exact hb
          have ha' : differentialAt pt (cyclicChartEq 2 f 0) w = 0 := by
            rw [hb', mul_zero, add_zero] at h0_eq; exact h0_eq
          exact ⟨ha', hb'⟩
      constructor
      · intro h y hy
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
          (fun c a _ ha => by simp [mul_assoc, ← Finset.mul_sum, ha]) hy
        rintro _ ⟨f, hf, rfl⟩
        have h2 := (hdiff_iff f hf).mp ⟨h _ ⟨f, hf, 0, rfl⟩, h _ ⟨f, hf, 1, rfl⟩⟩
        simpa [onConeVec, Fin.sum_univ_succ] using h2
      · intro hann g hg
        rcases hg with ⟨f, hf, r, rfl⟩
        have hpair : differentialAt pt (cyclicChartEq 2 f 0) w = 0 ∧
            differentialAt pt (cyclicChartEq 2 f 1) w = 0 := by
          rw [hdiff_iff f hf]
          have hmem_y : onConeVec p dir f ∈ W_on := Submodule.subset_span ⟨f, hf, rfl⟩
          simpa [onConeVec, Fin.sum_univ_succ] using hann _ hmem_y
        fin_cases r
        · exact hpair.1
        · exact hpair.2
    let eTan : ↥(zariskiTangentSpace (cyclicChartIdeal 2 I) pt) ≃ₗ[K] K × ↥annOn × (Fin d → K) :=
      { toFun := fun w => ((splitEquiv w.1).1, ⟨(splitEquiv w.1).2.1, (hmem w.1).mp w.2⟩, (splitEquiv w.1).2.2)
        invFun := fun ⟨du, u, a⟩ => ⟨splitEquiv.symm (du, u.1, a), (hmem _).mpr (by simp [u.2])⟩
        left_inv := fun w => by
          apply Subtype.ext
          exact splitEquiv.symm_apply_apply w.1
        right_inv := fun ⟨du, u, a⟩ => by ext <;> simp
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    have hfin_tan : Module.finrank K (zariskiTangentSpace (cyclicChartIdeal 2 I) pt) =
        1 + (Module.finrank K annOn + d) := by
      rw [LinearEquiv.finrank_eq eTan, Module.finrank_prod, Module.finrank_prod,
        Module.finrank_self, Module.finrank_fin_fun]
    let dotDual : (Fin (d + 1) → K) →ₗ[K] Module.Dual K W_on :=
      { toFun := fun u =>
          { toFun := fun y => ∑ j : Fin (d + 1), y.1 j * u j
            map_add' := fun y₁ y₂ => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun c y => by simp [mul_assoc, ← Finset.mul_sum] }
        map_add' := fun u₁ u₂ => by ext y; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by ext y; simp [mul_left_comm, ← Finset.mul_sum] }
    have hker_dot : LinearMap.ker dotDual = annOn := by
      ext u; simp [dotDual, annOn, LinearMap.ext_iff]
    have hsurj_dot : Function.Surjective dotDual := by
      intro φ
      obtain ⟨Φ, hΦ⟩ := φ.exists_extend
      refine ⟨fun j => Φ (Pi.single j 1), ?_⟩
      ext y
      have hy : y.1 = ∑ j : Fin (d + 1), y.1 j • Pi.single j (1 : K) := by
        ext l; simp [Pi.single_apply]
      change ∑ j : Fin (d + 1), y.1 j * Φ (Pi.single j 1) = φ y
      have h1 : ∑ j : Fin (d + 1), y.1 j * Φ (Pi.single j 1) = Φ y.1 := by
        conv_rhs => rw [hy]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [h1]
      exact LinearMap.congr_fun hΦ y
    have hrank_ann : Module.finrank K annOn + onConeRank I p dir = d + 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker dotDual
      rw [hker_dot, LinearMap.range_eq_top.mpr hsurj_dot, finrank_top, Subspace.dual_finrank_eq,
        Module.finrank_fin_fun] at hrn
      change onConeRank I p dir + Module.finrank K annOn = d + 1 at hrn
      omega
    omega

end Section3

-- ============================================================================
-- SECTION 4: Krull-dimension machinery and geometric bound for reduced pure surfaces
-- ============================================================================

section Section4

open TensorProduct DualNumber TrivSqZeroExt

lemma ringKrullDim_le_of_isIntegral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := ⟨hf⟩
  exact Order.krullDim_le_of_strictMono
    (fun P : PrimeSpectrum S => (⟨P.asIdeal.comap f, inferInstance⟩ : PrimeSpectrum R))
    (fun P Q hPQ => by
      change P.asIdeal.comap (algebraMap R S) < Q.asIdeal.comap (algebraMap R S)
      exact Ideal.IsIntegral.comap_lt_comap hPQ)

lemma exists_lift_primeChain_of_isIntegral_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hinj : Function.Injective f) (hf : f.IsIntegral) :
    ∀ (n : ℕ) (p : Fin (n + 1) → PrimeSpectrum R), StrictMono p →
      ∃ q : Fin (n + 1) → PrimeSpectrum S, StrictMono q ∧
        ∀ i, (q i).asIdeal.comap f = (p i).asIdeal := by
  let _ : Algebra R S := f.toAlgebra
  have _ : Algebra.IsIntegral R S := ⟨hf⟩
  intro n
  induction n with
  | zero =>
    intro p _
    have hbot : (⊥ : Ideal S).comap (algebraMap R S) ≤ (p 0).asIdeal := by
      change (⊥ : Ideal S).comap f ≤ (p 0).asIdeal
      rw [Ideal.comap_bot_of_injective f hinj]
      exact bot_le
    obtain ⟨Q, _, hQprime, hQover⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (p 0).asIdeal (⊥ : Ideal S) hbot
    refine ⟨fun _ => ⟨Q, hQprime⟩, fun i j hij => (lt_irrefl _ (by omega : i < i)).elim, fun i => ?_⟩
    fin_cases i
    exact hQover
  | succ m ih =>
    intro p hp
    have hp' : StrictMono (fun i : Fin (m + 1) => p i.castSucc) :=
      fun i j hij => hp (Fin.castSucc_lt_castSucc_iff.mpr hij)
    obtain ⟨q₀, hq₀_mono, hq₀_over⟩ := ih (fun i => p i.castSucc) hp'
    have hle : (q₀ (Fin.last m)).asIdeal.comap (algebraMap R S) ≤ (p (Fin.last (m + 1))).asIdeal := by
      change (q₀ (Fin.last m)).asIdeal.comap f ≤ (p (Fin.last (m + 1))).asIdeal
      rw [hq₀_over (Fin.last m)]
      exact (hp (Fin.castSucc_lt_last (Fin.last m))).le
    have _ : (q₀ (Fin.last m)).asIdeal.IsPrime := (q₀ (Fin.last m)).isPrime
    obtain ⟨Q, hleQ, hQprime, hQover⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (p (Fin.last (m + 1))).asIdeal
        (q₀ (Fin.last m)).asIdeal hle
    have hltQ : q₀ (Fin.last m) < (⟨Q, hQprime⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne hleQ ?_
      intro heq
      have hcomap := congr_arg (fun x : PrimeSpectrum S => x.asIdeal.comap f) heq
      dsimp only at hcomap
      have hQover' : Q.comap f = (p (Fin.last (m + 1))).asIdeal := hQover
      rw [hq₀_over (Fin.last m), hQover'] at hcomap
      have hlt : p (Fin.last m).castSucc < p (Fin.last (m + 1)) := hp (Fin.castSucc_lt_last _)
      exact ne_of_lt hlt (PrimeSpectrum.ext hcomap)
    refine ⟨Fin.snoc q₀ ⟨Q, hQprime⟩, ?_, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases (fun h => (lt_irrefl _ h).elim) (fun i' _ => ?_) i
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (hq₀_mono.monotone (Fin.le_last i')) hltQ
      · refine Fin.lastCases (fun h => (not_lt_of_ge (Fin.le_last _) h).elim) (fun i' h => ?_) i
        simp only [Fin.snoc_castSucc]
        exact hq₀_mono (Fin.castSucc_lt_castSucc_iff.mp h)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]; exact hQover
      · simp only [Fin.snoc_castSucc]; exact hq₀_over i'

lemma ringKrullDim_eq_of_isIntegral_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hinj : Function.Injective f) (hf : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R := by
  refine le_antisymm (ringKrullDim_le_of_isIntegral f hf) ?_
  rw [ringKrullDim, ringKrullDim]
  refine iSup_le fun p => ?_
  obtain ⟨q, hq_mono, _⟩ :=
    exists_lift_primeChain_of_isIntegral_injective f hinj hf p.length p p.strictMono
  let qSer : LTSeries (PrimeSpectrum S) :=
    { length := p.length
      toFun := q
      step := fun i => hq_mono Fin.castSucc_lt_succ }
  exact le_iSup_of_le qSer le_rfl

lemma ringKrullDim_localization_le {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    ringKrullDim S ≤ ringKrullDim R := by
  refine Order.krullDim_le_of_strictMono
    (fun P : PrimeSpectrum S => (⟨P.asIdeal.comap (algebraMap R S), inferInstance⟩ : PrimeSpectrum R)) ?_
  intro P Q hPQ
  refine lt_of_le_of_ne (Ideal.comap_mono hPQ.le) ?_
  intro heq
  apply ne_of_lt hPQ
  apply PrimeSpectrum.ext
  have h1 : P.asIdeal.under R = Q.asIdeal.under R := congr_arg PrimeSpectrum.asIdeal heq
  rw [← IsLocalization.map_under M S P.asIdeal, ← IsLocalization.map_under M S Q.asIdeal, h1]

lemma ringKrullDim_quotient_of_isNilpotent {R : Type*} [CommRing R] (I : Ideal R)
    (hI : ∀ x ∈ I, IsNilpotent x) :
    ringKrullDim (R ⧸ I) = ringKrullDim R := by
  refine le_antisymm (ringKrullDim_quotient_le I) ?_
  have hle_prime : ∀ P : PrimeSpectrum R, I ≤ P.asIdeal := by
    intro P x hx
    obtain ⟨n, hn⟩ := hI x hx
    exact P.isPrime.mem_of_pow_mem n (by rw [hn]; exact P.asIdeal.zero_mem)
  refine Order.krullDim_le_of_strictMono
    (fun P : PrimeSpectrum R =>
      (⟨P.asIdeal.map (Ideal.Quotient.mk I),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
          (by rw [Ideal.mk_ker]; exact hle_prime P)⟩ : PrimeSpectrum (R ⧸ I))) ?_
  intro P Q hPQ
  refine lt_of_le_of_ne (Ideal.map_mono hPQ.le) ?_
  intro heq
  apply ne_of_lt hPQ
  apply PrimeSpectrum.ext
  have hmap_eq : P.asIdeal.map (Ideal.Quotient.mk I) = Q.asIdeal.map (Ideal.Quotient.mk I) :=
    congr_arg PrimeSpectrum.asIdeal heq
  have hP : (P.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change P.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk I) = P.asIdeal
    rw [Ideal.mk_ker, sup_eq_left.mpr (hle_prime P)]
  have hQ : (Q.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = Q.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    change Q.asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk I) = Q.asIdeal
    rw [Ideal.mk_ker, sup_eq_left.mpr (hle_prime Q)]
  rw [← hP, ← hQ, hmap_eq]

lemma mvPolynomial_isJacobsonRing (k : Type*) [Field k] (r : ℕ) :
    IsJacobsonRing (MvPolynomial (Fin r) k) := by
  induction r with
  | zero =>
    exact (isJacobsonRing_iso (MvPolynomial.isEmptyRingEquiv k (Fin 0))).mpr inferInstance
  | succ m ih =>
    have _ : IsJacobsonRing (MvPolynomial (Fin m) k) := ih
    exact (isJacobsonRing_iso (MvPolynomial.finSuccEquiv k m).toRingEquiv).mpr inferInstance

lemma mvPolynomial_isMaximal_height (k : Type*) [Field k] (r : ℕ)
    (M : Ideal (MvPolynomial (Fin r) k)) [hM : M.IsMaximal] :
    M.height = (r : ℕ∞) := by
  induction r with
  | zero =>
    let e := MvPolynomial.isEmptyRingEquiv k (Fin 0)
    have hM' : (M.map e).IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hbot : M.map e = ⊥ := (Ideal.eq_bot_or_top _).resolve_right hM'.ne_top
    have h0 : (M.map e).height = 0 := by rw [hbot]; exact Ideal.height_bot
    rw [← RingEquiv.height_map e M, h0]
    rfl
  | succ m ih =>
    let P := MvPolynomial (Fin m) k
    have _ : IsJacobsonRing P := mvPolynomial_isJacobsonRing k m
    let e := (MvPolynomial.finSuccEquiv k m).toRingEquiv
    let M' : Ideal (Polynomial P) := M.map e.toRingHom
    have _ : M'.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p : Ideal P := M'.comap Polynomial.C
    have _ : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing M'
    have _ : M'.LiesOver p := ⟨rfl⟩
    have hht' : M'.height = p.height + 1 := Polynomial.height_eq_height_add_one p M'
    have hht : M.height = M'.height := (RingEquiv.height_map e M).symm
    rw [hht, hht', ih p]
    norm_cast

lemma mvPolynomial_isMaximal_height_fintype (k : Type*) [Field k] {σ : Type*} [Fintype σ]
    (M : Ideal (MvPolynomial σ k)) [M.IsMaximal] :
    M.height = (Fintype.card σ : ℕ∞) := by
  let e := (MvPolynomial.renameEquiv k (Fintype.equivFin σ)).toRingEquiv
  have _ : (M.map e.toRingHom).IsMaximal := Ideal.map_isMaximal_of_equiv e
  rw [← RingEquiv.height_map e M, mvPolynomial_isMaximal_height k (Fintype.card σ)]

lemma ringKrullDim_mvPolynomial_fin (k : Type*) [Field k] (r : ℕ) :
    ringKrullDim (MvPolynomial (Fin r) k) = (r : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
  simp

lemma ringKrullDim_le_localization_away_of_isDomain {k D : Type*} [Field k] [CommRing D]
    [IsDomain D] [Algebra k D] [Algebra.FiniteType k D] {s : D} (hs : s ≠ 0) :
    ringKrullDim D ≤ ringKrullDim (Localization.Away s) := by
  classical
  obtain ⟨r, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k D
  let P := MvPolynomial (Fin r) k
  have hdimD : ringKrullDim D = (r : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_isIntegral_injective g.toRingHom hinj hint,
      ringKrullDim_mvPolynomial_fin k r]
  rw [hdimD]
  -- Find a nonzero polynomial over `P` vanishing at `s` of minimal `natDegree`
  let _ : Algebra P D := g.toRingHom.toAlgebra
  have hs_int : IsIntegral P s := hint s
  have hex : ∃ n : ℕ, ∃ q : Polynomial P, q ≠ 0 ∧ q.natDegree = n ∧ Polynomial.aeval s q = 0 := by
    obtain ⟨q, hq_mon, hq0⟩ := hs_int
    exact ⟨q.natDegree, q, hq_mon.ne_zero, rfl, hq0⟩
  let n₀ := Nat.find hex
  obtain ⟨q, hq_ne, hq_deg, hq0⟩ := Nat.find_spec hex
  have hmin : ∀ q' : Polynomial P, q' ≠ 0 → Polynomial.aeval s q' = 0 → n₀ ≤ q'.natDegree :=
    fun q' hq'_ne hq'_0 => Nat.find_min' hex ⟨q', hq'_ne, rfl, hq'_0⟩
  set a₀ : P := q.coeff 0
  have ha₀_ne : a₀ ≠ 0 := by
    intro ha₀
    obtain ⟨q₁, hq₁⟩ := Polynomial.X_dvd_iff.mpr ha₀
    have hq₁_ne : q₁ ≠ 0 := fun h => hq_ne (by rw [hq₁, h, mul_zero])
    have hq₁_0 : Polynomial.aeval s q₁ = 0 := by
      have hmul : s * Polynomial.aeval s q₁ = 0 := by
        have := congr_arg (Polynomial.aeval s) hq₁
        simpa [hq0] using this.symm
      exact (mul_eq_zero.mp hmul).resolve_left hs
    have hdeg_lt : q₁.natDegree < n₀ := by
      dsimp only [n₀]
      rw [← hq_deg, hq₁, Polynomial.natDegree_X_mul hq₁_ne]
      omega
    exact not_le_of_gt hdeg_lt (hmin q₁ hq₁_ne hq₁_0)
  have hdvd : s ∣ g a₀ := by
    have hdiv : Polynomial.X ∣ (q - Polynomial.C a₀) := by
      rw [Polynomial.X_dvd_iff]; simp [a₀]
    obtain ⟨q₁, hq₁⟩ := hdiv
    have hq_eq : q = Polynomial.C a₀ + Polynomial.X * q₁ := eq_add_of_sub_eq' hq₁
    have hev := congr_arg (Polynomial.aeval s) hq_eq
    simp only [hq0, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
    refine ⟨-(Polynomial.aeval s q₁), ?_⟩
    change g a₀ = s * -(Polynomial.aeval s q₁)
    have hga : algebraMap P D a₀ = g a₀ := rfl
    rw [hga] at hev
    linear_combination -hev
  -- Since `P` is a Jacobson domain and `a₀ ≠ 0`, pick maximal `M` with `a₀ ∉ M`
  have _ : IsJacobsonRing P := mvPolynomial_isJacobsonRing k r
  have hjac : (⊥ : Ideal P).jacobson = ⊥ := IsJacobsonRing.out' (⊥ : Ideal P) Ideal.isPrime_bot.isRadical
  have ha₀_not_jac : a₀ ∉ (⊥ : Ideal P).jacobson := by rw [hjac]; exact ha₀_ne
  rw [Ideal.jacobson, Ideal.mem_sInf] at ha₀_not_jac
  push Not at ha₀_not_jac
  obtain ⟨M, ⟨_, hM_max⟩, ha₀_not_M⟩ := ha₀_not_jac
  have _ : M.IsMaximal := hM_max
  have hM_ht : Order.height (⟨M, hM_max.isPrime⟩ : PrimeSpectrum P) = (r : ℕ∞) := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact mvPolynomial_isMaximal_height k r M
  obtain ⟨pSer, hpSer_last, hpSer_len⟩ :=
    Order.exists_series_of_height_eq_coe (⟨M, hM_max.isPrime⟩ : PrimeSpectrum P) hM_ht
  obtain ⟨qChain, hq_mono, hq_over⟩ :=
    exists_lift_primeChain_of_isIntegral_injective g.toRingHom hinj hint pSer.length pSer pSer.strictMono
  have hdisj : ∀ i : Fin (pSer.length + 1), Disjoint (Submonoid.powers s : Set D) (qChain i).asIdeal := by
    intro i
    rw [Set.disjoint_left]
    rintro x ⟨m, rfl⟩ hx
    have hs_mem : s ∈ (qChain i).asIdeal := (qChain i).isPrime.mem_of_pow_mem m hx
    have hs_last : s ∈ (qChain (Fin.last pSer.length)).asIdeal :=
      hq_mono.monotone (Fin.le_last i) hs_mem
    have hga_last : g a₀ ∈ (qChain (Fin.last pSer.length)).asIdeal := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc]
      exact (qChain (Fin.last pSer.length)).asIdeal.mul_mem_right c hs_last
    have ha₀_mem : a₀ ∈ (qChain (Fin.last pSer.length)).asIdeal.comap g.toRingHom := hga_last
    rw [hq_over (Fin.last pSer.length)] at ha₀_mem
    change a₀ ∈ (pSer.last).asIdeal at ha₀_mem
    rw [hpSer_last] at ha₀_mem
    exact ha₀_not_M ha₀_mem
  let iso := IsLocalization.orderIsoOfPrime (Submonoid.powers s) (Localization.Away s)
  let locChain : LTSeries (PrimeSpectrum (Localization.Away s)) :=
    { length := pSer.length
      toFun := fun i =>
        let Q := iso.symm ⟨(qChain i).asIdeal, (qChain i).isPrime, hdisj i⟩
        ⟨Q.1, Q.2⟩
      step := fun i => by
        change (iso.symm ⟨(qChain i.castSucc).asIdeal, (qChain i.castSucc).isPrime, hdisj i.castSucc⟩).1 <
          (iso.symm ⟨(qChain i.succ).asIdeal, (qChain i.succ).isPrime, hdisj i.succ⟩).1
        exact iso.symm.strictMono (hq_mono Fin.castSucc_lt_succ) }
  have hle : (locChain.length : WithBot ℕ∞) ≤ ringKrullDim (Localization.Away s) :=
    le_iSup_of_le locChain le_rfl
  simpa [locChain, hpSer_len] using hle

lemma ringKrullDim_le_max_away_quotient {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (Δ : R) :
    ringKrullDim R ≤ max (ringKrullDim (Localization.Away Δ)) (ringKrullDim (R ⧸ Ideal.span {Δ})) := by
  rw [ringKrullDim]
  refine iSup_le fun p => ?_
  by_cases hΔ : Δ ∈ (p 0).asIdeal
  · refine le_trans ?_ (le_max_right _ _)
    have hle : ∀ i, Ideal.span {Δ} ≤ (p i).asIdeal := fun i =>
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (p.strictMono.monotone (Fin.zero_le i) hΔ))
    let qSer : LTSeries (PrimeSpectrum (R ⧸ Ideal.span {Δ})) :=
      { length := p.length
        toFun := fun i =>
          ⟨(p i).asIdeal.map (Ideal.Quotient.mk (Ideal.span {Δ})),
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
              (by rw [Ideal.mk_ker]; exact hle i)⟩
        step := fun i => by
          change (p i.castSucc).asIdeal.map _ < (p i.succ).asIdeal.map _
          have hstep : p i.castSucc < p i.succ := p.strictMono Fin.castSucc_lt_succ
          refine lt_of_le_of_ne (Ideal.map_mono hstep.le) ?_
          intro heq
          apply ne_of_lt hstep
          apply PrimeSpectrum.ext
          have h1 : ((p i.castSucc).asIdeal.map (Ideal.Quotient.mk (Ideal.span {Δ}))).comap
              (Ideal.Quotient.mk (Ideal.span {Δ})) = (p i.castSucc).asIdeal := by
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
            change (p i.castSucc).asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk (Ideal.span {Δ})) = _
            rw [Ideal.mk_ker, sup_eq_left.mpr (hle i.castSucc)]
          have h2 : ((p i.succ).asIdeal.map (Ideal.Quotient.mk (Ideal.span {Δ}))).comap
              (Ideal.Quotient.mk (Ideal.span {Δ})) = (p i.succ).asIdeal := by
            rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
            change (p i.succ).asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk (Ideal.span {Δ})) = _
            rw [Ideal.mk_ker, sup_eq_left.mpr (hle i.succ)]
          rw [← h1, ← h2, heq] }
    exact le_iSup_of_le qSer le_rfl
  · refine le_trans ?_ (le_max_left _ _)
    let P₀ := (p 0).asIdeal
    have _ : P₀.IsPrime := (p 0).isPrime
    let D := R ⧸ P₀
    have _ : IsDomain D := Ideal.Quotient.isDomain P₀
    have _ : Algebra.FiniteType k D :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P₀) Ideal.Quotient.mk_surjective
    let s : D := Ideal.Quotient.mk P₀ Δ
    have hs : s ≠ 0 := by
      intro hs0
      exact hΔ (Ideal.Quotient.eq_zero_iff_mem.mp hs0)
    have hlen_D : (p.length : WithBot ℕ∞) ≤ ringKrullDim D := by
      let qSer : LTSeries (PrimeSpectrum D) :=
        { length := p.length
          toFun := fun i =>
            ⟨(p i).asIdeal.map (Ideal.Quotient.mk P₀),
              Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
                (by rw [Ideal.mk_ker]; exact p.strictMono.monotone (Fin.zero_le i))⟩
          step := fun i => by
            change (p i.castSucc).asIdeal.map _ < (p i.succ).asIdeal.map _
            have hstep : p i.castSucc < p i.succ := p.strictMono Fin.castSucc_lt_succ
            refine lt_of_le_of_ne (Ideal.map_mono hstep.le) ?_
            intro heq
            apply ne_of_lt hstep
            apply PrimeSpectrum.ext
            have h1 : ((p i.castSucc).asIdeal.map (Ideal.Quotient.mk P₀)).comap
                (Ideal.Quotient.mk P₀) = (p i.castSucc).asIdeal := by
              rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
              change (p i.castSucc).asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk P₀) = _
              rw [Ideal.mk_ker, sup_eq_left.mpr (p.strictMono.monotone (Fin.zero_le _))]
            have h2 : ((p i.succ).asIdeal.map (Ideal.Quotient.mk P₀)).comap
                (Ideal.Quotient.mk P₀) = (p i.succ).asIdeal := by
              rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
              change (p i.succ).asIdeal ⊔ RingHom.ker (Ideal.Quotient.mk P₀) = _
              rw [Ideal.mk_ker, sup_eq_left.mpr (p.strictMono.monotone (Fin.zero_le _))]
            rw [← h1, ← h2, heq] }
      exact le_iSup_of_le qSer le_rfl
    have hD_loc : ringKrullDim D ≤ ringKrullDim (Localization.Away s) :=
      ringKrullDim_le_localization_away_of_isDomain (k := k) hs
    let compHom : R →+* Localization.Away s :=
      (algebraMap D (Localization.Away s)).comp (Ideal.Quotient.mk P₀)
    have hunit : IsUnit (compHom Δ) := IsLocalization.Away.algebraMap_isUnit s
    let locSurj : Localization.Away Δ →+* Localization.Away s :=
      IsLocalization.Away.lift Δ hunit
    have hloc_surj : Function.Surjective locSurj := by
      intro z
      obtain ⟨⟨d, ⟨u, ⟨m, hm⟩⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
      refine ⟨IsLocalization.mk' (Localization.Away Δ) r (⟨Δ ^ m, m, rfl⟩ : Submonoid.powers Δ), ?_⟩
      apply (IsLocalization.Away.algebraMap_isUnit s).pow m |>.mul_left_cancel
      have h1 : locSurj (algebraMap R (Localization.Away Δ) (Δ ^ m)) *
          locSurj (IsLocalization.mk' (Localization.Away Δ) r (⟨Δ ^ m, m, rfl⟩ : Submonoid.powers Δ)) =
          locSurj (algebraMap R (Localization.Away Δ) r) := by
        rw [← map_mul]
        congr 1
        exact IsLocalization.mk'_spec' (Localization.Away Δ) r (⟨Δ ^ m, m, rfl⟩ : Submonoid.powers Δ)
      have h2 : locSurj (algebraMap R (Localization.Away Δ) (Δ ^ m)) =
          algebraMap D (Localization.Away s) s ^ m := by
        rw [map_pow, map_pow, IsLocalization.Away.lift_eq]
        simp [compHom, s]
      have h3 : locSurj (algebraMap R (Localization.Away Δ) r) =
          algebraMap D (Localization.Away s) (Ideal.Quotient.mk P₀ r) := by
        rw [IsLocalization.Away.lift_eq]; rfl
      rw [h2, h3] at h1
      have hspec : algebraMap D (Localization.Away s) s ^ m *
          IsLocalization.mk' (Localization.Away s) (Ideal.Quotient.mk P₀ r) (⟨s ^ m, m, rfl⟩ : Submonoid.powers s) =
          algebraMap D (Localization.Away s) (Ideal.Quotient.mk P₀ r) := by
        have := IsLocalization.mk'_spec' (Localization.Away s) (Ideal.Quotient.mk P₀ r)
          (⟨s ^ m, m, rfl⟩ : Submonoid.powers s)
        simpa [map_pow] using this
      have hsub_eq : (⟨u, ⟨m, hm⟩⟩ : Submonoid.powers s) = ⟨s ^ m, m, rfl⟩ := by
        apply Subtype.ext; exact hm.symm
      rw [hsub_eq, h1, ← hspec]
    exact le_trans hlen_D (le_trans hD_loc (ringKrullDim_le_of_surjective locSurj hloc_surj))

lemma ringKrullDim_tensorProduct_le {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    {m n : ℕ} (hA : ringKrullDim A ≤ (m : WithBot ℕ∞))
    (hB : ringKrullDim B ≤ (n : WithBot ℕ∞)) :
    ringKrullDim (A ⊗[k] B) ≤ ((m + n : ℕ) : WithBot ℕ∞) := by
  by_cases hntA : Nontrivial A
  · by_cases hntB : Nontrivial B
    · obtain ⟨r, gA, hinjA, hintA⟩ := exists_integral_inj_algHom_of_fg k A
      obtain ⟨s, gB, hinjB, hintB⟩ := exists_integral_inj_algHom_of_fg k B
      have hr : r ≤ m := by
        have hdimA : ringKrullDim A = (r : WithBot ℕ∞) := by
          rw [ringKrullDim_eq_of_isIntegral_injective gA.toRingHom hinjA hintA,
            ringKrullDim_mvPolynomial_fin k r]
        rw [hdimA] at hA
        exact_mod_cast hA
      have hs : s ≤ n := by
        have hdimB : ringKrullDim B = (s : WithBot ℕ∞) := by
          rw [ringKrullDim_eq_of_isIntegral_injective gB.toRingHom hinjB hintB,
            ringKrullDim_mvPolynomial_fin k s]
        rw [hdimB] at hB
        exact_mod_cast hB
      let fMap : (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) →ₐ[k] (A ⊗[k] B) :=
        Algebra.TensorProduct.map gA gB
      have hfMap_int : fMap.toRingHom.IsIntegral := by
        let _ : Algebra (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) (A ⊗[k] B) :=
          fMap.toRingHom.toAlgebra
        intro x
        change IsIntegral (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) x
        refine TensorProduct.induction_on x isIntegral_zero ?_ (fun _ _ hx hy => hx.add hy)
        intro a b
        have ha : IsIntegral (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) (a ⊗ₜ[k] (1 : B)) := by
          obtain ⟨p, hp_mon, hp0⟩ := hintA a
          let incL_P : MvPolynomial (Fin r) k →+* (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) :=
            (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := MvPolynomial (Fin r) k)
              (B := MvPolynomial (Fin s) k)).toRingHom
          let incL_A : A →+* (A ⊗[k] B) :=
            (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := A) (B := B)).toRingHom
          refine ⟨p.map incL_P, hp_mon.map _, ?_⟩
          rw [Polynomial.eval₂_map]
          have hhom : (algebraMap (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) (A ⊗[k] B)).comp
              incL_P = incL_A.comp gA.toRingHom := by
            apply RingHom.ext; intro u
            change fMap (u ⊗ₜ[k] 1) = gA u ⊗ₜ[k] 1
            simp [fMap]
          rw [hhom, show (a ⊗ₜ[k] (1 : B)) = incL_A a from rfl,
            ← Polynomial.hom_eval₂ _ gA.toRingHom incL_A a, hp0, map_zero]
        have hb : IsIntegral (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) ((1 : A) ⊗ₜ[k] b) := by
          obtain ⟨p, hp_mon, hp0⟩ := hintB b
          let incR_P : MvPolynomial (Fin s) k →+* (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) :=
            (Algebra.TensorProduct.includeRight (R := k) (A := MvPolynomial (Fin r) k)
              (B := MvPolynomial (Fin s) k)).toRingHom
          let incR_B : B →+* (A ⊗[k] B) :=
            (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
          refine ⟨p.map incR_P, hp_mon.map _, ?_⟩
          rw [Polynomial.eval₂_map]
          have hhom : (algebraMap (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) (A ⊗[k] B)).comp
              incR_P = incR_B.comp gB.toRingHom := by
            apply RingHom.ext; intro u
            change fMap (1 ⊗ₜ[k] u) = 1 ⊗ₜ[k] gB u
            simp [fMap]
          rw [hhom, show ((1 : A) ⊗ₜ[k] b) = incR_B b from rfl,
            ← Polynomial.hom_eval₂ _ gB.toRingHom incR_B b, hp0, map_zero]
        have hmul : (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) = a ⊗ₜ[k] b := by simp
        rw [← hmul]
        exact ha.mul hb
      let eSum : MvPolynomial (Fin r ⊕ Fin s) k →ₐ[k]
          (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) :=
        MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X i ⊗ₜ[k] 1)
          (fun j => 1 ⊗ₜ[k] MvPolynomial.X j))
      have heSum_surj : Function.Surjective eSum := by
        intro z
        refine TensorProduct.induction_on z ⟨0, map_zero _⟩ ?_ ?_
        · intro p q
          have hp : ∃ u, eSum u = p ⊗ₜ[k] (1 : MvPolynomial (Fin s) k) := by
            refine ⟨MvPolynomial.rename Sum.inl p, ?_⟩
            have hcomp : eSum.comp (MvPolynomial.rename Sum.inl) =
                Algebra.TensorProduct.includeLeft := by
              apply MvPolynomial.algHom_ext; intro i; simp [eSum]
            exact AlgHom.congr_fun hcomp p
          have hq : ∃ v, eSum v = (1 : MvPolynomial (Fin r) k) ⊗ₜ[k] q := by
            refine ⟨MvPolynomial.rename Sum.inr q, ?_⟩
            have hcomp : eSum.comp (MvPolynomial.rename Sum.inr) =
                Algebra.TensorProduct.includeRight := by
              apply MvPolynomial.algHom_ext; intro j; simp [eSum]
            exact AlgHom.congr_fun hcomp q
          obtain ⟨u, hu⟩ := hp
          obtain ⟨v, hv⟩ := hq
          exact ⟨u * v, by rw [map_mul, hu, hv]; simp⟩
        · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
          exact ⟨u + v, map_add _ u v⟩
      have hdim_tp : ringKrullDim (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) ≤
          ((r + s : ℕ) : WithBot ℕ∞) := by
        calc ringKrullDim (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k)
            ≤ ringKrullDim (MvPolynomial (Fin r ⊕ Fin s) k) :=
              ringKrullDim_le_of_surjective eSum.toRingHom heSum_surj
          _ = ((r + s : ℕ) : WithBot ℕ∞) := by
              rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
                zero_add, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin,
                Fintype.card_fin]
      calc ringKrullDim (A ⊗[k] B)
          ≤ ringKrullDim (MvPolynomial (Fin r) k ⊗[k] MvPolynomial (Fin s) k) :=
            ringKrullDim_le_of_isIntegral fMap.toRingHom hfMap_int
        _ ≤ ((r + s : ℕ) : WithBot ℕ∞) := hdim_tp
        _ ≤ ((m + n : ℕ) : WithBot ℕ∞) := by exact_mod_cast Nat.add_le_add hr hs
    · have _ : Subsingleton B := not_nontrivial_iff_subsingleton.mp hntB
      have _ : Subsingleton (A ⊗[k] B) := inferInstance
      rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
  · have _ : Subsingleton A := not_nontrivial_iff_subsingleton.mp hntA
    have _ : Subsingleton (A ⊗[k] B) := inferInstance
    rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le

lemma adjoinRoot_monicPoly_injective {R : Type*} [CommRing R] {n : ℕ} (c : Fin (n + 1) → R) :
    Function.Injective (AdjoinRoot.of (monicPoly c)) := by
  intro r₁ r₂ h
  nontriviality R
  have hsub : AdjoinRoot.of (monicPoly c) (r₁ - r₂) = 0 := by rw [map_sub, h, sub_self]
  change AdjoinRoot.mk (monicPoly c) (Polynomial.C (r₁ - r₂)) = 0 at hsub
  rw [AdjoinRoot.mk_eq_zero] at hsub
  obtain ⟨Q, hQ⟩ := hsub
  have hQ0 : Q = 0 := by
    by_contra hne
    have hdeg := (monicPoly_monic c).natDegree_mul' hne
    have hPdeg : (monicPoly c).natDegree = n + 1 := by
      have hd := monicPoly_degree c
      exact Polynomial.natDegree_eq_of_degree_eq_some hd
    have hCdeg : (Polynomial.C (r₁ - r₂)).natDegree = 0 := Polynomial.natDegree_C _
    rw [← hQ, hCdeg, hPdeg] at hdeg
    omega
  rw [hQ0, mul_zero] at hQ
  exact sub_eq_zero.mp (Polynomial.C_eq_zero.mp hQ)

lemma adjoinRoot_monicPoly_isIntegral {R : Type*} [CommRing R] {n : ℕ} (c : Fin (n + 1) → R) :
    (AdjoinRoot.of (monicPoly c)).IsIntegral := by
  have hfin : Module.Finite R (AdjoinRoot (monicPoly c)) :=
    (AdjoinRoot.powerBasis' (monicPoly_monic c)).finite
  have _ : Algebra.IsIntegral R (AdjoinRoot (monicPoly c)) := Algebra.IsIntegral.of_finite R _
  exact fun x => Algebra.IsIntegral.isIntegral x

/-- Helper: if `f ∈ I` and `φ : CyclicChartRing 2 I →ₐ[K] B`, then `monicPoly c` divides
`cyclicLift a f` in `Polynomial B`. -/
lemma monicPoly_dvd_cyclicLift_of_chartHom {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    {d : ℕ} {I : Ideal (MvPolynomial (Fin (d + 1)) K)} (φ : CyclicChartRing 2 I →ₐ[K] B)
    {f : MvPolynomial (Fin (d + 1)) K} (hf : f ∈ I) :
    let c : Fin 2 → B := fun j => φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j)))
    let a : Fin d → Fin 2 → B := fun i j => φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, j))))
    monicPoly c ∣ cyclicLift (k := K) a f := by
  intro c a
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd (monicPoly_monic c)]
  have hdeg := cyclicRem_deg2_eq c (cyclicLift (k := K) a f)
  have hcoeff : ∀ r : Fin 2, (cyclicRem (k := K) c a f).coeff r = 0 := by
    intro r
    have hmem : cyclicChartEq 2 f r ∈ cyclicChartIdeal 2 I := Ideal.subset_span ⟨f, hf, r, rfl⟩
    have hcomp : φ.comp (Ideal.Quotient.mkₐ K (cyclicChartIdeal 2 I)) =
        MvPolynomial.aeval (Sum.elim c (Function.uncurry a)) := by
      apply MvPolynomial.algHom_ext
      rintro (j | ⟨i, j⟩) <;> simp [c, a]
    rw [← aeval_cyclicChartEq (k := K) c a f r, ← AlgHom.congr_fun hcomp]
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
  have hc0 : ((cyclicLift (k := K) a f) %ₘ monicPoly c).coeff 0 = 0 := hcoeff 0
  have hc1 : ((cyclicLift (k := K) a f) %ₘ monicPoly c).coeff 1 = 0 := hcoeff 1
  rw [hdeg, hc0, hc1]; simp

/-- Helper: if `x ∈ R₁` is a root of the quadratic `monicPoly ![v₁, u₁]` coming from a chart
homomorphism `toR₁`, then every `f ∈ I` vanishes at `(x, a₁ 0 * x + b₁ 0, ...)`. -/
lemma aeval_root_vanish_of_chartHom {K R₁ : Type*} [CommRing K] [CommRing R₁] [Algebra K R₁]
    {d : ℕ} {I : Ideal (MvPolynomial (Fin (d + 1)) K)}
    (toR₁ : CyclicChartRing 2 I →ₐ[K] R₁) (x : R₁)
    (hroot : Polynomial.eval x
      (monicPoly (fun j : Fin 2 => toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j))))) = 0) :
    ∀ f ∈ I, MvPolynomial.aeval (Fin.cons x (fun i : Fin d =>
      toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 1)))) * x +
      toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 0)))))) f = 0 := by
  intro f hf
  have hdvd := monicPoly_dvd_cyclicLift_of_chartHom toR₁ hf
  dsimp only at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have hev := congr_arg (Polynomial.eval x) hQ
  rw [Polynomial.eval_mul, hroot, zero_mul] at hev
  let p : Fin (d + 1) → R₁ := Fin.cons x (fun i : Fin d =>
    toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 1)))) * x +
    toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 0)))))
  have hcomp : ((Polynomial.aeval x).restrictScalars K).comp
      (cyclicLift (k := K) (fun i j => toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, j)))))) =
      MvPolynomial.aeval p := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [cyclicLift, p]
    · simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', cyclicLift, MvPolynomial.aeval_X,
        Fin.cases_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one,
        pow_one, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self,
        RingHom.id_apply, p, Fin.cons_succ]
      ring
  rw [← AlgHom.congr_fun hcomp f]
  exact hev

/-- Abstract Krull-dimension bound for a `K`-algebra `R₁` generated by images of two maps
`φp, φq : S →ₐ[K] R₁` together with `(φp x₀ - φq x₀)⁻¹`. Keeping `S` and `R₁` opaque keeps
kernel typechecking of `Localization.Away` over `S ⊗[K] S` instantaneous. -/
lemma ringKrullDim_away_of_lift_surj {K S R₁ : Type*} [Field K] [CommRing S] [Algebra K S]
    [Algebra.FiniteType K S] [CommRing R₁] [Algebra K R₁]
    (hS : ringKrullDim S ≤ 2) (φp φq : S →ₐ[K] R₁) (x₀ : S)
    (hunit : IsUnit (φp x₀ - φq x₀))
    (hsurj : ∀ (rg : Subring R₁),
      (∀ s : S, φp s ∈ rg) → (∀ s : S, φq s ∈ rg) →
      (∃ y ∈ rg, y * (φp x₀ - φq x₀) = 1) → ∀ z : R₁, z ∈ rg) :
    ringKrullDim R₁ ≤ 4 := by
  let Ψ : (S ⊗[K] S) →ₐ[K] R₁ := Algebra.TensorProduct.lift φp φq (fun _ _ => Commute.all _ _)
  let diffX : S ⊗[K] S := x₀ ⊗ₜ[K] 1 - 1 ⊗ₜ[K] x₀
  have hΨ_diff : Ψ diffX = φp x₀ - φq x₀ := by
    change Ψ (x₀ ⊗ₜ[K] 1 - 1 ⊗ₜ[K] x₀) = φp x₀ - φq x₀
    rw [map_sub, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      map_one, map_one, mul_one, one_mul]
  have hΨ_unit : IsUnit (Ψ.toRingHom diffX) := by
    change IsUnit (Ψ diffX); rw [hΨ_diff]; exact hunit
  let Ψloc : Localization.Away diffX →+* R₁ :=
    IsLocalization.Away.lift (S := Localization.Away diffX) (g := Ψ.toRingHom) diffX hΨ_unit
  have hΨloc_eq : ∀ z : S ⊗[K] S,
      Ψloc (algebraMap (S ⊗[K] S) (Localization.Away diffX) z) = Ψ z := fun z =>
    IsLocalization.Away.lift_eq (S := Localization.Away diffX) (g := Ψ.toRingHom) diffX hΨ_unit z
  have hΨloc_surj : Function.Surjective Ψloc := by
    let rg : Subring R₁ := Ψloc.range
    have hmem_im : ∀ z : S ⊗[K] S, Ψ z ∈ rg := fun z =>
      ⟨algebraMap (S ⊗[K] S) (Localization.Away diffX) z, hΨloc_eq z⟩
    have hp_mem : ∀ s : S, φp s ∈ rg := fun s => by
      have h := hmem_im (s ⊗ₜ[K] 1)
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one] at h
      exact h
    have hq_mem : ∀ s : S, φq s ∈ rg := fun s => by
      have h := hmem_im (1 ⊗ₜ[K] s)
      rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at h
      exact h
    have hinv_mem : ∃ y ∈ rg, y * (φp x₀ - φq x₀) = 1 := by
      let u : Submonoid.powers diffX := ⟨diffX, 1, pow_one _⟩
      refine ⟨Ψloc (IsLocalization.mk' (Localization.Away diffX) 1 u), ⟨_, rfl⟩, ?_⟩
      rw [← hΨ_diff, ← hΨloc_eq diffX, ← map_mul, mul_comm]
      have hspec := IsLocalization.mk'_spec' (Localization.Away diffX) 1 u
      change Ψloc (algebraMap (S ⊗[K] S) (Localization.Away diffX) u.1 *
        IsLocalization.mk' (Localization.Away diffX) 1 u) = 1
      rw [hspec, map_one, map_one]
    exact hsurj rg hp_mem hq_mem hinv_mem
  calc ringKrullDim R₁
      ≤ ringKrullDim (Localization.Away diffX) := ringKrullDim_le_of_surjective Ψloc hΨloc_surj
    _ ≤ ringKrullDim (S ⊗[K] S) := ringKrullDim_localization_le (Submonoid.powers diffX) _
    _ ≤ ((2 + 2 : ℕ) : WithBot ℕ∞) := ringKrullDim_tensorProduct_le hS hS
    _ = 4 := by norm_num

/-- Abstract helper for Stratum 1: bounds `ringKrullDim R₁ ≤ 4` for an opaque `K`-algebra `R₁`
adjoining a root of the quadratic over the open discriminant stratum. -/
lemma ringKrullDim_away_disc_aux {K R₁ : Type*} [Field K] [CommRing R₁] [Algebra K R₁] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K))
    (hS : ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ I) ≤ 2)
    (toR₁ : CyclicChartRing 2 I →ₐ[K] R₁) (t : R₁)
    (ht_eq : t ^ 2 +
      toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1))) * t +
      toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0))) = 0)
    (hΔ_unit : IsUnit (toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1))) ^ 2 -
      4 * toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0)))))
    (hgen : ∀ (rg : Subring R₁),
      (∀ x : CyclicChartRing 2 I, toR₁ x ∈ rg) →
      t ∈ rg →
      (∃ y ∈ rg, y * (toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1))) ^ 2 -
        4 * toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0)))) = 1) →
      ∀ z : R₁, z ∈ rg) :
    ringKrullDim R₁ ≤ 4 := by
  let v₁ : R₁ := toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0)))
  let u₁ : R₁ := toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1)))
  let b₁ : Fin d → R₁ := fun i => toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 0))))
  let a₁ : Fin d → R₁ := fun i => toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 1))))
  let p : Fin (d + 1) → R₁ := Fin.cons t (fun i => a₁ i * t + b₁ i)
  let q : Fin (d + 1) → R₁ := Fin.cons (-u₁ - t) (fun i => a₁ i * (-u₁ - t) + b₁ i)
  have hpq_diff_sq : (p 0 - q 0) ^ 2 = u₁ ^ 2 - 4 * v₁ := by
    simp only [p, q, Fin.cons_zero]
    linear_combination 4 * ht_eq
  have hpq_unit : IsUnit (p 0 - q 0) := by
    have hΔu : IsUnit ((p 0 - q 0) ^ 2) := by rw [hpq_diff_sq]; exact hΔ_unit
    rw [pow_two] at hΔu
    exact isUnit_of_mul_isUnit_left hΔu
  have hroot_p : Polynomial.eval t
      (monicPoly (fun j : Fin 2 => toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j))))) = 0 := by
    simp only [monicPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one,
      pow_one, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    change t ^ 2 + (v₁ + u₁ * t) = 0
    linear_combination ht_eq
  have hroot_q : Polynomial.eval (-u₁ - t)
      (monicPoly (fun j : Fin 2 => toR₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j))))) = 0 := by
    simp only [monicPoly, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one,
      pow_one, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    change (-u₁ - t) ^ 2 + (v₁ + u₁ * (-u₁ - t)) = 0
    linear_combination ht_eq
  have hvanish_p : ∀ f ∈ I, MvPolynomial.aeval p f = 0 :=
    aeval_root_vanish_of_chartHom toR₁ t hroot_p
  have hvanish_q : ∀ f ∈ I, MvPolynomial.aeval q f = 0 :=
    aeval_root_vanish_of_chartHom toR₁ (-u₁ - t) hroot_q
  let S := MvPolynomial (Fin (d + 1)) K ⧸ I
  have _ : Algebra.FiniteType K S :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  let φp : S →ₐ[K] R₁ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval p) hvanish_p
  let φq : S →ₐ[K] R₁ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval q) hvanish_q
  let x₀ : S := Ideal.Quotient.mk I (MvPolynomial.X 0)
  have hφp_X : ∀ j : Fin (d + 1), φp (Ideal.Quotient.mk I (MvPolynomial.X j)) = p j := fun j => by
    change MvPolynomial.aeval p (MvPolynomial.X j) = p j; simp
  have hφq_X : ∀ j : Fin (d + 1), φq (Ideal.Quotient.mk I (MvPolynomial.X j)) = q j := fun j => by
    change MvPolynomial.aeval q (MvPolynomial.X j) = q j; simp
  have hunit_x₀ : IsUnit (φp x₀ - φq x₀) := by
    rw [hφp_X 0, hφq_X 0]; exact hpq_unit
  refine ringKrullDim_away_of_lift_surj hS φp φq x₀ hunit_x₀ ?_
  intro rg hφp_mem hφq_mem ⟨invDiff, hinvDiff_mem, hinvDiff⟩
  rw [hφp_X 0, hφq_X 0] at hinvDiff
  have hK_mem : ∀ r : K, algebraMap K R₁ r ∈ rg := fun r => by
    have h := hφp_mem (algebraMap K S r)
    rw [φp.commutes] at h
    exact h
  have hp_mem : ∀ j : Fin (d + 1), p j ∈ rg := fun j => by
    rw [← hφp_X j]; exact hφp_mem _
  have hq_mem : ∀ j : Fin (d + 1), q j ∈ rg := fun j => by
    rw [← hφq_X j]; exact hφq_mem _
  have ht_mem : t ∈ rg := by simpa [p] using hp_mem 0
  have hu_mem : u₁ ∈ rg := by
    have : u₁ = -(p 0 + q 0) := by simp [p, q]
    rw [this]; exact neg_mem (add_mem (hp_mem 0) (hq_mem 0))
  have hv_mem : v₁ ∈ rg := by
    have : v₁ = p 0 * q 0 := by simp [p, q]; linear_combination ht_eq
    rw [this]; exact mul_mem (hp_mem 0) (hq_mem 0)
  have ha_mem : ∀ i : Fin d, a₁ i ∈ rg := fun i => by
    have h : a₁ i = invDiff * (p i.succ - q i.succ) := by
      have hsub : p i.succ - q i.succ = (p 0 - q 0) * a₁ i := by simp [p, q]; ring
      rw [hsub, ← mul_assoc, hinvDiff, one_mul]
    rw [h]
    exact mul_mem hinvDiff_mem (sub_mem (hp_mem i.succ) (hq_mem i.succ))
  have hb_mem : ∀ i : Fin d, b₁ i ∈ rg := fun i => by
    have h : b₁ i = p i.succ - a₁ i * p 0 := by simp [p]
    rw [h]
    exact sub_mem (hp_mem i.succ) (mul_mem (ha_mem i) (hp_mem 0))
  have hA_mem : ∀ x : CyclicChartRing 2 I, toR₁ x ∈ rg := by
    intro x
    obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction poly using MvPolynomial.induction_on with
    | C r =>
      have hC : toR₁ (Ideal.Quotient.mk _ (MvPolynomial.C r)) = algebraMap K R₁ r := by
        change toR₁ (algebraMap K (CyclicChartRing 2 I) r) = _; exact toR₁.commutes r
      rw [hC]; exact hK_mem r
    | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
    | mul_X f var hf =>
      rw [map_mul, map_mul]
      refine mul_mem hf ?_
      rcases var with (j | ⟨i, j⟩)
      · fin_cases j
        · exact hv_mem
        · exact hu_mem
      · fin_cases j
        · exact hb_mem i
        · exact ha_mem i
  have hΔinv : ∃ y ∈ rg, y * (u₁ ^ 2 - 4 * v₁) = 1 := by
    refine ⟨invDiff ^ 2, pow_mem hinvDiff_mem 2, ?_⟩
    rw [← hpq_diff_sq]
    calc invDiff ^ 2 * (p 0 - q 0) ^ 2 = (invDiff * (p 0 - q 0)) ^ 2 := by ring
      _ = 1 := by rw [hinvDiff, one_pow]
  exact hgen rg hA_mem ht_mem hΔinv

/-- Stratum 1 helper: Krull dimension of `Localization.Away Δ` is at most 4. -/
lemma ringKrullDim_cyclicChart_away_disc_le_four {K : Type*} [Field K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K))
    (hS : ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ I) ≤ 2) :
    let A := CyclicChartRing 2 I
    let vA : A := Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0))
    let uA : A := Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1))
    ringKrullDim (Localization.Away (uA ^ 2 - 4 * vA)) ≤ 4 := by
  intro A vA uA
  let Δ : A := uA ^ 2 - 4 * vA
  let R₀ := Localization.Away Δ
  let toR₀ : A →ₐ[K] R₀ := IsScalarTower.toAlgHom K A R₀
  let c₀ : Fin 2 → R₀ := fun j => toR₀ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j)))
  let P₀ := monicPoly c₀
  let R₁ := AdjoinRoot P₀
  let _ : Algebra K R₁ := ((AdjoinRoot.of P₀).comp toR₀.toRingHom).comp (algebraMap K A) |>.toAlgebra
  let toR₁ : A →ₐ[K] R₁ :=
    { (AdjoinRoot.of P₀).comp toR₀.toRingHom with
      commutes' := fun _ => rfl }
  have hdim01 : ringKrullDim R₀ = ringKrullDim R₁ :=
    (ringKrullDim_eq_of_isIntegral_injective (AdjoinRoot.of P₀)
      (adjoinRoot_monicPoly_injective c₀) (adjoinRoot_monicPoly_isIntegral c₀)).symm
  rw [hdim01]
  let t : R₁ := AdjoinRoot.root P₀
  have ht_eq : t ^ 2 + toR₁ uA * t + toR₁ vA = 0 := by
    have hP_eq : P₀ = Polynomial.X ^ 2 + Polynomial.C (c₀ 0) + Polynomial.C (c₀ 1) * Polynomial.X := by
      simp [P₀, monicPoly, Fin.sum_univ_two, add_assoc]
    have hroot : Polynomial.eval₂ (AdjoinRoot.of P₀) t
        (Polynomial.X ^ 2 + Polynomial.C (c₀ 0) + Polynomial.C (c₀ 1) * Polynomial.X) = 0 := by
      rw [← hP_eq]; exact AdjoinRoot.eval₂_root P₀
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at hroot
    change t ^ 2 + toR₁ vA + toR₁ uA * t = 0 at hroot
    linear_combination hroot
  have hΔ_eq : toR₁ Δ = toR₁ uA ^ 2 - 4 * toR₁ vA := by simp [Δ, map_ofNat]
  have hΔ_unit : IsUnit (toR₁ uA ^ 2 - 4 * toR₁ vA) := by
    rw [← hΔ_eq]
    exact (IsLocalization.Away.algebraMap_isUnit Δ).map (AdjoinRoot.of P₀)
  refine ringKrullDim_away_disc_aux I hS toR₁ t ht_eq hΔ_unit ?_
  intro rg hA_mem ht_mem ⟨y₀, hy₀_mem, hy₀_inv⟩ z
  have hΔinv_eq : AdjoinRoot.of P₀ (IsLocalization.mk' R₀ 1 (⟨Δ, 1, pow_one _⟩ : Submonoid.powers Δ)) = y₀ := by
    apply hΔ_unit.mul_right_cancel
    rw [hy₀_inv, ← hΔ_eq]
    have hspec := IsLocalization.mk'_spec' R₀ 1 (⟨Δ, 1, pow_one _⟩ : Submonoid.powers Δ)
    change AdjoinRoot.of P₀ _ * AdjoinRoot.of P₀ (algebraMap A R₀ Δ) = 1
    rw [← map_mul, mul_comm, hspec, map_one, map_one]
  have hΔinv_mem : AdjoinRoot.of P₀ (IsLocalization.mk' R₀ 1 (⟨Δ, 1, pow_one _⟩ : Submonoid.powers Δ)) ∈ rg := by
    rw [hΔinv_eq]; exact hy₀_mem
  have hR₀_mem : ∀ y : R₀, AdjoinRoot.of P₀ y ∈ rg := by
    intro y
    obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers Δ) y
    dsimp only
    obtain ⟨m, hm⟩ := u.2
    have hmk : IsLocalization.mk' R₀ x u =
        algebraMap A R₀ x * (IsLocalization.mk' R₀ 1 (⟨Δ, 1, pow_one _⟩ : Submonoid.powers Δ)) ^ m := by
      apply (IsLocalization.Away.algebraMap_isUnit Δ).pow m |>.mul_left_cancel
      have hsub_eq : u = ⟨Δ ^ m, m, rfl⟩ := Subtype.ext hm.symm
      rw [hsub_eq]
      have hspec1 := IsLocalization.mk'_spec' R₀ x (⟨Δ ^ m, m, rfl⟩ : Submonoid.powers Δ)
      have hspec2 := IsLocalization.mk'_spec' R₀ 1 (⟨Δ, 1, pow_one _⟩ : Submonoid.powers Δ)
      have hpow : (algebraMap A R₀ Δ) ^ m *
          (IsLocalization.mk' R₀ 1 (⟨Δ, 1, pow_one _⟩ : Submonoid.powers Δ)) ^ m = 1 := by
        rw [← mul_pow]; simpa [map_one] using congr_arg (· ^ m) hspec2
      calc (algebraMap A R₀ Δ) ^ m * IsLocalization.mk' R₀ x (⟨Δ ^ m, m, rfl⟩ : Submonoid.powers Δ)
          = algebraMap A R₀ (Δ ^ m) * IsLocalization.mk' R₀ x (⟨Δ ^ m, m, rfl⟩ : Submonoid.powers Δ) := by rw [map_pow]
        _ = algebraMap A R₀ x := hspec1
        _ = algebraMap A R₀ x * 1 := (mul_one _).symm
        _ = algebraMap A R₀ x * ((algebraMap A R₀ Δ) ^ m *
              (IsLocalization.mk' R₀ 1 (⟨Δ, 1, pow_one _⟩ : Submonoid.powers Δ)) ^ m) := by rw [hpow]
        _ = (algebraMap A R₀ Δ) ^ m * (algebraMap A R₀ x *
              (IsLocalization.mk' R₀ 1 (⟨Δ, 1, pow_one _⟩ : Submonoid.powers Δ)) ^ m) := by ring
    rw [hmk, map_mul, map_pow]
    exact mul_mem (hA_mem x) (pow_mem hΔinv_mem m)
  obtain ⟨poly, rfl⟩ := AdjoinRoot.mk_surjective z
  induction poly using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial k y =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    exact mul_mem (hR₀_mem y) (pow_mem ht_mem k)

/-- Abstract helper for Stratum 2: bounds `ringKrullDim B ≤ 4` for an opaque `K`-algebra `B`
with a double root `r` of the quadratic. -/
lemma ringKrullDim_quotient_disc_aux {K B : Type*} [Field K] [CommRing B] [Algebra K B] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K))
    (hT : ringKrullDim (AffineTangentBundleRing I) ≤ 4)
    (toB : CyclicChartRing 2 I →ₐ[K] B) (r : B)
    (h2ru : 2 * r + toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1))) = 0)
    (hr_eq : r ^ 2 +
      toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1))) * r +
      toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0))) = 0)
    (hgen : ∀ (rg : Subring B),
      (∀ x : CyclicChartRing 2 I, toB x ∈ rg) → r ∈ rg → ∀ z : B, z ∈ rg) :
    ringKrullDim B ≤ 4 := by
  let vB : B := toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0)))
  let uB : B := toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1)))
  let bB : Fin d → B := fun i => toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 0))))
  let aB : Fin d → B := fun i => toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 1))))
  let p : Fin (d + 1) → B := Fin.cons r (fun i => aB i * r + bB i)
  let dirB : Fin (d + 1) → B := Fin.cons 1 aB
  let evDual : Polynomial B →+* DualNumber B :=
    Polynomial.eval₂RingHom (TrivSqZeroExt.inlHom B B) (TrivSqZeroExt.inl r + TrivSqZeroExt.inr 1)
  have hevDual_C : ∀ x : B, evDual (Polynomial.C x) = TrivSqZeroExt.inl x := fun x => by
    change Polynomial.eval₂ (TrivSqZeroExt.inlHom B B) _ (Polynomial.C x) = _
    simp
  have hevDual_X : evDual Polynomial.X = TrivSqZeroExt.inl r + TrivSqZeroExt.inr 1 := by
    change Polynomial.eval₂ (TrivSqZeroExt.inlHom B B) _ Polynomial.X = _
    simp
  have hevDual_P : evDual (monicPoly ![vB, uB]) = 0 := by
    have hP_eq : monicPoly ![vB, uB] =
        Polynomial.X ^ 2 + Polynomial.C vB + Polynomial.C uB * Polynomial.X := by
      simp [monicPoly, Fin.sum_univ_two, add_assoc]
    rw [hP_eq, map_add, map_add, map_pow, map_mul, hevDual_X, hevDual_C, hevDual_C]
    ext
    · simp only [fst_add, fst_mul, fst_inl, fst_inr, pow_two, add_zero, fst_zero]
      linear_combination hr_eq
    · simp only [snd_add, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, snd_inl, snd_inr,
        pow_two, add_zero, zero_add, mul_one, one_mul, snd_zero]
      linear_combination h2ru
  have hvanish_tan : ∀ f ∈ I,
      MvPolynomial.aeval p f = 0 ∧
      MvPolynomial.aeval p (MvPolynomial.pderiv 0 f) +
        ∑ i : Fin d, MvPolynomial.aeval p (MvPolynomial.pderiv i.succ f) * aB i = 0 := by
    intro f hf
    have hdvd := monicPoly_dvd_cyclicLift_of_chartHom toB hf
    dsimp only at hdvd
    have hceq : (fun j : Fin 2 => toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j)))) = ![vB, uB] := by
      ext j; fin_cases j <;> rfl
    rw [hceq] at hdvd
    obtain ⟨Q, hQ⟩ := hdvd
    have hev0 : evDual (cyclicLift (k := K) (fun i j => toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, j))))) f) = 0 := by
      rw [hQ, map_mul, hevDual_P, zero_mul]
    have hcomp : evDual.comp (cyclicLift (k := K) (fun i j => toB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, j)))))).toRingHom =
        (MvPolynomial.aeval (fun j => (TrivSqZeroExt.inl (p j) + TrivSqZeroExt.inr (dirB j) : DualNumber B))).toRingHom.comp
          (MvPolynomial.map (algebraMap K B)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          cyclicLift, MvPolynomial.aeval_C, MvPolynomial.map_C, Polynomial.algebraMap_apply,
          hevDual_C]
        rfl
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [cyclicLift, hevDual_X, p, dirB]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            cyclicLift, MvPolynomial.aeval_X, MvPolynomial.map_X, Fin.cases_succ,
            Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one, pow_one,
            map_add, map_mul, hevDual_C, hevDual_X, p, dirB, Fin.cons_succ]
          change inl (bB i) + inl (aB i) * (inl r + inr 1) = inl (aB i * r + bB i) + inr (aB i)
          ext
          · simp only [fst_add, fst_mul, fst_inl, fst_inr, add_zero]; ring
          · simp only [snd_add, DualNumber.snd_mul, fst_add, fst_inl, fst_inr, snd_inl, snd_inr,
              add_zero, zero_add, zero_mul, mul_one]
    have hev_map := RingHom.congr_fun hcomp f
    dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hev_map
    rw [hev0] at hev_map
    rw [aeval_dualNumber p dirB (MvPolynomial.map (algebraMap K B) f)] at hev_map
    have heval_map : ∀ g : MvPolynomial (Fin (d + 1)) K,
        MvPolynomial.eval p (MvPolynomial.map (algebraMap K B) g) = MvPolynomial.aeval p g := fun g => by
      rw [MvPolynomial.eval_map]; rfl
    refine ⟨?_, ?_⟩
    · have hfst := congr_arg TrivSqZeroExt.fst hev_map
      simpa [heval_map] using hfst.symm
    · have hsnd := congr_arg TrivSqZeroExt.snd hev_map
      simp only [snd_zero, snd_add, snd_inl, snd_inr, zero_add, differentialAt, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.sum_univ_succ, dirB, Fin.cons_zero, Fin.cons_succ, mul_one,
        MvPolynomial.pderiv_map, heval_map] at hsnd
      exact hsnd.symm
  let ΘP : MvPolynomial (Fin (d + 1) ⊕ Fin d) K →ₐ[K] B :=
    MvPolynomial.aeval (Sum.elim p aB)
  have hΘP_inl : ∀ g : MvPolynomial (Fin (d + 1)) K,
      ΘP (MvPolynomial.rename Sum.inl g) = MvPolynomial.aeval p g := by
    have hcomp : ΘP.comp (MvPolynomial.rename Sum.inl) = MvPolynomial.aeval p := by
      apply MvPolynomial.algHom_ext; intro j; simp [ΘP]
    exact fun g => AlgHom.congr_fun hcomp g
  have hΘ_ker : affineTangentBundleIdeal I ≤ RingHom.ker ΘP.toRingHom := by
    rw [affineTangentBundleIdeal, Ideal.span_le]
    rintro g (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        hΘP_inl f]
      exact (hvanish_tan f hf).1
    · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      simp only [map_add, map_sum, map_mul, hΘP_inl]
      have hXr : ∀ i : Fin d, ΘP (MvPolynomial.X (Sum.inr i)) = aB i := fun i => by simp [ΘP]
      simp only [hXr]
      exact (hvanish_tan f hf).2
  let Θ : AffineTangentBundleRing I →ₐ[K] B := Ideal.Quotient.liftₐ _ ΘP hΘ_ker
  have hΘ_surj : Function.Surjective Θ := by
    let rg : Subring B := Θ.toRingHom.range
    have hK_mem : ∀ c : K, algebraMap K B c ∈ rg := fun c =>
      ⟨algebraMap K _ c, Θ.commutes c⟩
    have hp_mem : ∀ j : Fin (d + 1), p j ∈ rg := fun j =>
      ⟨Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j)), by
        change ΘP (MvPolynomial.X (Sum.inl j)) = p j; simp [ΘP]⟩
    have ha_mem : ∀ i : Fin d, aB i ∈ rg := fun i =>
      ⟨Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr i)), by
        change ΘP (MvPolynomial.X (Sum.inr i)) = aB i; simp [ΘP]⟩
    have hr_mem : r ∈ rg := by simpa [p] using hp_mem 0
    have hu_mem : uB ∈ rg := by
      have h : uB = -(r + r) := by linear_combination h2ru
      rw [h]; exact neg_mem (add_mem hr_mem hr_mem)
    have hv_mem : vB ∈ rg := by
      have h : vB = r ^ 2 := by linear_combination hr_eq - r * h2ru
      rw [h]; exact pow_mem hr_mem 2
    have hb_mem : ∀ i : Fin d, bB i ∈ rg := fun i => by
      have h : bB i = p i.succ - aB i * r := by simp [p]
      rw [h]; exact sub_mem (hp_mem i.succ) (mul_mem (ha_mem i) hr_mem)
    have hA_mem : ∀ x : CyclicChartRing 2 I, toB x ∈ rg := by
      intro x
      obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction poly using MvPolynomial.induction_on with
      | C c =>
        have hC : toB (Ideal.Quotient.mk _ (MvPolynomial.C c)) = algebraMap K B c := by
          change toB (algebraMap K (CyclicChartRing 2 I) c) = _; exact toB.commutes c
        rw [hC]; exact hK_mem c
      | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
      | mul_X f var hf =>
        rw [map_mul, map_mul]
        refine mul_mem hf ?_
        rcases var with (j | ⟨i, j⟩)
        · fin_cases j
          · exact hv_mem
          · exact hu_mem
        · fin_cases j
          · exact hb_mem i
          · exact ha_mem i
    exact hgen rg hA_mem hr_mem
  exact le_trans (ringKrullDim_le_of_surjective Θ.toRingHom hΘ_surj) hT

/-- Stratum 2 helper: Krull dimension of `CyclicChartRing 2 I ⧸ Ideal.span {Δ}` is at most 4. -/
lemma ringKrullDim_cyclicChart_quotient_disc_le_four {K : Type*} [Field K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K))
    (hT : ringKrullDim (AffineTangentBundleRing I) ≤ 4) :
    let A := CyclicChartRing 2 I
    let vA : A := Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0))
    let uA : A := Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1))
    ringKrullDim (A ⧸ Ideal.span {uA ^ 2 - 4 * vA}) ≤ 4 := by
  intro A vA uA
  let Δ : A := uA ^ 2 - 4 * vA
  let Ac := A ⧸ Ideal.span {Δ}
  let toAc : A →ₐ[K] Ac := Ideal.Quotient.mkₐ K (Ideal.span {Δ})
  let cc : Fin 2 → Ac := fun j => toAc (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j)))
  let Pc := monicPoly cc
  let A₁ := AdjoinRoot Pc
  let _ : Algebra K A₁ := ((AdjoinRoot.of Pc).comp toAc.toRingHom).comp (algebraMap K A) |>.toAlgebra
  let toA₁ : A →ₐ[K] A₁ :=
    { (AdjoinRoot.of Pc).comp toAc.toRingHom with
      commutes' := fun _ => rfl }
  have hdim_c1 : ringKrullDim Ac = ringKrullDim A₁ :=
    (ringKrullDim_eq_of_isIntegral_injective (AdjoinRoot.of Pc)
      (adjoinRoot_monicPoly_injective cc) (adjoinRoot_monicPoly_isIntegral cc)).symm
  let t : A₁ := AdjoinRoot.root Pc
  let u₁ : A₁ := toA₁ uA
  let v₁ : A₁ := toA₁ vA
  have ht_eq : t ^ 2 + u₁ * t + v₁ = 0 := by
    have hP_eq : Pc = Polynomial.X ^ 2 + Polynomial.C (cc 0) + Polynomial.C (cc 1) * Polynomial.X := by
      simp [Pc, monicPoly, Fin.sum_univ_two, add_assoc]
    have hroot : Polynomial.eval₂ (AdjoinRoot.of Pc) t
        (Polynomial.X ^ 2 + Polynomial.C (cc 0) + Polynomial.C (cc 1) * Polynomial.X) = 0 := by
      rw [← hP_eq]; exact AdjoinRoot.eval₂_root Pc
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X] at hroot
    change t ^ 2 + v₁ + u₁ * t = 0 at hroot
    linear_combination hroot
  have hnilp : (2 * t + u₁) ^ 2 = 0 := by
    have hΔ0 : toA₁ Δ = 0 := by
      have hmk0 : Ideal.Quotient.mk (Ideal.span {Δ}) Δ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton Δ))
      change AdjoinRoot.of Pc (Ideal.Quotient.mk (Ideal.span {Δ}) Δ) = 0
      rw [hmk0, map_zero]
    have hΔ_eq : toA₁ Δ = u₁ ^ 2 - 4 * v₁ := by simp [Δ, u₁, v₁, map_ofNat]
    linear_combination 4 * ht_eq + hΔ0 - hΔ_eq
  let Jnil : Ideal A₁ := Ideal.span {2 * t + u₁}
  have hJnil : ∀ x ∈ Jnil, IsNilpotent x := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    exact ⟨2, by rw [mul_pow, hnilp, zero_mul]⟩
  let B := A₁ ⧸ Jnil
  have hdim_1B : ringKrullDim B = ringKrullDim A₁ := ringKrullDim_quotient_of_isNilpotent Jnil hJnil
  rw [hdim_c1, ← hdim_1B]
  let toB : A →ₐ[K] B := (Ideal.Quotient.mkₐ K Jnil).comp toA₁
  let r : B := Ideal.Quotient.mk Jnil t
  have h2ru : 2 * r + toB uA = 0 := by
    have h : Ideal.Quotient.mk Jnil (2 * t + u₁) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (2 * t + u₁)))
    rw [map_add, map_mul, map_ofNat] at h
    exact h
  have hr_eq : r ^ 2 + toB uA * r + toB vA = 0 := by
    have h := congr_arg (Ideal.Quotient.mk Jnil) ht_eq
    rw [map_add, map_add, map_pow, map_mul, map_zero] at h
    exact h
  refine ringKrullDim_quotient_disc_aux I hT toB r h2ru hr_eq ?_
  intro rg hA_mem hr_mem z
  obtain ⟨z₁, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨poly, rfl⟩ := AdjoinRoot.mk_surjective z₁
  induction poly using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
  | monomial k y =>
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
      map_mul, map_pow]
    exact mul_mem (hA_mem x) (pow_mem hr_mem k)

/-- Part 4: Geometric Krull-dimension bound for reduced pure surfaces. -/
lemma ringKrullDim_cyclicChart_le_four {K : Type*} [Field K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K))
    (hS : ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ I) ≤ 2)
    (hT : ringKrullDim (AffineTangentBundleRing I) ≤ 4) :
    ringKrullDim (CyclicChartRing 2 I) ≤ 4 := by
  let A := CyclicChartRing 2 I
  have _ : Algebra.FiniteType K A :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  let vA : A := Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 0))
  let uA : A := Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl 1))
  exact le_trans (ringKrullDim_le_max_away_quotient (k := K) (uA ^ 2 - 4 * vA))
    (max_le (ringKrullDim_cyclicChart_away_disc_le_four I hS)
      (ringKrullDim_cyclicChart_quotient_disc_le_four I hT))

end Section4

-- ============================================================================
-- SECTION 5: Complete singularity classification for hypersurface surfaces
-- ============================================================================

section Section5

/-- Universal ring isomorphism `(R ⧸ J)_{qM} ≃+* R_M ⧸ J · R_M` when `qM.comap mk = M`. -/
noncomputable def localization_quotient_ringEquiv {R : Type*} [CommRing R]
    (J M : Ideal R) [M.IsPrime] (qM : Ideal (R ⧸ J)) [qM.IsPrime]
    (hqM : qM.comap (Ideal.Quotient.mk J) = M) :
    Localization.AtPrime qM ≃+*
      (Localization.AtPrime M ⧸ J.map (algebraMap R (Localization.AtPrime M))) := by
  let J_M : Ideal (Localization.AtPrime M) := J.map (algebraMap R (Localization.AtPrime M))
  let f₀ : R ⧸ J →+* Localization.AtPrime M ⧸ J_M :=
    Ideal.Quotient.lift J ((Ideal.Quotient.mk J_M).comp (algebraMap R (Localization.AtPrime M)))
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
  have hf₀_unit : ∀ y : qM.primeCompl, IsUnit (f₀ y.1) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hxM : x ∈ M.primeCompl := by
      intro hx
      apply hy
      change x ∈ qM.comap (Ideal.Quotient.mk J)
      rw [hqM]; exact hx
    have hu : IsUnit (algebraMap R (Localization.AtPrime M) x) :=
      IsLocalization.map_units (Localization.AtPrime M) ⟨x, hxM⟩
    change IsUnit (Ideal.Quotient.mk J_M (algebraMap R (Localization.AtPrime M) x))
    exact hu.map (Ideal.Quotient.mk J_M)
  let fwd : Localization.AtPrime qM →+* Localization.AtPrime M ⧸ J_M :=
    IsLocalization.lift (M := qM.primeCompl) (g := f₀) hf₀_unit
  let g₀ : R →+* Localization.AtPrime qM :=
    (algebraMap (R ⧸ J) (Localization.AtPrime qM)).comp (Ideal.Quotient.mk J)
  have hg₀_unit : ∀ x : M.primeCompl, IsUnit (g₀ x.1) := by
    rintro ⟨x, hx⟩
    have hxq : Ideal.Quotient.mk J x ∈ qM.primeCompl := by
      intro hmem
      apply hx
      rw [← hqM]
      exact hmem
    exact IsLocalization.map_units (Localization.AtPrime qM) ⟨Ideal.Quotient.mk J x, hxq⟩
  let bwd₀ : Localization.AtPrime M →+* Localization.AtPrime qM :=
    IsLocalization.lift (M := M.primeCompl) (g := g₀) hg₀_unit
  have hbwd₀_ker : J_M ≤ RingHom.ker bwd₀ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change bwd₀ (algebraMap R (Localization.AtPrime M) x) = 0
    rw [IsLocalization.lift_eq (M := M.primeCompl) (S := Localization.AtPrime M) hg₀_unit x]
    change algebraMap (R ⧸ J) (Localization.AtPrime qM) (Ideal.Quotient.mk J x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let bwd : Localization.AtPrime M ⧸ J_M →+* Localization.AtPrime qM :=
    Ideal.Quotient.lift J_M bwd₀ (fun _ hx => hbwd₀_ker hx)
  exact
    { fwd with
      invFun := bwd
      left_inv := fun z => by
        have hcomp : bwd.comp fwd = RingHom.id _ := by
          apply IsLocalization.ringHom_ext qM.primeCompl
          apply Ideal.Quotient.ringHom_ext
          apply RingHom.ext; intro x
          change bwd (fwd (algebraMap (R ⧸ J) (Localization.AtPrime qM) (Ideal.Quotient.mk J x))) =
            algebraMap (R ⧸ J) (Localization.AtPrime qM) (Ideal.Quotient.mk J x)
          rw [IsLocalization.lift_eq (M := qM.primeCompl) (S := Localization.AtPrime qM) hf₀_unit]
          change bwd₀ (algebraMap R (Localization.AtPrime M) x) = _
          rw [IsLocalization.lift_eq (M := M.primeCompl) (S := Localization.AtPrime M) hg₀_unit]
          rfl
        exact RingHom.congr_fun hcomp z
      right_inv := fun z => by
        have hcomp : fwd.comp bwd = RingHom.id _ := by
          apply Ideal.Quotient.ringHom_ext
          apply IsLocalization.ringHom_ext M.primeCompl
          apply RingHom.ext; intro x
          change fwd (bwd (Ideal.Quotient.mk J_M (algebraMap R (Localization.AtPrime M) x))) =
            Ideal.Quotient.mk J_M (algebraMap R (Localization.AtPrime M) x)
          change fwd (bwd₀ (algebraMap R (Localization.AtPrime M) x)) = _
          rw [IsLocalization.lift_eq (M := M.primeCompl) (S := Localization.AtPrime M) hg₀_unit]
          change fwd (algebraMap (R ⧸ J) (Localization.AtPrime qM) (Ideal.Quotient.mk J x)) = _
          rw [IsLocalization.lift_eq (M := qM.primeCompl) (S := Localization.AtPrime qM) hf₀_unit]
          rfl
        exact RingHom.congr_fun hcomp z }

/-- Krull dimension of a hypersurface `k[x₀, x₁, x₂] / (f)` with `f ≠ 0` is at most 2. -/
lemma ringKrullDim_hypersurface_le_two {K : Type*} [Field K]
    (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 3) K ⧸ Ideal.span {f}) ≤ 2 := by
  have hf_nzd : f ∈ nonZeroDivisors (MvPolynomial (Fin 3) K) :=
    mem_nonZeroDivisors_of_ne_zero hf
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hf_nzd
  rw [ringKrullDim_mvPolynomial_fin K 3] at h1
  cases hQ : ringKrullDim (MvPolynomial (Fin 3) K ⧸ Ideal.span {f}) with
  | bot => exact bot_le
  | coe a =>
    rw [hQ] at h1
    cases a with
    | top =>
      exfalso
      have h4 : (⊤ : ℕ∞) ≤ (3 : ℕ∞) := by
        have h1' : (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((3 : ℕ∞) : WithBot ℕ∞) := h1
        simpa using WithBot.coe_le_coe.mp h1'
      exact not_le_of_gt (WithTop.coe_lt_top 3) h4
    | coe n =>
      have hle : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ((3 : ℕ) : WithBot ℕ∞) := by simpa using h1
      have hn : n + 1 ≤ 3 := by exact_mod_cast hle
      have hn2 : n ≤ 2 := by omega
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast hn2)

/-- Abstract helper: if `B` is a quotient of `(Localization.Away s)[X]` where `ringKrullDim S ≤ 2`
and `S` is Noetherian, then `ringKrullDim B ≤ 4`. -/
lemma ringKrullDim_le_four_of_surj_poly_away {S B : Type*} [CommRing S] [IsNoetherianRing S]
    [CommRing B] (hS : ringKrullDim S ≤ 2) (s : S)
    (Φ : Polynomial (Localization.Away s) →+* B) (hΦ : Function.Surjective Φ) :
    ringKrullDim B ≤ 4 := by
  have _ : IsNoetherianRing (Localization.Away s) :=
    IsLocalization.isNoetherianRing (Submonoid.powers s) (Localization.Away s) inferInstance
  have hloc : ringKrullDim (Localization.Away s) ≤ 2 :=
    le_trans (ringKrullDim_localization_le (Submonoid.powers s) _) hS
  have hpoly : ringKrullDim (Polynomial (Localization.Away s)) ≤ 3 := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing]
    exact le_trans (add_le_add_left hloc 1) (by norm_num)
  exact le_trans (ringKrullDim_le_of_surjective Φ hΦ) (le_trans hpoly (by norm_num))

/-- Helper for Branch 1/2a of `AffineTangentBundleRing (Ideal.span {f})`:
if `B` receives `mv : MvPolynomial (Fin 3 ⊕ Fin 2) K →ₐ[K] B` killing `affineTangentBundleIdeal (Ideal.span {f})`,
with `d_i` invertible and `B` generated by `mv` and `d_i⁻¹`, then `ringKrullDim B ≤ 4`. -/
lemma ringKrullDim_tanBundle_away_deriv_le_four {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0)
    (φ : MvPolynomial (Fin 3) K →ₐ[K] B) (a₀ a₁ : B)
    (hvan : φ f = 0)
    (htan : φ (MvPolynomial.pderiv 0 f) + φ (MvPolynomial.pderiv 1 f) * a₀ +
      φ (MvPolynomial.pderiv 2 f) * a₁ = 0)
    (i₀ : Fin 2) (hunit : IsUnit (φ (MvPolynomial.pderiv i₀.succ f)))
    (hgen : ∀ (rg : Subring B),
      (∀ g : MvPolynomial (Fin 3) K, φ g ∈ rg) →
      a₀ ∈ rg → a₁ ∈ rg →
      (∃ y ∈ rg, y * φ (MvPolynomial.pderiv i₀.succ f) = 1) →
      ∀ z : B, z ∈ rg) :
    ringKrullDim B ≤ 4 := by
  let S := MvPolynomial (Fin 3) K ⧸ Ideal.span {f}
  have _ : IsNoetherianRing S := inferInstance
  have hS : ringKrullDim S ≤ 2 := ringKrullDim_hypersurface_le_two f hf
  have hker : Ideal.span {f} ≤ RingHom.ker φ.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hvan
  let φS : S →+* B := Ideal.Quotient.lift (Ideal.span {f}) φ.toRingHom (fun _ hx => hker hx)
  let s : S := Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.pderiv i₀.succ f)
  have hφS_unit : IsUnit (φS s) := hunit
  let locHom : Localization.Away s →+* B :=
    IsLocalization.Away.lift (S := Localization.Away s) (g := φS) s hφS_unit
  let freeA : B := Fin.cases a₁ (fun _ => a₀) i₀
  let Φ : Polynomial (Localization.Away s) →+* B := Polynomial.eval₂RingHom locHom freeA
  have hΦ_surj : Function.Surjective Φ := by
    let rg : Subring B := Φ.range
    have hloc_mem : ∀ z : Localization.Away s, locHom z ∈ rg := fun z =>
      ⟨Polynomial.C z, by simp [Φ]⟩
    have hφ_mem : ∀ g : MvPolynomial (Fin 3) K, φ g ∈ rg := fun g => by
      have h := hloc_mem (algebraMap S (Localization.Away s) (Ideal.Quotient.mk (Ideal.span {f}) g))
      rw [IsLocalization.Away.lift_eq (S := Localization.Away s) (g := φS) s hφS_unit] at h
      exact h
    have hfree_mem : freeA ∈ rg := ⟨Polynomial.X, by simp [Φ]⟩
    have hinv_mem : ∃ y ∈ rg, y * φ (MvPolynomial.pderiv i₀.succ f) = 1 := by
      let u : Submonoid.powers s := ⟨s, 1, pow_one _⟩
      refine ⟨locHom (IsLocalization.mk' (Localization.Away s) 1 u), hloc_mem _, ?_⟩
      have hspec := IsLocalization.mk'_spec' (Localization.Away s) 1 u
      have h1 : locHom (IsLocalization.mk' (Localization.Away s) 1 u) *
          locHom (algebraMap S (Localization.Away s) s) = 1 := by
        rw [← map_mul, mul_comm]
        change locHom (algebraMap S (Localization.Away s) u.1 *
          IsLocalization.mk' (Localization.Away s) 1 u) = 1
        rw [hspec, map_one, map_one]
      rw [IsLocalization.Away.lift_eq (S := Localization.Away s) (g := φS) s hφS_unit] at h1
      exact h1
    obtain ⟨invD, hinvD_mem, hinvD⟩ := hinv_mem
    have ha_mem : a₀ ∈ rg ∧ a₁ ∈ rg := by
      fin_cases i₀
      · -- `i₀ = 0`: `freeA = a₁`, `invD * φ(pderiv 1 f) = 1`, solve for `a₀`
        have hinvD' : invD * φ (MvPolynomial.pderiv 1 f) = 1 := hinvD
        have ha₁ : a₁ ∈ rg := hfree_mem
        have ha₀_eq : a₀ = -(invD * (φ (MvPolynomial.pderiv 0 f) + φ (MvPolynomial.pderiv 2 f) * a₁)) := by
          have h1 : φ (MvPolynomial.pderiv 1 f) * a₀ =
              -(φ (MvPolynomial.pderiv 0 f) + φ (MvPolynomial.pderiv 2 f) * a₁) := by
            linear_combination htan
          calc a₀ = 1 * a₀ := (one_mul _).symm
            _ = (invD * φ (MvPolynomial.pderiv 1 f)) * a₀ := by rw [hinvD']
            _ = invD * (φ (MvPolynomial.pderiv 1 f) * a₀) := by ring
            _ = -(invD * (φ (MvPolynomial.pderiv 0 f) + φ (MvPolynomial.pderiv 2 f) * a₁)) := by
                rw [h1]; ring
        refine ⟨?_, ha₁⟩
        rw [ha₀_eq]
        exact neg_mem (mul_mem hinvD_mem (add_mem (hφ_mem _) (mul_mem (hφ_mem _) ha₁)))
      · -- `i₀ = 1`: `freeA = a₀`, `invD * φ(pderiv 2 f) = 1`, solve for `a₁`
        have hinvD' : invD * φ (MvPolynomial.pderiv 2 f) = 1 := hinvD
        have ha₀ : a₀ ∈ rg := hfree_mem
        have ha₁_eq : a₁ = -(invD * (φ (MvPolynomial.pderiv 0 f) + φ (MvPolynomial.pderiv 1 f) * a₀)) := by
          have h1 : φ (MvPolynomial.pderiv 2 f) * a₁ =
              -(φ (MvPolynomial.pderiv 0 f) + φ (MvPolynomial.pderiv 1 f) * a₀) := by
            linear_combination htan
          calc a₁ = 1 * a₁ := (one_mul _).symm
            _ = (invD * φ (MvPolynomial.pderiv 2 f)) * a₁ := by rw [hinvD']
            _ = invD * (φ (MvPolynomial.pderiv 2 f) * a₁) := by ring
            _ = -(invD * (φ (MvPolynomial.pderiv 0 f) + φ (MvPolynomial.pderiv 1 f) * a₀)) := by
                rw [h1]; ring
        refine ⟨ha₀, ?_⟩
        rw [ha₁_eq]
        exact neg_mem (mul_mem hinvD_mem (add_mem (hφ_mem _) (mul_mem (hφ_mem _) ha₀)))
    exact hgen rg hφ_mem ha_mem.1 ha_mem.2 ⟨invD, hinvD_mem, hinvD⟩
  exact ringKrullDim_le_four_of_surj_poly_away hS s Φ hΦ_surj

/-- Helper: any subring of `Localization.Away s` containing the image of `R` and the inverse of `s`
equals all of `Localization.Away s`. -/
lemma subring_localization_away_eq_top {R : Type*} [CommRing R] (s : R)
    (rg : Subring (Localization.Away s))
    (hR : ∀ x : R, algebraMap R (Localization.Away s) x ∈ rg)
    (hinv : ∃ y ∈ rg, y * algebraMap R (Localization.Away s) s = 1) :
    ∀ z : Localization.Away s, z ∈ rg := by
  obtain ⟨y₀, hy₀_mem, hy₀_inv⟩ := hinv
  have hsinv_eq : IsLocalization.mk' (Localization.Away s) (1 : R)
      (⟨s, 1, pow_one _⟩ : Submonoid.powers s) = y₀ := by
    apply (IsLocalization.Away.algebraMap_isUnit s).mul_right_cancel
    have hspec := IsLocalization.mk'_spec' (Localization.Away s) (1 : R)
      (⟨s, 1, pow_one _⟩ : Submonoid.powers s)
    change IsLocalization.mk' (Localization.Away s) (1 : R) _ *
      algebraMap R (Localization.Away s) s = y₀ * algebraMap R (Localization.Away s) s
    rw [mul_comm, hspec, map_one, hy₀_inv]
  intro z
  obtain ⟨⟨x, u⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) z
  dsimp only
  obtain ⟨m, hm⟩ := u.2
  have hmk : IsLocalization.mk' (Localization.Away s) x u =
      algebraMap R (Localization.Away s) x *
        (IsLocalization.mk' (Localization.Away s) (1 : R)
          (⟨s, 1, pow_one _⟩ : Submonoid.powers s)) ^ m := by
    apply (IsLocalization.Away.algebraMap_isUnit s).pow m |>.mul_left_cancel
    have hsub : u = ⟨s ^ m, m, rfl⟩ := Subtype.ext hm.symm
    rw [hsub]
    have hspec1 := IsLocalization.mk'_spec' (Localization.Away s) x
      (⟨s ^ m, m, rfl⟩ : Submonoid.powers s)
    have hspec2 := IsLocalization.mk'_spec' (Localization.Away s) (1 : R)
      (⟨s, 1, pow_one _⟩ : Submonoid.powers s)
    have hpow : (algebraMap R (Localization.Away s) s) ^ m *
        (IsLocalization.mk' (Localization.Away s) (1 : R)
          (⟨s, 1, pow_one _⟩ : Submonoid.powers s)) ^ m = 1 := by
      rw [← mul_pow]; simpa [map_one] using congr_arg (· ^ m) hspec2
    calc (algebraMap R (Localization.Away s) s) ^ m *
            IsLocalization.mk' (Localization.Away s) x (⟨s ^ m, m, rfl⟩ : Submonoid.powers s)
        = algebraMap R (Localization.Away s) (s ^ m) *
            IsLocalization.mk' (Localization.Away s) x (⟨s ^ m, m, rfl⟩ : Submonoid.powers s) := by
            rw [map_pow]
      _ = algebraMap R (Localization.Away s) x := hspec1
      _ = algebraMap R (Localization.Away s) x * 1 := (mul_one _).symm
      _ = algebraMap R (Localization.Away s) x *
            ((algebraMap R (Localization.Away s) s) ^ m *
              (IsLocalization.mk' (Localization.Away s) (1 : R)
                (⟨s, 1, pow_one _⟩ : Submonoid.powers s)) ^ m) := by rw [hpow]
      _ = (algebraMap R (Localization.Away s) s) ^ m *
            (algebraMap R (Localization.Away s) x *
              (IsLocalization.mk' (Localization.Away s) (1 : R)
                (⟨s, 1, pow_one _⟩ : Submonoid.powers s)) ^ m) := by ring
  rw [hmk, hsinv_eq]
  exact mul_mem (hR x) (pow_mem hy₀_mem m)

/-- Abstract helper for Branch 2b of `AffineTangentBundleRing (Ideal.span {f})`:
if `B` is generated by `φ : MvPolynomial (Fin 3) K →ₐ[K] B` (killing `hypersurfaceSingIdeal f`)
together with `a₀, a₁`, then `ringKrullDim B ≤ 4`. -/
lemma ringKrullDim_tanBundle_sing_le_four {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    (f : MvPolynomial (Fin 3) K)
    (hsing : ringKrullDim (MvPolynomial (Fin 3) K ⧸ hypersurfaceSingIdeal f) ≤ 1)
    (φ : MvPolynomial (Fin 3) K →ₐ[K] B) (a₀ a₁ : B)
    (hker_sing : hypersurfaceSingIdeal f ≤ RingHom.ker φ.toRingHom)
    (hgen : ∀ (rg : Subring B),
      (∀ g : MvPolynomial (Fin 3) K, φ g ∈ rg) → a₀ ∈ rg → a₁ ∈ rg → ∀ z : B, z ∈ rg) :
    ringKrullDim B ≤ 4 := by
  let SingR := MvPolynomial (Fin 3) K ⧸ hypersurfaceSingIdeal f
  have _ : IsNoetherianRing SingR := inferInstance
  let φSing : SingR →+* B :=
    Ideal.Quotient.lift (hypersurfaceSingIdeal f) φ.toRingHom (fun _ hx => hker_sing hx)
  let _ : Algebra SingR B := φSing.toAlgebra
  let Φ : MvPolynomial (Fin 2) SingR →ₐ[SingR] B := MvPolynomial.aeval ![a₀, a₁]
  have hΦ_surj : Function.Surjective Φ.toRingHom := by
    let rg : Subring B :=
      { carrier := Set.range Φ
        mul_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, map_mul Φ x y⟩
        one_mem' := ⟨1, map_one Φ⟩
        add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add Φ x y⟩
        zero_mem' := ⟨0, map_zero Φ⟩
        neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, map_neg Φ x⟩ }
    have hφ_mem : ∀ g : MvPolynomial (Fin 3) K, φ g ∈ rg := fun g =>
      ⟨MvPolynomial.C (Ideal.Quotient.mk (hypersurfaceSingIdeal f) g), by
        simp only [Φ, MvPolynomial.aeval_C]
        rfl⟩
    have ha₀_mem : a₀ ∈ rg := ⟨MvPolynomial.X 0, by simp [Φ]⟩
    have ha₁_mem : a₁ ∈ rg := ⟨MvPolynomial.X 1, by simp [Φ]⟩
    exact hgen rg hφ_mem ha₀_mem ha₁_mem
  have hdim_poly : ringKrullDim (MvPolynomial (Fin 2) SingR) ≤ 3 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact le_trans (add_le_add_left hsing 2) (by norm_num)
  exact le_trans (ringKrullDim_le_of_surjective Φ.toRingHom hΦ_surj) (le_trans hdim_poly (by norm_num))

/-- Abstract wrapper for Branch 2b keeping `T₁` opaque so `T₁ ⧸ Ideal.span {d₂}` is one quotient deep. -/
lemma ringKrullDim_quotient_tanBundle_sing_le_four {K T₁ : Type*} [Field K] [CommRing T₁]
    [Algebra K T₁] (f : MvPolynomial (Fin 3) K)
    (hsing : ringKrullDim (MvPolynomial (Fin 3) K ⧸ hypersurfaceSingIdeal f) ≤ 1)
    (d₂ : T₁) (φ₁ : MvPolynomial (Fin 3) K →ₐ[K] T₁) (a₀ a₁ : T₁)
    (hd₂_eq : d₂ = φ₁ (MvPolynomial.pderiv 2 f))
    (hvan : φ₁ f = 0)
    (hd₁ : φ₁ (MvPolynomial.pderiv 1 f) = 0)
    (htan : φ₁ (MvPolynomial.pderiv 0 f) + φ₁ (MvPolynomial.pderiv 1 f) * a₀ +
      φ₁ (MvPolynomial.pderiv 2 f) * a₁ = 0)
    (hgen : ∀ (rg : Subring T₁),
      (∀ g : MvPolynomial (Fin 3) K, φ₁ g ∈ rg) → a₀ ∈ rg → a₁ ∈ rg → ∀ z : T₁, z ∈ rg) :
    ringKrullDim (T₁ ⧸ Ideal.span {d₂}) ≤ 4 := by
  let T₂ := T₁ ⧸ Ideal.span {d₂}
  let mk₂ : T₁ →ₐ[K] T₂ := Ideal.Quotient.mkₐ K (Ideal.span {d₂})
  let φ₂ : MvPolynomial (Fin 3) K →ₐ[K] T₂ := mk₂.comp φ₁
  have hd₁_zero : φ₂ (MvPolynomial.pderiv 1 f) = 0 := by simp [φ₂, hd₁]
  have hd₂_zero : φ₂ (MvPolynomial.pderiv 2 f) = 0 := by
    change mk₂ (φ₁ (MvPolynomial.pderiv 2 f)) = 0
    rw [← hd₂_eq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d₂))
  have hd₀_zero : φ₂ (MvPolynomial.pderiv 0 f) = 0 := by
    have h := congr_arg mk₂ htan
    simp only [map_add, map_mul, map_zero] at h
    change φ₂ (MvPolynomial.pderiv 0 f) + φ₂ (MvPolynomial.pderiv 1 f) * mk₂ a₀ +
      φ₂ (MvPolynomial.pderiv 2 f) * mk₂ a₁ = 0 at h
    rw [hd₁_zero, hd₂_zero, zero_mul, zero_mul, add_zero, add_zero] at h
    exact h
  have hker_sing : hypersurfaceSingIdeal f ≤ RingHom.ker φ₂.toRingHom := by
    rw [hypersurfaceSingIdeal, Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with (hg | hg | hg | hg)
    · rw [hg]; change φ₂ f = 0; simp [φ₂, hvan]
    · rw [hg]; exact hd₀_zero
    · rw [hg]; exact hd₁_zero
    · rw [hg]; exact hd₂_zero
  refine ringKrullDim_tanBundle_sing_le_four f hsing φ₂ (mk₂ a₀) (mk₂ a₁) hker_sing ?_
  intro rg hφ₂_mem ha₀_mem ha₁_mem z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hy : y ∈ rg.comap mk₂.toRingHom := hgen (rg.comap mk₂.toRingHom) hφ₂_mem ha₀_mem ha₁_mem y
  exact hy

/-- Krull dimension of the affine tangent bundle of a generically smooth hypersurface is at most 4. -/
lemma ringKrullDim_affineTangentBundle_hypersurface_le_four {K : Type*} [Field K]
    (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0)
    (hsing : ringKrullDim (MvPolynomial (Fin 3) K ⧸ hypersurfaceSingIdeal f) ≤ 1) :
    ringKrullDim (AffineTangentBundleRing (Ideal.span {f})) ≤ 4 := by
  let T := AffineTangentBundleRing (Ideal.span {f})
  have _ : Algebra.FiniteType K T :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  let mkT : MvPolynomial (Fin 3 ⊕ Fin 2) K →ₐ[K] T := Ideal.Quotient.mkₐ K _
  let φT : MvPolynomial (Fin 3) K →ₐ[K] T := mkT.comp (MvPolynomial.rename Sum.inl)
  let a₀T : T := mkT (MvPolynomial.X (Sum.inr 0))
  let a₁T : T := mkT (MvPolynomial.X (Sum.inr 1))
  have hvanT : φT f = 0 := by
    change Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Or.inl ⟨f, Ideal.subset_span rfl, rfl⟩))
  have htanT : φT (MvPolynomial.pderiv 0 f) + φT (MvPolynomial.pderiv 1 f) * a₀T +
      φT (MvPolynomial.pderiv 2 f) * a₁T = 0 := by
    have hmem : MvPolynomial.rename Sum.inl (MvPolynomial.pderiv 0 f) +
        ∑ i : Fin 2, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i.succ f) *
          MvPolynomial.X (Sum.inr i) ∈ affineTangentBundleIdeal (Ideal.span {f}) :=
      Ideal.subset_span (Or.inr ⟨f, Ideal.subset_span rfl, rfl⟩)
    have h0 : mkT (MvPolynomial.rename Sum.inl (MvPolynomial.pderiv 0 f) +
        ∑ i : Fin 2, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i.succ f) *
          MvPolynomial.X (Sum.inr i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [map_add, Fin.sum_univ_two, map_mul] at h0
    simpa [φT, a₀T, a₁T, add_assoc] using h0
  let d₁T : T := φT (MvPolynomial.pderiv 1 f)
  refine le_trans (ringKrullDim_le_max_away_quotient (k := K) d₁T) (max_le ?_ ?_)
  · -- Branch 1: `Localization.Away d₁T`
    let B := Localization.Away d₁T
    let toB : T →ₐ[K] B := IsScalarTower.toAlgHom K T B
    refine ringKrullDim_tanBundle_away_deriv_le_four f hf (toB.comp φT) (toB a₀T) (toB a₁T)
      (by simp [hvanT]) (by simpa [map_add, map_mul] using congr_arg toB htanT) 0
      (IsLocalization.Away.algebraMap_isUnit d₁T) ?_
    intro rg hφ_mem ha₀_mem ha₁_mem hinv
    refine subring_localization_away_eq_top d₁T rg ?_ hinv
    intro x
    obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction poly using MvPolynomial.induction_on with
    | C c =>
      have h1 : algebraMap T B (Ideal.Quotient.mk _ (MvPolynomial.C c)) = (toB.comp φT) (MvPolynomial.C c) := by
        change toB (mkT (MvPolynomial.C c)) = toB (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.C c)))
        simp
      rw [h1]; exact hφ_mem _
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      rcases v with (j | i)
      · have h1 : algebraMap T B (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j))) =
            (toB.comp φT) (MvPolynomial.X j) := by
          change toB (mkT (MvPolynomial.X (Sum.inl j))) =
            toB (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.X j)))
          simp
        rw [h1]; exact hφ_mem _
      · fin_cases i
        · exact ha₀_mem
        · exact ha₁_mem
  · -- Branch 2: `T₁ := T ⧸ Ideal.span {d₁T}`
    let T₁ := T ⧸ Ideal.span {d₁T}
    have _ : Algebra.FiniteType K T₁ :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
    let toT₁ : T →ₐ[K] T₁ := Ideal.Quotient.mkₐ K (Ideal.span {d₁T})
    let d₂T₁ : T₁ := toT₁ (φT (MvPolynomial.pderiv 2 f))
    refine le_trans (ringKrullDim_le_max_away_quotient (k := K) d₂T₁) (max_le ?_ ?_)
    · -- Branch 2a: `Localization.Away d₂T₁`
      let B := Localization.Away d₂T₁
      let toB : T₁ →ₐ[K] B := IsScalarTower.toAlgHom K T₁ B
      let toTB : T →ₐ[K] B := toB.comp toT₁
      refine ringKrullDim_tanBundle_away_deriv_le_four f hf (toTB.comp φT) (toTB a₀T) (toTB a₁T)
        (by simp [hvanT]) (by simpa [map_add, map_mul] using congr_arg toTB htanT) 1
        (IsLocalization.Away.algebraMap_isUnit d₂T₁) ?_
      intro rg hφ_mem ha₀_mem ha₁_mem hinv
      refine subring_localization_away_eq_top d₂T₁ rg ?_ hinv
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      change toTB y ∈ rg
      obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective y
      induction poly using MvPolynomial.induction_on with
      | C c =>
        have h1 : toTB (Ideal.Quotient.mk _ (MvPolynomial.C c)) = (toTB.comp φT) (MvPolynomial.C c) := by
          change toTB (mkT (MvPolynomial.C c)) = toTB (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.C c)))
          simp
        rw [h1]; exact hφ_mem _
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | mul_X p v hp =>
        rw [map_mul, map_mul]
        refine mul_mem hp ?_
        rcases v with (j | i)
        · have h1 : toTB (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j))) =
              (toTB.comp φT) (MvPolynomial.X j) := by
            change toTB (mkT (MvPolynomial.X (Sum.inl j))) =
              toTB (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.X j)))
            simp
          rw [h1]; exact hφ_mem _
        · fin_cases i
          · exact ha₀_mem
          · exact ha₁_mem
    · -- Branch 2b: `T₁ ⧸ Ideal.span {d₂T₁}`, where `f = ∂₀f = ∂₁f = ∂₂f = 0`
      refine ringKrullDim_quotient_tanBundle_sing_le_four f hsing d₂T₁ (toT₁.comp φT)
        (toT₁ a₀T) (toT₁ a₁T) rfl (by simp [hvanT])
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d₁T)))
        (by simpa [map_add, map_mul] using congr_arg toT₁ htanT) ?_
      intro rg hφ₁_mem ha₀_mem ha₁_mem z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      change toT₁ x ∈ rg
      obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective x
      induction poly using MvPolynomial.induction_on with
      | C c =>
        have h1 : toT₁ (Ideal.Quotient.mk _ (MvPolynomial.C c)) = (toT₁.comp φT) (MvPolynomial.C c) := by
          change toT₁ (mkT (MvPolynomial.C c)) = toT₁ (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.C c)))
          simp
        rw [h1]; exact hφ₁_mem _
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | mul_X p v hp =>
        rw [map_mul, map_mul]
        refine mul_mem hp ?_
        rcases v with (j | i)
        · have h1 : toT₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j))) =
              (toT₁.comp φT) (MvPolynomial.X j) := by
            change toT₁ (mkT (MvPolynomial.X (Sum.inl j))) =
              toT₁ (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.X j)))
            simp
          rw [h1]; exact hφ₁_mem _
        · fin_cases i
          · exact ha₀_mem
          · exact ha₁_mem

/-- Clause 5.1: Every chart local ring of a generically smooth hypersurface has Krull dimension 4. -/
lemma ringKrullDim_chartLocalRing_hypersurface_eq_four {K : Type*} [Field K]
    (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0)
    (hsing : ringKrullDim (MvPolynomial (Fin 3) K ⧸ hypersurfaceSingIdeal f) ≤ 1)
    (pt : CyclicVar 2 2 → K) (hpt : IsChartPoint (Ideal.span {f}) pt) :
    ringKrullDim (ChartLocalRing (Ideal.span {f}) pt hpt) = 4 := by
  have hle : ringKrullDim (ChartLocalRing (Ideal.span {f}) pt hpt) ≤ 4 := by
    have hS : ringKrullDim (MvPolynomial (Fin 3) K ⧸ Ideal.span {f}) ≤ 2 :=
      ringKrullDim_hypersurface_le_two f hf
    have hT : ringKrullDim (AffineTangentBundleRing (Ideal.span {f})) ≤ 4 :=
      ringKrullDim_affineTangentBundle_hypersurface_le_four f hf hsing
    have hC : ringKrullDim (CyclicChartRing 2 (Ideal.span {f})) ≤ 4 :=
      ringKrullDim_cyclicChart_le_four (Ideal.span {f}) hS hT
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (chartPointIdeal (Ideal.span {f}) pt hpt)
      (ChartLocalRing (Ideal.span {f}) pt hpt)]
    exact le_trans Ideal.height_le_ringKrullDim_of_isPrime hC
  refine le_antisymm hle ?_
  let P := MvPolynomial (CyclicVar 2 2) K
  let J : Ideal P := cyclicChartIdeal 2 (Ideal.span {f})
  let M : Ideal P := RingHom.ker (MvPolynomial.aeval pt).toRingHom
  let qM : Ideal (P ⧸ J) := chartPointIdeal (Ideal.span {f}) pt hpt
  have hM_max : M.IsMaximal := by
    refine RingHom.ker_isMaximal_of_surjective (MvPolynomial.aeval pt).toRingHom ?_
    intro c; exact ⟨MvPolynomial.C c, by simp⟩
  have _ : M.IsMaximal := hM_max
  have _ : M.IsPrime := hM_max.isPrime
  have hqM_comap : qM.comap (Ideal.Quotient.mk J) = M := by
    ext x
    change chartEvalPt (Ideal.span {f}) pt hpt (Ideal.Quotient.mk J x) = 0 ↔
      MvPolynomial.aeval pt x = 0
    rfl
  let e := localization_quotient_ringEquiv J M qM hqM_comap
  let L_M := Localization.AtPrime M
  have hJ_span : J = Ideal.span ({cyclicChartEq 2 f 0, cyclicChartEq 2 f 1} : Set P) := by
    have hsp := cyclicChartIdeal_span (k := K) (d := 2) (n := 1) ({f} : Set (MvPolynomial (Fin 3) K))
    rw [show J = cyclicChartIdeal 2 (Ideal.span {f}) from rfl, hsp]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨g, rfl, r, rfl⟩
      fin_cases r
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨f, rfl, 0, rfl⟩
      · exact ⟨f, rfl, 1, rfl⟩
  let g₀ : L_M := algebraMap P L_M (cyclicChartEq 2 f 0)
  let g₁ : L_M := algebraMap P L_M (cyclicChartEq 2 f 1)
  classical
  let s : Finset L_M := {g₀, g₁}
  have hJ_map : J.map (algebraMap P L_M) = Ideal.span (s : Set L_M) := by
    rw [hJ_span, Ideal.map_span]
    congr 1
    ext x
    simp only [s, g₀, g₁, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.coe_insert, Finset.coe_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> [exact ⟨_, Or.inl rfl, rfl⟩; exact ⟨_, Or.inr rfl, rfl⟩]
  have hs_jac : (s : Set L_M) ⊆ Ring.jacobson L_M := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    intro x hx
    have hx_mem : x ∈ M.map (algebraMap P L_M) := by
      simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with (rfl | rfl)
      · exact Ideal.mem_map_of_mem _ (by
          change MvPolynomial.aeval pt (cyclicChartEq 2 f 0) = 0
          rw [MvPolynomial.aeval_eq_eval]
          exact hpt _ (Ideal.subset_span ⟨f, Ideal.subset_span rfl, 0, rfl⟩))
      · exact Ideal.mem_map_of_mem _ (by
          change MvPolynomial.aeval pt (cyclicChartEq 2 f 1) = 0
          rw [MvPolynomial.aeval_eq_eval]
          exact hpt _ (Ideal.subset_span ⟨f, Ideal.subset_span rfl, 1, rfl⟩))
    rwa [← Localization.AtPrime.map_eq_maximalIdeal]
  have hcard : (s.card : WithBot ℕ∞) ≤ 2 := by
    have hc : s.card ≤ 2 := by
      calc s.card ≤ ({g₁} : Finset L_M).card + 1 := Finset.card_insert_le g₀ {g₁}
        _ = 2 := by simp
    exact_mod_cast hc
  have hdim_LM : ringKrullDim L_M = 6 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M L_M,
      mvPolynomial_isMaximal_height_fintype K M]
    have hcard6 : Fintype.card (CyclicVar 2 2) = 6 := by
      simp [CyclicVar]
    rw [hcard6]
    rfl
  have hkht : ringKrullDim L_M ≤ ringKrullDim (L_M ⧸ Ideal.span (s : Set L_M)) + s.card :=
    ringKrullDim_le_ringKrullDim_quotient_add_card s hs_jac
  rw [hdim_LM, ← hJ_map, ← ringKrullDim_eq_of_ringEquiv e] at hkht
  have h6 : (6 : WithBot ℕ∞) ≤ ringKrullDim (ChartLocalRing (Ideal.span {f}) pt hpt) + 2 :=
    le_trans hkht (add_le_add_right hcard _)
  cases hC : ringKrullDim (ChartLocalRing (Ideal.span {f}) pt hpt) with
  | bot =>
    rw [hC] at h6
    simp at h6
  | coe a =>
    rw [hC] at h6
    cases a with
    | top => exact le_top
    | coe n =>
      have hle' : ((6 : ℕ) : WithBot ℕ∞) ≤ ((n + 2 : ℕ) : WithBot ℕ∞) := by simpa using h6
      have hn : 6 ≤ n + 2 := by exact_mod_cast hle'
      have hn4 : 4 ≤ n := by omega
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast hn4)

/-- Regularity criterion for a chart local ring of Krull dimension 4. -/
lemma isRegularLocalRing_chartLocalRing_iff_of_dim_four {K : Type*} [Field K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin (d + 1)) K)) (pt : CyclicVar d 2 → K)
    (hpt : IsChartPoint I pt)
    (hdim : ringKrullDim (ChartLocalRing I pt hpt) = 4) :
    IsRegularLocalRing (ChartLocalRing I pt hpt) ↔ cotangentDim I pt hpt = 4 := by
  have _ : IsNoetherianRing (CyclicChartRing 2 I) := inferInstance
  have _ : IsNoetherianRing (ChartLocalRing I pt hpt) :=
    IsLocalization.isNoetherianRing (chartPointIdeal I pt hpt).primeCompl (ChartLocalRing I pt hpt) inferInstance
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hdim]
  change ((cotangentDim I pt hpt : ℕ) : WithBot ℕ∞) = ((4 : ℕ) : WithBot ℕ∞) ↔
    cotangentDim I pt hpt = 4
  norm_cast

/-- Tangent space dimension at a point `p` of a hypersurface `V(f) ⊂ A^3`. -/
lemma finrank_zariskiTangentSpace_hypersurface {K : Type*} [Field K]
    (f : MvPolynomial (Fin 3) K) (p : Fin 3 → K) (hp : MvPolynomial.eval p f = 0) :
    ((∃ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) ≠ 0) →
      Module.finrank K (zariskiTangentSpace (Ideal.span {f}) p) = 2) ∧
    ((∀ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) = 0) →
      Module.finrank K (zariskiTangentSpace (Ideal.span {f}) p) = 3) := by
  have hker : zariskiTangentSpace (Ideal.span {f}) p = LinearMap.ker (differentialAt p f) := by
    rw [zariskiTangentSpace_span ({f} : Set (MvPolynomial (Fin 3) K)) p (by
      intro g hg; rw [Set.mem_singleton_iff] at hg; rw [hg]; exact hp)]
    ext w
    simp
  rw [hker]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    have hsurj : Function.Surjective (differentialAt p f) := by
      intro y
      refine ⟨Pi.single j (y * (MvPolynomial.eval p (MvPolynomial.pderiv j f))⁻¹), ?_⟩
      simp only [differentialAt, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [mul_left_comm, mul_inv_cancel₀ hj, mul_one]
    have hrn := LinearMap.finrank_range_add_finrank_ker (differentialAt p f)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at hrn
    omega
  · intro h0
    have hdif0 : differentialAt p f = 0 := by
      ext w
      simp [differentialAt, h0]
    rw [hdif0, LinearMap.ker_zero, finrank_top, Module.finrank_fin_fun]

/-- Clause 5.2: Distinct pairs on a generically smooth hypersurface `V(f) ⊂ A^3`. -/
lemma hypersurface_distinctPair_regular_iff {K : Type*} [Field K]
    (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0)
    (hsing : ringKrullDim (MvPolynomial (Fin 3) K ⧸ hypersurfaceSingIdeal f) ≤ 1)
    (p q : Fin 3 → K) (hp : MvPolynomial.eval p f = 0) (hq : MvPolynomial.eval q f = 0)
    (hneq : p 0 ≠ q 0) :
    ∃ hpt : IsChartPoint (Ideal.span {f}) (distinctPairPt p q),
      IsRegularLocalRing (ChartLocalRing (Ideal.span {f}) (distinctPairPt p q) hpt) ↔
        (∃ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) ≠ 0) ∧
        (∃ j : Fin 3, MvPolynomial.eval q (MvPolynomial.pderiv j f) ≠ 0) := by
  have hpI : ∀ g ∈ Ideal.span {f}, MvPolynomial.eval p g = 0 := by
    intro g hg; rw [Ideal.mem_span_singleton] at hg; obtain ⟨c, rfl⟩ := hg; simp [hp]
  have hqI : ∀ g ∈ Ideal.span {f}, MvPolynomial.eval q g = 0 := by
    intro g hg; rw [Ideal.mem_span_singleton] at hg; obtain ⟨c, rfl⟩ := hg; simp [hq]
  obtain ⟨hpt, hcot⟩ := distinctPair_cotangentDim (Ideal.span {f}) p q hpI hqI hneq
  refine ⟨hpt, ?_⟩
  rw [isRegularLocalRing_chartLocalRing_iff_of_dim_four _ _ hpt
    (ringKrullDim_chartLocalRing_hypersurface_eq_four f hf hsing _ hpt), hcot]
  have hfp := finrank_zariskiTangentSpace_hypersurface f p hp
  have hfq := finrank_zariskiTangentSpace_hypersurface f q hq
  by_cases hps : ∃ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) ≠ 0
  · by_cases hqs : ∃ j : Fin 3, MvPolynomial.eval q (MvPolynomial.pderiv j f) ≠ 0
    · simp [hfp.1 hps, hfq.1 hqs, hps, hqs]
    · push Not at hqs
      simp [hfp.1 hps, hfq.2 hqs, hps]
      intro j; exact hqs j
  · push Not at hps
    by_cases hqs : ∃ j : Fin 3, MvPolynomial.eval q (MvPolynomial.pderiv j f) ≠ 0
    · simp [hfp.2 hps, hfq.1 hqs, hqs]
      intro j; exact hps j
    · push Not at hqs
      simp [hfp.2 hps, hfq.2 hqs]
      intro j hj; exact absurd (hps j) hj

/-- Clause 5.3: Punctual double points supported at a smooth point of a hypersurface are smooth. -/
lemma hypersurface_punctual_smooth {K : Type*} [Field K]
    (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0)
    (hsing : ringKrullDim (MvPolynomial (Fin 3) K ⧸ hypersurfaceSingIdeal f) ≤ 1)
    (p : Fin 3 → K) (dir : Fin 2 → K) (hp : MvPolynomial.eval p f = 0)
    (hsmooth : ∃ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) ≠ 0)
    (htan : MvPolynomial.eval p (MvPolynomial.pderiv 0 f) +
      MvPolynomial.eval p (MvPolynomial.pderiv 1 f) * dir 0 +
      MvPolynomial.eval p (MvPolynomial.pderiv 2 f) * dir 1 = 0) :
    ∃ hpt : IsChartPoint (Ideal.span {f}) (punctualPt p dir),
      cotangentDim (Ideal.span {f}) (punctualPt p dir) hpt = 4 ∧
      IsRegularLocalRing (ChartLocalRing (Ideal.span {f}) (punctualPt p dir) hpt) := by
  set pt := punctualPt p dir
  have hJ_span : cyclicChartIdeal 2 (Ideal.span {f}) =
      Ideal.span ({cyclicChartEq 2 f 0, cyclicChartEq 2 f 1} : Set (MvPolynomial (CyclicVar 2 2) K)) := by
    rw [cyclicChartIdeal_span (k := K) (d := 2) (n := 1) ({f} : Set _)]
    congr 1; ext g; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨_, rfl, r, rfl⟩; fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> [exact ⟨f, rfl, 0, rfl⟩; exact ⟨f, rfl, 1, rfl⟩]
  have hgen0 := punctual_general_first_order p dir 0 f
  have hf1 : MvPolynomial.eval (Fin.cons (1 : K) dir)
      (MvPolynomial.homogeneousComponent 1 (translatePoly p f)) = 0 := by
    rw [eval_pderiv_zero_eq_homogeneousComponent_one]
    simp only [eval_pderiv_zero_translatePoly, Fin.sum_univ_two]
    change MvPolynomial.eval p (MvPolynomial.pderiv 0 f) +
      (MvPolynomial.eval p (MvPolynomial.pderiv 1 f) * dir 0 +
       MvPolynomial.eval p (MvPolynomial.pderiv 2 f) * dir 1) = 0
    linear_combination htan
  have hev1 : MvPolynomial.eval pt (cyclicChartEq 2 f 1) = 0 := by rw [hgen0.2.1, hf1]
  have hev0 : MvPolynomial.eval pt (cyclicChartEq 2 f 0) = 0 := by
    have := hgen0.1; rw [hev1, mul_zero, add_zero, hp] at this; exact this
  have hpt : IsChartPoint (Ideal.span {f}) pt := by
    intro g hg
    rw [hJ_span] at hg
    have hle : Ideal.span ({cyclicChartEq 2 f 0, cyclicChartEq 2 f 1} : Set _) ≤
        RingHom.ker (MvPolynomial.aeval pt).toRingHom := by
      rw [Ideal.span_le]
      rintro q (rfl | rfl)
      · change MvPolynomial.aeval pt (cyclicChartEq 2 f 0) = 0
        rw [MvPolynomial.aeval_eq_eval]; exact hev0
      · change MvPolynomial.aeval pt (cyclicChartEq 2 f 1) = 0
        rw [MvPolynomial.aeval_eq_eval]; exact hev1
    simpa [MvPolynomial.aeval_eq_eval] using hle hg
  refine ⟨hpt, ?_⟩
  have hcot4 : cotangentDim (Ideal.span {f}) pt hpt = 4 := by
    rw [cotangentDim_eq_finrank_zariskiTangent]
    let L : (CyclicVar 2 2 → K) →ₗ[K] K × K :=
      { toFun := fun w =>
          (differentialAt pt (cyclicChartEq 2 f 0) w + p 0 * differentialAt pt (cyclicChartEq 2 f 1) w,
           differentialAt pt (cyclicChartEq 2 f 1) w)
        map_add' := fun w₁ w₂ => by ext <;> simp [map_add]; ring
        map_smul' := fun c w => by ext <;> simp [map_smul]; ring }
    have hkerL : zariskiTangentSpace (cyclicChartIdeal 2 (Ideal.span {f})) pt = LinearMap.ker L := by
      rw [hJ_span, zariskiTangentSpace_span _ pt (by
        rintro q (rfl | rfl); exact hev0; exact hev1)]
      ext w
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Prod.mk_eq_zero, L, LinearMap.coe_mk,
        AddHom.coe_mk]
      constructor
      · intro h
        have h0 := h (cyclicChartEq 2 f 0) (Set.mem_insert _ _)
        have h1 := h (cyclicChartEq 2 f 1) (Set.mem_insert_of_mem _ rfl)
        exact ⟨by rw [h0, h1, mul_zero, add_zero], h1⟩
      · rintro ⟨h01, h1⟩ q (rfl | rfl)
        · rw [h1, mul_zero, add_zero] at h01; exact h01
        · exact h1
    have hi₀ : ∃ i₀ : Fin 2, MvPolynomial.eval p (MvPolynomial.pderiv i₀.succ f) ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : MvPolynomial.eval p (MvPolynomial.pderiv 1 f) = 0 := h 0
      have h2 : MvPolynomial.eval p (MvPolynomial.pderiv 2 f) = 0 := h 1
      have h0 : MvPolynomial.eval p (MvPolynomial.pderiv 0 f) = 0 := by
        rw [h1, h2, zero_mul, zero_mul, add_zero, add_zero] at htan; exact htan
      obtain ⟨j, hj⟩ := hsmooth
      fin_cases j
      · exact hj h0
      · exact hj h1
      · exact hj h2
    obtain ⟨i₀, hi₀_ne⟩ := hi₀
    let c : K := MvPolynomial.eval p (MvPolynomial.pderiv i₀.succ f)
    let eS := punctualShiftTangentEquiv (p 0) (K := K) (d := 2)
    have hsurjL : Function.Surjective L := by
      rintro ⟨x, y⟩
      let s₀ : K := MvPolynomial.eval (Fin.cons 1 dir)
        (MvPolynomial.pderiv i₀.succ (MvPolynomial.homogeneousComponent 2 (translatePoly p f)))
      let w' : CyclicVar 2 2 → K :=
        (c⁻¹ * x) • Pi.single (Sum.inr (i₀, 0)) (1 : K) +
        (c⁻¹ * (y - s₀ * (c⁻¹ * x))) • Pi.single (Sum.inr (i₀, 1)) (1 : K)
      refine ⟨eS.symm w', ?_⟩
      have hgen := punctual_general_first_order p dir (eS.symm w') f
      have hw' : punctualShiftTangentEquiv (p 0) (eS.symm w') = w' := eS.apply_symm_apply w'
      have hinl0 : w' (Sum.inl 0) = 0 := by simp [w']
      have hinl1 : w' (Sum.inl 1) = 0 := by simp [w']
      have hinr0 : ∀ i : Fin 2, w' (Sum.inr (i, 0)) = if i = i₀ then c⁻¹ * x else 0 := fun i => by
        by_cases hi : i = i₀
        · subst hi; simp [w']
        · simp [w', hi]
      have hinr1 : ∀ i : Fin 2, w' (Sum.inr (i, 1)) =
          if i = i₀ then c⁻¹ * (y - s₀ * (c⁻¹ * x)) else 0 := fun i => by
        by_cases hi : i = i₀
        · subst hi; simp [w']
        · simp [w', hi]
      ext
      · change differentialAt pt (cyclicChartEq 2 f 0) (eS.symm w') +
          p 0 * differentialAt pt (cyclicChartEq 2 f 1) (eS.symm w') = x
        rw [hgen.2.2.1, hw', hinl0, mul_zero, zero_add]
        simp only [hinr0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change c * (c⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ hi₀_ne, one_mul]
      · change differentialAt pt (cyclicChartEq 2 f 1) (eS.symm w') = y
        rw [hgen.2.2.2, hw', hinl0, hinl1, mul_zero, mul_zero, sub_zero, zero_add]
        simp only [hinr0, hinr1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change c * (c⁻¹ * (y - s₀ * (c⁻¹ * x))) + s₀ * (c⁻¹ * x) = y
        rw [← mul_assoc, mul_inv_cancel₀ hi₀_ne, one_mul]
        ring
    rw [hkerL]
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurjL, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card] at hrn
    have hcard6 : Fintype.card (CyclicVar 2 2) = 6 := by simp [CyclicVar]
    rw [hcard6] at hrn
    omega
  exact ⟨hcot4, (isRegularLocalRing_chartLocalRing_iff_of_dim_four _ _ hpt
    (ringKrullDim_chartLocalRing_hypersurface_eq_four f hf hsing _ hpt)).mpr hcot4⟩

/-- Clause 5.4: Complete 3-way classification at a punctual double point over a singular point
of a hypersurface `V(f) ⊂ A^3`. -/
lemma hypersurface_punctual_singular {K : Type*} [Field K]
    (f : MvPolynomial (Fin 3) K) (hf : f ≠ 0)
    (hsing : ringKrullDim (MvPolynomial (Fin 3) K ⧸ hypersurfaceSingIdeal f) ≤ 1)
    (p : Fin 3 → K) (dir : Fin 2 → K) (hp : MvPolynomial.eval p f = 0)
    (hp_sing : ∀ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) = 0) :
    ∃ hpt : IsChartPoint (Ideal.span {f}) (punctualPt p dir),
      let f₂ := MvPolynomial.homogeneousComponent 2 (translatePoly p f)
      let f₃ := MvPolynomial.homogeneousComponent 3 (translatePoly p f)
      let v := Fin.cons (1 : K) dir
      (IsRegularLocalRing (ChartLocalRing (Ideal.span {f}) (punctualPt p dir) hpt) ↔
        MvPolynomial.eval v f₂ ≠ 0) ∧
      (cotangentDim (Ideal.span {f}) (punctualPt p dir) hpt = 4 ↔
        MvPolynomial.eval v f₂ ≠ 0) ∧
      (cotangentDim (Ideal.span {f}) (punctualPt p dir) hpt = 5 ↔
        MvPolynomial.eval v f₂ = 0 ∧
          (MvPolynomial.eval v f₃ ≠ 0 ∨
            MvPolynomial.eval v (MvPolynomial.pderiv 1 f₂) ≠ 0 ∨
            MvPolynomial.eval v (MvPolynomial.pderiv 2 f₂) ≠ 0)) ∧
      (cotangentDim (Ideal.span {f}) (punctualPt p dir) hpt = 6 ↔
        MvPolynomial.eval v f₂ = 0 ∧ MvPolynomial.eval v f₃ = 0 ∧
          MvPolynomial.eval v (MvPolynomial.pderiv 1 f₂) = 0 ∧
          MvPolynomial.eval v (MvPolynomial.pderiv 2 f₂) = 0) := by
  set pt := punctualPt p dir
  have hJ_span : cyclicChartIdeal 2 (Ideal.span {f}) =
      Ideal.span ({cyclicChartEq 2 f 0, cyclicChartEq 2 f 1} : Set (MvPolynomial (CyclicVar 2 2) K)) := by
    rw [cyclicChartIdeal_span (k := K) (d := 2) (n := 1) ({f} : Set _)]
    congr 1; ext g; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨_, rfl, r, rfl⟩; fin_cases r <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rintro (rfl | rfl) <;> [exact ⟨f, rfl, 0, rfl⟩; exact ⟨f, rfl, 1, rfl⟩]
  have hgen0 := punctual_general_first_order p dir 0 f
  have hf1 : MvPolynomial.eval (Fin.cons (1 : K) dir)
      (MvPolynomial.homogeneousComponent 1 (translatePoly p f)) = 0 := by
    rw [eval_pderiv_zero_eq_homogeneousComponent_one]
    simp only [eval_pderiv_zero_translatePoly, hp_sing, zero_mul, Finset.sum_const_zero, add_zero]
  have hev1 : MvPolynomial.eval pt (cyclicChartEq 2 f 1) = 0 := by rw [hgen0.2.1, hf1]
  have hev0 : MvPolynomial.eval pt (cyclicChartEq 2 f 0) = 0 := by
    have := hgen0.1; rw [hev1, mul_zero, add_zero, hp] at this; exact this
  have hpt : IsChartPoint (Ideal.span {f}) pt := by
    intro g hg
    rw [hJ_span] at hg
    have hle : Ideal.span ({cyclicChartEq 2 f 0, cyclicChartEq 2 f 1} : Set _) ≤
        RingHom.ker (MvPolynomial.aeval pt).toRingHom := by
      rw [Ideal.span_le]
      rintro q (rfl | rfl)
      · change MvPolynomial.aeval pt (cyclicChartEq 2 f 0) = 0
        rw [MvPolynomial.aeval_eq_eval]; exact hev0
      · change MvPolynomial.aeval pt (cyclicChartEq 2 f 1) = 0
        rw [MvPolynomial.aeval_eq_eval]; exact hev1
    simpa [MvPolynomial.aeval_eq_eval] using hle hg
  refine ⟨hpt, ?_⟩
  let f₂ := MvPolynomial.homogeneousComponent 2 (translatePoly p f)
  let f₃ := MvPolynomial.homogeneousComponent 3 (translatePoly p f)
  let v : Fin 3 → K := Fin.cons (1 : K) dir
  let α : K := MvPolynomial.eval v f₂
  let β : K := MvPolynomial.eval v f₃
  let γ₁ : K := MvPolynomial.eval v (MvPolynomial.pderiv 1 f₂)
  let γ₂ : K := MvPolynomial.eval v (MvPolynomial.pderiv 2 f₂)
  let L : (CyclicVar 2 2 → K) →ₗ[K] K × K :=
    { toFun := fun w =>
        (differentialAt pt (cyclicChartEq 2 f 0) w + p 0 * differentialAt pt (cyclicChartEq 2 f 1) w,
         differentialAt pt (cyclicChartEq 2 f 1) w)
      map_add' := fun w₁ w₂ => by ext <;> simp [map_add]; ring
      map_smul' := fun c w => by ext <;> simp [map_smul]; ring }
  have hkerL : zariskiTangentSpace (cyclicChartIdeal 2 (Ideal.span {f})) pt = LinearMap.ker L := by
    rw [hJ_span, zariskiTangentSpace_span _ pt (by rintro q (rfl | rfl); exact hev0; exact hev1)]
    ext w
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Prod.mk_eq_zero, L, LinearMap.coe_mk,
      AddHom.coe_mk]
    constructor
    · intro h
      have h0 := h (cyclicChartEq 2 f 0) (Set.mem_insert _ _)
      have h1 := h (cyclicChartEq 2 f 1) (Set.mem_insert_of_mem _ rfl)
      exact ⟨by rw [h0, h1, mul_zero, add_zero], h1⟩
    · rintro ⟨h01, h1⟩ q (rfl | rfl)
      · rw [h1, mul_zero, add_zero] at h01; exact h01
      · exact h1
  let eS := punctualShiftTangentEquiv (p 0) (K := K) (d := 2)
  have hL_eval : ∀ w' : CyclicVar 2 2 → K,
      L (eS.symm w') =
        (-α * w' (Sum.inl 0),
         -α * w' (Sum.inl 1) - β * w' (Sum.inl 0) +
           γ₁ * w' (Sum.inr (0, 0)) + γ₂ * w' (Sum.inr (1, 0))) := by
    intro w'
    have hgen := punctual_general_first_order p dir (eS.symm w') f
    have hw' : punctualShiftTangentEquiv (p 0) (eS.symm w') = w' := eS.apply_symm_apply w'
    have hs0 : ∀ i : Fin 2, MvPolynomial.eval p (MvPolynomial.pderiv i.succ f) = 0 :=
      fun i => hp_sing i.succ
    ext
    · change differentialAt pt (cyclicChartEq 2 f 0) (eS.symm w') +
        p 0 * differentialAt pt (cyclicChartEq 2 f 1) (eS.symm w') = -α * w' (Sum.inl 0)
      rw [hgen.2.2.1, hw']
      simp [hs0, α, f₂, v]
    · change differentialAt pt (cyclicChartEq 2 f 1) (eS.symm w') = _
      rw [hgen.2.2.2, hw']
      simp only [hs0, zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
      change -α * w' (Sum.inl 1) - β * w' (Sum.inl 0) +
        (γ₁ * w' (Sum.inr (0, 0)) + γ₂ * w' (Sum.inr (1, 0))) = _
      ring
  have hrn : Module.finrank K (LinearMap.range L) + cotangentDim (Ideal.span {f}) pt hpt = 6 := by
    rw [cotangentDim_eq_finrank_zariskiTangent, hkerL]
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fintype_fun_eq_card] at h
    have hcard6 : Fintype.card (CyclicVar 2 2) = 6 := by simp [CyclicVar]
    rwa [hcard6] at h
  have hcaseA : α ≠ 0 → cotangentDim (Ideal.span {f}) pt hpt = 4 := by
    intro hα
    have hsurj : Function.Surjective L := by
      rintro ⟨x, y⟩
      let w' : CyclicVar 2 2 → K :=
        (-α⁻¹ * x) • Pi.single (Sum.inl 0) (1 : K) +
        (-α⁻¹ * (y - β * (α⁻¹ * x))) • Pi.single (Sum.inl 1) (1 : K)
      refine ⟨eS.symm w', ?_⟩
      rw [hL_eval]
      have h01 : (Sum.inl 0 : CyclicVar 2 2) ≠ Sum.inl 1 := by decide
      have hw0 : w' (Sum.inl 0) = -α⁻¹ * x := by simp [w', h01]
      have hw1 : w' (Sum.inl 1) = -α⁻¹ * (y - β * (α⁻¹ * x)) := by simp [w', h01.symm]
      have hwr0 : w' (Sum.inr (0, 0)) = 0 := by simp [w']
      have hwr1 : w' (Sum.inr (1, 0)) = 0 := by simp [w']
      ext
      · rw [hw0]
        have h1 : -α * (-α⁻¹ * x) = (α * α⁻¹) * x := by ring
        rw [h1, mul_inv_cancel₀ hα, one_mul]
      · rw [hw0, hw1, hwr0, hwr1]
        have h1 : -α * (-α⁻¹ * (y - β * (α⁻¹ * x))) - β * (-α⁻¹ * x) + γ₁ * 0 + γ₂ * 0 =
            (α * α⁻¹) * (y - β * (α⁻¹ * x)) + β * (α⁻¹ * x) := by ring
        rw [h1, mul_inv_cancel₀ hα, one_mul]
        ring
    have hrg : Module.finrank K (LinearMap.range L) = 2 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self]
    omega
  have hcaseB : α = 0 → (β ≠ 0 ∨ γ₁ ≠ 0 ∨ γ₂ ≠ 0) →
      cotangentDim (Ideal.span {f}) pt hpt = 5 := by
    intro hα hne
    have hrg_eq : LinearMap.range L = LinearMap.range (LinearMap.inr K K K) := by
      ext ⟨x, y⟩
      simp only [LinearMap.mem_range, LinearMap.inr_apply]
      constructor
      · rintro ⟨w, hw⟩
        have hw' := hL_eval (eS w)
        rw [eS.symm_apply_apply] at hw'
        rw [hw', hα, neg_zero, zero_mul] at hw
        have hx : x = 0 := (Prod.mk.inj hw).1.symm
        exact ⟨y, by rw [hx]⟩
      · rintro ⟨y', hy'⟩
        have hx : x = 0 := (Prod.mk.inj hy').1.symm
        have hy : y = y' := (Prod.mk.inj hy').2.symm
        rw [hx, hy]
        rcases hne with (hβ | hγ₁ | hγ₂)
        · refine ⟨eS.symm ((-β⁻¹ * y') • Pi.single (Sum.inl 0) 1), ?_⟩
          rw [hL_eval]
          simp only [hα, neg_zero, zero_mul, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            mul_one, Pi.single_eq_of_ne (by decide : (Sum.inr (0, 0) : CyclicVar 2 2) ≠ Sum.inl 0),
            Pi.single_eq_of_ne (by decide : (Sum.inr (1, 0) : CyclicVar 2 2) ≠ Sum.inl 0),
            mul_zero, add_zero, zero_sub]
          ext
          · rfl
          · have : -(β * (-β⁻¹ * y')) = (β * β⁻¹) * y' := by ring
            rw [this, mul_inv_cancel₀ hβ, one_mul]
        · refine ⟨eS.symm ((γ₁⁻¹ * y') • Pi.single (Sum.inr (0, 0)) 1), ?_⟩
          rw [hL_eval]
          simp [hα, ← mul_assoc, mul_inv_cancel₀ hγ₁]
        · refine ⟨eS.symm ((γ₂⁻¹ * y') • Pi.single (Sum.inr (1, 0)) 1), ?_⟩
          rw [hL_eval]
          simp [hα, ← mul_assoc, mul_inv_cancel₀ hγ₂]
    have hrg1 : Module.finrank K (LinearMap.range L) = 1 := by
      rw [hrg_eq]
      have hinj : Function.Injective (LinearMap.inr K K K) := fun _ _ h => (Prod.mk.inj h).2
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self]
    omega
  have hcaseC : α = 0 → β = 0 → γ₁ = 0 → γ₂ = 0 →
      cotangentDim (Ideal.span {f}) pt hpt = 6 := by
    intro hα hβ hγ₁ hγ₂
    have hL0 : L = 0 := by
      apply LinearMap.ext; intro w
      have hw := hL_eval (eS w)
      rw [eS.symm_apply_apply] at hw
      rw [hw, hα, hβ, hγ₁, hγ₂]
      simp
    rw [hL0, LinearMap.range_zero, finrank_bot] at hrn
    omega
  have hreg_iff := isRegularLocalRing_chartLocalRing_iff_of_dim_four _ _ hpt
    (ringKrullDim_chartLocalRing_hypersurface_eq_four f hf hsing _ hpt)
  have h4_iff : cotangentDim (Ideal.span {f}) pt hpt = 4 ↔ α ≠ 0 := by
    constructor
    · intro h4 hα
      by_cases hne : β ≠ 0 ∨ γ₁ ≠ 0 ∨ γ₂ ≠ 0
      · have := hcaseB hα hne; omega
      · push Not at hne
        have := hcaseC hα hne.1 hne.2.1 hne.2.2; omega
    · exact hcaseA
  have h5_iff : cotangentDim (Ideal.span {f}) pt hpt = 5 ↔ α = 0 ∧ (β ≠ 0 ∨ γ₁ ≠ 0 ∨ γ₂ ≠ 0) := by
    constructor
    · intro h5
      by_cases hα : α = 0
      · refine ⟨hα, ?_⟩
        by_contra hne; push Not at hne
        have := hcaseC hα hne.1 hne.2.1 hne.2.2; omega
      · have := hcaseA hα; omega
    · rintro ⟨hα, hne⟩; exact hcaseB hα hne
  have h6_iff : cotangentDim (Ideal.span {f}) pt hpt = 6 ↔ α = 0 ∧ β = 0 ∧ γ₁ = 0 ∧ γ₂ = 0 := by
    constructor
    · intro h6
      by_cases hα : α = 0
      · by_cases hne : β ≠ 0 ∨ γ₁ ≠ 0 ∨ γ₂ ≠ 0
        · have := hcaseB hα hne; omega
        · push Not at hne; exact ⟨hα, hne.1, hne.2.1, hne.2.2⟩
      · have := hcaseA hα; omega
    · rintro ⟨hα, hβ, hγ₁, hγ₂⟩; exact hcaseC hα hβ hγ₁ hγ₂
  exact ⟨hreg_iff.trans h4_iff, h4_iff, h5_iff, h6_iff⟩

end Section5

-- ============================================================================
-- SECTION 6: Normal quartic cone S_4 ⊂ A^5 and cubic Hankel determinant test
-- ============================================================================

section Section6

/-- The six quadric generators of `quarticConeIdeal k`. -/
noncomputable def quarticGen (k : Type*) [CommRing k] : Fin 6 → MvPolynomial (Fin 5) k
  | ⟨0, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
  | ⟨1, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2
  | ⟨2, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 3
  | ⟨3, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2
  | ⟨4, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 4 - MvPolynomial.X 2 * MvPolynomial.X 3
  | ⟨5, _⟩ => MvPolynomial.X 2 * MvPolynomial.X 4 - MvPolynomial.X 3 ^ 2

lemma quarticConeIdeal_eq_span_range (k : Type*) [CommRing k] :
    quarticConeIdeal k = Ideal.span (Set.range (quarticGen k)) := by
  rw [quarticConeIdeal]
  congr 1
  ext g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  · rintro ⟨m, rfl⟩
    fin_cases m
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

lemma quarticGen_mem (k : Type*) [CommRing k] (m : Fin 6) :
    quarticGen k m ∈ quarticConeIdeal k := by
  rw [quarticConeIdeal_eq_span_range]
  exact Ideal.subset_span ⟨m, rfl⟩

/-- Explicit expanded formula for the `3 × 3` Hankel determinant `quarticHankelDet`. -/
lemma quarticHankelDet_eq {R : Type*} [CommRing R] (a : Fin 4 → R) :
    quarticHankelDet a =
      (a 1 * a 3 - a 2 ^ 2) - a 0 * (a 0 * a 3 - a 1 * a 2) + a 1 * (a 0 * a 2 - a 1 ^ 2) := by
  simp only [quarticHankelDet, quarticHankelMatrix, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Factorization of `quarticHankelDet` showing `q₀ = q₁ = 0 → H = 0`. -/
lemma quarticHankelDet_factor {R : Type*} [CommRing R] (a : Fin 4 → R) :
    quarticHankelDet a =
      (a 1 - a 0 ^ 2) * ((a 3 - a 0 * a 2) + a 0 * (a 2 - a 0 * a 1) - a 1 * (a 1 - a 0 ^ 2)) -
      (a 2 - a 0 * a 1) ^ 2 := by
  rw [quarticHankelDet_eq]; ring

/-- Clause 6.1: `ringKrullDim (k[x₀..x₄] / quarticConeIdeal k) ≤ 2` via integrality over `k[x₀, x₄]`. -/
lemma ringKrullDim_quarticCone_le_two (K : Type*) [Field K] :
    ringKrullDim (MvPolynomial (Fin 5) K ⧸ quarticConeIdeal K) ≤ 2 := by
  let S₄ := MvPolynomial (Fin 5) K ⧸ quarticConeIdeal K
  let x : Fin 5 → S₄ := fun j => Ideal.Quotient.mk (quarticConeIdeal K) (MvPolynomial.X j)
  have hrel : ∀ m : Fin 6, Ideal.Quotient.mk (quarticConeIdeal K) (quarticGen K m) = 0 := fun m =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (quarticGen_mem K m)
  have h0 : x 0 * x 2 - x 1 ^ 2 = 0 := by simpa [quarticGen, x] using hrel 0
  have h2 : x 0 * x 4 - x 1 * x 3 = 0 := by simpa [quarticGen, x] using hrel 2
  have h3 : x 1 * x 3 - x 2 ^ 2 = 0 := by simpa [quarticGen, x] using hrel 3
  have h5 : x 2 * x 4 - x 3 ^ 2 = 0 := by simpa [quarticGen, x] using hrel 5
  have hx2_sq : x 2 ^ 2 = x 0 * x 4 := by linear_combination -h3 - h2
  have hx1_pow4 : x 1 ^ 4 = x 0 ^ 3 * x 4 := by
    calc x 1 ^ 4 = (x 1 ^ 2) ^ 2 := by ring
      _ = (x 0 * x 2) ^ 2 := by rw [show x 1 ^ 2 = x 0 * x 2 by linear_combination -h0]
      _ = x 0 ^ 2 * x 2 ^ 2 := by ring
      _ = x 0 ^ 2 * (x 0 * x 4) := by rw [hx2_sq]
      _ = x 0 ^ 3 * x 4 := by ring
  have hx3_pow4 : x 3 ^ 4 = x 0 * x 4 ^ 3 := by
    calc x 3 ^ 4 = (x 3 ^ 2) ^ 2 := by ring
      _ = (x 2 * x 4) ^ 2 := by rw [show x 3 ^ 2 = x 2 * x 4 by linear_combination -h5]
      _ = x 2 ^ 2 * x 4 ^ 2 := by ring
      _ = (x 0 * x 4) * x 4 ^ 2 := by rw [hx2_sq]
      _ = x 0 * x 4 ^ 3 := by ring
  let g : MvPolynomial (Fin 2) K →ₐ[K] S₄ := MvPolynomial.aeval ![x 0, x 4]
  have hg_int : g.toRingHom.IsIntegral := by
    let _ : Algebra (MvPolynomial (Fin 2) K) S₄ := g.toRingHom.toAlgebra
    have hx0_int : IsIntegral (MvPolynomial (Fin 2) K) (x 0) :=
      ⟨Polynomial.X - Polynomial.C (MvPolynomial.X 0), Polynomial.monic_X_sub_C _, by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change x 0 - g (MvPolynomial.X 0) = 0; simp [g]⟩
    have hx4_int : IsIntegral (MvPolynomial (Fin 2) K) (x 4) :=
      ⟨Polynomial.X - Polynomial.C (MvPolynomial.X 1), Polynomial.monic_X_sub_C _, by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change x 4 - g (MvPolynomial.X 1) = 0; simp [g]⟩
    have hx2_int : IsIntegral (MvPolynomial (Fin 2) K) (x 2) :=
      ⟨Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), by
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
          change x 2 ^ 2 - g (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
          simp [g, hx2_sq]⟩
    have hx1_int : IsIntegral (MvPolynomial (Fin 2) K) (x 1) :=
      ⟨Polynomial.X ^ 4 - Polynomial.C (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), by
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
          change x 1 ^ 4 - g (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1) = 0
          simp [g, hx1_pow4]⟩
    have hx3_int : IsIntegral (MvPolynomial (Fin 2) K) (x 3) :=
      ⟨Polynomial.X ^ 4 - Polynomial.C (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3),
        Polynomial.monic_X_pow_sub_C _ (by norm_num), by
          simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
          change x 3 ^ 4 - g (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3) = 0
          simp [g, hx3_pow4]⟩
    intro z
    change IsIntegral (MvPolynomial (Fin 2) K) z
    obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction poly using MvPolynomial.induction_on with
    | C c =>
      exact ⟨Polynomial.X - Polynomial.C (MvPolynomial.C c), Polynomial.monic_X_sub_C _, by
        simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        change Ideal.Quotient.mk (quarticConeIdeal K) (MvPolynomial.C c) - g (MvPolynomial.C c) = 0
        have h1 : g (MvPolynomial.C c) = algebraMap K S₄ c := by simp [g]
        rw [h1]; exact sub_self _⟩
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p j hp =>
      rw [map_mul]
      refine hp.mul ?_
      fin_cases j
      · exact hx0_int
      · exact hx1_int
      · exact hx2_int
      · exact hx3_int
      · exact hx4_int
  calc ringKrullDim S₄
      ≤ ringKrullDim (MvPolynomial (Fin 2) K) := ringKrullDim_le_of_isIntegral g.toRingHom hg_int
    _ = 2 := by rw [ringKrullDim_mvPolynomial_fin K 2]; rfl

/-- Helper: every element of an ideal generated by nilpotent elements in a commutative ring is nilpotent. -/
lemma isNilpotent_of_mem_span {R : Type*} [CommRing R] {S : Set R}
    (hS : ∀ x ∈ S, IsNilpotent x) {y : R} (hy : y ∈ Ideal.span S) : IsNilpotent y := by
  refine Submodule.span_induction ?_ IsNilpotent.zero
    (fun a b _ _ ha hb => (Commute.all a b).isNilpotent_add ha hb)
    (fun c a _ ha => (Commute.all c a).isNilpotent_mul_left ha) hy
  exact hS

/-- Abstract Branch 1 helper for the affine tangent bundle of `S_4` on `D(p₀)`. -/
lemma ringKrullDim_quarticTanBundle_away_p0_le_four {K B : Type*} [Field K] [CommRing B]
    [Algebra K B] (φ : MvPolynomial (Fin 5) K →ₐ[K] B) (a : Fin 4 → B)
    (hker : quarticConeIdeal K ≤ RingHom.ker φ.toRingHom)
    (ht0 : φ (MvPolynomial.X 2) - 2 * φ (MvPolynomial.X 1) * a 0 + φ (MvPolynomial.X 0) * a 1 = 0)
    (ht1 : φ (MvPolynomial.X 3) - φ (MvPolynomial.X 2) * a 0 - φ (MvPolynomial.X 1) * a 1 +
      φ (MvPolynomial.X 0) * a 2 = 0)
    (ht2 : φ (MvPolynomial.X 4) - φ (MvPolynomial.X 3) * a 0 - φ (MvPolynomial.X 1) * a 2 +
      φ (MvPolynomial.X 0) * a 3 = 0)
    (hunit : IsUnit (φ (MvPolynomial.X 0)))
    (hgen : ∀ (rg : Subring B),
      (∀ g : MvPolynomial (Fin 5) K, φ g ∈ rg) →
      (∀ i : Fin 4, a i ∈ rg) →
      (∃ y ∈ rg, y * φ (MvPolynomial.X 0) = 1) →
      ∀ z : B, z ∈ rg) :
    ringKrullDim B ≤ 4 := by
  let S₄ := MvPolynomial (Fin 5) K ⧸ quarticConeIdeal K
  have _ : IsNoetherianRing S₄ := inferInstance
  have hS : ringKrullDim S₄ ≤ 2 := ringKrullDim_quarticCone_le_two K
  let φS : S₄ →+* B := Ideal.Quotient.lift (quarticConeIdeal K) φ.toRingHom (fun _ hx => hker hx)
  let s : S₄ := Ideal.Quotient.mk (quarticConeIdeal K) (MvPolynomial.X 0)
  have hφS_unit : IsUnit (φS s) := hunit
  let locHom : Localization.Away s →+* B :=
    IsLocalization.Away.lift (S := Localization.Away s) (g := φS) s hφS_unit
  let Φ : Polynomial (Localization.Away s) →+* B := Polynomial.eval₂RingHom locHom (a 0)
  have hΦ_surj : Function.Surjective Φ := by
    let rg : Subring B := Φ.range
    have hloc_mem : ∀ z : Localization.Away s, locHom z ∈ rg := fun z =>
      ⟨Polynomial.C z, by simp [Φ]⟩
    have hφ_mem : ∀ g : MvPolynomial (Fin 5) K, φ g ∈ rg := fun g => by
      have h := hloc_mem (algebraMap S₄ (Localization.Away s) (Ideal.Quotient.mk (quarticConeIdeal K) g))
      rw [IsLocalization.Away.lift_eq (S := Localization.Away s) (g := φS) s hφS_unit] at h
      exact h
    have ha0_mem : a 0 ∈ rg := ⟨Polynomial.X, by simp [Φ]⟩
    have hinv_mem : ∃ y ∈ rg, y * φ (MvPolynomial.X 0) = 1 := by
      let u : Submonoid.powers s := ⟨s, 1, pow_one _⟩
      refine ⟨locHom (IsLocalization.mk' (Localization.Away s) 1 u), hloc_mem _, ?_⟩
      have hspec := IsLocalization.mk'_spec' (Localization.Away s) 1 u
      have h1 : locHom (IsLocalization.mk' (Localization.Away s) 1 u) *
          locHom (algebraMap S₄ (Localization.Away s) s) = 1 := by
        rw [← map_mul, mul_comm]
        change locHom (algebraMap S₄ (Localization.Away s) u.1 *
          IsLocalization.mk' (Localization.Away s) 1 u) = 1
        rw [hspec, map_one, map_one]
      rw [IsLocalization.Away.lift_eq (S := Localization.Away s) (g := φS) s hφS_unit] at h1
      exact h1
    obtain ⟨invP, hinvP_mem, hinvP⟩ := hinv_mem
    have ha1_eq : a 1 = invP * (2 * φ (MvPolynomial.X 1) * a 0 - φ (MvPolynomial.X 2)) := by
      have h1 : φ (MvPolynomial.X 0) * a 1 = 2 * φ (MvPolynomial.X 1) * a 0 - φ (MvPolynomial.X 2) := by
        linear_combination ht0
      calc a 1 = 1 * a 1 := (one_mul _).symm
        _ = (invP * φ (MvPolynomial.X 0)) * a 1 := by rw [hinvP]
        _ = invP * (φ (MvPolynomial.X 0) * a 1) := by ring
        _ = invP * (2 * φ (MvPolynomial.X 1) * a 0 - φ (MvPolynomial.X 2)) := by rw [h1]
    have ha1_mem : a 1 ∈ rg := by
      rw [ha1_eq]
      exact mul_mem hinvP_mem (sub_mem (mul_mem (mul_mem (by
        have : (2 : B) = 1 + 1 := by norm_num
        rw [this]; exact add_mem rg.one_mem rg.one_mem) (hφ_mem _)) ha0_mem) (hφ_mem _))
    have ha2_eq : a 2 = invP * (φ (MvPolynomial.X 2) * a 0 + φ (MvPolynomial.X 1) * a 1 - φ (MvPolynomial.X 3)) := by
      have h1 : φ (MvPolynomial.X 0) * a 2 =
          φ (MvPolynomial.X 2) * a 0 + φ (MvPolynomial.X 1) * a 1 - φ (MvPolynomial.X 3) := by
        linear_combination ht1
      calc a 2 = 1 * a 2 := (one_mul _).symm
        _ = (invP * φ (MvPolynomial.X 0)) * a 2 := by rw [hinvP]
        _ = invP * (φ (MvPolynomial.X 0) * a 2) := by ring
        _ = invP * (φ (MvPolynomial.X 2) * a 0 + φ (MvPolynomial.X 1) * a 1 - φ (MvPolynomial.X 3)) := by rw [h1]
    have ha2_mem : a 2 ∈ rg := by
      rw [ha2_eq]
      exact mul_mem hinvP_mem (sub_mem (add_mem (mul_mem (hφ_mem _) ha0_mem) (mul_mem (hφ_mem _) ha1_mem))
        (hφ_mem _))
    have ha3_eq : a 3 = invP * (φ (MvPolynomial.X 3) * a 0 + φ (MvPolynomial.X 1) * a 2 - φ (MvPolynomial.X 4)) := by
      have h1 : φ (MvPolynomial.X 0) * a 3 =
          φ (MvPolynomial.X 3) * a 0 + φ (MvPolynomial.X 1) * a 2 - φ (MvPolynomial.X 4) := by
        linear_combination ht2
      calc a 3 = 1 * a 3 := (one_mul _).symm
        _ = (invP * φ (MvPolynomial.X 0)) * a 3 := by rw [hinvP]
        _ = invP * (φ (MvPolynomial.X 0) * a 3) := by ring
        _ = invP * (φ (MvPolynomial.X 3) * a 0 + φ (MvPolynomial.X 1) * a 2 - φ (MvPolynomial.X 4)) := by rw [h1]
    have ha3_mem : a 3 ∈ rg := by
      rw [ha3_eq]
      exact mul_mem hinvP_mem (sub_mem (add_mem (mul_mem (hφ_mem _) ha0_mem) (mul_mem (hφ_mem _) ha2_mem))
        (hφ_mem _))
    have ha_mem : ∀ i : Fin 4, a i ∈ rg := fun i => by
      fin_cases i
      · exact ha0_mem
      · exact ha1_mem
      · exact ha2_mem
      · exact ha3_mem
    exact hgen rg hφ_mem ha_mem ⟨invP, hinvP_mem, hinvP⟩
  exact ringKrullDim_le_four_of_surj_poly_away hS s Φ hΦ_surj

/-- Abstract Branch 2 helper for the affine tangent bundle of `S_4` on `V(p₀)`:
`p₁, p₂, p₃, p₄` are all nilpotent, so the quotient by `(p₁, p₂, p₃, p₄)` is a quotient of `K[a₀..a₃]`. -/
lemma ringKrullDim_quarticTanBundle_mod_p0_le_four {K B : Type*} [Field K] [CommRing B]
    [Algebra K B] (p : Fin 5 → B) (a : Fin 4 → B)
    (hp0 : p 0 = 0)
    (hq0 : p 0 * p 2 - p 1 ^ 2 = 0)
    (hq2 : p 0 * p 4 - p 1 * p 3 = 0)
    (hq3 : p 1 * p 3 - p 2 ^ 2 = 0)
    (hq5 : p 2 * p 4 - p 3 ^ 2 = 0)
    (ht2 : p 4 - p 3 * a 0 - p 1 * a 2 + p 0 * a 3 = 0)
    (hgen : ∀ (rg : Subring B),
      (∀ c : K, algebraMap K B c ∈ rg) →
      (∀ j : Fin 5, p j ∈ rg) → (∀ i : Fin 4, a i ∈ rg) → ∀ z : B, z ∈ rg) :
    ringKrullDim B ≤ 4 := by
  have hp1_sq : p 1 ^ 2 = 0 := by linear_combination -hq0 + p 2 * hp0
  have hp2_sq : p 2 ^ 2 = 0 := by linear_combination -hq3 - hq2 + p 4 * hp0
  have hp3_pow4 : p 3 ^ 4 = 0 := by
    calc p 3 ^ 4 = (p 3 ^ 2) ^ 2 := by ring
      _ = (p 2 * p 4) ^ 2 := by rw [show p 3 ^ 2 = p 2 * p 4 by linear_combination -hq5]
      _ = p 2 ^ 2 * p 4 ^ 2 := by ring
      _ = 0 := by rw [hp2_sq, zero_mul]
  have hp4_eq : p 4 = p 3 * a 0 + p 1 * a 2 := by linear_combination ht2 - a 3 * hp0
  have hp4_pow5 : p 4 ^ 5 = 0 := by
    rw [hp4_eq]
    calc (p 3 * a 0 + p 1 * a 2) ^ 5
        = p 3 ^ 4 * (p 3 * a 0 ^ 5 + 5 * a 0 ^ 4 * p 1 * a 2) +
          p 1 ^ 2 * (10 * p 3 ^ 3 * a 0 ^ 3 * a 2 ^ 2 + 10 * p 3 ^ 2 * a 0 ^ 2 * p 1 * a 2 ^ 3 +
            5 * p 3 * a 0 * p 1 ^ 2 * a 2 ^ 4 + p 1 ^ 3 * a 2 ^ 5) := by ring
      _ = 0 := by rw [hp3_pow4, hp1_sq]; ring
  let Jnil : Ideal B := Ideal.span ({p 1, p 2, p 3, p 4} : Set B)
  have hJnil : ∀ x ∈ Jnil, IsNilpotent x := fun x hx =>
    isNilpotent_of_mem_span (by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with (rfl | rfl | rfl | rfl)
      · exact ⟨2, hp1_sq⟩
      · exact ⟨2, hp2_sq⟩
      · exact ⟨4, hp3_pow4⟩
      · exact ⟨5, hp4_pow5⟩) hx
  rw [← ringKrullDim_quotient_of_isNilpotent Jnil hJnil]
  let Q := B ⧸ Jnil
  let mkQ : B →ₐ[K] Q := Ideal.Quotient.mkₐ K Jnil
  let Φ : MvPolynomial (Fin 4) K →ₐ[K] Q := MvPolynomial.aeval (fun i => mkQ (a i))
  have hΦ_surj : Function.Surjective Φ.toRingHom := by
    let rg : Subring Q := Φ.toRingHom.range
    have hK_mem : ∀ c : K, algebraMap K Q c ∈ rg := fun c =>
      ⟨MvPolynomial.C c, by change Φ (MvPolynomial.C c) = algebraMap K Q c; simp [Φ]⟩
    have ha_mem : ∀ i : Fin 4, mkQ (a i) ∈ rg := fun i =>
      ⟨MvPolynomial.X i, by change Φ (MvPolynomial.X i) = mkQ (a i); simp [Φ]⟩
    have hp_mem : ∀ j : Fin 5, mkQ (p j) ∈ rg := fun j => by
      have hzero : mkQ (p j) = 0 := by
        fin_cases j
        · simp [hp0]
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        · exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (Set.mem_insert_of_mem _ rfl))))
      rw [hzero]; exact rg.zero_mem
    intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hy : y ∈ rg.comap mkQ.toRingHom :=
      hgen (rg.comap mkQ.toRingHom) (fun c => by
        change mkQ (algebraMap K B c) ∈ rg; rw [mkQ.commutes]; exact hK_mem c) hp_mem ha_mem y
    exact hy
  calc ringKrullDim Q
      ≤ ringKrullDim (MvPolynomial (Fin 4) K) := ringKrullDim_le_of_surjective Φ.toRingHom hΦ_surj
    _ = 4 := by rw [ringKrullDim_mvPolynomial_fin K 4]; rfl

/-- Krull dimension of the affine tangent bundle of the normal quartic cone `S_4` is at most 4. -/
lemma ringKrullDim_affineTangentBundle_quarticCone_le_four (K : Type*) [Field K] :
    ringKrullDim (AffineTangentBundleRing (quarticConeIdeal K)) ≤ 4 := by
  let T := AffineTangentBundleRing (quarticConeIdeal K)
  have _ : Algebra.FiniteType K T :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  let mkT : MvPolynomial (Fin 5 ⊕ Fin 4) K →ₐ[K] T := Ideal.Quotient.mkₐ K _
  let φT : MvPolynomial (Fin 5) K →ₐ[K] T := mkT.comp (MvPolynomial.rename Sum.inl)
  let pT : Fin 5 → T := fun j => φT (MvPolynomial.X j)
  let aT : Fin 4 → T := fun i => mkT (MvPolynomial.X (Sum.inr i))
  have hkerT : quarticConeIdeal K ≤ RingHom.ker φT.toRingHom := by
    intro g hg
    change Ideal.Quotient.mk _ (MvPolynomial.rename Sum.inl g) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨g, hg, rfl⟩))
  have htanT : ∀ m : Fin 6,
      φT (MvPolynomial.pderiv 0 (quarticGen K m)) +
      ∑ i : Fin 4, φT (MvPolynomial.pderiv i.succ (quarticGen K m)) * aT i = 0 := by
    intro m
    have hmem : MvPolynomial.rename Sum.inl (MvPolynomial.pderiv 0 (quarticGen K m)) +
        ∑ i : Fin 4, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i.succ (quarticGen K m)) *
          MvPolynomial.X (Sum.inr i) ∈ affineTangentBundleIdeal (quarticConeIdeal K) :=
      Ideal.subset_span (Or.inr ⟨quarticGen K m, quarticGen_mem K m, rfl⟩)
    have h0 : mkT (MvPolynomial.rename Sum.inl (MvPolynomial.pderiv 0 (quarticGen K m)) +
        ∑ i : Fin 4, MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i.succ (quarticGen K m)) *
          MvPolynomial.X (Sum.inr i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa [φT, aT, map_add, map_sum, map_mul] using h0
  have hpderiv_X_eq : ∀ (i j : Fin 5),
      MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin 5) K) =
        if i = j then 1 else 0 := fun i j => by
    by_cases h : i = j
    · subst h; simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X, Ne.symm h, h]
  have ht0T : pT 2 - 2 * pT 1 * aT 0 + pT 0 * aT 1 = 0 := by
    have h := htanT 0
    have hd0 : MvPolynomial.pderiv 0 (quarticGen K 0) = MvPolynomial.X 2 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd1 : MvPolynomial.pderiv 1 (quarticGen K 0) = -(2 * MvPolynomial.X 1) := by
      simp [quarticGen, hpderiv_X_eq]
    have hd2 : MvPolynomial.pderiv 2 (quarticGen K 0) = MvPolynomial.X 0 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd3 : MvPolynomial.pderiv 3 (quarticGen K 0) = 0 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd4 : MvPolynomial.pderiv 4 (quarticGen K 0) = 0 := by
      simp [quarticGen, hpderiv_X_eq]
    rw [Fin.sum_univ_four] at h
    change φT (MvPolynomial.pderiv 0 (quarticGen K 0)) +
      (φT (MvPolynomial.pderiv 1 (quarticGen K 0)) * aT 0 +
       φT (MvPolynomial.pderiv 2 (quarticGen K 0)) * aT 1 +
       φT (MvPolynomial.pderiv 3 (quarticGen K 0)) * aT 2 +
       φT (MvPolynomial.pderiv 4 (quarticGen K 0)) * aT 3) = 0 at h
    rw [hd0, hd1, hd2, hd3, hd4, map_neg, map_mul, map_ofNat, map_zero] at h
    change pT 2 + (-(2 * pT 1) * aT 0 + pT 0 * aT 1 + 0 * aT 2 + 0 * aT 3) = 0 at h
    linear_combination h
  have ht1T : pT 3 - pT 2 * aT 0 - pT 1 * aT 1 + pT 0 * aT 2 = 0 := by
    have h := htanT 1
    have hd0 : MvPolynomial.pderiv 0 (quarticGen K 1) = MvPolynomial.X 3 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd1 : MvPolynomial.pderiv 1 (quarticGen K 1) = -MvPolynomial.X 2 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd2 : MvPolynomial.pderiv 2 (quarticGen K 1) = -MvPolynomial.X 1 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd3 : MvPolynomial.pderiv 3 (quarticGen K 1) = MvPolynomial.X 0 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd4 : MvPolynomial.pderiv 4 (quarticGen K 1) = 0 := by
      simp [quarticGen, hpderiv_X_eq]
    rw [Fin.sum_univ_four] at h
    change φT (MvPolynomial.pderiv 0 (quarticGen K 1)) +
      (φT (MvPolynomial.pderiv 1 (quarticGen K 1)) * aT 0 +
       φT (MvPolynomial.pderiv 2 (quarticGen K 1)) * aT 1 +
       φT (MvPolynomial.pderiv 3 (quarticGen K 1)) * aT 2 +
       φT (MvPolynomial.pderiv 4 (quarticGen K 1)) * aT 3) = 0 at h
    rw [hd0, hd1, hd2, hd3, hd4, map_neg, map_neg, map_zero] at h
    change pT 3 + (-pT 2 * aT 0 + -pT 1 * aT 1 + pT 0 * aT 2 + 0 * aT 3) = 0 at h
    linear_combination h
  have ht2T : pT 4 - pT 3 * aT 0 - pT 1 * aT 2 + pT 0 * aT 3 = 0 := by
    have h := htanT 2
    have hd0 : MvPolynomial.pderiv 0 (quarticGen K 2) = MvPolynomial.X 4 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd1 : MvPolynomial.pderiv 1 (quarticGen K 2) = -MvPolynomial.X 3 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd2 : MvPolynomial.pderiv 2 (quarticGen K 2) = 0 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd3 : MvPolynomial.pderiv 3 (quarticGen K 2) = -MvPolynomial.X 1 := by
      simp [quarticGen, hpderiv_X_eq]
    have hd4 : MvPolynomial.pderiv 4 (quarticGen K 2) = MvPolynomial.X 0 := by
      simp [quarticGen, hpderiv_X_eq]
    rw [Fin.sum_univ_four] at h
    change φT (MvPolynomial.pderiv 0 (quarticGen K 2)) +
      (φT (MvPolynomial.pderiv 1 (quarticGen K 2)) * aT 0 +
       φT (MvPolynomial.pderiv 2 (quarticGen K 2)) * aT 1 +
       φT (MvPolynomial.pderiv 3 (quarticGen K 2)) * aT 2 +
       φT (MvPolynomial.pderiv 4 (quarticGen K 2)) * aT 3) = 0 at h
    rw [hd0, hd1, hd2, hd3, hd4, map_neg, map_neg, map_zero] at h
    change pT 4 + (-pT 3 * aT 0 + 0 * aT 1 + -pT 1 * aT 2 + pT 0 * aT 3) = 0 at h
    linear_combination h
  refine le_trans (ringKrullDim_le_max_away_quotient (k := K) (pT 0)) (max_le ?_ ?_)
  · -- Branch 1: `Localization.Away (pT 0)`
    let B := Localization.Away (pT 0)
    let toB : T →ₐ[K] B := IsScalarTower.toAlgHom K T B
    refine ringKrullDim_quarticTanBundle_away_p0_le_four (toB.comp φT) (fun i => toB (aT i))
      (fun g hg => by
        change toB (φT g) = 0
        have : φT g = 0 := hkerT hg
        rw [this, map_zero])
      (by simpa [pT, map_add, map_sub, map_mul, map_ofNat] using congr_arg toB ht0T)
      (by simpa [pT, map_add, map_sub, map_mul] using congr_arg toB ht1T)
      (by simpa [pT, map_add, map_sub, map_mul] using congr_arg toB ht2T)
      (IsLocalization.Away.algebraMap_isUnit (pT 0)) ?_
    intro rg hφ_mem ha_mem hinv
    refine subring_localization_away_eq_top (pT 0) rg ?_ hinv
    intro x
    obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction poly using MvPolynomial.induction_on with
    | C c =>
      have h1 : algebraMap T B (Ideal.Quotient.mk _ (MvPolynomial.C c)) = (toB.comp φT) (MvPolynomial.C c) := by
        change toB (mkT (MvPolynomial.C c)) = toB (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.C c)))
        simp
      rw [h1]; exact hφ_mem _
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      rcases v with (j | i)
      · have h1 : algebraMap T B (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j))) =
            (toB.comp φT) (MvPolynomial.X j) := by
          change toB (mkT (MvPolynomial.X (Sum.inl j))) =
            toB (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.X j)))
          simp
        rw [h1]; exact hφ_mem _
      · exact ha_mem i
  · -- Branch 2: `T ⧸ Ideal.span {pT 0}`
    let T₁ := T ⧸ Ideal.span {pT 0}
    let toT₁ : T →ₐ[K] T₁ := Ideal.Quotient.mkₐ K (Ideal.span {pT 0})
    have hqT : ∀ m : Fin 6, φT (quarticGen K m) = 0 := fun m => hkerT (quarticGen_mem K m)
    have hq0T : pT 0 * pT 2 - pT 1 ^ 2 = 0 := by
      have h := hqT 0; change φT (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) = 0 at h
      rw [map_sub, map_mul, map_pow] at h; exact h
    have hq2T : pT 0 * pT 4 - pT 1 * pT 3 = 0 := by
      have h := hqT 2; change φT (MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 3) = 0 at h
      rw [map_sub, map_mul, map_mul] at h; exact h
    have hq3T : pT 1 * pT 3 - pT 2 ^ 2 = 0 := by
      have h := hqT 3; change φT (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2) = 0 at h
      rw [map_sub, map_mul, map_pow] at h; exact h
    have hq5T : pT 2 * pT 4 - pT 3 ^ 2 = 0 := by
      have h := hqT 5; change φT (MvPolynomial.X 2 * MvPolynomial.X 4 - MvPolynomial.X 3 ^ 2) = 0 at h
      rw [map_sub, map_mul, map_pow] at h; exact h
    refine ringKrullDim_quarticTanBundle_mod_p0_le_four (K := K) (fun j => toT₁ (pT j)) (fun i => toT₁ (aT i))
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (pT 0))))
      (by have h := congr_arg toT₁ hq0T; rw [map_sub, map_mul, map_pow, map_zero] at h; exact h)
      (by have h := congr_arg toT₁ hq2T; rw [map_sub, map_mul, map_mul, map_zero] at h; exact h)
      (by have h := congr_arg toT₁ hq3T; rw [map_sub, map_mul, map_pow, map_zero] at h; exact h)
      (by have h := congr_arg toT₁ hq5T; rw [map_sub, map_mul, map_pow, map_zero] at h; exact h)
      (by have h := congr_arg toT₁ ht2T; rw [map_add, map_sub, map_sub, map_mul, map_mul, map_mul, map_zero] at h; exact h) ?_
    intro rg hK_mem hp_mem ha_mem z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change toT₁ x ∈ rg
    obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction poly using MvPolynomial.induction_on with
    | C c =>
      have h1 : toT₁ (Ideal.Quotient.mk (affineTangentBundleIdeal (quarticConeIdeal K)) (MvPolynomial.C c)) =
          toT₁ (algebraMap K T c) := rfl
      rw [h1, toT₁.commutes]; exact hK_mem c
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, map_mul]
      refine mul_mem hp ?_
      rcases v with (j | i)
      · have h1 : toT₁ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl j))) = toT₁ (pT j) := by
          change toT₁ (mkT (MvPolynomial.X (Sum.inl j))) =
            toT₁ (mkT (MvPolynomial.rename Sum.inl (MvPolynomial.X j)))
          simp
        rw [h1]; exact hp_mem j
      · exact ha_mem i

/-- Clause 6.2: `ringKrullDim (CyclicChartRing 2 (quarticConeIdeal K)) ≤ 4`. -/
lemma ringKrullDim_cyclicChart_quarticCone_le_four (K : Type*) [Field K] :
    ringKrullDim (CyclicChartRing 2 (quarticConeIdeal K)) ≤ 4 :=
  ringKrullDim_cyclicChart_le_four (quarticConeIdeal K)
    (ringKrullDim_quarticCone_le_two K)
    (ringKrullDim_affineTangentBundle_quarticCone_le_four K)

/-- Exact formula for `cyclicRem` of any degree-2 quadratic `X_j * X_l` in length 2. -/
lemma cyclicRem_mul_X_deg2 {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {d : ℕ}
    (c : Fin 2 → R) (a : Fin d → Fin 2 → R) (j l : Fin (d + 1)) :
    let α : Fin (d + 1) → R := Fin.cons 1 (fun i => a i 1)
    let β : Fin (d + 1) → R := Fin.cons 0 (fun i => a i 0)
    (cyclicRem (k := k) c a (MvPolynomial.X j * MvPolynomial.X l)).coeff 0 =
      β j * β l - α j * α l * c 0 ∧
    (cyclicRem (k := k) c a (MvPolynomial.X j * MvPolynomial.X l)).coeff 1 =
      α j * β l + β j * α l - α j * α l * c 1 := by
  intro α β
  nontriviality R
  have hX : ∀ t : Fin (d + 1),
      cyclicLift (k := k) a (MvPolynomial.X t) = Polynomial.C (β t) + Polynomial.C (α t) * Polynomial.X := by
    intro t
    refine Fin.cases ?_ (fun i => ?_) t
    · simp [cyclicLift, α, β]
    · simp [cyclicLift, α, β, Fin.sum_univ_two]
  have hP : monicPoly c = Polynomial.X ^ 2 + Polynomial.C (c 1) * Polynomial.X + Polynomial.C (c 0) := by
    simp [monicPoly, Fin.sum_univ_two]; ring
  have hdiv : cyclicLift (k := k) a (MvPolynomial.X j * MvPolynomial.X l) =
      monicPoly c * Polynomial.C (α j * α l) +
      (Polynomial.C (β j * β l - α j * α l * c 0) +
       Polynomial.C (α j * β l + β j * α l - α j * α l * c 1) * Polynomial.X) := by
    rw [map_mul, hX j, hX l, hP]
    simp only [map_sub, map_add, map_mul]
    ring
  have hrem_eq : cyclicRem (k := k) c a (MvPolynomial.X j * MvPolynomial.X l) =
      Polynomial.C (β j * β l - α j * α l * c 0) +
      Polynomial.C (α j * β l + β j * α l - α j * α l * c 1) * Polynomial.X := by
    have hdvd0 : (monicPoly c * Polynomial.C (α j * α l)) %ₘ monicPoly c = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (monicPoly_monic c)).mpr (dvd_mul_right _ _)
    rw [cyclicRem, hdiv, Polynomial.add_modByMonic, hdvd0, zero_add]
    refine Polynomial.modByMonic_eq_self_iff (monicPoly_monic c) |>.mpr ?_
    rw [monicPoly_degree c]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have h1 : (Polynomial.C (α j * β l + β j * α l - α j * α l * c 1)).degree ≤ 0 :=
        Polynomial.degree_C_le
      have h2 : (Polynomial.X : Polynomial R).degree ≤ 1 := Polynomial.degree_X_le
      exact lt_of_le_of_lt (add_le_add h1 h2) (by decide)
  rw [hrem_eq]
  simp [Polynomial.coeff_C, Polynomial.coeff_X]

/-- Exact evaluation of `cyclicChartEq 2 (quarticGen K m) r` in ANY `K`-algebra `R`. -/
lemma aeval_cyclicChartEq_quarticGen {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (v u : R) (b a : Fin 4 → R) :
    let pt : CyclicVar 4 2 → R := Sum.elim ![v, u] (Function.uncurry (fun i => ![b i, a i]))
    let ev := fun (m : Fin 6) (r : Fin 2) => MvPolynomial.aeval pt (cyclicChartEq 2 (quarticGen K m) r)
    (ev 0 0 = -b 0 ^ 2 - (a 1 - a 0 ^ 2) * v) ∧
    (ev 0 1 = -(a 1 - a 0 ^ 2) * u - 2 * a 0 * b 0 + b 1) ∧
    (ev 1 0 = -(b 0 * b 1) - (a 2 - a 0 * a 1) * v) ∧
    (ev 1 1 = -(a 2 - a 0 * a 1) * u - a 1 * b 0 - a 0 * b 1 + b 2) ∧
    (ev 2 0 = -(b 0 * b 2) - (a 3 - a 0 * a 2) * v) ∧
    (ev 2 1 = -(a 3 - a 0 * a 2) * u - a 2 * b 0 - a 0 * b 2 + b 3) ∧
    (ev 3 0 = (b 0 * b 2 - b 1 ^ 2) - (a 0 * a 2 - a 1 ^ 2) * v) ∧
    (ev 3 1 = -(a 0 * a 2 - a 1 ^ 2) * u + a 2 * b 0 - 2 * a 1 * b 1 + a 0 * b 2) ∧
    (ev 4 0 = (b 0 * b 3 - b 1 * b 2) - (a 0 * a 3 - a 1 * a 2) * v) ∧
    (ev 4 1 = -(a 0 * a 3 - a 1 * a 2) * u + a 3 * b 0 - a 2 * b 1 - a 1 * b 2 + a 0 * b 3) ∧
    (ev 5 0 = (b 1 * b 3 - b 2 ^ 2) - (a 1 * a 3 - a 2 ^ 2) * v) ∧
    (ev 5 1 = -(a 1 * a 3 - a 2 ^ 2) * u + a 3 * b 1 - 2 * a 2 * b 2 + a 1 * b 3) := by
  intro pt ev
  let c : Fin 2 → R := ![v, u]
  let aa : Fin 4 → Fin 2 → R := fun i => ![b i, a i]
  have hev : ∀ (m : Fin 6) (r : Fin 2), ev m r = (cyclicRem (k := K) c aa (quarticGen K m)).coeff r :=
    fun m r => aeval_cyclicChartEq (k := K) c aa (quarticGen K m) r
  have hsub : ∀ (p q : MvPolynomial (Fin 5) K) (r : ℕ),
      (cyclicRem (k := K) c aa (p - q)).coeff r =
        (cyclicRem (k := K) c aa p).coeff r - (cyclicRem (k := K) c aa q).coeff r := by
    intro p q r
    simp only [cyclicRem, map_sub, Polynomial.sub_modByMonic, Polynomial.coeff_sub]
  have hsq : ∀ j : Fin 5, (MvPolynomial.X j : MvPolynomial (Fin 5) K) ^ 2 =
      MvPolynomial.X j * MvPolynomial.X j := fun _ => pow_two _
  have hmul := cyclicRem_mul_X_deg2 (k := K) c aa
  have hc0 : (Fin.cons (1 : R) (fun i : Fin 4 => aa i 1) : Fin 5 → R) 0 = 1 := rfl
  have hc1 : (Fin.cons (1 : R) (fun i : Fin 4 => aa i 1) : Fin 5 → R) 1 = a 0 := rfl
  have hc2 : (Fin.cons (1 : R) (fun i : Fin 4 => aa i 1) : Fin 5 → R) 2 = a 1 := rfl
  have hc3 : (Fin.cons (1 : R) (fun i : Fin 4 => aa i 1) : Fin 5 → R) 3 = a 2 := rfl
  have hc4 : (Fin.cons (1 : R) (fun i : Fin 4 => aa i 1) : Fin 5 → R) 4 = a 3 := rfl
  have hb0 : (Fin.cons (0 : R) (fun i : Fin 4 => aa i 0) : Fin 5 → R) 0 = 0 := rfl
  have hb1 : (Fin.cons (0 : R) (fun i : Fin 4 => aa i 0) : Fin 5 → R) 1 = b 0 := rfl
  have hb2 : (Fin.cons (0 : R) (fun i : Fin 4 => aa i 0) : Fin 5 → R) 2 = b 1 := rfl
  have hb3 : (Fin.cons (0 : R) (fun i : Fin 4 => aa i 0) : Fin 5 → R) 3 = b 2 := rfl
  have hb4 : (Fin.cons (0 : R) (fun i : Fin 4 => aa i 0) : Fin 5 → R) 4 = b 3 := rfl
  have hcv : c 0 = v := rfl
  have hcu : c 1 = u := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)).coeff 0 = _
    rw [hsub, hsq, (hmul 0 2).1, (hmul 1 1).1, hc0, hc1, hc2, hb0, hb1, hb2, hcv]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2)).coeff 1 = _
    rw [hsub, hsq, (hmul 0 2).2, (hmul 1 1).2, hc0, hc1, hc2, hb0, hb1, hb2, hcu]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2)).coeff 0 = _
    rw [hsub, (hmul 0 3).1, (hmul 1 2).1, hc0, hc1, hc2, hc3, hb0, hb1, hb2, hb3, hcv]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2)).coeff 1 = _
    rw [hsub, (hmul 0 3).2, (hmul 1 2).2, hc0, hc1, hc2, hc3, hb0, hb1, hb2, hb3, hcu]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 3)).coeff 0 = _
    rw [hsub, (hmul 0 4).1, (hmul 1 3).1, hc0, hc1, hc3, hc4, hb0, hb1, hb3, hb4, hcv]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 3)).coeff 1 = _
    rw [hsub, (hmul 0 4).2, (hmul 1 3).2, hc0, hc1, hc3, hc4, hb0, hb1, hb3, hb4, hcu]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2)).coeff 0 = _
    rw [hsub, hsq, (hmul 1 3).1, (hmul 2 2).1, hc1, hc2, hc3, hb1, hb2, hb3, hcv]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2)).coeff 1 = _
    rw [hsub, hsq, (hmul 1 3).2, (hmul 2 2).2, hc1, hc2, hc3, hb1, hb2, hb3, hcu]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 1 * MvPolynomial.X 4 - MvPolynomial.X 2 * MvPolynomial.X 3)).coeff 0 = _
    rw [hsub, (hmul 1 4).1, (hmul 2 3).1, hc1, hc2, hc3, hc4, hb1, hb2, hb3, hb4, hcv]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 1 * MvPolynomial.X 4 - MvPolynomial.X 2 * MvPolynomial.X 3)).coeff 1 = _
    rw [hsub, (hmul 1 4).2, (hmul 2 3).2, hc1, hc2, hc3, hc4, hb1, hb2, hb3, hb4, hcu]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 2 * MvPolynomial.X 4 - MvPolynomial.X 3 ^ 2)).coeff 0 = _
    rw [hsub, hsq, (hmul 2 4).1, (hmul 3 3).1, hc2, hc3, hc4, hb2, hb3, hb4, hcv]; ring
  · rw [hev]; change (cyclicRem (k := K) c aa (MvPolynomial.X 2 * MvPolynomial.X 4 - MvPolynomial.X 3 ^ 2)).coeff 1 = _
    rw [hsub, hsq, (hmul 2 4).2, (hmul 3 3).2, hc2, hc3, hc4, hb2, hb3, hb4, hcu]; ring

/-- Columns `c_u` and `c_b` of the reduced `3 × 2` linear system obtained by eliminating
`b₁, b₂, b₃` from `F₁(q₀) = F₁(q₁) = F₁(q₂) = 0` and substituting into `F₁(q₃), F₁(q₄), F₁(q₅)`. -/
def quarticRedU {R : Type*} [CommRing R] (a : Fin 4 → R) : Fin 3 → R
  | ⟨0, _⟩ =>
      let b1 := a 1 - a 0 ^ 2
      let b2 := (a 2 - a 0 * a 1) + a 0 * b1
      a 0 * b2 - 2 * a 1 * b1 - (a 0 * a 2 - a 1 ^ 2)
  | ⟨1, _⟩ =>
      let b1 := a 1 - a 0 ^ 2
      let b2 := (a 2 - a 0 * a 1) + a 0 * b1
      let b3 := (a 3 - a 0 * a 2) + a 0 * b2
      a 0 * b3 - a 1 * b2 - a 2 * b1 - (a 0 * a 3 - a 1 * a 2)
  | ⟨2, _⟩ =>
      let b1 := a 1 - a 0 ^ 2
      let b2 := (a 2 - a 0 * a 1) + a 0 * b1
      let b3 := (a 3 - a 0 * a 2) + a 0 * b2
      a 1 * b3 - 2 * a 2 * b2 + a 3 * b1 - (a 1 * a 3 - a 2 ^ 2)

def quarticRedB {R : Type*} [CommRing R] (a : Fin 4 → R) : Fin 3 → R
  | ⟨0, _⟩ =>
      let b1 := 2 * a 0
      let b2 := a 1 + a 0 * b1
      a 2 - 2 * a 1 * b1 + a 0 * b2
  | ⟨1, _⟩ =>
      let b1 := 2 * a 0
      let b2 := a 1 + a 0 * b1
      let b3 := a 2 + a 0 * b2
      a 3 - a 2 * b1 - a 1 * b2 + a 0 * b3
  | ⟨2, _⟩ =>
      let b1 := 2 * a 0
      let b2 := a 1 + a 0 * b1
      let b3 := a 2 + a 0 * b2
      a 3 * b1 - 2 * a 2 * b2 + a 1 * b3

/-- Exact `2 × 2` minor identities of the reduced `3 × 2` system (valid in ALL characteristics). -/
lemma quarticRed_minors {R : Type*} [CommRing R] (a : Fin 4 → R) :
    (quarticRedU a 0 * quarticRedB a 1 - quarticRedU a 1 * quarticRedB a 0 =
      -(a 1 - a 0 ^ 2) * quarticHankelDet a) ∧
    (quarticRedU a 0 * quarticRedB a 2 - quarticRedU a 2 * quarticRedB a 0 =
      -(a 2 - a 0 * a 1) * quarticHankelDet a) ∧
    (quarticRedU a 1 * quarticRedB a 2 - quarticRedU a 2 * quarticRedB a 1 =
      -(a 3 - a 0 * a 2) * quarticHankelDet a) := by
  simp only [quarticRedU, quarticRedB, quarticHankelDet_eq]
  refine ⟨by ring, by ring, by ring⟩

/-- Elimination identities over ANY `CommRing R`: vanishing of the 6 `F₁` equations yields the
explicit formulas for `b 1, b 2, b 3` and the `3 × 2` linear system in `(u, b 0)`. -/
lemma quartic_elim_of_F1 {R : Type*} [CommRing R] (u : R) (b a : Fin 4 → R)
    (h0 : -(a 1 - a 0 ^ 2) * u - 2 * a 0 * b 0 + b 1 = 0)
    (h1 : -(a 2 - a 0 * a 1) * u - a 1 * b 0 - a 0 * b 1 + b 2 = 0)
    (h2 : -(a 3 - a 0 * a 2) * u - a 2 * b 0 - a 0 * b 2 + b 3 = 0)
    (h3 : -(a 0 * a 2 - a 1 ^ 2) * u + a 2 * b 0 - 2 * a 1 * b 1 + a 0 * b 2 = 0)
    (h4 : -(a 0 * a 3 - a 1 * a 2) * u + a 3 * b 0 - a 2 * b 1 - a 1 * b 2 + a 0 * b 3 = 0)
    (h5 : -(a 1 * a 3 - a 2 ^ 2) * u + a 3 * b 1 - 2 * a 2 * b 2 + a 1 * b 3 = 0) :
    (b 1 = (a 1 - a 0 ^ 2) * u + 2 * a 0 * b 0) ∧
    (b 2 = (a 2 - a 0 * a 1) * u + a 1 * b 0 + a 0 * b 1) ∧
    (b 3 = (a 3 - a 0 * a 2) * u + a 2 * b 0 + a 0 * b 2) ∧
    (quarticRedU a 0 * u + quarticRedB a 0 * b 0 = 0) ∧
    (quarticRedU a 1 * u + quarticRedB a 1 * b 0 = 0) ∧
    (quarticRedU a 2 * u + quarticRedB a 2 * b 0 = 0) := by
  have hb1 : b 1 = (a 1 - a 0 ^ 2) * u + 2 * a 0 * b 0 := by linear_combination h0
  have hb2 : b 2 = (a 2 - a 0 * a 1) * u + a 1 * b 0 + a 0 * b 1 := by linear_combination h1
  have hb3 : b 3 = (a 3 - a 0 * a 2) * u + a 2 * b 0 + a 0 * b 2 := by linear_combination h2
  refine ⟨hb1, hb2, hb3, ?_, ?_, ?_⟩
  · simp only [quarticRedU, quarticRedB]
    rw [hb2, hb1] at h3; linear_combination h3
  · simp only [quarticRedU, quarticRedB]
    rw [hb3, hb2, hb1] at h4; linear_combination h4
  · simp only [quarticRedU, quarticRedB]
    rw [hb3, hb2, hb1] at h5; linear_combination h5

/-- Every punctual point `(0, dir)` at the vertex of the quartic cone lies on the chart. -/
lemma quarticCone_punctualPt_isChartPoint {K : Type*} [CommRing K] (dir : Fin 4 → K) :
    IsChartPoint (quarticConeIdeal K) (punctualPt 0 dir) := by
  rw [quarticConeIdeal_eq_span_range]
  intro g hg
  rw [cyclicChartIdeal_span (k := K) (d := 4) (n := 1)] at hg
  have hle : Ideal.span { p : MvPolynomial (CyclicVar 4 2) K |
      ∃ q ∈ Set.range (quarticGen K), ∃ r : Fin 2, p = cyclicChartEq 2 q r } ≤
      RingHom.ker (MvPolynomial.aeval (punctualPt 0 dir)).toRingHom := by
    rw [Ideal.span_le]
    rintro p ⟨_, ⟨m, rfl⟩, r, rfl⟩
    change MvPolynomial.aeval (punctualPt 0 dir) (cyclicChartEq 2 (quarticGen K m) r) = 0
    have hpt_eq : punctualPt (0 : Fin 5 → K) dir =
        Sum.elim ![(0 : K), 0] (Function.uncurry (fun i => ![(0 : K), dir i])) := by
      ext x
      rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩)
      · match j with
        | 0 => simp [punctualPt]
        | 1 => simp [punctualPt]
      · match j with
        | 0 => simp [punctualPt]
        | 1 => simp [punctualPt]
    rw [hpt_eq]
    have hev := aeval_cyclicChartEq_quarticGen (K := K) (R := K) 0 0 0 dir
    fin_cases m <;> fin_cases r
    · simpa using hev.1
    · simpa using hev.2.1
    · simpa using hev.2.2.1
    · simpa using hev.2.2.2.1
    · simpa using hev.2.2.2.2.1
    · simpa using hev.2.2.2.2.2.1
    · simpa using hev.2.2.2.2.2.2.1
    · simpa using hev.2.2.2.2.2.2.2.1
    · simpa using hev.2.2.2.2.2.2.2.2.1
    · simpa using hev.2.2.2.2.2.2.2.2.2.1
    · simpa using hev.2.2.2.2.2.2.2.2.2.2.1
    · simpa using hev.2.2.2.2.2.2.2.2.2.2.2
  have hmem := hle hg
  rwa [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_eq_eval] at hmem

/-- Abstract vanishing helper over an opaque `CommRing L`: if `F₀, F₁` vanish and either
`q₀` or `q₁` and `quarticHankelDet a` are units, then `u = v = b 0 = b 1 = b 2 = b 3 = 0`. -/
lemma quartic_vanish_of_unit_det {L : Type*} [CommRing L] (v u : L) (b a : Fin 4 → L)
    (hF0_0 : -b 0 ^ 2 - (a 1 - a 0 ^ 2) * v = 0)
    (hF0_1 : -(b 0 * b 1) - (a 2 - a 0 * a 1) * v = 0)
    (hF1_0 : -(a 1 - a 0 ^ 2) * u - 2 * a 0 * b 0 + b 1 = 0)
    (hF1_1 : -(a 2 - a 0 * a 1) * u - a 1 * b 0 - a 0 * b 1 + b 2 = 0)
    (hF1_2 : -(a 3 - a 0 * a 2) * u - a 2 * b 0 - a 0 * b 2 + b 3 = 0)
    (hF1_3 : -(a 0 * a 2 - a 1 ^ 2) * u + a 2 * b 0 - 2 * a 1 * b 1 + a 0 * b 2 = 0)
    (hF1_4 : -(a 0 * a 3 - a 1 * a 2) * u + a 3 * b 0 - a 2 * b 1 - a 1 * b 2 + a 0 * b 3 = 0)
    (hF1_5 : -(a 1 * a 3 - a 2 ^ 2) * u + a 3 * b 1 - 2 * a 2 * b 2 + a 1 * b 3 = 0)
    (hcase : (IsUnit (a 1 - a 0 ^ 2) ∨ IsUnit (a 2 - a 0 * a 1)) ∧ IsUnit (quarticHankelDet a)) :
    u = 0 ∧ v = 0 ∧ ∀ i : Fin 4, b i = 0 := by
  have helim := quartic_elim_of_F1 u b a hF1_0 hF1_1 hF1_2 hF1_3 hF1_4 hF1_5
  have hmin := quarticRed_minors a
  obtain ⟨hq, hu_H⟩ := hcase
  rcases hq with hu_q0 | hu_q1
  · have hu_det : IsUnit (-(a 1 - a 0 ^ 2) * quarticHankelDet a) := hu_q0.neg.mul hu_H
    have hu0 : u = 0 := by
      have hmul : (-(a 1 - a 0 ^ 2) * quarticHankelDet a) * u = 0 := by
        rw [← hmin.1]
        linear_combination quarticRedB a 1 * helim.2.2.2.1 - quarticRedB a 0 * helim.2.2.2.2.1
      exact hu_det.mul_right_eq_zero.mp hmul
    have hb0 : b 0 = 0 := by
      have hmul : (-(a 1 - a 0 ^ 2) * quarticHankelDet a) * b 0 = 0 := by
        rw [← hmin.1]
        linear_combination quarticRedU a 0 * helim.2.2.2.2.1 - quarticRedU a 1 * helim.2.2.2.1
      exact hu_det.mul_right_eq_zero.mp hmul
    have hb1 : b 1 = 0 := by rw [helim.1, hu0, hb0]; ring
    have hb2 : b 2 = 0 := by rw [helim.2.1, hu0, hb0, hb1]; ring
    have hb3 : b 3 = 0 := by rw [helim.2.2.1, hu0, hb0, hb2]; ring
    have hv0 : v = 0 := by
      have hmul : (a 1 - a 0 ^ 2) * v = 0 := by
        rw [hb0] at hF0_0; linear_combination -hF0_0
      exact hu_q0.mul_right_eq_zero.mp hmul
    exact ⟨hu0, hv0, fun i => by fin_cases i <;> assumption⟩
  · have hu_det : IsUnit (-(a 2 - a 0 * a 1) * quarticHankelDet a) := hu_q1.neg.mul hu_H
    have hu0 : u = 0 := by
      have hmul : (-(a 2 - a 0 * a 1) * quarticHankelDet a) * u = 0 := by
        rw [← hmin.2.1]
        linear_combination quarticRedB a 2 * helim.2.2.2.1 - quarticRedB a 0 * helim.2.2.2.2.2
      exact hu_det.mul_right_eq_zero.mp hmul
    have hb0 : b 0 = 0 := by
      have hmul : (-(a 2 - a 0 * a 1) * quarticHankelDet a) * b 0 = 0 := by
        rw [← hmin.2.1]
        linear_combination quarticRedU a 0 * helim.2.2.2.2.2 - quarticRedU a 2 * helim.2.2.2.1
      exact hu_det.mul_right_eq_zero.mp hmul
    have hb1 : b 1 = 0 := by rw [helim.1, hu0, hb0]; ring
    have hb2 : b 2 = 0 := by rw [helim.2.1, hu0, hb0, hb1]; ring
    have hb3 : b 3 = 0 := by rw [helim.2.2.1, hu0, hb0, hb2]; ring
    have hv0 : v = 0 := by
      have hmul : (a 2 - a 0 * a 1) * v = 0 := by
        rw [hb0, hb1] at hF0_1; linear_combination -hF0_1
      exact hu_q1.mul_right_eq_zero.mp hmul
    exact ⟨hu0, hv0, fun i => by fin_cases i <;> assumption⟩

/-- Off the cubic Hankel hypersurface (`quarticHankelDet dir ≠ 0`), the chart local ring at
`(0, dir)` is isomorphic to `k[a₀, a₁, a₂, a₃]_M` (hence regular local of Krull dimension 4
and cotangent dimension 4). -/
lemma quarticCone_smooth_of_det_ne_zero {K : Type*} [Field K] (dir : Fin 4 → K)
    (hdet : quarticHankelDet dir ≠ 0) :
    let hpt := quarticCone_punctualPt_isChartPoint dir
    IsRegularLocalRing (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt) ∧
    ringKrullDim (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt) = 4 ∧
    cotangentDim (quarticConeIdeal K) (punctualPt 0 dir) hpt = 4 := by
  intro hpt
  let L := ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt
  let toL : MvPolynomial (CyclicVar 4 2) K →ₐ[K] L :=
    (IsScalarTower.toAlgHom K (CyclicChartRing 2 (quarticConeIdeal K)) L).comp
      (Ideal.Quotient.mkₐ K (cyclicChartIdeal 2 (quarticConeIdeal K)))
  let vL : L := toL (MvPolynomial.X (Sum.inl 0))
  let uL : L := toL (MvPolynomial.X (Sum.inl 1))
  let bL : Fin 4 → L := fun i => toL (MvPolynomial.X (Sum.inr (i, 0)))
  let aL : Fin 4 → L := fun i => toL (MvPolynomial.X (Sum.inr (i, 1)))
  -- Evaluation homomorphism `L →+* K` sending `toL p ↦ eval (punctualPt 0 dir) p`
  let qM := chartPointIdeal (quarticConeIdeal K) (punctualPt 0 dir) hpt
  have hev_unit : ∀ y : qM.primeCompl,
      IsUnit (chartEvalPt (quarticConeIdeal K) (punctualPt 0 dir) hpt y.1) := by
    rintro ⟨y, hy⟩
    exact isUnit_iff_ne_zero.mpr (fun h0 => hy h0)
  let resL : L →+* K :=
    IsLocalization.lift (M := qM.primeCompl)
      (g := (chartEvalPt (quarticConeIdeal K) (punctualPt 0 dir) hpt).toRingHom) hev_unit
  have hresL_eq : ∀ y : CyclicChartRing 2 (quarticConeIdeal K),
      resL (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L y) =
        chartEvalPt (quarticConeIdeal K) (punctualPt 0 dir) hpt y := fun y =>
    IsLocalization.lift_eq (M := qM.primeCompl) (S := L) hev_unit y
  have hresL_toL : ∀ p : MvPolynomial (CyclicVar 4 2) K,
      resL (toL p) = MvPolynomial.eval (punctualPt 0 dir) p := fun p => by
    change resL (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L (Ideal.Quotient.mk _ p)) = _
    rw [hresL_eq]
    change MvPolynomial.aeval (punctualPt 0 dir) p = _
    rw [MvPolynomial.aeval_eq_eval]
  have hresL_a : ∀ i : Fin 4, resL (aL i) = dir i := fun i => by
    rw [hresL_toL]; simp [punctualPt]
  have hunit_of_res_ne : ∀ x : L, resL x ≠ 0 → IsUnit x := by
    intro x hx
    obtain ⟨⟨num, den⟩, rfl⟩ := IsLocalization.mk'_surjective qM.primeCompl x
    dsimp only at hx ⊢
    have hnum_ne : num ∈ qM.primeCompl := by
      intro h0
      apply hx
      have hspec := IsLocalization.mk'_spec' L num den
      have hr := congr_arg resL hspec
      rw [map_mul, hresL_eq, hresL_eq] at hr
      change chartEvalPt _ _ _ den.1 * resL _ = chartEvalPt _ _ _ num at hr
      have h0' : chartEvalPt (quarticConeIdeal K) (punctualPt 0 dir) hpt num = 0 := h0
      rw [h0'] at hr
      have hden_ne : chartEvalPt (quarticConeIdeal K) (punctualPt 0 dir) hpt den.1 ≠ 0 :=
        fun h => den.2 h
      exact (mul_eq_zero.mp hr).resolve_left hden_ne
    have hnum_u : IsUnit (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L num) :=
      IsLocalization.map_units L (⟨num, hnum_ne⟩ : qM.primeCompl)
    have hspec := IsLocalization.mk'_spec' L num den
    rw [← hspec] at hnum_u
    exact isUnit_of_mul_isUnit_right hnum_u
  have htoL_eq : toL = MvPolynomial.aeval (Sum.elim ![vL, uL] (Function.uncurry (fun i => ![bL i, aL i]))) := by
    apply MvPolynomial.algHom_ext
    rintro (j | ⟨i, j⟩)
    · fin_cases j <;> simp [vL, uL]
    · fin_cases j <;> simp [bL, aL]
  have hchart0 : ∀ (m : Fin 6) (r : Fin 2),
      MvPolynomial.aeval (Sum.elim ![vL, uL] (Function.uncurry (fun i => ![bL i, aL i])))
        (cyclicChartEq 2 (quarticGen K m) r) = 0 := by
    intro m r
    rw [← htoL_eq]
    have hmem : cyclicChartEq 2 (quarticGen K m) r ∈ cyclicChartIdeal 2 (quarticConeIdeal K) :=
      Ideal.subset_span ⟨quarticGen K m, quarticGen_mem K m, r, rfl⟩
    change algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L
      (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K))
        (cyclicChartEq 2 (quarticGen K m) r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hev := aeval_cyclicChartEq_quarticGen (K := K) (R := L) vL uL bL aL
  have hres_H : resL (quarticHankelDet aL) = quarticHankelDet dir := by
    rw [quarticHankelDet_eq, quarticHankelDet_eq]
    simp [map_sub, map_add, map_mul, map_pow, hresL_a]
  have hq0_or_q1 : (dir 1 - dir 0 ^ 2 ≠ 0) ∨ (dir 2 - dir 0 * dir 1 ≠ 0) := by
    by_contra h
    push Not at h
    apply hdet
    rw [quarticHankelDet_factor, h.1, h.2]
    ring
  have hu_H : IsUnit (quarticHankelDet aL) := hunit_of_res_ne _ (by rw [hres_H]; exact hdet)
  have hcase_unit :
      (IsUnit (aL 1 - aL 0 ^ 2) ∨ IsUnit (aL 2 - aL 0 * aL 1)) ∧ IsUnit (quarticHankelDet aL) := by
    refine ⟨?_, hu_H⟩
    rcases hq0_or_q1 with hq0 | hq1
    · exact Or.inl (hunit_of_res_ne _ (by simp [map_sub, map_pow, hresL_a, hq0]))
    · exact Or.inr (hunit_of_res_ne _ (by simp [map_sub, map_mul, hresL_a, hq1]))
  have huvb_zero : uL = 0 ∧ vL = 0 ∧ ∀ i : Fin 4, bL i = 0 :=
    quartic_vanish_of_unit_det vL uL bL aL
      ((hev.1).symm.trans (hchart0 0 0))
      ((hev.2.2.1).symm.trans (hchart0 1 0))
      ((hev.2.1).symm.trans (hchart0 0 1))
      ((hev.2.2.2.1).symm.trans (hchart0 1 1))
      ((hev.2.2.2.2.2.1).symm.trans (hchart0 2 1))
      ((hev.2.2.2.2.2.2.2.1).symm.trans (hchart0 3 1))
      ((hev.2.2.2.2.2.2.2.2.2.1).symm.trans (hchart0 4 1))
      ((hev.2.2.2.2.2.2.2.2.2.2.2).symm.trans (hchart0 5 1))
      hcase_unit
  -- Build exact ring isomorphism `L ≃+* Localization.AtPrime M_dir` where `M_dir = ker (aeval dir)`
  let P4 := MvPolynomial (Fin 4) K
  let Mdir : Ideal P4 := RingHom.ker (MvPolynomial.aeval dir).toRingHom
  have hMdir_max : Mdir.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (MvPolynomial.aeval dir).toRingHom
      (fun c => ⟨MvPolynomial.C c, by simp⟩)
  have _ : Mdir.IsMaximal := hMdir_max
  have _ : Mdir.IsPrime := hMdir_max.isPrime
  let Rdir := Localization.AtPrime Mdir
  let projP : MvPolynomial (CyclicVar 4 2) K →ₐ[K] P4 :=
    MvPolynomial.aeval (Sum.elim ![0, 0] (Function.uncurry (fun i => ![0, MvPolynomial.X i])))
  have hprojP_ker : cyclicChartIdeal 2 (quarticConeIdeal K) ≤ RingHom.ker projP.toRingHom := by
    rw [quarticConeIdeal_eq_span_range, cyclicChartIdeal_span (k := K) (d := 4) (n := 1), Ideal.span_le]
    rintro p ⟨_, ⟨m, rfl⟩, r, rfl⟩
    change projP (cyclicChartEq 2 (quarticGen K m) r) = 0
    have hevP := aeval_cyclicChartEq_quarticGen (K := K) (R := P4) 0 0 0 (fun i => MvPolynomial.X i)
    fin_cases m <;> fin_cases r
    · simpa [projP] using hevP.1
    · simpa [projP] using hevP.2.1
    · simpa [projP] using hevP.2.2.1
    · simpa [projP] using hevP.2.2.2.1
    · simpa [projP] using hevP.2.2.2.2.1
    · simpa [projP] using hevP.2.2.2.2.2.1
    · simpa [projP] using hevP.2.2.2.2.2.2.1
    · simpa [projP] using hevP.2.2.2.2.2.2.2.1
    · simpa [projP] using hevP.2.2.2.2.2.2.2.2.1
    · simpa [projP] using hevP.2.2.2.2.2.2.2.2.2.1
    · simpa [projP] using hevP.2.2.2.2.2.2.2.2.2.2.1
    · simpa [projP] using hevP.2.2.2.2.2.2.2.2.2.2.2
  let projC : CyclicChartRing 2 (quarticConeIdeal K) →ₐ[K] P4 :=
    Ideal.Quotient.liftₐ _ projP hprojP_ker
  have haeval_projP : (MvPolynomial.aeval dir).comp projP = MvPolynomial.aeval (punctualPt 0 dir) := by
    apply MvPolynomial.algHom_ext
    rintro (j | ⟨i, j⟩)
    · fin_cases j <;> simp [projP, punctualPt]
    · fin_cases j <;> simp [projP, punctualPt]
  have hfwd_unit : ∀ y : qM.primeCompl, IsUnit (algebraMap P4 Rdir (projC y.1)) := by
    rintro ⟨y, hy⟩
    obtain ⟨poly, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hnotM : projP poly ∈ Mdir.primeCompl := by
      intro hmem
      apply hy
      change MvPolynomial.aeval (punctualPt 0 dir) poly = 0
      rw [← AlgHom.congr_fun haeval_projP poly]
      exact hmem
    exact IsLocalization.map_units Rdir (⟨projP poly, hnotM⟩ : Mdir.primeCompl)
  let fwd : L →+* Rdir :=
    IsLocalization.lift (M := qM.primeCompl) (g := (algebraMap P4 Rdir).comp projC.toRingHom) hfwd_unit
  have hfwd_eq : ∀ y : CyclicChartRing 2 (quarticConeIdeal K),
      fwd (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L y) = algebraMap P4 Rdir (projC y) :=
    fun y => IsLocalization.lift_eq (M := qM.primeCompl) (S := L) hfwd_unit y
  let inclP : P4 →ₐ[K] CyclicChartRing 2 (quarticConeIdeal K) :=
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (i, 1))))
  have hbwd_unit : ∀ y : Mdir.primeCompl, IsUnit (algebraMap _ L (inclP y.1)) := by
    rintro ⟨poly, hpoly⟩
    have hnotqM : inclP poly ∈ qM.primeCompl := by
      intro hmem
      apply hpoly
      have hcomp : (chartEvalPt (quarticConeIdeal K) (punctualPt 0 dir) hpt).comp inclP =
          MvPolynomial.aeval dir := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, inclP, MvPolynomial.aeval_X]
        change MvPolynomial.aeval (punctualPt 0 dir) (MvPolynomial.X (Sum.inr (i, 1))) = dir i
        simp [punctualPt]
      change MvPolynomial.aeval dir poly = 0
      rw [← AlgHom.congr_fun hcomp poly]
      exact hmem
    exact IsLocalization.map_units L (⟨inclP poly, hnotqM⟩ : qM.primeCompl)
  let bwd : Rdir →+* L :=
    IsLocalization.lift (M := Mdir.primeCompl) (g := (algebraMap _ L).comp inclP.toRingHom) hbwd_unit
  have hbwd_eq : ∀ y : P4,
      bwd (algebraMap P4 Rdir y) = algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L (inclP y) :=
    fun y => IsLocalization.lift_eq (M := Mdir.primeCompl) (S := Rdir) hbwd_unit y
  have hprojC_C : ∀ c : K,
      projC (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.C c)) =
        MvPolynomial.C c := fun c => by
    change projP (MvPolynomial.C c) = MvPolynomial.C c
    exact MvPolynomial.aeval_C _ c
  have hinclP_C : ∀ c : K,
      inclP (MvPolynomial.C c) =
        Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.C c) := fun c => by
    change MvPolynomial.aeval _ (MvPolynomial.C c) = _
    rw [MvPolynomial.aeval_C]; rfl
  have hinclP_X : ∀ i : Fin 4,
      inclP (MvPolynomial.X i) =
        Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.X (Sum.inr (i, 1))) :=
    fun i => MvPolynomial.aeval_X _ i
  have hbf : bwd.comp fwd = RingHom.id L := by
    apply IsLocalization.ringHom_ext qM.primeCompl
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change bwd (fwd (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L
        (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.C c)))) =
        algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L
          (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.C c))
      rw [hfwd_eq, hprojC_C, hbwd_eq, hinclP_C]
    · rintro (j | ⟨i, j⟩)
      · fin_cases j
        · change bwd (fwd (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L
            (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.X (Sum.inl 0))))) = vL
          rw [hfwd_eq]
          have h1 : projC (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K))
              (MvPolynomial.X (Sum.inl 0))) = 0 := by
            change projP (MvPolynomial.X (Sum.inl 0)) = 0; simp [projP]
          rw [h1, map_zero, map_zero, huvb_zero.2.1]
        · change bwd (fwd (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L
            (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.X (Sum.inl 1))))) = uL
          rw [hfwd_eq]
          have h1 : projC (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K))
              (MvPolynomial.X (Sum.inl 1))) = 0 := by
            change projP (MvPolynomial.X (Sum.inl 1)) = 0; simp [projP]
          rw [h1, map_zero, map_zero, huvb_zero.1]
      · fin_cases j
        · change bwd (fwd (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L
            (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.X (Sum.inr (i, 0)))))) = bL i
          rw [hfwd_eq]
          have h1 : projC (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K))
              (MvPolynomial.X (Sum.inr (i, 0)))) = 0 := by
            change projP (MvPolynomial.X (Sum.inr (i, 0))) = 0; simp [projP]
          rw [h1, map_zero, map_zero, huvb_zero.2.2 i]
        · change bwd (fwd (algebraMap (CyclicChartRing 2 (quarticConeIdeal K)) L
            (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K)) (MvPolynomial.X (Sum.inr (i, 1)))))) = aL i
          rw [hfwd_eq]
          have h1 : projC (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K))
              (MvPolynomial.X (Sum.inr (i, 1)))) = MvPolynomial.X i := by
            change projP (MvPolynomial.X (Sum.inr (i, 1))) = MvPolynomial.X i; simp [projP]
          rw [h1, hbwd_eq, hinclP_X]
          rfl
  have hfb : fwd.comp bwd = RingHom.id Rdir := by
    apply IsLocalization.ringHom_ext Mdir.primeCompl
    apply MvPolynomial.ringHom_ext
    · intro c
      change fwd (bwd (algebraMap P4 Rdir (MvPolynomial.C c))) = algebraMap P4 Rdir (MvPolynomial.C c)
      rw [hbwd_eq, hinclP_C, hfwd_eq, hprojC_C]
    · intro i
      change fwd (bwd (algebraMap P4 Rdir (MvPolynomial.X i))) = algebraMap P4 Rdir (MvPolynomial.X i)
      rw [hbwd_eq, hinclP_X, hfwd_eq]
      have h1 : projC (Ideal.Quotient.mk (cyclicChartIdeal 2 (quarticConeIdeal K))
          (MvPolynomial.X (Sum.inr (i, 1)))) = MvPolynomial.X i := by
        change projP (MvPolynomial.X (Sum.inr (i, 1))) = MvPolynomial.X i; simp [projP]
      rw [h1]
  let eIso : L ≃+* Rdir :=
    { fwd with
      invFun := bwd
      left_inv := fun z => RingHom.congr_fun hbf z
      right_inv := fun z => RingHom.congr_fun hfb z }
  have hreg_Rdir : IsRegularLocalRing Rdir :=
    IsRegularRing.isRegularLocalRing_localization Mdir
  have hreg_L : IsRegularLocalRing L := IsRegularLocalRing.of_ringEquiv eIso.symm
  have hdim_L : ringKrullDim L = 4 := by
    rw [ringKrullDim_eq_of_ringEquiv eIso, IsLocalization.AtPrime.ringKrullDim_eq_height Mdir Rdir,
      mvPolynomial_isMaximal_height K 4 Mdir]
    rfl
  have hcot_L : cotangentDim (quarticConeIdeal K) (punctualPt 0 dir) hpt = 4 :=
    (isRegularLocalRing_chartLocalRing_iff_of_dim_four _ _ hpt hdim_L).mp hreg_L
  exact ⟨hreg_L, hdim_L, hcot_L⟩

/-- Fast dual-number evaluation of all 12 quartic chart equations at a first-order tangent
vector `(v = 0, u = ε u', b = ε b', a = dir + ε da)`. -/
lemma snd_dual_quartic_vanish {K : Type*} [CommRing K]
    (dir da : Fin 4 → K) (u : K) (b : Fin 4 → K)
    (h0 : -(dir 1 - dir 0 ^ 2) * u - 2 * dir 0 * b 0 + b 1 = 0)
    (h1 : -(dir 2 - dir 0 * dir 1) * u - dir 1 * b 0 - dir 0 * b 1 + b 2 = 0)
    (h2 : -(dir 3 - dir 0 * dir 2) * u - dir 2 * b 0 - dir 0 * b 2 + b 3 = 0)
    (h3 : -(dir 0 * dir 2 - dir 1 ^ 2) * u + dir 2 * b 0 - 2 * dir 1 * b 1 + dir 0 * b 2 = 0)
    (h4 : -(dir 0 * dir 3 - dir 1 * dir 2) * u + dir 3 * b 0 - dir 2 * b 1 - dir 1 * b 2 + dir 0 * b 3 = 0)
    (h5 : -(dir 1 * dir 3 - dir 2 ^ 2) * u + dir 3 * b 1 - 2 * dir 2 * b 2 + dir 1 * b 3 = 0)
    (m : Fin 6) (r : Fin 2) :
    let vD : DualNumber K := 0
    let uD : DualNumber K := TrivSqZeroExt.inr u
    let bD : Fin 4 → DualNumber K := fun i => TrivSqZeroExt.inr (b i)
    let aD : Fin 4 → DualNumber K := fun i => TrivSqZeroExt.inl (dir i) + TrivSqZeroExt.inr (da i)
    TrivSqZeroExt.snd (MvPolynomial.aeval
      (Sum.elim ![vD, uD] (Function.uncurry (fun i => ![bD i, aD i])))
      (cyclicChartEq 2 (quarticGen K m) r)) = 0 := by
  intro vD uD bD aD
  have hmul_inr : ∀ (x : DualNumber K) (c : K),
      TrivSqZeroExt.snd (x * TrivSqZeroExt.inr c) = TrivSqZeroExt.fst x * c := fun x c => by
    simp [mul_comm]
  have hfst_a : ∀ i : Fin 4, TrivSqZeroExt.fst (aD i) = dir i := fun i => by simp [aD]
  have hfst_2 : TrivSqZeroExt.fst (2 : DualNumber K) = 2 := by
    rw [← one_add_one_eq_two, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, one_add_one_eq_two]
  have hevD := aeval_cyclicChartEq_quarticGen (K := K) (R := DualNumber K) vD uD bD aD
  dsimp only at hevD
  match m, r with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 0) 0)) = 0
    rw [hevD.1]; simp [vD, bD, pow_two]
  | ⟨0, _⟩, ⟨1, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 0) 1)) = 0
    rw [hevD.2.1]
    simp only [uD, bD, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, hmul_inr,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_pow, hfst_2, hfst_a]
    exact h0
  | ⟨1, _⟩, ⟨0, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 1) 0)) = 0
    rw [hevD.2.2.1]; simp [vD, bD]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 1) 1)) = 0
    rw [hevD.2.2.2.1]
    simp only [uD, bD, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, hmul_inr,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
      hfst_a]
    exact h1
  | ⟨2, _⟩, ⟨0, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 2) 0)) = 0
    rw [hevD.2.2.2.2.1]; simp [vD, bD]
  | ⟨2, _⟩, ⟨1, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 2) 1)) = 0
    rw [hevD.2.2.2.2.2.1]
    simp only [uD, bD, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, hmul_inr,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul,
      hfst_a]
    exact h2
  | ⟨3, _⟩, ⟨0, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 3) 0)) = 0
    rw [hevD.2.2.2.2.2.2.1]; simp [vD, bD, pow_two]
  | ⟨3, _⟩, ⟨1, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 3) 1)) = 0
    rw [hevD.2.2.2.2.2.2.2.1]
    simp only [uD, bD, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, hmul_inr,
      TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow,
      hfst_2, hfst_a]
    exact h3
  | ⟨4, _⟩, ⟨0, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 4) 0)) = 0
    rw [hevD.2.2.2.2.2.2.2.2.1]; simp [vD, bD]
  | ⟨4, _⟩, ⟨1, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 4) 1)) = 0
    rw [hevD.2.2.2.2.2.2.2.2.2.1]
    simp only [uD, bD, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, hmul_inr,
      TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, hfst_a]
    exact h4
  | ⟨5, _⟩, ⟨0, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 5) 0)) = 0
    rw [hevD.2.2.2.2.2.2.2.2.2.2.1]; simp [vD, bD, pow_two]
  | ⟨5, _⟩, ⟨1, _⟩ =>
    change TrivSqZeroExt.snd (MvPolynomial.aeval _ (cyclicChartEq 2 (quarticGen K 5) 1)) = 0
    rw [hevD.2.2.2.2.2.2.2.2.2.2.2]
    simp only [uD, bD, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, hmul_inr,
      TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow,
      hfst_2, hfst_a]
    exact h5

/-- On the cubic Hankel hypersurface (`quarticHankelDet dir = 0`), the chart local ring at
`(0, dir)` has cotangent dimension at least 5 and is therefore NOT regular. -/
lemma quarticCone_singular_of_det_eq_zero {K : Type*} [Field K] (dir : Fin 4 → K)
    (hdet : quarticHankelDet dir = 0) :
    let hpt := quarticCone_punctualPt_isChartPoint dir
    5 ≤ cotangentDim (quarticConeIdeal K) (punctualPt 0 dir) hpt ∧
    ¬ IsRegularLocalRing (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt) := by
  intro hpt
  have hmin := quarticRed_minors dir
  rw [hdet, mul_zero, mul_zero, mul_zero] at hmin
  -- Construct an explicit nonzero kernel vector `(u₀, b₀)` of the `3 × 2` system
  have hex_ker : ∃ u₀ b₀ : K, (u₀ ≠ 0 ∨ b₀ ≠ 0) ∧
      (∀ m : Fin 3, quarticRedU dir m * u₀ + quarticRedB dir m * b₀ = 0) := by
    by_cases h0 : quarticRedB dir 0 ≠ 0
    · refine ⟨quarticRedB dir 0, -quarticRedU dir 0, Or.inl h0, fun m => ?_⟩
      match m with
      | ⟨0, _⟩ => change quarticRedU dir 0 * quarticRedB dir 0 + quarticRedB dir 0 * -quarticRedU dir 0 = 0; ring
      | ⟨1, _⟩ => change quarticRedU dir 1 * quarticRedB dir 0 + quarticRedB dir 1 * -quarticRedU dir 0 = 0; linear_combination -hmin.1
      | ⟨2, _⟩ => change quarticRedU dir 2 * quarticRedB dir 0 + quarticRedB dir 2 * -quarticRedU dir 0 = 0; linear_combination -hmin.2.1
    · by_cases h1 : quarticRedB dir 1 ≠ 0
      · refine ⟨quarticRedB dir 1, -quarticRedU dir 1, Or.inl h1, fun m => ?_⟩
        match m with
        | ⟨0, _⟩ => change quarticRedU dir 0 * quarticRedB dir 1 + quarticRedB dir 0 * -quarticRedU dir 1 = 0; linear_combination hmin.1
        | ⟨1, _⟩ => change quarticRedU dir 1 * quarticRedB dir 1 + quarticRedB dir 1 * -quarticRedU dir 1 = 0; ring
        | ⟨2, _⟩ => change quarticRedU dir 2 * quarticRedB dir 1 + quarticRedB dir 2 * -quarticRedU dir 1 = 0; linear_combination -hmin.2.2
      · by_cases h2 : quarticRedB dir 2 ≠ 0
        · refine ⟨quarticRedB dir 2, -quarticRedU dir 2, Or.inl h2, fun m => ?_⟩
          match m with
          | ⟨0, _⟩ => change quarticRedU dir 0 * quarticRedB dir 2 + quarticRedB dir 0 * -quarticRedU dir 2 = 0; linear_combination hmin.2.1
          | ⟨1, _⟩ => change quarticRedU dir 1 * quarticRedB dir 2 + quarticRedB dir 1 * -quarticRedU dir 2 = 0; linear_combination hmin.2.2
          | ⟨2, _⟩ => change quarticRedU dir 2 * quarticRedB dir 2 + quarticRedB dir 2 * -quarticRedU dir 2 = 0; ring
        · push Not at h0 h1 h2
          refine ⟨0, 1, Or.inr one_ne_zero, fun m => ?_⟩
          match m with
          | ⟨0, _⟩ => change quarticRedU dir 0 * 0 + quarticRedB dir 0 * 1 = 0; simp [h0]
          | ⟨1, _⟩ => change quarticRedU dir 1 * 0 + quarticRedB dir 1 * 1 = 0; simp [h1]
          | ⟨2, _⟩ => change quarticRedU dir 2 * 0 + quarticRedB dir 2 * 1 = 0; simp [h2]
  obtain ⟨u₀, b₀, hne_ub, hred_ker⟩ := hex_ker
  let b1 : K := (dir 1 - dir 0 ^ 2) * u₀ + 2 * dir 0 * b₀
  let b2 : K := (dir 2 - dir 0 * dir 1) * u₀ + dir 1 * b₀ + dir 0 * b1
  let b3 : K := (dir 3 - dir 0 * dir 2) * u₀ + dir 2 * b₀ + dir 0 * b2
  let bvec : Fin 4 → K := ![b₀, b1, b2, b3]
  -- Embed `K × (Fin 4 → K)` (dimension 5) injectively into `zariskiTangentSpace`
  let emb : (K × (Fin 4 → K)) →ₗ[K] (CyclicVar 4 2 → K) :=
    { toFun := fun ⟨t, da⟩ x => match x with
        | Sum.inl ⟨0, _⟩ => 0
        | Sum.inl ⟨1, _⟩ => t * u₀
        | Sum.inr (i, ⟨0, _⟩) => t * bvec i
        | Sum.inr (i, ⟨1, _⟩) => da i
      map_add' := fun ⟨t₁, da₁⟩ ⟨t₂, da₂⟩ => by
        ext x
        rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩)
        · match j with | 0 => simp | 1 => simp [add_mul]
        · match j with | 0 => simp [add_mul] | 1 => simp
      map_smul' := fun c ⟨t, da⟩ => by
        ext x
        rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩)
        · match j with | 0 => simp | 1 => simp [mul_assoc]
        · match j with | 0 => simp [mul_assoc] | 1 => simp }
  have hemb_inj : Function.Injective emb := by
    rintro ⟨t₁, da₁⟩ ⟨t₂, da₂⟩ h
    have hda : da₁ = da₂ := by
      ext i
      exact congr_fun h (Sum.inr (i, 1))
    have ht : t₁ = t₂ := by
      rcases hne_ub with hu | hb
      · have h1 : t₁ * u₀ = t₂ * u₀ := congr_fun h (Sum.inl 1)
        exact mul_right_cancel₀ hu h1
      · have h1 : t₁ * b₀ = t₂ * b₀ := congr_fun h (Sum.inr (0, 0))
        exact mul_right_cancel₀ hb h1
    exact Prod.ext ht hda
  have hF1_0_k : -(dir 1 - dir 0 ^ 2) * u₀ - 2 * dir 0 * b₀ + b1 = 0 := by simp [b1]; ring
  have hF1_1_k : -(dir 2 - dir 0 * dir 1) * u₀ - dir 1 * b₀ - dir 0 * b1 + b2 = 0 := by
    simp [b2]; ring
  have hF1_2_k : -(dir 3 - dir 0 * dir 2) * u₀ - dir 2 * b₀ - dir 0 * b2 + b3 = 0 := by
    simp [b3]; ring
  have hF1_3_k : -(dir 0 * dir 2 - dir 1 ^ 2) * u₀ + dir 2 * b₀ - 2 * dir 1 * b1 + dir 0 * b2 = 0 := by
    have h := hred_ker 0; simp only [quarticRedU, quarticRedB] at h
    simp only [b2, b1]; linear_combination h
  have hF1_4_k : -(dir 0 * dir 3 - dir 1 * dir 2) * u₀ + dir 3 * b₀ - dir 2 * b1 - dir 1 * b2 + dir 0 * b3 = 0 := by
    have h := hred_ker 1; simp only [quarticRedU, quarticRedB] at h
    simp only [b3, b2, b1]; linear_combination h
  have hF1_5_k : -(dir 1 * dir 3 - dir 2 ^ 2) * u₀ + dir 3 * b1 - 2 * dir 2 * b2 + dir 1 * b3 = 0 := by
    have h := hred_ker 2; simp only [quarticRedU, quarticRedB] at h
    simp only [b3, b2, b1]; linear_combination h
  have hemb_mem : ∀ z : K × (Fin 4 → K),
      emb z ∈ zariskiTangentSpace (cyclicChartIdeal 2 (quarticConeIdeal K)) (punctualPt 0 dir) := by
    rintro ⟨t, da⟩
    rw [quarticConeIdeal_eq_span_range, cyclicChartIdeal_span (k := K) (d := 4) (n := 1),
      zariskiTangentSpace_span _ (punctualPt 0 dir) (by
        rintro p ⟨_, ⟨m, rfl⟩, r, rfl⟩
        exact hpt _ (Ideal.subset_span ⟨quarticGen K m, quarticGen_mem K m, r, rfl⟩))]
    rw [Submodule.mem_iInf]
    intro p
    rw [Submodule.mem_iInf]
    rintro ⟨_, ⟨m, rfl⟩, r, rfl⟩
    rw [LinearMap.mem_ker]
    have hdual_eq : (fun x : CyclicVar 4 2 =>
        (TrivSqZeroExt.inl (punctualPt (0 : Fin 5 → K) dir x) +
         TrivSqZeroExt.inr (emb (t, da) x) : DualNumber K)) =
        Sum.elim ![0, TrivSqZeroExt.inr (t * u₀)]
          (Function.uncurry (fun i => ![TrivSqZeroExt.inr (t * bvec i),
            TrivSqZeroExt.inl (dir i) + TrivSqZeroExt.inr (da i)])) := by
      funext x
      rcases x with (⟨j, hj⟩ | ⟨i, ⟨j, hj⟩⟩)
      · match j with
        | 0 => simp [punctualPt, emb]
        | 1 => simp [punctualPt, emb]
      · match j with
        | 0 => simp [punctualPt, emb]
        | 1 => simp [punctualPt, emb]
    have haev := aeval_dualNumber (punctualPt (0 : Fin 5 → K) dir) (emb (t, da))
      (cyclicChartEq 2 (quarticGen K m) r)
    rw [hdual_eq] at haev
    have hsnd := congr_arg TrivSqZeroExt.snd haev
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hsnd
    rw [← hsnd]
    exact snd_dual_quartic_vanish dir da (t * u₀) (fun i => t * bvec i)
      (by change -(dir 1 - dir 0 ^ 2) * (t * u₀) - 2 * dir 0 * (t * b₀) + (t * b1) = 0; linear_combination t * hF1_0_k)
      (by change -(dir 2 - dir 0 * dir 1) * (t * u₀) - dir 1 * (t * b₀) - dir 0 * (t * b1) + (t * b2) = 0; linear_combination t * hF1_1_k)
      (by change -(dir 3 - dir 0 * dir 2) * (t * u₀) - dir 2 * (t * b₀) - dir 0 * (t * b2) + (t * b3) = 0; linear_combination t * hF1_2_k)
      (by change -(dir 0 * dir 2 - dir 1 ^ 2) * (t * u₀) + dir 2 * (t * b₀) - 2 * dir 1 * (t * b1) + dir 0 * (t * b2) = 0; linear_combination t * hF1_3_k)
      (by change -(dir 0 * dir 3 - dir 1 * dir 2) * (t * u₀) + dir 3 * (t * b₀) - dir 2 * (t * b1) - dir 1 * (t * b2) + dir 0 * (t * b3) = 0; linear_combination t * hF1_4_k)
      (by change -(dir 1 * dir 3 - dir 2 ^ 2) * (t * u₀) + dir 3 * (t * b1) - 2 * dir 2 * (t * b2) + dir 1 * (t * b3) = 0; linear_combination t * hF1_5_k)
      m r
  have h5_le : 5 ≤ cotangentDim (quarticConeIdeal K) (punctualPt 0 dir) hpt := by
    rw [cotangentDim_eq_finrank_zariskiTangent]
    have hsub : LinearMap.range emb ≤ zariskiTangentSpace (cyclicChartIdeal 2 (quarticConeIdeal K))
        (punctualPt 0 dir) := by
      rintro _ ⟨z, rfl⟩; exact hemb_mem z
    have hrg5 : Module.finrank K (LinearMap.range emb) = 5 := by
      rw [LinearMap.finrank_range_of_inj hemb_inj, Module.finrank_prod, Module.finrank_self,
        Module.finrank_fin_fun]
    rw [← hrg5]
    exact Submodule.finrank_mono hsub
  refine ⟨h5_le, ?_⟩
  intro hreg
  have _ : IsNoetherianRing (CyclicChartRing 2 (quarticConeIdeal K)) := inferInstance
  have _ : IsNoetherianRing (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt) :=
    IsLocalization.isNoetherianRing
      (chartPointIdeal (quarticConeIdeal K) (punctualPt 0 dir) hpt).primeCompl _ inferInstance
  have heq := (IsRegularLocalRing.iff_finrank_cotangentSpace
    (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt)).mp hreg
  have hdim_le : ringKrullDim (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt) ≤ 4 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height
      (chartPointIdeal (quarticConeIdeal K) (punctualPt 0 dir) hpt)
      (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt)]
    exact le_trans Ideal.height_le_ringKrullDim_of_isPrime
      (ringKrullDim_cyclicChart_quarticCone_le_four K)
  rw [← heq] at hdim_le
  have hcot_le4 : cotangentDim (quarticConeIdeal K) (punctualPt 0 dir) hpt ≤ 4 := by
    change ((cotangentDim (quarticConeIdeal K) (punctualPt 0 dir) hpt : ℕ) : WithBot ℕ∞) ≤
      ((4 : ℕ) : WithBot ℕ∞) at hdim_le
    exact_mod_cast hdim_le
  omega

/-- Part 6 combined: normal quartic cone `S_4 ⊂ A^5` and cubic Hankel determinant test. -/
lemma quarticCone_main (K : Type*) [Field K] :
    ringKrullDim (MvPolynomial (Fin 5) K ⧸ quarticConeIdeal K) ≤ 2 ∧
    ringKrullDim (CyclicChartRing 2 (quarticConeIdeal K)) ≤ 4 ∧
    (∀ dir : Fin 4 → K,
      ∃ hpt : IsChartPoint (quarticConeIdeal K) (punctualPt 0 dir),
        (cotangentDim (quarticConeIdeal K) (punctualPt 0 dir) hpt = 4 ↔
          quarticHankelDet dir ≠ 0) ∧
        (IsRegularLocalRing (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt) ↔
          quarticHankelDet dir ≠ 0) ∧
        (quarticHankelDet dir ≠ 0 →
          ringKrullDim (ChartLocalRing (quarticConeIdeal K) (punctualPt 0 dir) hpt) = 4) ∧
        (quarticHankelDet dir = 0 →
          5 ≤ cotangentDim (quarticConeIdeal K) (punctualPt 0 dir) hpt)) := by
  refine ⟨ringKrullDim_quarticCone_le_two K, ringKrullDim_cyclicChart_quarticCone_le_four K, ?_⟩
  intro dir
  refine ⟨quarticCone_punctualPt_isChartPoint dir, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h4 hdet0
      have h5 := (quarticCone_singular_of_det_eq_zero dir hdet0).1
      omega
    · intro hdet; exact (quarticCone_smooth_of_det_ne_zero dir hdet).2.2
  · constructor
    · intro hreg hdet0
      exact (quarticCone_singular_of_det_eq_zero dir hdet0).2 hreg
    · intro hdet; exact (quarticCone_smooth_of_det_ne_zero dir hdet).1
  · intro hdet; exact (quarticCone_smooth_of_det_ne_zero dir hdet).2.1
  · intro hdet0; exact (quarticCone_singular_of_det_eq_zero dir hdet0).1

end Section6

-- ============================================================================
-- MASTER ASSEMBLY: Complete six-part proof
-- ============================================================================

lemma main_proof :
    (∀ (k : Type) [CommRing k] (d n : ℕ) (I : Ideal (MvPolynomial (Fin (d + 1)) k))
      (R : Type) [CommRing R] [Algebra k R],
      (∀ φ : CyclicChartRing (n + 1) I →ₐ[k] R,
        I.map (MvPolynomial.map (algebraMap k R)) ≤ chartHomToIdeal φ ∧
        IsCyclicBasis (chartHomToIdeal φ) (n + 1)) ∧
      Function.Injective (chartHomToIdeal (k := k) (R := R) (I := I) (n := n + 1)) ∧
      (∀ J : Ideal (MvPolynomial (Fin (d + 1)) R),
        I.map (MvPolynomial.map (algebraMap k R)) ≤ J →
        IsCyclicBasis J (n + 1) →
        ∃ φ : CyclicChartRing (n + 1) I →ₐ[k] R, chartHomToIdeal φ = J) ∧
      (∀ (S : Type) [CommRing S] [Algebra k S] (g : R →ₐ[k] S)
        (φ : CyclicChartRing (n + 1) I →ₐ[k] R),
        (chartHomToIdeal φ).map (MvPolynomial.map g.toRingHom) =
          chartHomToIdeal (g.comp φ)) ∧
      (∀ (c : Fin (n + 1) → R) (a : Fin d → Fin (n + 1) → R)
        (f : MvPolynomial (Fin (d + 1)) k),
        (∀ r : Fin (n + 1),
          (Polynomial.aeval (companionMatrix c) (cyclicLift a f)).mulVec (Pi.single 0 1) r =
            (cyclicRem c a f).coeff r) ∧
        (Polynomial.aeval (companionMatrix c) (cyclicLift a f) = 0 ↔
          ∀ r : Fin (n + 1), (cyclicRem c a f).coeff r = 0))) ∧
    (∀ (k : Type) [CommRing k] (d n : ℕ) (G : Set (MvPolynomial (Fin (d + 1)) k)),
      cyclicChartIdeal (n + 1) (Ideal.span G) =
        Ideal.span { p | ∃ g ∈ G, ∃ r : Fin (n + 1), p = cyclicChartEq (n + 1) g r }) ∧
    (∀ (k : Type) [Field k] (d : ℕ) (J : Ideal (MvPolynomial (Fin (d + 1)) k)),
      Module.finrank k (MvPolynomial (Fin (d + 1)) k ⧸ J) = 2 →
      ∃ m : Fin (d + 1),
        LinearIndependent k (fun j : Fin 2 => Ideal.Quotient.mk J (MvPolynomial.X m ^ (j : ℕ))) ∧
        Submodule.span k
          (Set.range (fun j : Fin 2 => Ideal.Quotient.mk J (MvPolynomial.X m ^ (j : ℕ)))) = ⊤) ∧
    (∀ (k : Type) [Field k] (d : ℕ) (I : Ideal (MvPolynomial (Fin (d + 1)) k))
      (pt : CyclicVar d 2 → k) (hpt : IsChartPoint I pt),
      cotangentDim I pt hpt = Module.finrank k (zariskiTangentSpace (cyclicChartIdeal 2 I) pt)) ∧
    (∀ (k : Type) [Field k] (d : ℕ) (I : Ideal (MvPolynomial (Fin (d + 1)) k))
      (p q : Fin (d + 1) → k),
      (∀ f ∈ I, MvPolynomial.eval p f = 0) →
      (∀ f ∈ I, MvPolynomial.eval q f = 0) →
      p 0 ≠ q 0 →
      ∃ hpt : IsChartPoint I (distinctPairPt p q),
        cotangentDim I (distinctPairPt p q) hpt =
          Module.finrank k (zariskiTangentSpace I p) +
          Module.finrank k (zariskiTangentSpace I q)) ∧
    (∀ (k : Type) [Field k] (d : ℕ) (I : Ideal (MvPolynomial (Fin (d + 1)) k))
      (p : Fin (d + 1) → k) (dir : Fin d → k),
      (∀ f ∈ I, MvPolynomial.eval p f = 0) →
      (∀ f ∈ I, ∀ j : Fin (d + 1), MvPolynomial.eval p (MvPolynomial.pderiv j f) = 0) →
      ∃ hpt : IsChartPoint I (punctualPt p dir),
        ((∃ f ∈ I,
            MvPolynomial.eval (Fin.cons (1 : k) dir)
              (MvPolynomial.homogeneousComponent 2 (translatePoly p f)) ≠ 0) →
          cotangentDim I (punctualPt p dir) hpt + offConeRank I p dir = 2 * d + 1) ∧
        ((∀ f ∈ I,
            MvPolynomial.eval (Fin.cons (1 : k) dir)
              (MvPolynomial.homogeneousComponent 2 (translatePoly p f)) = 0) →
          cotangentDim I (punctualPt p dir) hpt + onConeRank I p dir = 2 * d + 2)) ∧
    (∀ (k : Type) [Field k] (d : ℕ) (I : Ideal (MvPolynomial (Fin (d + 1)) k)),
      ringKrullDim (MvPolynomial (Fin (d + 1)) k ⧸ I) ≤ 2 →
      ringKrullDim (AffineTangentBundleRing I) ≤ 4 →
      ringKrullDim (CyclicChartRing 2 I) ≤ 4) ∧
    (∀ (k : Type) [Field k] (f : MvPolynomial (Fin 3) k),
      f ≠ 0 →
      ringKrullDim (MvPolynomial (Fin 3) k ⧸ hypersurfaceSingIdeal f) ≤ 1 →
      (∀ (pt : CyclicVar 2 2 → k) (hpt : IsChartPoint (Ideal.span {f}) pt),
        ringKrullDim (ChartLocalRing (Ideal.span {f}) pt hpt) = 4) ∧
      (∀ (p q : Fin 3 → k),
        MvPolynomial.eval p f = 0 → MvPolynomial.eval q f = 0 → p 0 ≠ q 0 →
        ∃ hpt : IsChartPoint (Ideal.span {f}) (distinctPairPt p q),
          IsRegularLocalRing (ChartLocalRing (Ideal.span {f}) (distinctPairPt p q) hpt) ↔
            (∃ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) ≠ 0) ∧
            (∃ j : Fin 3, MvPolynomial.eval q (MvPolynomial.pderiv j f) ≠ 0)) ∧
      (∀ (p : Fin 3 → k) (dir : Fin 2 → k),
        MvPolynomial.eval p f = 0 →
        (∃ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) ≠ 0) →
        MvPolynomial.eval p (MvPolynomial.pderiv 0 f) +
          MvPolynomial.eval p (MvPolynomial.pderiv 1 f) * dir 0 +
          MvPolynomial.eval p (MvPolynomial.pderiv 2 f) * dir 1 = 0 →
        ∃ hpt : IsChartPoint (Ideal.span {f}) (punctualPt p dir),
          cotangentDim (Ideal.span {f}) (punctualPt p dir) hpt = 4 ∧
          IsRegularLocalRing (ChartLocalRing (Ideal.span {f}) (punctualPt p dir) hpt)) ∧
      (∀ (p : Fin 3 → k) (dir : Fin 2 → k),
        MvPolynomial.eval p f = 0 →
        (∀ j : Fin 3, MvPolynomial.eval p (MvPolynomial.pderiv j f) = 0) →
        ∃ hpt : IsChartPoint (Ideal.span {f}) (punctualPt p dir),
          let f₂ := MvPolynomial.homogeneousComponent 2 (translatePoly p f)
          let f₃ := MvPolynomial.homogeneousComponent 3 (translatePoly p f)
          let v := Fin.cons (1 : k) dir
          (IsRegularLocalRing (ChartLocalRing (Ideal.span {f}) (punctualPt p dir) hpt) ↔
            MvPolynomial.eval v f₂ ≠ 0) ∧
          (cotangentDim (Ideal.span {f}) (punctualPt p dir) hpt = 4 ↔
            MvPolynomial.eval v f₂ ≠ 0) ∧
          (cotangentDim (Ideal.span {f}) (punctualPt p dir) hpt = 5 ↔
            MvPolynomial.eval v f₂ = 0 ∧
              (MvPolynomial.eval v f₃ ≠ 0 ∨
                MvPolynomial.eval v (MvPolynomial.pderiv 1 f₂) ≠ 0 ∨
                MvPolynomial.eval v (MvPolynomial.pderiv 2 f₂) ≠ 0)) ∧
          (cotangentDim (Ideal.span {f}) (punctualPt p dir) hpt = 6 ↔
            MvPolynomial.eval v f₂ = 0 ∧ MvPolynomial.eval v f₃ = 0 ∧
              MvPolynomial.eval v (MvPolynomial.pderiv 1 f₂) = 0 ∧
              MvPolynomial.eval v (MvPolynomial.pderiv 2 f₂) = 0))) ∧
    (∀ (k : Type) [Field k],
      ringKrullDim (MvPolynomial (Fin 5) k ⧸ quarticConeIdeal k) ≤ 2 ∧
      ringKrullDim (CyclicChartRing 2 (quarticConeIdeal k)) ≤ 4 ∧
      (∀ dir : Fin 4 → k,
        ∃ hpt : IsChartPoint (quarticConeIdeal k) (punctualPt 0 dir),
          (cotangentDim (quarticConeIdeal k) (punctualPt 0 dir) hpt = 4 ↔
            quarticHankelDet dir ≠ 0) ∧
          (IsRegularLocalRing (ChartLocalRing (quarticConeIdeal k) (punctualPt 0 dir) hpt) ↔
            quarticHankelDet dir ≠ 0) ∧
          (quarticHankelDet dir ≠ 0 →
            ringKrullDim (ChartLocalRing (quarticConeIdeal k) (punctualPt 0 dir) hpt) = 4) ∧
          (quarticHankelDet dir = 0 →
            5 ≤ cotangentDim (quarticConeIdeal k) (punctualPt 0 dir) hpt))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ d n I R _ _
    exact ⟨fun φ => chartHomToIdeal_spec φ,
      chartHomToIdeal_injective,
      fun J hI hB => chartHomToIdeal_surjective J hI hB,
      fun S _ _ g φ => chartHomToIdeal_baseChange g φ,
      fun c a f => ⟨fun r => companionMatrix_aeval_mulVec_zero c (cyclicLift a f) r,
        companionMatrix_aeval_eq_zero_iff c (cyclicLift a f)⟩⟩
  · intro k _ d n G; exact cyclicChartIdeal_span G
  · intro k _ d J hfin; exact length_two_chart_covering J hfin
  · intro k _ d I pt hpt; exact cotangentDim_eq_finrank_zariskiTangent I pt hpt
  · intro k _ d I p q hp hq hneq; exact distinctPair_cotangentDim I p q hp hq hneq
  · intro k _ d I p dir hp hsing; exact punctual_singular_rank_formulas I p dir hp hsing
  · intro k _ d I hS hT; exact ringKrullDim_cyclicChart_le_four I hS hT
  · intro k _ f hf hsing
    exact ⟨fun pt hpt => ringKrullDim_chartLocalRing_hypersurface_eq_four f hf hsing pt hpt,
      fun p q hp hq hneq => hypersurface_distinctPair_regular_iff f hf hsing p q hp hq hneq,
      fun p dir hp hsm htan => hypersurface_punctual_smooth f hf hsing p dir hp hsm htan,
      fun p dir hp hps => hypersurface_punctual_singular f hf hsing p dir hp hps⟩
  · intro k _; exact quarticCone_main k

end OMA.P_mo_19408


theorem OMA.solution : type_of% @OMA.S_mo_19408.main := by
  exact OMA.P_mo_19408.main_proof
