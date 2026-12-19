import OMAStatements.S_mo_490678

/-!
# Proof of MathOverflow 490678

We prove `OMA.S_mo_490678.main` by constructing the infinite Koszul resolution of `F` over
`F ⊗[k] F` for `F = FunctionFieldInf k = FractionRing (MvPolynomial ℕ k)`:

1. `kaehlerEquivFinsupp` identifies `Ω[F⁄k]` with `ℕ →₀ F` via
   `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale` and
   `KaehlerDifferential.mvPolynomialEquiv`.
2. We construct the Koszul complex `koszulComplex` on `t_i = x_i ⊗ 1 - 1 ⊗ x_i` over
   `F ⊗[k] F`, prove exactness via an explicit `A`-linear contracting homotopy on
   `A ⊗[k] A ≃ₐ[k] MvPolynomial ℕ A` plus clearing denominators from `F ⊗[k] F`, and
   package it as `koszulResolution : ProjectiveResolution (diagModule k F)`.
3. Since every `t_i` annihilates `diagModule k F`, all differentials in `Hom(K_•, F)` vanish,
   yielding `F`-linear isomorphisms `HHComponent k F n ≃ₗ[F] (Idx n → F) ≃ₗ[F] AltComponent F (ℕ →₀ F) n`.
4. Constructing the explicit right-contraction cocycle lift on `koszulResolution` and using
   `extMk_comp_extMk` in the derived category shows that Yoneda composition `Ext.comp`
   matches the shuffle exterior product `altMul` on `AltAlg F Ω[F⁄k]`.
5. On `AltAlg F (ℕ →₀ F)`:
   - When `CharZero k`, the infinite symplectic 2-form `∑_i e_{2i}^* ∧ e_{2i+1}^*` has
     `m`-th power evaluating to `m! ≠ 0` on `(e_0, ..., e_{2m-1})`, hence is non-nilpotent.
   - When `¬ CharZero k`, `CharP F p` holds for a prime `p`; odd-degree elements square to `0`,
     positive even-degree elements satisfy `x^p = 0` by a free `S_p`-action on ordered
     partitions, and splitting any `x` with `x 0 = 0` into `x_even + x_odd` proves `IsNilpotent x`.
-/

namespace OMA.P_mo_490678

open CategoryTheory CategoryTheory.Abelian CochainComplex HomComplex Limits DirectSum
open OMA.S_mo_490678
open scoped TensorProduct DirectSum

/-! ### Section 1: Kaehler differentials of `FunctionFieldInf k` and transport of `AltAlg` -/

noncomputable def kaehlerEquivFinsupp (k : Type) [Field k] :
    KaehlerDifferential k (FunctionFieldInf k) ≃ₗ[FunctionFieldInf k]
      (ℕ →₀ FunctionFieldInf k) := by
  let A := MvPolynomial ℕ k
  let F := FunctionFieldInf k
  haveI : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let e1 : F ⊗[A] Ω[A⁄k] ≃ₗ[F] Ω[F⁄k] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A F
  let e2 : F ⊗[A] Ω[A⁄k] ≃ₗ[F] F ⊗[A] (ℕ →₀ A) :=
    LinearEquiv.baseChange A F _ _ (KaehlerDifferential.mvPolynomialEquiv k ℕ)
  let e3 : F ⊗[A] (ℕ →₀ A) ≃ₗ[F] (ℕ →₀ F) :=
    (TensorProduct.finsuppRight A F F A ℕ).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.AlgebraTensorModule.rid A F F))
  exact e1.symm.trans (e2.trans e3)

noncomputable def altCompEquiv {F V W : Type} [CommRing F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (n : ℕ) :
    AltComponent F V n ≃ₗ[F] AltComponent F W n where
  toFun α := α.compLinearMap e.symm.toLinearMap
  invFun β := β.compLinearMap e.toLinearMap
  left_inv α := by ext v; simp
  right_inv β := by ext w; simp
  map_add' α₁ α₂ := by ext w; rfl
  map_smul' r α := by ext w; rfl

lemma altCompEquiv_one {F V W : Type} [CommRing F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) :
    altCompEquiv e 0 (altOne F V) = altOne F W := by
  ext w; rfl

lemma altCompEquiv_mul {F V W : Type} [CommRing F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) {p q : ℕ}
    (a : AltComponent F V p) (b : AltComponent F V q) :
    altCompEquiv e (p + q) (altMul a b) = altMul (altCompEquiv e p a) (altCompEquiv e q b) := by
  ext w
  simp only [altCompEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    AlternatingMap.compLinearMap_apply, altMul, AlternatingMap.domDomCongr_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  induction σ using Quotient.inductionOn' with
  | h σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply, AlternatingMap.coe_multilinearMap, _root_.smul_apply,
      Units.smul_def, map_zsmul, LinearMap.mul'_apply]
    rfl

lemma directSum_toAlgebra_of {R : Type} [CommSemiring R] {A : ℕ → Type}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] [DirectSum.GSemiring A]
    [DirectSum.GAlgebra R A] {B : Type} [Semiring B] [Algebra R B]
    (f : ∀ i, A i →ₗ[R] B) (h1 hmul) (n : ℕ) (x : A n) :
    DirectSum.toAlgebra R A f h1 hmul (DirectSum.of A n x) = f n x :=
  DirectSum.toAddMonoid_of (fun i => (f i).toAddMonoidHom) n x

noncomputable def altAlgEquivOfLinearEquiv {F V W : Type} [CommRing F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) :
    AltAlg F V ≃ₐ[F] AltAlg F W :=
  AlgEquiv.ofAlgHom
    (DirectSum.toAlgebra F (AltComponent F V)
      (fun n => (DirectSum.lof F ℕ (AltComponent F W) n).comp (altCompEquiv e n).toLinearMap)
      (by
        change DirectSum.of (AltComponent F W) 0 (altCompEquiv e 0 (altOne F V)) =
          DirectSum.of (AltComponent F W) 0 (altOne F W)
        rw [altCompEquiv_one])
      (fun {p q} a b => by
        change DirectSum.of (AltComponent F W) (p + q) (altCompEquiv e (p + q) (altMul a b)) =
          DirectSum.of (AltComponent F W) p (altCompEquiv e p a) *
            DirectSum.of (AltComponent F W) q (altCompEquiv e q b)
        rw [DirectSum.of_mul_of]
        exact congrArg (DirectSum.of (AltComponent F W) (p + q)) (altCompEquiv_mul e a b)))
    (DirectSum.toAlgebra F (AltComponent F W)
      (fun n => (DirectSum.lof F ℕ (AltComponent F V) n).comp (altCompEquiv e.symm n).toLinearMap)
      (by
        change DirectSum.of (AltComponent F V) 0 (altCompEquiv e.symm 0 (altOne F W)) =
          DirectSum.of (AltComponent F V) 0 (altOne F V)
        rw [altCompEquiv_one])
      (fun {p q} a b => by
        change DirectSum.of (AltComponent F V) (p + q) (altCompEquiv e.symm (p + q) (altMul a b)) =
          DirectSum.of (AltComponent F V) p (altCompEquiv e.symm p a) *
            DirectSum.of (AltComponent F V) q (altCompEquiv e.symm q b)
        rw [DirectSum.of_mul_of]
        exact congrArg (DirectSum.of (AltComponent F V) (p + q)) (altCompEquiv_mul e.symm a b)))
    (by
      apply DirectSum.algHom_ext F (AltComponent F W)
      intro n α
      simp only [AlgHom.comp_apply, AlgHom.id_apply, directSum_toAlgebra_of,
        LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_coe]
      congr 1; ext v; simp [altCompEquiv])
    (by
      apply DirectSum.algHom_ext F (AltComponent F V)
      intro n α
      simp only [AlgHom.comp_apply, AlgHom.id_apply, directSum_toAlgebra_of,
        LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_coe]
      congr 1; ext v; simp [altCompEquiv])

lemma altAlgEquivOfLinearEquiv_of {F V W : Type} [CommRing F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (e : V ≃ₗ[F] W) (n : ℕ) (α : AltComponent F V n) :
    altAlgEquivOfLinearEquiv e (DirectSum.of (AltComponent F V) n α) =
      DirectSum.of (AltComponent F W) n (altCompEquiv e n α) := by
  dsimp only [altAlgEquivOfLinearEquiv]
  rw [AlgEquiv.ofAlgHom_apply, directSum_toAlgebra_of]
  rfl

/-! ### Section 2: Subset combinatorics, inversion signs, and `idxFunEquivAlt` -/

abbrev Idx (n : ℕ) : Type := { s : Finset ℕ // s.card = n }

def koszulPos (s : Finset ℕ) (x : ℕ) : ℕ :=
  (s.filter (· < x)).card

def koszulSign (s : Finset ℕ) (x : ℕ) : ℤ :=
  (-1 : ℤ) ^ koszulPos s x

def invCount (A B : Finset ℕ) : ℕ :=
  ((A ×ˢ B).filter (fun p => p.2 < p.1)).card

def invSign (A B : Finset ℕ) : ℤ :=
  (-1 : ℤ) ^ invCount A B

lemma koszulPos_erase_of_lt {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hxy : x < y) :
    koszulPos (s.erase x) y + 1 = koszulPos s y := by
  unfold koszulPos
  have h1 : (s.erase x).filter (· < y) = (s.filter (· < y)).erase x := by
    ext z; simp [and_comm, and_left_comm]
  rw [h1, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hx, hxy⟩)]

lemma koszulPos_erase_of_gt {s : Finset ℕ} {x y : ℕ} (hxy : y < x) :
    koszulPos (s.erase x) y = koszulPos s y := by
  unfold koszulPos
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
  · rintro ⟨hz, hzy⟩; exact ⟨⟨by omega, hz⟩, hzy⟩

lemma invCount_add_swap {A B : Finset ℕ} (hAB : Disjoint A B) :
    invCount A B + invCount B A = A.card * B.card := by
  unfold invCount
  have hswap : ((B ×ˢ A).filter (fun p => p.2 < p.1)).card =
      ((A ×ˢ B).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; ext <;> simp_all
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2], rfl⟩
  rw [hswap]
  have hdisj : Disjoint ((A ×ˢ B).filter (fun p => p.2 < p.1))
      ((A ×ˢ B).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : (A ×ˢ B).filter (fun p => p.2 < p.1) ∪ (A ×ˢ B).filter (fun p => p.1 < p.2) =
      A ×ˢ B := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ⟨ha, hb⟩
      have hne : p.1 ≠ p.2 := Finset.disjoint_left.mp hAB ha ∘ (fun h => h ▸ hb)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨⟨ha, hb⟩, h⟩
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
  rw [hunion, Finset.card_product]

lemma invSign_swap {A B : Finset ℕ} (hAB : Disjoint A B) :
    invSign B A = (-1 : ℤ) ^ (A.card * B.card) * invSign A B := by
  unfold invSign
  rw [← invCount_add_swap hAB, pow_add]
  have hsq : ((-1 : ℤ) ^ invCount A B) * ((-1 : ℤ) ^ invCount A B) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ invCount B A
      = (-1 : ℤ) ^ invCount B A * (((-1 : ℤ) ^ invCount A B) * ((-1 : ℤ) ^ invCount A B)) := by
        rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ invCount A B * (-1 : ℤ) ^ invCount B A) * (-1 : ℤ) ^ invCount A B := by ring

lemma invCount_insert_left {A B : Finset ℕ} {x : ℕ} (hxA : x ∉ A) :
    invCount (insert x A) B = invCount A B + koszulPos B x := by
  unfold invCount koszulPos
  have hsplit : (insert x A ×ˢ B).filter (fun p => p.2 < p.1) =
      (A ×ˢ B).filter (fun p => p.2 < p.1) ∪ (B.filter (· < x)).image (fun b => (x, b)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | ha, hb⟩, hba⟩
      · exact Or.inr ⟨b, ⟨hb, hba⟩, rfl, rfl⟩
      · exact Or.inl ⟨⟨ha, hb⟩, hba⟩
    · rintro (⟨⟨ha, hb⟩, hba⟩ | ⟨b', ⟨hb', hbx⟩, rfl, rfl⟩)
      · exact ⟨⟨Or.inr ha, hb⟩, hba⟩
      · exact ⟨⟨Or.inl rfl, hb'⟩, hbx⟩
  have hdisj : Disjoint ((A ×ˢ B).filter (fun p => p.2 < p.1))
      ((B.filter (· < x)).image (fun b => (x, b))) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1
    simp only [Finset.mem_image, Prod.mk.injEq] at h2
    rcases h2 with ⟨b', _, rfl, rfl⟩
    exact hxA h1.1.1
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

lemma koszulPos_union {A B : Finset ℕ} (hAB : Disjoint A B) (x : ℕ) :
    koszulPos (A ∪ B) x = koszulPos A x + koszulPos B x := by
  unfold koszulPos
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB)]

lemma koszulPos_insert_self (A : Finset ℕ) (x : ℕ) :
    koszulPos (insert x A) x = koszulPos A x := by
  unfold koszulPos
  congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hy, h⟩
    · exact absurd h (lt_irrefl _)
    · exact ⟨hy, h⟩
  · rintro ⟨hy, h⟩; exact ⟨Or.inr hy, h⟩

lemma koszul_lift_sign_eq {A B : Finset ℕ} {x : ℕ} (hAB : Disjoint A B) (hxA : x ∉ A) :
    invSign (insert x A) B * koszulSign (insert x A) x =
      koszulSign (insert x (A ∪ B)) x * invSign A B := by
  unfold invSign koszulSign
  rw [← pow_add, ← pow_add, invCount_insert_left hxA, koszulPos_insert_self,
    koszulPos_insert_self, koszulPos_union hAB]
  congr 1; omega

def permInversions {m : ℕ} (π : Equiv.Perm (Fin m)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
    (fun x => x.1 < x.2 ∧ π x.2 < π x.1)).card

lemma perm_eq_one_of_inversions_zero {m : ℕ} (π : Equiv.Perm (Fin m))
    (h : permInversions π = 0) : π = 1 := by
  have hmono : StrictMono π := by
    intro i j hij
    by_contra hle
    push_neg at hle
    have hne : π j ≠ π i := fun heq => (ne_of_lt hij) (π.injective heq).symm
    have hlt : π j < π i := lt_of_le_of_ne hle hne
    have hmem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
        (fun x => x.1 < x.2 ∧ π x.2 < π x.1) := by
      simp [hij, hlt]
    have hpos : 0 < permInversions π := Finset.card_pos.mpr ⟨(i, j), hmem⟩
    omega
  have hfix : ∀ i : Fin m, π i = i := by
    intro i
    rcases i with ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_contra hne
      rcases lt_or_gt_of_ne (show (π ⟨k, hk⟩).1 ≠ k from fun he => hne (Fin.ext he)) with hlt | hgt
      · have hprev : π ⟨(π ⟨k, hk⟩).1, (π ⟨k, hk⟩).2⟩ = ⟨(π ⟨k, hk⟩).1, (π ⟨k, hk⟩).2⟩ :=
          ih (π ⟨k, hk⟩).1 hlt (π ⟨k, hk⟩).2
        have hinj : (⟨(π ⟨k, hk⟩).1, (π ⟨k, hk⟩).2⟩ : Fin m) = ⟨k, hk⟩ :=
          π.injective (hprev.trans (Fin.eta _ _))
        exact (ne_of_lt hlt) (congrArg Fin.val hinj)
      · have hinv_gt : k < (π.symm ⟨k, hk⟩).1 := by
          by_contra hle
          push_neg at hle
          rcases lt_or_eq_of_le hle with hlt' | heq'
          · have hprev := ih (π.symm ⟨k, hk⟩).1 hlt' (π.symm ⟨k, hk⟩).2
            have h1 : π (π.symm ⟨k, hk⟩) = π.symm ⟨k, hk⟩ := by
              convert hprev using 1
            rw [Equiv.apply_symm_apply] at h1
            exact (ne_of_lt hlt') (congrArg Fin.val h1.symm)
          · have h1 : π.symm ⟨k, hk⟩ = ⟨k, hk⟩ := Fin.ext heq'
            have h2 := congrArg π h1
            rw [Equiv.apply_symm_apply] at h2
            exact hne h2.symm
        have hlt2 : π ⟨k, hk⟩ < π (π.symm ⟨k, hk⟩) := hmono hinv_gt
        rw [Equiv.apply_symm_apply] at hlt2
        exact (not_lt_of_gt hgt) hlt2
  ext i
  exact congrArg Fin.val (hfix i)

lemma perm_sign_eq_neg_one_pow_inversions {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (Equiv.Perm.sign π : ℤ) = (-1 : ℤ) ^ permInversions π := by
  generalize hk : permInversions π = k
  induction k using Nat.strong_induction_on generalizing π with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [perm_eq_one_of_inversions_zero π hk, Equiv.Perm.sign_one]
      simp
    · have hex : ∃ i : Fin m, ∃ hi : i.1 + 1 < m, π ⟨i.1 + 1, hi⟩ < π i := by
        by_contra hall
        push_neg at hall
        have hmono : ∀ a b : Fin m, a ≤ b → π a ≤ π b := by
          intro a b hab
          rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
          have hstep : ∀ d : ℕ, (hd : a + d < m) → π ⟨a, ha⟩ ≤ π ⟨a + d, hd⟩ := by
            intro d
            induction d with
            | zero => intro _; exact le_rfl
            | succ d ihd =>
              intro hd
              have hd' : a + d < m := by omega
              exact le_trans (ihd hd') (hall ⟨a + d, hd'⟩ hd)
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          exact hstep d hb
        have hzero : permInversions π = 0 := by
          unfold permInversions
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨a, b⟩ _ ⟨hab, hba⟩
          exact not_lt_of_ge (hmono a b (le_of_lt hab)) hba
        exact hk0 (hk.symm.trans hzero)
      obtain ⟨i, hi, hij_inv⟩ := hex
      let j : Fin m := ⟨i.1 + 1, hi⟩
      have hij : i < j := Nat.lt_succ_self i.1
      have hij_ne : i ≠ j := ne_of_lt hij
      let τ : Equiv.Perm (Fin m) := Equiv.swap i j
      let π' : Equiv.Perm (Fin m) := π * τ
      have hcard : permInversions π = permInversions π' + 1 := by
        let S := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
          (fun x => x.1 < x.2 ∧ π x.2 < π x.1)
        let S' := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
          (fun x => x.1 < x.2 ∧ π' x.2 < π' x.1)
        have hmem : (i, j) ∈ S := by simp [S, hij, hij_inv, j]
        have hcard_erase : S.card = (S.erase (i, j)).card + 1 :=
          (Finset.card_erase_add_one hmem).symm
        change S.card = S'.card + 1
        rw [hcard_erase]
        congr 1
        have hord : ∀ a b : Fin m, a < b → (a, b) ≠ (i, j) → τ a < τ b := by
          intro a b hab hne
          by_cases ha1 : a = i
          · subst a
            have hb2 : b ≠ j := fun h => hne (Prod.ext rfl h)
            have hbg : j < b := by
              change i.1 + 1 < b.1; have : i.1 < b.1 := hab; have : b.1 ≠ i.1 + 1 := fun h => hb2 (Fin.ext h); omega
            have hbi : b ≠ i := ne_of_gt hab
            dsimp only [τ]
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi hb2]
            exact hbg
          · by_cases ha2 : a = j
            · subst ha2
              have hbi : b ≠ i := ne_of_gt (lt_trans hij hab)
              have hbj : b ≠ j := ne_of_gt hab
              simp only [τ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hbj]
              exact lt_trans hij hab
            · by_cases hb1 : b = i
              · subst hb1
                simp only [τ, Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_left]
                exact lt_trans hab hij
              · by_cases hb2 : b = j
                · subst hb2
                  have hai : a < i := by
                    change a.1 < i.1; have : a.1 < i.1 + 1 := hab; have : a.1 ≠ i.1 := fun h => ha1 (Fin.ext h); omega
                  simp only [τ, Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_right]
                  exact hai
                · simp only [τ, Equiv.swap_apply_of_ne_of_ne ha1 ha2,
                    Equiv.swap_apply_of_ne_of_ne hb1 hb2]
                  exact hab
        refine Finset.card_bij (fun p _ => (τ p.1, τ p.2)) ?_ ?_ ?_
        · rintro ⟨a, b⟩ hp
          simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and] at hp
          simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          refine ⟨hord a b hp.2.1 hp.1, ?_⟩
          simpa [π', τ, Equiv.Perm.mul_apply] using hp.2.2
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (τ.injective h.1) (τ.injective h.2)
        · rintro ⟨a, b⟩ hp
          simp only [S', Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          have hne : (a, b) ≠ (i, j) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨ha, hb⟩
            subst a; subst b
            have h1 : π' j < π' i := hp.2
            simp only [π', τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_right] at h1
            exact not_lt_of_gt hij_inv h1
          refine ⟨(τ a, τ b), ?_, by simp [τ]⟩
          simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and]
          refine ⟨?_, hord a b hp.1 hne, ?_⟩
          · intro hpair
            rcases Prod.mk.inj hpair with ⟨h1, h2⟩
            have h1' : a = j := by simpa [τ] using congrArg τ h1
            have h2' : b = i := by simpa [τ] using congrArg τ h2
            exact not_lt_of_gt hij (by rw [← h1', ← h2']; exact hp.1)
          · simpa [π', τ, Equiv.Perm.mul_apply] using hp.2
      have hlt_k : permInversions π' < k := by omega
      have hih := ih (permInversions π') hlt_k π' rfl
      have hsign : (Equiv.Perm.sign π : ℤ) = -(Equiv.Perm.sign π' : ℤ) := by
        have h1 : Equiv.Perm.sign π' = Equiv.Perm.sign π * Equiv.Perm.sign τ := map_mul _ _ _
        rw [Equiv.Perm.sign_swap hij_ne] at h1
        have h2 := congrArg (fun u : ℤˣ => (u : ℤ)) h1
        simp only [Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one] at h2
        omega
      rw [hsign, hih, ← hk, hcard, pow_succ]
      ring

noncomputable def shufflePerm {p q : ℕ} (s A : Finset ℕ) (hs : s.card = p + q)
    (hAs : A ⊆ s) (hA : A.card = p) : Equiv.Perm (Fin p ⊕ Fin q) :=
  let hB : (s \ A).card = q := by
    rw [Finset.card_sdiff_of_subset hAs, hs, hA]; omega
  let e1 : Fin p ⊕ Fin q ≃ s :=
    Equiv.ofBijective
      (Sum.elim
        (fun i => ⟨A.orderEmbOfFin hA i, hAs (A.orderEmbOfFin_mem hA i)⟩)
        (fun j => ⟨(s \ A).orderEmbOfFin hB j,
          (Finset.mem_sdiff.mp ((s \ A).orderEmbOfFin_mem hB j)).1⟩))
      ⟨fun x y hxy => by
        rcases x with i | j <;> rcases y with i' | j'
        · simp only [Sum.elim_inl, Subtype.mk.injEq] at hxy
          exact congrArg Sum.inl ((A.orderEmbOfFin hA).injective hxy)
        · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at hxy
          exfalso
          have hmemA := A.orderEmbOfFin_mem hA i
          have hmemB := (s \ A).orderEmbOfFin_mem hB j'
          rw [hxy] at hmemA
          exact (Finset.mem_sdiff.mp hmemB).2 hmemA
        · simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at hxy
          exfalso
          have hmemA := A.orderEmbOfFin_mem hA i'
          have hmemB := (s \ A).orderEmbOfFin_mem hB j
          rw [← hxy] at hmemA
          exact (Finset.mem_sdiff.mp hmemB).2 hmemA
        · simp only [Sum.elim_inr, Subtype.mk.injEq] at hxy
          exact congrArg Sum.inr (((s \ A).orderEmbOfFin hB).injective hxy)
      , fun ⟨x, hx⟩ => by
        by_cases hxA : x ∈ A
        · obtain ⟨i, hi⟩ := (A.orderIsoOfFin hA).surjective ⟨x, hxA⟩
          exact ⟨.inl i, Subtype.ext (show A.orderEmbOfFin hA i = x from congrArg Subtype.val hi)⟩
        · have hxB : x ∈ s \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
          obtain ⟨j, hj⟩ := ((s \ A).orderIsoOfFin hB).surjective ⟨x, hxB⟩
          exact ⟨.inr j, Subtype.ext (show (s \ A).orderEmbOfFin hB j = x from congrArg Subtype.val hj)⟩⟩
  e1.trans ((s.orderIsoOfFin hs).symm.toEquiv.trans finSumFinEquiv.symm)

lemma shufflePerm_apply_inl {p q : ℕ} (s A : Finset ℕ) (hs : s.card = p + q)
    (hAs : A ⊆ s) (hA : A.card = p) (i : Fin p) :
    s.orderEmbOfFin hs (finSumFinEquiv (shufflePerm s A hs hAs hA (.inl i))) =
      A.orderEmbOfFin hA i := by
  unfold shufflePerm
  change s.orderEmbOfFin hs (finSumFinEquiv (finSumFinEquiv.symm ((s.orderIsoOfFin hs).symm
      ⟨A.orderEmbOfFin hA i, hAs (A.orderEmbOfFin_mem hA i)⟩))) = A.orderEmbOfFin hA i
  rw [Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply _)

lemma shufflePerm_apply_inr {p q : ℕ} (s A : Finset ℕ) (hs : s.card = p + q)
    (hAs : A ⊆ s) (hA : A.card = p) (hB : (s \ A).card = q) (j : Fin q) :
    s.orderEmbOfFin hs (finSumFinEquiv (shufflePerm s A hs hAs hA (.inr j))) =
      (s \ A).orderEmbOfFin hB j := by
  unfold shufflePerm
  change s.orderEmbOfFin hs (finSumFinEquiv (finSumFinEquiv.symm ((s.orderIsoOfFin hs).symm
      ⟨(s \ A).orderEmbOfFin hB j, (Finset.mem_sdiff.mp ((s \ A).orderEmbOfFin_mem hB j)).1⟩))) =
    (s \ A).orderEmbOfFin hB j
  rw [Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply _)

lemma sign_shufflePerm {p q : ℕ} (s A : Finset ℕ) (hs : s.card = p + q)
    (hAs : A ⊆ s) (hA : A.card = p) :
    (Equiv.Perm.sign (shufflePerm s A hs hAs hA) : ℤ) = invSign A (s \ A) := by
  have hB : (s \ A).card = q := by rw [Finset.card_sdiff_of_subset hAs, hs, hA]; omega
  let π : Equiv.Perm (Fin (p + q)) := finSumFinEquiv.permCongr (shufflePerm s A hs hAs hA)
  have hsign : Equiv.Perm.sign (shufflePerm s A hs hAs hA) = Equiv.Perm.sign π := by
    simp [π, Equiv.Perm.sign_permCongr]
  rw [hsign, perm_sign_eq_neg_one_pow_inversions π]
  unfold invSign
  congr 1
  unfold permInversions invCount
  have hπ_lt : ∀ x y : Fin (p + q), π y < π x ↔ s.orderEmbOfFin hs (π y) < s.orderEmbOfFin hs (π x) :=
    fun x y => (s.orderEmbOfFin hs).lt_iff_lt.symm
  refine Finset.card_bij
    (fun (xy : Fin (p + q) × Fin (p + q)) _ => (s.orderEmbOfFin hs (π xy.1), s.orderEmbOfFin hs (π xy.2)))
    ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hxy
    have hx_left : x.1 < p := by
      by_contra hx_ge
      push_neg at hx_ge
      have hy_ge : p ≤ y.1 := le_trans hx_ge (le_of_lt hxy.1)
      let j₁ : Fin q := ⟨x.1 - p, by omega⟩
      let j₂ : Fin q := ⟨y.1 - p, by omega⟩
      have hx_eq : x = finSumFinEquiv (.inr j₁) := by
        ext; simp [finSumFinEquiv_apply_right, j₁]; omega
      have hy_eq : y = finSumFinEquiv (.inr j₂) := by
        ext; simp [finSumFinEquiv_apply_right, j₂]; omega
      have hj : j₁ < j₂ := by change x.1 - p < y.1 - p; have : x.1 < y.1 := hxy.1; omega
      have h1 : s.orderEmbOfFin hs (π x) = (s \ A).orderEmbOfFin hB j₁ := by
        rw [hx_eq]; simp [π, shufflePerm_apply_inr s A hs hAs hA hB]
      have h2 : s.orderEmbOfFin hs (π y) = (s \ A).orderEmbOfFin hB j₂ := by
        rw [hy_eq]; simp [π, shufflePerm_apply_inr s A hs hAs hA hB]
      have hlt : s.orderEmbOfFin hs (π y) < s.orderEmbOfFin hs (π x) := (hπ_lt x y).mp hxy.2
      rw [h1, h2] at hlt
      exact not_lt_of_gt (((s \ A).orderEmbOfFin hB).strictMono hj) hlt
    have hy_right : p ≤ y.1 := by
      by_contra hy_lt
      push_neg at hy_lt
      let i₁ : Fin p := ⟨x.1, hx_left⟩
      let i₂ : Fin p := ⟨y.1, hy_lt⟩
      have hx_eq : x = finSumFinEquiv (.inl i₁) := by
        ext; simp [finSumFinEquiv_apply_left, i₁]
      have hy_eq : y = finSumFinEquiv (.inl i₂) := by
        ext; simp [finSumFinEquiv_apply_left, i₂]
      have hi : i₁ < i₂ := hxy.1
      have h1 : s.orderEmbOfFin hs (π x) = A.orderEmbOfFin hA i₁ := by
        rw [hx_eq]; simp [π, shufflePerm_apply_inl]
      have h2 : s.orderEmbOfFin hs (π y) = A.orderEmbOfFin hA i₂ := by
        rw [hy_eq]; simp [π, shufflePerm_apply_inl]
      have hlt : s.orderEmbOfFin hs (π y) < s.orderEmbOfFin hs (π x) := (hπ_lt x y).mp hxy.2
      rw [h1, h2] at hlt
      exact not_lt_of_gt ((A.orderEmbOfFin hA).strictMono hi) hlt
    let i : Fin p := ⟨x.1, hx_left⟩
    let j : Fin q := ⟨y.1 - p, by omega⟩
    have hx_eq : x = finSumFinEquiv (.inl i) := by ext; simp [finSumFinEquiv_apply_left, i]
    have hy_eq : y = finSumFinEquiv (.inr j) := by
      ext; simp [finSumFinEquiv_apply_right, j]; omega
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, (hπ_lt x y).mp hxy.2⟩
    · rw [hx_eq]; simp only [π, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        shufflePerm_apply_inl]
      exact A.orderEmbOfFin_mem hA i
    · rw [hy_eq]; simp only [π, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        shufflePerm_apply_inr s A hs hAs hA hB]
      exact (s \ A).orderEmbOfFin_mem hB j
  · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (π.injective ((s.orderEmbOfFin hs).injective h.1))
      (π.injective ((s.orderEmbOfFin hs).injective h.2))
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨i, hi⟩ := (A.orderIsoOfFin hA).surjective ⟨a, hab.1.1⟩
    obtain ⟨j, hj⟩ := ((s \ A).orderIsoOfFin hB).surjective ⟨b, hab.1.2⟩
    let x : Fin (p + q) := finSumFinEquiv (.inl i)
    let y : Fin (p + q) := finSumFinEquiv (.inr j)
    have h1 : s.orderEmbOfFin hs (π x) = a := by
      simp only [x, π, Equiv.permCongr_apply, Equiv.symm_apply_apply, shufflePerm_apply_inl]
      exact congrArg Subtype.val hi
    have h2 : s.orderEmbOfFin hs (π y) = b := by
      simp only [y, π, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        shufflePerm_apply_inr s A hs hAs hA hB]
      exact congrArg Subtype.val hj
    refine ⟨(x, y), ?_, Prod.ext h1 h2⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨?_, (hπ_lt x y).mpr (by rw [h1, h2]; exact hab.2)⟩
    change (finSumFinEquiv (.inl i)).1 < (finSumFinEquiv (.inr j)).1
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd]
    omega

noncomputable def altToIdxFun (F : Type) [CommRing F] (n : ℕ) :
    AltComponent F (ℕ →₀ F) n →ₗ[F] (Idx n → F) where
  toFun α s := α (fun i : Fin n => Finsupp.single (s.1.orderEmbOfFin s.2 i) 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def evalTuple {F : Type} [CommRing F] {n : ℕ} (φ : Idx n → F) (f : Fin n → ℕ) : F :=
  if hf : Function.Injective f then
    let s : Finset ℕ := Finset.univ.image f
    have hs : s.card = n := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let e : Fin n ≃ s :=
      Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
        ⟨fun i j h => hf (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact ⟨i, rfl⟩⟩
    let σ : Equiv.Perm (Fin n) := e.trans (s.orderIsoOfFin hs).symm.toEquiv
    Equiv.Perm.sign σ • φ ⟨s, hs⟩
  else 0

lemma evalTuple_swap {F : Type} [CommRing F] {n : ℕ} (φ : Idx n → F) (f : Fin n → ℕ)
    {i j : Fin n} (hij : i ≠ j) :
    evalTuple φ (f ∘ Equiv.swap i j) = - evalTuple φ f := by
  unfold evalTuple
  by_cases hf : Function.Injective f
  · have hf' : Function.Injective (f ∘ Equiv.swap i j) := hf.comp (Equiv.swap i j).injective
    rw [dif_pos hf', dif_pos hf]
    have himg : Finset.univ.image (f ∘ Equiv.swap i j) = Finset.univ.image f := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ => ⟨Equiv.swap i j a, ha⟩,
        fun ⟨a, ha⟩ => ⟨Equiv.swap i j a, by simpa using ha⟩⟩
    -- Directly compare the two permutations after rewriting `s` via `himg`:
    let s := Finset.univ.image f
    have hs : s.card = n := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    have hs' : (Finset.univ.image (f ∘ Equiv.swap i j)).card = n := by
      rw [Finset.card_image_of_injective _ hf', Finset.card_fin]
    let σ₁ : Equiv.Perm (Fin n) :=
      (Equiv.ofBijective (fun a => ⟨(f ∘ Equiv.swap i j) a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
        ⟨fun a b h => hf' (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨a, rfl⟩⟩).trans
        ((Finset.univ.image (f ∘ Equiv.swap i j)).orderIsoOfFin hs').symm.toEquiv
    let σ₂ : Equiv.Perm (Fin n) :=
      (Equiv.ofBijective (fun a => ⟨f a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)
        ⟨fun a b h => hf (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨a, rfl⟩⟩).trans
        (s.orderIsoOfFin hs).symm.toEquiv
    have hσ : σ₁ = (Equiv.swap i j).trans σ₂ := by
      ext a
      have hval1 : (Finset.univ.image (f ∘ Equiv.swap i j)).orderEmbOfFin hs' (σ₁ a) =
          f (Equiv.swap i j a) :=
        congrArg Subtype.val (((Finset.univ.image (f ∘ Equiv.swap i j)).orderIsoOfFin hs').apply_symm_apply _)
      have hval2 : s.orderEmbOfFin hs (σ₂ (Equiv.swap i j a)) = f (Equiv.swap i j a) :=
        congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply _)
      have hval1' : s.orderEmbOfFin hs (σ₁ a) = f (Equiv.swap i j a) := by
        have hord : ∀ (t₁ t₂ : Finset ℕ) (ht₁ : t₁.card = n) (ht₂ : t₂.card = n)
            (ht : t₁ = t₂) (x : Fin n), t₁.orderEmbOfFin ht₁ x = t₂.orderEmbOfFin ht₂ x := by
          rintro t₁ _ ht₁ ht₂ rfl x; rfl
        rw [← hord _ _ hs' hs himg (σ₁ a), hval1]
      exact congrArg Fin.val ((s.orderEmbOfFin hs).injective (hval1'.trans hval2.symm))
    have hsub : (⟨Finset.univ.image (f ∘ Equiv.swap i j), hs'⟩ : Idx n) = ⟨s, hs⟩ :=
      Subtype.ext himg
    change Equiv.Perm.sign σ₁ • φ ⟨Finset.univ.image (f ∘ Equiv.swap i j), hs'⟩ =
      -(Equiv.Perm.sign σ₂ • φ ⟨s, hs⟩)
    rw [hsub, hσ]
    have htrans : (Equiv.swap i j).trans σ₂ = σ₂ * Equiv.swap i j := rfl
    rw [htrans, map_mul, Equiv.Perm.sign_swap hij, mul_neg, mul_one,
      Units.smul_def, Units.smul_def, Units.val_neg, neg_zsmul]
  · have hf' : ¬ Function.Injective (f ∘ Equiv.swap i j) := by
      intro h
      exact hf (by simpa [Function.comp_assoc] using h.comp (Equiv.swap i j).injective)
    rw [dif_neg hf', dif_neg hf, neg_zero]

lemma evalTuple_orderEmbOfFin {F : Type} [CommRing F] {n : ℕ} (φ : Idx n → F) (s : Idx n) :
    evalTuple φ (fun i : Fin n => s.1.orderEmbOfFin s.2 i) = φ s := by
  unfold evalTuple
  have hf : Function.Injective (fun i : Fin n => s.1.orderEmbOfFin s.2 i) :=
    (s.1.orderEmbOfFin s.2).injective
  rw [dif_pos hf]
  have himg : Finset.univ.image (fun i : Fin n => s.1.orderEmbOfFin s.2 i) = s.1 := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact s.1.orderEmbOfFin_mem s.2 i
    · intro hy
      obtain ⟨i, hi⟩ := (s.1.orderIsoOfFin s.2).surjective ⟨y, hy⟩
      exact ⟨i, congrArg Subtype.val hi⟩
  have hs' : (Finset.univ.image (fun i : Fin n => s.1.orderEmbOfFin s.2 i)).card = n := by
    rw [himg, s.2]
  have hsub : (⟨Finset.univ.image (fun i : Fin n => s.1.orderEmbOfFin s.2 i), hs'⟩ : Idx n) = s :=
    Subtype.ext himg
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.ofBijective (fun i => ⟨s.1.orderEmbOfFin s.2 i,
        Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h => hf (by simpa using congrArg Subtype.val h), fun ⟨y, hy⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩).trans
      ((Finset.univ.image (fun i : Fin n => s.1.orderEmbOfFin s.2 i)).orderIsoOfFin hs').symm.toEquiv
  have hσ1 : σ = 1 := by
    ext i
    have hord : ∀ (t₁ t₂ : Finset ℕ) (ht₁ : t₁.card = n) (ht₂ : t₂.card = n)
        (ht : t₁ = t₂) (x : Fin n), t₁.orderEmbOfFin ht₁ x = t₂.orderEmbOfFin ht₂ x := by
      rintro t₁ _ ht₁ ht₂ rfl x; rfl
    have hval : (Finset.univ.image (fun i : Fin n => s.1.orderEmbOfFin s.2 i)).orderEmbOfFin hs' (σ i) =
        s.1.orderEmbOfFin s.2 i := by
      exact congrArg Subtype.val (((Finset.univ.image (fun i : Fin n => s.1.orderEmbOfFin s.2 i)).orderIsoOfFin hs').apply_symm_apply _)
    rw [hord _ _ hs' s.2 himg (σ i)] at hval
    exact congrArg Fin.val ((s.1.orderEmbOfFin s.2).injective hval)
  change Equiv.Perm.sign σ • φ ⟨Finset.univ.image (fun i : Fin n => s.1.orderEmbOfFin s.2 i), hs'⟩ = φ s
  rw [hσ1, Equiv.Perm.sign_one, one_smul, hsub]

noncomputable def idxFunToAlt (F : Type) [CommRing F] (n : ℕ) :
    (Idx n → F) →ₗ[F] AltComponent F (ℕ →₀ F) n where
  toFun φ :=
    { toFun := fun v =>
        ∑ f ∈ Fintype.piFinset (fun i : Fin n => (v i).support),
          (∏ i : Fin n, v i (f i)) * evalTuple φ f
      map_update_add' := by
        intro dec v i x y
        have hdec : dec = instDecidableEqFin n := Subsingleton.elim _ _
        subst hdec
        let S : Fin n → Finset ℕ := fun j =>
          if j = i then (x + y).support ∪ x.support ∪ y.support else (v j).support
        have hsum : ∀ (w : Fin n → ℕ →₀ F),
            (∀ j, (w j).support ⊆ S j) →
            ∑ f ∈ Fintype.piFinset (fun j => (w j).support),
              (∏ j, w j (f j)) * evalTuple φ f =
            ∑ f ∈ Fintype.piFinset S,
              (∏ j, w j (f j)) * evalTuple φ f := by
          intro w hw
          refine Finset.sum_subset
            (fun f hf => Fintype.mem_piFinset.mpr fun j => hw j (Fintype.mem_piFinset.mp hf j))
            (fun f _ hnot => ?_)
          rw [Fintype.mem_piFinset] at hnot
          push_neg at hnot
          obtain ⟨j, hj⟩ := hnot
          rw [Finsupp.notMem_support_iff] at hj
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]
        rw [hsum (Function.update v i (x + y)) (fun j => by
              by_cases hji : j = i
              · subst hji; simp [S, Finset.subset_union_left]
              · simp [S, hji]),
            hsum (Function.update v i x) (fun j => by
              by_cases hji : j = i
              · subst hji; simp only [Function.update_self, S, ↓reduceIte]
                exact Finset.subset_union_right.trans Finset.subset_union_left
              · simp [S, hji]),
            hsum (Function.update v i y) (fun j => by
              by_cases hji : j = i
              · subst hji; simp only [Function.update_self, S, ↓reduceIte]
                exact Finset.subset_union_right
              · simp [S, hji]),
            ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [← add_mul]
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, Finsupp.add_apply]
        have hrest : ∀ (z : ℕ →₀ F),
            ∏ j ∈ Finset.univ.erase i, Function.update v i z j (f j) =
              ∏ j ∈ Finset.univ.erase i, v j (f j) := fun z =>
          Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
        rw [hrest, hrest, hrest, add_mul]
      map_update_smul' := by
        intro dec v i c x
        have hdec : dec = instDecidableEqFin n := Subsingleton.elim _ _
        subst hdec
        let S : Fin n → Finset ℕ := fun j =>
          if j = i then (c • x).support ∪ x.support else (v j).support
        have hsum : ∀ (w : Fin n → ℕ →₀ F),
            (∀ j, (w j).support ⊆ S j) →
            ∑ f ∈ Fintype.piFinset (fun j => (w j).support),
              (∏ j, w j (f j)) * evalTuple φ f =
            ∑ f ∈ Fintype.piFinset S,
              (∏ j, w j (f j)) * evalTuple φ f := by
          intro w hw
          refine Finset.sum_subset
            (fun f hf => Fintype.mem_piFinset.mpr fun j => hw j (Fintype.mem_piFinset.mp hf j))
            (fun f _ hnot => ?_)
          rw [Fintype.mem_piFinset] at hnot
          push_neg at hnot
          obtain ⟨j, hj⟩ := hnot
          rw [Finsupp.notMem_support_iff] at hj
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]
        rw [hsum (Function.update v i (c • x)) (fun j => by
              by_cases hji : j = i
              · subst hji; simp [S, Finset.subset_union_left]
              · simp [S, hji]),
            hsum (Function.update v i x) (fun j => by
              by_cases hji : j = i
              · subst hji; simp [S, Finset.subset_union_right]
              · simp [S, hji]),
            smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [← mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [Function.update_self, Finsupp.smul_apply, smul_eq_mul]
        have hrest : ∀ (z : ℕ →₀ F),
            ∏ j ∈ Finset.univ.erase i, Function.update v i z j (f j) =
              ∏ j ∈ Finset.univ.erase i, v j (f j) := fun z =>
          Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
        rw [hrest, hrest, mul_assoc]
      map_eq_zero_of_eq' := fun v i j hv hij => by
        refine Finset.sum_involution (fun f _ => f ∘ Equiv.swap i j) ?_ ?_ ?_ ?_
        · intro f _
          have hprod : ∏ a : Fin n, v a (f (Equiv.swap i j a)) = ∏ a : Fin n, v a (f a) := by
            refine Fintype.prod_equiv (Equiv.swap i j) _ _ (fun a => ?_)
            by_cases hai : a = i
            · subst hai; simp [hv]
            · by_cases haj : a = j
              · subst haj; simp [hv]
              · simp [Equiv.swap_apply_of_ne_of_ne hai haj]
          simp only [Function.comp_apply]
          rw [hprod, evalTuple_swap φ f hij, mul_neg, add_neg_cancel]
        · intro f _ hne hfix
          apply hne
          have hfi : f i = f j := by
            have := congrFun hfix j
            simpa using this
          have hnotinj : ¬ Function.Injective f := fun hinj => hij (hinj hfi)
          simp [evalTuple, hnotinj]
        · intro f hf
          rw [Fintype.mem_piFinset] at hf ⊢
          intro a
          by_cases hai : a = i
          · subst hai; simpa [hv] using hf j
          · by_cases haj : a = j
            · subst haj; simpa [hv] using hf i
            · simpa [Equiv.swap_apply_of_ne_of_ne hai haj] using hf a
        · intro f _
          ext a; simp }
  map_add' φ₁ φ₂ := by
    ext v
    change ∑ f ∈ _, (∏ i, v i (f i)) * evalTuple (φ₁ + φ₂) f =
      (∑ f ∈ _, (∏ i, v i (f i)) * evalTuple φ₁ f) +
      (∑ f ∈ _, (∏ i, v i (f i)) * evalTuple φ₂ f)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [← mul_add]
    congr 1
    unfold evalTuple
    split_ifs <;> simp [smul_add]
  map_smul' r φ := by
    ext v
    change ∑ f ∈ _, (∏ i, v i (f i)) * evalTuple (r • φ) f =
      r * ∑ f ∈ _, (∏ i, v i (f i)) * evalTuple φ f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have hev : evalTuple (r • φ) f = r * evalTuple φ f := by
      unfold evalTuple
      split_ifs
      · simp [Pi.smul_apply, smul_eq_mul, Units.smul_def, zsmul_eq_mul]; ring
      · simp
    rw [hev]; ring

lemma idxFunToAlt_single {F : Type} [CommRing F] {n : ℕ} (φ : Idx n → F) (g : Fin n → ℕ) :
    idxFunToAlt F n φ (fun i => Finsupp.single (g i) 1) = evalTuple φ g := by
  classical
  change ∑ f ∈ Fintype.piFinset (fun i : Fin n => (Finsupp.single (g i) (1 : F)).support),
    (∏ i : Fin n, (Finsupp.single (g i) (1 : F)) (f i)) * evalTuple φ f = evalTuple φ g
  by_cases h10 : (1 : F) = 0
  · haveI : Subsingleton F := subsingleton_of_zero_eq_one h10.symm
    exact Subsingleton.elim _ _
  · have hsupp : ∀ i : Fin n, (Finsupp.single (g i) (1 : F)).support = {g i} :=
      fun i => Finsupp.support_single_ne_zero (g i) h10
    have hpi : Fintype.piFinset (fun i : Fin n => (Finsupp.single (g i) (1 : F)).support) = {g} := by
      ext f
      simp only [Fintype.mem_piFinset, hsupp, Finset.mem_singleton, funext_iff]
    rw [hpi, Finset.sum_singleton]
    simp

noncomputable def idxFunEquivAlt (F : Type) [CommRing F] (n : ℕ) :
    (Idx n → F) ≃ₗ[F] AltComponent F (ℕ →₀ F) n :=
  LinearEquiv.ofLinear (idxFunToAlt F n) (altToIdxFun F n)
    (by
      ext α v
      change (idxFunToAlt F n (altToIdxFun F n α)) v = α v
      have hbasis : ∀ (β₁ β₂ : AltComponent F (ℕ →₀ F) n),
          (∀ g : Fin n → ℕ, β₁ (fun i => Finsupp.single (g i) 1) =
            β₂ (fun i => Finsupp.single (g i) 1)) → β₁ = β₂ := by
        intro β₁ β₂ hEq
        have hml : (β₁ : MultilinearMap F (fun _ : Fin n => ℕ →₀ F) F) =
            (β₂ : MultilinearMap F (fun _ : Fin n => ℕ →₀ F) F) := by
          apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
          intro g
          simpa using hEq g
        exact AlternatingMap.coe_multilinearMap_injective hml
      exact congrFun (congrArg DFunLike.coe (hbasis _ _ (fun g => by
        rw [idxFunToAlt_single]
        unfold evalTuple
        by_cases hg : Function.Injective g
        · rw [dif_pos hg]
          let s : Finset ℕ := Finset.univ.image g
          have hs : s.card = n := by rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
          let e : Fin n ≃ s :=
            Equiv.ofBijective (fun i => ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
              ⟨fun i j h => hg (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
          let σ : Equiv.Perm (Fin n) := e.trans (s.orderIsoOfFin hs).symm.toEquiv
          change Equiv.Perm.sign σ •
              α (fun i => Finsupp.single (s.orderEmbOfFin hs i) 1) =
            α (fun i => Finsupp.single (g i) 1)
          have hcomp : (fun i => Finsupp.single (g i) (1 : F)) =
              (fun i => Finsupp.single (s.orderEmbOfFin hs i) (1 : F)) ∘ σ := by
            funext i
            simp only [Function.comp_apply]
            exact congrArg (fun x => Finsupp.single x (1 : F))
              (congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply
                ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)).symm
          rw [hcomp, α.map_perm]
        · rw [dif_neg hg]
          have hpair : ∃ i j : Fin n, i ≠ j ∧ g i = g j := by
            by_contra h
            push_neg at h
            exact hg (fun i j hij => by_contra fun hne => h i j hne hij)
          obtain ⟨i, j, hij, hgi⟩ := hpair
          exact (α.map_eq_zero_of_eq _ (by simp [hgi]) hij).symm))) v)
    (by
      ext φ s
      change (idxFunToAlt F n φ) (fun i => Finsupp.single (s.1.orderEmbOfFin s.2 i) 1) = φ s
      rw [idxFunToAlt_single, evalTuple_orderEmbOfFin])

lemma altToIdxFun_one (F : Type) [CommRing F] (s : Idx 0) :
    altToIdxFun F 0 (altOne F (ℕ →₀ F)) s = 1 := rfl

lemma altToIdxFun_altMul {F : Type} [CommRing F] {p q : ℕ}
    (α : AltComponent F (ℕ →₀ F) p) (β : AltComponent F (ℕ →₀ F) q) (s : Idx (p + q)) :
    altToIdxFun F (p + q) (altMul α β) s =
      ∑ A ∈ (s.1.powersetCard p).attach,
        invSign A.1 (s.1 \ A.1) •
          (altToIdxFun F p α ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ *
           altToIdxFun F q β ⟨s.1 \ A.1, by
             rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
               (Finset.mem_powersetCard.mp A.2).2]; omega⟩) := by
  classical
  simp only [altToIdxFun, LinearMap.coe_mk, AddHom.coe_mk, altMul,
    AlternatingMap.domDomCongr_apply, LinearMap.compAlternatingMap_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  symm
  let toCoset : { A // A ∈ s.1.powersetCard p } → Equiv.Perm.ModSumCongr (Fin p) (Fin q) :=
    fun A => Quotient.mk'' (shufflePerm s.1 A.1 s.2
      (Finset.mem_powersetCard.mp A.2).1 (Finset.mem_powersetCard.mp A.2).2)
  refine Finset.sum_nbij toCoset (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨A₁, hA₁⟩ _ ⟨A₂, hA₂⟩ _ hEq
    change Quotient.mk'' _ = Quotient.mk'' _ at hEq
    rw [Quotient.eq'', QuotientGroup.leftRel_apply] at hEq
    obtain ⟨⟨sl, sr⟩, hslr⟩ := hEq
    have hA₁s := (Finset.mem_powersetCard.mp hA₁).1
    have hA₁c := (Finset.mem_powersetCard.mp hA₁).2
    have hA₂s := (Finset.mem_powersetCard.mp hA₂).1
    have hA₂c := (Finset.mem_powersetCard.mp hA₂).2
    have hσ : shufflePerm s.1 A₂ s.2 hA₂s hA₂c =
        shufflePerm s.1 A₁ s.2 hA₁s hA₁c * Equiv.Perm.sumCongrHom (Fin p) (Fin q) (sl, sr) :=
      inv_mul_eq_iff_eq_mul.mp hslr.symm
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (A₁.orderIsoOfFin hA₁c).surjective ⟨x, hx⟩
      have h1 : A₂.orderEmbOfFin hA₂c (sl.symm i) = x := by
        rw [← shufflePerm_apply_inl s.1 A₂ s.2 hA₂s hA₂c (sl.symm i), hσ]
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongrHom_apply, Equiv.sumCongr_apply,
          Sum.map_inl, Equiv.apply_symm_apply, shufflePerm_apply_inl]
        exact congrArg Subtype.val hi
      rw [← h1]; exact A₂.orderEmbOfFin_mem hA₂c _
    · intro hx
      obtain ⟨i, hi⟩ := (A₂.orderIsoOfFin hA₂c).surjective ⟨x, hx⟩
      have h1 : A₁.orderEmbOfFin hA₁c (sl i) = x := by
        rw [← shufflePerm_apply_inl s.1 A₁ s.2 hA₁s hA₁c (sl i)]
        have h2 := shufflePerm_apply_inl s.1 A₂ s.2 hA₂s hA₂c i
        rw [hσ] at h2
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.sumCongrHom_apply, Equiv.sumCongr_apply,
          Sum.map_inl] at h2
        exact h2.trans (congrArg Subtype.val hi)
      rw [← h1]; exact A₁.orderEmbOfFin_mem hA₁c _
  · intro u _
    induction u using Quotient.inductionOn' with
    | h σ =>
      let A : Finset ℕ := Finset.univ.image (fun i : Fin p =>
        s.1.orderEmbOfFin s.2 (finSumFinEquiv (σ (.inl i))))
      have hAs : A ⊆ s.1 := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact s.1.orderEmbOfFin_mem s.2 _
      have hAc : A.card = p := by
        rw [Finset.card_image_of_injective _ (fun i j h => by
          have h1 := finSumFinEquiv.injective ((s.1.orderEmbOfFin s.2).injective h)
          exact Sum.inl.inj (σ.injective h1)), Finset.card_fin]
      have hmem : A ∈ s.1.powersetCard p := Finset.mem_powersetCard.mpr ⟨hAs, hAc⟩
      refine ⟨⟨A, hmem⟩, Finset.mem_coe.mpr (Finset.mem_attach _ _), ?_⟩
      change Quotient.mk'' (shufflePerm s.1 A s.2 hAs hAc) = Quotient.mk'' σ
      rw [Quotient.eq'', QuotientGroup.leftRel_apply]
      let τ : Equiv.Perm (Fin p ⊕ Fin q) := (shufflePerm s.1 A s.2 hAs hAc)⁻¹ * σ
      have hτ_inl : ∀ i : Fin p, ∃ i' : Fin p, τ (.inl i) = .inl i' := by
        intro i
        have hmemA : s.1.orderEmbOfFin s.2 (finSumFinEquiv (σ (.inl i))) ∈ A :=
          Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨i', hi'⟩ := (A.orderIsoOfFin hAc).surjective ⟨_, hmemA⟩
        refine ⟨i', ?_⟩
        apply (shufflePerm s.1 A s.2 hAs hAc).injective
        simp only [τ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        apply finSumFinEquiv.injective
        apply (s.1.orderEmbOfFin s.2).injective
        rw [shufflePerm_apply_inl]
        exact (congrArg Subtype.val hi').symm
      have hτ_inr : ∀ j : Fin q, ∃ j' : Fin q, τ (.inr j) = .inr j' := by
        intro j
        have hB : (s.1 \ A).card = q := by rw [Finset.card_sdiff_of_subset hAs, s.2, hAc]; omega
        have hnotA : s.1.orderEmbOfFin s.2 (finSumFinEquiv (σ (.inr j))) ∉ A := by
          intro hmemA
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmemA
          have h1 := σ.injective (finSumFinEquiv.injective ((s.1.orderEmbOfFin s.2).injective hi))
          exact Sum.inl_ne_inr h1
        have hmemB : s.1.orderEmbOfFin s.2 (finSumFinEquiv (σ (.inr j))) ∈ s.1 \ A :=
          Finset.mem_sdiff.mpr ⟨s.1.orderEmbOfFin_mem s.2 _, hnotA⟩
        obtain ⟨j', hj'⟩ := ((s.1 \ A).orderIsoOfFin hB).surjective ⟨_, hmemB⟩
        refine ⟨j', ?_⟩
        apply (shufflePerm s.1 A s.2 hAs hAc).injective
        simp only [τ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        apply finSumFinEquiv.injective
        apply (s.1.orderEmbOfFin s.2).injective
        rw [shufflePerm_apply_inr s.1 A s.2 hAs hAc hB]
        exact (congrArg Subtype.val hj').symm
      let sl : Equiv.Perm (Fin p) := Equiv.ofBijective (fun i => (hτ_inl i).choose)
        ⟨fun i₁ i₂ h => by
          dsimp only at h
          have h1 := (hτ_inl i₁).choose_spec
          have h2 := (hτ_inl i₂).choose_spec
          rw [h] at h1
          exact Sum.inl.inj (τ.injective (h1.trans h2.symm))
        , fun i' => by
          rcases h : τ.symm (.inl i') with i | j
          · refine ⟨i, ?_⟩
            have h1 := (hτ_inl i).choose_spec
            have h2 : τ (.inl i) = .inl i' := by rw [← h]; exact Equiv.apply_symm_apply τ _
            exact Sum.inl.inj (h1.symm.trans h2)
          · exfalso
            obtain ⟨j', hj'⟩ := hτ_inr j
            have h2 : τ (.inr j) = .inl i' := by rw [← h]; exact Equiv.apply_symm_apply τ _
            exact Sum.inr_ne_inl (hj'.symm.trans h2)⟩
      let sr : Equiv.Perm (Fin q) := Equiv.ofBijective (fun j => (hτ_inr j).choose)
        ⟨fun j₁ j₂ h => by
          dsimp only at h
          have h1 := (hτ_inr j₁).choose_spec
          have h2 := (hτ_inr j₂).choose_spec
          rw [h] at h1
          exact Sum.inr.inj (τ.injective (h1.trans h2.symm))
        , fun j' => by
          rcases h : τ.symm (.inr j') with i | j
          · exfalso
            obtain ⟨i', hi'⟩ := hτ_inl i
            have h2 : τ (.inl i) = .inr j' := by rw [← h]; exact Equiv.apply_symm_apply τ _
            exact Sum.inl_ne_inr (hi'.symm.trans h2)
          · refine ⟨j, ?_⟩
            have h1 := (hτ_inr j).choose_spec
            have h2 : τ (.inr j) = .inr j' := by rw [← h]; exact Equiv.apply_symm_apply τ _
            exact Sum.inr.inj (h1.symm.trans h2)⟩
      refine ⟨(sl, sr), ?_⟩
      ext x
      rcases x with i | j
      · simpa [sl, τ, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using
          (hτ_inl i).choose_spec.symm
      · simpa [sr, τ, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using
          (hτ_inr j).choose_spec.symm
  · rintro ⟨A, hA⟩ _
    have hAs := (Finset.mem_powersetCard.mp hA).1
    have hAc := (Finset.mem_powersetCard.mp hA).2
    have hBc : (s.1 \ A).card = q := by rw [Finset.card_sdiff_of_subset hAs, s.2, hAc]; omega
    simp only [toCoset, AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
      AlternatingMap.coe_multilinearMap]
    rw [Units.smul_def, map_zsmul, LinearMap.mul'_apply, sign_shufflePerm s.1 A s.2 hAs hAc]
    simp only [Function.comp_apply, shufflePerm_apply_inl,
      shufflePerm_apply_inr s.1 A s.2 hAs hAc hBc]

/-! ### Section 3: Infinite Koszul resolution of `diagModule k (FunctionFieldInf k)` -/

abbrev KoszulMod (S : Type) [CommRing S] (n : ℕ) : Type := Idx n →₀ S

noncomputable def koszulD (S : Type) [CommRing S] (t : ℕ → S) (n : ℕ) :
    KoszulMod S (n + 1) →ₗ[S] KoszulMod S n :=
  Finsupp.lsum S fun s =>
    LinearMap.toSpanSingleton S (KoszulMod S n)
      (∑ x ∈ s.1.attach,
        (koszulSign s.1 x.1 • t x.1) •
          Finsupp.single ⟨s.1.erase x.1, by
            rw [Finset.card_erase_of_mem x.2, s.2]; omega⟩ (1 : S))

lemma koszulD_single (S : Type) [CommRing S] (t : ℕ → S) (n : ℕ) (s : Idx (n + 1)) (c : S) :
    koszulD S t n (Finsupp.single s c) =
      c • ∑ x ∈ s.1.attach,
        (koszulSign s.1 x.1 • t x.1) •
          Finsupp.single ⟨s.1.erase x.1, by
            rw [Finset.card_erase_of_mem x.2, s.2]; omega⟩ (1 : S) := by
  simp [koszulD]

lemma koszulD_comp_koszulD (S : Type) [CommRing S] (t : ℕ → S) (n : ℕ) :
    (koszulD S t n).comp (koszulD S t (n + 1)) = 0 := by
  classical
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply,
    koszulD_single, one_smul, map_sum, map_smul, Finset.smul_sum]
  let P : Finset (ℕ × ℕ) := (s.1 ×ˢ s.1).filter (fun p => p.1 ≠ p.2)
  let term : ℕ × ℕ → KoszulMod S n := fun p =>
    if h : p.1 ∈ s.1 ∧ p.2 ∈ s.1 ∧ p.1 ≠ p.2 then
      (koszulSign s.1 p.1 * koszulSign (s.1.erase p.1) p.2) •
        (t p.1 * t p.2) •
        Finsupp.single ⟨(s.1.erase p.1).erase p.2, by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩),
            Finset.card_erase_of_mem h.1, s.2]; omega⟩ (1 : S)
    else 0
  have hdouble :
      ∑ x ∈ s.1.attach, ∑ y ∈ (s.1.erase x.1).attach,
        (koszulSign s.1 x.1 • t x.1) • (koszulSign (s.1.erase x.1) y.1 • t y.1) •
          Finsupp.single ⟨(s.1.erase x.1).erase y.1, by
            rw [Finset.card_erase_of_mem y.2, Finset.card_erase_of_mem x.2, s.2]; omega⟩ (1 : S) =
      ∑ p ∈ P, term p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun xy => (xy.1.1, xy.2.1)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ _
      have hy' := Finset.mem_erase.mp hy
      simp [P, hx, hy'.2, hy'.1.symm]
    · rintro ⟨⟨x₁, _⟩, ⟨y₁, _⟩⟩ _ ⟨⟨x₂, _⟩, ⟨y₂, _⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨⟨⟨x, hp.1.1⟩, ⟨y, Finset.mem_erase.mpr ⟨hp.2.symm, hp.1.2⟩⟩⟩, ?_, rfl⟩
      simp
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ _
      have hy' := Finset.mem_erase.mp hy
      have hcond : x ∈ s.1 ∧ y ∈ s.1 ∧ x ≠ y := ⟨hx, hy'.2, hy'.1.symm⟩
      simp only [term, dif_pos hcond]
      rw [smul_smul, ← smul_assoc]
      congr 1
      simp only [zsmul_eq_mul, Int.cast_mul]
      ring
  rw [hdouble]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have h1 : x ∈ s.1 ∧ y ∈ s.1 ∧ x ≠ y := ⟨hp.1.1, hp.1.2, hp.2⟩
    have h2 : y ∈ s.1 ∧ x ∈ s.1 ∧ y ≠ x := ⟨hp.1.2, hp.1.1, hp.2.symm⟩
    simp only [term, dif_pos h1, dif_pos h2]
    have herase : (s.1.erase x).erase y = (s.1.erase y).erase x := Finset.erase_right_comm
    have hsub : (⟨(s.1.erase x).erase y, by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.2.symm, hp.1.2⟩),
          Finset.card_erase_of_mem hp.1.1, s.2]; omega⟩ : Idx n) =
        ⟨(s.1.erase y).erase x, by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.2, hp.1.1⟩),
          Finset.card_erase_of_mem hp.1.2, s.2]; omega⟩ := Subtype.ext herase
    rw [hsub, mul_comm (t y) (t x), ← add_smul]
    have hsign_cancel : koszulSign s.1 x * koszulSign (s.1.erase x) y +
        koszulSign s.1 y * koszulSign (s.1.erase y) x = 0 := by
      unfold koszulSign
      rw [← pow_add, ← pow_add]
      rcases lt_or_gt_of_ne hp.2 with hxy | hyx
      · rw [koszulPos_erase_of_gt hxy, ← koszulPos_erase_of_lt hp.1.1 hxy]
        have hEq : koszulPos s.1 x + koszulPos (s.1.erase x) y + 1 =
            koszulPos (s.1.erase x) y + 1 + koszulPos s.1 x := by omega
        rw [← hEq, pow_succ]; ring
      · rw [koszulPos_erase_of_gt hyx, ← koszulPos_erase_of_lt hp.1.2 hyx]
        have hEq : koszulPos s.1 y + koszulPos (s.1.erase y) x + 1 =
            koszulPos (s.1.erase y) x + 1 + koszulPos s.1 y := by omega
        rw [← hEq, pow_succ]; ring
    rw [hsign_cancel, zero_smul]
  · rintro ⟨x, y⟩ hp _ hfix
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    exact hp.2 (Prod.mk.inj hfix).1.symm
  · rintro ⟨x, y⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · rintro ⟨x, y⟩ _; rfl

/-! #### Explicit contracting homotopy on `MvPolynomial ℕ A` -/

noncomputable def polyHMonom {A : Type} [CommRing A] (n : ℕ) (s : Idx n) (m : ℕ →₀ ℕ) (a : A) :
    KoszulMod (MvPolynomial ℕ A) (n + 1) :=
  if hne : (m.support ∪ s.1).Nonempty then
    let r := (m.support ∪ s.1).min' hne
    if hrs : r ∈ s.1 then 0
    else
      Finsupp.single ⟨insert r s.1, by rw [Finset.card_insert_of_notMem hrs, s.2]⟩
        (MvPolynomial.monomial (m - Finsupp.single r 1) a)
  else 0

lemma polyHMonom_zero {A : Type} [CommRing A] (n : ℕ) (s : Idx n) (m : ℕ →₀ ℕ) :
    polyHMonom n s m (0 : A) = 0 := by
  unfold polyHMonom
  split_ifs <;> simp

lemma polyHMonom_add {A : Type} [CommRing A] (n : ℕ) (s : Idx n) (m : ℕ →₀ ℕ) (a b : A) :
    polyHMonom n s m (a + b) = polyHMonom n s m a + polyHMonom n s m b := by
  unfold polyHMonom
  by_cases hne : (m.support ∪ s.1).Nonempty
  · rw [dif_pos hne, dif_pos hne, dif_pos hne]
    by_cases hrs : (m.support ∪ s.1).min' hne ∈ s.1
    · simp [hrs]
    · simp [hrs, map_add, Finsupp.single_add]
  · simp [hne]

noncomputable def polyH {A : Type} [CommRing A] (n : ℕ) :
    KoszulMod (MvPolynomial ℕ A) n →+ KoszulMod (MvPolynomial ℕ A) (n + 1) :=
  Finsupp.liftAddHom fun s =>
    AddMonoidHom.mk' (fun p : MvPolynomial ℕ A =>
        ∑ m ∈ p.support, polyHMonom n s m (MvPolynomial.coeff m p))
      (fun p q => by
        classical
        let S := p.support ∪ q.support
        have hsub : ∀ r : MvPolynomial ℕ A, r.support ⊆ S →
            ∑ m ∈ r.support, polyHMonom n s m (MvPolynomial.coeff m r) =
              ∑ m ∈ S, polyHMonom n s m (MvPolynomial.coeff m r) := fun r hr =>
          Finset.sum_subset hr (fun m _ hm => by
            rw [MvPolynomial.notMem_support_iff.mp hm, polyHMonom_zero])
        rw [hsub (p + q) MvPolynomial.support_add, hsub p Finset.subset_union_left,
          hsub q Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [MvPolynomial.coeff_add, polyHMonom_add])

lemma polyH_single_monomial {A : Type} [CommRing A] (n : ℕ) (s : Idx n) (m : ℕ →₀ ℕ) (a : A) :
    polyH n (Finsupp.single s (MvPolynomial.monomial m a)) = polyHMonom n s m a := by
  classical
  simp only [polyH, Finsupp.liftAddHom_apply_single, AddMonoidHom.mk'_apply]
  by_cases ha : a = 0
  · subst ha; simp [polyHMonom_zero]
  · rw [MvPolynomial.support_monomial, if_neg ha, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

lemma polyH_homotopy_zero_monomial {A : Type} [CommRing A] (s : Idx 0) (m : ℕ →₀ ℕ) (a : A) :
    koszulD (MvPolynomial ℕ A) MvPolynomial.X 0
        (polyH 0 (Finsupp.single s (MvPolynomial.monomial m a))) =
      Finsupp.single s (MvPolynomial.monomial m a) -
        Finsupp.single s (MvPolynomial.C (MvPolynomial.eval 0 (MvPolynomial.monomial m a))) := by
  have hs0 : s.1 = ∅ := Finset.card_eq_zero.mp s.2
  rw [polyH_single_monomial]
  unfold polyHMonom
  by_cases hm : m = 0
  · subst hm
    have hempty : ¬ ((0 : ℕ →₀ ℕ).support ∪ s.1).Nonempty := by simp [hs0]
    rw [dif_neg hempty, map_zero, MvPolynomial.monomial_zero', MvPolynomial.eval_C, sub_self]
  · have hne : (m.support ∪ s.1).Nonempty := by
      rw [hs0, Finset.union_empty]; exact Finsupp.support_nonempty_iff.mpr hm
    rw [dif_pos hne]
    set r := (m.support ∪ s.1).min' hne
    have hrs : r ∉ s.1 := by simp [hs0]
    rw [dif_neg hrs]
    have hrm : r ∈ m.support := by
      have hr : r ∈ m.support ∪ s.1 := Finset.min'_mem (m.support ∪ s.1) hne
      simpa [hs0] using hr
    have hmr_pos : 1 ≤ m r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrm))
    have hadd : m - Finsupp.single r 1 + Finsupp.single r 1 = m := by
      ext i
      by_cases hir : i = r
      · subst hir; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hir]
    rw [koszulD_single]
    have hsing : insert r s.1 = {r} := by simp [hs0]
    have hsum :
        (∑ x ∈ (insert r s.1).attach,
          (koszulSign (insert r s.1) x.1 • (MvPolynomial.X x.1 : MvPolynomial ℕ A)) •
            Finsupp.single (⟨(insert r s.1).erase x.1, by
              rw [Finset.card_erase_of_mem x.2, Finset.card_insert_of_notMem hrs, s.2]⟩ : Idx 0)
              (1 : MvPolynomial ℕ A)) =
        (MvPolynomial.X r : MvPolynomial ℕ A) • Finsupp.single s (1 : MvPolynomial ℕ A) := by
      have hatt : (insert r s.1).attach =
          ({⟨r, Finset.mem_insert_self r s.1⟩} : Finset { x // x ∈ insert r s.1 }) := by
        ext ⟨x, hx⟩
        simp [hs0] at hx ⊢
      rw [hatt, Finset.sum_singleton]
      have hpos : koszulPos (insert r s.1) r = 0 := by simp [koszulPos, hs0]
      have her : (⟨(insert r s.1).erase r, by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_self r s.1),
            Finset.card_insert_of_notMem hrs, s.2]⟩ : Idx 0) = s := by
        apply Subtype.ext; simp [hs0]
      rw [her]
      simp [koszulSign, hpos]
    rw [hsum, smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hmul : MvPolynomial.monomial (m - Finsupp.single r 1) a * MvPolynomial.X r =
        MvPolynomial.monomial m a := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hadd]
    have heval : MvPolynomial.eval (0 : ℕ → A) (MvPolynomial.monomial m a) = 0 := by
      rw [MvPolynomial.eval_monomial]
      simp only [Pi.zero_apply]
      have hprod0 : (Finsupp.prod m fun _ e => (0 : A) ^ e) = 0 := by
        unfold Finsupp.prod
        exact Finset.prod_eq_zero hrm (zero_pow (Finsupp.mem_support_iff.mp hrm))
      rw [hprod0, mul_zero]
    rw [hmul, heval, map_zero, Finsupp.single_zero, sub_zero]

lemma polyH_homotopy_succ_monomial {A : Type} [CommRing A] (n : ℕ) (s : Idx (n + 1))
    (m : ℕ →₀ ℕ) (a : A) :
    koszulD (MvPolynomial ℕ A) MvPolynomial.X (n + 1)
        (polyH (n + 1) (Finsupp.single s (MvPolynomial.monomial m a))) +
      polyH n (koszulD (MvPolynomial ℕ A) MvPolynomial.X n
        (Finsupp.single s (MvPolynomial.monomial m a))) =
      Finsupp.single s (MvPolynomial.monomial m a) := by
  have hs_ne : s.1.Nonempty := Finset.card_pos.mp (by omega : 0 < s.1.card)
  have hne : (m.support ∪ s.1).Nonempty := hs_ne.mono Finset.subset_union_right
  set r := (m.support ∪ s.1).min' hne
  have hr_le : ∀ z ∈ m.support ∪ s.1, r ≤ z := fun z hz => Finset.min'_le _ z hz
  have hmul_monom : ∀ x : ℕ, MvPolynomial.monomial m a * MvPolynomial.X x =
      MvPolynomial.monomial (m + Finsupp.single x 1) a := fun x => by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  have hd_expand : koszulD (MvPolynomial ℕ A) MvPolynomial.X n
      (Finsupp.single s (MvPolynomial.monomial m a)) =
      ∑ x ∈ s.1.attach,
        Finsupp.single ⟨s.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, s.2]; omega⟩
          (MvPolynomial.monomial (m + Finsupp.single x.1 1) (koszulSign s.1 x.1 • a)) := by
    rw [koszulD_single, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, mul_comm (MvPolynomial.monomial m a),
      smul_mul_assoc, mul_comm (MvPolynomial.X x.1), hmul_monom, ← MvPolynomial.smul_monomial]
  rw [hd_expand, map_sum]
  by_cases hrs : r ∈ s.1
  · -- Case 1: `r ∈ s.1` (smallest index lies in `s.1`), so `polyH (n+1)` gives `0`!
    have hH0 : polyH (n + 1) (Finsupp.single s (MvPolynomial.monomial m a)) = 0 := by
      rw [polyH_single_monomial]; unfold polyHMonom; rw [dif_pos hne, dif_pos hrs]
    rw [hH0, map_zero, zero_add]
    have hr_pos0 : koszulPos s.1 r = 0 := by
      unfold koszulPos
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz
      exact not_lt_of_ge (hr_le z (Finset.mem_union_right _ hz))
    have hterm : ∀ x : { x // x ∈ s.1 },
        polyH n (Finsupp.single ⟨s.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, s.2]; omega⟩
          (MvPolynomial.monomial (m + Finsupp.single x.1 1) (koszulSign s.1 x.1 • a))) =
        if x = ⟨r, hrs⟩ then Finsupp.single s (MvPolynomial.monomial m a) else 0 := by
      rintro ⟨x, hx⟩
      rw [polyH_single_monomial]
      unfold polyHMonom
      have hxm : x ∈ (m + Finsupp.single x 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      have hne' : ((m + Finsupp.single x 1).support ∪ s.1.erase x).Nonempty :=
        ⟨x, Finset.mem_union_left _ hxm⟩
      rw [dif_pos hne']
      have hmin' : ((m + Finsupp.single x 1).support ∪ s.1.erase x).min' hne' = r := by
        apply le_antisymm
        · refine Finset.min'_le _ r ?_
          by_cases hxr : x = r
          · subst hxr; exact Finset.mem_union_left _ hxm
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨Ne.symm hxr, hrs⟩)
        · refine Finset.le_min' _ _ _ (fun z hz => ?_)
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · by_cases hzx : z = x
            · subst hzx; exact hr_le z (Finset.mem_union_right _ hx)
            · have hzm : z ∈ m.support := by
                rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
                  if_neg (Ne.symm hzx), add_zero] at hz1
                exact Finsupp.mem_support_iff.mpr hz1
              exact hr_le z (Finset.mem_union_left _ hzm)
          · exact hr_le z (Finset.mem_union_right _ (Finset.mem_of_mem_erase hz2))
      by_cases hxr : x = r
      · subst hxr
        rw [if_pos rfl]
        have hr_not_er : ((m + Finsupp.single r 1).support ∪ s.1.erase r).min' hne' ∉ s.1.erase r := by
          rw [hmin']; exact Finset.notMem_erase r s.1
        rw [dif_neg hr_not_er]
        have hsub : (⟨insert (((m + Finsupp.single r 1).support ∪ s.1.erase r).min' hne') (s.1.erase r),
            by rw [Finset.card_insert_of_notMem hr_not_er, Finset.card_erase_of_mem hx, s.2]; omega⟩ : Idx (n + 1)) = s := by
          apply Subtype.ext; dsimp only; rw [hmin', Finset.insert_erase hx]
        have hm_sub : m + Finsupp.single r 1 -
            Finsupp.single (((m + Finsupp.single r 1).support ∪ s.1.erase r).min' hne') 1 = m := by
          rw [hmin']; ext i; by_cases hi : i = r <;> simp [hi]
        rw [hsub, hm_sub]
        simp [koszulSign, hr_pos0]
      · rw [if_neg (fun h => hxr (congrArg Subtype.val h))]
        have hr_in_er : ((m + Finsupp.single x 1).support ∪ s.1.erase x).min' hne' ∈ s.1.erase x := by
          rw [hmin']; exact Finset.mem_erase.mpr ⟨Ne.symm hxr, hrs⟩
        rw [dif_pos hr_in_er]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' s.1.attach ⟨r, hrs⟩ (fun _ => _)]
    simp [Finset.mem_attach]
  · -- Case 2: `r ∉ s.1`, so `r ∈ m.support` and `∀ x ∈ s.1, r < x`!
    have hrm : r ∈ m.support := by
      rcases Finset.mem_union.mp (Finset.min'_mem _ hne) with h | h
      · exact h
      · exact absurd h hrs
    have hr_lt_s : ∀ x ∈ s.1, r < x := fun x hx =>
      lt_of_le_of_ne (hr_le x (Finset.mem_union_right _ hx)) (fun h => hrs (h ▸ hx))
    have hmr_add : m - Finsupp.single r 1 + Finsupp.single r 1 = m := by
      ext i
      by_cases hir : i = r
      · subst hir
        have hpos : 1 ≤ m r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrm))
        simp; omega
      · simp [Finsupp.single_apply, Ne.symm hir]
    rw [polyH_single_monomial]
    unfold polyHMonom
    rw [dif_pos hne, dif_neg hrs, koszulD_single, Finset.smul_sum]
    -- Split `∑ x ∈ (insert r s.1).attach` into `r` and `s.1.attach`!
    let tR : Idx (n + 1) → KoszulMod (MvPolynomial ℕ A) (n + 1) := fun _ => 0
    have hsplit_d :
        (∑ x ∈ (insert r s.1).attach,
          MvPolynomial.monomial (m - Finsupp.single r 1) a •
            (koszulSign (insert r s.1) x.1 • (MvPolynomial.X x.1 : MvPolynomial ℕ A)) •
              Finsupp.single ⟨(insert r s.1).erase x.1, by
                rw [Finset.card_erase_of_mem x.2, Finset.card_insert_of_notMem hrs, s.2]; omega⟩
                (1 : MvPolynomial ℕ A)) =
        Finsupp.single s (MvPolynomial.monomial m a) -
          ∑ x ∈ s.1.attach,
            Finsupp.single ⟨insert r (s.1.erase x.1), by
              rw [Finset.card_insert_of_notMem (fun h => hrs (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem x.2, s.2]; omega⟩
              (MvPolynomial.monomial (m + Finsupp.single x.1 1 - Finsupp.single r 1)
                (koszulSign s.1 x.1 • a)) := by
      have hr_mem : (⟨r, Finset.mem_insert_self r s.1⟩ : { x // x ∈ insert r s.1 }) ∈
          (insert r s.1).attach := Finset.mem_attach _ _
      rw [← Finset.add_sum_erase _ _ hr_mem, sub_eq_add_neg]
      congr 1
      · have hpos_r : koszulPos (insert r s.1) r = 0 := by
          unfold koszulPos
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact lt_irrefl _
          · exact not_lt_of_gt (hr_lt_s z hz')
        have her_r : (⟨(insert r s.1).erase r, by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_self r s.1),
              Finset.card_insert_of_notMem hrs, s.2]; omega⟩ : Idx (n + 1)) = s :=
          Subtype.ext (Finset.erase_insert hrs)
        rw [her_r, smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        simp only [koszulSign, hpos_r, pow_zero, one_smul]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hmr_add]
      · rw [← Finset.sum_neg_distrib]
        symm
        refine Finset.sum_nbij (fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ?_ ?_ ?_ ?_
        · intro x _
          rw [Finset.mem_erase]
          exact ⟨fun h => hrs ((show x.1 = r from congrArg Subtype.val h) ▸ x.2),
            Finset.mem_attach _ _⟩
        · intro x₁ _ x₂ _ h
          dsimp only at h
          exact Subtype.ext (Subtype.mk.inj h)
        · rintro ⟨x, hx⟩ hmem
          rw [Finset.mem_coe, Finset.mem_erase] at hmem
          have hxs : x ∈ s.1 := by
            rcases Finset.mem_insert.mp hx with rfl | h
            · exact absurd rfl hmem.1
            · exact h
          exact ⟨⟨x, hxs⟩, Finset.mem_coe.mpr (Finset.mem_attach _ _), rfl⟩
        · rintro ⟨x, hx⟩ _
          symm
          have hxr : x ≠ r := ne_of_gt (hr_lt_s x hx)
          have hpos_x : koszulPos (insert r s.1) x = koszulPos s.1 x + 1 := by
            unfold koszulPos
            rw [Finset.filter_insert, if_pos (hr_lt_s x hx),
              Finset.card_insert_of_notMem (fun h => hrs (Finset.mem_filter.mp h).1)]
          have her_x : (⟨(insert r s.1).erase x, by
              rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hx),
                Finset.card_insert_of_notMem hrs, s.2]; omega⟩ : Idx (n + 1)) =
              ⟨insert r (s.1.erase x), by
                rw [Finset.card_insert_of_notMem (fun h => hrs (Finset.mem_of_mem_erase h)),
                  Finset.card_erase_of_mem hx, s.2]; omega⟩ := by
            apply Subtype.ext
            exact Finset.erase_insert_of_ne hxr.symm
          have hm_comm : m - Finsupp.single r 1 + Finsupp.single x 1 =
              m + Finsupp.single x 1 - Finsupp.single r 1 := by
            ext i
            by_cases hir : i = r
            · subst hir
              have hpos : 1 ≤ m r := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrm))
              simp [Finsupp.single_apply, hxr]
            · by_cases hix : i = x
              · subst hix; simp [Finsupp.single_apply, Ne.symm hir]
              · simp [Finsupp.single_apply, Ne.symm hir, Ne.symm hix]
          rw [her_x, smul_smul, Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.single_neg,
            koszulSign, hpos_x, pow_succ, mul_neg, mul_one, neg_smul, mul_neg]
          congr 1
          rw [mul_comm (MvPolynomial.monomial _ a), smul_mul_assoc, mul_comm (MvPolynomial.X x),
            MvPolynomial.X, MvPolynomial.monomial_mul, mul_one, hm_comm, map_zsmul]
          rfl
    rw [hsplit_d]
    have hH_terms :
        (∑ x ∈ s.1.attach,
          polyH n (Finsupp.single ⟨s.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, s.2]; omega⟩
            (MvPolynomial.monomial (m + Finsupp.single x.1 1) (koszulSign s.1 x.1 • a)))) =
        ∑ x ∈ s.1.attach,
          Finsupp.single ⟨insert r (s.1.erase x.1), by
            rw [Finset.card_insert_of_notMem (fun h => hrs (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem x.2, s.2]; omega⟩
            (MvPolynomial.monomial (m + Finsupp.single x.1 1 - Finsupp.single r 1)
              (koszulSign s.1 x.1 • a)) := by
      refine Finset.sum_congr rfl (fun ⟨x, hx⟩ _ => ?_)
      rw [polyH_single_monomial]
      unfold polyHMonom
      have hrm' : r ∈ (m + Finsupp.single x 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hrm)
        omega
      have hne' : ((m + Finsupp.single x 1).support ∪ s.1.erase x).Nonempty :=
        ⟨r, Finset.mem_union_left _ hrm'⟩
      rw [dif_pos hne']
      have hmin' : ((m + Finsupp.single x 1).support ∪ s.1.erase x).min' hne' = r := by
        apply le_antisymm
        · exact Finset.min'_le _ r (Finset.mem_union_left _ hrm')
        · refine Finset.le_min' _ _ _ (fun z hz => ?_)
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · by_cases hzx : z = x
            · subst hzx; exact le_of_lt (hr_lt_s z hx)
            · have hzm : z ∈ m.support := by
                rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
                  if_neg (Ne.symm hzx), add_zero] at hz1
                exact Finsupp.mem_support_iff.mpr hz1
              exact hr_le z (Finset.mem_union_left _ hzm)
          · exact le_of_lt (hr_lt_s z (Finset.mem_of_mem_erase hz2))
      have hr_not_er : ((m + Finsupp.single x 1).support ∪ s.1.erase x).min' hne' ∉ s.1.erase x := by
        rw [hmin']; exact fun h => hrs (Finset.mem_of_mem_erase h)
      rw [dif_neg hr_not_er]
      congr 1
      · apply Subtype.ext; dsimp only; rw [hmin']
      · rw [hmin']
    rw [hH_terms, sub_add_cancel]

lemma polyH_homotopy_succ {A : Type} [CommRing A] (n : ℕ) (u : KoszulMod (MvPolynomial ℕ A) (n + 1)) :
    koszulD (MvPolynomial ℕ A) MvPolynomial.X (n + 1) (polyH (n + 1) u) +
      polyH n (koszulD (MvPolynomial ℕ A) MvPolynomial.X n u) = u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
    simp only [map_add]
    calc _ = (koszulD _ _ (n + 1) (polyH (n + 1) u₁) + polyH n (koszulD _ _ n u₁)) +
            (koszulD _ _ (n + 1) (polyH (n + 1) u₂) + polyH n (koszulD _ _ n u₂)) := by abel
      _ = u₁ + u₂ := by rw [h₁, h₂]
  | single s p =>
    induction p using MvPolynomial.induction_on' with
    | monomial m a => exact polyH_homotopy_succ_monomial n s m a
    | add p₁ p₂ h₁ h₂ =>
      rw [Finsupp.single_add]
      simp only [map_add]
      calc _ = (koszulD _ _ (n + 1) (polyH (n + 1) (Finsupp.single s p₁)) +
                polyH n (koszulD _ _ n (Finsupp.single s p₁))) +
              (koszulD _ _ (n + 1) (polyH (n + 1) (Finsupp.single s p₂)) +
                polyH n (koszulD _ _ n (Finsupp.single s p₂))) := by abel
        _ = Finsupp.single s p₁ + Finsupp.single s p₂ := by rw [h₁, h₂]

lemma polyH_homotopy_zero {A : Type} [CommRing A] (u : KoszulMod (MvPolynomial ℕ A) 0)
    (hu : MvPolynomial.eval (0 : ℕ → A) (u ⟨∅, rfl⟩) = 0) :
    koszulD (MvPolynomial ℕ A) MvPolynomial.X 0 (polyH 0 u) = u := by
  have hgen : ∀ v : KoszulMod (MvPolynomial ℕ A) 0,
      koszulD (MvPolynomial ℕ A) MvPolynomial.X 0 (polyH 0 v) =
        v - Finsupp.single ⟨∅, rfl⟩ (MvPolynomial.C (MvPolynomial.eval 0 (v ⟨∅, rfl⟩))) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ =>
      simp only [map_add, Finsupp.add_apply, Finsupp.single_add]
      rw [h₁, h₂]; abel
    | single s p =>
      have hs : s = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp s.2)
      subst hs
      induction p using MvPolynomial.induction_on' with
      | monomial m a =>
        simpa [Finsupp.single_eq_same] using polyH_homotopy_zero_monomial ⟨∅, rfl⟩ m a
      | add p₁ p₂ h₁ h₂ =>
        rw [Finsupp.single_add]
        simp only [map_add, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_add] at h₁ h₂ ⊢
        rw [h₁, h₂]; abel
  rw [hgen u, hu, map_zero, Finsupp.single_zero, sub_zero]

/-! #### Ring isomorphism `A ⊗[k] A ≃+* MvPolynomial ℕ A` and localization to `F ⊗[k] F` -/

noncomputable def aeEquivPolyC (k : Type) [Field k] :
    MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ (MvPolynomial ℕ k) where
  toRingHom := MvPolynomial.C
  commutes' _ := rfl

noncomputable def aeEquivPolyFwd (k : Type) [Field k] :
    (MvPolynomial ℕ k ⊗[k] MvPolynomial ℕ k) →ₐ[k] MvPolynomial ℕ (MvPolynomial ℕ k) :=
  Algebra.TensorProduct.lift (aeEquivPolyC k)
    (MvPolynomial.aeval (R := k) (fun i => MvPolynomial.C (MvPolynomial.X i) - MvPolynomial.X i))
    (fun _ _ => Commute.all _ _)

noncomputable def aeEquivPolyBwd (k : Type) [Field k] :
    MvPolynomial ℕ (MvPolynomial ℕ k) →+* (MvPolynomial ℕ k ⊗[k] MvPolynomial ℕ k) :=
  MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeLeft (R := k) (S := k)
      (A := MvPolynomial ℕ k) (B := MvPolynomial ℕ k)).toRingHom
    (fun i => MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial ℕ k) -
      (1 : MvPolynomial ℕ k) ⊗ₜ[k] MvPolynomial.X i)

lemma aeEquivPolyFwd_tmul (k : Type) [Field k] (a b : MvPolynomial ℕ k) :
    aeEquivPolyFwd k (a ⊗ₜ[k] b) =
      MvPolynomial.C a *
        MvPolynomial.aeval (R := k) (fun i => MvPolynomial.C (MvPolynomial.X i) - MvPolynomial.X i) b := by
  unfold aeEquivPolyFwd
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

noncomputable def aeEquivPoly (k : Type) [Field k] :
    (MvPolynomial ℕ k ⊗[k] MvPolynomial ℕ k) ≃+* MvPolynomial ℕ (MvPolynomial ℕ k) :=
  let A := MvPolynomial ℕ k
  RingEquiv.ofRingHom (aeEquivPolyFwd k).toRingHom (aeEquivPolyBwd k)
    (by
      apply MvPolynomial.ringHom_ext
      · intro a
        change aeEquivPolyFwd k (aeEquivPolyBwd k (MvPolynomial.C a)) = MvPolynomial.C a
        unfold aeEquivPolyBwd
        rw [MvPolynomial.eval₂Hom_C]
        change aeEquivPolyFwd k (a ⊗ₜ[k] (1 : A)) = MvPolynomial.C a
        rw [aeEquivPolyFwd_tmul, map_one, mul_one]
      · intro i
        change aeEquivPolyFwd k (aeEquivPolyBwd k (MvPolynomial.X i)) = MvPolynomial.X i
        unfold aeEquivPolyBwd
        rw [MvPolynomial.eval₂Hom_X', map_sub, aeEquivPolyFwd_tmul, aeEquivPolyFwd_tmul,
          map_one, mul_one, map_one, one_mul, MvPolynomial.aeval_X, sub_sub_cancel])
    (by
      apply RingHom.ext
      intro x
      change aeEquivPolyBwd k (aeEquivPolyFwd k x) = x
      refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x y hx hy => by
        simp only [map_add, hx, hy])
      have ha : aeEquivPolyBwd k (aeEquivPolyFwd k (a ⊗ₜ[k] (1 : A))) = a ⊗ₜ[k] (1 : A) := by
        rw [aeEquivPolyFwd_tmul, map_one, mul_one]
        unfold aeEquivPolyBwd
        rw [MvPolynomial.eval₂Hom_C]
        rfl
      have hb : aeEquivPolyBwd k (aeEquivPolyFwd k ((1 : A) ⊗ₜ[k] b)) = (1 : A) ⊗ₜ[k] b := by
        induction b using MvPolynomial.induction_on with
        | C c =>
          rw [aeEquivPolyFwd_tmul, map_one, one_mul, MvPolynomial.aeval_C]
          have halg : algebraMap k (MvPolynomial ℕ A) c = MvPolynomial.C (MvPolynomial.C c) := rfl
          rw [halg]
          unfold aeEquivPolyBwd
          rw [MvPolynomial.eval₂Hom_C]
          change MvPolynomial.C c ⊗ₜ[k] (1 : A) = (1 : A) ⊗ₜ[k] MvPolynomial.C c
          rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
            TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
        | add p q hp hq =>
          rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          have hsplit : (1 : A) ⊗ₜ[k] (p * MvPolynomial.X i) =
              ((1 : A) ⊗ₜ[k] p) * ((1 : A) ⊗ₜ[k] MvPolynomial.X i) := by
            simp [Algebra.TensorProduct.tmul_mul_tmul]
          have hX : aeEquivPolyBwd k (aeEquivPolyFwd k ((1 : A) ⊗ₜ[k] MvPolynomial.X i)) =
              (1 : A) ⊗ₜ[k] MvPolynomial.X i := by
            rw [aeEquivPolyFwd_tmul, map_one, one_mul, MvPolynomial.aeval_X]
            unfold aeEquivPolyBwd
            rw [map_sub, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
            change (MvPolynomial.X i ⊗ₜ[k] (1 : A)) -
              (MvPolynomial.X i ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] MvPolynomial.X i) =
              (1 : A) ⊗ₜ[k] MvPolynomial.X i
            rw [sub_sub_cancel]
          rw [hsplit, map_mul, map_mul, hp, hX]
      have hab : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : A)) * ((1 : A) ⊗ₜ[k] b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hab, map_mul, map_mul, ha, hb])

lemma aeEquivPoly_apply (k : Type) [Field k] (x : MvPolynomial ℕ k ⊗[k] MvPolynomial ℕ k) :
    aeEquivPoly k x = aeEquivPolyFwd k x := by
  unfold aeEquivPoly
  rfl

lemma aeEquivPoly_t (k : Type) [Field k] (i : ℕ) :
    aeEquivPoly k (MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial ℕ k) -
      (1 : MvPolynomial ℕ k) ⊗ₜ[k] MvPolynomial.X i) = MvPolynomial.X i := by
  rw [aeEquivPoly_apply, map_sub, aeEquivPolyFwd_tmul, aeEquivPolyFwd_tmul, map_one, mul_one,
    map_one, one_mul, MvPolynomial.aeval_X, sub_sub_cancel]

lemma aeEquivPoly_eval_zero (k : Type) [Field k] (x : MvPolynomial ℕ k ⊗[k] MvPolynomial ℕ k) :
    MvPolynomial.eval (0 : ℕ → MvPolynomial ℕ k) (aeEquivPoly k x) =
      Algebra.TensorProduct.lmul' k x := by
  refine TensorProduct.induction_on x (by simp) (fun a b => ?_) (fun x y hx hy => by
    simp only [map_add, hx, hy])
  have ha : MvPolynomial.eval (0 : ℕ → MvPolynomial ℕ k)
      (aeEquivPoly k (a ⊗ₜ[k] (1 : MvPolynomial ℕ k))) = a := by
    rw [aeEquivPoly_apply, aeEquivPolyFwd_tmul, map_one, mul_one, MvPolynomial.eval_C]
  have hb : MvPolynomial.eval (0 : ℕ → MvPolynomial ℕ k)
      (aeEquivPoly k ((1 : MvPolynomial ℕ k) ⊗ₜ[k] b)) = b := by
    induction b using MvPolynomial.induction_on with
    | C c =>
      rw [aeEquivPoly_apply, aeEquivPolyFwd_tmul, map_one, one_mul, MvPolynomial.aeval_C]
      have halg : algebraMap k (MvPolynomial ℕ (MvPolynomial ℕ k)) c =
          MvPolynomial.C (MvPolynomial.C c) := rfl
      rw [halg, MvPolynomial.eval_C]
    | add p q hp hq =>
      rw [TensorProduct.tmul_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      have hsplit : (1 : MvPolynomial ℕ k) ⊗ₜ[k] (p * MvPolynomial.X i) =
          ((1 : MvPolynomial ℕ k) ⊗ₜ[k] p) * ((1 : MvPolynomial ℕ k) ⊗ₜ[k] MvPolynomial.X i) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hX : MvPolynomial.eval (0 : ℕ → MvPolynomial ℕ k)
          (aeEquivPoly k ((1 : MvPolynomial ℕ k) ⊗ₜ[k] MvPolynomial.X i)) = MvPolynomial.X i := by
        rw [aeEquivPoly_apply, aeEquivPolyFwd_tmul, map_one, one_mul, MvPolynomial.aeval_X,
          map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply, sub_zero]
      rw [hsplit, map_mul, map_mul, hp, hX]
  have hab : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : MvPolynomial ℕ k)) * ((1 : MvPolynomial ℕ k) ⊗ₜ[k] b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [hab, map_mul, map_mul, ha, hb]
  simp

noncomputable def aeToFe (k : Type) [Field k] :
    (MvPolynomial ℕ k ⊗[k] MvPolynomial ℕ k) →ₐ[k]
      (FunctionFieldInf k ⊗[k] FunctionFieldInf k) :=
  Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom k (MvPolynomial ℕ k) (FunctionFieldInf k))
    (IsScalarTower.toAlgHom k (MvPolynomial ℕ k) (FunctionFieldInf k))

lemma aeToFe_injective (k : Type) [Field k] : Function.Injective (aeToFe k) := by
  let A := MvPolynomial ℕ k
  let F := FunctionFieldInf k
  let f : A →ₗ[k] F := (IsScalarTower.toAlgHom k A F).toLinearMap
  have hf : Function.Injective f := IsFractionRing.injective A F
  have h1 : Function.Injective (f.rTensor A) := Module.Flat.rTensor_preserves_injective_linearMap f hf
  have h2 : Function.Injective (f.lTensor F) := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hcomp : (aeToFe k : A ⊗[k] A → F ⊗[k] F) = (f.lTensor F) ∘ (f.rTensor A) := by
    ext x
    refine TensorProduct.induction_on x (by simp) (fun a b => by
      change aeToFe k (a ⊗ₜ[k] b) = (f.lTensor F) ((f.rTensor A) (a ⊗ₜ[k] b))
      simp [aeToFe, f, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
      rfl)
      (fun x y hx hy => by simp [hx, hy])
  rw [hcomp]
  exact h2.comp h1

lemma clear_denom_single (k : Type) [Field k] (x : FunctionFieldInf k ⊗[k] FunctionFieldInf k) :
    ∃ (s₁ s₂ : nonZeroDivisors (MvPolynomial ℕ k)) (y : MvPolynomial ℕ k ⊗[k] MvPolynomial ℕ k),
      (algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) s₁ ⊗ₜ[k]
        algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) s₂) * x = aeToFe k y := by
  let A := MvPolynomial ℕ k
  let F := FunctionFieldInf k
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · exact ⟨1, 1, 0, by simp⟩
  · intro f g
    obtain ⟨⟨a, s₁⟩, h₁⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) f
    obtain ⟨⟨b, s₂⟩, h₂⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) g
    dsimp only at h₁ h₂
    subst h₁; subst h₂
    refine ⟨s₁, s₂, a ⊗ₜ[k] b, ?_⟩
    simp only [Algebra.TensorProduct.tmul_mul_tmul, IsLocalization.mk'_spec', aeToFe,
      Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom']
  · rintro x₁ x₂ ⟨s₁, s₂, y₁, h₁⟩ ⟨u₁, u₂, y₂, h₂⟩
    refine ⟨s₁ * u₁, s₂ * u₂, (u₁.1 ⊗ₜ[k] u₂.1) * y₁ + (s₁.1 ⊗ₜ[k] s₂.1) * y₂, ?_⟩
    rw [mul_add, map_add, map_mul, map_mul]
    have hL : (algebraMap A F ↑(s₁ * u₁) ⊗ₜ[k] algebraMap A F ↑(s₂ * u₂)) * x₁ =
        aeToFe k (u₁.1 ⊗ₜ[k] u₂.1) * aeToFe k y₁ := by
      rw [← h₁]
      simp only [Submonoid.coe_mul, map_mul, aeToFe, Algebra.TensorProduct.map_tmul,
        IsScalarTower.coe_toAlgHom']
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_comm (algebraMap A F u₁),
        mul_comm (algebraMap A F u₂)]
    have hR : (algebraMap A F ↑(s₁ * u₁) ⊗ₜ[k] algebraMap A F ↑(s₂ * u₂)) * x₂ =
        aeToFe k (s₁.1 ⊗ₜ[k] s₂.1) * aeToFe k y₂ := by
      rw [← h₂]
      simp only [Submonoid.coe_mul, map_mul, aeToFe, Algebra.TensorProduct.map_tmul,
        IsScalarTower.coe_toAlgHom']
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hL, hR]

lemma clear_denom_koszul (k : Type) [Field k] (n : ℕ)
    (z : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) n) :
    ∃ (s₁ s₂ : nonZeroDivisors (MvPolynomial ℕ k))
      (z₀ : KoszulMod (MvPolynomial ℕ k ⊗[k] MvPolynomial ℕ k) n),
      (algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) s₁ ⊗ₜ[k]
        algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) s₂) • z =
        Finsupp.mapRange (aeToFe k).toRingHom (map_zero _) z₀ := by
  let A := MvPolynomial ℕ k
  let F := FunctionFieldInf k
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨1, 1, 0, by simp⟩
  | add z₁ z₂ h₁ h₂ =>
    rcases h₁ with ⟨s₁, s₂, w₁, hw₁⟩
    rcases h₂ with ⟨u₁, u₂, w₂, hw₂⟩
    refine ⟨s₁ * u₁, s₂ * u₂, (u₁.1 ⊗ₜ[k] u₂.1) • w₁ + (s₁.1 ⊗ₜ[k] s₂.1) • w₂, ?_⟩
    ext s
    have h1s := congrFun (congrArg DFunLike.coe hw₁) s
    have h2s := congrFun (congrArg DFunLike.coe hw₂) s
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, AlgHom.coe_toRingHom] at h1s h2s
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, Finsupp.mapRange_apply,
      AlgHom.coe_toRingHom, map_add, map_mul, ← h1s, ← h2s, mul_add]
    congr 1
    · rw [← mul_assoc]
      congr 1
      change _ = aeToFe k (u₁.1 ⊗ₜ[k] u₂.1) * _
      simp only [Submonoid.coe_mul, map_mul, aeToFe,
        Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
        Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm (algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) u₁),
        mul_comm (algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) u₂)]
    · rw [← mul_assoc]
      congr 1
      change _ = aeToFe k (s₁.1 ⊗ₜ[k] s₂.1) * _
      simp only [Submonoid.coe_mul, map_mul, aeToFe,
        Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
        Algebra.TensorProduct.tmul_mul_tmul]
  | single idx c =>
    obtain ⟨s₁, s₂, y, hy⟩ := clear_denom_single k c
    refine ⟨s₁, s₂, Finsupp.single idx y, ?_⟩
    rw [Finsupp.smul_single, smul_eq_mul, hy, Finsupp.mapRange_single]
    rfl

noncomputable def koszulT (k : Type) [Field k] (i : ℕ) :
    FunctionFieldInf k ⊗[k] FunctionFieldInf k :=
  algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) (MvPolynomial.X i) ⊗ₜ[k] 1 -
    1 ⊗ₜ[k] algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) (MvPolynomial.X i)

lemma koszulD_mapRange {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂] (f : S₁ →+* S₂)
    (t : ℕ → S₁) (n : ℕ) (z : KoszulMod S₁ (n + 1)) :
    Finsupp.mapRange f (map_zero f) (koszulD S₁ t n z) =
      koszulD S₂ (f ∘ t) n (Finsupp.mapRange f (map_zero f) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ =>
    have hadd : ∀ u v : KoszulMod S₁ (n + 1),
        Finsupp.mapRange f (map_zero f) (u + v) =
          Finsupp.mapRange f (map_zero f) u + Finsupp.mapRange f (map_zero f) v :=
      fun u v => by ext s; simp [map_add]
    have hadd' : ∀ u v : KoszulMod S₁ n,
        Finsupp.mapRange f (map_zero f) (u + v) =
          Finsupp.mapRange f (map_zero f) u + Finsupp.mapRange f (map_zero f) v :=
      fun u v => by ext s; simp [map_add]
    rw [map_add, hadd', h₁, h₂, hadd, map_add]
  | single s c =>
    rw [Finsupp.mapRange_single, koszulD_single, koszulD_single]
    ext s'
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.finset_sum_apply,
      smul_eq_mul, map_mul, map_sum, zsmul_eq_mul, map_intCast, Finsupp.single_apply,
      Function.comp_apply]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs <;> simp

lemma koszul_exact_succ (k : Type) [Field k] (n : ℕ)
    (z : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) (n + 1))
    (hz : koszulD _ (koszulT k) n z = 0) :
    ∃ w : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) (n + 2),
      koszulD _ (koszulT k) (n + 1) w = z := by
  let A := MvPolynomial ℕ k
  let F := FunctionFieldInf k
  let tA : ℕ → A ⊗[k] A := fun i => MvPolynomial.X i ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] MvPolynomial.X i
  have ht : (aeToFe k).toRingHom ∘ tA = koszulT k := by
    ext i; simp [tA, koszulT, aeToFe]
  obtain ⟨s₁, s₂, z₀, hz₀⟩ := clear_denom_koszul k (n + 1) z
  let u : F ⊗[k] F := algebraMap A F s₁ ⊗ₜ[k] algebraMap A F s₂
  have hu_inv : (algebraMap A F s₁)⁻¹ ⊗ₜ[k] (algebraMap A F s₂)⁻¹ * u = 1 := by
    have hs₁ : algebraMap A F s₁ ≠ 0 := by
      simpa using (IsFractionRing.injective A F).ne_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s₁.2)
    have hs₂ : algebraMap A F s₂ ≠ 0 := by
      simpa using (IsFractionRing.injective A F).ne_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s₂.2)
    simp [u, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hs₁, inv_mul_cancel₀ hs₂,
      Algebra.TensorProduct.one_def]
  have hdz₀ : koszulD (A ⊗[k] A) tA n z₀ = 0 := by
    apply Finsupp.mapRange_injective (aeToFe k).toRingHom (map_zero _) (aeToFe_injective k)
    rw [Finsupp.mapRange_zero, koszulD_mapRange (aeToFe k).toRingHom tA n z₀, ht, ← hz₀,
      map_smul, hz, smul_zero]
  let zP : KoszulMod (MvPolynomial ℕ A) (n + 1) :=
    Finsupp.mapRange (aeEquivPoly k).toRingHom (map_zero _) z₀
  have hteq : (aeEquivPoly k).toRingHom ∘ tA = MvPolynomial.X := by
    funext i; exact aeEquivPoly_t k i
  have hdzP : koszulD (MvPolynomial ℕ A) MvPolynomial.X n zP = 0 := by
    dsimp only [zP]
    rw [← hteq, ← koszulD_mapRange (aeEquivPoly k).toRingHom tA n z₀, hdz₀, Finsupp.mapRange_zero]
  let wP : KoszulMod (MvPolynomial ℕ A) (n + 2) := polyH (n + 1) zP
  have hdwP : koszulD (MvPolynomial ℕ A) MvPolynomial.X (n + 1) wP = zP := by
    have h := polyH_homotopy_succ n zP
    rw [hdzP, map_zero, add_zero] at h
    exact h
  let w₀ : KoszulMod (A ⊗[k] A) (n + 2) :=
    Finsupp.mapRange (aeEquivPoly k).symm.toRingHom (map_zero _) wP
  have hdw₀ : koszulD (A ⊗[k] A) tA (n + 1) w₀ = z₀ := by
    have htinv : (aeEquivPoly k).symm.toRingHom ∘ MvPolynomial.X = tA := by
      funext i
      change (aeEquivPoly k).symm (MvPolynomial.X i) = tA i
      rw [← aeEquivPoly_t k i, RingEquiv.symm_apply_apply]
    dsimp only [w₀]
    rw [← htinv, ← koszulD_mapRange (aeEquivPoly k).symm.toRingHom MvPolynomial.X (n + 1) wP, hdwP]
    ext s
    simp only [zP, Finsupp.mapRange_apply]
    exact (aeEquivPoly k).symm_apply_apply (z₀ s)
  let uinv : FunctionFieldInf k ⊗[k] FunctionFieldInf k :=
    (algebraMap A F s₁)⁻¹ ⊗ₜ[k] (algebraMap A F s₂)⁻¹
  refine ⟨uinv • Finsupp.mapRange (aeToFe k).toRingHom (map_zero _) w₀, ?_⟩
  rw [map_smul, ← ht, ← koszulD_mapRange (aeToFe k).toRingHom tA (n + 1) w₀, hdw₀, ← hz₀]
  ext s
  simp only [Finsupp.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [show uinv * (algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) s₁ ⊗ₜ[k]
      algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) s₂) = 1 from hu_inv, one_mul]

lemma koszul_exact_zero (k : Type) [Field k]
    (z : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) 0)
    (hz : Algebra.TensorProduct.lmul' k (z ⟨∅, rfl⟩) = 0) :
    ∃ w : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) 1,
      koszulD _ (koszulT k) 0 w = z := by
  let A := MvPolynomial ℕ k
  let F := FunctionFieldInf k
  let tA : ℕ → A ⊗[k] A := fun i => MvPolynomial.X i ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] MvPolynomial.X i
  have ht : (aeToFe k).toRingHom ∘ tA = koszulT k := by
    ext i; simp [tA, koszulT, aeToFe]
  obtain ⟨s₁, s₂, z₀, hz₀⟩ := clear_denom_koszul k 0 z
  let u : F ⊗[k] F := algebraMap A F s₁ ⊗ₜ[k] algebraMap A F s₂
  have hu_inv : (algebraMap A F s₁)⁻¹ ⊗ₜ[k] (algebraMap A F s₂)⁻¹ * u = 1 := by
    have hs₁ : algebraMap A F s₁ ≠ 0 := by
      simpa using (IsFractionRing.injective A F).ne_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s₁.2)
    have hs₂ : algebraMap A F s₂ ≠ 0 := by
      simpa using (IsFractionRing.injective A F).ne_iff.mpr (mem_nonZeroDivisors_iff_ne_zero.mp s₂.2)
    simp [u, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hs₁, inv_mul_cancel₀ hs₂,
      Algebra.TensorProduct.one_def]
  have hlmul_z₀ : Algebra.TensorProduct.lmul' k (z₀ ⟨∅, rfl⟩) = 0 := by
    apply IsFractionRing.injective A F
    rw [map_zero]
    have hcomm : ∀ y : A ⊗[k] A,
        algebraMap A F (Algebra.TensorProduct.lmul' k y) =
          Algebra.TensorProduct.lmul' k (aeToFe k y) := fun y => by
      refine TensorProduct.induction_on y (by simp) (fun a b => by
          simp only [aeToFe, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom',
            Algebra.TensorProduct.lmul'_apply_tmul, map_mul]; rfl)
        (fun x y hx hy => by simp [hx, hy])
    rw [hcomm]
    have hval := congrFun (congrArg DFunLike.coe hz₀) ⟨∅, rfl⟩
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply] at hval
    have hval' : (algebraMap A F s₁ ⊗ₜ[k] algebraMap A F s₂) * z ⟨∅, rfl⟩ =
        aeToFe k (z₀ ⟨∅, rfl⟩) := hval
    rw [← hval', map_mul, hz, mul_zero]
  let zP : KoszulMod (MvPolynomial ℕ A) 0 :=
    Finsupp.mapRange (aeEquivPoly k).toRingHom (map_zero _) z₀
  have hev : MvPolynomial.eval (0 : ℕ → A) (zP ⟨∅, rfl⟩) = 0 := by
    simp only [zP, Finsupp.mapRange_apply]
    exact (aeEquivPoly_eval_zero k _).trans hlmul_z₀
  let wP : KoszulMod (MvPolynomial ℕ A) 1 := polyH 0 zP
  have hdwP : koszulD (MvPolynomial ℕ A) MvPolynomial.X 0 wP = zP :=
    polyH_homotopy_zero zP hev
  let w₀ : KoszulMod (A ⊗[k] A) 1 :=
    Finsupp.mapRange (aeEquivPoly k).symm.toRingHom (map_zero _) wP
  have hdw₀ : koszulD (A ⊗[k] A) tA 0 w₀ = z₀ := by
    have htinv : (aeEquivPoly k).symm.toRingHom ∘ MvPolynomial.X = tA := by
      funext i
      change (aeEquivPoly k).symm (MvPolynomial.X i) = tA i
      rw [← aeEquivPoly_t k i, RingEquiv.symm_apply_apply]
    dsimp only [w₀]
    rw [← htinv, ← koszulD_mapRange (aeEquivPoly k).symm.toRingHom MvPolynomial.X 0 wP, hdwP]
    ext s
    simp only [zP, Finsupp.mapRange_apply]
    exact (aeEquivPoly k).symm_apply_apply (z₀ s)
  let uinv : FunctionFieldInf k ⊗[k] FunctionFieldInf k :=
    (algebraMap A F s₁)⁻¹ ⊗ₜ[k] (algebraMap A F s₂)⁻¹
  refine ⟨uinv • Finsupp.mapRange (aeToFe k).toRingHom (map_zero _) w₀, ?_⟩
  rw [map_smul, ← ht, ← koszulD_mapRange (aeToFe k).toRingHom tA 0 w₀, hdw₀, ← hz₀]
  ext s
  simp only [Finsupp.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [show uinv * (algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) s₁ ⊗ₜ[k]
      algebraMap (MvPolynomial ℕ k) (FunctionFieldInf k) s₂) = 1 from hu_inv, one_mul]

noncomputable def koszulComplex (k : Type) [Field k] :
    ChainComplex (ModuleCat.{0} (FunctionFieldInf k ⊗[k] FunctionFieldInf k)) ℕ :=
  ChainComplex.of
    (fun n => ModuleCat.of (FunctionFieldInf k ⊗[k] FunctionFieldInf k)
      (KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) n))
    (fun n => ModuleCat.ofHom (koszulD _ (koszulT k) n))
    (fun n => by
      rw [← ModuleCat.ofHom_comp, koszulD_comp_koszulD]
      rfl)

lemma koszulComplex_d (k : Type) [Field k] (n : ℕ) :
    (koszulComplex k).d (n + 1) n = ModuleCat.ofHom (koszulD _ (koszulT k) n) := by
  unfold koszulComplex
  exact ChainComplex.of_d
    (fun m => ModuleCat.of (FunctionFieldInf k ⊗[k] FunctionFieldInf k)
      (KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) m))
    (fun m => ModuleCat.ofHom (koszulD _ (koszulT k) m)) n

noncomputable def koszulAug (k : Type) [Field k] :
    (koszulComplex k).X 0 ⟶ diagModule k (FunctionFieldInf k) :=
  letI : Module (FunctionFieldInf k ⊗[k] FunctionFieldInf k) (FunctionFieldInf k) :=
    Module.compHom (FunctionFieldInf k)
      (Algebra.TensorProduct.lmul' k (S := FunctionFieldInf k)).toRingHom
  ModuleCat.ofHom
    { toFun := fun z => Algebra.TensorProduct.lmul' k (z ⟨∅, rfl⟩)
      map_add' := fun z₁ z₂ => by simp [map_add]
      map_smul' := fun r z => by
        change Algebra.TensorProduct.lmul' k (r * z ⟨∅, rfl⟩) =
          Algebra.TensorProduct.lmul' k r * Algebra.TensorProduct.lmul' k (z ⟨∅, rfl⟩)
        exact map_mul _ r _ }

lemma koszulD_comp_aug (k : Type) [Field k] :
    (koszulComplex k).d 1 0 ≫ koszulAug k = 0 := by
  ext z
  change Algebra.TensorProduct.lmul' k (koszulD _ (koszulT k) 0 z ⟨∅, rfl⟩) = 0
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single s c =>
    rw [koszulD_single, Finsupp.smul_apply, smul_eq_mul, map_mul, Finsupp.finset_sum_apply, map_sum]
    have h0 : ∀ x ∈ s.1.attach,
        Algebra.TensorProduct.lmul' k
          (((koszulSign s.1 x.1 • koszulT k x.1) •
            Finsupp.single (⟨s.1.erase x.1, by rw [Finset.card_erase_of_mem x.2, s.2]⟩ : Idx 0)
              (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k)) ⟨∅, rfl⟩) = 0 := by
      intro x _
      simp only [Finsupp.smul_apply, smul_eq_mul, zsmul_eq_mul, map_mul, koszulT, map_sub,
        Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, sub_self, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero h0, mul_zero]

set_option maxHeartbeats 800000 in
noncomputable def koszulResolution (k : Type) [Field k] :
    ProjectiveResolution (diagModule k (FunctionFieldInf k)) where
  complex := koszulComplex k
  projective n := by
    change Projective (ModuleCat.of (FunctionFieldInf k ⊗[k] FunctionFieldInf k)
      (Idx n →₀ (FunctionFieldInf k ⊗[k] FunctionFieldInf k)))
    exact ModuleCat.projective_of_free Finsupp.basisSingleOne
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨koszulAug k, koszulD_comp_aug k⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine ⟨?_, ?_⟩
        · rw [ShortComplex.moduleCat_exact_iff]
          intro z hz
          let z' : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) 0 := z
          have hτ : (((koszulComplex k).toSingle₀Equiv (diagModule k (FunctionFieldInf k))).symm
              ⟨koszulAug k, koszulD_comp_aug k⟩).f 0 = koszulAug k :=
            ChainComplex.toSingle₀Equiv_symm_apply_f_zero (koszulAug k) (koszulD_comp_aug k)
          change ((((koszulComplex k).toSingle₀Equiv (diagModule k (FunctionFieldInf k))).symm
              ⟨koszulAug k, koszulD_comp_aug k⟩).f 0).hom z' = 0 at hz
          rw [hτ] at hz
          have hz' : Algebra.TensorProduct.lmul' k (z' ⟨∅, rfl⟩) = 0 := hz
          obtain ⟨w, hw⟩ := koszul_exact_zero k z' hz'
          refine ⟨w, ?_⟩
          have hd : (koszulComplex k).d 1 0 = ModuleCat.ofHom (koszulD _ (koszulT k) 0) :=
            koszulComplex_d k 0
          change ((koszulComplex k).d 1 0).hom w = z'
          rw [hd]
          exact hw
        · rw [ModuleCat.epi_iff_surjective]
          intro y
          let y' : FunctionFieldInf k := y
          have hτ : (((koszulComplex k).toSingle₀Equiv (diagModule k (FunctionFieldInf k))).symm
              ⟨koszulAug k, koszulD_comp_aug k⟩).f 0 = koszulAug k :=
            ChainComplex.toSingle₀Equiv_symm_apply_f_zero (koszulAug k) (koszulD_comp_aug k)
          refine ⟨Finsupp.single (⟨∅, rfl⟩ : Idx 0) (y' ⊗ₜ[k] 1), ?_⟩
          change ((((koszulComplex k).toSingle₀Equiv (diagModule k (FunctionFieldInf k))).symm
              ⟨koszulAug k, koszulD_comp_aug k⟩).f 0).hom
            (Finsupp.single (⟨∅, rfl⟩ : Idx 0) (y' ⊗ₜ[k] 1)) = y'
          rw [hτ]
          change Algebra.TensorProduct.lmul' k
            ((Finsupp.single (⟨∅, rfl⟩ : Idx 0) (y' ⊗ₜ[k] 1)) ⟨∅, rfl⟩) = y'
          simp
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
        rw [ShortComplex.moduleCat_exact_iff]
        intro z hz
        let z' : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) (n + 1) := z
        have hz' : koszulD _ (koszulT k) n z' = 0 := by
          have hd : (koszulComplex k).d (n + 1) n = ModuleCat.ofHom (koszulD _ (koszulT k) n) :=
            koszulComplex_d k n
          change ((koszulComplex k).d (n + 1) n).hom z' = 0 at hz
          rw [hd] at hz
          exact hz
        obtain ⟨w, hw⟩ := koszul_exact_succ k n z' hz'
        refine ⟨w, ?_⟩
        have hd : (koszulComplex k).d (n + 2) (n + 1) =
            ModuleCat.ofHom (koszulD _ (koszulT k) (n + 1)) :=
          koszulComplex_d k (n + 1)
        change ((koszulComplex k).d (n + 2) (n + 1)).hom w = z'
        rw [hd]
        exact hw
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

/-! ### Section 4: `Ext` linear isomorphism and Yoneda product = shuffle product -/

lemma koszulHom_ext {k : Type} [Field k] {n : ℕ}
    {N : ModuleCat.{0} (FunctionFieldInf k ⊗[k] FunctionFieldInf k)}
    {f g : (koszulResolution k).complex.X n ⟶ N}
    (h : ∀ s : Idx n, f.hom (Finsupp.single s 1) = g.hom (Finsupp.single s 1)) :
    f = g := by
  apply ModuleCat.hom_ext
  have hl : (f.hom : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) n →ₗ[_] N) =
      (g.hom : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) n →ₗ[_] N) := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    exact h s
  exact hl

lemma koszulD_comp_diag_zero (k : Type) [Field k] (n : ℕ)
    (f : (koszulResolution k).complex.X n ⟶ diagModule k (FunctionFieldInf k)) :
    (koszulResolution k).complex.d (n + 1) n ≫ f = 0 := by
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero]
  have hd : ((koszulResolution k).complex.d (n + 1) n).hom = koszulD _ (koszulT k) n :=
    congrArg ModuleCat.Hom.hom (koszulComplex_d k n)
  rw [hd]
  change (f.hom : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) n →ₗ[_] _).comp
      (koszulD _ (koszulT k) n) = 0
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  let fL : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) n →ₗ[FunctionFieldInf k ⊗[k] FunctionFieldInf k]
      diagModule k (FunctionFieldInf k) := f.hom
  change fL (koszulD _ (koszulT k) n (Finsupp.single s 1)) = 0
  rw [koszulD_single, one_smul, map_sum]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  rw [map_smul]
  let val : FunctionFieldInf k := fL (Finsupp.single ⟨s.1.erase x.1, by
    rw [Finset.card_erase_of_mem x.2, s.2]; omega⟩ (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k))
  change Algebra.TensorProduct.lmul' k (koszulSign s.1 x.1 • koszulT k x.1) * val = 0
  simp only [zsmul_eq_mul, map_mul, koszulT, map_sub,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, one_mul, sub_self, mul_zero, zero_mul]

noncomputable def idxFunToHom (k : Type) [Field k] (n : ℕ) (φ : Idx n → FunctionFieldInf k) :
    (koszulResolution k).complex.X n ⟶ diagModule k (FunctionFieldInf k) :=
  letI : Module (FunctionFieldInf k ⊗[k] FunctionFieldInf k) (FunctionFieldInf k) :=
    Module.compHom (FunctionFieldInf k)
      (Algebra.TensorProduct.lmul' k (S := FunctionFieldInf k)).toRingHom
  ModuleCat.ofHom (Finsupp.linearCombination (FunctionFieldInf k ⊗[k] FunctionFieldInf k) φ)

lemma idxFunToHom_apply_single (k : Type) [Field k] (n : ℕ) (φ : Idx n → FunctionFieldInf k)
    (s : Idx n) (r : FunctionFieldInf k ⊗[k] FunctionFieldInf k) :
    (idxFunToHom k n φ).hom (Finsupp.single s r) =
      Algebra.TensorProduct.lmul' k r * φ s := by
  let _ : Module (FunctionFieldInf k ⊗[k] FunctionFieldInf k) (FunctionFieldInf k) :=
    Module.compHom (FunctionFieldInf k)
      (Algebra.TensorProduct.lmul' k (S := FunctionFieldInf k)).toRingHom
  change (Finsupp.linearCombination (FunctionFieldInf k ⊗[k] FunctionFieldInf k) φ)
      (Finsupp.single s r) = _
  rw [Finsupp.linearCombination_single]
  rfl

lemma idxFunToHom_add (k : Type) [Field k] (n : ℕ) (φ₁ φ₂ : Idx n → FunctionFieldInf k) :
    idxFunToHom k n (φ₁ + φ₂) = idxFunToHom k n φ₁ + idxFunToHom k n φ₂ := by
  apply koszulHom_ext
  intro s
  rw [ModuleCat.hom_add]
  change ((idxFunToHom k n (φ₁ + φ₂)).hom (Finsupp.single s 1) : FunctionFieldInf k) =
    ((idxFunToHom k n φ₁).hom (Finsupp.single s 1) : FunctionFieldInf k) +
    ((idxFunToHom k n φ₂).hom (Finsupp.single s 1) : FunctionFieldInf k)
  simp only [idxFunToHom_apply_single, map_one, one_mul, Pi.add_apply]
  rfl

lemma idxFunToHom_smul (k : Type) [Field k] (n : ℕ) (c : FunctionFieldInf k)
    (φ : Idx n → FunctionFieldInf k) :
    idxFunToHom k n (c • φ) =
      idxFunToHom k n φ ≫ (c • 𝟙 (diagModule k (FunctionFieldInf k))) := by
  apply koszulHom_ext
  intro s
  rw [ModuleCat.hom_comp]
  let lhs : FunctionFieldInf k := (idxFunToHom k n (c • φ)).hom (Finsupp.single s 1)
  let rhs : FunctionFieldInf k := (idxFunToHom k n φ).hom (Finsupp.single s 1)
  change lhs = Algebra.TensorProduct.lmul' k (c ⊗ₜ[k] (1 : FunctionFieldInf k)) * rhs
  simp only [lhs, rhs, idxFunToHom_apply_single, map_one, one_mul, Pi.smul_apply, smul_eq_mul,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

noncomputable def idxFunToExt (k : Type) [Field k] (n : ℕ) :
    (Idx n → FunctionFieldInf k) →ₗ[FunctionFieldInf k] HHComponent k (FunctionFieldInf k) n where
  toFun φ :=
    (koszulResolution k).extMk (idxFunToHom k n φ) (n + 1) rfl
      (koszulD_comp_diag_zero k n (idxFunToHom k n φ))
  map_add' φ₁ φ₂ := by
    rw [ProjectiveResolution.add_extMk]
    congr 1
    exact idxFunToHom_add k n φ₁ φ₂
  map_smul' c φ := by
    rw [RingHom.id_apply, Ext.smul_eq_comp_mk₀, ProjectiveResolution.extMk_comp_mk₀]
    congr 1
    exact idxFunToHom_smul k n c φ

set_option maxHeartbeats 800000 in
lemma idxFunToExt_bijective (k : Type) [Field k] (n : ℕ) :
    Function.Bijective (idxFunToExt k n) := by
  constructor
  · intro φ₁ φ₂ hEq
    have hsub : idxFunToExt k n (φ₁ - φ₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hhom0 : idxFunToHom k n (φ₁ - φ₂) = 0 := by
      cases n with
      | zero =>
        let K := koszulResolution k
        have h0 : K.extEquivCohomologyClass
            (K.extMk (idxFunToHom k 0 (φ₁ - φ₂)) 1 rfl (koszulD_comp_diag_zero k 0 _)) = 0 := by
          change K.extEquivCohomologyClass (idxFunToExt k 0 (φ₁ - φ₂)) = 0
          rw [hsub, K.extEquivCohomologyClass_zero]
        rw [K.extEquivCohomologyClass_extMk, CohomologyClass.mk_eq_zero_iff,
          HomComplex.mem_coboundaries_iff _ (-1) (by lia)] at h0
        obtain ⟨β, hβ⟩ := h0
        have hv := Cochain.congr_v hβ 0 0 (add_zero 0)
        rw [δ_v (-1) (0 : ℕ) (by lia) β 0 0 (add_zero 0) (-1) 1 rfl rfl] at hv
        have hz1 : β.v 0 (-1) (by lia) = 0 :=
          (HomologicalComplex.isZero_single_obj_X _ 0 (diagModule k (FunctionFieldInf k)) (-1)
            (by decide)).eq_of_tgt _ _
        have hz2 : β.v 1 0 (by lia) = 0 :=
          (CochainComplex.isZero_of_isStrictlyLE K.cochainComplex 0 1 (by lia)).eq_of_src _ _
        rw [hz1, hz2, zero_comp, comp_zero, smul_zero, add_zero] at hv
        simp only [Cocycle.toSingleMk_coe, Cochain.toSingleMk, Cochain.single_v] at hv
        have hzero_comp : (K.cochainComplexXIso (-(0 : ℕ)) 0 (by simp)).hom ≫
            idxFunToHom k 0 (φ₁ - φ₂) ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              (diagModule k (FunctionFieldInf k))).inv = 0 := by
          rw [← Category.assoc]
          exact hv.symm
        rw [← cancel_epi (K.cochainComplexXIso (-(0 : ℕ)) 0 (by simp)).hom,
          ← cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (diagModule k (FunctionFieldInf k))).inv, comp_zero, zero_comp, Category.assoc]
        exact hzero_comp
      | succ p =>
        have hzero := (ProjectiveResolution.extMk_eq_zero_iff (koszulResolution k)
          (idxFunToHom k (p + 1) (φ₁ - φ₂)) (p + 2) rfl
          (koszulD_comp_diag_zero k (p + 1) _) p rfl).mp hsub
        obtain ⟨g, hg⟩ := hzero
        rw [koszulD_comp_diag_zero k p g] at hg
        exact hg.symm
    ext s
    have hv := congrFun (congrArg (fun u => u.hom) hhom0) (Finsupp.single s 1)
    simp only [idxFunToHom_apply_single, map_one, one_mul, Pi.sub_apply] at hv
    exact sub_eq_zero.mp hv
  · intro α
    obtain ⟨f, hf, rfl⟩ := (koszulResolution k).extMk_surjective α (n + 1) rfl
    let φ : Idx n → FunctionFieldInf k := fun s => f.hom (Finsupp.single s 1)
    refine ⟨φ, ?_⟩
    change (koszulResolution k).extMk (idxFunToHom k n φ) (n + 1) rfl
        (koszulD_comp_diag_zero k n (idxFunToHom k n φ)) =
      (koszulResolution k).extMk f (n + 1) rfl hf
    congr 1
    apply koszulHom_ext
    intro s
    rw [idxFunToHom_apply_single, map_one, one_mul]

lemma idxFunToExt_one (k : Type) [Field k] :
    idxFunToExt k 0 (fun _ => 1) = Ext.mk₀ (𝟙 (diagModule k (FunctionFieldInf k))) := by
  let K := koszulResolution k
  let X := diagModule k (FunctionFieldInf k)
  let aug : K.complex.X 0 ⟶ X := koszulAug k
  have hhom : idxFunToHom k 0 (fun _ => 1) = aug := by
    apply koszulHom_ext
    intro s
    have hs : s = ⟨∅, rfl⟩ := Subtype.ext (Finset.card_eq_zero.mp s.2)
    subst hs
    change (idxFunToHom k 0 (fun _ => 1)).hom
        (Finsupp.single (⟨∅, rfl⟩ : Idx 0) (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k)) =
      Algebra.TensorProduct.lmul' k
        ((Finsupp.single (⟨∅, rfl⟩ : Idx 0) (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k)) ⟨∅, rfl⟩)
    rw [idxFunToHom_apply_single, map_one, mul_one, Finsupp.single_eq_same, map_one]
  have hcoc : Cocycle.toSingleMk
      ((K.cochainComplexXIso (-(0 : ℕ)) 0 rfl).hom ≫ idxFunToHom k 0 (fun _ => 1))
      (by simp) (-(1 : ℕ)) (by lia)
      (by
        dsimp only [K]
        rw [(koszulResolution k).cochainComplex_d (-(1 : ℕ)) (-(0 : ℕ)) 1 0 rfl rfl]
        simp [Category.assoc, koszulD_comp_diag_zero]) =
      Cocycle.ofHom K.π' := by
    apply Cocycle.ext
    apply Cochain.ext
    intro a b hab
    by_cases hb : b = 0
    · subst hb
      have ha : a = 0 := by lia
      subst ha
      let ιX : X ⟶ ((CochainComplex.singleFunctor _ 0).obj X).X 0 :=
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv
      have hπ0 : K.π'.f 0 = (K.cochainComplexXIso (-(0 : ℕ)) 0 rfl).hom ≫ aug ≫ ιX :=
        K.π'_f_zero
      simp only [Cocycle.toSingleMk_coe, Cocycle.ofHom_coe, Cochain.ofHom_v]
      have hto : (Cochain.toSingleMk ((K.cochainComplexXIso (-(0 : ℕ)) 0 rfl).hom ≫
          idxFunToHom k 0 (fun _ => 1)) (by simp)).v 0 0 hab =
        ((K.cochainComplexXIso (-(0 : ℕ)) 0 rfl).hom ≫ idxFunToHom k 0 (fun _ => 1)) ≫ ιX :=
        Cochain.toSingleMk_v _ (by simp)
      rw [hto, hhom, hπ0, Category.assoc]
    · exact (HomologicalComplex.isZero_single_obj_X _ 0 X b hb).eq_of_tgt _ _
  have := HasDerivedCategory.standard (ModuleCat.{0} (FunctionFieldInf k ⊗[k] FunctionFieldInf k))
  ext
  change (K.extMk (idxFunToHom k 0 (fun _ => 1)) 1 rfl (koszulD_comp_diag_zero k 0 _)).hom =
    (Ext.mk₀ (𝟙 X)).hom
  rw [K.extMk_hom, Ext.mk₀_hom]
  have hsymm : Cocycle.equivHomShift.symm (Cocycle.toSingleMk
      ((K.cochainComplexXIso (-(0 : ℕ)) 0 rfl).hom ≫ idxFunToHom k 0 (fun _ => 1))
      (by simp) (-(1 : ℕ)) (by lia)
      (by
        dsimp only [K]
        rw [(koszulResolution k).cochainComplex_d (-(1 : ℕ)) (-(0 : ℕ)) 1 0 rfl rfl]
        simp [Category.assoc, koszulD_comp_diag_zero])) =
      ShiftedHom.mk₀ ((0 : ℕ) : ℤ) (by simp) K.π' := by
    rw [hcoc]
    apply Cocycle.equivHomShift.injective
    rw [AddEquiv.apply_symm_apply]
    apply Cocycle.ext
    apply Cochain.ext
    intro a b hab
    have hba : a = b := by lia
    subst hba
    simp [Cocycle.equivHomShift_apply, Cochain.rightUnshift_v _ _ _ a a (add_zero a) a (add_zero a),
      ShiftedHom.mk₀, CategoryTheory.shiftFunctorZero', CochainComplex.shiftFunctorZero_inv_app_f,
      CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq]
  have hmap := ShiftedHom.map_mk₀ ((0 : ℕ) : ℤ) (by simp) K.π' DerivedCategory.Q
  rw [hsymm, hmap, ShiftedHom.mk₀_comp_mk₀, ShiftedHom.mk₀_comp_mk₀]
  congr 1
  simp [Category.assoc]
  rfl

/-! #### Yoneda composition on `ProjectiveResolution.extMk` -/

lemma extMk_comp_extMk {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {X : C} (R : ProjectiveResolution X) {p q : ℕ}
    (f : R.complex.X p ⟶ X) (hf : R.complex.d (p + 1) p ≫ f = 0)
    (g : R.complex.X q ⟶ X) (hg : R.complex.d (q + 1) q ≫ g = 0)
    (ψ : Cocycle R.cochainComplex R.cochainComplex (p : ℤ))
    (hψ : ψ.postcomp R.π' =
      Cocycle.toSingleMk ((R.cochainComplexXIso (-p) p rfl).hom ≫ f) (by simp)
        (-(p + 1 : ℕ)) (by lia)
        (by rw [R.cochainComplex_d (-(p + 1 : ℕ)) (-p) (p + 1) p rfl rfl]; simp [Category.assoc, hf]))
    (hfg : R.complex.d (p + q + 1) (p + q) ≫
        (R.cochainComplexXIso (-(p + q : ℕ)) (p + q) rfl).inv ≫
        ψ.1.v (-(p + q : ℕ)) (-q) (by lia) ≫
        (R.cochainComplexXIso (-q) q rfl).hom ≫ g = 0) :
    (R.extMk f (p + 1) rfl hf).comp (R.extMk g (q + 1) rfl hg) rfl =
      R.extMk ((R.cochainComplexXIso (-(p + q : ℕ)) (p + q) rfl).inv ≫
          ψ.1.v (-(p + q : ℕ)) (-q) (by lia) ≫
          (R.cochainComplexXIso (-q) q rfl).hom ≫ g)
        (p + q + 1) rfl hfg := by
  have := HasDerivedCategory.standard C
  let gCocycle : Cocycle R.cochainComplex ((CochainComplex.singleFunctor C 0).obj X) (q : ℤ) :=
    Cocycle.toSingleMk ((R.cochainComplexXIso (-q) q rfl).hom ≫ g) (by simp)
      (-(q + 1 : ℕ)) (by lia)
      (by rw [R.cochainComplex_d (-(q + 1 : ℕ)) (-q) (q + 1) q rfl rfl]; simp [Category.assoc, hg])
  let fgCocycle : Cocycle R.cochainComplex ((CochainComplex.singleFunctor C 0).obj X) ((p + q : ℕ) : ℤ) :=
    Cocycle.toSingleMk ((R.cochainComplexXIso (-(p + q : ℕ)) (p + q) rfl).hom ≫
        (R.cochainComplexXIso (-(p + q : ℕ)) (p + q) rfl).inv ≫
        ψ.1.v (-(p + q : ℕ)) (-q) (by lia) ≫
        (R.cochainComplexXIso (-q) q rfl).hom ≫ g) (by simp)
      (-(p + q + 1 : ℕ)) (by lia)
      (by
        rw [R.cochainComplex_d (-(p + q + 1 : ℕ)) (-(p + q : ℕ)) (p + q + 1) (p + q) rfl rfl]
        simpa [Category.assoc] using hfg)
  have hcomp_shift :
      ShiftedHom.comp (Cocycle.equivHomShift.symm ψ : ShiftedHom _ _ (p : ℤ))
        (Cocycle.equivHomShift.symm gCocycle : ShiftedHom _ _ (q : ℤ))
        (by push_cast; ring) =
      (Cocycle.equivHomShift.symm fgCocycle : ShiftedHom _ _ ((p + q : ℕ) : ℤ)) := by
    apply Cocycle.equivHomShift.injective
    rw [AddEquiv.apply_symm_apply]
    ext a b hab
    change (Cochain.rightUnshift (Cochain.ofHom ((Cocycle.equivHomShift.symm ψ) ≫
      (Cocycle.equivHomShift.symm gCocycle)⟦(p : ℤ)⟧' ≫
      (CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) (q : ℤ) (p : ℤ) ((p + q : ℕ) : ℤ)
        (by push_cast; ring)).inv.app _)) ((p + q : ℕ) : ℤ) (zero_add _)).v a b hab =
      fgCocycle.1.v a b hab
    rw [Cochain.rightUnshift_v _ _ _ a b hab a (add_zero a)]
    by_cases hb : b = 0
    · subst hb
      have ha : a = -(p + q : ℕ) := by lia
      subst ha
      have hidx : (-(p + q : ℕ) : ℤ) + (p : ℤ) = (-q : ℤ) := by lia
      simp only [Cochain.ofHom_v, HomologicalComplex.comp_f,
        Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f, Cocycle.rightShift_coe]
      rw [Cochain.rightShift_v ψ.1 (p : ℤ) 0 (zero_add _)
        (-(p + q : ℕ)) (-(p + q : ℕ)) (add_zero _) (-q) hidx]
      have hshift_map :
          ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) (p : ℤ)).map
            (gCocycle.rightShift (q : ℤ) 0 (zero_add _)).homOf).f (-(p + q : ℕ)) =
          (gCocycle.1.rightShift (q : ℤ) 0 (zero_add _)).v
            (-(p + q : ℕ) + (p : ℤ)) (-(p + q : ℕ) + (p : ℤ)) (add_zero _) := rfl
      rw [hshift_map, Cochain.rightShift_v gCocycle.1 (q : ℤ) 0 (zero_add _)
        (-(p + q : ℕ) + (p : ℤ)) (-(p + q : ℕ) + (p : ℤ)) (add_zero _) 0 (by lia)]
      let ιX : X ⟶ ((singleFunctor C 0).obj X).X 0 :=
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).inv
      have hgv : gCocycle.1.v (-(p + q : ℕ) + (p : ℤ)) 0 (by lia) =
          (R.cochainComplex.XIsoOfEq hidx).hom ≫
          ((R.cochainComplexXIso (-q) q rfl).hom ≫ g) ≫ ιX := by
        dsimp only [gCocycle]
        rw [Cocycle.toSingleMk_coe]
        have h2 : ∀ (r : ℤ) (hr : r = -(q : ℤ)) (hrq : r + (q : ℤ) = 0),
            (Cochain.toSingleMk ((R.cochainComplexXIso (-q) q rfl).hom ≫ g)
              (by simp : -(q : ℤ) + (q : ℤ) = 0)).v r 0 hrq =
            (R.cochainComplex.XIsoOfEq hr).hom ≫
              (Cochain.toSingleMk ((R.cochainComplexXIso (-q) q rfl).hom ≫ g)
                (by simp : -(q : ℤ) + (q : ℤ) = 0)).v (-q) 0 (by simp) := by
          rintro r rfl hrq
          simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.id_comp]
        exact (h2 _ hidx (by lia)).trans (congrArg _ (Cochain.toSingleMk_v _ _))
      let vψ : R.cochainComplex.X (-(p + q : ℕ)) ⟶ R.cochainComplex.X (-q) :=
        ψ.1.v (-(p + q : ℕ)) (-q) hidx
      have hfgv : fgCocycle.1.v (-(p + q : ℕ)) 0 hab =
          ((R.cochainComplexXIso (-(p + q : ℕ)) (p + q) rfl).hom ≫
            (R.cochainComplexXIso (-(p + q : ℕ)) (p + q) rfl).inv ≫
            vψ ≫ (R.cochainComplexXIso (-q) q rfl).hom ≫ g) ≫ ιX := by
        dsimp only [fgCocycle]
        rw [Cocycle.toSingleMk_coe, Cochain.toSingleMk_v]
        rfl
      rw [hgv, hfgv]
      have haddinv : ((CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) (q : ℤ) (p : ℤ)
          ((p + q : ℕ) : ℤ) (by push_cast; ring)).inv.app ((singleFunctor C 0).obj X)).f
          (-(p + q : ℕ)) =
        (((singleFunctor C 0).obj X).XIsoOfEq (by lia : (-(p + q : ℕ) : ℤ) + (p : ℤ) + (q : ℤ) =
          (-(p + q : ℕ) : ℤ) + ((p + q : ℕ) : ℤ))).hom := by
        rw [CochainComplex.shiftFunctorAdd'_inv_app_f']
      rw [haddinv]
      change ((vψ ≫ _) ≫ (((R.cochainComplex.XIsoOfEq hidx).hom ≫
          ((R.cochainComplexXIso (-q) q rfl).hom ≫ g) ≫ ιX) ≫ _) ≫ _) ≫ _ =
        ((R.cochainComplexXIso (-(p + q : ℕ)) (p + q) rfl).hom ≫
          (R.cochainComplexXIso (-(p + q : ℕ)) (p + q) rfl).inv ≫
          vψ ≫ (R.cochainComplexXIso (-q) q rfl).hom ≫ g) ≫ ιX
      simp only [shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq, Iso.hom_inv_id_assoc,
        eqToIso.hom, eqToIso.inv, Category.assoc]
      have hcancel : ∀ {A B D E E₁ E₂ : C} (f : A ⟶ B) (h1 : B = D) (h2 : D = B) (k' : B ⟶ E)
          (h3 : E = E₁) (h4 : E₁ = E₂) (h5 : E₂ = E),
          (f ≫ eqToHom h1 ≫ ((eqToHom h2 ≫ k') ≫ eqToHom h3) ≫ eqToHom h4) ≫ eqToHom h5 =
            f ≫ k' := by
        rintro A B _ E _ _ f rfl h2 k' rfl rfl h5
        simp
      exact hcancel vψ _ _ ((R.cochainComplexXIso (-q) q rfl).hom ≫ g ≫ ιX) _ _ _
    · simp only [fgCocycle, Cocycle.toSingleMk_coe, Cochain.toSingleMk]
      have h0 : IsZero (((CochainComplex.singleFunctor C 0).obj X).X b) :=
        HomologicalComplex.isZero_single_obj_X _ 0 X b hb
      exact h0.eq_of_tgt _ _
  ext
  simp only [Ext.comp_hom, ProjectiveResolution.extMk_hom, ← hψ,
    Cocycle.equivHomShift_symm_postcomp]
  have hsplit : ShiftedHom.map ((Cocycle.equivHomShift.symm ψ) ≫ R.π'⟦(p : ℤ)⟧') DerivedCategory.Q =
      (ShiftedHom.map (Cocycle.equivHomShift.symm ψ : ShiftedHom _ _ (p : ℤ)) DerivedCategory.Q).comp
        (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map R.π')) (zero_add _) := by
    rw [← ShiftedHom.map_mk₀, ← ShiftedHom.map_comp, ShiftedHom.comp_mk₀]
  rw [hsplit]
  have hmid :
      (ShiftedHom.mk₀ (0 : ℤ) rfl (DerivedCategory.Q.map R.π')).comp
        ((ShiftedHom.mk₀ (0 : ℤ) rfl ((DerivedCategory.singleFunctorIsoCompQ C 0).inv.app X)).comp
          (ShiftedHom.mk₀ (0 : ℤ) rfl ((DerivedCategory.singleFunctorIsoCompQ C 0).hom.app X ≫
            inv (DerivedCategory.Q.map R.π'))) (zero_add _)) (zero_add _) =
      ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (DerivedCategory.Q.obj R.cochainComplex)) := by
    simp only [ShiftedHom.mk₀_comp_mk₀, Iso.inv_hom_id_app_assoc, IsIso.hom_inv_id]
  have hpq : (q : ℤ) + (p : ℤ) = ((p + q : ℕ) : ℤ) := by push_cast; ring
  have hreassoc :
      ∀ {A B D E F G : DerivedCategory C}
        (m1 : ShiftedHom A B (0 : ℤ)) (m2 : ShiftedHom B D (p : ℤ))
        (m3 : ShiftedHom D E (0 : ℤ)) (m4 : ShiftedHom E F (0 : ℤ))
        (m5 : ShiftedHom F B (0 : ℤ)) (m6 : ShiftedHom B E (q : ℤ))
        (m7 : ShiftedHom E G (0 : ℤ)),
      (m1.comp ((m2.comp m3 (zero_add _)).comp m4 (zero_add _)) (add_zero _)).comp
        (m5.comp (m6.comp m7 (zero_add _)) (add_zero _)) hpq =
      m1.comp (((m2.comp (m3.comp (m4.comp m5 (zero_add _)) (zero_add _)) (zero_add _)).comp
        m6 hpq).comp m7 (zero_add _)) (add_zero _) := by
    intro A B D E F G m1 m2 m3 m4 m5 m6 m7
    rw [ShiftedHom.comp_assoc m1 _ _ (add_zero _) hpq (by lia),
      ShiftedHom.comp_assoc (m2.comp m3 (zero_add _)) m4 _ (zero_add _) (add_zero _) hpq,
      ShiftedHom.comp_assoc m2 m3 _ (zero_add _) (add_zero _) hpq,
      ← ShiftedHom.comp_assoc m4 m5 (m6.comp m7 (zero_add _)) (zero_add _) (add_zero _) (by lia),
      ← ShiftedHom.comp_assoc m3 (m4.comp m5 (zero_add _)) (m6.comp m7 (zero_add _)) (zero_add _) (add_zero _) (by lia),
      ← ShiftedHom.comp_assoc m2 (m3.comp (m4.comp m5 (zero_add _)) (zero_add _)) (m6.comp m7 (zero_add _))
        (zero_add _) (add_zero _) hpq,
      ← ShiftedHom.comp_assoc (m2.comp (m3.comp (m4.comp m5 (zero_add _)) (zero_add _)) (zero_add _)) m6 m7
        hpq (zero_add _) (by lia)]
  rw [hreassoc, hmid, ShiftedHom.comp_mk₀_id, ← ShiftedHom.map_comp, hcomp_shift]

/-! #### Explicit right-contraction lift on `koszulResolution` -/

noncomputable def koszulLiftLin (k : Type) [Field k] {p : ℕ} (φ : Idx p → FunctionFieldInf k)
    (n : ℕ) :
    KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) (p + n) →ₗ[FunctionFieldInf k ⊗[k] FunctionFieldInf k]
      KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) n :=
  Finsupp.lsum (FunctionFieldInf k ⊗[k] FunctionFieldInf k) fun s =>
    LinearMap.toSpanSingleton (FunctionFieldInf k ⊗[k] FunctionFieldInf k) _
      (∑ A ∈ (s.1.powersetCard n).attach,
        (invSign A.1 (s.1 \ A.1) •
          (φ ⟨s.1 \ A.1, by
            rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
              (Finset.mem_powersetCard.mp A.2).2]; omega⟩ ⊗ₜ[k] (1 : FunctionFieldInf k))) •
          Finsupp.single ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
            (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k))

lemma koszulLiftLin_single (k : Type) [Field k] {p : ℕ} (φ : Idx p → FunctionFieldInf k)
    (n : ℕ) (s : Idx (p + n)) (r : FunctionFieldInf k ⊗[k] FunctionFieldInf k) :
    koszulLiftLin k φ n (Finsupp.single s r) =
      r • ∑ A ∈ (s.1.powersetCard n).attach,
        (invSign A.1 (s.1 \ A.1) •
          (φ ⟨s.1 \ A.1, by
            rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
              (Finset.mem_powersetCard.mp A.2).2]; omega⟩ ⊗ₜ[k] (1 : FunctionFieldInf k))) •
          Finsupp.single ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
            (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k) := by
  simp only [koszulLiftLin, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

lemma comm_ring_four_mul {R : Type} [CommRing R] (a b c d u t : R) (h : a * b = c * d) :
    (a * u) * (b * t) = (c * t) * (d * u) := by
  rw [mul_mul_mul_comm, h, mul_comm u t, mul_mul_mul_comm]

lemma koszulD_comp_koszulLiftLin (k : Type) [Field k] {p : ℕ} (φ : Idx p → FunctionFieldInf k)
    (n : ℕ) :
    (koszulD _ (koszulT k) n).comp (koszulLiftLin k φ (n + 1)) =
      (koszulLiftLin k φ n).comp (koszulD _ (koszulT k) (p + n)) := by
  let R := FunctionFieldInf k ⊗[k] FunctionFieldInf k
  apply Finsupp.lhom_ext'
  intro s
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, koszulLiftLin_single, koszulD_single,
    one_smul, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let mapPair :
      (Σ A : { A // A ∈ s.1.powersetCard (n + 1) }, { x // x ∈ A.1 }) →
      (Σ x : { x // x ∈ s.1 }, { A' // A' ∈ (s.1.erase x.1).powersetCard n }) :=
    fun ⟨⟨A, hA⟩, ⟨x, hxA⟩⟩ =>
      ⟨⟨x, (Finset.mem_powersetCard.mp hA).1 hxA⟩,
        ⟨A.erase x, Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase x (Finset.mem_powersetCard.mp hA).1,
            by rw [Finset.card_erase_of_mem hxA, (Finset.mem_powersetCard.mp hA).2]; omega⟩⟩⟩
  refine Finset.sum_nbij mapPair (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨⟨A₁, hA₁⟩, ⟨x₁, hx₁⟩⟩ _ ⟨⟨A₂, hA₂⟩, ⟨x₂, hx₂⟩⟩ _ hEq
    simp only [mapPair, Sigma.mk.inj_iff] at hEq
    rcases hEq with ⟨hxEq, hAEq⟩
    have hx_eq : x₁ = x₂ := congrArg Subtype.val hxEq
    subst hx_eq
    have hA_eq : A₁.erase x₁ = A₂.erase x₁ := by
      have := eq_of_heq hAEq
      exact congrArg Subtype.val this
    have hA_full : A₁ = A₂ := by
      change x₁ ∈ A₁ at hx₁
      change x₁ ∈ A₂ at hx₂
      rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, hA_eq]
    subst hA_full
    rfl
  · rintro ⟨⟨x, hx⟩, ⟨A', hA'⟩⟩ _
    have hA's := (Finset.mem_powersetCard.mp hA').1
    have hA'c := (Finset.mem_powersetCard.mp hA').2
    have hxA' : x ∉ A' := fun h => (Finset.notMem_erase x s.1) (hA's h)
    have hAs : insert x A' ⊆ s.1 := Finset.insert_subset_iff.mpr ⟨hx, hA's.trans (Finset.erase_subset x s.1)⟩
    have hAc : (insert x A').card = n + 1 := by rw [Finset.card_insert_of_notMem hxA', hA'c]
    refine ⟨⟨⟨insert x A', Finset.mem_powersetCard.mpr ⟨hAs, hAc⟩⟩,
      ⟨x, Finset.mem_insert_self x A'⟩⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    simp only [mapPair, Sigma.mk.inj_iff]
    refine ⟨trivial, heq_of_eq (Subtype.ext (Finset.erase_insert hxA'))⟩
  · rintro ⟨⟨A, hA⟩, ⟨x, hxA⟩⟩ _
    have hAs := (Finset.mem_powersetCard.mp hA).1
    have hAc := (Finset.mem_powersetCard.mp hA).2
    have hxs : x ∈ s.1 := hAs hxA
    let A' := A.erase x
    have hxA' : x ∉ A' := Finset.notMem_erase x A
    have hA_eq : insert x A' = A := Finset.insert_erase hxA
    let B := s.1 \ A
    have hB_eq : (s.1.erase x) \ A' = B := by
      ext y
      simp only [B, A', Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hyx, hys⟩, hnot⟩
        exact ⟨hys, fun hyA => hnot ⟨hyx, hyA⟩⟩
      · rintro ⟨hys, hyA⟩
        exact ⟨⟨fun h => hyA (h ▸ hxA), hys⟩, fun h => hyA h.2⟩
    have hAB : Disjoint A' B := by
      rw [Finset.disjoint_left]
      intro y hyA' hyB
      exact (Finset.mem_sdiff.mp hyB).2 (Finset.mem_of_mem_erase hyA')
    have hs_eq : s.1 = insert x (A' ∪ B) := by
      ext y
      simp only [B, A', Finset.mem_insert, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · intro hys
        by_cases hyx : y = x
        · exact Or.inl hyx
        · by_cases hyA : y ∈ A
          · exact Or.inr (Or.inl ⟨hyx, hyA⟩)
          · exact Or.inr (Or.inr ⟨hys, hyA⟩)
      · rintro (rfl | ⟨_, hyA⟩ | ⟨hys, _⟩)
        · exact hxs
        · exact hAs hyA
        · exact hys
    have hsign := koszul_lift_sign_eq hAB hxA'
    rw [hA_eq, ← hs_eq] at hsign
    have hB_sub : (⟨s.1 \ A, by rw [Finset.card_sdiff_of_subset hAs, s.2, hAc]; omega⟩ : Idx p) =
        ⟨(s.1.erase x) \ (A.erase x), by
          rw [Finset.card_sdiff_of_subset (Finset.erase_subset_erase x hAs),
            Finset.card_erase_of_mem hxs, Finset.card_erase_of_mem hxA, s.2, hAc]; omega⟩ :=
      Subtype.ext hB_eq.symm
    dsimp only [mapPair]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1
    rw [← hB_sub]
    change (invSign A B • (φ ⟨s.1 \ A, _⟩ ⊗ₜ[k] (1 : FunctionFieldInf k))) *
        (koszulSign A x • koszulT k x) =
      (koszulSign s.1 x • koszulT k x) *
        (invSign A' ((s.1.erase x) \ A') • (φ ⟨s.1 \ A, _⟩ ⊗ₜ[k] (1 : FunctionFieldInf k)))
    rw [hB_eq]
    simp only [zsmul_eq_mul]
    have hcast : ((invSign A B : ℤ) : R) * ((koszulSign A x : ℤ) : R) =
        ((koszulSign s.1 x : ℤ) : R) * ((invSign A' B : ℤ) : R) := by
      dsimp only [R]
      rw [← Int.cast_mul, ← Int.cast_mul, hsign]
    exact comm_ring_four_mul _ _ _ _ _ _ hcast

noncomputable def koszulLiftHom (k : Type) [Field k] {p : ℕ} (φ : Idx p → FunctionFieldInf k)
    (n : ℕ) :
    (koszulResolution k).complex.X (p + n) ⟶ (koszulResolution k).complex.X n :=
  ModuleCat.ofHom (koszulLiftLin k φ n)

lemma koszulLiftCocycle_v_eq (k : Type) [Field k] {p : ℕ} (φ : Idx p → FunctionFieldInf k)
    {a b : ℤ} {m n : ℕ} (hmn : m = n)
    (hnb : -(m : ℤ) = b) (hna : -((p + m : ℕ) : ℤ) = a)
    (hnb' : -(n : ℤ) = b) (hna' : -((p + n : ℕ) : ℤ) = a) :
    ((m * p : ℕ) : ℤ).negOnePow •
      ((koszulResolution k).cochainComplexXIso a (p + m) hna).hom ≫
      koszulLiftHom k φ m ≫
      ((koszulResolution k).cochainComplexXIso b m hnb).inv =
    ((n * p : ℕ) : ℤ).negOnePow •
      ((koszulResolution k).cochainComplexXIso a (p + n) hna').hom ≫
      koszulLiftHom k φ n ≫
      ((koszulResolution k).cochainComplexXIso b n hnb').inv := by
  subst hmn; rfl

noncomputable def koszulLiftCocycle (k : Type) [Field k] {p : ℕ}
    (φ : Idx p → FunctionFieldInf k) :
    Cocycle (koszulResolution k).cochainComplex (koszulResolution k).cochainComplex (p : ℤ) :=
  let K := koszulResolution k
  let c : Cochain K.cochainComplex K.cochainComplex (p : ℤ) :=
    Cochain.mk fun a b hab =>
      if hb : b ≤ 0 then
        let n : ℕ := (-b).toNat
        have hnb : -(n : ℤ) = b := by omega
        have hna : -((p + n : ℕ) : ℤ) = a := by omega
        ((n * p : ℕ) : ℤ).negOnePow •
          (K.cochainComplexXIso a (p + n) hna).hom ≫
          koszulLiftHom k φ n ≫
          (K.cochainComplexXIso b n hnb).inv
      else 0
  Cocycle.mk c ((p : ℤ) + 1) rfl (by
    apply Cochain.ext
    intro a b hab
    rw [δ_v (p : ℤ) ((p : ℤ) + 1) rfl c a b hab (b - 1) (a + 1) rfl rfl, Cochain.zero_v]
    by_cases hb : b ≤ 0
    · let n : ℕ := (-b).toNat
      have hnb : -(n : ℤ) = b := by omega
      have hnb1 : -((n + 1 : ℕ) : ℤ) = b - 1 := by omega
      have hna : -((p + (n + 1) : ℕ) : ℤ) = a := by omega
      have hna1 : -((p + n : ℕ) : ℤ) = a + 1 := by omega
      have hb1 : b - 1 ≤ 0 := by omega
      have h1 : c.v a (b - 1) (by omega) =
          (((n + 1) * p : ℕ) : ℤ).negOnePow •
            (K.cochainComplexXIso a (p + (n + 1)) hna).hom ≫
            koszulLiftHom k φ (n + 1) ≫
            (K.cochainComplexXIso (b - 1) (n + 1) hnb1).inv := by
        simp only [c, Cochain.mk_v, dif_pos hb1]
        exact koszulLiftCocycle_v_eq k φ (by omega : (-(b - 1)).toNat = n + 1) _ _ hnb1 hna
      have h2 : c.v (a + 1) b (by omega) =
          ((n * p : ℕ) : ℤ).negOnePow •
            (K.cochainComplexXIso (a + 1) (p + n) hna1).hom ≫
            koszulLiftHom k φ n ≫
            (K.cochainComplexXIso b n hnb).inv := by
        simp only [c, Cochain.mk_v, dif_pos hb]
        exact koszulLiftCocycle_v_eq k φ rfl _ _ hnb hna1
      rw [h1, h2,
        K.cochainComplex_d (b - 1) b (n + 1) n hnb1 hnb,
        K.cochainComplex_d a (a + 1) (p + (n + 1)) (p + n) hna hna1]
      simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
        Iso.inv_hom_id_assoc]
      have hcomm : koszulLiftHom k φ (n + 1) ≫ K.complex.d (n + 1) n =
          K.complex.d (p + (n + 1)) (p + n) ≫ koszulLiftHom k φ n := by
        apply ModuleCat.hom_ext
        rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
        have hd1 : (K.complex.d (n + 1) n).hom = koszulD _ (koszulT k) n :=
          congrArg ModuleCat.Hom.hom (koszulComplex_d k n)
        have hd2 : (K.complex.d (p + (n + 1)) (p + n)).hom = koszulD _ (koszulT k) (p + n) :=
          congrArg ModuleCat.Hom.hom (koszulComplex_d k (p + n))
        have hl1 : (koszulLiftHom k φ (n + 1)).hom = koszulLiftLin k φ (n + 1) := rfl
        have hl2 : (koszulLiftHom k φ n).hom = koszulLiftLin k φ n := rfl
        rw [hd1, hd2, hl1, hl2]
        exact koszulD_comp_koszulLiftLin k φ n
      rw [reassoc_of% hcomm]
      have hcoeff : ((((n + 1) * p : ℕ) : ℤ).negOnePow : ℤ) +
          (((p : ℤ) + 1).negOnePow * ((n * p : ℕ) : ℤ).negOnePow : ℤ) = 0 := by
        have hmul : (((n + 1) * p : ℕ) : ℤ) = ((n * p : ℕ) : ℤ) + (p : ℤ) := by
          push_cast; ring
        rw [hmul, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_one]
        simp [Units.val_mul, mul_comm]
      simp only [Units.smul_def, smul_smul, ← add_smul, hcoeff, zero_smul]
    · have h0 : IsZero (K.cochainComplex.X b) :=
        CochainComplex.isZero_of_isStrictlyLE K.cochainComplex 0 b (by omega)
      exact h0.eq_of_tgt _ _)

lemma koszulLiftCocycle_v (k : Type) [Field k] {p : ℕ} (φ : Idx p → FunctionFieldInf k)
    (n : ℕ) :
    (koszulLiftCocycle k φ).1.v (-((p + n : ℕ) : ℤ)) (-(n : ℤ)) (by lia) =
      ((n * p : ℕ) : ℤ).negOnePow •
        ((koszulResolution k).cochainComplexXIso (-((p + n : ℕ) : ℤ)) (p + n) rfl).hom ≫
        koszulLiftHom k φ n ≫
        ((koszulResolution k).cochainComplexXIso (-(n : ℤ)) n rfl).inv := by
  have hb : (-(n : ℤ)) ≤ 0 := by omega
  simp only [koszulLiftCocycle, Cocycle.mk_coe, Cochain.mk_v, dif_pos hb]
  exact koszulLiftCocycle_v_eq k φ (by omega : (-(-(n : ℤ))).toNat = n) _ _ rfl rfl

lemma koszulLiftCocycle_v_zero (k : Type) [Field k] {p : ℕ} (φ : Idx p → FunctionFieldInf k) :
    (koszulLiftCocycle k φ).1.v (-(p : ℤ)) 0 (by lia) =
      ((koszulResolution k).cochainComplexXIso (-(p : ℤ)) p rfl).hom ≫
      koszulLiftHom k φ 0 ≫
      ((koszulResolution k).cochainComplexXIso 0 0 rfl).inv := by
  have hb : (0 : ℤ) ≤ 0 := le_rfl
  simp only [koszulLiftCocycle, Cocycle.mk_coe, Cochain.mk_v, dif_pos hb]
  have h1 := koszulLiftCocycle_v_eq k φ (a := -(p : ℤ)) (b := 0) (m := (-0 : ℤ).toNat) (n := 0)
    rfl (by omega) (by omega) rfl (by simp)
  simp only [Nat.zero_mul, Nat.cast_zero, Int.negOnePow_zero, one_smul] at h1
  exact h1

lemma koszulLiftHom_zero_comp_aug (k : Type) [Field k] {p : ℕ}
    (φ : Idx p → FunctionFieldInf k) :
    (koszulLiftHom k φ 0 :
        (koszulResolution k).complex.X p ⟶ (koszulResolution k).complex.X 0) ≫
      (koszulAug k :
        (koszulResolution k).complex.X 0 ⟶ diagModule k (FunctionFieldInf k)) =
    idxFunToHom k p φ := by
  apply koszulHom_ext
  intro s
  change Algebra.TensorProduct.lmul' k ((koszulLiftLin k φ 0 (Finsupp.single s 1)) ⟨∅, rfl⟩) =
    (idxFunToHom k p φ).hom (Finsupp.single s 1)
  rw [koszulLiftLin_single, idxFunToHom_apply_single, one_smul, map_one, one_mul]
  have hpow : s.1.powersetCard 0 = {∅} := Finset.powersetCard_zero s.1
  have hatt : (s.1.powersetCard 0).attach =
      ({⟨∅, by simp [hpow]⟩} : Finset { A // A ∈ s.1.powersetCard 0 }) := by
    ext ⟨A, hA⟩
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff, Subtype.mk.injEq]
    exact Finset.mem_singleton.mp (hpow ▸ hA)
  rw [hatt, Finset.sum_singleton]
  dsimp only
  have hsub : (⟨s.1 \ ∅, by rw [Finset.sdiff_empty]; exact s.2⟩ : Idx p) = s :=
    Subtype.ext (Finset.sdiff_empty)
  have hinv0 : invSign ∅ (s.1 \ ∅) = 1 := by simp [invSign, invCount]
  rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    hinv0, one_zsmul, hsub, Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

lemma koszulLiftCocycle_postcomp_π' (k : Type) [Field k] {p : ℕ}
    (φ : Idx p → FunctionFieldInf k) :
    (koszulLiftCocycle k φ).postcomp (koszulResolution k).π' =
      Cocycle.toSingleMk (((koszulResolution k).cochainComplexXIso (-p) p rfl).hom ≫
          idxFunToHom k p φ) (by simp)
        (-(p + 1 : ℕ)) (by lia)
        (by
          rw [(koszulResolution k).cochainComplex_d (-(p + 1 : ℕ)) (-p) (p + 1) p rfl rfl]
          simp [Category.assoc, koszulD_comp_diag_zero]) := by
  let X := diagModule k (FunctionFieldInf k)
  apply Cocycle.ext
  apply Cochain.ext
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    have ha : a = -(p : ℤ) := by lia
    subst ha
    let ιX : diagModule k (FunctionFieldInf k) ⟶
        ((CochainComplex.singleFunctor _ 0).obj (diagModule k (FunctionFieldInf k))).X 0 :=
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (diagModule k (FunctionFieldInf k))).inv
    let aug : (koszulResolution k).complex.X 0 ⟶ diagModule k (FunctionFieldInf k) := koszulAug k
    let lift0 : (koszulResolution k).complex.X p ⟶ (koszulResolution k).complex.X 0 :=
      koszulLiftHom k φ 0
    have hπ0 : (koszulResolution k).π'.f 0 =
        ((koszulResolution k).cochainComplexXIso 0 0 rfl).hom ≫ aug ≫ ιX :=
      (koszulResolution k).π'_f_zero
    have hlift0 : (koszulLiftCocycle k φ).1.v (-(p : ℤ)) 0 (by lia) =
        ((koszulResolution k).cochainComplexXIso (-(p : ℤ)) p rfl).hom ≫
        lift0 ≫ ((koszulResolution k).cochainComplexXIso 0 0 rfl).inv :=
      koszulLiftCocycle_v_zero k φ
    simp only [Cocycle.postcomp_coe]
    rw [Cochain.comp_v _ _ (add_zero (p : ℤ)) (-(p : ℤ)) 0 0 (by lia) (add_zero 0),
      Cochain.ofHom_v, hlift0, hπ0, Cocycle.toSingleMk_coe, Cochain.toSingleMk_v]
    change (((koszulResolution k).cochainComplexXIso (-(p : ℤ)) p rfl).hom ≫
        lift0 ≫ ((koszulResolution k).cochainComplexXIso 0 0 rfl).inv) ≫
      ((koszulResolution k).cochainComplexXIso 0 0 rfl).hom ≫ aug ≫ ιX =
      (((koszulResolution k).cochainComplexXIso (-(p : ℤ)) p rfl).hom ≫ idxFunToHom k p φ) ≫ ιX
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hcomp0 : lift0 ≫ aug = idxFunToHom k p φ := koszulLiftHom_zero_comp_aug k φ
    rw [reassoc_of% hcomp0]
  · exact (HomologicalComplex.isZero_single_obj_X _ 0 X b hb).eq_of_tgt _ _

lemma idxFunToExt_comp (k : Type) [Field k] {p q : ℕ}
    (φ : Idx p → FunctionFieldInf k) (ψ : Idx q → FunctionFieldInf k) :
    (idxFunToExt k p φ).comp (idxFunToExt k q ψ) rfl =
      idxFunToExt k (p + q)
        (fun s => ∑ A ∈ (s.1.powersetCard p).attach,
          invSign A.1 (s.1 \ A.1) •
            (φ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ *
             ψ ⟨s.1 \ A.1, by
               rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
                 (Finset.mem_powersetCard.mp A.2).2]; omega⟩)) := by
  let K := koszulResolution k
  change (K.extMk (idxFunToHom k p φ) (p + 1) rfl (koszulD_comp_diag_zero k p _)).comp
      (K.extMk (idxFunToHom k q ψ) (q + 1) rfl (koszulD_comp_diag_zero k q _)) rfl =
    K.extMk (idxFunToHom k (p + q) _) (p + q + 1) rfl (koszulD_comp_diag_zero k (p + q) _)
  rw [extMk_comp_extMk K (idxFunToHom k p φ) (koszulD_comp_diag_zero k p _)
      (idxFunToHom k q ψ) (koszulD_comp_diag_zero k q _)
      (koszulLiftCocycle k φ) (koszulLiftCocycle_postcomp_π' k φ)
      (koszulD_comp_diag_zero k (p + q) _)]
  congr 1
  rw [koszulLiftCocycle_v k φ q]
  dsimp only [K]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc,
    Iso.inv_hom_id_assoc]
  apply koszulHom_ext
  intro s
  rw [ModuleCat.hom_smul, ModuleCat.hom_comp]
  let gL : KoszulMod (FunctionFieldInf k ⊗[k] FunctionFieldInf k) q →ₗ[FunctionFieldInf k ⊗[k] FunctionFieldInf k]
      diagModule k (FunctionFieldInf k) := (idxFunToHom k q ψ).hom
  change (((q * p : ℕ) : ℤ).negOnePow : ℤ) •
      (gL (koszulLiftLin k φ q (Finsupp.single s 1)) : FunctionFieldInf k) =
    ((idxFunToHom k (p + q) _).hom (Finsupp.single s 1) : FunctionFieldInf k)
  have hgL_single : ∀ (t : Idx q) (r : FunctionFieldInf k ⊗[k] FunctionFieldInf k),
      (gL (Finsupp.single t r) : FunctionFieldInf k) = Algebra.TensorProduct.lmul' k r * ψ t :=
    fun t r => idxFunToHom_apply_single k q ψ t r
  let val : { A // A ∈ s.1.powersetCard q } → FunctionFieldInf k := fun A =>
    gL ((invSign A.1 (s.1 \ A.1) •
      (φ ⟨s.1 \ A.1, by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
          (Finset.mem_powersetCard.mp A.2).2]; omega⟩ ⊗ₜ[k] (1 : FunctionFieldInf k))) •
      Finsupp.single ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
        (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k))
  have hterm : ∀ A : { A // A ∈ s.1.powersetCard q },
      val A =
      invSign A.1 (s.1 \ A.1) •
        (φ ⟨s.1 \ A.1, by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
            (Finset.mem_powersetCard.mp A.2).2]; omega⟩ *
         ψ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩) := by
    intro A
    have h1 := map_smul gL
      (invSign A.1 (s.1 \ A.1) •
        (φ ⟨s.1 \ A.1, by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
            (Finset.mem_powersetCard.mp A.2).2]; omega⟩ ⊗ₜ[k] (1 : FunctionFieldInf k)))
      (Finsupp.single ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
        (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k))
    change (gL _ : FunctionFieldInf k) = _
    rw [h1]
    let y : FunctionFieldInf k :=
      gL (Finsupp.single ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
        (1 : FunctionFieldInf k ⊗[k] FunctionFieldInf k))
    change Algebra.TensorProduct.lmul' k (invSign A.1 (s.1 \ A.1) •
        (φ ⟨s.1 \ A.1, _⟩ ⊗ₜ[k] (1 : FunctionFieldInf k))) * y = _
    have hy : y = ψ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ := by
      dsimp only [y]
      rw [hgL_single, map_one, one_mul]
    rw [hy]
    rw [map_zsmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, zsmul_eq_mul, zsmul_eq_mul,
      mul_assoc]
  rw [koszulLiftLin_single, idxFunToHom_apply_single, one_smul, map_one, one_mul, map_sum]
  change ((((q * p : ℕ) : ℤ).negOnePow : ℤ) • ∑ A ∈ (s.1.powersetCard q).attach, val A) =
    ∑ B ∈ (s.1.powersetCard p).attach,
      invSign B.1 (s.1 \ B.1) •
        (φ ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩ *
         ψ ⟨s.1 \ B.1, by
           rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp B.2).1, s.2,
             (Finset.mem_powersetCard.mp B.2).2]; omega⟩)
  simp_rw [hterm]
  rw [zsmul_eq_mul, Finset.mul_sum]
  let flipSub : { A // A ∈ s.1.powersetCard q } → { B // B ∈ s.1.powersetCard p } :=
    fun A => ⟨s.1 \ A.1, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
        (Finset.mem_powersetCard.mp A.2).2]; omega⟩⟩
  refine Finset.sum_nbij flipSub (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
  · rintro ⟨A₁, hA₁⟩ _ ⟨A₂, hA₂⟩ _ hEq
    have h1 : s.1 \ A₁ = s.1 \ A₂ := congrArg Subtype.val hEq
    apply Subtype.ext
    dsimp only
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA₁).1,
      ← Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA₂).1, h1]
  · rintro ⟨B, hB⟩ _
    refine ⟨⟨s.1 \ B, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hB).1, s.2,
        (Finset.mem_powersetCard.mp hB).2]; omega⟩⟩, Finset.mem_coe.mpr (Finset.mem_attach _ _), ?_⟩
    exact Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hB).1)
  · rintro ⟨A, hA⟩ _
    have hAs := (Finset.mem_powersetCard.mp hA).1
    have hAc := (Finset.mem_powersetCard.mp hA).2
    have hBc : (s.1 \ A).card = p := by rw [Finset.card_sdiff_of_subset hAs, s.2, hAc]; omega
    have hA_back : s.1 \ (s.1 \ A) = A := Finset.sdiff_sdiff_eq_self hAs
    have hdisj : Disjoint (s.1 \ A) A := disjoint_sdiff_self_left
    have hswap := invSign_swap hdisj
    rw [hBc, hAc] at hswap
    have hneg : (((q * p : ℕ) : ℤ).negOnePow : ℤ) * invSign A (s.1 \ A) =
        invSign (s.1 \ A) A := by
      rw [hswap, ← mul_assoc]
      have hpow : (((q * p : ℕ) : ℤ).negOnePow : ℤ) * (-1 : ℤ) ^ (p * q) = 1 := by
        rw [Nat.mul_comm q p, Int.coe_negOnePow_natCast, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [hpow, one_mul]
    have hA_sub : (⟨s.1 \ (s.1 \ A), by
        rw [Finset.card_sdiff_of_subset Finset.sdiff_subset, s.2, hBc]; omega⟩ : Idx q) =
        ⟨A, hAc⟩ := Subtype.ext hA_back
    dsimp only [flipSub]
    rw [hA_sub, hA_back]
    simp only [zsmul_eq_mul]
    have hcast : ((((q * p : ℕ) : ℤ).negOnePow : ℤ) : FunctionFieldInf k) *
        ((invSign A (s.1 \ A) : ℤ) : FunctionFieldInf k) =
        ((invSign (s.1 \ A) A : ℤ) : FunctionFieldInf k) := by
      have := congrArg (Int.cast (R := FunctionFieldInf k)) hneg
      simpa only [Int.cast_mul] using this
    rw [← mul_assoc, hcast]

noncomputable def degEquivFinsupp (k : Type) [Field k] (n : ℕ) :
    HHComponent k (FunctionFieldInf k) n ≃ₗ[FunctionFieldInf k]
      AltComponent (FunctionFieldInf k) (ℕ →₀ FunctionFieldInf k) n :=
  (LinearEquiv.ofBijective (idxFunToExt k n) (idxFunToExt_bijective k n)).symm.trans
    (idxFunEquivAlt (FunctionFieldInf k) n)

lemma degEquivFinsupp_symm_apply (k : Type) [Field k] (n : ℕ)
    (α : AltComponent (FunctionFieldInf k) (ℕ →₀ FunctionFieldInf k) n) :
    (degEquivFinsupp k n).symm α = idxFunToExt k n (altToIdxFun (FunctionFieldInf k) n α) := rfl

lemma degEquivFinsupp_one (k : Type) [Field k] :
    degEquivFinsupp k 0 (Ext.mk₀ (𝟙 (diagModule k (FunctionFieldInf k)))) =
      altOne (FunctionFieldInf k) (ℕ →₀ FunctionFieldInf k) := by
  apply (degEquivFinsupp k 0).symm.injective
  rw [LinearEquiv.symm_apply_apply, degEquivFinsupp_symm_apply]
  exact (idxFunToExt_one k).symm

lemma degEquivFinsupp_mul (k : Type) [Field k] {p q : ℕ}
    (a : HHComponent k (FunctionFieldInf k) p) (b : HHComponent k (FunctionFieldInf k) q) :
    degEquivFinsupp k (p + q) (a.comp b rfl) =
      altMul (degEquivFinsupp k p a) (degEquivFinsupp k q b) := by
  obtain ⟨α, rfl⟩ := (degEquivFinsupp k p).symm.surjective a
  obtain ⟨β, rfl⟩ := (degEquivFinsupp k q).symm.surjective b
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply (degEquivFinsupp k (p + q)).symm.injective
  rw [LinearEquiv.symm_apply_apply, degEquivFinsupp_symm_apply,
    degEquivFinsupp_symm_apply, degEquivFinsupp_symm_apply, idxFunToExt_comp]
  congr 1
  ext s
  exact (altToIdxFun_altMul α β s).symm

noncomputable def hhEquivAltFinsupp (k : Type) [Field k] :
    HH k (FunctionFieldInf k) ≃ₐ[FunctionFieldInf k]
      AltAlg (FunctionFieldInf k) (ℕ →₀ FunctionFieldInf k) :=
  AlgEquiv.ofAlgHom
    (DirectSum.toAlgebra (FunctionFieldInf k) (HHComponent k (FunctionFieldInf k))
      (fun n => (DirectSum.lof (FunctionFieldInf k) ℕ
          (AltComponent (FunctionFieldInf k) (ℕ →₀ FunctionFieldInf k)) n).comp
        (degEquivFinsupp k n).toLinearMap)
      (by
        change DirectSum.of _ 0 (degEquivFinsupp k 0 (Ext.mk₀ (𝟙 _))) = DirectSum.of _ 0 (altOne _ _)
        rw [degEquivFinsupp_one])
      (fun {p q} a b => by
        change DirectSum.of _ (p + q) (degEquivFinsupp k (p + q) (a.comp b rfl)) =
          DirectSum.of _ p (degEquivFinsupp k p a) * DirectSum.of _ q (degEquivFinsupp k q b)
        rw [DirectSum.of_mul_of]
        exact congrArg (DirectSum.of _ (p + q)) (degEquivFinsupp_mul k a b)))
    (DirectSum.toAlgebra (FunctionFieldInf k)
      (AltComponent (FunctionFieldInf k) (ℕ →₀ FunctionFieldInf k))
      (fun n => (DirectSum.lof (FunctionFieldInf k) ℕ
          (HHComponent k (FunctionFieldInf k)) n).comp
        (degEquivFinsupp k n).symm.toLinearMap)
      (by
        change DirectSum.of _ 0 ((degEquivFinsupp k 0).symm (altOne _ _)) =
          DirectSum.of _ 0 (Ext.mk₀ (𝟙 _))
        rw [← degEquivFinsupp_one k, LinearEquiv.symm_apply_apply])
      (fun {p q} α β => by
        change DirectSum.of _ (p + q) ((degEquivFinsupp k (p + q)).symm (altMul α β)) =
          DirectSum.of _ p ((degEquivFinsupp k p).symm α) *
            DirectSum.of _ q ((degEquivFinsupp k q).symm β)
        rw [DirectSum.of_mul_of]
        congr 1
        apply (degEquivFinsupp k (p + q)).injective
        rw [LinearEquiv.apply_symm_apply]
        change altMul α β =
          degEquivFinsupp k (p + q) (((degEquivFinsupp k p).symm α).comp ((degEquivFinsupp k q).symm β) rfl)
        rw [degEquivFinsupp_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
    (by
      apply DirectSum.algHom_ext (FunctionFieldInf k)
        (AltComponent (FunctionFieldInf k) (ℕ →₀ FunctionFieldInf k))
      intro n α
      simp only [AlgHom.comp_apply, AlgHom.id_apply, directSum_toAlgebra_of,
        LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply])
    (by
      apply DirectSum.algHom_ext (FunctionFieldInf k) (HHComponent k (FunctionFieldInf k))
      intro n a
      simp only [AlgHom.comp_apply, AlgHom.id_apply, directSum_toAlgebra_of,
        LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])

lemma hhEquivAltFinsupp_of (k : Type) [Field k] (n : ℕ)
    (x : HHComponent k (FunctionFieldInf k) n) :
    hhEquivAltFinsupp k (DirectSum.of (HHComponent k (FunctionFieldInf k)) n x) =
      DirectSum.of (AltComponent (FunctionFieldInf k) (ℕ →₀ FunctionFieldInf k)) n
        (degEquivFinsupp k n x) := by
  dsimp only [hhEquivAltFinsupp]
  rw [AlgEquiv.ofAlgHom_apply, directSum_toAlgebra_of]
  rfl

lemma hhEquivAltFinsupp_apply_zero (k : Type) [Field k] (x : HH k (FunctionFieldInf k)) :
    (hhEquivAltFinsupp k x) 0 = degEquivFinsupp k 0 (x 0) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n a =>
    rw [hhEquivAltFinsupp_of]
    by_cases hn : n = 0
    · subst hn; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn),
        map_zero]
  | add x y hx hy => simp [map_add, hx, hy]

/-! ### Section 5: Nilpotency dichotomy on `AltAlg F (ℕ →₀ F)` -/

/-- The union of `m` disjoint adjacent pairs `{2*i, 2*i+1}` for `i ∈ J`. -/
def sympPairs (J : Finset ℕ) : Finset ℕ :=
  J.biUnion fun i => {2 * i, 2 * i + 1}

lemma card_sympPairs (J : Finset ℕ) : (sympPairs J).card = 2 * J.card := by
  unfold sympPairs
  rw [Finset.card_biUnion]
  · simp [Finset.card_pair (by omega : 2 * _ ≠ 2 * _ + 1)]
    ring
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega

lemma sympPairs_erase (J : Finset ℕ) {i : ℕ} (hi : i ∈ J) :
    sympPairs J \ {2 * i, 2 * i + 1} = sympPairs (J.erase i) := by
  ext x
  simp only [sympPairs, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro ⟨⟨j, hj, hx⟩, hnot⟩
    refine ⟨j, ⟨?_, hj⟩, hx⟩
    intro hji; subst hji; exact hnot hx
  · rintro ⟨j, ⟨hji, hj⟩, hx⟩
    refine ⟨⟨j, hj, hx⟩, ?_⟩
    intro hx2
    rcases hx with rfl | rfl <;> rcases hx2 with h | h <;> omega

lemma invSign_pair_sympPairs (J : Finset ℕ) {i : ℕ} (hi : i ∈ J) :
    invSign {2 * i, 2 * i + 1} (sympPairs J \ {2 * i, 2 * i + 1}) = 1 := by
  rw [sympPairs_erase J hi]
  unfold invSign invCount
  have heven : Even ((({2 * i, 2 * i + 1} ×ˢ sympPairs (J.erase i)).filter
      (fun p => p.2 < p.1)).card) := by
    let B := sympPairs (J.erase i)
    have hlt_eq : ∀ b ∈ B, b < 2 * i ↔ b < 2 * i + 1 := by
      intro b hb
      simp only [B, sympPairs, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton] at hb
      rcases hb with ⟨j, ⟨hji, _⟩, rfl | rfl⟩ <;> omega
    have hsplit : ({2 * i, 2 * i + 1} ×ˢ B).filter (fun p => p.2 < p.1) =
        (B.filter (· < 2 * i)).image (fun b => (2 * i, b)) ∪
        (B.filter (· < 2 * i)).image (fun b => (2 * i + 1, b)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl, hb⟩, hlt⟩
        · exact Or.inl ⟨b, ⟨hb, hlt⟩, rfl, rfl⟩
        · exact Or.inr ⟨b, ⟨hb, (hlt_eq b hb).mpr hlt⟩, rfl, rfl⟩
      · rintro (⟨b', ⟨hb', hlt⟩, rfl, rfl⟩ | ⟨b', ⟨hb', hlt⟩, rfl, rfl⟩)
        · exact ⟨⟨Or.inl rfl, hb'⟩, hlt⟩
        · exact ⟨⟨Or.inr rfl, hb'⟩, (hlt_eq b' hb').mp hlt⟩
    have hdisj : Disjoint ((B.filter (· < 2 * i)).image (fun b => (2 * i, b)))
        ((B.filter (· < 2 * i)).image (fun b => (2 * i + 1, b))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, rfl, _⟩
      rcases h2 with ⟨_, _, h, _⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact ⟨_, rfl⟩
  exact heven.neg_one_pow

open scoped Classical in
noncomputable def sympForm (F : Type) [CommRing F] : AltComponent F (ℕ →₀ F) 2 :=
  idxFunToAlt F 2 (fun s => if ∃ i : ℕ, s.1 = {2 * i, 2 * i + 1} then 1 else 0)

open scoped Classical in
lemma altToIdxFun_sympForm (F : Type) [CommRing F] (s : Idx 2) :
    altToIdxFun F 2 (sympForm F) s = if ∃ i : ℕ, s.1 = {2 * i, 2 * i + 1} then 1 else 0 := by
  change (idxFunEquivAlt F 2).symm (idxFunEquivAlt F 2 _) s = _
  rw [LinearEquiv.symm_apply_apply]

lemma sympForm_pow_mem_deg (F : Type) [CommRing F] (m : ℕ) :
    ∃ α : AltComponent F (ℕ →₀ F) (2 * m),
      (DirectSum.of (AltComponent F (ℕ →₀ F)) 2 (sympForm F)) ^ m =
        DirectSum.of (AltComponent F (ℕ →₀ F)) (2 * m) α ∧
      ∀ (J : Finset ℕ) (hJ : J.card = m),
        altToIdxFun F (2 * m) α ⟨sympPairs J, by rw [card_sympPairs, hJ]⟩ = (m.factorial : F) := by
  induction m with
  | zero =>
    refine ⟨altOne F (ℕ →₀ F), rfl, fun J hJ => ?_⟩
    simp [altToIdxFun_one]
  | succ m ihm =>
    rcases ihm with ⟨α, hpow, hval⟩
    let β : AltComponent F (ℕ →₀ F) (2 * (m + 1)) :=
      (altMul α (sympForm F)).domDomCongr (finCongr (by omega : 2 * m + 2 = 2 * (m + 1)))
    refine ⟨β, ?_, ?_⟩
    · rw [pow_succ, hpow, DirectSum.of_mul_of]
      apply DirectSum.of_eq_of_gradedMonoid_eq
      change GradedMonoid.mk (2 * m + 2) (altMul α (sympForm F)) = GradedMonoid.mk (2 * (m + 1)) β
      have hmk : ∀ {a b : ℕ} (h : a = b) (x : AltComponent F (ℕ →₀ F) a),
          GradedMonoid.mk a x = GradedMonoid.mk b (x.domDomCongr (finCongr h)) := by
        rintro a _ rfl x; congr 1
      exact hmk (by omega) _
    · intro J hJ
      have hβ_eq : altToIdxFun F (2 * (m + 1)) β ⟨sympPairs J, by rw [card_sympPairs, hJ]⟩ =
          altToIdxFun F (2 * m + 2) (altMul α (sympForm F))
            ⟨sympPairs J, by rw [card_sympPairs, hJ]; omega⟩ := by
        simp only [β, altToIdxFun, LinearMap.coe_mk, AddHom.coe_mk,
          AlternatingMap.domDomCongr_apply]
        congr 1
      rw [hβ_eq]
      -- Use commutativity of even forms or directly `altMul (sympForm F) α`:
      have hcomm : altToIdxFun F (2 * m + 2) (altMul α (sympForm F))
            ⟨sympPairs J, by rw [card_sympPairs, hJ]; omega⟩ =
          altToIdxFun F (2 + 2 * m) (altMul (sympForm F) α)
            ⟨sympPairs J, by rw [card_sympPairs, hJ]; omega⟩ := by
        rw [altToIdxFun_altMul, altToIdxFun_altMul]
        let flip : { A // A ∈ (sympPairs J).powersetCard (2 * m) } →
            { B // B ∈ (sympPairs J).powersetCard 2 } :=
          fun A => ⟨sympPairs J \ A.1, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
            rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, card_sympPairs, hJ,
              (Finset.mem_powersetCard.mp A.2).2]; omega⟩⟩
        refine Finset.sum_nbij flip (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
        · rintro ⟨A₁, hA₁⟩ _ ⟨A₂, hA₂⟩ _ hEq
          have hEq' : sympPairs J \ A₁ = sympPairs J \ A₂ := congrArg Subtype.val hEq
          apply Subtype.ext
          dsimp only
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA₁).1,
            ← Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA₂).1, hEq']
        · rintro ⟨B, hB⟩ _
          refine ⟨⟨sympPairs J \ B, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
            rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hB).1, card_sympPairs, hJ,
              (Finset.mem_powersetCard.mp hB).2]; omega⟩⟩, Finset.mem_coe.mpr (Finset.mem_attach _ _),
            Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hB).1)⟩
        · rintro ⟨A, hA⟩ _
          have hAs := (Finset.mem_powersetCard.mp hA).1
          have hAc := (Finset.mem_powersetCard.mp hA).2
          have hBc : (sympPairs J \ A).card = 2 := by
            rw [Finset.card_sdiff_of_subset hAs, card_sympPairs, hJ, hAc]; omega
          have hdisj : Disjoint A (sympPairs J \ A) := disjoint_sdiff_self_right
          have hswap := invSign_swap hdisj
          rw [hAc, hBc] at hswap
          have hev : (-1 : ℤ) ^ (2 * m * 2) = 1 :=
            (show Even (2 * m * 2) from ⟨2 * m, by ring⟩).neg_one_pow
          rw [hev, one_mul] at hswap
          have hback : sympPairs J \ (sympPairs J \ A) = A := Finset.sdiff_sdiff_eq_self hAs
          have hsub : (⟨sympPairs J \ (sympPairs J \ A), by
              rw [Finset.card_sdiff_of_subset Finset.sdiff_subset, card_sympPairs, hJ, hBc]; omega⟩ : Idx (2 * m)) =
              ⟨A, hAc⟩ := Subtype.ext hback
          simp only [flip, hback, hsub, ← hswap, mul_comm (altToIdxFun F (2 * m) α _)]
      rw [hcomm, altToIdxFun_altMul]
      have hfilter :
          ∑ A ∈ ((sympPairs J).powersetCard 2).attach,
            invSign A.1 (sympPairs J \ A.1) •
              (altToIdxFun F 2 (sympForm F) ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ *
               altToIdxFun F (2 * m) α ⟨sympPairs J \ A.1, by
                 rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1,
                   card_sympPairs, hJ, (Finset.mem_powersetCard.mp A.2).2]; omega⟩) =
          ∑ _i ∈ J.attach, (m.factorial : F) := by
        let pairOf : { i // i ∈ J } → { A // A ∈ (sympPairs J).powersetCard 2 } := fun i =>
          ⟨{2 * i.1, 2 * i.1 + 1}, Finset.mem_powersetCard.mpr ⟨by
            intro x hx; simp only [sympPairs, Finset.mem_biUnion]; exact ⟨i.1, i.2, hx⟩,
            Finset.card_pair (by omega)⟩⟩
        have hpair_inj : Function.Injective pairOf := by
          rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hEq
          have hset : ({2 * i₁, 2 * i₁ + 1} : Finset ℕ) = {2 * i₂, 2 * i₂ + 1} :=
            congrArg Subtype.val hEq
          have hmem : 2 * i₁ ∈ ({2 * i₂, 2 * i₂ + 1} : Finset ℕ) := by
            rw [← hset]; exact Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> exact Subtype.ext (show i₁ = i₂ by omega)
        let T : Finset { A // A ∈ (sympPairs J).powersetCard 2 } := J.attach.image pairOf
        have hsubT : T ⊆ ((sympPairs J).powersetCard 2).attach := fun _ _ => Finset.mem_attach _ _
        rw [← Finset.sum_subset hsubT]
        · rw [Finset.sum_image (fun a _ b _ h => hpair_inj h)]
          refine Finset.sum_congr rfl (fun ⟨i, hi⟩ _ => ?_)
          have hinv1 : invSign {2 * i, 2 * i + 1} (sympPairs J \ {2 * i, 2 * i + 1}) = 1 :=
            invSign_pair_sympPairs J hi
          have hsymp1 : altToIdxFun F 2 (sympForm F)
              ⟨{2 * i, 2 * i + 1}, Finset.card_pair (by omega)⟩ = 1 := by
            rw [altToIdxFun_sympForm, if_pos (⟨i, rfl⟩ : ∃ j, {2 * i, 2 * i + 1} = {2 * j, 2 * j + 1})]
          have herase : (⟨sympPairs J \ {2 * i, 2 * i + 1}, by
              rw [Finset.card_sdiff_of_subset (by
                intro x hx; simp only [sympPairs, Finset.mem_biUnion]; exact ⟨i, hi, hx⟩),
                card_sympPairs, hJ, Finset.card_pair (by omega)]; omega⟩ : Idx (2 * m)) =
              ⟨sympPairs (J.erase i), by
                rw [card_sympPairs, Finset.card_erase_of_mem hi, hJ]; omega⟩ :=
            Subtype.ext (sympPairs_erase J hi)
          change invSign {2 * i, 2 * i + 1} (sympPairs J \ {2 * i, 2 * i + 1}) •
              (altToIdxFun F 2 (sympForm F) ⟨{2 * i, 2 * i + 1}, _⟩ *
               altToIdxFun F (2 * m) α ⟨sympPairs J \ {2 * i, 2 * i + 1}, _⟩) = (m.factorial : F)
          rw [hinv1, one_zsmul, hsymp1, one_mul, herase,
            hval (J.erase i) (by rw [Finset.card_erase_of_mem hi, hJ]; omega)]
        · intro A _ hAnot
          have hno : ¬ ∃ i : ℕ, A.1 = {2 * i, 2 * i + 1} := by
            rintro ⟨i, hiEq⟩
            have h2i : 2 * i ∈ sympPairs J :=
              (Finset.mem_powersetCard.mp A.2).1 (hiEq ▸ Finset.mem_insert_self _ _)
            simp only [sympPairs, Finset.mem_biUnion, Finset.mem_insert,
              Finset.mem_singleton] at h2i
            rcases h2i with ⟨j, hj, hji⟩
            have hij : i = j := by omega
            subst hij
            apply hAnot
            exact Finset.mem_image.mpr ⟨⟨i, hj⟩, Finset.mem_attach _ _, Subtype.ext hiEq.symm⟩
          rw [altToIdxFun_sympForm, if_neg hno, zero_mul, smul_zero]
      rw [hfilter, Finset.sum_const, Finset.card_attach, hJ, nsmul_eq_mul,
        Nat.factorial_succ, Nat.cast_mul]

lemma exists_nonnilpotent_of_charZero (F : Type) [Field F] [CharZero F] :
    ∃ x : AltAlg F (ℕ →₀ F), x 0 = 0 ∧ ¬ IsNilpotent x := by
  refine ⟨DirectSum.of (AltComponent F (ℕ →₀ F)) 2 (sympForm F), ?_, ?_⟩
  · exact DirectSum.of_eq_of_ne _ _ _ (by decide)
  · rintro ⟨m, hm⟩
    obtain ⟨α, hpow, hval⟩ := sympForm_pow_mem_deg F m
    rw [hpow] at hm
    have hα0 : α = 0 := by
      have := congrArg (fun z : AltAlg F (ℕ →₀ F) => z (2 * m)) hm
      simpa [DirectSum.of_eq_same] using this
    have hfac := hval (Finset.range m) (Finset.card_range m)
    rw [hα0, map_zero, Pi.zero_apply] at hfac
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) hfac.symm

lemma altMul_graded_comm (F : Type) [CommRing F] {p q : ℕ}
    (α : AltComponent F (ℕ →₀ F) p) (β : AltComponent F (ℕ →₀ F) q) :
    DirectSum.of (AltComponent F (ℕ →₀ F)) p α *
      DirectSum.of (AltComponent F (ℕ →₀ F)) q β =
    ((-1 : ℤ) ^ (p * q)) •
      (DirectSum.of (AltComponent F (ℕ →₀ F)) q β *
        DirectSum.of (AltComponent F (ℕ →₀ F)) p α) := by
  rw [DirectSum.of_mul_of, DirectSum.of_mul_of]
  have hz : ((-1 : ℤ) ^ (p * q)) •
      DirectSum.of (AltComponent F (ℕ →₀ F)) (q + p) (altMul β α) =
      DirectSum.of (AltComponent F (ℕ →₀ F)) (q + p) (((-1 : ℤ) ^ (p * q)) • altMul β α) :=
    (map_zsmul (DirectSum.of (AltComponent F (ℕ →₀ F)) (q + p)) ((-1 : ℤ) ^ (p * q)) (altMul β α)).symm
  change DirectSum.of (AltComponent F (ℕ →₀ F)) (p + q) (altMul α β) =
    ((-1 : ℤ) ^ (p * q)) • DirectSum.of (AltComponent F (ℕ →₀ F)) (q + p) (altMul β α)
  rw [hz]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  have hmk : ∀ {a b : ℕ} (h : a = b) (x : AltComponent F (ℕ →₀ F) a)
      (y : AltComponent F (ℕ →₀ F) b),
      (∀ (s : Finset ℕ) (ha : s.card = a) (hb : s.card = b),
        altToIdxFun F a x ⟨s, ha⟩ = altToIdxFun F b y ⟨s, hb⟩) →
      GradedMonoid.mk a x = GradedMonoid.mk b y := by
    rintro a _ rfl x y hxy
    congr 1
    apply (idxFunEquivAlt F a).symm.injective
    ext ⟨s, hs⟩
    exact hxy s hs hs
  apply hmk (add_comm p q)
  intro s hpq hqp
  rw [map_zsmul, Pi.smul_apply, altToIdxFun_altMul, altToIdxFun_altMul, Finset.smul_sum]
  let flip : { A // A ∈ s.powersetCard p } → { B // B ∈ s.powersetCard q } :=
    fun A => ⟨s \ A.1, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, hpq,
        (Finset.mem_powersetCard.mp A.2).2]; omega⟩⟩
  refine Finset.sum_nbij flip (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
  · rintro ⟨A₁, hA₁⟩ _ ⟨A₂, hA₂⟩ _ hEq
    have hEq' : s \ A₁ = s \ A₂ := congrArg Subtype.val hEq
    apply Subtype.ext
    dsimp only
    rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA₁).1,
      ← Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA₂).1, hEq']
  · rintro ⟨B, hB⟩ _
    refine ⟨⟨s \ B, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
      rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hB).1, hpq,
        (Finset.mem_powersetCard.mp hB).2]; omega⟩⟩, Finset.mem_coe.mpr (Finset.mem_attach _ _),
      Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hB).1)⟩
  · rintro ⟨A, hA⟩ _
    have hAs := (Finset.mem_powersetCard.mp hA).1
    have hAc := (Finset.mem_powersetCard.mp hA).2
    have hBc : (s \ A).card = q := by rw [Finset.card_sdiff_of_subset hAs, hpq, hAc]; omega
    have hback : s \ (s \ A) = A := Finset.sdiff_sdiff_eq_self hAs
    have hdisj : Disjoint A (s \ A) := disjoint_sdiff_self_right
    have hswap := invSign_swap hdisj
    rw [hAc, hBc] at hswap
    have hsub : (⟨s \ (s \ A), by
        rw [Finset.card_sdiff_of_subset Finset.sdiff_subset, hqp, hBc]; omega⟩ : Idx p) =
        ⟨A, hAc⟩ := Subtype.ext hback
    simp only [flip, hback, hsub, zsmul_eq_mul]
    have h1 : (((-1 : ℤ) ^ (p * q) : ℤ) : F) * ((invSign (s \ A) A : ℤ) : F) =
        ((invSign A (s \ A) : ℤ) : F) := by
      rw [hswap, Int.cast_mul, ← mul_assoc, ← Int.cast_mul, ← pow_add, ← two_mul, pow_mul]
      norm_num
    calc ((invSign A (s \ A) : ℤ) : F) * (altToIdxFun F p α ⟨A, hAc⟩ * altToIdxFun F q β ⟨s \ A, hBc⟩)
        = ((((-1 : ℤ) ^ (p * q) : ℤ) : F) * ((invSign (s \ A) A : ℤ) : F)) *
            (altToIdxFun F q β ⟨s \ A, hBc⟩ * altToIdxFun F p α ⟨A, hAc⟩) := by
          rw [h1, mul_comm (altToIdxFun F p α _)]
      _ = (((-1 : ℤ) ^ (p * q) : ℤ) : F) *
            (((invSign (s \ A) A : ℤ) : F) * (altToIdxFun F q β ⟨s \ A, hBc⟩ * altToIdxFun F p α ⟨A, hAc⟩)) := by
          ring

lemma alt_odd_sq_eq_zero (F : Type) [CommRing F] {n : ℕ} (hn : Odd n)
    (α : AltComponent F (ℕ →₀ F) n) :
    (DirectSum.of (AltComponent F (ℕ →₀ F)) n α) ^ 2 = 0 := by
  rw [sq, DirectSum.of_mul_of]
  have h0 : altMul α α = 0 := by
    apply (idxFunEquivAlt F (n + n)).symm.injective
    ext s
    rw [map_zero, Pi.zero_apply]
    change altToIdxFun F (n + n) (altMul α α) s = 0
    rw [altToIdxFun_altMul]
    let flip : { A // A ∈ s.1.powersetCard n } → { A // A ∈ s.1.powersetCard n } :=
      fun A => ⟨s.1 \ A.1, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
          (Finset.mem_powersetCard.mp A.2).2]; omega⟩⟩
    refine Finset.sum_involution (fun A _ => flip A) ?_ ?_ (fun _ _ => Finset.mem_attach _ _) ?_
    · rintro ⟨A, hA⟩ _
      have hAs := (Finset.mem_powersetCard.mp hA).1
      have hAc := (Finset.mem_powersetCard.mp hA).2
      have hBc : (s.1 \ A).card = n := by rw [Finset.card_sdiff_of_subset hAs, s.2, hAc]; omega
      have hback : s.1 \ (s.1 \ A) = A := Finset.sdiff_sdiff_eq_self hAs
      have hsub : (⟨s.1 \ (s.1 \ A), by
          rw [Finset.card_sdiff_of_subset Finset.sdiff_subset, s.2, hBc]; omega⟩ : Idx n) =
          ⟨A, hAc⟩ := Subtype.ext hback
      have hswap := invSign_swap (disjoint_sdiff_self_right : Disjoint A (s.1 \ A))
      rw [hAc, hBc, (hn.mul hn).neg_one_pow, neg_one_mul] at hswap
      simp only [flip, hback, hsub, hswap, neg_smul, mul_comm (altToIdxFun F n α ⟨s.1 \ A, hBc⟩),
        add_neg_cancel]
    · rintro ⟨A, hA⟩ _ _ hfix
      have hAs := (Finset.mem_powersetCard.mp hA).1
      have hAc := (Finset.mem_powersetCard.mp hA).2
      have hpos : 0 < A.card := by rcases hn with ⟨m, rfl⟩; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have h1 : s.1 \ A = A := congrArg Subtype.val hfix
      have hx2 : x ∈ s.1 \ A := h1.symm ▸ hx
      exact (Finset.mem_sdiff.mp hx2).2 hx
    · rintro ⟨A, hA⟩ _
      exact Subtype.ext (Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hA).1)
  change DirectSum.of (AltComponent F (ℕ →₀ F)) (n + n) (altMul α α) = 0
  rw [h0, map_zero]

/-- Ordered partitions of a finset `s` into `m` pairwise disjoint blocks of size `n`. -/
def ordParts (m n : ℕ) (s : Finset ℕ) : Finset (Fin m → Finset ℕ) :=
  (Fintype.piFinset fun _ : Fin m => s.powersetCard n).filter fun f =>
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ Finset.univ.biUnion f = s

def tupleInvSign {m : ℕ} (f : Fin m → Finset ℕ) : ℤ :=
  ∏ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
    invSign (f p.1) (f p.2)

lemma tupleInvSign_comp_perm {m n : ℕ} (hn : Even n) (f : Fin m → Finset ℕ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (f i) (f j)) (hcard : ∀ i, (f i).card = n)
    (σ : Equiv.Perm (Fin m)) :
    tupleInvSign (f ∘ σ) = tupleInvSign f := by
  unfold tupleInvSign
  have hsymm : ∀ a b : Fin m, a ≠ b → invSign (f a) (f b) = invSign (f b) (f a) := by
    intro a b hab
    rw [invSign_swap (hdisj b a hab.symm), hcard b, hcard a, (hn.mul_left n).neg_one_pow, one_mul]
  let P : Finset (Fin m × Fin m) :=
    (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  let g : Fin m × Fin m → Fin m × Fin m :=
    fun p => if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  refine Finset.prod_nbij g ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    have hne : σ a ≠ σ b := fun h => ne_of_lt hp (σ.injective h)
    dsimp [g]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at h₁ h₂
    dsimp [g] at hEq
    split_ifs at hEq with c1 c2 c2
    · rcases Prod.mk.inj hEq with ⟨e1, e2⟩
      exact Prod.ext (σ.injective e1) (σ.injective e2)
    · rcases Prod.mk.inj hEq with ⟨e1, e2⟩
      have ha : a₁ = b₂ := σ.injective e1
      have hb : b₁ = a₂ := σ.injective e2
      subst ha; subst hb
      exact absurd h₁ (not_lt_of_gt h₂)
    · rcases Prod.mk.inj hEq with ⟨e1, e2⟩
      have ha : b₁ = a₂ := σ.injective e1
      have hb : a₁ = b₂ := σ.injective e2
      subst ha; subst hb
      exact absurd h₁ (not_lt_of_gt h₂)
    · rcases Prod.mk.inj hEq with ⟨e1, e2⟩
      exact Prod.ext (σ.injective e2) (σ.injective e1)
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hxy
    have hne : σ.symm x ≠ σ.symm y := fun h => ne_of_lt hxy (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(σ.symm x, σ.symm y), by simp [P, hlt], ?_⟩
      simp [g, hxy]
    · refine ⟨(σ.symm y, σ.symm x), by simp [P, hgt], ?_⟩
      simp [g, not_lt_of_gt hxy]
  · rintro ⟨a, b⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have hne : σ a ≠ σ b := fun h => ne_of_lt hp (σ.injective h)
    dsimp [g, Function.comp_apply]
    split_ifs with h
    · rfl
    · exact hsymm (σ a) (σ b) hne

lemma invCount_biUnion_right {ι : Type*} (I : Finset ι) (A : Finset ℕ) (f : ι → Finset ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    invCount A (I.biUnion f) = ∑ i ∈ I, invCount A (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [invCount]
  | insert a I ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hda : Disjoint (f a) (I.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj a (Finset.mem_insert_self a I) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    have h1 : invCount A (f a ∪ I.biUnion f) = invCount A (f a) + invCount A (I.biUnion f) := by
      unfold invCount
      have hu : (A ×ˢ (f a ∪ I.biUnion f)).filter (fun p => p.2 < p.1) =
          (A ×ˢ f a).filter (fun p => p.2 < p.1) ∪ (A ×ˢ I.biUnion f).filter (fun p => p.2 < p.1) := by
        ext ⟨x, y⟩; simp [and_or_left, or_and_right]
      have hd : Disjoint ((A ×ˢ f a).filter (fun p => p.2 < p.1))
          ((A ×ˢ I.biUnion f).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        exact Finset.disjoint_left.mp hda (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
          (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
      rw [hu, Finset.card_union_of_disjoint hd]
    rw [h1, ih (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]

lemma invSign_biUnion_right {ι : Type*} (I : Finset ι) (A : Finset ℕ) (f : ι → Finset ℕ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (f i) (f j)) :
    invSign A (I.biUnion f) = ∏ i ∈ I, invSign A (f i) := by
  unfold invSign
  rw [invCount_biUnion_right I A f hdisj, Finset.prod_pow_eq_pow_sum]

set_option maxHeartbeats 800000 in
lemma alt_even_pow_formula (F : Type) [CommRing F] {n : ℕ} (hn : Even n)
    (α : AltComponent F (ℕ →₀ F) n) (m : ℕ) :
    ∃ β : AltComponent F (ℕ →₀ F) (m * n),
      (DirectSum.of (AltComponent F (ℕ →₀ F)) n α) ^ m =
        DirectSum.of (AltComponent F (ℕ →₀ F)) (m * n) β ∧
      ∀ s : Idx (m * n),
        altToIdxFun F (m * n) β s =
          ∑ f ∈ (ordParts m n s.1).attach,
            tupleInvSign f.1 •
              ∏ i : Fin m,
                altToIdxFun F n α ⟨f.1 i, by
                  have hf := (Finset.mem_filter.mp f.2).1
                  exact (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hf) i)).2⟩ := by
  induction m with
  | zero =>
    let one0 : AltComponent F (ℕ →₀ F) (0 * n) :=
      (altOne F (ℕ →₀ F)).domDomCongr (finCongr (Nat.zero_mul n).symm)
    refine ⟨one0, ?_, fun s => ?_⟩
    · rw [pow_zero, DirectSum.one_def]
      apply DirectSum.of_eq_of_gradedMonoid_eq
      have hmk : ∀ {a b : ℕ} (h : a = b) (x : AltComponent F (ℕ →₀ F) a),
          GradedMonoid.mk a x = GradedMonoid.mk b (x.domDomCongr (finCongr h)) := by
        rintro a _ rfl x; congr 1
      exact hmk (Nat.zero_mul n).symm (altOne F (ℕ →₀ F))
    · have hs0 : s.1 = ∅ := Finset.card_eq_zero.mp (s.2.trans (Nat.zero_mul n))
      have huniq : ordParts 0 n s.1 = {Fin.elim0} := by
        ext f
        simp only [ordParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powersetCard,
          Finset.mem_singleton]
        constructor
        · intro _; ext i; exact Fin.elim0 i
        · rintro rfl
          refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
          simp [hs0]
      have hatt : (ordParts 0 n s.1).attach = {⟨Fin.elim0, by simp [huniq]⟩} := by
        ext ⟨f, hf⟩; simp [Finset.mem_singleton.mp (huniq ▸ hf)]
      rw [hatt, Finset.sum_singleton]
      have hone0 : altToIdxFun F (0 * n) one0 s = 1 := by
        simp only [one0, altToIdxFun, LinearMap.coe_mk, AddHom.coe_mk,
          AlternatingMap.domDomCongr_apply]
        rfl
      rw [hone0]
      simp [tupleInvSign]
  | succ m ihm =>
    rcases ihm with ⟨β, hpow, hval⟩
    let γ : AltComponent F (ℕ →₀ F) ((m + 1) * n) :=
      (altMul α β).domDomCongr (finCongr (by ring : n + m * n = (m + 1) * n))
    refine ⟨γ, ?_, ?_⟩
    · rw [pow_succ', hpow, DirectSum.of_mul_of]
      apply DirectSum.of_eq_of_gradedMonoid_eq
      have hmk : ∀ {a b : ℕ} (h : a = b) (x : AltComponent F (ℕ →₀ F) a),
          GradedMonoid.mk a x = GradedMonoid.mk b (x.domDomCongr (finCongr h)) := by
        rintro a _ rfl x; congr 1
      exact hmk (by ring) _
    · intro s
      have hγ_eq : altToIdxFun F ((m + 1) * n) γ s =
          altToIdxFun F (n + m * n) (altMul α β) ⟨s.1, by rw [s.2]; ring⟩ := by
        simp only [γ, altToIdxFun, LinearMap.coe_mk, AddHom.coe_mk,
          AlternatingMap.domDomCongr_apply]
        congr 1
      rw [hγ_eq, altToIdxFun_altMul]
      have hexp :
          ∑ A ∈ (s.1.powersetCard n).attach,
            invSign A.1 (s.1 \ A.1) •
              (altToIdxFun F n α ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ *
               altToIdxFun F (m * n) β ⟨s.1 \ A.1, by
                 rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
                   (Finset.mem_powersetCard.mp A.2).2]; ring_nf; omega⟩) =
          ∑ A ∈ (s.1.powersetCard n).attach,
            ∑ g ∈ (ordParts m n (s.1 \ A.1)).attach,
              (invSign A.1 (s.1 \ A.1) * tupleInvSign g.1) •
                (altToIdxFun F n α ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩ *
                 ∏ i : Fin m,
                   altToIdxFun F n α ⟨g.1 i, (Finset.mem_powersetCard.mp
                     (Fintype.mem_piFinset.mp (Finset.mem_filter.mp g.2).1 i)).2⟩) := by
        refine Finset.sum_congr rfl (fun A _ => ?_)
        rw [hval ⟨s.1 \ A.1, by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp A.2).1, s.2,
            (Finset.mem_powersetCard.mp A.2).2]; ring_nf; omega⟩, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun g _ => ?_)
        simp only [zsmul_eq_mul, Int.cast_mul]; ring
      rw [hexp, Finset.sum_sigma']
      let consPart :
          (Σ A : { A // A ∈ s.1.powersetCard n }, { g // g ∈ ordParts m n (s.1 \ A.1) }) →
          { f // f ∈ ordParts (m + 1) n s.1 } :=
        fun ⟨⟨A, hA⟩, ⟨g, hg⟩⟩ =>
          ⟨Fin.cons A g, by
            have hAs := (Finset.mem_powersetCard.mp hA).1
            have hAc := (Finset.mem_powersetCard.mp hA).2
            have hg1 := (Finset.mem_filter.mp hg).1
            have hg2 := (Finset.mem_filter.mp hg).2.1
            have hg3 := (Finset.mem_filter.mp hg).2.2
            simp only [ordParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powersetCard]
            refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
            · refine Fin.cases ⟨hAs, hAc⟩ (fun j => ?_) i
              have hj := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hg1 j)
              exact ⟨hj.1.trans Finset.sdiff_subset, hj.2⟩
            · revert j
              refine Fin.cases ?_ (fun i' => ?_) i
              · intro j
                refine Fin.cases (fun h => absurd rfl h) (fun j' _ => ?_) j
                have hj := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hg1 j')).1
                exact Disjoint.mono_right hj disjoint_sdiff_self_right
              · intro j
                refine Fin.cases (fun _ => ?_) (fun j' h' => ?_) j
                · have hi := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hg1 i')).1
                  exact Disjoint.mono_left hi disjoint_sdiff_self_left
                · exact hg2 i' j' (fun h => h' (congrArg Fin.succ h))
            · ext x
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi⟩
                refine Fin.cases (fun h => hAs h) (fun j h => ?_) i hi
                exact Finset.sdiff_subset (hg3 ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
              · intro hx
                by_cases hxA : x ∈ A
                · exact ⟨0, hxA⟩
                · have hxd : x ∈ s.1 \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
                  rw [← hg3, Finset.mem_biUnion] at hxd
                  rcases hxd with ⟨j, _, hj⟩
                  exact ⟨j.succ, hj⟩⟩
      refine Finset.sum_nbij consPart (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
      · rintro ⟨⟨A₁, _⟩, ⟨g₁, _⟩⟩ _ ⟨⟨A₂, _⟩, ⟨g₂, _⟩⟩ _ hEq
        have hf : (Fin.cons A₁ g₁ : Fin (m + 1) → Finset ℕ) = Fin.cons A₂ g₂ := by
          simpa only [consPart] using congrArg Subtype.val hEq
        have hAeq : A₁ = A₂ := by simpa using congrFun hf 0
        subst hAeq
        have hgeq : g₁ = g₂ := by funext i; simpa using congrFun hf i.succ
        subst hgeq
        rfl
      · rintro ⟨f, hf⟩ _
        have hf1 := (Finset.mem_filter.mp hf).1
        have hf2 := (Finset.mem_filter.mp hf).2.1
        have hf3 := (Finset.mem_filter.mp hf).2.2
        have hA : f 0 ∈ s.1.powersetCard n := Fintype.mem_piFinset.mp hf1 0
        have hg : (fun i : Fin m => f i.succ) ∈ ordParts m n (s.1 \ f 0) := by
          simp only [ordParts, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powersetCard]
          refine ⟨fun i => ?_, fun i j hij => hf2 i.succ j.succ (Fin.succ_injective _ |>.ne hij), ?_⟩
          · have hi := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf1 i.succ)
            refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hi.1 hx, ?_⟩, hi.2⟩
            exact Finset.disjoint_left.mp (hf2 i.succ 0 (Fin.succ_ne_zero i)) hx
          · ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
            constructor
            · rintro ⟨i, hi⟩
              exact ⟨hf3 ▸ Finset.mem_biUnion.mpr ⟨i.succ, Finset.mem_univ _, hi⟩,
                Finset.disjoint_left.mp (hf2 i.succ 0 (Fin.succ_ne_zero i)) hi⟩
            · rintro ⟨hxs, hx0⟩
              rw [← hf3, Finset.mem_biUnion] at hxs
              rcases hxs with ⟨i, _, hxi⟩
              refine Fin.cases (fun h => absurd h hx0) (fun j h => ⟨j, h⟩) i hxi
        refine ⟨⟨⟨f 0, hA⟩, ⟨fun i => f i.succ, hg⟩⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        apply Subtype.ext; funext i; refine Fin.cases rfl (fun _ => rfl) i
      · rintro ⟨⟨A, hA⟩, ⟨g, hg⟩⟩ _
        have hg2 := (Finset.mem_filter.mp hg).2.1
        have hg3 := (Finset.mem_filter.mp hg).2.2
        have hsign : invSign A (s.1 \ A) * tupleInvSign g = tupleInvSign (Fin.cons A g) := by
          rw [← hg3, invSign_biUnion_right Finset.univ A g (fun i _ j _ hij => hg2 i j hij)]
          unfold tupleInvSign
          let P := (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
            (fun p => p.1 < p.2)
          let P0 := P.filter (fun p => p.1 = 0)
          let P1 := P.filter (fun p => p.1 ≠ 0)
          have hdisjP : Disjoint P0 P1 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
          have hunionP : P0 ∪ P1 = P := by
            ext p; simp only [P0, P1, Finset.mem_union, Finset.mem_filter]
            by_cases h : p.1 = 0 <;> simp [h]
          rw [show (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter
              (fun p => p.1 < p.2) = P from rfl, ← hunionP, Finset.prod_union hdisjP]
          congr 1
          · refine Finset.prod_nbij (fun i : Fin m => ((0 : Fin (m + 1)), i.succ)) ?_ ?_ ?_ ?_
            · intro i _; simp [P0, P, Fin.succ_pos]
            · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ (Prod.mk.inj h).2
            · rintro ⟨a, b⟩ hmem
              simp only [Finset.mem_coe, P0, P, Finset.mem_filter, Finset.mem_product,
                Finset.mem_univ, true_and] at hmem
              rcases hmem with ⟨hlt, rfl⟩
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt)
              exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
            · intro i _; rfl
          · refine Finset.prod_nbij (fun p : Fin m × Fin m => (p.1.succ, p.2.succ)) ?_ ?_ ?_ ?_
            · rintro ⟨a, b⟩ h
              simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
                true_and] at h ⊢
              exact ⟨Fin.succ_lt_succ_iff.mpr h, Fin.succ_ne_zero a⟩
            · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
              rcases Prod.mk.inj h with ⟨h1, h2⟩
              exact Prod.ext (Fin.succ_injective _ h1) (Fin.succ_injective _ h2)
            · rintro ⟨a, b⟩ h
              simp only [Finset.mem_coe, P1, P, Finset.mem_filter, Finset.mem_product,
                Finset.mem_univ, true_and] at h
              obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr h.2
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_trans (Fin.succ_pos i) h.1))
              exact ⟨(i, j), by simp [Fin.succ_lt_succ_iff.mp h.1], rfl⟩
            · rintro ⟨a, b⟩ _; rfl
        rw [hsign]
        congr 1
        rw [Fin.prod_univ_succ]
        rfl

lemma alt_even_pow_p_eq_zero (F : Type) [CommRing F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {n : ℕ} (hn : Even n) (hn0 : 0 < n) (α : AltComponent F (ℕ →₀ F) n) :
    (DirectSum.of (AltComponent F (ℕ →₀ F)) n α) ^ p = 0 := by
  classical
  obtain ⟨β, hpow, hval⟩ := alt_even_pow_formula F hn α p
  rw [hpow]
  have hβ0 : β = 0 := by
    apply (idxFunEquivAlt F (p * n)).symm.injective
    ext s
    rw [map_zero, Pi.zero_apply]
    change altToIdxFun F (p * n) β s = 0
    rw [hval s]
    let S := { f // f ∈ ordParts p n s.1 }
    let act : Equiv.Perm (Fin p) → S → S := fun σ f =>
      ⟨f.1 ∘ σ, by
        have hf1 := (Finset.mem_filter.mp f.2).1
        have hf2 := (Finset.mem_filter.mp f.2).2.1
        have hf3 := (Finset.mem_filter.mp f.2).2.2
        simp only [ordParts, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i => Fintype.mem_piFinset.mp hf1 (σ i),
          fun i j hij => hf2 (σ i) (σ j) (fun h => hij (σ.injective h)), ?_⟩
        trans Finset.univ.biUnion f.1
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
        · exact hf3⟩
    let term : S → F := fun f =>
      tupleInvSign f.1 • ∏ i : Fin p, altToIdxFun F n α
        ⟨f.1 i, (Finset.mem_powersetCard.mp
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp f.2).1 i)).2⟩
    have hinv : ∀ (σ : Equiv.Perm (Fin p)) (f : S), term (act σ f) = term f := by
      intro σ f
      have hf1 := (Finset.mem_filter.mp f.2).1
      have hf2 := (Finset.mem_filter.mp f.2).2.1
      have hcard : ∀ i, (f.1 i).card = n := fun i =>
        (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf1 i)).2
      simp only [term, act]
      rw [tupleInvSign_comp_perm hn f.1 hf2 hcard σ]
      congr 1
      exact Fintype.prod_equiv σ _ _ (fun _ => rfl)
    have hfree : ∀ (f : S) (σ₁ σ₂ : Equiv.Perm (Fin p)), act σ₁ f = act σ₂ f → σ₁ = σ₂ := by
      intro f σ₁ σ₂ hEq
      have hf1 := (Finset.mem_filter.mp f.2).1
      have hf2 := (Finset.mem_filter.mp f.2).2.1
      have hfun : f.1 ∘ σ₁ = f.1 ∘ σ₂ := congrArg Subtype.val hEq
      ext i
      by_contra hne
      have hne' : σ₁ i ≠ σ₂ i := fun h => hne (congrArg Fin.val h)
      have hdisj := hf2 (σ₁ i) (σ₂ i) hne'
      have hpos : 0 < (f.1 (σ₁ i)).card := by
        rw [(Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hf1 (σ₁ i))).2]; exact hn0
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hx2 : x ∈ f.1 (σ₂ i) := by
        have hfx : f.1 (σ₁ i) = f.1 (σ₂ i) := congrFun hfun i
        exact hfx ▸ hx
      exact Finset.disjoint_left.mp hdisj hx hx2
    -- Sum `term` over `S` by summing `term (act σ f)` over `(σ, f)` and dividing by `p!`:
    -- Even better: partition `S` into orbits of `Equiv.Perm (Fin p)`!
    let orb : S → Finset S := fun f => Finset.univ.image (fun σ : Equiv.Perm (Fin p) => act σ f)
    have hcard_orb : ∀ f : S, (orb f).card = p.factorial := by
      intro f
      rw [Finset.card_image_of_injective _ (fun σ₁ σ₂ h => hfree f σ₁ σ₂ h),
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hmem_orb : ∀ f : S, f ∈ orb f := fun f =>
      Finset.mem_image.mpr ⟨1, Finset.mem_univ _, Subtype.ext rfl⟩
    have horb_eq : ∀ f g : S, g ∈ orb f → orb g = orb f := by
      intro f g hg
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hg
      ext h
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, rfl⟩
        exact ⟨σ * τ, Subtype.ext rfl⟩
      · rintro ⟨ρ, rfl⟩
        exact ⟨σ⁻¹ * ρ, Subtype.ext (by ext i; simp [act])⟩
    let orbs : Finset (Finset S) := Finset.univ.image orb
    have hpart : ∑ f : S, term f = ∑ O ∈ orbs, ∑ f ∈ O, term f := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (s := Finset.univ) (t := orbs)
        (fun f _ => Finset.mem_image_of_mem orb (Finset.mem_univ f)) term]
      refine Finset.sum_congr rfl (fun O hO => ?_)
      obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.mp hO
      congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h ▸ hmem_orb g, fun h => horb_eq f₀ g h⟩
    change ∑ f : S, term f = 0
    rw [hpart]
    refine Finset.sum_eq_zero (fun O hO => ?_)
    obtain ⟨f₀, _, rfl⟩ := Finset.mem_image.mp hO
    have hconst : ∀ f ∈ orb f₀, term f = term f₀ := by
      intro f hf
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hf
      exact hinv σ f₀
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_orb f₀, nsmul_eq_mul]
    have hdvd : (p : ℕ) ∣ p.factorial := Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl
    have hzero : ((p.factorial : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p p.factorial).mpr hdvd
    rw [hzero, zero_mul]
  rw [hβ0, map_zero]

set_option maxHeartbeats 800000 in
lemma all_pos_nilpotent_of_charP (F : Type) [CommRing F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (x : AltAlg F (ℕ →₀ F)) (hx0 : x 0 = 0) : IsNilpotent x := by
  let _ : Ring (AltAlg F (ℕ →₀ F)) := inferInstance
  classical
  let xEven : AltAlg F (ℕ →₀ F) :=
    ∑ n ∈ x.support.filter Even, DirectSum.of (AltComponent F (ℕ →₀ F)) n (x n)
  let xOdd : AltAlg F (ℕ →₀ F) :=
    ∑ n ∈ x.support.filter (fun n => ¬ Even n), DirectSum.of (AltComponent F (ℕ →₀ F)) n (x n)
  have hsplit : x = xEven + xOdd := by
    have hsum : x = ∑ n ∈ x.support, DirectSum.of (AltComponent F (ℕ →₀ F)) n (x n) :=
      (DirectSum.sum_support_of x).symm
    rw [hsum, ← Finset.sum_filter_add_sum_filter_not x.support Even]
  have hcentral : ∀ (n : ℕ), Even n → ∀ (a : AltComponent F (ℕ →₀ F) n) (y : AltAlg F (ℕ →₀ F)),
      Commute (DirectSum.of (AltComponent F (ℕ →₀ F)) n a) y := by
    intro n hn a y
    induction y using DirectSum.induction_on with
    | zero =>
      exact Commute.zero_right _
    | of m b =>
      unfold Commute SemiconjBy
      rw [altMul_graded_comm F a b, (hn.mul_right m).neg_one_pow, one_zsmul]
    | add y₁ y₂ h₁ h₂ =>
      exact h₁.add_right h₂
  have hcomm_eo : Commute xEven xOdd :=
    Commute.sum_left _ _ _ (fun n hn => hcentral n (Finset.mem_filter.mp hn).2 (x n) xOdd)
  have hnil_even : IsNilpotent xEven := by
    have hgen : ∀ (I : Finset ℕ), (∀ n ∈ I, Even n ∧ 0 < n) →
        IsNilpotent (∑ n ∈ I, DirectSum.of (AltComponent F (ℕ →₀ F)) n (x n)) := by
      intro I
      induction I using Finset.induction_on with
      | empty => intro _; simp [IsNilpotent.zero]
      | insert a I ha ih =>
        intro hI
        rw [Finset.sum_insert ha]
        have ha' := hI a (Finset.mem_insert_self a I)
        have hnil_a : IsNilpotent (DirectSum.of (AltComponent F (ℕ →₀ F)) a (x a)) :=
          ⟨p, alt_even_pow_p_eq_zero F ha'.1 ha'.2 (x a)⟩
        have hnil_I : IsNilpotent (∑ n ∈ I, DirectSum.of (AltComponent F (ℕ →₀ F)) n (x n)) :=
          ih (fun n hn => hI n (Finset.mem_insert_of_mem hn))
        exact (hcentral a ha'.1 (x a) _).isNilpotent_add hnil_a hnil_I
    exact hgen (x.support.filter Even) (fun n hn => by
      have h1 := Finset.mem_filter.mp hn
      refine ⟨h1.2, Nat.pos_of_ne_zero ?_⟩
      intro h0; subst h0
      exact (DFinsupp.mem_support_iff.mp h1.1) hx0)
  have hnil_odd : IsNilpotent xOdd := by
    refine ⟨2, ?_⟩
    rw [sq]
    let I := x.support.filter (fun n => ¬ Even n)
    change (∑ n ∈ I, DirectSum.of (AltComponent F (ℕ →₀ F)) n (x n)) *
        (∑ m ∈ I, DirectSum.of (AltComponent F (ℕ →₀ F)) m (x m)) = 0
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun nm _ => (nm.2, nm.1)) ?_ ?_ ?_ ?_
    · rintro ⟨n, m⟩ hnm
      have hn : Odd n := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp (Finset.mem_product.mp hnm).1).2
      have hm : Odd m := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp (Finset.mem_product.mp hnm).2).2
      rw [altMul_graded_comm F (x n) (x m), (hn.mul hm).neg_one_pow, neg_one_zsmul, neg_add_cancel]
    · rintro ⟨n, m⟩ hnm hne hfix
      apply hne
      have heq : m = n := (Prod.mk.inj hfix).1
      subst heq
      have hn : Odd m := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp (Finset.mem_product.mp hnm).1).2
      simpa [sq] using alt_odd_sq_eq_zero F hn (x m)
    · rintro ⟨n, m⟩ hnm
      simp only [Finset.mem_product] at hnm ⊢
      exact ⟨hnm.2, hnm.1⟩
    · rintro ⟨n, m⟩ _; rfl
  rw [hsplit]
  exact hcomm_eo.isNilpotent_add hnil_even hnil_odd

end OMA.P_mo_490678

theorem OMA.solution : type_of% @OMA.S_mo_490678.main := by
  intro k _ _
  let F := OMA.S_mo_490678.FunctionFieldInf k
  let eFinsupp : OMA.S_mo_490678.HH k F ≃ₐ[F] OMA.S_mo_490678.AltAlg F (ℕ →₀ F) :=
    OMA.P_mo_490678.hhEquivAltFinsupp k
  let eKaehler : OMA.S_mo_490678.AltAlg F (ℕ →₀ F) ≃ₐ[F]
      OMA.S_mo_490678.AltAlg F (KaehlerDifferential k F) :=
    OMA.P_mo_490678.altAlgEquivOfLinearEquiv (OMA.P_mo_490678.kaehlerEquivFinsupp k).symm
  let e : OMA.S_mo_490678.HH k F ≃ₐ[F] OMA.S_mo_490678.AltAlg F (KaehlerDifferential k F) :=
    eFinsupp.trans eKaehler
  refine ⟨⟨e, fun n x => ?_⟩, ?_⟩
  · refine ⟨OMA.P_mo_490678.altCompEquiv (OMA.P_mo_490678.kaehlerEquivFinsupp k).symm n
        (OMA.P_mo_490678.degEquivFinsupp k n x), ?_⟩
    dsimp only [e, eFinsupp, eKaehler, F]
    rw [AlgEquiv.trans_apply, OMA.P_mo_490678.hhEquivAltFinsupp_of,
      OMA.P_mo_490678.altAlgEquivOfLinearEquiv_of]
  · constructor
    · rintro ⟨x, hx0, hnotnil⟩
      by_contra hnotcz
      obtain ⟨p, hp⟩ := CharP.exists k
      have hp0 : p ≠ 0 := by
        intro h0
        haveI : CharP k 0 := h0 ▸ hp
        exact hnotcz (CharP.charP_to_charZero k)
      haveI : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp0⟩
      haveI : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
      have hy0 : (eFinsupp x) 0 = 0 := by
        rw [OMA.P_mo_490678.hhEquivAltFinsupp_apply_zero, hx0, map_zero]
      have hnil_y : IsNilpotent (eFinsupp x) :=
        OMA.P_mo_490678.all_pos_nilpotent_of_charP F (eFinsupp x) hy0
      obtain ⟨m, hm⟩ := hnil_y
      apply hnotnil
      refine ⟨m, ?_⟩
      apply eFinsupp.injective
      rw [map_pow, map_zero, hm]
    · intro hcz
      haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
      obtain ⟨y, hy0, hnotnil⟩ := OMA.P_mo_490678.exists_nonnilpotent_of_charZero F
      refine ⟨eFinsupp.symm y, ?_, ?_⟩
      · have h0 := OMA.P_mo_490678.hhEquivAltFinsupp_apply_zero k (eFinsupp.symm y)
        rw [AlgEquiv.apply_symm_apply, hy0] at h0
        exact (OMA.P_mo_490678.degEquivFinsupp k 0).injective (h0.symm.trans (map_zero _).symm)
      · rintro ⟨m, hm⟩
        apply hnotnil
        refine ⟨m, ?_⟩
        have := congrArg eFinsupp hm
        simpa [map_pow] using this
