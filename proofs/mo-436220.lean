import OMAStatements.S_mo_436220

/-!
# Proof of MO 436220: Vanishing of the induced map on relative Lie algebra cohomology

We prove that for every n >= 2 and every subgroup K with SO(2n) R_{>0} <= K <= O(2n) R_{>0},
the target relative Lie algebra cohomology H^q(gl(2n, R), K; Ind_B^G(chi_n)) vanishes for
every degree q >= 1 (in particular for q = n^2). Consequently, the map induced on cohomology
by the inclusion Ind_{P_{(2,...,2)}}^G(D_1 ⊗ ... ⊗ D_{2n-1}) -> Ind_B^G(chi_n) is zero.

Outline:
1. Pure algebraic Cartan magic formula and Lie-derivative commutation for ceDiffGen, together
   with a list-based spectral inversion lemma.
2. Borel exponents, character multiplicativity, and evaluation of the Lie derivative at 1
   along the upper-triangular Borel Lie algebra b.
3. Smooth reverse Gram-Schmidt / Iwasawa decomposition g = B(g) Q(g) on GL(2n, R).
4. Shapiro cochain map Phi and explicit smooth right-inverse Psi identifying relative
   (g, K)-cochains of Ind_B^G(chi_n) with (b, K ∩ B)-cochains of C_{chi_n delta_B^{1/2}}.
5. Weight decomposition under H_0 = E_{0,0} - E_{2,2} and parity vanishing under
   m_0 = diag(-1, 1, -1, 1, ..., 1) in SO(2n) R_{>0} ∩ B, yielding H^{m+1}(b, K_B; C) = 0.
-/

namespace MO436220Proof

open Matrix OMA.S_mo_436220

/-! ## Section 1: Spectral inversion and Cartan identities for ceDiffGen -/

/-- Apply the linear polynomial prod_{c in l} (L - c * id) to x. -/
def applyLinPoly {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) : List ℂ → M → M
  | [], x => x
  | c :: cs, x => applyLinPoly L cs (L x - c • x)

lemma applyLinPoly_zero {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) :
    ∀ l : List ℂ, applyLinPoly L l 0 = 0
  | [] => rfl
  | c :: cs => by
    simp only [applyLinPoly, map_zero, smul_zero, sub_self]
    exact applyLinPoly_zero L cs

lemma applyLinPoly_add {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) :
    ∀ (l : List ℂ) (x y : M),
      applyLinPoly L l (x + y) = applyLinPoly L l x + applyLinPoly L l y
  | [], _, _ => rfl
  | c :: cs, x, y => by
    simp only [applyLinPoly, map_add, smul_add]
    have h : L x + L y - (c • x + c • y) = (L x - c • x) + (L y - c • y) := by abel
    rw [h]
    exact applyLinPoly_add L cs (L x - c • x) (L y - c • y)

lemma applyLinPoly_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) :
    ∀ (l : List ℂ) (a : ℂ) (x : M),
      applyLinPoly L l (a • x) = a • applyLinPoly L l x
  | [], _, _ => rfl
  | c :: cs, a, x => by
    simp only [applyLinPoly, map_smul, smul_comm c a x, ← smul_sub]
    exact applyLinPoly_smul L cs a (L x - c • x)

lemma applyLinPoly_sum {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*}
    (L : M →ₗ[ℂ] M) (l : List ℂ) (s : Finset ι) (f : ι → M) :
    applyLinPoly L l (∑ i ∈ s, f i) = ∑ i ∈ s, applyLinPoly L l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [applyLinPoly_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, applyLinPoly_add, ih, Finset.sum_insert ha]

lemma applyLinPoly_map {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (L₁ : M →ₗ[ℂ] M) (L₂ : N →ₗ[ℂ] N) (φ : M →ₗ[ℂ] N) (hφ : ∀ x, φ (L₁ x) = L₂ (φ x)) :
    ∀ (l : List ℂ) (x : M), φ (applyLinPoly L₁ l x) = applyLinPoly L₂ l (φ x)
  | [], _ => rfl
  | c :: cs, x => by
    simp only [applyLinPoly]
    rw [applyLinPoly_map L₁ L₂ φ hφ cs, map_sub, hφ, map_smul]

lemma applyLinPoly_eig_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : M →ₗ[ℂ] M) (c : ℂ) :
    ∀ (l : List ℂ), c ∈ l → ∀ x : M, L x = c • x → applyLinPoly L l x = 0
  | [], hc, _, _ => nomatch hc
  | a :: as, hc, x, hx => by
    simp only [applyLinPoly, hx]
    rcases List.mem_cons.mp hc with rfl | hmem
    · rw [sub_self, applyLinPoly_zero]
    · have hsub : c • x - a • x = (c - a) • x := (sub_smul c a x).symm
      rw [hsub, applyLinPoly_smul, applyLinPoly_eig_eq_zero L c as hmem x hx, smul_zero]

lemma exists_preimage_of_applyLinPoly_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : M →ₗ[ℂ] M) :
    ∀ (l : List ℂ), (∀ c ∈ l, c ≠ 0) → ∀ x : M, applyLinPoly L l x = 0 → ∃ u : M, L u = x
  | [], _, x, hx => ⟨0, by simp [applyLinPoly] at hx; simp [hx]⟩
  | c :: cs, hl, x, hx => by
    have hc : c ≠ 0 := hl c (List.mem_cons_self ..)
    have hcs : ∀ a ∈ cs, a ≠ 0 := fun a ha => hl a (List.mem_cons_of_mem c ha)
    obtain ⟨v, hv⟩ := exists_preimage_of_applyLinPoly_eq_zero L cs hcs (L x - c • x) hx
    refine ⟨c⁻¹ • (x - v), ?_⟩
    rw [map_smul, map_sub, hv]
    simp [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc]

/-- Chevalley-Eilenberg Lie derivative theta_X on alternating cochains. -/
noncomputable def ceLieDer {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V)) (q : ℕ) (X : L) :
    (AlternatingMap ℝ L V (Fin q)) →ₗ[ℂ] (AlternatingMap ℝ L V (Fin q)) where
  toFun ω :=
    let decFin : DecidableEq (Fin q) := inferInstance
    { toFun := fun v =>
        act X (ω v) - ∑ j : Fin q, ω (Function.update v j (br X (v j)))
      map_update_add' := by
        intro d v i x y
        obtain rfl : d = decFin := Subsingleton.elim _ _
        have hsum :
            ∑ j : Fin q, ω (Function.update (Function.update v i (x + y)) j
              (br X (Function.update v i (x + y) j))) =
            (∑ j : Fin q, ω (Function.update (Function.update v i x) j
              (br X (Function.update v i x j)))) +
            (∑ j : Fin q, ω (Function.update (Function.update v i y) j
              (br X (Function.update v i y j)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Function.update_idem, map_add,
              ω.map_update_add]
          · have hv : Function.update v i (x + y) j = v j := Function.update_of_ne hji _ _
            have hvx : Function.update v i x j = v j := Function.update_of_ne hji _ _
            have hvy : Function.update v i y j = v j := Function.update_of_ne hji _ _
            have hcomm : ∀ z : L,
                Function.update (Function.update v i z) j (br X (v j)) =
                  Function.update (Function.update v j (br X (v j))) i z := fun z => by
              funext k
              by_cases hkj : k = j
              · subst hkj; simp [Function.update, hji]
              · by_cases hki : k = i
                · subst hki; simp [Function.update, Ne.symm hji]
                · simp [Function.update, hkj, hki]
            rw [hv, hvx, hvy, hcomm (x + y), hcomm x, hcomm y]
            exact ω.map_update_add _ i x y
        rw [ω.map_update_add, map_add, hsum]
        abel
      map_update_smul' := by
        intro d v i r x
        obtain rfl : d = decFin := Subsingleton.elim _ _
        have hsum :
            ∑ j : Fin q, ω (Function.update (Function.update v i (r • x)) j
              (br X (Function.update v i (r • x) j))) =
            r • ∑ j : Fin q, ω (Function.update (Function.update v i x) j
              (br X (Function.update v i x j))) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Function.update_idem, map_smul,
              ω.map_update_smul]
          · have hv : Function.update v i (r • x) j = v j := Function.update_of_ne hji _ _
            have hvx : Function.update v i x j = v j := Function.update_of_ne hji _ _
            have hcomm : ∀ z : L,
                Function.update (Function.update v i z) j (br X (v j)) =
                  Function.update (Function.update v j (br X (v j))) i z := fun z => by
              funext k
              by_cases hkj : k = j
              · subst hkj; simp [Function.update, hji]
              · by_cases hki : k = i
                · subst hki; simp [Function.update, Ne.symm hji]
                · simp [Function.update, hkj, hki]
            rw [hv, hvx, hcomm (r • x), hcomm x]
            exact ω.map_update_smul _ i r x
        have hact : act X (r • ω (Function.update v i x)) = r • act X (ω (Function.update v i x)) := by
          have hr : ∀ w : V, r • w = (r : ℂ) • w := fun w => rfl
          rw [hr, map_smul, ← hr]
        rw [ω.map_update_smul, hact, hsum, smul_sub]
      map_eq_zero_of_eq' := fun v {i j} hv hij => by
        have h1 : ω v = 0 := ω.map_eq_zero_of_eq v hv hij
        have hsum : ∑ k : Fin q, ω (Function.update v k (br X (v k))) = 0 := by
          rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hij]
            have hswap : Function.update v j (br X (v j)) =
                (Function.update v i (br X (v i))) ∘ Equiv.swap i j := by
              ext k
              by_cases hki : k = i
              · subst hki
                simp [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
                  Equiv.swap_apply_left, hv]
              · by_cases hkj : k = j
                · subst hkj
                  simp [Function.update_self, Equiv.swap_apply_right, hv]
                · simp [Function.update_of_ne hki, Function.update_of_ne hkj,
                    Equiv.swap_apply_of_ne_of_ne hki hkj]
            rw [hswap, ω.map_swap _ hij, add_neg_cancel]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            refine ω.map_eq_zero_of_eq _ ?_ hij
            rw [Function.update_of_ne (Ne.symm hk.1), Function.update_of_ne (Ne.symm hk.2), hv]
        rw [h1, map_zero, hsum, sub_zero] }
  map_add' ω₁ ω₂ := by
    ext v
    change act X (ω₁ v + ω₂ v) - ∑ j, (ω₁ (Function.update v j (br X (v j))) +
        ω₂ (Function.update v j (br X (v j)))) =
      (act X (ω₁ v) - ∑ j, ω₁ (Function.update v j (br X (v j)))) +
      (act X (ω₂ v) - ∑ j, ω₂ (Function.update v j (br X (v j))))
    rw [map_add, Finset.sum_add_distrib]
    abel
  map_smul' c ω := by
    ext v
    change act X (c • ω v) - ∑ j, c • ω (Function.update v j (br X (v j))) =
      c • (act X (ω v) - ∑ j, ω (Function.update v j (br X (v j))))
    rw [map_smul, ← Finset.smul_sum, smul_sub]

/-- Cartan magic formula in degree 0: iota_X (d omega) = theta_X omega. -/
lemma ceContr_ceDiffGen_zero {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (hbr : ∀ x, br x x = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V)) (X : L) (ω : AlternatingMap ℝ L V (Fin 0)) :
    (ceDiffGen br hbr act 0 ω).curryLeft X = ceLieDer br act 0 X ω := by
  ext u
  have hu : u = Fin.elim0 := Subsingleton.elim _ _
  subst hu
  change act (Fin.cons (α := fun _ => L) X Fin.elim0 0) (ω Fin.elim0) =
    act X (ω Fin.elim0) - ∑ j : Fin 0, ω (Function.update Fin.elim0 j (br X (Fin.elim0 j)))
  simp

/-- Cartan magic formula in positive degree: iota_X (d omega) + d (iota_X omega) = theta_X omega. -/
lemma ceContr_ceDiffGen_add {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (hbr : ∀ x, br x x = 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V)) (m : ℕ) (X : L) (ω : AlternatingMap ℝ L V (Fin (m + 1))) :
    (ceDiffGen br hbr act (m + 1) ω).curryLeft X + ceDiffGen br hbr act m (ω.curryLeft X) =
      ceLieDer br act (m + 1) X ω := by
  ext u
  have hcons0 : Fin.cons (α := fun _ => L) X u 0 = X := rfl
  have hconss : Fin.cons (α := fun _ => L) X u ∘ Fin.succ = u := by ext j; rfl
  change ((act (Fin.cons (α := fun _ => L) X u 0) (ω (Fin.cons (α := fun _ => L) X u ∘ Fin.succ)) -
      ∑ j : Fin (m + 1), ω (Function.update (Fin.cons (α := fun _ => L) X u ∘ Fin.succ) j
        (br (Fin.cons (α := fun _ => L) X u 0) ((Fin.cons (α := fun _ => L) X u ∘ Fin.succ) j)))) -
      ceDiffGen br hbr act m (ω.curryLeft (Fin.cons (α := fun _ => L) X u 0))
        (Fin.cons (α := fun _ => L) X u ∘ Fin.succ)) +
      ceDiffGen br hbr act m (ω.curryLeft X) u =
    act X (ω u) - ∑ j : Fin (m + 1), ω (Function.update u j (br X (u j)))
  rw [hcons0, hconss, sub_add_cancel]

/-- Commutator [theta_X, iota_Y] = -iota_{[X, Y]}, i.e. iota_Y (theta_X omega) = theta_X (iota_Y omega) - iota_{[X,Y]} omega. -/
lemma ceLieDer_curryLeft {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V)) (q : ℕ) (X Y : L)
    (ω : AlternatingMap ℝ L V (Fin (q + 1))) :
    (ceLieDer br act (q + 1) X ω).curryLeft Y =
      ceLieDer br act q X (ω.curryLeft Y) - ω.curryLeft (br X Y) := by
  ext u
  change act X (ω (Fin.cons (α := fun _ => L) Y u)) -
      ∑ j : Fin (q + 1), ω (Function.update (Fin.cons (α := fun _ => L) Y u) j
        (br X (Fin.cons (α := fun _ => L) Y u j))) =
    (act X (ω (Fin.cons (α := fun _ => L) Y u)) -
      ∑ k : Fin q, ω (Fin.cons (α := fun _ => L) Y (Function.update u k (br X (u k))))) -
    ω (Fin.cons (α := fun _ => L) (br X Y) u)
  rw [Fin.sum_univ_succ]
  have h0 : Function.update (Fin.cons (α := fun _ => L) Y u) 0
      (br X (Fin.cons (α := fun _ => L) Y u 0)) = Fin.cons (α := fun _ => L) (br X Y) u := by
    ext i
    cases i using Fin.cases with
    | zero => simp [Function.update]
    | succ k => simp [Function.update]
  have hs : ∀ k : Fin q,
      Function.update (Fin.cons (α := fun _ => L) Y u) k.succ
        (br X (Fin.cons (α := fun _ => L) Y u k.succ)) =
        Fin.cons (α := fun _ => L) Y (Function.update u k (br X (u k))) := by
    intro k; ext i
    cases i using Fin.cases with
    | zero => simp [Function.update, (Fin.succ_ne_zero k).symm]
    | succ r =>
      by_cases hrk : r = k
      · subst hrk; simp [Function.update]
      · simp [Function.update, hrk]
  simp only [h0, hs]
  abel

/-- Lie algebra homomorphism property [theta_X, theta_Y] = theta_{[X, Y]}. -/
lemma ceLieDer_comm {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L)
    (hjac : ∀ x y z : L, br x (br y z) = br (br x y) z + br y (br x z))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V))
    (hact_br : ∀ (x y : L) (v : V), act (br x y) v = act x (act y v) - act y (act x v))
    (q : ℕ) (X Y : L) (ω : AlternatingMap ℝ L V (Fin q)) :
    ceLieDer br act q X (ceLieDer br act q Y ω) - ceLieDer br act q Y (ceLieDer br act q X ω) =
      ceLieDer br act q (br X Y) ω := by
  ext u
  change (act X (act Y (ω u) - ∑ k : Fin q, ω (Function.update u k (br Y (u k)))) -
      ∑ j : Fin q, (act Y (ω (Function.update u j (br X (u j)))) -
        ∑ k : Fin q, ω (Function.update (Function.update u j (br X (u j))) k
          (br Y (Function.update u j (br X (u j)) k))))) -
    (act Y (act X (ω u) - ∑ k : Fin q, ω (Function.update u k (br X (u k)))) -
      ∑ j : Fin q, (act X (ω (Function.update u j (br Y (u j)))) -
        ∑ k : Fin q, ω (Function.update (Function.update u j (br Y (u j))) k
          (br X (Function.update u j (br Y (u j)) k))))) =
    act (br X Y) (ω u) - ∑ j : Fin q, ω (Function.update u j (br (br X Y) (u j)))
  rw [map_sub, map_sub, map_sum, map_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hact_br]
  have hsplit : ∀ (A B : L),
      ∑ j : Fin q, ∑ k : Fin q,
        ω (Function.update (Function.update u j (br A (u j))) k
          (br B (Function.update u j (br A (u j)) k))) =
      (∑ j : Fin q, ω (Function.update u j (br B (br A (u j))))) +
      (∑ j : Fin q, ∑ k ∈ Finset.univ.erase j,
        ω (Function.update (Function.update u j (br A (u j))) k (br B (u k)))) := by
    intro A B
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    · simp only [Function.update_self, Function.update_idem]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [hsplit X Y, hsplit Y X]
  have hoff :
      ∑ j : Fin q, ∑ k ∈ Finset.univ.erase j,
        ω (Function.update (Function.update u j (br X (u j))) k (br Y (u k))) =
      ∑ j : Fin q, ∑ k ∈ Finset.univ.erase j,
        ω (Function.update (Function.update u j (br Y (u j))) k (br X (u k))) := by
    have hrewrite : ∀ (A B : L),
        ∑ j : Fin q, ∑ k ∈ Finset.univ.erase j,
          ω (Function.update (Function.update u j (br A (u j))) k (br B (u k))) =
        ∑ j : Fin q, ∑ k : Fin q,
          if k = j then 0 else ω (Function.update (Function.update u j (br A (u j))) k (br B (u k))) := by
      intro A B
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [if_neg (Finset.mem_erase.mp hk).1]
    rw [hrewrite X Y, hrewrite Y X, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [if_neg hjk, if_neg (Ne.symm hjk)]
      rw [Function.update_comm hjk]
  rw [hoff]
  have hdiag :
      (∑ j : Fin q, ω (Function.update u j (br Y (br X (u j))))) -
      (∑ j : Fin q, ω (Function.update u j (br X (br Y (u j))))) =
      -(∑ j : Fin q, ω (Function.update u j (br (br X Y) (u j)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : br Y (br X (u j)) = br X (br Y (u j)) - br (br X Y) (u j) :=
      eq_sub_of_add_eq' (hjac X Y (u j)).symm
    rw [hj, ω.map_update_sub]
    abel
  have hlin :
      (act X (act Y (ω u)) - ∑ k : Fin q, act X (ω (Function.update u k (br Y (u k)))) -
        (∑ j : Fin q, act Y (ω (Function.update u j (br X (u j)))) -
          (∑ j : Fin q, ω (Function.update u j (br Y (br X (u j)))) +
            ∑ j : Fin q, ∑ k ∈ Finset.univ.erase j,
              ω (Function.update (Function.update u j (br Y (u j))) k (br X (u k)))))) -
      (act Y (act X (ω u)) - ∑ k : Fin q, act Y (ω (Function.update u k (br X (u k)))) -
        (∑ j : Fin q, act X (ω (Function.update u j (br Y (u j)))) -
          (∑ j : Fin q, ω (Function.update u j (br X (br Y (u j)))) +
            ∑ j : Fin q, ∑ k ∈ Finset.univ.erase j,
              ω (Function.update (Function.update u j (br Y (u j))) k (br X (u k)))))) =
      (act X (act Y (ω u)) - act Y (act X (ω u))) +
        ((∑ j : Fin q, ω (Function.update u j (br Y (br X (u j))))) -
          (∑ j : Fin q, ω (Function.update u j (br X (br Y (u j)))))) := by
    abel
  rw [hlin, hdiag]
  abel

/-- Lie derivative commutes with the Chevalley-Eilenberg differential: d (theta_X omega) = theta_X (d omega). -/
lemma ceDiffGen_ceLieDer {L : Type*} [AddCommGroup L] [Module ℝ L]
    (br : L →ₗ[ℝ] L →ₗ[ℝ] L) (hbr : ∀ x, br x x = 0)
    (hjac : ∀ x y z : L, br x (br y z) = br (br x y) z + br y (br x z))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (act : L →ₗ[ℝ] (V →ₗ[ℂ] V))
    (hact_br : ∀ (x y : L) (v : V), act (br x y) v = act x (act y v) - act y (act x v)) :
    ∀ (q : ℕ) (X : L) (ω : AlternatingMap ℝ L V (Fin q)),
      ceDiffGen br hbr act q (ceLieDer br act q X ω) =
        ceLieDer br act (q + 1) X (ceDiffGen br hbr act q ω)
  | 0, X, ω => by
    ext v
    have hv : v = Fin.cons (α := fun _ => L) (v 0) Fin.elim0 := by
      ext i; fin_cases i; rfl
    rw [hv]
    change act (v 0) (act X (ω Fin.elim0) - ∑ j : Fin 0, _) =
      act X (act (v 0) (ω Fin.elim0)) -
        ∑ j : Fin 1, act (Function.update (Fin.cons (α := fun _ => L) (v 0) Fin.elim0) j
          (br X (Fin.cons (α := fun _ => L) (v 0) Fin.elim0 j)) 0) (ω Fin.elim0)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_one,
      Fin.cons_zero, Function.update_self]
    have := hact_br X (v 0) (ω Fin.elim0)
    rw [this]; abel
  | m + 1, X, ω => by
    ext v
    have hv : v = Fin.cons (v 0) (v ∘ Fin.succ) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ k => rfl
    let Y := v 0
    let u := v ∘ Fin.succ
    have hgoal :
        (ceDiffGen br hbr act (m + 1) (ceLieDer br act (m + 1) X ω)).curryLeft Y =
          (ceLieDer br act (m + 2) X (ceDiffGen br hbr act (m + 1) ω)).curryLeft Y := by
      have hL1 := ceContr_ceDiffGen_add br hbr act m Y (ceLieDer br act (m + 1) X ω)
      have hL : (ceDiffGen br hbr act (m + 1) (ceLieDer br act (m + 1) X ω)).curryLeft Y =
          ceLieDer br act (m + 1) Y (ceLieDer br act (m + 1) X ω) -
            ceDiffGen br hbr act m ((ceLieDer br act (m + 1) X ω).curryLeft Y) :=
        eq_sub_of_add_eq hL1
      have hR1 := ceLieDer_curryLeft br act (m + 1) X Y (ceDiffGen br hbr act (m + 1) ω)
      have hC1 : (ceDiffGen br hbr act (m + 1) ω).curryLeft Y =
          ceLieDer br act (m + 1) Y ω - ceDiffGen br hbr act m (ω.curryLeft Y) :=
        eq_sub_of_add_eq (ceContr_ceDiffGen_add br hbr act m Y ω)
      have hC2 : (ceDiffGen br hbr act (m + 1) ω).curryLeft (br X Y) =
          ceLieDer br act (m + 1) (br X Y) ω - ceDiffGen br hbr act m (ω.curryLeft (br X Y)) :=
        eq_sub_of_add_eq (ceContr_ceDiffGen_add br hbr act m (br X Y) ω)
      have hIH := ceDiffGen_ceLieDer br hbr hjac act hact_br m X (ω.curryLeft Y)
      have hcomm := ceLieDer_comm br hjac act hact_br (m + 1) X Y ω
      rw [hL, ceLieDer_curryLeft, map_sub, hIH, hR1, hC1, hC2, map_sub]
      rw [← hcomm]
      abel
    rw [hv]
    exact congrArg (fun f => f u) hgoal

/-! ## Section 2: Borel exponents, character multiplicativity, and Lie derivative at 1 -/

/-- Pairing equivalence Fin n x Fin 2 ≃ Fin (2 * n) sending (k, b) to 2*k + b. -/
def fin2Equiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  left_inv p := by
    ext <;> dsimp only <;> omega
  right_inv j := by
    ext; dsimp only; omega

/-- Combined exponent of |b_{j,j}| in delta_B^{1/2}(b) * chi_n(b). -/
def borelExp (n : ℕ) (j : Fin (2 * n)) : ℝ :=
  if j.val % 2 = 0 then (n : ℝ) - ((j.val / 2 : ℕ) : ℝ)
  else (n : ℝ) - 3 * ((j.val / 2 : ℕ) : ℝ) - 2

lemma sum_borelExp (n : ℕ) : ∑ j : Fin (2 * n), borelExp n j = 0 := by
  rw [← (fin2Equiv n).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin n,
      ∑ b : Fin 2, borelExp n (fin2Equiv n (k, b)) = 2 * (n : ℝ) - 4 * (k.val : ℝ) - 2 := by
    intro k
    rw [Fin.sum_univ_two]
    have h0 : (fin2Equiv n (k, 0)).val = 2 * k.val := by simp [fin2Equiv]
    have h1 : (fin2Equiv n (k, 1)).val = 2 * k.val + 1 := by simp [fin2Equiv]
    have hm0 : (2 * k.val) % 2 = 0 := by omega
    have hm1 : (2 * k.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * k.val) / 2 = k.val := by omega
    have hd1 : (2 * k.val + 1) / 2 = k.val := by omega
    simp only [borelExp, h0, h1, hm0, hm1, hd0, hd1, ite_true, ite_false]
    ring
  simp_rw [hterm]
  have hsum : ∀ m : ℕ, ∑ k : Fin m, (2 * (m : ℝ) - 4 * (k.val : ℝ) - 2) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hsplit : ∑ k : Fin m, (2 * ((m + 1 : ℕ) : ℝ) - 4 * (k.val : ℝ) - 2) =
          (∑ k : Fin m, (2 * (m : ℝ) - 4 * (k.val : ℝ) - 2)) + ∑ _k : Fin m, (2 : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [hsplit, ih, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
  exact hsum n

lemma upperTri_mul_diag {n : ℕ} {A B : glR n}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (j : Fin (2 * n)) :
    (A * B) j j = A j j * B j j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {j}) (Finset.subset_univ _)]
  · simp
  · intro l _ hl
    simp only [Finset.mem_singleton] at hl
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · rw [hA hlt, zero_mul]
    · rw [hB hgt, mul_zero]

lemma upperTri_diag_ne_zero {n : ℕ} {A : glR n}
    (hA : A.IsUpperTriangular) (hdet : A.det ≠ 0) (j : Fin (2 * n)) :
    A j j ≠ 0 := by
  rw [Matrix.det_of_isUpperTriangular hA] at hdet
  exact Finset.prod_ne_zero_iff.mp hdet j (Finset.mem_univ j)

lemma deltaBHalf_mul_principalChar_eq {n : ℕ} {b : glR n}
    (hdiag : ∀ j : Fin (2 * n), b j j ≠ 0) :
    deltaBHalf n b * principalChar n b = ∏ j : Fin (2 * n), |b j j| ^ (borelExp n j) := by
  unfold deltaBHalf principalChar
  rw [← (fin2Equiv n).prod_comp, ← (fin2Equiv n).prod_comp]
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  have he0 : fin2Equiv n (k, 0) = ⟨2 * k.val, by omega⟩ := by ext; simp [fin2Equiv]
  have he1 : fin2Equiv n (k, 1) = ⟨2 * k.val + 1, by omega⟩ := by ext; simp [fin2Equiv]
  rw [he0, he1]
  set j0 : Fin (2 * n) := ⟨2 * k.val, by omega⟩
  set j1 : Fin (2 * n) := ⟨2 * k.val + 1, by omega⟩
  have hpos0 : 0 < |b j0 j0| := abs_pos.mpr (hdiag j0)
  have hpos1 : 0 < |b j1 j1| := abs_pos.mpr (hdiag j1)
  have hre : (|b j0 j0| ^ ((2 * (n : ℝ) - 1 - 2 * (j0.val : ℝ)) / 2) *
      |b j1 j1| ^ ((2 * (n : ℝ) - 1 - 2 * (j1.val : ℝ)) / 2)) *
      (|b j0 j0| ^ ((2 * (k.val : ℝ) + 1) / 2) *
      |b j1 j1| ^ (-((2 * (k.val : ℝ) + 1) / 2))) =
    (|b j0 j0| ^ ((2 * (n : ℝ) - 1 - 2 * (j0.val : ℝ)) / 2) *
      |b j0 j0| ^ ((2 * (k.val : ℝ) + 1) / 2)) *
    (|b j1 j1| ^ ((2 * (n : ℝ) - 1 - 2 * (j1.val : ℝ)) / 2) *
      |b j1 j1| ^ (-((2 * (k.val : ℝ) + 1) / 2))) := by ring
  rw [hre, ← Real.rpow_add hpos0, ← Real.rpow_add hpos1]
  congr 1
  · congr 1
    have hj0v : (j0.val : ℝ) = 2 * (k.val : ℝ) := by simp [j0]
    have hm0 : j0.val % 2 = 0 := by dsimp [j0]; omega
    have hd0 : j0.val / 2 = k.val := by dsimp [j0]; omega
    simp only [borelExp, hm0, hd0, ite_true, hj0v]; ring
  · congr 1
    have hj1v : (j1.val : ℝ) = 2 * (k.val : ℝ) + 1 := by simp [j1]
    have hm1 : j1.val % 2 ≠ 0 := by dsimp [j1]; omega
    have hd1 : j1.val / 2 = k.val := by dsimp [j1]; omega
    simp only [borelExp, hm1, hd1, ite_false, hj1v]; ring

lemma borelChar_mul {n : ℕ} (b₁ b₂ : borelSubgroup n) :
    deltaBHalf n (b₁.val.val * b₂.val.val) * principalChar n (b₁.val.val * b₂.val.val) =
      (deltaBHalf n b₁.val.val * principalChar n b₁.val.val) *
      (deltaBHalf n b₂.val.val * principalChar n b₂.val.val) := by
  have hd1 : ∀ j, b₁.val.val j j ≠ 0 :=
    upperTri_diag_ne_zero b₁.property (Matrix.GeneralLinearGroup.det b₁.val).ne_zero
  have hd2 : ∀ j, b₂.val.val j j ≠ 0 :=
    upperTri_diag_ne_zero b₂.property (Matrix.GeneralLinearGroup.det b₂.val).ne_zero
  have hd12 : ∀ j, (b₁.val.val * b₂.val.val) j j ≠ 0 := fun j => by
    rw [upperTri_mul_diag b₁.property b₂.property]; exact mul_ne_zero (hd1 j) (hd2 j)
  rw [deltaBHalf_mul_principalChar_eq hd12, deltaBHalf_mul_principalChar_eq hd1,
    deltaBHalf_mul_principalChar_eq hd2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [upperTri_mul_diag b₁.property b₂.property, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- Upper-triangular Borel Lie subalgebra b of gl(2n, R). -/
def borelLie (n : ℕ) : Submodule ℝ (glR n) where
  carrier := { X | X.IsUpperTriangular }
  zero_mem' := fun _ _ _ => rfl
  add_mem' {X Y} hX hY := fun i j hij => by
    change X i j + Y i j = 0; rw [hX hij, hY hij, add_zero]
  smul_mem' r {X} hX := fun i j hij => by
    change r * X i j = 0; rw [hX hij, mul_zero]

/-- Lie bracket restricted to the Borel Lie subalgebra b. -/
def borelBracket (n : ℕ) : borelLie n →ₗ[ℝ] borelLie n →ₗ[ℝ] borelLie n where
  toFun X :=
    { toFun := fun Y => ⟨lieBracketLM n X.val Y.val, by
        have h1 : (X.val * Y.val).IsUpperTriangular := Matrix.BlockTriangular.mul X.property Y.property
        have h2 : (Y.val * X.val).IsUpperTriangular := Matrix.BlockTriangular.mul Y.property X.property
        intro i j hij
        change (X.val * Y.val) i j - (Y.val * X.val) i j = 0
        rw [h1 hij, h2 hij, sub_self]⟩
      map_add' := fun Y₁ Y₂ => Subtype.ext ((lieBracketLM n X.val).map_add Y₁.val Y₂.val)
      map_smul' := fun r Y => Subtype.ext ((lieBracketLM n X.val).map_smul r Y.val) }
  map_add' X₁ X₂ := by
    ext Y i j
    exact congrFun (congrFun (congrArg (fun L => L Y.val) ((lieBracketLM n).map_add X₁.val X₂.val)) i) j
  map_smul' r X := by
    ext Y i j
    exact congrFun (congrFun (congrArg (fun L => L Y.val) ((lieBracketLM n).map_smul r X.val)) i) j

lemma borelBracket_self (n : ℕ) (X : borelLie n) : borelBracket n X X = 0 :=
  Subtype.ext (sub_self (X.val * X.val))

lemma borelBracket_jacobi (n : ℕ) (X Y Z : borelLie n) :
    borelBracket n X (borelBracket n Y Z) =
      borelBracket n (borelBracket n X Y) Z + borelBracket n Y (borelBracket n X Z) := by
  apply Subtype.ext
  change X.val * (Y.val * Z.val - Z.val * Y.val) - (Y.val * Z.val - Z.val * Y.val) * X.val =
    ((X.val * Y.val - Y.val * X.val) * Z.val - Z.val * (X.val * Y.val - Y.val * X.val)) +
    (Y.val * (X.val * Z.val - Z.val * X.val) - (X.val * Z.val - Z.val * X.val) * Y.val)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Infinitesimal weight of delta_B^{1/2} * chi_n on the Borel Lie algebra b. -/
noncomputable def borelWeight (n : ℕ) : borelLie n →ₗ[ℝ] ℂ where
  toFun X := ((∑ j : Fin (2 * n), borelExp n j * X.val j j : ℝ) : ℂ)
  map_add' X Y := by
    change ((∑ j : Fin (2 * n), borelExp n j * (X.val j j + Y.val j j) : ℝ) : ℂ) =
      ((∑ j : Fin (2 * n), borelExp n j * X.val j j : ℝ) : ℂ) +
      ((∑ j : Fin (2 * n), borelExp n j * Y.val j j : ℝ) : ℂ)
    rw [← Complex.ofReal_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  map_smul' r X := by
    change ((∑ j : Fin (2 * n), borelExp n j * (r * X.val j j) : ℝ) : ℂ) =
      (r : ℂ) * ((∑ j : Fin (2 * n), borelExp n j * X.val j j : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring

lemma borelWeight_bracket (n : ℕ) (X Y : borelLie n) :
    borelWeight n (borelBracket n X Y) = 0 := by
  change ((∑ j : Fin (2 * n), borelExp n j * ((X.val * Y.val) j j - (Y.val * X.val) j j) : ℝ) : ℂ) = 0
  have hzero : ∀ j : Fin (2 * n), (X.val * Y.val) j j - (Y.val * X.val) j j = 0 := fun j => by
    rw [upperTri_mul_diag X.property Y.property, upperTri_mul_diag Y.property X.property, mul_comm, sub_self]
  simp [hzero]

/-- One-dimensional b-module action on C given by borelWeight. -/
noncomputable def borelAct (n : ℕ) : borelLie n →ₗ[ℝ] (ℂ →ₗ[ℂ] ℂ) where
  toFun X := LinearMap.mulLeft ℂ (borelWeight n X)
  map_add' X Y := by ext; simp [map_add]
  map_smul' r X := by ext; simp [map_smul, Complex.real_smul]

lemma borelAct_bracket (n : ℕ) (X Y : borelLie n) (z : ℂ) :
    borelAct n (borelBracket n X Y) z =
      borelAct n X (borelAct n Y z) - borelAct n Y (borelAct n X z) := by
  change borelWeight n (borelBracket n X Y) * z =
    borelWeight n X * (borelWeight n Y * z) - borelWeight n Y * (borelWeight n X * z)
  rw [borelWeight_bracket]; ring

/-- Evaluating the right Lie derivative along X in b at the identity matrix 1. -/
lemma lieDeriv_at_one_of_borel {n : ℕ} (f : PrincipalSeries n) (X : borelLie n) :
    lieDeriv X.val f.val 1 = borelWeight n X * f.val 1 := by
  have hdet1 : (1 : glR n).det ≠ 0 := by simp
  have hopen : IsOpen { A : MatR n | (Matrix.of A).det ≠ 0 } := by
    have hdet : Continuous (fun A : MatR n => (Matrix.of A).det) := by
      have h : (fun A : MatR n => (Matrix.of A).det) =
          fun A => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i := by
        funext A; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul]; rfl
      rw [h]
      exact continuous_finsetSum _ fun σ _ =>
        continuous_const.mul (continuous_finsetProd _ fun i _ =>
          (continuous_apply i).comp (continuous_apply (σ i)))
    exact isOpen_ne.preimage hdet
  have hpos_ev : ∀ᶠ t in nhds (0 : ℝ), ∀ j : Fin (2 * n), 0 < (1 : ℝ) + t * X.val j j := by
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous (fun t : ℝ => (1 : ℝ) + t * X.val j j) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (isOpen_lt continuous_const hc).mem_nhds (by simp)
  have hcur_d : HasDerivAt (fun t : ℝ => Matrix.of.symm ((1 : glR n) + t • X.val))
      (Matrix.of.symm X.val) 0 := by
    rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro j
    have heq : (fun t : ℝ => Matrix.of.symm ((1 : glR n) + t • X.val) i j) =
        fun t => (1 : glR n) i j + t * X.val i j := by
      funext t; simp
    rw [heq]
    simpa using (hasDerivAt_const (0 : ℝ) ((1 : glR n) i j)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (X.val i j))
  have hU1 : { A : MatR n | (Matrix.of A).det ≠ 0 } ∈ nhds (Matrix.of.symm (1 : glR n)) :=
    hopen.mem_nhds hdet1
  have hfd := ((f.property.2.1.contDiffAt hU1).differentiableAt (by simp)).hasFDerivAt
  have hL : HasDerivAt (fun t : ℝ => f.val ((1 : glR n) + t • X.val)) (lieDeriv X.val f.val 1) 0 := by
    have hpt : Matrix.of.symm ((1 : glR n) + (0 : ℝ) • X.val) = Matrix.of.symm (1 : glR n) := by simp
    have hcomp := (hpt.symm ▸ hfd).comp_hasDerivAt (0 : ℝ) hcur_d
    simpa [Function.comp_def, lieDeriv, if_pos hdet1, Matrix.one_mul] using hcomp
  have hprod_d : HasDerivAt
      (fun t : ℝ => ∏ j : Fin (2 * n), ((1 : ℝ) + t * X.val j j) ^ (borelExp n j))
      (∑ j : Fin (2 * n), borelExp n j * X.val j j) 0 := by
    have h1 := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin (2 * n))))
      (f := fun j t => ((1 : ℝ) + t * X.val j j) ^ (borelExp n j))
      (f' := fun j => borelExp n j * X.val j j) (x := (0 : ℝ))
      fun j _ => by
        have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t * X.val j j) (X.val j j) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
            ((hasDerivAt_id (0 : ℝ)).mul_const (X.val j j))
        have hr := hd.rpow_const (p := borelExp n j) (Or.inl (by norm_num))
        simpa [mul_comm] using hr
    have hfun : (∏ j : Fin (2 * n), fun t : ℝ => ((1 : ℝ) + t * X.val j j) ^ (borelExp n j)) =
        fun t : ℝ => ∏ j : Fin (2 * n), ((1 : ℝ) + t * X.val j j) ^ (borelExp n j) := by
      funext t; simp [Finset.prod_apply]
    rw [hfun] at h1
    simpa using h1
  have hR : HasDerivAt
      (fun t : ℝ => (((∏ j : Fin (2 * n), ((1 : ℝ) + t * X.val j j) ^ (borelExp n j)) : ℝ) : ℂ) * f.val 1)
      (borelWeight n X * f.val 1) 0 := by
    simpa [borelWeight] using hprod_d.ofReal_comp.mul_const (f.val 1)
  have hev : (fun t : ℝ => f.val ((1 : glR n) + t • X.val)) =ᶠ[nhds (0 : ℝ)]
      fun t => (((∏ j : Fin (2 * n), ((1 : ℝ) + t * X.val j j) ^ (borelExp n j)) : ℝ) : ℂ) * f.val 1 := by
    filter_upwards [hpos_ev] with t ht
    have hut : ((1 : glR n) + t • X.val).IsUpperTriangular := by
      intro i j hij
      change (1 : glR n) i j + t * X.val i j = 0
      rw [Matrix.blockTriangular_one hij, X.property hij, mul_zero, add_zero]
    have hdiag : ∀ j : Fin (2 * n), ((1 : glR n) + t • X.val) j j = 1 + t * X.val j j := fun j => by
      simp
    have hdet : ((1 : glR n) + t • X.val).det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hut]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [hdiag j]; exact (ht j).ne'
    let bt : borelSubgroup n := ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero ((1 : glR n) + t • X.val) hdet, hut⟩
    have hbeq := f.property.2.2.1 bt 1 hdet1
    have hmul1 : bt.val.val * (1 : glR n) = (1 : glR n) + t • X.val := Matrix.mul_one _
    rw [hmul1] at hbeq
    have hbt_ne : ∀ j : Fin (2 * n), bt.val.val j j ≠ 0 := fun j => by
      change ((1 : glR n) + t • X.val) j j ≠ 0
      rw [hdiag j]; exact (ht j).ne'
    rw [hbeq, deltaBHalf_mul_principalChar_eq hbt_ne]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    change |((1 : glR n) + t • X.val) j j| ^ (borelExp n j) = _
    rw [hdiag j, abs_of_pos (ht j)]
  exact hL.unique (hR.congr_of_eventuallyEq hev)

/-! ## Section 3: Smooth reverse Gram-Schmidt and Iwasawa decomposition on GL(2n, R) -/

/-- Open set of invertible 2n x 2n real matrices in MatR n. -/
def detNeZero (n : ℕ) : Set (MatR n) := { A : MatR n | (Matrix.of A).det ≠ 0 }

lemma continuous_det_matR (n : ℕ) : Continuous (fun A : MatR n => (Matrix.of A).det) := by
  have h : (fun A : MatR n => (Matrix.of A).det) =
      fun A => ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i := by
    funext A; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [h]
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (continuous_apply i).comp (continuous_apply (σ i)))

lemma isOpen_detNeZero (n : ℕ) : IsOpen (detNeZero n) :=
  isOpen_ne.preimage (continuous_det_matR n)

/-- Standard Euclidean dot product on R^{2n}. -/
def rowDot {n : ℕ} (u v : Fin (2 * n) → ℝ) : ℝ :=
  ∑ j : Fin (2 * n), u j * v j

lemma rowDot_comm {n : ℕ} (u v : Fin (2 * n) → ℝ) : rowDot u v = rowDot v u := by
  unfold rowDot; refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma rowDot_add_left {n : ℕ} (u₁ u₂ v : Fin (2 * n) → ℝ) :
    rowDot (fun j => u₁ j + u₂ j) v = rowDot u₁ v + rowDot u₂ v := by
  unfold rowDot; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => add_mul _ _ _

lemma rowDot_sub_left {n : ℕ} (u₁ u₂ v : Fin (2 * n) → ℝ) :
    rowDot (fun j => u₁ j - u₂ j) v = rowDot u₁ v - rowDot u₂ v := by
  unfold rowDot; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => sub_mul _ _ _

lemma rowDot_smul_left {n : ℕ} (c : ℝ) (u v : Fin (2 * n) → ℝ) :
    rowDot (fun j => c * u j) v = c * rowDot u v := by
  unfold rowDot; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

lemma rowDot_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (2 * n) → ℝ)
    (v : Fin (2 * n) → ℝ) :
    rowDot (fun j => ∑ l ∈ s, f l j) v = ∑ l ∈ s, rowDot (f l) v := by
  unfold rowDot
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

lemma rowDot_self_pos_of_ne_zero {n : ℕ} {u : Fin (2 * n) → ℝ} (hu : u ≠ 0) :
    0 < rowDot u u := by
  have hex : ∃ j : Fin (2 * n), u j ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  rcases hex with ⟨j₀, hj₀⟩
  unfold rowDot
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
    ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩

/-- Structurally recursive table of reverse Gram-Schmidt unit rows q_0, ..., q_{k-1}. -/
noncomputable def gsTable (n : ℕ) (A : MatR n) : ℕ → (ℕ → Fin (2 * n) → ℝ)
  | 0 => fun _ _ => 0
  | k + 1 =>
    let prev := gsTable n A k
    if h : k < 2 * n then
      let idx : Fin (2 * n) := ⟨2 * n - 1 - k, by omega⟩
      let u : Fin (2 * n) → ℝ := fun j =>
        A idx j - ∑ l ∈ Finset.range k, rowDot (A idx) (prev l) * prev l j
      let r : ℝ := Real.sqrt (rowDot u u)
      fun m => if m = k then (fun j => r⁻¹ * u j) else prev m
    else prev

/-- The k-th reverse Gram-Schmidt orthonormal row vector (corresponding to row 2n - 1 - k). -/
noncomputable def gsQ (n : ℕ) (A : MatR n) (k : ℕ) : Fin (2 * n) → ℝ :=
  gsTable n A (k + 1) k

/-- The unnormalized orthogonalized vector u_k before scaling by r_k⁻¹. -/
noncomputable def gsU (n : ℕ) (A : MatR n) (k : ℕ) (hk : k < 2 * n) : Fin (2 * n) → ℝ :=
  let idx : Fin (2 * n) := ⟨2 * n - 1 - k, by omega⟩
  fun j => A idx j - ∑ l ∈ Finset.range k, rowDot (A idx) (gsQ n A l) * gsQ n A l j

/-- The positive diagonal norm r_k = sqrt(<u_k, u_k>). -/
noncomputable def gsR (n : ℕ) (A : MatR n) (k : ℕ) (hk : k < 2 * n) : ℝ :=
  Real.sqrt (rowDot (gsU n A k hk) (gsU n A k hk))

lemma gsTable_of_lt (n : ℕ) (A : MatR n) :
    ∀ {k m : ℕ}, m < k → gsTable n A k m = gsQ n A m := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    by_cases hmk : m = k
    · subst hmk; rfl
    · have hlt : m < k := by omega
      simp only [gsTable]
      split_ifs with hk
      · simp only [if_neg hmk]
        exact ih hlt
      · exact ih hlt

lemma gsQ_eq (n : ℕ) (A : MatR n) (k : ℕ) (hk : k < 2 * n) :
    gsQ n A k = fun j => (gsR n A k hk)⁻¹ * gsU n A k hk j := by
  have hprev : ∀ l ∈ Finset.range k, gsTable n A k l = gsQ n A l := fun l hl =>
    gsTable_of_lt n A (Finset.mem_range.mp hl)
  have hu : (fun j => A ⟨2 * n - 1 - k, by omega⟩ j -
      ∑ l ∈ Finset.range k, rowDot (A ⟨2 * n - 1 - k, by omega⟩) (gsTable n A k l) * gsTable n A k l j) =
      gsU n A k hk := by
    funext j; unfold gsU; congr 1
    refine Finset.sum_congr rfl fun l hl => by rw [hprev l hl]
  rw [gsQ]; unfold gsTable
  rw [dif_pos hk]
  funext j
  simp only [ite_true, hu, gsR]
  congr 1
  exact congrFun hu j

lemma row_linear_indep_of_det_ne_zero {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n)
    (c : Fin (2 * n) → ℝ) (hc : ∀ j : Fin (2 * n), ∑ i : Fin (2 * n), c i * A i j = 0) :
    c = 0 := by
  let g : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of A) hA
  have hv : Matrix.vecMul c g.val = 0 := by
    ext j; exact hc j
  have h1 : g.val * (g⁻¹).val = 1 := by exact_mod_cast Units.mul_inv g
  have hc0 : Matrix.vecMul (Matrix.vecMul c g.val) (g⁻¹).val = c := by
    rw [Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  rw [hv, Matrix.zero_vecMul] at hc0
  exact hc0.symm

lemma gsQ_props {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    ∀ k (hk : k < 2 * n),
      (∃ c : Fin (2 * n) → ℝ,
        (∀ i : Fin (2 * n), i.val < 2 * n - 1 - k → c i = 0) ∧
        gsQ n A k = fun j => ∑ i : Fin (2 * n), c i * A i j) ∧
      0 < rowDot (gsU n A k hk) (gsU n A k hk) ∧
      0 < gsR n A k hk ∧
      rowDot (gsQ n A k) (gsQ n A k) = 1 ∧
      (∀ l < k, rowDot (gsQ n A k) (gsQ n A l) = 0) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let idx : Fin (2 * n) := ⟨2 * n - 1 - k, by omega⟩
    have hcoeff : ∀ l ∈ Finset.range k,
        ∃ c : Fin (2 * n) → ℝ,
          (∀ i : Fin (2 * n), i.val < 2 * n - 1 - l → c i = 0) ∧
          gsQ n A l = fun j => ∑ i : Fin (2 * n), c i * A i j := fun l hl =>
      (ih l (Finset.mem_range.mp hl) (by have := Finset.mem_range.mp hl; omega)).1
    choose cl hcl_zero hcl_eq using fun l (hl : l < k) =>
      (ih l hl (by omega)).1
    let cU : Fin (2 * n) → ℝ := fun i =>
      (if i = idx then 1 else 0) -
        ∑ l : Fin k, rowDot (A idx) (gsQ n A l.val) * cl l.val l.isLt i
    have hcU_zero : ∀ i : Fin (2 * n), i.val < 2 * n - 1 - k → cU i = 0 := by
      intro i hi
      have hne : i ≠ idx := fun h => by
        have := congrArg Fin.val h; dsimp [idx] at this; omega
      have hsum0 : ∑ l : Fin k, rowDot (A idx) (gsQ n A l.val) * cl l.val l.isLt i = 0 :=
        Finset.sum_eq_zero fun l _ => by
          rw [hcl_zero l.val l.isLt i (by omega), mul_zero]
      simp [cU, if_neg hne, hsum0]
    have hcU_idx : cU idx = 1 := by
      have hsum0 : ∑ l : Fin k, rowDot (A idx) (gsQ n A l.val) * cl l.val l.isLt idx = 0 :=
        Finset.sum_eq_zero fun l _ => by
          rw [hcl_zero l.val l.isLt idx (by dsimp [idx]; omega), mul_zero]
      simp [cU, hsum0]
    have hu_eq : gsU n A k hk = fun j => ∑ i : Fin (2 * n), cU i * A i j := by
      funext j
      unfold gsU
      simp only [cU, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hcl_eq l.val l.isLt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hu_ne : gsU n A k hk ≠ 0 := by
      intro h0
      have hc0 := row_linear_indep_of_det_ne_zero hA cU (fun j => by
        have := congrFun h0 j; rwa [hu_eq] at this)
      have := congrFun hc0 idx
      rw [hcU_idx] at this
      exact one_ne_zero this
    have hu_pos : 0 < rowDot (gsU n A k hk) (gsU n A k hk) :=
      rowDot_self_pos_of_ne_zero hu_ne
    have hr_pos : 0 < gsR n A k hk := Real.sqrt_pos.mpr hu_pos
    have hq_span : ∃ c : Fin (2 * n) → ℝ,
        (∀ i : Fin (2 * n), i.val < 2 * n - 1 - k → c i = 0) ∧
        gsQ n A k = fun j => ∑ i : Fin (2 * n), c i * A i j := by
      refine ⟨fun i => (gsR n A k hk)⁻¹ * cU i,
        fun i hi => by dsimp only; rw [hcU_zero i hi, mul_zero], ?_⟩
      funext j
      rw [gsQ_eq n A k hk, hu_eq]
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hq_norm : rowDot (gsQ n A k) (gsQ n A k) = 1 := by
      rw [gsQ_eq n A k hk]
      have hsq : rowDot (fun j => (gsR n A k hk)⁻¹ * gsU n A k hk j)
          (fun j => (gsR n A k hk)⁻¹ * gsU n A k hk j) =
          (gsR n A k hk)⁻¹ * ((gsR n A k hk)⁻¹ * rowDot (gsU n A k hk) (gsU n A k hk)) := by
        rw [rowDot_smul_left, rowDot_comm, rowDot_smul_left, rowDot_comm]
      rw [hsq]
      have hr2 : gsR n A k hk * gsR n A k hk = rowDot (gsU n A k hk) (gsU n A k hk) :=
        Real.mul_self_sqrt hu_pos.le
      rw [← hr2]
      field_simp [hr_pos.ne']
    have hq_orth : ∀ l < k, rowDot (gsQ n A k) (gsQ n A l) = 0 := by
      intro l hlk
      rw [gsQ_eq n A k hk, rowDot_smul_left]
      have hu_orth : rowDot (gsU n A k hk) (gsQ n A l) = 0 := by
        unfold gsU
        rw [rowDot_sub_left, rowDot_sum_left]
        have hterm : ∑ m ∈ Finset.range k,
            rowDot (fun j => rowDot (A idx) (gsQ n A m) * gsQ n A m j) (gsQ n A l) =
            rowDot (A idx) (gsQ n A l) := by
          rw [← Finset.sum_subset (s₁ := {l}) (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hlk))]
          · rw [Finset.sum_singleton, rowDot_smul_left, (ih l hlk (by omega)).2.2.2.1, mul_one]
          · intro m hm hml
            simp only [Finset.mem_singleton] at hml
            rw [rowDot_smul_left]
            have hmk : m < k := Finset.mem_range.mp hm
            rcases lt_or_gt_of_ne hml with hlt | hgt
            · rw [rowDot_comm (gsQ n A m) (gsQ n A l), (ih l hlk (by omega)).2.2.2.2 m hlt, mul_zero]
            · rw [(ih m hmk (by omega)).2.2.2.2 l hgt, mul_zero]
        rw [hterm, sub_self]
      rw [hu_orth, mul_zero]
    exact ⟨hq_span, hu_pos, hr_pos, hq_norm, hq_orth⟩

lemma rowDot_gsQ_eq {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n)
    {k l : ℕ} (hk : k < 2 * n) (hl : l < 2 * n) :
    rowDot (gsQ n A k) (gsQ n A l) = if k = l then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl; simp [(gsQ_props hA k hk).2.2.2.1]
  · simp only [if_neg hkl]
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · rw [rowDot_comm]; exact (gsQ_props hA l hl).2.2.2.2 k hlt
    · exact (gsQ_props hA k hk).2.2.2.2 l hgt

lemma row_eq_gsQ_combo {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n)
    (k : ℕ) (hk : k < 2 * n) (j : Fin (2 * n)) :
    A ⟨2 * n - 1 - k, by omega⟩ j =
      gsR n A k hk * gsQ n A k j +
        ∑ l ∈ Finset.range k, rowDot (A ⟨2 * n - 1 - k, by omega⟩) (gsQ n A l) * gsQ n A l j := by
  have hr : gsR n A k hk ≠ 0 := (gsQ_props hA k hk).2.2.1.ne'
  have hq := congrFun (gsQ_eq n A k hk) j
  rw [hq, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  unfold gsU
  ring

/-- Orthogonal factor Q_0(A) in O(2n) produced by reverse Gram-Schmidt. -/
noncomputable def iwasawaQ0 (n : ℕ) (A : MatR n) : glR n :=
  Matrix.of fun i j => gsQ n A (2 * n - 1 - i.val) j

/-- Upper-triangular factor B_0(A) = A * Q_0(A)^T with positive diagonal. -/
noncomputable def iwasawaB0 (n : ℕ) (A : MatR n) : glR n :=
  Matrix.of A * (iwasawaQ0 n A)ᵀ

lemma iwasawaQ0_mul_transpose {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    iwasawaQ0 n A * (iwasawaQ0 n A)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change rowDot (gsQ n A (2 * n - 1 - i.val)) (gsQ n A (2 * n - 1 - j.val)) = _
  rw [rowDot_gsQ_eq hA (by omega) (by omega)]
  have hiff : 2 * n - 1 - i.val = 2 * n - 1 - j.val ↔ i = j := by
    constructor
    · intro h; ext; omega
    · intro h; rw [h]
  simp [hiff]

lemma iwasawaQ0_transpose_mul {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    (iwasawaQ0 n A)ᵀ * iwasawaQ0 n A = 1 := by
  have h1 := iwasawaQ0_mul_transpose hA
  have hdet : (iwasawaQ0 n A).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  let qU : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaQ0 n A) hdet
  have hinv_l : (qU⁻¹).val * iwasawaQ0 n A = 1 := by exact_mod_cast Units.inv_mul qU
  have hinv_eq : (qU⁻¹).val = (iwasawaQ0 n A)ᵀ := by
    calc (qU⁻¹).val = (qU⁻¹).val * 1 := (Matrix.mul_one _).symm
      _ = (qU⁻¹).val * (iwasawaQ0 n A * (iwasawaQ0 n A)ᵀ) := by rw [h1]
      _ = ((qU⁻¹).val * iwasawaQ0 n A) * (iwasawaQ0 n A)ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (iwasawaQ0 n A)ᵀ := by rw [hinv_l, Matrix.one_mul]
  rwa [hinv_eq] at hinv_l

lemma iwasawaB0_mul_Q0 {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    iwasawaB0 n A * iwasawaQ0 n A = Matrix.of A := by
  unfold iwasawaB0
  rw [Matrix.mul_assoc, iwasawaQ0_transpose_mul hA, Matrix.mul_one]

lemma iwasawaB0_upperTri {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    (iwasawaB0 n A).IsUpperTriangular := by
  intro i j hij
  change rowDot (A i) (gsQ n A (2 * n - 1 - j.val)) = 0
  let k := 2 * n - 1 - i.val
  let m := 2 * n - 1 - j.val
  have hijv : j.val < i.val := hij
  have hk : k < 2 * n := by dsimp [k]; omega
  have hm : m < 2 * n := by dsimp [m]; omega
  have hkm : k < m := by dsimp [k, m]; omega
  have hi_eq : (⟨2 * n - 1 - k, by omega⟩ : Fin (2 * n)) = i := by ext; dsimp [k]; omega
  have hrow : A i = fun r => gsR n A k hk * gsQ n A k r +
      ∑ l ∈ Finset.range k, rowDot (A i) (gsQ n A l) * gsQ n A l r := by
    funext r
    simpa [hi_eq] using row_eq_gsQ_combo hA k hk r
  rw [hrow, rowDot_add_left, rowDot_smul_left, rowDot_sum_left]
  rw [rowDot_gsQ_eq hA hk hm, if_neg (ne_of_lt hkm), mul_zero, zero_add]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hlk : l < k := Finset.mem_range.mp hl
  rw [rowDot_smul_left, rowDot_gsQ_eq hA (by omega) hm, if_neg (by omega), mul_zero]

lemma iwasawaB0_diag {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) (i : Fin (2 * n)) :
    iwasawaB0 n A i i = gsR n A (2 * n - 1 - i.val) (by omega) := by
  change rowDot (A i) (gsQ n A (2 * n - 1 - i.val)) = gsR n A (2 * n - 1 - i.val) (by omega)
  let k := 2 * n - 1 - i.val
  have hk : k < 2 * n := by omega
  have hi_eq : (⟨2 * n - 1 - k, by omega⟩ : Fin (2 * n)) = i := by ext; dsimp [k]; omega
  have hrow : A i = fun r => gsR n A k hk * gsQ n A k r +
      ∑ l ∈ Finset.range k, rowDot (A i) (gsQ n A l) * gsQ n A l r := by
    funext r
    simpa [hi_eq] using row_eq_gsQ_combo hA k hk r
  rw [hrow, rowDot_add_left, rowDot_smul_left, rowDot_sum_left]
  rw [rowDot_gsQ_eq hA hk hk, if_pos rfl, mul_one]
  have hsum0 : ∑ l ∈ Finset.range k,
      rowDot (fun r => rowDot (A i) (gsQ n A l) * gsQ n A l r) (gsQ n A k) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have hlk : l < k := Finset.mem_range.mp hl
      rw [rowDot_smul_left, rowDot_gsQ_eq hA (by omega) hk, if_neg (by omega), mul_zero]
  rw [hsum0, add_zero]

lemma iwasawaB0_det_pos {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    0 < (iwasawaB0 n A).det := by
  rw [Matrix.det_of_isUpperTriangular (iwasawaB0_upperTri hA)]
  exact Finset.prod_pos fun i _ => by
    rw [iwasawaB0_diag hA i]
    exact (gsQ_props hA (2 * n - 1 - i.val) (by omega)).2.2.1

/-- Sign adjustment diagonal matrix diag(sgn(det A), 1, ..., 1). -/
noncomputable def sgnDiag (n : ℕ) (A : MatR n) : glR n :=
  Matrix.diagonal fun i : Fin (2 * n) =>
    if i.val = 0 then (if 0 < (Matrix.of A).det then (1 : ℝ) else -1) else 1

lemma sgnDiag_mul_self (n : ℕ) (A : MatR n) : sgnDiag n A * sgnDiag n A = 1 := by
  unfold sgnDiag
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs <;> norm_num
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

lemma sgnDiag_transpose (n : ℕ) (A : MatR n) : (sgnDiag n A)ᵀ = sgnDiag n A :=
  Matrix.diagonal_transpose _

lemma sgnDiag_upperTri (n : ℕ) (A : MatR n) : (sgnDiag n A).IsUpperTriangular := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

lemma sgnDiag_det {n : ℕ} (hn : 1 ≤ n) (A : MatR n) :
    (sgnDiag n A).det = if 0 < (Matrix.of A).det then 1 else -1 := by
  unfold sgnDiag
  rw [Matrix.det_diagonal]
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have h1 : ∏ i ∈ Finset.univ.erase i0,
      (if i.val = 0 then (if 0 < (Matrix.of A).det then (1 : ℝ) else -1) else 1) = 1 :=
    Finset.prod_eq_one fun i hi => by
      have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [hne]
  rw [h1, mul_one]; simp [i0]

/-- Smooth Iwasawa Borel factor B(A) in B. -/
noncomputable def iwasawaB (n : ℕ) (A : MatR n) : glR n :=
  iwasawaB0 n A * sgnDiag n A

/-- Smooth Iwasawa orthogonal factor Q(A) in SO(2n). -/
noncomputable def iwasawaQ (n : ℕ) (A : MatR n) : glR n :=
  sgnDiag n A * iwasawaQ0 n A

lemma iwasawaB_mul_Q {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    iwasawaB n A * iwasawaQ n A = Matrix.of A := by
  unfold iwasawaB iwasawaQ
  calc iwasawaB0 n A * sgnDiag n A * (sgnDiag n A * iwasawaQ0 n A)
      = iwasawaB0 n A * (sgnDiag n A * sgnDiag n A) * iwasawaQ0 n A := by simp [Matrix.mul_assoc]
    _ = iwasawaB0 n A * iwasawaQ0 n A := by rw [sgnDiag_mul_self, Matrix.mul_one]
    _ = Matrix.of A := iwasawaB0_mul_Q0 hA

lemma iwasawaB_upperTri {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    (iwasawaB n A).IsUpperTriangular :=
  Matrix.BlockTriangular.mul (iwasawaB0_upperTri hA) (sgnDiag_upperTri n A)

lemma iwasawaQ_transpose_mul {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) :
    (iwasawaQ n A)ᵀ * iwasawaQ n A = 1 := by
  unfold iwasawaQ
  rw [Matrix.transpose_mul, sgnDiag_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (sgnDiag n A), sgnDiag_mul_self, Matrix.one_mul,
    iwasawaQ0_transpose_mul hA]

lemma iwasawaQ_det_eq_one {n : ℕ} (hn : 1 ≤ n) {A : MatR n} (hA : A ∈ detNeZero n) :
    (iwasawaQ n A).det = 1 := by
  have hq0_sq : (iwasawaQ0 n A).det * (iwasawaQ0 n A).det = 1 := by
    calc (iwasawaQ0 n A).det * (iwasawaQ0 n A).det
        = (iwasawaQ0 n A)ᵀ.det * (iwasawaQ0 n A).det := by rw [Matrix.det_transpose]
      _ = ((iwasawaQ0 n A)ᵀ * iwasawaQ0 n A).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [iwasawaQ0_transpose_mul hA, Matrix.det_one]
  have hdetA : (Matrix.of A).det = (iwasawaB0 n A).det * (iwasawaQ0 n A).det := by
    rw [← Matrix.det_mul, iwasawaB0_mul_Q0 hA]
  have hb0_pos : 0 < (iwasawaB0 n A).det := iwasawaB0_det_pos hA
  have hq0_val : (iwasawaQ0 n A).det = if 0 < (Matrix.of A).det then 1 else -1 := by
    rcases mul_self_eq_one_iff.mp hq0_sq with h1 | hm1
    · rw [h1, mul_one] at hdetA
      rw [h1, if_pos (hdetA.symm ▸ hb0_pos)]
    · rw [hm1, mul_neg_one] at hdetA
      have hneg : ¬ 0 < (Matrix.of A).det := by linarith
      rw [hm1, if_neg hneg]
  unfold iwasawaQ
  rw [Matrix.det_mul, sgnDiag_det hn A, hq0_val]
  split_ifs <;> norm_num

lemma iwasawaB_det_ne_zero {n : ℕ} (hn : 1 ≤ n) {A : MatR n} (hA : A ∈ detNeZero n) :
    (iwasawaB n A).det ≠ 0 := by
  unfold iwasawaB
  rw [Matrix.det_mul, sgnDiag_det hn A]
  have hb0 := (iwasawaB0_det_pos hA).ne'
  split_ifs <;> simp [hb0]

lemma iwasawaB_abs_diag {n : ℕ} {A : MatR n} (hA : A ∈ detNeZero n) (i : Fin (2 * n)) :
    |(iwasawaB n A) i i| = gsR n A (2 * n - 1 - i.val) (by omega) := by
  unfold iwasawaB
  rw [upperTri_mul_diag (iwasawaB0_upperTri hA) (sgnDiag_upperTri n A), iwasawaB0_diag hA i]
  have hr_pos : 0 < gsR n A (2 * n - 1 - i.val) (by omega) :=
    (gsQ_props hA (2 * n - 1 - i.val) (by omega)).2.2.1
  unfold sgnDiag
  rw [Matrix.diagonal_apply_eq, abs_mul, abs_of_pos hr_pos]
  split_ifs <;> simp

/-- Smoothness of reverse Gram-Schmidt vectors and diagonal norms on GL(2n, R). -/
lemma contDiffOn_gsQ_and_gsR (n : ℕ) :
    ∀ k (hk : k < 2 * n),
      ContDiffOn ℝ ⊤ (fun A : MatR n => gsR n A k hk) (detNeZero n) ∧
      ∀ j : Fin (2 * n), ContDiffOn ℝ ⊤ (fun A : MatR n => gsQ n A k j) (detNeZero n) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let idx : Fin (2 * n) := ⟨2 * n - 1 - k, by omega⟩
    have hU : ∀ j : Fin (2 * n),
        ContDiffOn ℝ ⊤ (fun A : MatR n => gsU n A k hk j) (detNeZero n) := by
      intro j
      unfold gsU
      have hcoord : ∀ r s : Fin (2 * n),
          ContDiffOn ℝ ⊤ (fun A : MatR n => A r s) (detNeZero n) := fun r s =>
        ((contDiff_apply ℝ ℝ s).comp (contDiff_apply ℝ (Fin (2 * n) → ℝ) r)).contDiffOn
      refine (hcoord idx j).sub (ContDiffOn.sum fun l hl => ?_)
      have hlk : l < k := Finset.mem_range.mp hl
      have hdot : ContDiffOn ℝ ⊤ (fun A : MatR n => rowDot (A idx) (gsQ n A l)) (detNeZero n) := by
        unfold rowDot
        exact ContDiffOn.sum fun r _ => (hcoord idx r).mul ((ih l hlk (by omega)).2 r)
      exact hdot.mul ((ih l hlk (by omega)).2 j)
    have hdotU : ContDiffOn ℝ ⊤ (fun A : MatR n => rowDot (gsU n A k hk) (gsU n A k hk)) (detNeZero n) := by
      unfold rowDot
      exact ContDiffOn.sum fun j _ => (hU j).mul (hU j)
    have hR : ContDiffOn ℝ ⊤ (fun A : MatR n => gsR n A k hk) (detNeZero n) := by
      unfold gsR
      exact hdotU.sqrt fun A hA => (gsQ_props hA k hk).2.1.ne'
    have hQ : ∀ j : Fin (2 * n), ContDiffOn ℝ ⊤ (fun A : MatR n => gsQ n A k j) (detNeZero n) := by
      intro j
      have heq : (fun A : MatR n => gsQ n A k j) =
          fun A => (gsR n A k hk)⁻¹ * gsU n A k hk j := by
        funext A; exact congrFun (gsQ_eq n A k hk) j
      rw [heq]
      exact (hR.inv fun A hA => (gsQ_props hA k hk).2.2.1.ne').mul (hU j)
    exact ⟨hR, hQ⟩

lemma contDiffOn_sgnDiag_entry (n : ℕ) (i j : Fin (2 * n)) :
    ContDiffOn ℝ ⊤ (fun A : MatR n => sgnDiag n A i j) (detNeZero n) := by
  intro A hA
  have hopen_pos : IsOpen { B : MatR n | 0 < (Matrix.of B).det } :=
    isOpen_lt continuous_const (continuous_det_matR n)
  have hopen_neg : IsOpen { B : MatR n | (Matrix.of B).det < 0 } :=
    isOpen_lt (continuous_det_matR n) continuous_const
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · have hnhds : { B : MatR n | (Matrix.of B).det < 0 } ∈ nhds A := hopen_neg.mem_nhds hneg
    have hev : (fun B : MatR n => sgnDiag n B i j) =ᶠ[nhds A] fun _ => sgnDiag n A i j := by
      filter_upwards [hnhds] with B hB
      simp [sgnDiag, not_lt.mpr hB.le, not_lt.mpr hneg.le]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hnhds : { B : MatR n | 0 < (Matrix.of B).det } ∈ nhds A := hopen_pos.mem_nhds hpos
    have hev : (fun B : MatR n => sgnDiag n B i j) =ᶠ[nhds A] fun _ => sgnDiag n A i j := by
      filter_upwards [hnhds] with B hB
      simp [sgnDiag, hB, hpos]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

lemma contDiffOn_iwasawaQ_entry (n : ℕ) (i j : Fin (2 * n)) :
    ContDiffOn ℝ ⊤ (fun A : MatR n => iwasawaQ n A i j) (detNeZero n) := by
  have heq : (fun A : MatR n => iwasawaQ n A i j) =
      fun A => ∑ l : Fin (2 * n), sgnDiag n A i l * gsQ n A (2 * n - 1 - l.val) j := by
    funext A; rfl
  rw [heq]
  exact ContDiffOn.sum fun l _ =>
    (contDiffOn_sgnDiag_entry n i l).mul ((contDiffOn_gsQ_and_gsR n (2 * n - 1 - l.val) (by omega)).2 j)

lemma contDiffOn_finsetProd {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing F] [NormedAlgebra ℝ F] {s : Set E} {u : Finset ι} {f : ι → E → F}
    (hf : ∀ i ∈ u, ContDiffOn ℝ ⊤ (f i) s) :
    ContDiffOn ℝ ⊤ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (contDiffOn_const : ContDiffOn ℝ ⊤ (fun _ : E => (1 : F)) s)
  | insert a t ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contDiffOn_iwasawaChar {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ ⊤
      (fun A : MatR n => ((deltaBHalf n (iwasawaB n A) * principalChar n (iwasawaB n A) : ℝ) : ℂ))
      (detNeZero n) := by
  have hreal : ContDiffOn ℝ ⊤
      (fun A : MatR n => ∏ j : Fin (2 * n), (gsR n A (2 * n - 1 - j.val) (by omega)) ^ (borelExp n j))
      (detNeZero n) :=
    contDiffOn_finsetProd fun j _ =>
      ((contDiffOn_gsQ_and_gsR n (2 * n - 1 - j.val) (by omega)).1).rpow_const_of_ne
        fun A hA => (gsQ_props hA (2 * n - 1 - j.val) (by omega)).2.2.1.ne'
  have hcomp : ContDiffOn ℝ ⊤
      (fun A : MatR n => ((∏ j : Fin (2 * n), (gsR n A (2 * n - 1 - j.val) (by omega)) ^ (borelExp n j) : ℝ) : ℂ))
      (detNeZero n) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hreal
  refine hcomp.congr fun A hA => ?_
  have hdiag : ∀ j : Fin (2 * n), iwasawaB n A j j ≠ 0 :=
    upperTri_diag_ne_zero (iwasawaB_upperTri hA) (iwasawaB_det_ne_zero hn hA)
  rw [deltaBHalf_mul_principalChar_eq hdiag]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [iwasawaB_abs_diag hA j]

/-! ## Section 4: Structure of K ∩ B, projection pi_b, and Shapiro maps Phi and Psi -/

lemma oRpos_inv_and_mul_transpose {n : ℕ} {k : GLR n} (hk : k ∈ oRpos n) :
    ∃ r : ℝ, 0 < r ∧ k.valᵀ * k.val = (r ^ 2) • (1 : glR n) ∧
      (k⁻¹).val = (r ^ 2)⁻¹ • k.valᵀ ∧ k.val * k.valᵀ = (r ^ 2) • (1 : glR n) := by
  rcases hk with ⟨r, hr, htk⟩
  have hinv : (k⁻¹).val = (r ^ 2)⁻¹ • k.valᵀ := by
    have h1 : ((r ^ 2)⁻¹ • k.valᵀ) * k.val = 1 := by
      rw [Matrix.smul_mul, htk, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
    have h2 : k.val * (k⁻¹).val = 1 := by exact_mod_cast Units.mul_inv k
    calc (k⁻¹).val = 1 * (k⁻¹).val := (Matrix.one_mul _).symm
      _ = (((r ^ 2)⁻¹ • k.valᵀ) * k.val) * (k⁻¹).val := by rw [h1]
      _ = ((r ^ 2)⁻¹ • k.valᵀ) * (k.val * (k⁻¹).val) := Matrix.mul_assoc _ _ _
      _ = (r ^ 2)⁻¹ • k.valᵀ := by rw [h2, Matrix.mul_one]
  have hkt : k.val * k.valᵀ = (r ^ 2) • (1 : glR n) := by
    have h2 : k.val * (k⁻¹).val = 1 := by exact_mod_cast Units.mul_inv k
    rw [hinv, Matrix.mul_smul] at h2
    calc k.val * k.valᵀ = (r ^ 2) • ((r ^ 2)⁻¹ • (k.val * k.valᵀ)) := by
          rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
      _ = (r ^ 2) • (1 : glR n) := by rw [h2]
  exact ⟨r, hr, htk, hinv, hkt⟩

lemma kB_isDiagonal {n : ℕ} {k : GLR n} (hkO : k ∈ oRpos n) (hkB : k ∈ borelSubgroup n) :
    ∃ r : ℝ, 0 < r ∧
      (∀ i j : Fin (2 * n), i ≠ j → k.val i j = 0) ∧
      (∀ i : Fin (2 * n), (k.val i i) ^ 2 = r ^ 2) := by
  rcases oRpos_inv_and_mul_transpose hkO with ⟨r, hr, htk, _, hkt⟩
  have hstep : ∀ m (hm : m < 2 * n),
      (k.val ⟨m, hm⟩ ⟨m, hm⟩) ^ 2 = r ^ 2 ∧
      ∀ j : Fin (2 * n), j ≠ ⟨m, hm⟩ → k.val ⟨m, hm⟩ j = 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let im : Fin (2 * n) := ⟨m, hm⟩
      have hcol : (k.valᵀ * k.val) im im = r ^ 2 := by
        rw [htk]; simp
      have hcol_sum : (k.valᵀ * k.val) im im = (k.val im im) ^ 2 := by
        rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {im}) (Finset.subset_univ _)]
        · simp [sq]
        · intro l _ hl
          simp only [Finset.mem_singleton] at hl
          rcases lt_or_gt_of_ne hl with hlt | hgt
          · have hl_lt : l.val < m := hlt
            have hne : im ≠ ⟨l.val, l.isLt⟩ := fun h => hl (Fin.ext (congrArg Fin.val h).symm)
            have hz := (ih l.val hl_lt l.isLt).2 im hne
            have hle : (⟨l.val, l.isLt⟩ : Fin (2 * n)) = l := Fin.eta l l.isLt
            rw [hle] at hz
            simp [hz]
          · have hz : k.val l im = 0 := hkB hgt
            simp [hz]
      have hdiag : (k.val im im) ^ 2 = r ^ 2 := hcol_sum.symm.trans hcol
      have hrow : (k.val * k.valᵀ) im im = r ^ 2 := by
        rw [hkt]; simp
      have hrow_sum : (k.val * k.valᵀ) im im =
          (k.val im im) ^ 2 + ∑ j ∈ Finset.univ.erase im, (k.val im j) ^ 2 := by
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ im)]
        congr 1
        · simp [sq]
        · refine Finset.sum_congr rfl fun j _ => by simp [sq]
      have hrest_zero : ∑ j ∈ Finset.univ.erase im, (k.val im j) ^ 2 = 0 := by
        linarith
      have hrow_off : ∀ j : Fin (2 * n), j ≠ im → k.val im j = 0 := by
        intro j hj
        have hsq : (k.val im j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg _)).mp hrest_zero j
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        exact sq_eq_zero_iff.mp hsq
      exact ⟨hdiag, hrow_off⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro i j hij
    have h := (hstep i.val i.isLt).2 j (fun h => hij (by rw [h]))
    simpa [Fin.eta] using h
  · intro i
    simpa [Fin.eta] using (hstep i.val i.isLt).1

lemma borelChar_eq_one_of_kB {n : ℕ} {k : GLR n} (hkO : k ∈ oRpos n) (hkB : k ∈ borelSubgroup n) :
    deltaBHalf n k.val * principalChar n k.val = 1 := by
  rcases kB_isDiagonal hkO hkB with ⟨r, hr, _, hsq⟩
  have habs : ∀ j : Fin (2 * n), |k.val j j| = r := fun j => by
    have h1 : |k.val j j| ^ 2 = r ^ 2 := by rw [sq_abs]; exact hsq j
    nlinarith [abs_nonneg (k.val j j)]
  have hne : ∀ j : Fin (2 * n), k.val j j ≠ 0 := fun j h => by
    have := habs j; rw [h, abs_zero] at this; linarith
  rw [deltaBHalf_mul_principalChar_eq hne]
  have hprod : ∏ j : Fin (2 * n), |k.val j j| ^ (borelExp n j) =
      ∏ j : Fin (2 * n), r ^ (borelExp n j) :=
    Finset.prod_congr rfl fun j _ => by rw [habs j]
  rw [hprod, ← Real.rpow_sum_of_pos hr, sum_borelExp, Real.rpow_zero]

lemma adAction_kSubalgebra {n : ℕ} {k : GLR n} (hkO : k ∈ oRpos n) {X : glR n}
    (hX : X ∈ kSubalgebra n) : adAction k X ∈ kSubalgebra n := by
  rcases oRpos_inv_and_mul_transpose hkO with ⟨r, hr, _, hinv, hkt⟩
  rcases hX with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  unfold adAction
  rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul,
    Matrix.transpose_transpose]
  calc k.val * X * ((r ^ 2)⁻¹ • k.valᵀ) + (r ^ 2)⁻¹ • k.val * (Xᵀ * k.valᵀ)
      = (r ^ 2)⁻¹ • (k.val * (X + Xᵀ) * k.valᵀ) := by
          simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = (r ^ 2)⁻¹ • (k.val * (c • (1 : glR n)) * k.valᵀ) := by rw [hc]
    _ = (r ^ 2)⁻¹ • (c • (k.val * k.valᵀ)) := by simp
    _ = (r ^ 2)⁻¹ • (c • ((r ^ 2) • (1 : glR n))) := by rw [hkt]
    _ = c • (1 : glR n) := by
          rw [smul_comm c (r ^ 2), smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]

lemma adAction_borelLie {n : ℕ} {k : GLR n} (hkB : k ∈ borelSubgroup n) (X : borelLie n) :
    adAction k X.val ∈ borelLie n := by
  have hk_inv : k⁻¹ ∈ borelSubgroup n := (borelSubgroup n).inv_mem hkB
  exact Matrix.BlockTriangular.mul (Matrix.BlockTriangular.mul hkB X.property) hk_inv

/-- Adjoint action of k in B restricted to the Borel Lie subalgebra b. -/
def adBorel {n : ℕ} (k : GLR n) (hkB : k ∈ borelSubgroup n) (X : borelLie n) : borelLie n :=
  ⟨adAction k X.val, adAction_borelLie hkB X⟩

lemma adAction_mul {n : ℕ} (g₁ g₂ : GLR n) (X : glR n) :
    adAction (g₁ * g₂) X = adAction g₁ (adAction g₂ X) := by
  unfold adAction
  have h1 : (g₁ * g₂).val = g₁.val * g₂.val := rfl
  have h2 : ((g₁ * g₂)⁻¹).val = (g₂⁻¹).val * (g₁⁻¹).val := by
    rw [_root_.mul_inv_rev]; rfl
  rw [h1, h2]; simp [Matrix.mul_assoc]

lemma adAction_one {n : ℕ} (X : glR n) : adAction (1 : GLR n) X = X := by
  unfold adAction
  have h1 : (1 : GLR n).val = 1 := rfl
  have h2 : ((1 : GLR n)⁻¹).val = 1 := by rw [inv_one]; rfl
  rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- Linear projection pi_b : gl(2n, R) -> b along so(2n). -/
def piB (n : ℕ) : glR n →ₗ[ℝ] borelLie n where
  toFun M :=
    ⟨Matrix.of fun i j => if i < j then M i j + M j i else if i = j then M i i else 0,
     fun i j hij => by
       have hij' : j < i := hij
       change (if i < j then M i j + M j i else if i = j then M i i else 0) = 0
       rw [if_neg (not_lt.mpr hij'.le), if_neg (ne_of_gt hij')]⟩
  map_add' M₁ M₂ := by
    apply Subtype.ext; ext i j
    change (if i < j then (M₁ i j + M₂ i j) + (M₁ j i + M₂ j i) else if i = j then M₁ i i + M₂ i i else 0) =
      (if i < j then M₁ i j + M₁ j i else if i = j then M₁ i i else 0) +
      (if i < j then M₂ i j + M₂ j i else if i = j then M₂ i i else 0)
    split_ifs <;> ring
  map_smul' r M := by
    apply Subtype.ext; ext i j
    change (if i < j then r * M i j + r * M j i else if i = j then r * M i i else 0) =
      r * (if i < j then M i j + M j i else if i = j then M i i else 0)
    split_ifs <;> ring

lemma sub_piB_mem_kSubalgebra {n : ℕ} (M : glR n) : M - (piB n M).val ∈ kSubalgebra n := by
  refine ⟨0, ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, zero_smul, Matrix.zero_apply]
  change (M i j - (if i < j then M i j + M j i else if i = j then M i i else 0)) +
    (M j i - (if j < i then M j i + M i j else if j = i then M j j else 0)) = 0
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le), if_neg (ne_of_gt hlt)]; ring
  · subst heq; rw [if_neg (lt_irrefl i), if_pos rfl]; ring
  · rw [if_neg (not_lt.mpr hgt.le), if_neg (ne_of_gt hgt), if_pos hgt]; ring

lemma piB_of_mem_borel {n : ℕ} (X : borelLie n) : piB n X.val = X := by
  apply Subtype.ext; ext i j
  change (if i < j then X.val i j + X.val j i else if i = j then X.val i i else 0) = X.val i j
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rw [if_pos hlt, X.property hlt, add_zero]
  · subst heq; rw [if_neg (lt_irrefl i), if_pos rfl]
  · rw [if_neg (not_lt.mpr hgt.le), if_neg (ne_of_gt hgt), X.property hgt]

lemma piB_mem_kSubalgebra {n : ℕ} {M : glR n} (hM : M ∈ kSubalgebra n) :
    (piB n M).val ∈ kSubalgebra n := by
  rcases hM with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  ext i j
  have hij := congrFun (congrFun hc i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  change (if i < j then M i j + M j i else if i = j then M i i else 0) +
    (if j < i then M j i + M i j else if j = i then M j j else 0) = c * (1 : glR n) i j
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le), if_neg (ne_of_gt hlt), add_zero]
    exact hij
  · subst heq; rw [if_neg (lt_irrefl i), if_pos rfl]
    exact hij
  · rw [if_neg (not_lt.mpr hgt.le), if_neg (ne_of_gt hgt), if_pos hgt, zero_add]
    have hji := congrFun (congrFun hc j) i
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne (ne_of_lt hgt), mul_zero] at hji
    rw [Matrix.one_apply_ne (ne_of_gt hgt), mul_zero]
    exact hji

lemma adAction_kB_entry {n : ℕ} {k : GLR n} (hkO : k ∈ oRpos n) (hkB : k ∈ borelSubgroup n)
    (M : glR n) (i j : Fin (2 * n)) :
    adAction k M i j = k.val i i * M i j * (k.val j j)⁻¹ := by
  rcases kB_isDiagonal hkO hkB with ⟨r, hr, hdiag, hsq⟩
  have hkne : ∀ l : Fin (2 * n), k.val l l ≠ 0 := fun l h => by
    have := hsq l; rw [h, zero_pow two_ne_zero] at this; nlinarith
  have hinv_diag : ∀ a b : Fin (2 * n), (k⁻¹).val a b = if a = b then (k.val a a)⁻¹ else 0 := by
    have hmul : k.val * Matrix.diagonal (fun a => (k.val a a)⁻¹) = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      rw [← Finset.sum_subset (s₁ := {b}) (Finset.subset_univ _)]
      · rw [Finset.sum_singleton, Matrix.diagonal_apply_eq]
        by_cases hab : a = b
        · subst hab; rw [if_pos rfl, mul_inv_cancel₀ (hkne a)]
        · rw [if_neg hab, hdiag a b hab, zero_mul]
      · intro l _ hl
        simp only [Finset.mem_singleton] at hl
        rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
    have h1 : k.val * (k⁻¹).val = 1 := by exact_mod_cast Units.mul_inv k
    have heq : (k⁻¹).val = Matrix.diagonal (fun a => (k.val a a)⁻¹) := by
      calc (k⁻¹).val = (k⁻¹).val * 1 := (Matrix.mul_one _).symm
        _ = (k⁻¹).val * (k.val * Matrix.diagonal (fun a => (k.val a a)⁻¹)) := by rw [hmul]
        _ = ((k⁻¹).val * k.val) * Matrix.diagonal (fun a => (k.val a a)⁻¹) := (Matrix.mul_assoc _ _ _).symm
        _ = Matrix.diagonal (fun a => (k.val a a)⁻¹) := by
              have hinv_l : (k⁻¹).val * k.val = 1 := by exact_mod_cast Units.inv_mul k
              rw [hinv_l, Matrix.one_mul]
    intro a b
    rw [heq]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  unfold adAction
  rw [Matrix.mul_apply]
  rw [← Finset.sum_subset (s₁ := {j}) (Finset.subset_univ _)]
  · rw [Finset.sum_singleton, hinv_diag j j, if_pos rfl, Matrix.mul_apply]
    rw [← Finset.sum_subset (s₁ := {i}) (Finset.subset_univ _)]
    · rw [Finset.sum_singleton]
    · intro l _ hl
      simp only [Finset.mem_singleton] at hl
      rw [hdiag i l (Ne.symm hl), zero_mul]
  · intro l _ hl
    simp only [Finset.mem_singleton] at hl
    rw [hinv_diag l j, if_neg hl, mul_zero]

lemma piB_adAction_kB {n : ℕ} {k : GLR n} (hkO : k ∈ oRpos n) (hkB : k ∈ borelSubgroup n)
    (M : glR n) :
    piB n (adAction k M) = adBorel k hkB (piB n M) := by
  rcases kB_isDiagonal hkO hkB with ⟨r, hr, _, hsq⟩
  have hkne : ∀ l : Fin (2 * n), k.val l l ≠ 0 := fun l h => by
    have := hsq l; rw [h, zero_pow two_ne_zero] at this; nlinarith
  have hsym : ∀ i j : Fin (2 * n),
      k.val i i * (k.val j j)⁻¹ = k.val j j * (k.val i i)⁻¹ := fun i j => by
    field_simp [hkne i, hkne j]
    nlinarith [hsq i, hsq j]
  apply Subtype.ext; ext i j
  change (if i < j then adAction k M i j + adAction k M j i
      else if i = j then adAction k M i i else 0) =
    adAction k (piB n M).val i j
  rw [adAction_kB_entry hkO hkB M i j, adAction_kB_entry hkO hkB M j i,
    adAction_kB_entry hkO hkB M i i, adAction_kB_entry hkO hkB (piB n M).val i j]
  change (if i < j then k.val i i * M i j * (k.val j j)⁻¹ + k.val j j * M j i * (k.val i i)⁻¹
      else if i = j then k.val i i * M i i * (k.val i i)⁻¹ else 0) =
    k.val i i * (if i < j then M i j + M j i else if i = j then M i i else 0) * (k.val j j)⁻¹
  rcases lt_trichotomy i j with hlt | heq | hgt
  · rw [if_pos hlt, if_pos hlt]
    have h1 : k.val j j * M j i * (k.val i i)⁻¹ = (k.val j j * (k.val i i)⁻¹) * M j i := by ring
    have h2 : k.val i i * M j i * (k.val j j)⁻¹ = (k.val i i * (k.val j j)⁻¹) * M j i := by ring
    rw [h1, ← hsym i j, ← h2]
    ring
  · subst heq; simp only [lt_irrefl, ite_false, ite_true]
  · simp only [not_lt.mpr hgt.le, ne_of_gt hgt, ite_false]; ring

/-- Relative (b, K ∩ B)-cochains with values in the 1-dimensional module C_{chi_n delta_B^{1/2}}. -/
def BorelCochain (n : ℕ) (K : Subgroup (GLR n)) (q : ℕ) :
    Submodule ℂ (AlternatingMap ℝ (borelLie n) ℂ (Fin q)) where
  carrier :=
    { η | (∀ (v : Fin q → borelLie n) (i : Fin q), (v i).val ∈ kSubalgebra n → η v = 0) ∧
          (∀ (k : K) (hkB : k.val ∈ borelSubgroup n) (v : Fin q → borelLie n),
            η (fun i => adBorel k.val hkB (v i)) = η v) }
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' {η₁ η₂} h₁ h₂ :=
    ⟨fun v i hi => by simp [h₁.1 v i hi, h₂.1 v i hi],
     fun k hkB v => by
       change η₁ (fun i => adBorel k.val hkB (v i)) + η₂ (fun i => adBorel k.val hkB (v i)) =
         η₁ v + η₂ v
       rw [h₁.2 k hkB v, h₂.2 k hkB v]⟩
  smul_mem' c {η} h :=
    ⟨fun v i hi => by simp [h.1 v i hi],
     fun k hkB v => by
       change c • η (fun i => adBorel k.val hkB (v i)) = c • η v
       rw [h.2 k hkB v]⟩

/-- Evaluation at 1 of a gl(2n, R)-cochain restricted to the Borel Lie subalgebra b. -/
noncomputable def evalAtOne (n q : ℕ) :
    AlternatingMap ℝ (glR n) (PrincipalSeries n) (Fin q) →ₗ[ℂ]
      AlternatingMap ℝ (borelLie n) ℂ (Fin q) where
  toFun ω :=
    { toFun := fun v => (ω (fun i => (v i).val)).val 1
      map_update_add' := fun v i x y => by
        have h : (fun j => (Function.update v i (x + y) j).val) =
            Function.update (fun j => (v j).val) i (x.val + y.val) := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        have hx : (fun j => (Function.update v i x j).val) =
            Function.update (fun j => (v j).val) i x.val := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        have hy : (fun j => (Function.update v i y j).val) =
            Function.update (fun j => (v j).val) i y.val := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        rw [h, hx, hy, ω.map_update_add]; rfl
      map_update_smul' := fun v i r x => by
        have h : (fun j => (Function.update v i (r • x) j).val) =
            Function.update (fun j => (v j).val) i (r • x.val) := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        have hx : (fun j => (Function.update v i x j).val) =
            Function.update (fun j => (v j).val) i x.val := by
          ext j; by_cases hji : j = i <;> simp [Function.update, hji]
        rw [h, hx, ω.map_update_smul]; rfl
      map_eq_zero_of_eq' := fun v {i j} hv hij => by
        have h := ω.map_eq_zero_of_eq (fun r => (v r).val) (by rw [hv]) hij
        rw [h]; rfl }
  map_add' _ _ := by ext v; rfl
  map_smul' _ _ := by ext v; rfl

lemma evalAtOne_ceDiffGen (n : ℕ) :
    ∀ (q : ℕ) (ω : AlternatingMap ℝ (glR n) (PrincipalSeries n) (Fin q)),
      evalAtOne n (q + 1)
          (ceDiffGen (lieBracketLM n) (fun X => sub_self (X * X)) (principalLieAct n) q ω) =
        ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) q (evalAtOne n q ω)
  | 0, ω => by
    ext v
    have h0 : (fun i : Fin 0 => (Fin.elim0 i : borelLie n).val) = Fin.elim0 := Subsingleton.elim _ _
    change (principalLieAct n (v 0).val (ω Fin.elim0)).val 1 =
      borelWeight n (v 0) * (ω (fun i : Fin 0 => (Fin.elim0 i : borelLie n).val)).val 1
    rw [h0]
    exact lieDeriv_at_one_of_borel (ω Fin.elim0) (v 0)
  | m + 1, ω => by
    ext v
    have hbr0 : ∀ X : glR n, lieBracketLM n X X = 0 := fun X => sub_self (X * X)
    have hcur : evalAtOne n m (ω.curryLeft (v 0).val) = (evalAtOne n (m + 1) ω).curryLeft (v 0) := by
      ext u
      change (ω (Fin.cons (α := fun _ => glR n) (v 0).val (fun i => (u i).val))).val 1 =
        (ω (fun i => (Fin.cons (α := fun _ => borelLie n) (v 0) u i).val)).val 1
      refine congrArg (fun x => (ω x).val 1) ?_
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ k => rfl
    have hih := congrArg (fun f => f (v ∘ Fin.succ)) (evalAtOne_ceDiffGen n m (ω.curryLeft (v 0).val))
    rw [hcur] at hih
    have hsucc : (fun i => (v i).val) ∘ Fin.succ = fun i => ((v ∘ Fin.succ) i).val := rfl
    have hupd : ∀ j : Fin (m + 1),
        Function.update (fun i => ((v ∘ Fin.succ) i).val) j
          (lieBracketLM n (v 0).val ((v ∘ Fin.succ) j).val) =
        fun i => (Function.update (v ∘ Fin.succ) j (borelBracket n (v 0) ((v ∘ Fin.succ) j)) i).val := by
      intro j; ext i
      by_cases hij : i = j
      · subst hij; simp [Function.update]; rfl
      · simp [Function.update, hij]
    change (((principalLieAct n (v 0).val (ω ((fun i => (v i).val) ∘ Fin.succ)) -
      ∑ j : Fin (m + 1), ω (Function.update ((fun i => (v i).val) ∘ Fin.succ) j
        (lieBracketLM n (v 0).val (((fun i => (v i).val) ∘ Fin.succ) j)))) -
      ceDiffGen (lieBracketLM n) hbr0 (principalLieAct n) m (ω.curryLeft (v 0).val)
        ((fun i => (v i).val) ∘ Fin.succ)).val 1) =
      (borelWeight n (v 0) * (ω (fun i => ((v ∘ Fin.succ) i).val)).val 1 -
      ∑ j : Fin (m + 1), (ω (fun i => (Function.update (v ∘ Fin.succ) j
        (borelBracket n (v 0) ((v ∘ Fin.succ) j)) i).val)).val 1) -
      ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) m
        ((evalAtOne n (m + 1) ω).curryLeft (v 0)) (v ∘ Fin.succ)
    simp only [Submodule.coe_sub, Submodule.coe_sum, Pi.sub_apply, Finset.sum_apply, hsucc]
    have h1 : (principalLieAct n (v 0).val (ω (fun i => ((v ∘ Fin.succ) i).val))).val 1 =
        borelWeight n (v 0) * (ω (fun i => ((v ∘ Fin.succ) i).val)).val 1 :=
      lieDeriv_at_one_of_borel _ (v 0)
    have h2 : ∑ j : Fin (m + 1), (ω (Function.update (fun i => ((v ∘ Fin.succ) i).val) j
          (lieBracketLM n (v 0).val ((v ∘ Fin.succ) j).val))).val 1 =
        ∑ j : Fin (m + 1), (ω (fun i => (Function.update (v ∘ Fin.succ) j
          (borelBracket n (v 0) ((v ∘ Fin.succ) j)) i).val)).val 1 :=
      Finset.sum_congr rfl fun j _ => by rw [hupd j]
    rw [h1, h2]
    change _ - evalAtOne n (m + 1) (ceDiffGen (lieBracketLM n) hbr0 (principalLieAct n) m
        (ω.curryLeft (v 0).val)) (v ∘ Fin.succ) = _
    rw [hih]

/-- Shapiro cochain map Phi : C^q(g, K; Ind_B^G(chi_n)) -> C^q(b, K ∩ B; C). -/
noncomputable def shapiroPhi (n : ℕ) (K : Subgroup (GLR n)) (hK_le : K ≤ oRpos n) (q : ℕ) :
    RelCochain n K (PrincipalSeries n) q →ₗ[ℂ] BorelCochain n K q where
  toFun ω :=
    ⟨evalAtOne n q ω.val,
     fun v i hi => by
       change (ω.val (fun j => (v j).val)).val 1 = 0
       rw [ω.property.1 (fun j => (v j).val) i hi]; rfl,
     fun k hkB v => by
       change (ω.val (fun i => adAction k.val (v i).val)).val 1 = (ω.val (fun i => (v i).val)).val 1
       have hkeq := congrFun (ω.property.2 k (fun i => (v i).val)) 1
       rw [hkeq]
       change (ω.val (fun i => (v i).val)).val ((1 : glR n) * k.val.val) = _
       rw [Matrix.one_mul, ← Matrix.mul_one k.val.val]
       have hbeq := (ω.val (fun i => (v i).val)).property.2.2.1 ⟨k.val, hkB⟩ 1 (by simp)
       rw [hbeq, borelChar_eq_one_of_kB (hK_le k.property) hkB]
       simp⟩
  map_add' ω₁ ω₂ := Subtype.ext ((evalAtOne n q).map_add ω₁.val ω₂.val)
  map_smul' c ω := Subtype.ext ((evalAtOne n q).map_smul c ω.val)

lemma shapiroPhi_comm (n : ℕ) (K : Subgroup (GLR n)) (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n)
    (q : ℕ) (ω : RelCochain n K (PrincipalSeries n) q) :
    (shapiroPhi n K hK_le (q + 1)
        (relCeDiff n K hK_ge (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) q ω)).val =
      ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) q (shapiroPhi n K hK_le q ω).val :=
  evalAtOne_ceDiffGen n q ω.val

/-- Horizontal cochains depend only on the pi_b-projection of each argument. -/
lemma relCochain_eq_comp_piB {n q : ℕ} {K : Subgroup (GLR n)} {V : Submodule ℂ (glR n → ℂ)}
    (ω : RelCochain n K V q) (u : Fin q → glR n) :
    ω.val u = ω.val (fun i => (piB n (u i)).val) := by
  have hstep : ∀ k ≤ q,
      ω.val u = ω.val (fun i => if i.val < k then (piB n (u i)).val else u i) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      let i0 : Fin q := ⟨k, by omega⟩
      let w : Fin q → glR n := fun i => if i.val < k then (piB n (u i)).val else u i
      have hw0 : w = Function.update w i0 ((piB n (u i0)).val + (u i0 - (piB n (u i0)).val)) := by
        funext i
        by_cases hi : i = i0
        · subst hi; simp only [Function.update_self, w, i0, lt_irrefl, ite_false]; abel
        · simp [Function.update, hi]
      have hnext : (fun i => if i.val < k + 1 then (piB n (u i)).val else u i) =
          Function.update w i0 (piB n (u i0)).val := by
        funext i
        by_cases hi : i = i0
        · subst hi; simp [i0]
        · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [w, Function.update, hi, hiff]
      rw [hnext]
      change ω.val w = _
      conv_lhs => rw [hw0]
      rw [ω.val.map_update_add]
      have hz : ω.val (Function.update w i0 (u i0 - (piB n (u i0)).val)) = 0 := by
        refine ω.property.1 _ i0 ?_
        rw [Function.update_self]
        exact sub_piB_mem_kSubalgebra (u i0)
      rw [hz, add_zero]
  simpa using hstep q le_rfl

lemma shapiroPhi_injective {n : ℕ} (hn : 1 ≤ n) (K : Subgroup (GLR n))
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n) (q : ℕ)
    {ω₁ ω₂ : RelCochain n K (PrincipalSeries n) q}
    (hω : shapiroPhi n K hK_le q ω₁ = shapiroPhi n K hK_le q ω₂) :
    ω₁ = ω₂ := by
  have h1 : ∀ u : Fin q → glR n, (ω₁.val u).val 1 = (ω₂.val u).val 1 := by
    intro u
    rw [relCochain_eq_comp_piB ω₁ u, relCochain_eq_comp_piB ω₂ u]
    exact congrArg (fun f : BorelCochain n K q => f.val (fun i => piB n (u i))) hω
  apply Subtype.ext; ext u x
  by_cases hx : x.det = 0
  · rw [(ω₁.val u).property.1 x hx, (ω₂.val u).property.1 x hx]
  · let A : MatR n := Matrix.of.symm x
    have hA : A ∈ detNeZero n := hx
    let bGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaB n A) (iwasawaB_det_ne_zero hn hA)
    let qGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaQ n A) (by rw [iwasawaQ_det_eq_one hn hA]; exact one_ne_zero)
    have hb_mem : bGL ∈ borelSubgroup n := iwasawaB_upperTri hA
    have hq_mem : qGL ∈ soRpos n :=
      ⟨by change 0 < (iwasawaQ n A).det; rw [iwasawaQ_det_eq_one hn hA]; exact zero_lt_one,
       1, one_pos, by change (iwasawaQ n A)ᵀ * iwasawaQ n A = (1 ^ 2) • (1 : glR n); rw [iwasawaQ_transpose_mul hA]; simp⟩
    have hx_eq : x = bGL.val * qGL.val := (iwasawaB_mul_Q hA).symm
    rw [hx_eq,
      (ω₁.val u).property.2.2.1 ⟨bGL, hb_mem⟩ qGL.val (Matrix.GeneralLinearGroup.det qGL).ne_zero,
      (ω₂.val u).property.2.2.1 ⟨bGL, hb_mem⟩ qGL.val (Matrix.GeneralLinearGroup.det qGL).ne_zero]
    congr 1
    have hrt1 : (ω₁.val u).val qGL.val = rightTranslate qGL (ω₁.val u).val 1 := by simp [rightTranslate]
    have hrt2 : (ω₂.val u).val qGL.val = rightTranslate qGL (ω₂.val u).val 1 := by simp [rightTranslate]
    rw [hrt1, hrt2, ← congrFun (ω₁.property.2 ⟨qGL, hK_ge hq_mem⟩ u) 1,
      ← congrFun (ω₂.property.2 ⟨qGL, hK_ge hq_mem⟩ u) 1, h1]

/-- Raw function defining the Shapiro right-inverse Psi on Borel cochains. -/
noncomputable def psiFun (n q : ℕ) {K : Subgroup (GLR n)} (η : BorelCochain n K q)
    (u : Fin q → glR n) (x : glR n) : ℂ :=
  if x.det ≠ 0 then
    ((deltaBHalf n (iwasawaB n (Matrix.of.symm x)) *
      principalChar n (iwasawaB n (Matrix.of.symm x)) : ℝ) : ℂ) *
    η.val (fun i => piB n (iwasawaQ n (Matrix.of.symm x) * u i * (iwasawaQ n (Matrix.of.symm x))ᵀ))
  else 0

/-- Key independence lemma: psiFun evaluates identically on any factorization b * k in B * K. -/
lemma psiFun_mul_eq {n q : ℕ} (hn : 1 ≤ n) {K : Subgroup (GLR n)}
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n)
    (η : BorelCochain n K q) (u : Fin q → glR n) (b : borelSubgroup n) (k : K) :
    psiFun n q η u (b.val.val * k.val.val) =
      ((deltaBHalf n b.val.val * principalChar n b.val.val : ℝ) : ℂ) *
        η.val (fun i => piB n (adAction k.val (u i))) := by
  let x : glR n := b.val.val * k.val.val
  have hx : x.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (Matrix.GeneralLinearGroup.det b.val).ne_zero
      (Matrix.GeneralLinearGroup.det k.val).ne_zero
  let A : MatR n := Matrix.of.symm x
  have hA : A ∈ detNeZero n := hx
  let bGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaB n A) (iwasawaB_det_ne_zero hn hA)
  let qGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaQ n A)
    (by rw [iwasawaQ_det_eq_one hn hA]; exact one_ne_zero)
  have hb_mem : bGL ∈ borelSubgroup n := iwasawaB_upperTri hA
  have hq_so : qGL ∈ soRpos n :=
    ⟨by change 0 < (iwasawaQ n A).det; rw [iwasawaQ_det_eq_one hn hA]; exact zero_lt_one,
     1, one_pos, by change (iwasawaQ n A)ᵀ * iwasawaQ n A = (1 ^ 2) • (1 : glR n); rw [iwasawaQ_transpose_mul hA]; simp⟩
  have hq_inv : (qGL⁻¹).val = (iwasawaQ n A)ᵀ := by
    have h1 : (iwasawaQ n A)ᵀ * qGL.val = 1 := iwasawaQ_transpose_mul hA
    have h2 : qGL.val * (qGL⁻¹).val = 1 := by exact_mod_cast Units.mul_inv qGL
    calc (qGL⁻¹).val = 1 * (qGL⁻¹).val := (Matrix.one_mul _).symm
      _ = ((iwasawaQ n A)ᵀ * qGL.val) * (qGL⁻¹).val := by rw [h1]
      _ = (iwasawaQ n A)ᵀ * (qGL.val * (qGL⁻¹).val) := Matrix.mul_assoc _ _ _
      _ = (iwasawaQ n A)ᵀ := by rw [h2, Matrix.mul_one]
  have hprod : bGL * qGL = b.val * k.val := by
    apply Units.ext
    exact iwasawaB_mul_Q hA
  let m : GLR n := b.val⁻¹ * bGL
  have hmB : m ∈ borelSubgroup n := (borelSubgroup n).mul_mem ((borelSubgroup n).inv_mem b.property) hb_mem
  have hm_eq : m = k.val * qGL⁻¹ := by
    have h1 : b.val⁻¹ * (bGL * qGL) * qGL⁻¹ = b.val⁻¹ * (b.val * k.val) * qGL⁻¹ := by rw [hprod]
    simpa [m, mul_assoc] using h1
  have hmK : m ∈ K := by
    rw [hm_eq]; exact K.mul_mem k.property (K.inv_mem (hK_ge hq_so))
  have hb_eq : bGL = b.val * m := by simp [m]
  have hk_eq : k.val = m * qGL := by simp [hm_eq, mul_assoc]
  have hchar : deltaBHalf n bGL.val * principalChar n bGL.val =
      deltaBHalf n b.val.val * principalChar n b.val.val := by
    have hm1 : deltaBHalf n m.val * principalChar n m.val = 1 :=
      borelChar_eq_one_of_kB (hK_le hmK) hmB
    have hbm := borelChar_mul b ⟨m, hmB⟩
    have hval : bGL.val = b.val.val * m.val := congrArg Units.val hb_eq
    rw [hval, hbm, hm1, mul_one]
  have harg : (fun i => piB n (adAction k.val (u i))) =
      fun i => adBorel m hmB (piB n (adAction qGL (u i))) := by
    funext i
    rw [hk_eq, adAction_mul, piB_adAction_kB (hK_le hmK) hmB]
  have hη : η.val (fun i => piB n (adAction k.val (u i))) =
      η.val (fun i => piB n (adAction qGL (u i))) := by
    rw [harg]
    exact η.property.2 ⟨m, hmK⟩ hmB (fun i => piB n (adAction qGL (u i)))
  have hq_ad : ∀ i, adAction qGL (u i) = iwasawaQ n A * u i * (iwasawaQ n A)ᵀ := fun i => by
    unfold adAction; rw [hq_inv]; rfl
  have hx' : (b.val.val * k.val.val).det ≠ 0 := hx
  simp only [psiFun, if_pos hx']
  change ((deltaBHalf n bGL.val * principalChar n bGL.val : ℝ) : ℂ) *
      η.val (fun i => piB n (iwasawaQ n A * u i * (iwasawaQ n A)ᵀ)) = _
  rw [hchar, hη]
  congr 1; congr 1; funext i; rw [hq_ad i]

lemma psiFun_rightTranslate {n q : ℕ} (hn : 1 ≤ n) {K : Subgroup (GLR n)}
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n)
    (η : BorelCochain n K q) (u : Fin q → glR n) (k : K) :
    rightTranslate k.val (psiFun n q η u) = psiFun n q η (fun i => adAction k.val (u i)) := by
  ext x
  change psiFun n q η u (x * k.val.val) = psiFun n q η (fun i => adAction k.val (u i)) x
  by_cases hx : x.det = 0
  · have hxk : (x * k.val.val).det = 0 := by rw [Matrix.det_mul, hx, zero_mul]
    simp [psiFun, hx, hxk]
  · let A : MatR n := Matrix.of.symm x
    have hA : A ∈ detNeZero n := hx
    let bGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaB n A) (iwasawaB_det_ne_zero hn hA)
    let qGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaQ n A)
      (by rw [iwasawaQ_det_eq_one hn hA]; exact one_ne_zero)
    have hb_mem : bGL ∈ borelSubgroup n := iwasawaB_upperTri hA
    have hq_so : qGL ∈ soRpos n :=
      ⟨by change 0 < (iwasawaQ n A).det; rw [iwasawaQ_det_eq_one hn hA]; exact zero_lt_one,
       1, one_pos, by change (iwasawaQ n A)ᵀ * iwasawaQ n A = (1 ^ 2) • (1 : glR n); rw [iwasawaQ_transpose_mul hA]; simp⟩
    have hx_eq : x = bGL.val * qGL.val := (iwasawaB_mul_Q hA).symm
    have hxk_eq : x * k.val.val = bGL.val * (qGL * k.val).val := by
      rw [hx_eq]; exact Matrix.mul_assoc _ _ _
    rw [hxk_eq, psiFun_mul_eq hn hK_ge hK_le η u ⟨bGL, hb_mem⟩ ⟨qGL * k.val, K.mul_mem (hK_ge hq_so) k.property⟩]
    conv_rhs => rw [hx_eq]
    rw [psiFun_mul_eq hn hK_ge hK_le η (fun i => adAction k.val (u i)) ⟨bGL, hb_mem⟩ ⟨qGL, hK_ge hq_so⟩]
    congr 1; congr 1; funext i; rw [adAction_mul]

lemma psiFun_mem_principalSeries {n q : ℕ} (hn : 1 ≤ n) {K : Subgroup (GLR n)}
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n)
    (η : BorelCochain n K q) (u : Fin q → glR n) :
    IsPrincipalSeries n (psiFun n q η u) := by
  refine ⟨fun x hx => by simp [psiFun, hx], ?_, ?_, ?_⟩
  · -- Smoothness via basis expansion of the multilinear map eta
    let Bidx := Fin (2 * n) × Fin (2 * n)
    have hM_expand : ∀ (M : glR n),
        piB n M = ∑ p : Bidx, M p.1 p.2 • piB n (matBasis p) := by
      intro M
      have hM : M = ∑ p : Bidx, M p.1 p.2 • matBasis p := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matBasis, Matrix.of_apply]
        rw [← Finset.sum_subset (s₁ := {(i, j)}) (Finset.subset_univ _)]
        · simp
        · intro p _ hp
          simp only [Finset.mem_singleton] at hp
          have hne : ¬ (i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1.symm h2.symm)
          simp [hne]
      conv_lhs => rw [hM]
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => map_smul (piB n) (M p.1 p.2) (matBasis p)
    have hη_expand : ∀ (v : Fin q → glR n),
        η.val (fun i => piB n (v i)) =
          ∑ α : Fin q → Bidx,
            (∏ i : Fin q, ((v i (α i).1 (α i).2 : ℝ) : ℂ)) *
              η.val (fun i => piB n (matBasis (α i))) := by
      intro v
      have h1 : (fun i => piB n (v i)) = fun i => ∑ p : Bidx, v i p.1 p.2 • piB n (matBasis p) := by
        funext i; exact hM_expand (v i)
      rw [h1]
      change η.val.toMultilinearMap (fun i => ∑ p : Bidx, v i p.1 p.2 • piB n (matBasis p)) = _
      rw [MultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [η.val.toMultilinearMap.map_smul_univ]
      change ((∏ i : Fin q, v i (α i).1 (α i).2 : ℝ) : ℂ) * _ = _
      push_cast; rfl
    have hconj_smooth : ∀ (i : Fin q) (p : Bidx),
        ContDiffOn ℝ ⊤
          (fun A : MatR n => (((iwasawaQ n A * u i * (iwasawaQ n A)ᵀ) p.1 p.2 : ℝ) : ℂ))
          (detNeZero n) := by
      intro i p
      have hreal : ContDiffOn ℝ ⊤
          (fun A : MatR n => (iwasawaQ n A * u i * (iwasawaQ n A)ᵀ) p.1 p.2) (detNeZero n) := by
        have heq : (fun A : MatR n => (iwasawaQ n A * u i * (iwasawaQ n A)ᵀ) p.1 p.2) =
            fun A => ∑ b : Fin (2 * n), (∑ a : Fin (2 * n), iwasawaQ n A p.1 a * u i a b) *
              iwasawaQ n A p.2 b := by
          funext A
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [heq]
        exact ContDiffOn.sum fun b _ =>
          (ContDiffOn.sum fun a _ =>
            (contDiffOn_iwasawaQ_entry n p.1 a).mul contDiffOn_const).mul
            (contDiffOn_iwasawaQ_entry n p.2 b)
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn hreal
    have hη_smooth : ContDiffOn ℝ ⊤
        (fun A : MatR n =>
          ∑ α : Fin q → Bidx,
            (∏ i : Fin q, (((iwasawaQ n A * u i * (iwasawaQ n A)ᵀ) (α i).1 (α i).2 : ℝ) : ℂ)) *
              η.val (fun i => piB n (matBasis (α i))))
        (detNeZero n) :=
      ContDiffOn.sum fun α _ =>
        (contDiffOn_finsetProd fun i _ => hconj_smooth i (α i)).mul contDiffOn_const
    refine ((contDiffOn_iwasawaChar hn).mul hη_smooth).congr fun A hA => ?_
    have hA' : (Matrix.of A).det ≠ 0 := hA
    simp only [psiFun, if_pos hA']
    have hsymm : Matrix.of.symm (Matrix.of A) = A := rfl
    rw [hsymm, hη_expand]
  · -- B-equivariance
    intro b x hx
    let A : MatR n := Matrix.of.symm x
    have hA : A ∈ detNeZero n := hx
    let bGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaB n A) (iwasawaB_det_ne_zero hn hA)
    let qGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaQ n A)
      (by rw [iwasawaQ_det_eq_one hn hA]; exact one_ne_zero)
    have hb_mem : bGL ∈ borelSubgroup n := iwasawaB_upperTri hA
    have hq_so : qGL ∈ soRpos n :=
      ⟨by change 0 < (iwasawaQ n A).det; rw [iwasawaQ_det_eq_one hn hA]; exact zero_lt_one,
       1, one_pos, by change (iwasawaQ n A)ᵀ * iwasawaQ n A = (1 ^ 2) • (1 : glR n); rw [iwasawaQ_transpose_mul hA]; simp⟩
    have hx_eq : x = bGL.val * qGL.val := (iwasawaB_mul_Q hA).symm
    have hbx_eq : b.val.val * x = (b.val * bGL).val * qGL.val := by
      rw [hx_eq]; exact (Matrix.mul_assoc _ _ _).symm
    rw [hbx_eq,
      psiFun_mul_eq hn hK_ge hK_le η u ⟨b.val * bGL, (borelSubgroup n).mul_mem b.property hb_mem⟩ ⟨qGL, hK_ge hq_so⟩]
    conv_rhs => rw [hx_eq]
    rw [psiFun_mul_eq hn hK_ge hK_le η u ⟨bGL, hb_mem⟩ ⟨qGL, hK_ge hq_so⟩]
    have hbm := borelChar_mul b ⟨bGL, hb_mem⟩
    change ((deltaBHalf n (b.val.val * bGL.val) * principalChar n (b.val.val * bGL.val) : ℝ) : ℂ) * _ = _
    rw [hbm]
    push_cast; ring
  · -- K-finiteness: orbit lies in finite-dimensional span of basis cochain values
    let Bidx := Fin (2 * n) × Fin (2 * n)
    let S : Set (glR n → ℂ) := Set.range fun α : Fin q → Bidx => psiFun n q η (fun i => matBasis (α i))
    have hS_fin : S.Finite := Set.finite_range _
    have hle : Submodule.span ℂ (Set.range (fun k : soRpos n => rightTranslate k.val (psiFun n q η u))) ≤
        Submodule.span ℂ S := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [psiFun_rightTranslate hn hK_ge hK_le η u ⟨k.val, hK_ge k.property⟩]
      have hM_expand : ∀ (M : glR n), M = ∑ p : Bidx, M p.1 p.2 • matBasis p := by
        intro M; ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matBasis, Matrix.of_apply]
        rw [← Finset.sum_subset (s₁ := {(i, j)}) (Finset.subset_univ _)]
        · simp
        · intro p _ hp
          simp only [Finset.mem_singleton] at hp
          have hne : ¬ (i = p.1 ∧ j = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1.symm h2.symm)
          simp [hne]
      have hexp : psiFun n q η (fun i => adAction k.val (u i)) =
          ∑ α : Fin q → Bidx,
            (∏ i : Fin q, (((adAction k.val (u i)) (α i).1 (α i).2 : ℝ) : ℂ)) •
              psiFun n q η (fun i => matBasis (α i)) := by
        ext x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hx : x.det = 0
        · simp [psiFun, hx]
        · simp only [psiFun, if_pos hx]
          have hrhs :
              ∑ α : Fin q → Bidx,
                (∏ i : Fin q, (((adAction k.val (u i)) (α i).1 (α i).2 : ℝ) : ℂ)) *
                  (((deltaBHalf n (iwasawaB n (Matrix.of.symm x)) *
                    principalChar n (iwasawaB n (Matrix.of.symm x)) : ℝ) : ℂ) *
                    η.val (fun i => piB n (iwasawaQ n (Matrix.of.symm x) * matBasis (α i) *
                      (iwasawaQ n (Matrix.of.symm x))ᵀ))) =
              ((deltaBHalf n (iwasawaB n (Matrix.of.symm x)) *
                principalChar n (iwasawaB n (Matrix.of.symm x)) : ℝ) : ℂ) *
                ∑ α : Fin q → Bidx,
                  (∏ i : Fin q, (((adAction k.val (u i)) (α i).1 (α i).2 : ℝ) : ℂ)) *
                    η.val (fun i => piB n (iwasawaQ n (Matrix.of.symm x) * matBasis (α i) *
                      (iwasawaQ n (Matrix.of.symm x))ᵀ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
          rw [hrhs]
          congr 1
          have h1 : (fun i => piB n (iwasawaQ n (Matrix.of.symm x) * adAction k.val (u i) *
              (iwasawaQ n (Matrix.of.symm x))ᵀ)) =
              fun i => ∑ p : Bidx, (adAction k.val (u i) p.1 p.2) •
                piB n (iwasawaQ n (Matrix.of.symm x) * matBasis p * (iwasawaQ n (Matrix.of.symm x))ᵀ) := by
            funext i
            conv_lhs => rw [hM_expand (adAction k.val (u i))]
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
              map_sum, map_smul]
          rw [h1]
          change η.val.toMultilinearMap _ = _
          rw [MultilinearMap.map_sum_finset]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [η.val.toMultilinearMap.map_smul_univ]
          change ((∏ i : Fin q, adAction k.val (u i) (α i).1 (α i).2 : ℝ) : ℂ) * _ = _
          push_cast; ring
      rw [hexp]
      exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
    have : Module.Finite ℂ (Submodule.span ℂ S) := Module.Finite.span_of_finite ℂ hS_fin
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Explicit smooth Shapiro right-inverse Psi : C^q(b, K ∩ B; C) -> C^q(g, K; Ind_B^G(chi_n)). -/
noncomputable def shapiroPsi {n : ℕ} (hn : 1 ≤ n) (K : Subgroup (GLR n))
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n) (q : ℕ) (η : BorelCochain n K q) :
    RelCochain n K (PrincipalSeries n) q :=
  ⟨{ toFun := fun u => ⟨psiFun n q η u, psiFun_mem_principalSeries hn hK_ge hK_le η u⟩
     map_update_add' := fun u i X Y => by
       apply Subtype.ext; ext x
       change psiFun n q η (Function.update u i (X + Y)) x =
         psiFun n q η (Function.update u i X) x + psiFun n q η (Function.update u i Y) x
       by_cases hx : x.det = 0
       · simp [psiFun, hx]
       · simp only [psiFun, if_pos hx, ← mul_add]
         congr 1
         let Q := iwasawaQ n (Matrix.of.symm x)
         have hupd : ∀ Z : glR n,
             (fun j => piB n (Q * Function.update u i Z j * Qᵀ)) =
               Function.update (fun j => piB n (Q * u j * Qᵀ)) i (piB n (Q * Z * Qᵀ)) := by
           intro Z; ext j
           by_cases hji : j = i
           · subst hji; simp [Function.update]
           · simp [Function.update, hji]
         rw [hupd (X + Y), hupd X, hupd Y]
         have hlin : piB n (Q * (X + Y) * Qᵀ) = piB n (Q * X * Qᵀ) + piB n (Q * Y * Qᵀ) := by
           rw [Matrix.mul_add, Matrix.add_mul, map_add]
         rw [hlin, η.val.map_update_add]
     map_update_smul' := fun u i r X => by
       apply Subtype.ext; ext x
       change psiFun n q η (Function.update u i (r • X)) x =
         (r : ℂ) * psiFun n q η (Function.update u i X) x
       by_cases hx : x.det = 0
       · simp [psiFun, hx]
       · simp only [psiFun, if_pos hx]
         let Q := iwasawaQ n (Matrix.of.symm x)
         have hupd : ∀ Z : glR n,
             (fun j => piB n (Q * Function.update u i Z j * Qᵀ)) =
               Function.update (fun j => piB n (Q * u j * Qᵀ)) i (piB n (Q * Z * Qᵀ)) := by
           intro Z; ext j
           by_cases hji : j = i
           · subst hji; simp [Function.update]
           · simp [Function.update, hji]
         rw [hupd (r • X), hupd X]
         have hlin : piB n (Q * (r • X) * Qᵀ) = r • piB n (Q * X * Qᵀ) := by
           rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]
         rw [hlin, η.val.map_update_smul]
         simp only [Complex.real_smul]; ring
     map_eq_zero_of_eq' := fun u {i j} hu hij => by
       apply Subtype.ext; ext x
       change psiFun n q η u x = 0
       by_cases hx : x.det = 0
       · simp [psiFun, hx]
       · simp only [psiFun, if_pos hx]
         rw [η.val.map_eq_zero_of_eq _ (by simp [hu]) hij, mul_zero] },
   fun u i hi => by
     apply Subtype.ext; ext x
     change psiFun n q η u x = 0
     by_cases hx : x.det = 0
     · simp [psiFun, hx]
     · let A : MatR n := Matrix.of.symm x
       have hA : A ∈ detNeZero n := hx
       let bGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaB n A) (iwasawaB_det_ne_zero hn hA)
       let qGL : GLR n := Matrix.GeneralLinearGroup.mkOfDetNeZero (iwasawaQ n A)
         (by rw [iwasawaQ_det_eq_one hn hA]; exact one_ne_zero)
       have hb_mem : bGL ∈ borelSubgroup n := iwasawaB_upperTri hA
       have hq_so : qGL ∈ soRpos n :=
         ⟨by change 0 < (iwasawaQ n A).det; rw [iwasawaQ_det_eq_one hn hA]; exact zero_lt_one,
          1, one_pos, by change (iwasawaQ n A)ᵀ * iwasawaQ n A = (1 ^ 2) • (1 : glR n); rw [iwasawaQ_transpose_mul hA]; simp⟩
       have hx_eq : x = bGL.val * qGL.val := (iwasawaB_mul_Q hA).symm
       rw [hx_eq, psiFun_mul_eq hn hK_ge hK_le η u ⟨bGL, hb_mem⟩ ⟨qGL, hK_ge hq_so⟩]
       have hk_ad : (piB n (adAction qGL (u i))).val ∈ kSubalgebra n :=
         piB_mem_kSubalgebra (adAction_kSubalgebra (hK_le (hK_ge hq_so)) hi)
       rw [η.property.1 _ i hk_ad, mul_zero],
   fun k u => (psiFun_rightTranslate hn hK_ge hK_le η u k).symm⟩

lemma shapiroPhi_shapiroPsi {n : ℕ} (hn : 1 ≤ n) (K : Subgroup (GLR n))
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n) (q : ℕ) (η : BorelCochain n K q) :
    shapiroPhi n K hK_le q (shapiroPsi hn K hK_ge hK_le q η) = η := by
  apply Subtype.ext; ext v
  change psiFun n q η (fun i => (v i).val) 1 = η.val v
  have h1 : (1 : glR n) = (1 : borelSubgroup n).val.val * (1 : K).val.val := by simp
  rw [h1, psiFun_mul_eq hn hK_ge hK_le η (fun i => (v i).val) 1 1]
  have hchar1 : deltaBHalf n (1 : borelSubgroup n).val.val *
      principalChar n (1 : borelSubgroup n).val.val = 1 :=
    borelChar_eq_one_of_kB (oRpos n).one_mem (borelSubgroup n).one_mem
  rw [hchar1]
  have harg : (fun i => piB n (adAction (1 : K).val (v i).val)) = v := by
    funext i
    simp only [OneMemClass.coe_one, adAction_one, piB_of_mem_borel]
  rw [harg]; simp

/-! ## Section 5: Weight decomposition under H_0, parity vanishing, and OMA.solution -/

/-- Diagonal entries of H_0 = E_{0,0} - E_{2,2}. -/
def h0Diag (n : ℕ) (i : Fin (2 * n)) : ℤ :=
  if i.val = 0 then 1 else if i.val = 2 then -1 else 0

/-- The Cartan element H_0 = E_{0,0} - E_{2,2} in the Borel Lie algebra b (for n >= 2). -/
def h0Mat (n : ℕ) : borelLie n :=
  ⟨Matrix.diagonal fun i : Fin (2 * n) => (h0Diag n i : ℝ),
   fun _i _j hij => Matrix.diagonal_apply_ne _ (ne_of_gt hij)⟩

lemma borelWeight_h0Mat {n : ℕ} (hn : 2 ≤ n) : borelWeight n (h0Mat n) = 1 := by
  change ((∑ j : Fin (2 * n), borelExp n j * (Matrix.diagonal (fun i : Fin (2 * n) => (h0Diag n i : ℝ)) j j) : ℝ) : ℂ) = 1
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  let i2 : Fin (2 * n) := ⟨2, by omega⟩
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have hsum : ∑ j : Fin (2 * n), borelExp n j * (h0Diag n j : ℝ) = 1 := by
    rw [← Finset.sum_subset (s₁ := {i0, i2}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair h02]
      have he0 : borelExp n i0 = (n : ℝ) := by simp [borelExp, i0]
      have he2 : borelExp n i2 = (n : ℝ) - 1 := by simp [borelExp, i2]
      have hd0 : (h0Diag n i0 : ℝ) = 1 := by simp [h0Diag, i0]
      have hd2 : (h0Diag n i2 : ℝ) = -1 := by simp [h0Diag, i2]
      rw [he0, he2, hd0, hd2]; ring
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj2 : j.val ≠ 2 := fun h => hj.2 (Fin.ext h)
      simp [h0Diag, hj0, hj2]
  simp only [Matrix.diagonal_apply_eq]
  rw [hsum]; simp

lemma borelBracket_h0Mat_entry (n : ℕ) (X : borelLie n) (i j : Fin (2 * n)) :
    (borelBracket n (h0Mat n) X).val i j = ((h0Diag n i - h0Diag n j : ℤ) : ℝ) * X.val i j := by
  change (Matrix.diagonal (fun l : Fin (2 * n) => (h0Diag n l : ℝ)) * X.val -
      X.val * Matrix.diagonal (fun l : Fin (2 * n) => (h0Diag n l : ℝ))) i j = _
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast; ring

lemma adBorel_h0Mat {n : ℕ} {k : GLR n} (hkO : k ∈ oRpos n) (hkB : k ∈ borelSubgroup n) :
    adBorel k hkB (h0Mat n) = h0Mat n := by
  rcases kB_isDiagonal hkO hkB with ⟨r, hr, _, hsq⟩
  have hkne : ∀ l : Fin (2 * n), k.val l l ≠ 0 := fun l h => by
    have := hsq l; rw [h, zero_pow two_ne_zero] at this; nlinarith
  apply Subtype.ext; ext i j
  change adAction k (h0Mat n).val i j = (h0Mat n).val i j
  rw [adAction_kB_entry hkO hkB (h0Mat n).val i j]
  change k.val i i * Matrix.diagonal (fun l : Fin (2 * n) => (h0Diag n l : ℝ)) i j * (k.val j j)⁻¹ =
    Matrix.diagonal (fun l : Fin (2 * n) => (h0Diag n l : ℝ)) i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    rw [mul_comm (k.val i i), mul_assoc, mul_inv_cancel₀ (hkne i), mul_one]
  · simp [Matrix.diagonal_apply_ne _ hij]

lemma borelBracket_h0Mat_kSubalgebra {n : ℕ} {X : borelLie n} (hX : X.val ∈ kSubalgebra n) :
    borelBracket n (h0Mat n) X = 0 := by
  rcases hX with ⟨c, hc⟩
  apply Subtype.ext; ext i j
  rw [borelBracket_h0Mat_entry]
  change ((h0Diag n i - h0Diag n j : ℤ) : ℝ) * X.val i j = 0
  by_cases hij : i = j
  · subst hij; simp
  · have hX0 : X.val i j = 0 := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 := congrFun (congrFun hc i) j
        simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.one_apply_ne hij, mul_zero] at h1
        rw [X.property hlt, add_zero] at h1
        exact h1
      · exact X.property hgt
    rw [hX0, mul_zero]

/-- The diagonal involution m_0 = diag(-1, 1, -1, 1, ..., 1) in SO(2n) R_{>0} ∩ B (for n >= 2). -/
noncomputable def m0GL (n : ℕ) : GLR n :=
  let d : Fin (2 * n) → ℝ := fun i => if i.val = 0 ∨ i.val = 2 then -1 else 1
  have hmul : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, d]
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  ⟨Matrix.diagonal d, Matrix.diagonal d, hmul, hmul⟩

lemma m0GL_mem_borel (n : ℕ) : m0GL n ∈ borelSubgroup n := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

lemma m0GL_mem_soRpos {n : ℕ} (hn : 2 ≤ n) : m0GL n ∈ soRpos n := by
  refine ⟨?_, 1, one_pos, ?_⟩
  · change 0 < (Matrix.diagonal (fun i : Fin (2 * n) => if i.val = 0 ∨ i.val = 2 then (-1 : ℝ) else 1)).det
    rw [Matrix.det_diagonal]
    let i0 : Fin (2 * n) := ⟨0, by omega⟩
    let i2 : Fin (2 * n) := ⟨2, by omega⟩
    have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
    rw [← Finset.prod_subset (s₁ := {i0, i2}) (Finset.subset_univ _)]
    · rw [Finset.prod_pair h02]
      simp only [i0, i2, true_or, or_true, ite_true]
      norm_num
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hj2 : j.val ≠ 2 := fun h => hj.2 (Fin.ext h)
      simp [hj0, hj2]
  · change (Matrix.diagonal (fun i : Fin (2 * n) => if i.val = 0 ∨ i.val = 2 then (-1 : ℝ) else 1))ᵀ *
      Matrix.diagonal (fun i : Fin (2 * n) => if i.val = 0 ∨ i.val = 2 then (-1 : ℝ) else 1) =
      (1 ^ 2) • (1 : glR n)
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Weight projection onto the ((a : Z) - 2)-eigenspace of ad(H_0) inside b. -/
def wtProj (n : ℕ) (a : Fin 5) : borelLie n →ₗ[ℝ] borelLie n where
  toFun X :=
    ⟨Matrix.of fun i j => if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then X.val i j else 0,
     fun i j hij => by
       simp only [Matrix.of_apply]
       split_ifs
       · exact X.property hij
       · rfl⟩
  map_add' X Y := by
    apply Subtype.ext; ext i j
    change (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then X.val i j + Y.val i j else 0) =
      (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then X.val i j else 0) +
      (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then Y.val i j else 0)
    split_ifs <;> ring
  map_smul' r X := by
    apply Subtype.ext; ext i j
    change (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then r * X.val i j else 0) =
      r * (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then X.val i j else 0)
    split_ifs <;> ring

lemma sum_wtProj (n : ℕ) (X : borelLie n) : ∑ a : Fin 5, wtProj n a X = X := by
  apply Subtype.ext; ext i j
  rw [Submodule.coe_sum, Matrix.sum_apply]
  change ∑ a : Fin 5, (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then X.val i j else 0) = X.val i j
  have hrange : -2 ≤ h0Diag n i - h0Diag n j ∧ h0Diag n i - h0Diag n j ≤ 2 := by
    dsimp only [h0Diag]; split_ifs <;> omega
  let a₀ : Fin 5 := ⟨(h0Diag n i - h0Diag n j + 2).toNat, by omega⟩
  have ha₀ : (a₀.val : ℤ) - 2 = h0Diag n i - h0Diag n j := by
    dsimp [a₀]; omega
  rw [← Finset.sum_subset (s₁ := {a₀}) (Finset.subset_univ _)]
  · rw [Finset.sum_singleton, if_pos ha₀.symm]
  · intro a _ ha
    simp only [Finset.mem_singleton] at ha
    have hne : h0Diag n i - h0Diag n j ≠ (a.val : ℤ) - 2 := fun h => by
      apply ha; ext; omega
    rw [if_neg hne]

lemma wtProj_borelBracket_h0Mat (n : ℕ) (a : Fin 5) (X : borelLie n) :
    wtProj n a (borelBracket n (h0Mat n) X) = (((a.val : ℤ) - 2 : ℝ)) • wtProj n a X := by
  apply Subtype.ext; ext i j
  change (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then (borelBracket n (h0Mat n) X).val i j else 0) =
    (((a.val : ℤ) - 2 : ℝ)) * (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then X.val i j else 0)
  rw [borelBracket_h0Mat_entry]
  split_ifs with h
  · rw [h]; push_cast; ring
  · ring

lemma adBorel_m0GL_wtProj {n : ℕ} (hn : 2 ≤ n) (a : Fin 5) (X : borelLie n) :
    adBorel (m0GL n) (m0GL_mem_borel n) (wtProj n a X) = ((-1 : ℝ) ^ a.val) • wtProj n a X := by
  apply Subtype.ext; ext i j
  change adAction (m0GL n) (wtProj n a X).val i j = ((-1 : ℝ) ^ a.val) * (wtProj n a X).val i j
  rw [adAction_kB_entry (m0GL_mem_soRpos hn).2 (m0GL_mem_borel n) (wtProj n a X).val i j]
  simp only [m0GL, Matrix.diagonal_apply_eq]
  change (if i.val = 0 ∨ i.val = 2 then (-1 : ℝ) else 1) *
      (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then X.val i j else 0) *
      (if j.val = 0 ∨ j.val = 2 then (-1 : ℝ) else 1)⁻¹ =
    ((-1 : ℝ) ^ a.val) * (if h0Diag n i - h0Diag n j = (a.val : ℤ) - 2 then X.val i j else 0)
  by_cases h : h0Diag n i - h0Diag n j = (a.val : ℤ) - 2
  · simp only [if_pos h]
    have hsign : (if i.val = 0 ∨ i.val = 2 then (-1 : ℝ) else 1) *
        (if j.val = 0 ∨ j.val = 2 then (-1 : ℝ) else 1)⁻¹ = (-1 : ℝ) ^ a.val := by
      dsimp only [h0Diag] at h
      fin_cases a <;> dsimp only at h ⊢ <;> split_ifs at h ⊢ <;> (try norm_num at h ⊢) <;> (try omega)
    calc (if i.val = 0 ∨ i.val = 2 then (-1 : ℝ) else 1) * X.val i j *
          (if j.val = 0 ∨ j.val = 2 then (-1 : ℝ) else 1)⁻¹
        = ((if i.val = 0 ∨ i.val = 2 then (-1 : ℝ) else 1) *
            (if j.val = 0 ∨ j.val = 2 then (-1 : ℝ) else 1)⁻¹) * X.val i j := by ring
      _ = (-1 : ℝ) ^ a.val * X.val i j := by rw [hsign]
  · simp only [if_neg h, mul_zero, zero_mul]

/-- The Lie derivative theta_{H_0} preserves BorelCochain n K q. -/
noncomputable def borelLieDerH0 (n : ℕ) (K : Subgroup (GLR n)) (hK_le : K ≤ oRpos n) (q : ℕ) :
    BorelCochain n K q →ₗ[ℂ] BorelCochain n K q where
  toFun η :=
    ⟨ceLieDer (borelBracket n) (borelAct n) q (h0Mat n) η.val,
     fun v i hi => by
       change borelWeight n (h0Mat n) * η.val v -
           ∑ j : Fin q, η.val (Function.update v j (borelBracket n (h0Mat n) (v j))) = 0
       rw [η.property.1 v i hi, mul_zero, zero_sub, neg_eq_zero]
       refine Finset.sum_eq_zero fun j _ => ?_
       by_cases hji : j = i
       · subst hji
         rw [borelBracket_h0Mat_kSubalgebra hi, η.val.map_update_zero]
       · refine η.property.1 _ i ?_
         rw [Function.update_of_ne (Ne.symm hji)]; exact hi,
     fun k hkB v => by
       change borelWeight n (h0Mat n) * η.val (fun i => adBorel k.val hkB (v i)) -
           ∑ j : Fin q, η.val (Function.update (fun i => adBorel k.val hkB (v i)) j
             (borelBracket n (h0Mat n) (adBorel k.val hkB (v j)))) =
         borelWeight n (h0Mat n) * η.val v -
           ∑ j : Fin q, η.val (Function.update v j (borelBracket n (h0Mat n) (v j)))
       rw [η.property.2 k hkB v]
       congr 1
       refine Finset.sum_congr rfl fun j _ => ?_
       have had_br : borelBracket n (h0Mat n) (adBorel k.val hkB (v j)) =
           adBorel k.val hkB (borelBracket n (h0Mat n) (v j)) := by
         have hk_h0 : adBorel k.val hkB (h0Mat n) = h0Mat n := adBorel_h0Mat (hK_le k.property) hkB
         apply Subtype.ext
         have hkk : (k.val⁻¹).val * k.val.val = 1 := by exact_mod_cast Units.inv_mul k.val
         have hk_h0v : adAction k.val (h0Mat n).val = (h0Mat n).val := congrArg Subtype.val hk_h0
         change (h0Mat n).val * adAction k.val (v j).val -
             adAction k.val (v j).val * (h0Mat n).val =
           adAction k.val ((h0Mat n).val * (v j).val - (v j).val * (h0Mat n).val)
         conv_lhs => rw [← hk_h0v]
         unfold adAction
         calc (k.val.val * (h0Mat n).val * (k.val⁻¹).val) * (k.val.val * (v j).val * (k.val⁻¹).val) -
              (k.val.val * (v j).val * (k.val⁻¹).val) * (k.val.val * (h0Mat n).val * (k.val⁻¹).val)
             = k.val.val * (h0Mat n).val * ((k.val⁻¹).val * k.val.val) * (v j).val * (k.val⁻¹).val -
               k.val.val * (v j).val * ((k.val⁻¹).val * k.val.val) * (h0Mat n).val * (k.val⁻¹).val := by
                 simp [Matrix.mul_assoc]
           _ = k.val.val * ((h0Mat n).val * (v j).val - (v j).val * (h0Mat n).val) * (k.val⁻¹).val := by
                 rw [hkk]; simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
       have hupd : Function.update (fun i => adBorel k.val hkB (v i)) j
             (borelBracket n (h0Mat n) (adBorel k.val hkB (v j))) =
           fun i => adBorel k.val hkB (Function.update v j (borelBracket n (h0Mat n) (v j)) i) := by
         ext i
         by_cases hij : i = j
         · subst hij; simp [Function.update, had_br]
         · simp [Function.update, hij]
       rw [hupd, η.property.2 k hkB]⟩
  map_add' η₁ η₂ := Subtype.ext ((ceLieDer (borelBracket n) (borelAct n) q (h0Mat n)).map_add η₁.val η₂.val)
  map_smul' c η := Subtype.ext ((ceLieDer (borelBracket n) (borelAct n) q (h0Mat n)).map_smul c η.val)

/-- Nonzero odd-integer eigenvalues 1 - (2k - 2q) of theta_{H_0} on C^q(b, K_B; C). -/
def h0EigList (q : ℕ) : List ℂ :=
  (List.range (2 * q + 1)).map fun (k : ℕ) => ((1 - (2 * (k : ℤ) - 2 * (q : ℤ)) : ℤ) : ℂ)

lemma h0EigList_ne_zero (q : ℕ) : ∀ c ∈ h0EigList q, c ≠ 0 := by
  intro c hc
  rcases List.mem_map.mp hc with ⟨k, _, rfl⟩
  exact Int.cast_ne_zero.mpr (by omega)

/-- Annihilating polynomial of theta_{H_0} on BorelCochain n K q for n >= 2. -/
lemma applyLinPoly_borelLieDerH0_eq_zero {n : ℕ} (hn : 2 ≤ n) (K : Subgroup (GLR n))
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n) (q : ℕ) (η : BorelCochain n K q) :
    applyLinPoly (borelLieDerH0 n K hK_le q) (h0EigList q) η = 0 := by
  let F := (Fin q → borelLie n) → ℂ
  let T : F →ₗ[ℂ] F :=
    { toFun := fun f v => f v - ∑ j : Fin q, f (Function.update v j (borelBracket n (h0Mat n) (v j)))
      map_add' := fun f₁ f₂ => by
        ext v
        change (f₁ v + f₂ v) - ∑ j : Fin q, (f₁ (Function.update v j (borelBracket n (h0Mat n) (v j))) +
            f₂ (Function.update v j (borelBracket n (h0Mat n) (v j)))) =
          (f₁ v - ∑ j : Fin q, f₁ (Function.update v j (borelBracket n (h0Mat n) (v j)))) +
          (f₂ v - ∑ j : Fin q, f₂ (Function.update v j (borelBracket n (h0Mat n) (v j))))
        rw [Finset.sum_add_distrib]; ring
      map_smul' := fun c f => by
        ext v
        change c * f v - ∑ j : Fin q, c * f (Function.update v j (borelBracket n (h0Mat n) (v j))) =
          c * (f v - ∑ j : Fin q, f (Function.update v j (borelBracket n (h0Mat n) (v j))))
        rw [← Finset.mul_sum, mul_sub] }
  let φ : BorelCochain n K q →ₗ[ℂ] F :=
    { toFun := fun ζ v => ζ.val v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_inter : ∀ ζ : BorelCochain n K q, φ (borelLieDerH0 n K hK_le q ζ) = T (φ ζ) := by
    intro ζ; ext v
    change borelWeight n (h0Mat n) * ζ.val v -
        ∑ j : Fin q, ζ.val (Function.update v j (borelBracket n (h0Mat n) (v j))) =
      ζ.val v - ∑ j : Fin q, ζ.val (Function.update v j (borelBracket n (h0Mat n) (v j)))
    rw [borelWeight_h0Mat hn, one_mul]
  let fPiece : (Fin q → Fin 5) → F := fun α v => η.val (fun i => wtProj n (α i) (v i))
  have hdecomp : φ η = ∑ α : Fin q → Fin 5, fPiece α := by
    ext v
    rw [Finset.sum_apply]
    change η.val v = ∑ α : Fin q → Fin 5, η.val (fun i => wtProj n (α i) (v i))
    have hv : v = fun i => ∑ a : Fin 5, wtProj n a (v i) := by
      funext i; exact (sum_wtProj n (v i)).symm
    conv_lhs => rw [hv]
    exact η.val.toMultilinearMap.map_sum_finset (fun i a => wtProj n a (v i)) (fun _ => Finset.univ)
  have hpiece_zero : ∀ α : Fin q → Fin 5, applyLinPoly T (h0EigList q) (fPiece α) = 0 := by
    intro α
    let sNat : ℕ := ∑ i : Fin q, (α i).val
    by_cases hpar : sNat % 2 = 1
    · -- Parity vanishing via m_0 in SO(2n) R_{>0} ∩ B <= K ∩ B
      have hf0 : fPiece α = 0 := by
        ext v
        have hm0 := η.property.2 ⟨m0GL n, hK_ge (m0GL_mem_soRpos hn)⟩ (m0GL_mem_borel n)
          (fun i => wtProj n (α i) (v i))
        have harg : (fun i => adBorel (m0GL n) (m0GL_mem_borel n) (wtProj n (α i) (v i))) =
            fun i => ((-1 : ℝ) ^ (α i).val) • wtProj n (α i) (v i) := by
          funext i; exact adBorel_m0GL_wtProj hn (α i) (v i)
        rw [harg] at hm0
        have hsm := η.val.toMultilinearMap.map_smul_univ (fun i => (-1 : ℝ) ^ (α i).val)
          (fun i => wtProj n (α i) (v i))
        change η.val.toMultilinearMap _ = _ at hm0
        rw [hsm] at hm0
        change (∏ i : Fin q, (-1 : ℝ) ^ (α i).val) • fPiece α v = fPiece α v at hm0
        have hprod : ∏ i : Fin q, (-1 : ℝ) ^ (α i).val = (-1 : ℝ) ^ sNat := by
          rw [← Finset.prod_pow_eq_pow_sum]
        have hneg1 : (-1 : ℝ) ^ sNat = -1 := by
          have hk : sNat = 2 * (sNat / 2) + 1 := by omega
          rw [hk, pow_succ, pow_mul]; norm_num
        rw [hprod, hneg1] at hm0
        have hneg : -(fPiece α v) = fPiece α v := by simpa using hm0
        have h2 : (2 : ℂ) * fPiece α v = 0 := by
          calc (2 : ℂ) * fPiece α v = fPiece α v + fPiece α v := by ring
            _ = fPiece α v + -(fPiece α v) := by nth_rw 2 [← hneg]
            _ = 0 := add_neg_cancel _
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [hf0, applyLinPoly_zero]
    · -- Even parity: fPiece α is an eigenvector of T with eigenvalue in h0EigList q
      let k : ℕ := sNat / 2
      have hsNat_eq : sNat = 2 * k := by omega
      have hsNat_le : sNat ≤ 4 * q := by
        have hle : ∑ i : Fin q, (α i).val ≤ ∑ _i : Fin q, 4 :=
          Finset.sum_le_sum fun i _ => by omega
        simpa [sNat, mul_comm] using hle
      have hk_mem : k ∈ List.range (2 * q + 1) := List.mem_range.mpr (by omega)
      let c : ℂ := ((1 - (2 * (k : ℤ) - 2 * (q : ℤ)) : ℤ) : ℂ)
      have hc_mem : c ∈ h0EigList q := by
        dsimp only [c, h0EigList]
        exact List.mem_map_of_mem (f := fun j : ℕ => ((1 - (2 * (j : ℤ) - 2 * (q : ℤ)) : ℤ) : ℂ)) hk_mem
      have heig : T (fPiece α) = c • fPiece α := by
        ext v
        change fPiece α v -
            ∑ j : Fin q, η.val (fun i => wtProj n (α i)
              (Function.update v j (borelBracket n (h0Mat n) (v j)) i)) =
          c * fPiece α v
        have hterm : ∀ j : Fin q,
            η.val (fun i => wtProj n (α i) (Function.update v j (borelBracket n (h0Mat n) (v j)) i)) =
              ((((α j).val : ℤ) - 2 : ℤ) : ℂ) * fPiece α v := by
          intro j
          have hupd : (fun i => wtProj n (α i) (Function.update v j (borelBracket n (h0Mat n) (v j)) i)) =
              Function.update (fun i => wtProj n (α i) (v i)) j
                ((((α j).val : ℤ) - 2 : ℝ) • wtProj n (α j) (v j)) := by
            funext i
            by_cases hij : i = j
            · subst hij
              simp only [Function.update_self]
              exact wtProj_borelBracket_h0Mat n (α i) (v i)
            · simp [Function.update, hij]
          rw [hupd, η.val.map_update_smul, Function.update_eq_self]
          change (((((α j).val : ℤ) - 2 : ℝ) : ℂ)) * fPiece α v = _
          push_cast; rfl
        simp_rw [hterm, ← Finset.sum_mul]
        have hsum_c : ∑ j : Fin q, ((((α j).val : ℤ) - 2 : ℤ) : ℂ) = ((2 * (k : ℤ) - 2 * (q : ℤ) : ℤ) : ℂ) := by
          have hint : ∑ j : Fin q, (((α j).val : ℤ) - 2) = 2 * (k : ℤ) - 2 * (q : ℤ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            have h1 : ∑ j : Fin q, ((α j).val : ℤ) = (sNat : ℤ) := by
              dsimp [sNat]; push_cast; rfl
            rw [h1, hsNat_eq]; push_cast; ring
          rw [← Int.cast_sum, hint]
        rw [hsum_c]
        dsimp only [c]; push_cast; ring
      exact applyLinPoly_eig_eq_zero T c (h0EigList q) hc_mem (fPiece α) heig
  have hzeroF : φ (applyLinPoly (borelLieDerH0 n K hK_le q) (h0EigList q) η) = 0 := by
    rw [applyLinPoly_map (borelLieDerH0 n K hK_le q) T φ hφ_inter, hdecomp, applyLinPoly_sum]
    exact Finset.sum_eq_zero fun α _ => hpiece_zero α
  apply Subtype.ext; ext v
  exact congrFun hzeroF v

/-- Every positive-degree cocycle in BorelCochain n K (m + 1) is a coboundary (for n >= 2). -/
lemma borelCocycle_is_coboundary {n : ℕ} (hn : 2 ≤ n) (K : Subgroup (GLR n))
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n) (m : ℕ)
    (η : BorelCochain n K (m + 1))
    (hη : ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) (m + 1) η.val = 0) :
    ∃ ζ : BorelCochain n K m,
      ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) m ζ.val = η.val := by
  let Z : Submodule ℂ (BorelCochain n K (m + 1)) :=
    { carrier := { x | ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) (m + 1) x.val = 0 }
      zero_mem' := map_zero _
      add_mem' := fun {x y} hx hy => by
        change ceDiffGen _ _ _ _ (x.val + y.val) = 0
        rw [map_add, hx, hy, add_zero]
      smul_mem' := fun c {x} hx => by
        change ceDiffGen _ _ _ _ (c • x.val) = 0
        rw [map_smul, hx, smul_zero] }
  let L : Z →ₗ[ℂ] Z :=
    { toFun := fun x => ⟨borelLieDerH0 n K hK_le (m + 1) x.val, by
        change ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) (m + 1)
          (ceLieDer (borelBracket n) (borelAct n) (m + 1) (h0Mat n) x.val.val) = 0
        rw [ceDiffGen_ceLieDer (borelBracket n) (borelBracket_self n) (borelBracket_jacobi n)
          (borelAct n) (borelAct_bracket n)]
        have hx : ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) (m + 1) x.val.val = 0 := x.property
        rw [hx, map_zero]⟩
      map_add' := fun x y => Subtype.ext ((borelLieDerH0 n K hK_le (m + 1)).map_add x.val y.val)
      map_smul' := fun c x => Subtype.ext ((borelLieDerH0 n K hK_le (m + 1)).map_smul c x.val) }
  have hpolyZ : applyLinPoly L (h0EigList (m + 1)) (⟨η, hη⟩ : Z) = 0 := by
    apply Subtype.ext
    have hmap := applyLinPoly_map L (borelLieDerH0 n K hK_le (m + 1)) Z.subtype
      (fun _ => rfl) (h0EigList (m + 1)) (⟨η, hη⟩ : Z)
    exact hmap.trans (applyLinPoly_borelLieDerH0_eq_zero hn K hK_ge hK_le (m + 1) η)
  obtain ⟨u, hu⟩ := exists_preimage_of_applyLinPoly_eq_zero L (h0EigList (m + 1))
    (h0EigList_ne_zero (m + 1)) (⟨η, hη⟩ : Z) hpolyZ
  let ζ : BorelCochain n K m :=
    ⟨u.val.val.curryLeft (h0Mat n),
     fun v i hi => by
       change u.val.val (Fin.cons (h0Mat n) v) = 0
       exact u.val.property.1 (Fin.cons (h0Mat n) v) i.succ hi,
     fun k hkB v => by
       change u.val.val (Fin.cons (α := fun _ => borelLie n) (h0Mat n) (fun i => adBorel k.val hkB (v i))) =
         u.val.val (Fin.cons (α := fun _ => borelLie n) (h0Mat n) v)
       have hcons : Fin.cons (α := fun _ => borelLie n) (h0Mat n) (fun i => adBorel k.val hkB (v i)) =
           fun j => adBorel k.val hkB (Fin.cons (α := fun _ => borelLie n) (h0Mat n) v j) := by
         funext j
         cases j using Fin.cases with
         | zero => exact (adBorel_h0Mat (hK_le k.property) hkB).symm
         | succ i => rfl
       rw [hcons]
       exact u.val.property.2 k hkB (Fin.cons (α := fun _ => borelLie n) (h0Mat n) v)⟩
  refine ⟨ζ, ?_⟩
  have hcartan := ceContr_ceDiffGen_add (borelBracket n) (borelBracket_self n) (borelAct n)
    m (h0Mat n) u.val.val
  have hdu : ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) (m + 1) u.val.val = 0 := u.property
  have hcur0 : (0 : AlternatingMap ℝ (borelLie n) ℂ (Fin (m + 2))).curryLeft (h0Mat n) = 0 := by
    ext v; rfl
  rw [hdu, hcur0, zero_add] at hcartan
  have hθ : ceLieDer (borelBracket n) (borelAct n) (m + 1) (h0Mat n) u.val.val = η.val :=
    congrArg (fun z : Z => z.val.val) hu
  exact hcartan.trans hθ

/-- Every positive-degree cocycle in C^{m+1}(g, K; Ind_B^G(chi_n)) is a coboundary (for n >= 2). -/
lemma relCocycle_is_coboundary {n : ℕ} (hn : 2 ≤ n) (K : Subgroup (GLR n))
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n) (m : ℕ)
    (ω : RelCochain n K (PrincipalSeries n) (m + 1))
    (hω : relCeDiff n K hK_ge (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) (m + 1) ω = 0) :
    ∃ ξ : RelCochain n K (PrincipalSeries n) m,
      relCeDiff n K hK_ge (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) m ξ = ω := by
  have hn1 : 1 ≤ n := by omega
  have hη_closed : ceDiffGen (borelBracket n) (borelBracket_self n) (borelAct n) (m + 1)
      (shapiroPhi n K hK_le (m + 1) ω).val = 0 := by
    rw [← shapiroPhi_comm n K hK_ge hK_le (m + 1) ω, hω, map_zero]; rfl
  obtain ⟨ζ, hζ⟩ := borelCocycle_is_coboundary hn K hK_ge hK_le m (shapiroPhi n K hK_le (m + 1) ω) hη_closed
  let ξ : RelCochain n K (PrincipalSeries n) m := shapiroPsi hn1 K hK_ge hK_le m ζ
  refine ⟨ξ, ?_⟩
  have hphi_eq : shapiroPhi n K hK_le (m + 1)
      (relCeDiff n K hK_ge (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) m ξ) =
      shapiroPhi n K hK_le (m + 1) ω := by
    apply Subtype.ext
    rw [shapiroPhi_comm n K hK_ge hK_le m ξ, shapiroPhi_shapiroPsi hn1 K hK_ge hK_le m ζ, hζ]
  exact shapiroPhi_injective hn1 K hK_ge hK_le (m + 1) hphi_eq

/-- For n >= 2 and q >= 1, the induced cohomology map into H^q(g, K; Ind_B^G(chi_n)) is zero. -/
lemma inducedCohomologyMap_eq_zero {n : ℕ} (hn : 2 ≤ n) (K : Subgroup (GLR n))
    (hK_ge : soRpos n ≤ K) (hK_le : K ≤ oRpos n) (q : ℕ) (hq : 1 ≤ q) :
    inducedCohomologyMap n K hK_ge q = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  apply LinearMap.ext
  intro x
  change inducedCohomologyMap n K hK_ge (m + 1) x = 0
  have hsub : ∀ y : RelCohomology n K hK_ge (PrincipalSeries n) le_rfl (principalLieAct n) (fun _ _ => rfl) (m + 1),
      y = 0 := by
    intro y
    refine Quotient.inductionOn' y fun z => ?_
    change Submodule.Quotient.mk z = 0
    rw [Submodule.Quotient.mk_eq_zero]
    rcases z.property with ⟨ω, hω, hEq⟩
    obtain ⟨ξ, hξ⟩ := relCocycle_is_coboundary hn K hK_ge hK_le m ω hω
    exact ⟨ω, ⟨ξ, hξ⟩, hEq⟩
  exact hsub (inducedCohomologyMap n K hK_ge (m + 1) x)

end MO436220Proof

theorem OMA.solution : type_of% @OMA.S_mo_436220.main := by
  intro n hn
  have hq : 1 ≤ n ^ 2 := by nlinarith
  exact ⟨MO436220Proof.inducedCohomologyMap_eq_zero hn (OMA.S_mo_436220.soRpos n) le_rfl
      (fun _ h => h.2) (n ^ 2) hq,
    MO436220Proof.inducedCohomologyMap_eq_zero hn (OMA.S_mo_436220.oRpos n)
      (fun _ h => h.2) le_rfl (n ^ 2) hq⟩
