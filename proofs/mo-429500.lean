import OMAStatements.S_mo_429500

/-!
Complete proof of MathOverflow 429500 (Growth rate of poly-ℤ groups).

Sections:
1. Word balls, polynomial growth, and exponential growth (quasi-isometry invariance,
   mutual exclusivity, inheritance under surjections, injective homs, and normal
   finite-index subgroups).
2. Kronecker characterization of quasi-unipotent matrices in GL(m, ℤ):
   all roots of unity ↔ all eigenvalues on the unit circle ↔ (M^r - I)^m = 0.
3. Exponential growth of ℤ^m ⋊_M ℤ when M ∈ GL(m, ℤ) is not quasi-unipotent.
4. Polynomial growth of every finitely generated nilpotent group via a weighted
   commutator collector.
5. Subgroup-Noetherianity (all subgroups f.g.) of poly-ℤ groups and Fitting's theorem.
6. Hall-Kaloujnine unipotency lifting on lower central quotients and virtual nilpotency
   of G_k ⋊_φ ℤ.
7. Main induction for poly-ℤ towers and the special case ℤ^m ⋊_M ℤ.
8. Explicit 4-factor counterexample refuting the naive full-abelianization criterion.
-/

open OMA.S_mo_429500
open scoped Matrix commutatorElement

namespace Mo429500Proof

lemma group_fg_iff_finset {G : Type} [Group G] :
    Group.FG G ↔ ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ :=
  ⟨fun h => h.out, fun ⟨S, hS⟩ => ⟨⟨S, hS⟩⟩⟩

/-! ### Section 1: Word balls, polynomial growth, and exponential growth -/

section WordBalls

variable {G H : Type} [Group G] [Group H]

lemma one_mem_wordBall (S : Finset G) : ∀ r : ℕ, (1 : G) ∈ wordBall S r
  | 0 => by simp [wordBall]
  | r + 1 => by
    classical
    unfold wordBall
    exact Finset.mem_union_left _ (one_mem_wordBall S r)

lemma wordBall_subset_succ (S : Finset G) (r : ℕ) : wordBall S r ⊆ wordBall S (r + 1) := by
  classical
  intro x hx
  unfold wordBall
  exact Finset.mem_union_left _ hx

lemma wordBall_mono (S : Finset G) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    wordBall S r₁ ⊆ wordBall S r₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (wordBall_subset_succ S _)

lemma mem_wordBall_succ_of_mul {S : Finset G} {r : ℕ} {g s : G}
    (hg : g ∈ wordBall S r) (hs : s ∈ S ∨ s⁻¹ ∈ S) : g * s ∈ wordBall S (r + 1) := by
  classical
  unfold wordBall
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨g, hg, ?_⟩
  refine Finset.mem_image.mpr ⟨s, ?_, rfl⟩
  rcases hs with hs | hs
  · exact Finset.mem_union_left _ hs
  · apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨s⁻¹, hs, inv_inv s⟩

lemma mem_wordBall_one_of_mem {S : Finset G} {s : G} (hs : s ∈ S) : s ∈ wordBall S 1 := by
  simpa using mem_wordBall_succ_of_mul (one_mem_wordBall S 0) (Or.inl hs)

lemma mem_wordBall_one_of_inv_mem {S : Finset G} {s : G} (hs : s ∈ S) : s⁻¹ ∈ wordBall S 1 := by
  simpa using mem_wordBall_succ_of_mul (one_mem_wordBall S 0) (Or.inr (by simpa using hs))

lemma wordBall_mul {S : Finset G} {r₁ r₂ : ℕ} {x y : G}
    (hx : x ∈ wordBall S r₁) (hy : y ∈ wordBall S r₂) : x * y ∈ wordBall S (r₁ + r₂) := by
  induction r₂ generalizing y with
  | zero =>
    simp only [wordBall, Finset.mem_singleton] at hy
    simpa [hy] using hx
  | succ r₂ ih =>
    classical
    unfold wordBall at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact wordBall_subset_succ S (r₁ + r₂) (ih hy)
    · rcases Finset.mem_biUnion.mp hy with ⟨g, hg, hgs⟩
      rcases Finset.mem_image.mp hgs with ⟨s, hs, rfl⟩
      rw [← mul_assoc]
      have hxs : s ∈ S ∨ s⁻¹ ∈ S := by
        rcases Finset.mem_union.mp hs with hs | hs
        · exact Or.inl hs
        · rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          exact Or.inr (by simpa using ht)
      exact mem_wordBall_succ_of_mul (ih hg) hxs

lemma wordBall_inv {S : Finset G} {r : ℕ} {x : G} (hx : x ∈ wordBall S r) :
    x⁻¹ ∈ wordBall S r := by
  induction r generalizing x with
  | zero =>
    simp only [wordBall, Finset.mem_singleton] at hx
    simp [wordBall, hx]
  | succ r ih =>
    classical
    unfold wordBall at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact wordBall_subset_succ S r (ih hx)
    · rcases Finset.mem_biUnion.mp hx with ⟨g, hg, hgs⟩
      rcases Finset.mem_image.mp hgs with ⟨s, hs, rfl⟩
      rw [mul_inv_rev]
      have hs1 : s⁻¹ ∈ wordBall S 1 := by
        rcases Finset.mem_union.mp hs with hs | hs
        · exact mem_wordBall_one_of_inv_mem hs
        · rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          simpa using mem_wordBall_one_of_mem ht
      have hmul := wordBall_mul hs1 (ih hg)
      rwa [add_comm] at hmul

lemma wordBall_pow_of_mem {S : Finset G} {x : G} {m : ℕ} (hx : x ∈ wordBall S m) :
    ∀ n : ℕ, x ^ n ∈ wordBall S (m * n)
  | 0 => by simpa using one_mem_wordBall S 0
  | n + 1 => by
    rw [pow_succ, mul_add, mul_one]
    exact wordBall_mul (wordBall_pow_of_mem hx n) hx

lemma wordBall_zpow_of_mem {S : Finset G} {x : G} {m : ℕ} (hx : x ∈ wordBall S m) (k : ℤ) :
    x ^ k ∈ wordBall S (m * k.natAbs) := by
  cases k with
  | ofNat n =>
    simpa using wordBall_pow_of_mem hx n
  | negSucc n =>
    rw [zpow_negSucc]
    exact wordBall_inv (by simpa using wordBall_pow_of_mem hx (n + 1))

lemma mem_closure_iff_exists_wordBall (S : Finset G) (x : G) :
    x ∈ Subgroup.closure (S : Set G) ↔ ∃ r : ℕ, x ∈ wordBall S r := by
  constructor
  · intro hx
    refine Subgroup.closure_induction (p := fun y _ => ∃ r, y ∈ wordBall S r) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact ⟨1, mem_wordBall_one_of_mem (Finset.mem_coe.mp hy)⟩
    · exact ⟨0, one_mem_wordBall S 0⟩
    · rintro y z _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
      exact ⟨r₁ + r₂, wordBall_mul hr₁ hr₂⟩
    · rintro y _ ⟨r, hr⟩
      exact ⟨r, wordBall_inv hr⟩
  · rintro ⟨r, hr⟩
    induction r generalizing x with
    | zero =>
      simp only [wordBall, Finset.mem_singleton] at hr
      rw [hr]
      exact one_mem _
    | succ r ih =>
      classical
      unfold wordBall at hr
      rcases Finset.mem_union.mp hr with hr | hr
      · exact ih x hr
      · rcases Finset.mem_biUnion.mp hr with ⟨g, hg, hgs⟩
        rcases Finset.mem_image.mp hgs with ⟨s, hs, rfl⟩
        refine mul_mem (ih g hg) ?_
        rcases Finset.mem_union.mp hs with hs | hs
        · exact Subgroup.subset_closure (Finset.mem_coe.mpr hs)
        · rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          exact inv_mem (Subgroup.subset_closure (Finset.mem_coe.mpr ht))

lemma wordBall_subset_of_subset_wordBall {S₁ S₂ : Finset G} {M : ℕ}
    (h : ∀ s ∈ S₁, s ∈ wordBall S₂ M) : ∀ r : ℕ, wordBall S₁ r ⊆ wordBall S₂ (M * r)
  | 0 => by
    intro x hx
    simp only [wordBall, Finset.mem_singleton] at hx
    simpa [hx] using one_mem_wordBall S₂ 0
  | r + 1 => by
    intro x hx
    classical
    unfold wordBall at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact wordBall_mono S₂ (Nat.mul_le_mul_left M (Nat.le_succ r))
        (wordBall_subset_of_subset_wordBall h r hx)
    · rcases Finset.mem_biUnion.mp hx with ⟨g, hg, hgs⟩
      rcases Finset.mem_image.mp hgs with ⟨s, hs, rfl⟩
      have hg' : g ∈ wordBall S₂ (M * r) := wordBall_subset_of_subset_wordBall h r hg
      have hs' : s ∈ wordBall S₂ M := by
        rcases Finset.mem_union.mp hs with hs | hs
        · exact h s hs
        · rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
          exact wordBall_inv (h t ht)
      rw [mul_add, mul_one]
      exact wordBall_mul hg' hs'

lemma exists_wordBall_subset_of_closure_eq_top (S₁ : Finset G) {S₂ : Finset G}
    (h₂ : Subgroup.closure (S₂ : Set G) = ⊤) :
    ∃ M : ℕ, 0 < M ∧ ∀ r : ℕ, wordBall S₁ r ⊆ wordBall S₂ (M * r) := by
  classical
  have hall : ∀ s ∈ S₁, ∃ r : ℕ, s ∈ wordBall S₂ r := fun s _ =>
    (mem_closure_iff_exists_wordBall S₂ s).mp (by rw [h₂]; trivial)
  choose f hf using hall
  let M := max 1 (S₁.attach.sup fun s => f s.1 s.2)
  refine ⟨M, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  apply wordBall_subset_of_subset_wordBall
  intro s hs
  have hle : f s hs ≤ M :=
    (Finset.le_sup (f := fun t : {x // x ∈ S₁} => f t.1 t.2) (Finset.mem_attach S₁ ⟨s, hs⟩)).trans
      (le_max_right _ _)
  exact wordBall_mono S₂ hle (hf s hs)

lemma wordBall_image_subset (f : G →* H) (S : Finset G) :
    ∀ r : ℕ, wordBall (letI := Classical.decEq H; S.image f) r ⊆
      (letI := Classical.decEq H; (wordBall S r).image f)
  | 0 => by
    classical
    intro y hy
    simp only [wordBall, Finset.mem_singleton] at hy
    subst hy
    exact Finset.mem_image.mpr ⟨1, one_mem_wordBall S 0, map_one f⟩
  | r + 1 => by
    classical
    intro y hy
    unfold wordBall at hy
    rcases Finset.mem_union.mp hy with hy | hy
    · have hih := wordBall_image_subset f S r hy
      rcases Finset.mem_image.mp hih with ⟨g, hg, rfl⟩
      exact Finset.mem_image.mpr ⟨g, wordBall_subset_succ S r hg, rfl⟩
    · rcases Finset.mem_biUnion.mp hy with ⟨y₁, hy₁, hy₂⟩
      rcases Finset.mem_image.mp hy₂ with ⟨t, ht, rfl⟩
      have hy₁' := wordBall_image_subset f S r hy₁
      rcases Finset.mem_image.mp hy₁' with ⟨g, hg, rfl⟩
      rcases Finset.mem_union.mp ht with ht | ht
      · rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
        exact Finset.mem_image.mpr
          ⟨g * s, mem_wordBall_succ_of_mul hg (Or.inl hs), map_mul f g s⟩
      · rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
        refine Finset.mem_image.mpr
          ⟨g * s⁻¹, mem_wordBall_succ_of_mul hg (Or.inr (by simpa using hs)), ?_⟩
        rw [map_mul, map_inv]

lemma wordBall_image_eq_of_injective (f : G →* H) (S : Finset G) (r : ℕ) :
    (letI := Classical.decEq H; (wordBall S r).image f) ⊆
      wordBall (letI := Classical.decEq H; S.image f) r := by
  classical
  induction r with
  | zero =>
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [wordBall, Finset.mem_singleton] at hx
    simp [wordBall, hx]
  | succ r ih =>
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    unfold wordBall at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact wordBall_subset_succ _ r (ih (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    · rcases Finset.mem_biUnion.mp hx with ⟨g, hg, hgs⟩
      rcases Finset.mem_image.mp hgs with ⟨s, hs, rfl⟩
      rw [map_mul]
      refine mem_wordBall_succ_of_mul (ih (Finset.mem_image.mpr ⟨g, hg, rfl⟩)) ?_
      rcases Finset.mem_union.mp hs with hs | hs
      · exact Or.inl (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
      · rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
        exact Or.inr (by rw [← map_inv, inv_inv]; exact Finset.mem_image.mpr ⟨t, ht, rfl⟩)

lemma hasExponentialGrowth_forall_gen (hG : HasExponentialGrowth G)
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, 2 ^ L ≤ (wordBall S (K * L)).card := by
  rcases hG with ⟨S₀, _, K₀, hK₀, hbound⟩
  rcases exists_wordBall_subset_of_closure_eq_top S₀ hS with ⟨M, hM, hsub⟩
  refine ⟨M * K₀, Nat.mul_pos hM hK₀, fun L => ?_⟩
  calc
    2 ^ L ≤ (wordBall S₀ (K₀ * L)).card := hbound L
    _ ≤ (wordBall S (M * (K₀ * L))).card := Finset.card_le_card (hsub (K₀ * L))
    _ = (wordBall S (M * K₀ * L)).card := by rw [mul_assoc]

lemma exists_lt_two_pow (C d K : ℕ) : ∃ L : ℕ, C * (K * L + 1) ^ d < 2 ^ L := by
  have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ d) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  set A : ℝ := (C : ℝ) * ((K + 1 : ℕ) : ℝ) ^ d + 1
  have hApos : 0 < A := by positivity
  have hinv_pos : 0 < (1 : ℝ) / A := one_div_pos.mpr hApos
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((n : ℝ) ^ d) / (2 : ℝ) ^ n < 1 / A :=
    (tendsto_order.mp htend).2 (1 / A) hinv_pos
  rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
  let L := max N 1
  have hL1 : 1 ≤ L := le_max_right N 1
  have hlt := hN L (le_max_left N 1)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have h1 : A * (L : ℝ) ^ d < (2 : ℝ) ^ L := by
    have hmul := (div_lt_iff₀ h2pos).mp hlt
    have hmul2 : A * ((L : ℝ) ^ d) < A * ((1 / A) * (2 : ℝ) ^ L) :=
      mul_lt_mul_of_pos_left hmul hApos
    have hsimp : A * ((1 / A) * (2 : ℝ) ^ L) = (2 : ℝ) ^ L := by
      field_simp [hApos.ne']
    linarith
  have h2 : (C : ℝ) * ((K * L + 1 : ℕ) : ℝ) ^ d ≤ A * (L : ℝ) ^ d := by
    have hKL : K * L + 1 ≤ (K + 1) * L := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left hL1 (K * L)
    have hKL_r : ((K * L + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (L : ℝ) := by
      exact_mod_cast hKL
    have hpow : ((K * L + 1 : ℕ) : ℝ) ^ d ≤ ((K + 1 : ℕ) : ℝ) ^ d * (L : ℝ) ^ d := by
      calc
        ((K * L + 1 : ℕ) : ℝ) ^ d ≤ (((K + 1 : ℕ) : ℝ) * (L : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) hKL_r d
        _ = ((K + 1 : ℕ) : ℝ) ^ d * (L : ℝ) ^ d := mul_pow _ _ _
    have hCnn : (0 : ℝ) ≤ C := by positivity
    calc
      (C : ℝ) * ((K * L + 1 : ℕ) : ℝ) ^ d
          ≤ (C : ℝ) * (((K + 1 : ℕ) : ℝ) ^ d * (L : ℝ) ^ d) :=
            mul_le_mul_of_nonneg_left hpow hCnn
      _ = ((C : ℝ) * ((K + 1 : ℕ) : ℝ) ^ d) * (L : ℝ) ^ d := by ring
      _ ≤ A * (L : ℝ) ^ d := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [A]
            linarith
  refine ⟨L, ?_⟩
  have hfinal : ((C * (K * L + 1) ^ d : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by
    push_cast at h2 ⊢
    linarith
  exact_mod_cast hfinal

lemma not_hasPolynomialGrowth_of_hasExponentialGrowth (hE : HasExponentialGrowth G) :
    ¬ HasPolynomialGrowth G := by
  intro hP
  rcases hP with ⟨S, hS, C, d, hbound⟩
  rcases hasExponentialGrowth_forall_gen hE S hS with ⟨K, _, hexp⟩
  rcases exists_lt_two_pow C d K with ⟨L, hL⟩
  have h1 := hexp L
  have h2 := hbound (K * L)
  omega

lemma hasPolynomialGrowth_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (hG : HasPolynomialGrowth G) : HasPolynomialGrowth H := by
  classical
  rcases hG with ⟨S, hS, C, d, hbound⟩
  refine ⟨S.image f, ?_, C, d, fun r => ?_⟩
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective f hf]
  · calc
      (wordBall (S.image f) r).card ≤ ((wordBall S r).image f).card :=
        Finset.card_le_card (wordBall_image_subset f S r)
      _ ≤ (wordBall S r).card := Finset.card_image_le
      _ ≤ C * (r + 1) ^ d := hbound r

lemma hasExponentialGrowth_of_surjective_fg {f : G →* H} (hf : Function.Surjective f)
    [Group.FG G] (hH : HasExponentialGrowth H) : HasExponentialGrowth G := by
  classical
  obtain ⟨S, hS⟩ := group_fg_iff_finset.mp (inferInstance : Group.FG G)
  have hS_im : Subgroup.closure ((S.image f : Finset H) : Set H) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective f hf]
  rcases hasExponentialGrowth_forall_gen hH (S.image f) hS_im with ⟨K, hK, hbound⟩
  refine ⟨S, hS, K, hK, fun L => ?_⟩
  calc
    2 ^ L ≤ (wordBall (S.image f) (K * L)).card := hbound L
    _ ≤ ((wordBall S (K * L)).image f).card :=
      Finset.card_le_card (wordBall_image_subset f S (K * L))
    _ ≤ (wordBall S (K * L)).card := Finset.card_image_le

lemma hasExponentialGrowth_of_injective_fg {f : G →* H} (hf : Function.Injective f)
    [Group.FG H] (hG : HasExponentialGrowth G) : HasExponentialGrowth H := by
  classical
  rcases hG with ⟨S₁, hS₁, K, hK, hbound⟩
  obtain ⟨S₂, hS₂⟩ := group_fg_iff_finset.mp (inferInstance : Group.FG H)
  let S := S₂ ∪ S₁.image f
  have hS : Subgroup.closure (S : Set H) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hS₂]
    exact Subgroup.closure_mono (by simp [S])
  refine ⟨S, hS, K, hK, fun L => ?_⟩
  have hsub1 : (wordBall S₁ (K * L)).image f ⊆ wordBall (S₁.image f) (K * L) :=
    wordBall_image_eq_of_injective f S₁ (K * L)
  have hsub2 : wordBall (S₁.image f) (K * L) ⊆ wordBall S (K * L) := by
    have h1 : ∀ s ∈ S₁.image f, s ∈ wordBall S 1 := fun s hs =>
      mem_wordBall_one_of_mem (Finset.mem_union_right _ hs)
    simpa [one_mul] using wordBall_subset_of_subset_wordBall h1 (K * L)
  calc
    2 ^ L ≤ (wordBall S₁ (K * L)).card := hbound L
    _ = ((wordBall S₁ (K * L)).image f).card := (Finset.card_image_of_injective _ hf).symm
    _ ≤ (wordBall S (K * L)).card := Finset.card_le_card (hsub1.trans hsub2)

lemma hasPolynomialGrowth_of_mulEquiv (e : G ≃* H) :
    HasPolynomialGrowth G ↔ HasPolynomialGrowth H :=
  ⟨hasPolynomialGrowth_of_surjective (f := (e : G →* H)) e.surjective,
   hasPolynomialGrowth_of_surjective (f := (e.symm : H →* G)) e.symm.surjective⟩

lemma hasExponentialGrowth_of_mulEquiv (e : G ≃* H) :
    HasExponentialGrowth G ↔ HasExponentialGrowth H := by
  constructor
  · intro hG
    rcases hG with ⟨S, hS, K, hK, hbound⟩
    have : Group.FG G := group_fg_iff_finset.mpr ⟨S, hS⟩
    have : Group.FG H := Group.fg_of_surjective (f := (e : G →* H)) e.surjective
    exact hasExponentialGrowth_of_injective_fg (f := (e : G →* H)) e.injective ⟨S, hS, K, hK, hbound⟩
  · intro hH
    rcases hH with ⟨S, hS, K, hK, hbound⟩
    have : Group.FG H := group_fg_iff_finset.mpr ⟨S, hS⟩
    have : Group.FG G := Group.fg_of_surjective (f := (e.symm : H →* G)) e.symm.surjective
    exact hasExponentialGrowth_of_injective_fg (f := (e.symm : H →* G)) e.symm.injective ⟨S, hS, K, hK, hbound⟩

lemma hasPolynomialGrowth_of_normal_finiteIndex {N : Subgroup G} [N.Normal] [N.FiniteIndex]
    (hN : HasPolynomialGrowth N) : HasPolynomialGrowth G := by
  classical
  rcases hN with ⟨S_N, hS_N, C, d, hbound⟩
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  have hrep : ∀ q : G ⧸ N, ∃ g : G, QuotientGroup.mk g = q := QuotientGroup.mk_surjective
  choose rep hrep_spec using hrep
  let R₀ : Finset G := {1} ∪ Finset.univ.image rep
  let R : Finset G := R₀ ∪ R₀.image Inv.inv
  have honeR : (1 : G) ∈ R := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 1))
  have hR_inv : ∀ r ∈ R, r⁻¹ ∈ R := by
    intro r hr
    rcases Finset.mem_union.mp hr with hr | hr
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
    · rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hx
  have hR_cover : ∀ g : G, ∃ r ∈ R, g * r⁻¹ ∈ N := by
    intro g
    let r := rep (QuotientGroup.mk g)
    have hrR : r ∈ R :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
    have hq : QuotientGroup.mk r = QuotientGroup.mk g := hrep_spec (QuotientGroup.mk g)
    have hmem : r⁻¹ * g ∈ N := QuotientGroup.eq.mp hq
    have hmem' : g * r⁻¹ ∈ N := by
      have := Subgroup.Normal.conj_mem inferInstance (r⁻¹ * g) hmem r
      simpa [mul_assoc] using this
    exact ⟨r, hrR, hmem'⟩
  have hconj : ∀ r ∈ R, ∀ s ∈ S_N ∪ S_N.image Inv.inv,
      ∃ m : ℕ, (⟨r * s.1 * r⁻¹, Subgroup.Normal.conj_mem inferInstance s.1 s.2 r⟩ : N) ∈ wordBall S_N m := by
    intro r _ s _
    exact (mem_closure_iff_exists_wordBall S_N _).mp (by rw [hS_N]; trivial)
  choose mConj hmConj using hconj
  have hcoc : ∀ r₁ ∈ R, ∀ r₂ ∈ R, ∃ r₃ ∈ R, ∃ h : N,
      r₁ * r₂ = h.1 * r₃ ∧ ∃ m : ℕ, h ∈ wordBall S_N m := by
    intro r₁ _ r₂ _
    rcases hR_cover (r₁ * r₂) with ⟨r₃, hr₃, hmem⟩
    rcases (mem_closure_iff_exists_wordBall S_N ⟨r₁ * r₂ * r₃⁻¹, hmem⟩).mp
      (by rw [hS_N]; trivial) with ⟨m, hm⟩
    exact ⟨r₃, hr₃, ⟨r₁ * r₂ * r₃⁻¹, hmem⟩, by simp [mul_assoc], m, hm⟩
  choose rCoc hrCoc hCoc hhCoc mCoc hmCoc using hcoc
  let M1 := R.attach.sup fun r => (S_N ∪ S_N.image Inv.inv).attach.sup fun s => mConj r.1 r.2 s.1 s.2
  let M2 := R.attach.sup fun r₁ => R.attach.sup fun r₂ => mCoc r₁.1 r₁.2 r₂.1 r₂.2
  let M := max 1 (max M1 M2)
  have hM1 : 1 ≤ M := le_max_left _ _
  let S_G : Finset G := S_N.image N.subtype ∪ R
  have hS_G : Subgroup.closure (S_G : Set G) = ⊤ := by
    apply eq_top_iff.mpr
    intro g _
    rcases hR_cover g with ⟨r, hr, hmem⟩
    have h1 : (⟨g * r⁻¹, hmem⟩ : N) ∈ Subgroup.closure (S_N : Set N) := by rw [hS_N]; trivial
    have h2 : g * r⁻¹ ∈ Subgroup.closure (S_G : Set G) := by
      have hmap : Subgroup.map N.subtype (Subgroup.closure (S_N : Set N)) =
          Subgroup.closure ((S_N.image N.subtype : Finset G) : Set G) := by
        rw [Finset.coe_image, MonoidHom.map_closure]
      have hmem2 : g * r⁻¹ ∈ Subgroup.closure ((S_N.image N.subtype : Finset G) : Set G) := by
        rw [← hmap]
        exact ⟨⟨g * r⁻¹, hmem⟩, h1, rfl⟩
      exact Subgroup.closure_mono (by simp [S_G]) hmem2
    have h3 : r ∈ Subgroup.closure (S_G : Set G) :=
      Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ hr))
    simpa [mul_assoc] using mul_mem h2 h3
  have hdecomp : ∀ n : ℕ, ∀ g ∈ wordBall S_G n,
      ∃ h : N, h ∈ wordBall S_N (M * n) ∧ ∃ r ∈ R, g = h.1 * r := by
    intro n
    induction n with
    | zero =>
      intro g hg
      simp only [wordBall, Finset.mem_singleton] at hg
      subst hg
      exact ⟨1, one_mem_wordBall S_N 0, 1, honeR, by simp⟩
    | succ n ih =>
      intro g hg
      unfold wordBall at hg
      rcases Finset.mem_union.mp hg with hg | hg
      · rcases ih g hg with ⟨h, hh, r, hr, rfl⟩
        exact ⟨h, wordBall_mono S_N (Nat.mul_le_mul_left M (Nat.le_succ n)) hh, r, hr, rfl⟩
      · rcases Finset.mem_biUnion.mp hg with ⟨g₀, hg₀, hgs⟩
        rcases Finset.mem_image.mp hgs with ⟨x, hx, rfl⟩
        rcases ih g₀ hg₀ with ⟨h, hh, r, hr, rfl⟩
        have hx_cases : (∃ s : N, s ∈ S_N ∪ S_N.image Inv.inv ∧ x = s.1) ∨ x ∈ R := by
          rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_union.mp hx with hx | hx
            · rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
              exact Or.inl ⟨s, Finset.mem_union_left _ hs, rfl⟩
            · exact Or.inr hx
          · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
            rcases Finset.mem_union.mp hy with hy | hy
            · rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
              exact Or.inl ⟨s⁻¹, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩), rfl⟩
            · exact Or.inr (hR_inv y hy)
        rcases hx_cases with ⟨s, hs, rfl⟩ | hxR
        · let c : N := ⟨r * s.1 * r⁻¹, Subgroup.Normal.conj_mem inferInstance s.1 s.2 r⟩
          have hc_le : mConj r hr s hs ≤ M := by
            have h1 : mConj r hr s hs ≤ M1 :=
              (Finset.le_sup (f := fun t : {u // u ∈ S_N ∪ S_N.image Inv.inv} => mConj r hr t.1 t.2)
                (Finset.mem_attach _ ⟨s, hs⟩)).trans
                (Finset.le_sup (f := fun q : {u // u ∈ R} =>
                  (S_N ∪ S_N.image Inv.inv).attach.sup fun t => mConj q.1 q.2 t.1 t.2)
                  (Finset.mem_attach _ ⟨r, hr⟩))
            exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
          have hc_mem : c ∈ wordBall S_N M := wordBall_mono S_N hc_le (hmConj r hr s hs)
          refine ⟨h * c, ?_, r, hr, ?_⟩
          · rw [mul_add, mul_one]
            exact wordBall_mul hh hc_mem
          · simp [c, mul_assoc]
        · let c : N := hCoc r hr x hxR
          have hc_le : mCoc r hr x hxR ≤ M := by
            have h1 : mCoc r hr x hxR ≤ M2 :=
              (Finset.le_sup (f := fun q₂ : {u // u ∈ R} => mCoc r hr q₂.1 q₂.2)
                (Finset.mem_attach _ ⟨x, hxR⟩)).trans
                (Finset.le_sup (f := fun q₁ : {u // u ∈ R} =>
                  R.attach.sup fun q₂ => mCoc q₁.1 q₁.2 q₂.1 q₂.2)
                  (Finset.mem_attach _ ⟨r, hr⟩))
            exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
          have hc_mem : c ∈ wordBall S_N M := wordBall_mono S_N hc_le (hmCoc r hr x hxR)
          refine ⟨h * c, ?_, rCoc r hr x hxR, hrCoc r hr x hxR, ?_⟩
          · rw [mul_add, mul_one]
            exact wordBall_mul hh hc_mem
          · have hrx := hhCoc r hr x hxR
            calc
              h.1 * r * x = h.1 * (r * x) := mul_assoc _ _ _
              _ = h.1 * (c.1 * rCoc r hr x hxR) := by rw [hrx]
              _ = (h * c).1 * rCoc r hr x hxR := by simp [mul_assoc]
  refine ⟨S_G, hS_G, R.card * C * M ^ d, d, fun n => ?_⟩
  have hsub : wordBall S_G n ⊆ (wordBall S_N (M * n) ×ˢ R).image (fun p => p.1.1 * p.2) := by
    intro g hg
    rcases hdecomp n g hg with ⟨h, hh, r, hr, rfl⟩
    exact Finset.mem_image.mpr ⟨(h, r), Finset.mem_product.mpr ⟨hh, hr⟩, rfl⟩
  have hcard1 : (wordBall S_G n).card ≤ (wordBall S_N (M * n)).card * R.card := by
    calc
      (wordBall S_G n).card ≤ ((wordBall S_N (M * n) ×ˢ R).image (fun p => p.1.1 * p.2)).card :=
        Finset.card_le_card hsub
      _ ≤ (wordBall S_N (M * n) ×ˢ R).card := Finset.card_image_le
      _ = (wordBall S_N (M * n)).card * R.card := Finset.card_product _ _
  have hMn : M * n + 1 ≤ M * (n + 1) := by
    rw [mul_add, mul_one]
    exact Nat.add_le_add_left hM1 (M * n)
  calc
    (wordBall S_G n).card ≤ (wordBall S_N (M * n)).card * R.card := hcard1
    _ ≤ (C * (M * n + 1) ^ d) * R.card := Nat.mul_le_mul_right _ (hbound (M * n))
    _ ≤ (C * (M * (n + 1)) ^ d) * R.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hMn d))
    _ = R.card * C * M ^ d * (n + 1) ^ d := by rw [mul_pow]; ring

end WordBalls

/-! ### Section 2: Kronecker characterization of quasi-unipotent matrices in GL(m, ℤ) -/

section Kronecker

lemma norm_eq_one_of_pow_eq_one {μ : ℂ} {r : ℕ} (hr : 0 < r) (hμ : μ ^ r = 1) : ‖μ‖ = 1 := by
  have h1 : ‖μ‖ ^ r = 1 := by
    rw [← norm_pow, hμ, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖μ‖ ^ r < 1 ^ r := pow_lt_pow_left₀ hlt (norm_nonneg μ) hr.ne'
    simp [h1] at this
  · have : (1 : ℝ) ^ r < ‖μ‖ ^ r := pow_lt_pow_left₀ hgt zero_le_one hr.ne'
    simp [h1] at this

lemma isQuasiUnipotentMatrix_iff_norm_eq_one {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    IsQuasiUnipotentMatrix M ↔
      ∀ μ : ℂ, (M.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ → ‖μ‖ = 1 := by
  constructor
  · intro h μ hμ
    rcases h μ hμ with ⟨r, hr, hpow⟩
    exact norm_eq_one_of_pow_eq_one hr hpow
  · intro hnorm μ hμ
    have hmap : (M.map (Int.cast : ℤ → ℂ)).charpoly = M.charpoly.map (Int.castRingHom ℂ) :=
      Matrix.charpoly_map M (Int.castRingHom ℂ)
    have hroot_int : Polynomial.aeval μ M.charpoly = 0 := by
      rw [hmap, Polynomial.IsRoot.def, Polynomial.eval_map] at hμ
      simpa [Polynomial.aeval_def] using hμ
    have hint_Z : IsIntegral ℤ μ := ⟨M.charpoly, M.charpoly_monic, hroot_int⟩
    have hint_Q : IsIntegral ℚ μ := hint_Z.tower_top
    let K := IntermediateField.adjoin ℚ ({μ} : Set ℂ)
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint_Q
    have : NumberField K := ⟨⟩
    let x : K := ⟨μ, IntermediateField.subset_adjoin ℚ ({μ} : Set ℂ) (Set.mem_singleton μ)⟩
    have hx_aeval : Polynomial.aeval x M.charpoly = 0 := by
      apply Subtype.ext
      have hhom : ((IntermediateField.val K : K →+* ℂ).comp (Int.castRingHom K)) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      have h1 : (IntermediateField.val K : K →+* ℂ) (Polynomial.eval₂ (Int.castRingHom K) x M.charpoly) =
          Polynomial.eval₂ ((IntermediateField.val K : K →+* ℂ).comp (Int.castRingHom K)) μ M.charpoly :=
        Polynomial.hom_eval₂ M.charpoly (Int.castRingHom K) (IntermediateField.val K : K →+* ℂ) x
      change (IntermediateField.val K : K →+* ℂ) (Polynomial.eval₂ (Int.castRingHom K) x M.charpoly) = 0
      rw [h1, hhom]
      exact hroot_int
    have hx_int : IsIntegral ℤ x := ⟨M.charpoly, M.charpoly_monic, hx_aeval⟩
    have hx_norm : ∀ φ : K →+* ℂ, ‖φ x‖ = 1 := by
      intro φ
      apply hnorm (φ x)
      rw [hmap, Polynomial.IsRoot.def, Polynomial.eval_map]
      have hhom : (φ.comp (Int.castRingHom K)) = Int.castRingHom ℂ := RingHom.ext_int _ _
      have hφ : Polynomial.eval₂ (Int.castRingHom ℂ) (φ x) M.charpoly =
          φ (Polynomial.eval₂ (Int.castRingHom K) x M.charpoly) := by
        rw [← hhom, ← Polynomial.hom_eval₂]
      rw [hφ]
      change φ (Polynomial.aeval x M.charpoly) = 0
      rw [hx_aeval, map_zero]
    rcases NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hx_int hx_norm with ⟨r, hr, hpow⟩
    refine ⟨r, hr, ?_⟩
    have := congrArg Subtype.val hpow
    simpa [x] using this

lemma end_pow_sub_smul_eq_mul_geom {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) (μ : K) (r : ℕ) :
    f ^ r - (μ ^ r) • (1 : Module.End K V) =
      (f - μ • 1) * (∑ j ∈ Finset.range r, (μ ^ (r - 1 - j)) • f ^ j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul]
    have hshift : ∑ j ∈ Finset.range r, (μ ^ (r - j)) • f ^ j =
        μ • ∑ j ∈ Finset.range r, (μ ^ (r - 1 - j)) • f ^ j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hsub : r - j = r - 1 - j + 1 := by omega
      rw [smul_smul, hsub, pow_succ']
    rw [mul_add, hshift, mul_smul_comm, ← ih, sub_mul, pow_succ', smul_mul_assoc, one_mul]
    simp only [smul_sub, smul_smul, pow_succ']
    abel

lemma isQuasiUnipotentMatrix_iff_pow_sub_one_pow_eq_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    IsQuasiUnipotentMatrix M ↔ ∃ r : ℕ, 0 < r ∧ (M ^ r - 1) ^ m = 0 := by
  let MC : Matrix (Fin m) (Fin m) ℂ := M.map (Int.cast : ℤ → ℂ)
  let f : Module.End ℂ (Fin m → ℂ) := Matrix.toLin' MC
  have hchar : f.charpoly = MC.charpoly := Matrix.charpoly_toLin' MC
  have htoLin_pow_sub : ∀ r : ℕ,
      Matrix.toLin' (((M ^ r - 1) ^ m).map (Int.cast : ℤ → ℂ)) = (f ^ r - 1) ^ m := by
    intro r
    have hmap : (((M ^ r - 1) ^ m).map (Int.cast : ℤ → ℂ)) = (MC ^ r - 1) ^ m := by
      let φ : Matrix (Fin m) (Fin m) ℤ →+* Matrix (Fin m) (Fin m) ℂ :=
        (Int.castRingHom ℂ).mapMatrix
      change φ ((M ^ r - 1) ^ m) = (φ M ^ r - 1) ^ m
      rw [map_pow, map_sub, map_pow, map_one]
    rw [hmap]
    change Matrix.toLinAlgEquiv' ((MC ^ r - 1) ^ m) = (Matrix.toLinAlgEquiv' MC ^ r - 1) ^ m
    rw [map_pow, map_sub, map_pow, map_one]
  constructor
  · intro hq
    classical
    have hroots : ∀ μ ∈ MC.charpoly.roots.toFinset, ∃ r : ℕ, 0 < r ∧ μ ^ r = 1 := by
      intro μ hμ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (MC.charpoly_monic.ne_zero)] at hμ
      exact hq μ hμ
    choose ord hord_pos hord_pow using hroots
    let r : ℕ := ∏ μ ∈ MC.charpoly.roots.toFinset.attach, ord μ.1 μ.2
    have hr_pos : 0 < r := Finset.prod_pos fun μ _ => hord_pos μ.1 μ.2
    have hroot_pow : ∀ μ : ℂ, MC.charpoly.IsRoot μ → μ ^ r = 1 := by
      intro μ hμ
      have hmem : μ ∈ MC.charpoly.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots MC.charpoly_monic.ne_zero).mpr hμ)
      have hdvd : ord μ hmem ∣ r :=
        Finset.dvd_prod_of_mem (fun x : {y // y ∈ MC.charpoly.roots.toFinset} => ord x.1 x.2)
          (Finset.mem_attach _ ⟨μ, hmem⟩)
      rcases hdvd with ⟨k, hk⟩
      rw [hk, pow_mul, hord_pow μ hmem, one_pow]
    have hEnd_zero : (f ^ r - 1) ^ m = 0 := by
      apply LinearMap.ext
      intro v
      have hv_top : v ∈ ⨆ μ : ℂ, f.maxGenEigenspace μ := by
        rw [Module.End.iSup_maxGenEigenspace_eq_top f]
        trivial
      have hle : (⨆ μ : ℂ, f.maxGenEigenspace μ) ≤ LinearMap.ker ((f ^ r - 1) ^ m) := by
        refine iSup_le fun μ => ?_
        intro x hx
        rw [LinearMap.mem_ker]
        by_cases hx0 : x = 0
        · simp [hx0]
        · have hex_k : ∃ k : ℕ, ((f - μ • 1) ^ k) x = 0 :=
            (Module.End.mem_maxGenEigenspace f μ x).mp hx
          let k₀ := Nat.find hex_k
          have hk₀_spec : ((f - μ • 1) ^ k₀) x = 0 := Nat.find_spec hex_k
          have hk₀_ne : k₀ ≠ 0 := by
            intro h0
            rw [h0] at hk₀_spec
            exact hx0 (by simpa using hk₀_spec)
          let y := ((f - μ • 1) ^ (k₀ - 1)) x
          have hy_ne : y ≠ 0 := Nat.find_min hex_k (Nat.pred_lt hk₀_ne)
          have hy_eig : f y = μ • y := by
            have h1 : (f - μ • 1) y = 0 := by
              have hstep : ((f - μ • 1) ^ k₀) x = (f - μ • 1) y := by
                have hk : k₀ = (k₀ - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀_ne)).symm
                conv_lhs => rw [hk, pow_succ']
                rfl
              rw [← hstep, hk₀_spec]
            exact sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using h1)
          have heig : f.HasEigenvalue μ :=
            Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hy_eig, hy_ne⟩
          have hroot : MC.charpoly.IsRoot μ := by
            rw [← hchar]
            exact (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mp heig
          have hμr : μ ^ r = 1 := hroot_pow μ hroot
          have hfin : Module.finrank ℂ (Fin m → ℂ) = m := by simp
          have hx_zero : ((f - μ • 1) ^ m) x = 0 := by
            rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, hfin] at hx
            exact LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp hx)
          let g : Module.End ℂ (Fin m → ℂ) :=
            ∑ j ∈ Finset.range r, (μ ^ (r - 1 - j)) • f ^ j
          have hfac : f ^ r - 1 = (f - μ • 1) * g := by
            have := end_pow_sub_smul_eq_mul_geom f μ r
            rwa [hμr, one_smul] at this
          have hcomm : Commute (f - μ • 1) g := by
            dsimp [g]
            refine Commute.sum_right _ _ _ fun j _ => ?_
            refine Commute.smul_right ?_ _
            exact (Commute.sub_left (Commute.refl f) (Commute.smul_left (Commute.one_left f) μ)).pow_right j
          rw [hfac, hcomm.mul_pow, ((hcomm.pow_left m).pow_right m).eq, Module.End.mul_apply, hx_zero, map_zero]
      exact hle hv_top
    refine ⟨r, hr_pos, ?_⟩
    have hMC_eq : ((M ^ r - 1) ^ m).map (Int.cast : ℤ → ℂ) = 0 := by
      apply Matrix.toLinAlgEquiv'.injective
      change Matrix.toLin' (((M ^ r - 1) ^ m).map (Int.cast : ℤ → ℂ)) = Matrix.toLin' 0
      rw [htoLin_pow_sub r, hEnd_zero, map_zero]
    ext i j
    have hij := congrFun (congrFun hMC_eq i) j
    simpa using hij
  · rintro ⟨r, hr, hpow0⟩ μ hμ
    have heig : f.HasEigenvalue μ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr (hchar.symm ▸ hμ)
    rcases heig.exists_hasEigenvector with ⟨v, hv_eig, hv_ne⟩
    have hfv : f v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
    have hpow_v : ∀ k : ℕ, (f ^ k) v = μ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hfv, smul_smul, mul_comm, pow_succ']
    have hsub_v : (f ^ r - 1) v = (μ ^ r - 1) • v := by
      simp [LinearMap.sub_apply, hpow_v r, sub_smul]
    have hsub_pow : ∀ k : ℕ, ((f ^ r - 1) ^ k) v = (μ ^ r - 1) ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hsub_v, smul_smul, mul_comm, pow_succ']
    have hEnd_zero : (f ^ r - 1) ^ m = 0 := by
      have hmz : ((M ^ r - 1) ^ m).map (Int.cast : ℤ → ℂ) = 0 := by
        rw [hpow0]
        ext i j
        simp
      rw [← htoLin_pow_sub r, hmz, map_zero]
    have h0 : (μ ^ r - 1) ^ m • v = 0 := by
      rw [← hsub_pow m, hEnd_zero]
      rfl
    have hsc : (μ ^ r - 1) ^ m = 0 := (smul_eq_zero.mp h0).resolve_right hv_ne
    exact ⟨r, hr, sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsc)⟩

lemma exists_eigenvalue_gt_one_of_not_quasiUnipotent {m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin m) ℤ) (h : ¬ IsQuasiUnipotentMatrix M.1) :
    (∃ μ : ℂ, (M.1.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ ∧ 1 < ‖μ‖) ∨
    (∃ μ : ℂ, ((M⁻¹).1.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ ∧ 1 < ‖μ‖) := by
  rw [isQuasiUnipotentMatrix_iff_norm_eq_one] at h
  push Not at h
  rcases h with ⟨μ, hμ, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    let MC : Matrix (Fin m) (Fin m) ℂ := M.1.map (Int.cast : ℤ → ℂ)
    let MCinv : Matrix (Fin m) (Fin m) ℂ := (M⁻¹).1.map (Int.cast : ℤ → ℂ)
    have hmul : MCinv * MC = 1 := by
      let φ : Matrix (Fin m) (Fin m) ℤ →+* Matrix (Fin m) (Fin m) ℂ :=
        (Int.castRingHom ℂ).mapMatrix
      have h1 : (M⁻¹).1 * M.1 = 1 := congrArg Units.val (inv_mul_cancel M)
      change φ (M⁻¹).1 * φ M.1 = 1
      rw [← map_mul, h1, map_one]
    have hchar : (Matrix.toLin' MC).charpoly = MC.charpoly := Matrix.charpoly_toLin' MC
    have heig : Module.End.HasEigenvalue (Matrix.toLin' MC) μ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' MC) μ).mpr (hchar.symm ▸ hμ)
    rcases heig.exists_hasEigenvector with ⟨v, hv_eig, hv_ne⟩
    have hMv : MC.mulVec v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
    have hμ0 : μ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hMv
      have : v = 0 := by
        calc
          v = (1 : Matrix (Fin m) (Fin m) ℂ).mulVec v := (Matrix.one_mulVec v).symm
          _ = (MCinv * MC).mulVec v := by rw [hmul]
          _ = MCinv.mulVec (MC.mulVec v) := by rw [Matrix.mulVec_mulVec]
          _ = MCinv.mulVec 0 := by rw [hMv]
          _ = 0 := Matrix.mulVec_zero _
      exact hv_ne this
    have hMinv_v : MCinv.mulVec v = μ⁻¹ • v := by
      have h1 : v = μ • MCinv.mulVec v := by
        calc
          v = (MCinv * MC).mulVec v := by rw [hmul, Matrix.one_mulVec]
          _ = MCinv.mulVec (MC.mulVec v) := by rw [Matrix.mulVec_mulVec]
          _ = MCinv.mulVec (μ • v) := by rw [hMv]
          _ = μ • MCinv.mulVec v := Matrix.mulVec_smul _ _ _
      have h2 := congrArg (fun w => μ⁻¹ • w) h1
      simpa [smul_smul, inv_mul_cancel₀ hμ0] using h2.symm
    have hchar_inv : (Matrix.toLin' MCinv).charpoly = MCinv.charpoly := Matrix.charpoly_toLin' MCinv
    have heig_inv : Module.End.HasEigenvalue (Matrix.toLin' MCinv) μ⁻¹ :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (show (Matrix.toLin' MCinv) v = μ⁻¹ • v from hMinv_v), hv_ne⟩
    refine ⟨μ⁻¹, hchar_inv ▸ (Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' MCinv) μ⁻¹).mp heig_inv, ?_⟩
    rw [norm_inv]
    exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hμ0, hlt⟩
  · exact Or.inl ⟨μ, hμ, hgt⟩

end Kronecker

/-! ### Section 3: Exponential growth of ℤ^m ⋊_M ℤ for non-quasi-unipotent M ∈ GL(m, ℤ) -/

section MatrixSemidirectExp

lemma zpowAction_matrixAut_apply {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) ℤ)
    (k : ℕ) (v : Fin m → ℤ) :
    zpowAction (matrixAut M) (Multiplicative.ofAdd (k : ℤ)) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd ((M.1 ^ k).mulVec v) := by
  induction k with
  | zero =>
    simp [zpowAction]
  | succ k ih =>
    have h1 : (Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ)) =
        Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (k : ℤ) := by
      rw [← ofAdd_add]
      congr 1
      omega
    rw [h1, map_mul, MulAut.mul_apply, ih]
    simp [zpowAction, matrixAut, pow_succ', Matrix.mulVec_mulVec]

lemma hasExponentialGrowth_matrixSemidirect_of_eigenvalue_gt_one {m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin m) ℤ) {μ : ℂ}
    (hroot : (M.1.map (Int.cast : ℤ → ℂ)).charpoly.IsRoot μ) (hgt : 1 < ‖μ‖) :
    HasExponentialGrowth
      (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) := by
  classical
  let MC : Matrix (Fin m) (Fin m) ℂ := M.1.map (Int.cast : ℤ → ℂ)
  have hcharT : (Matrix.toLin' MCᵀ).charpoly = MC.charpoly := by
    rw [Matrix.charpoly_toLin', Matrix.charpoly_transpose]
  have heig : Module.End.HasEigenvalue (Matrix.toLin' MCᵀ) μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (Matrix.toLin' MCᵀ) μ).mpr (hcharT.symm ▸ hroot)
  rcases heig.exists_hasEigenvector with ⟨v, hv_eig, hv_ne⟩
  have hMTv : MCᵀ.mulVec v = μ • v := Module.End.mem_eigenspace_iff.mp hv_eig
  have hj_ex : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne (funext h)
  rcases hj_ex with ⟨j₀, hj₀⟩
  let ℓ : (Fin m → ℤ) →+ ℂ :=
    { toFun := fun x => ∑ i : Fin m, v i * (x i : ℂ)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib] }
  have hℓ_M : ∀ x : Fin m → ℤ, ℓ (M.1.mulVec x) = μ * ℓ x := by
    intro x
    dsimp [ℓ]
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ j : Fin m, ∑ i : Fin m, v i * ((M.1 i j : ℂ) * (x j : ℂ))
          = ∑ j : Fin m, (∑ i : Fin m, (MCᵀ j i) * v i) * (x j : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [MC, Matrix.transpose_apply]
            ring
      _ = ∑ j : Fin m, (MCᵀ.mulVec v j) * (x j : ℂ) := rfl
      _ = ∑ j : Fin m, (μ * v j) * (x j : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hMTv]
            simp [Pi.smul_apply, smul_eq_mul]
      _ = ∑ j : Fin m, μ * (v j * (x j : ℂ)) := by
            refine Finset.sum_congr rfl fun j _ => by ring
  have hℓ_pow : ∀ (n : ℕ) (x : Fin m → ℤ), ℓ ((M.1 ^ n).mulVec x) = μ ^ n * ℓ x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hℓ_M, ih, pow_succ', mul_assoc]
  let e : Fin m → ℤ := Pi.single j₀ (1 : ℤ)
  have hℓe : ℓ e ≠ 0 := by
    dsimp [ℓ, e]
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have hpow_gt : ∃ k : ℕ, 0 < k ∧ (3 : ℝ) ≤ ‖μ‖ ^ k := by
    have htend : Filter.Tendsto (fun n : ℕ => ‖μ‖ ^ n) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt
    rcases (Filter.tendsto_atTop.mp htend 3).exists_forall_of_atTop with ⟨N, hN⟩
    exact ⟨max N 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), hN (max N 1) (le_max_left _ _)⟩
  rcases hpow_gt with ⟨k, _, hk_ge⟩
  let G_M := Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ
  let E : G_M := SemidirectProduct.inl (Multiplicative.ofAdd e)
  let T : G_M := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))
  let S : Finset G_M := {T} ∪ Finset.univ.image (fun j : Fin m =>
    SemidirectProduct.inl (Multiplicative.ofAdd (Pi.single j (1 : ℤ))))
  have hT_mem : T ∈ S := Finset.mem_union_left _ (Finset.mem_singleton_self T)
  have hE_mem : E ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j₀, Finset.mem_univ j₀, rfl⟩)
  have hS_gen : Subgroup.closure (S : Set G_M) = ⊤ := by
    apply eq_top_iff.mpr
    intro g _
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    refine mul_mem ?_ ?_
    · have hv : g.left = Multiplicative.ofAdd (Multiplicative.toAdd g.left) := rfl
      rw [hv]
      have hsum : Multiplicative.toAdd g.left =
          ∑ j ∈ (Finset.univ : Finset (Fin m)), (Multiplicative.toAdd g.left j) • Pi.single j (1 : ℤ) := by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      have hsub : ∀ s : Finset (Fin m),
          (SemidirectProduct.inl (Multiplicative.ofAdd
            (∑ j ∈ s, (Multiplicative.toAdd g.left j) • Pi.single j (1 : ℤ))) : G_M) ∈
            Subgroup.closure (S : Set G_M) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ihs =>
          rw [Finset.sum_insert hj, ofAdd_add, map_mul]
          refine mul_mem ?_ ihs
          rw [ofAdd_zsmul, map_zpow]
          exact zpow_mem (Subgroup.subset_closure (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))) _
      exact hsub Finset.univ
    · have hz : g.right = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g.right) := by
        rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
        rfl
      rw [hz, map_zpow]
      exact zpow_mem (Subgroup.subset_closure (Finset.mem_coe.mpr hT_mem)) _
  let prefixProd : ∀ (L : ℕ), (Fin L → Bool) → G_M :=
    Nat.rec (fun _ => 1) fun L ih ε =>
      ih (fun i => ε i.castSucc) * ((if ε (Fin.last L) then E else 1) * T ^ k)
  have hprefix_ball : ∀ (L : ℕ) (ε : Fin L → Bool),
      prefixProd L ε ∈ wordBall S ((k + 1) * L) := by
    intro L
    induction L with
    | zero =>
      intro ε
      simpa [prefixProd] using one_mem_wordBall S 0
    | succ L ih =>
      intro ε
      dsimp [prefixProd]
      have h1 : prefixProd L (fun i => ε i.castSucc) ∈ wordBall S ((k + 1) * L) := ih _
      have h2 : (if ε (Fin.last L) then E else 1) ∈ wordBall S 1 := by
        split_ifs
        · exact mem_wordBall_one_of_mem hE_mem
        · exact one_mem_wordBall S 1
      have h3 : T ^ k ∈ wordBall S k := by
        simpa [one_mul] using wordBall_pow_of_mem (mem_wordBall_one_of_mem hT_mem) k
      have h23 : (if ε (Fin.last L) then E else 1) * T ^ k ∈ wordBall S (k + 1) := by
        have := wordBall_mul h2 h3
        rwa [add_comm] at this
      rw [mul_add, mul_one]
      exact wordBall_mul h1 h23
  have hprefix_right : ∀ (L : ℕ) (ε : Fin L → Bool),
      (prefixProd L ε).right = Multiplicative.ofAdd ((k * L : ℕ) : ℤ) := by
    intro L
    induction L with
    | zero => intro ε; simp [prefixProd]
    | succ L ih =>
      intro ε
      dsimp [prefixProd]
      rw [SemidirectProduct.mul_right, ih, SemidirectProduct.mul_right]
      have hEr : (if ε (Fin.last L) then E else 1).right = 1 := by
        split_ifs <;> rfl
      have hTr : (T ^ k).right = Multiplicative.ofAdd (k : ℤ) := by
        have : T ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (k : ℤ)) := by
          rw [← map_pow]
          congr 1
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]
        rw [this, SemidirectProduct.right_inr]
      rw [hEr, one_mul, hTr, ← ofAdd_add]
      apply Multiplicative.toAdd.injective
      change ((k * L : ℕ) : ℤ) + (k : ℤ) = ((k * (L + 1) : ℕ) : ℤ)
      push_cast
      ring
  have hprefix_left : ∀ (L : ℕ) (ε : Fin L → Bool),
      (prefixProd L ε).left =
        Multiplicative.ofAdd (∑ i : Fin L, (if ε i then (1 : ℤ) else 0) • ((M.1 ^ (k * i.1)).mulVec e)) := by
    intro L
    induction L with
    | zero => intro ε; simp [prefixProd]
    | succ L ih =>
      intro ε
      dsimp [prefixProd]
      rw [SemidirectProduct.mul_left, ih, hprefix_right]
      have hET_left : ((if ε (Fin.last L) then E else 1) * T ^ k).left =
          Multiplicative.ofAdd ((if ε (Fin.last L) then (1 : ℤ) else 0) • e) := by
        have hTkl : (T ^ k).left = 1 := by
          rw [show T ^ k = SemidirectProduct.inr ((Multiplicative.ofAdd (1 : ℤ)) ^ k) from
            (map_pow SemidirectProduct.inr _ k).symm]
          rfl
        rw [SemidirectProduct.mul_left, hTkl, map_one, mul_one]
        cases ε (Fin.last L) <;> simp [E]
      rw [hET_left, zpowAction_matrixAut_apply, ← ofAdd_add]
      apply Multiplicative.toAdd.injective
      change (∑ i : Fin L, (if ε i.castSucc then (1 : ℤ) else 0) • (M.1 ^ (k * i.1)).mulVec e) +
          (M.1 ^ (k * L)).mulVec ((if ε (Fin.last L) then (1 : ℤ) else 0) • e) =
        ∑ i : Fin (L + 1), (if ε i then (1 : ℤ) else 0) • (M.1 ^ (k * i.1)).mulVec e
      rw [Fin.sum_univ_castSucc, Matrix.mulVec_smul]
      rfl
  let word : ∀ (L : ℕ), (Fin L → Bool) → G_M :=
    fun L ε => prefixProd L ε * T ^ (-(k * L : ℤ))
  have hword_ball : ∀ (L : ℕ) (ε : Fin L → Bool),
      word L ε ∈ wordBall S ((2 * k + 1) * L) := by
    intro L ε
    have h1 := hprefix_ball L ε
    have h2 : T ^ (-(k * L : ℤ)) ∈ wordBall S (k * L) := by
      have := wordBall_zpow_of_mem (mem_wordBall_one_of_mem hT_mem) (-(k * L : ℤ))
      simpa [one_mul, Int.natAbs_neg, Int.natAbs_mul] using this
    have hmul := wordBall_mul h1 h2
    have heq : (k + 1) * L + k * L = (2 * k + 1) * L := by ring
    rwa [heq] at hmul
  have hword_left : ∀ (L : ℕ) (ε : Fin L → Bool),
      (word L ε).left =
        Multiplicative.ofAdd (∑ i : Fin L, (if ε i then (1 : ℤ) else 0) • ((M.1 ^ (k * i.1)).mulVec e)) := by
    intro L ε
    change (prefixProd L ε * T ^ (-(k * L : ℤ))).left = _
    have hTl : (T ^ (-(k * L : ℤ))).left = 1 := by
      rw [show T ^ (-(k * L : ℤ)) = SemidirectProduct.inr ((Multiplicative.ofAdd (1 : ℤ)) ^ (-(k * L : ℤ))) from
        (map_zpow SemidirectProduct.inr _ _).symm]
      rfl
    rw [SemidirectProduct.mul_left, hTl, map_one, mul_one, hprefix_left]
  have hword_inj : ∀ L : ℕ, Function.Injective (word L) := by
    intro L ε₁ ε₂ heq
    by_contra hne
    have hex : ∃ i : Fin L, ε₁ i ≠ ε₂ i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    let diffSet : Finset (Fin L) := Finset.univ.filter fun i => ε₁ i ≠ ε₂ i
    have hdiff_ne : diffSet.Nonempty := by
      rcases hex with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin L := diffSet.max' hdiff_ne
    have hi₀_mem : i₀ ∈ diffSet := Finset.max'_mem diffSet hdiff_ne
    have hi₀_ne : ε₁ i₀ ≠ ε₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hgt_eq : ∀ i : Fin L, i₀ < i → ε₁ i = ε₂ i := by
      intro i hi
      by_contra hni
      have hmem : i ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
      exact not_le_of_gt hi (Finset.le_max' diffSet i hmem)
    have hleft_eq : Multiplicative.toAdd (word L ε₁).left = Multiplicative.toAdd (word L ε₂).left :=
      congrArg (fun g => Multiplicative.toAdd g.left) heq
    rw [hword_left, hword_left] at hleft_eq
    have hleft_eq' : (∑ i : Fin L, (if ε₁ i then (1 : ℤ) else 0) • ((M.1 ^ (k * i.1)).mulVec e)) =
        (∑ i : Fin L, (if ε₂ i then (1 : ℤ) else 0) • ((M.1 ^ (k * i.1)).mulVec e)) := hleft_eq
    have hℓ_diff : ℓ (∑ i : Fin L,
        ((if ε₁ i then (1 : ℤ) else 0) - (if ε₂ i then (1 : ℤ) else 0)) • ((M.1 ^ (k * i.1)).mulVec e)) = 0 := by
      have hsub : (∑ i : Fin L, ((if ε₁ i then (1 : ℤ) else 0) - (if ε₂ i then (1 : ℤ) else 0)) •
            ((M.1 ^ (k * i.1)).mulVec e)) =
          (∑ i : Fin L, (if ε₁ i then (1 : ℤ) else 0) • ((M.1 ^ (k * i.1)).mulVec e)) -
          (∑ i : Fin L, (if ε₂ i then (1 : ℤ) else 0) • ((M.1 ^ (k * i.1)).mulVec e)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => sub_smul _ _ _
      rw [hsub, map_sub, hleft_eq', sub_self]
    have hsum_eval :
        ℓ (∑ i : Fin L,
          ((if ε₁ i then (1 : ℤ) else 0) - (if ε₂ i then (1 : ℤ) else 0)) • ((M.1 ^ (k * i.1)).mulVec e)) =
        (∑ i : Fin L, (((if ε₁ i then (1 : ℤ) else 0) - (if ε₂ i then (1 : ℤ) else 0) : ℤ) : ℂ) * μ ^ (k * i.1)) * ℓ e := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, hℓ_pow, zsmul_eq_mul]
      ring
    rw [hsum_eval] at hℓ_diff
    have hsum0 : ∑ i : Fin L,
        (((if ε₁ i then (1 : ℤ) else 0) - (if ε₂ i then (1 : ℤ) else 0) : ℤ) : ℂ) * μ ^ (k * i.1) = 0 :=
      (mul_eq_zero.mp hℓ_diff).resolve_right hℓe
    let c : Fin L → ℂ := fun i =>
      (((if ε₁ i then (1 : ℤ) else 0) - (if ε₂ i then (1 : ℤ) else 0) : ℤ) : ℂ)
    have hc_norm : ∀ i : Fin L, ‖c i‖ ≤ 1 := by
      intro i
      dsimp [c]
      cases ε₁ i <;> cases ε₂ i <;> simp
    have hci₀ : ‖c i₀‖ = 1 := by
      dsimp [c]
      cases h1 : ε₁ i₀ <;> cases h2 : ε₂ i₀
      · exact absurd (h1.trans h2.symm) hi₀_ne
      · simp
      · simp
      · exact absurd (h1.trans h2.symm) hi₀_ne
    have hlead : c i₀ * μ ^ (k * i₀.1) =
        -(∑ i ∈ Finset.univ.filter (fun i : Fin L => i < i₀), c i * μ ^ (k * i.1)) := by
      have hsplit : ∑ i : Fin L, c i * μ ^ (k * i.1) =
          c i₀ * μ ^ (k * i₀.1) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin L => i < i₀), c i * μ ^ (k * i.1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        congr 1
        refine (Finset.sum_subset (fun i hi => Finset.mem_erase.mpr
          ⟨ne_of_lt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩) ?_).symm
        intro i hi hnot
        have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have hgt_i : i₀ < i := lt_of_le_of_ne (not_lt.mp fun hlt =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)) hne_i.symm
        have heqi := hgt_eq i hgt_i
        simp [c, heqi]
      rw [hsplit] at hsum0
      exact eq_neg_of_add_eq_zero_left hsum0
    have hnorm_lead : ‖c i₀ * μ ^ (k * i₀.1)‖ = (‖μ‖ ^ k) ^ i₀.1 := by
      rw [norm_mul, hci₀, one_mul, norm_pow, pow_mul]
    have hnorm_tail : ‖∑ i ∈ Finset.univ.filter (fun i : Fin L => i < i₀), c i * μ ^ (k * i.1)‖ <
        (‖μ‖ ^ k) ^ i₀.1 := by
      set q : ℝ := ‖μ‖ ^ k
      have hq3 : (3 : ℝ) ≤ q := hk_ge
      have hq1 : (1 : ℝ) < q := by linarith
      calc
        ‖∑ i ∈ Finset.univ.filter (fun i : Fin L => i < i₀), c i * μ ^ (k * i.1)‖
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L => i < i₀), ‖c i * μ ^ (k * i.1)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin L => i < i₀), q ^ i.1 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, norm_pow, pow_mul]
              exact mul_le_of_le_one_left (by positivity) (hc_norm i)
        _ ≤ ∑ n ∈ Finset.range i₀.1, q ^ n := by
              have him : (Finset.univ.filter (fun i : Fin L => i < i₀)).image Fin.val ⊆ Finset.range i₀.1 := by
                intro n hn
                rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
              rw [← Finset.sum_image (f := fun n => q ^ n) (fun a _ b _ h => Fin.ext h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg him (fun _ _ _ => by positivity)
        _ = (q ^ i₀.1 - 1) / (q - 1) := geom_sum_eq (ne_of_gt hq1) i₀.1
        _ < q ^ i₀.1 := by
              rw [div_lt_iff₀ (by linarith : (0 : ℝ) < q - 1)]
              have hqpow : (1 : ℝ) ≤ q ^ i₀.1 := one_le_pow₀ (by linarith)
              nlinarith
    have hEq := congrArg norm hlead
    rw [norm_neg, hnorm_lead] at hEq
    linarith
  refine ⟨S, hS_gen, 2 * k + 1, by omega, fun L => ?_⟩
  calc
    2 ^ L = Fintype.card (Fin L → Bool) := by simp
    _ = (Finset.univ.image (word L)).card := (Finset.card_image_of_injective _ (hword_inj L)).symm
    _ ≤ (wordBall S ((2 * k + 1) * L)).card := by
      refine Finset.card_le_card fun g hg => ?_
      rcases Finset.mem_image.mp hg with ⟨ε, _, rfl⟩
      exact hword_ball L ε

def matrixSemidirect_inv_equiv {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) ≃*
    (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M⁻¹)] Multiplicative ℤ) where
  toFun p := ⟨p.left, p.right⁻¹⟩
  invFun p := ⟨p.left, p.right⁻¹⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_mul' p q := by
    ext
    · simp only [SemidirectProduct.mul_left]
      have hact : ∀ z : Multiplicative ℤ,
          zpowAction (matrixAut M⁻¹) z⁻¹ = zpowAction (matrixAut M) z := by
        intro z
        have hinv : matrixAut M⁻¹ = (matrixAut M)⁻¹ := by
          ext v
          rfl
        change (matrixAut M⁻¹) ^ Multiplicative.toAdd z⁻¹ = (matrixAut M) ^ Multiplicative.toAdd z
        rw [hinv, toAdd_inv, zpow_neg, inv_zpow, inv_inv]
      rw [hact]
    · simp [mul_comm]

lemma hasExponentialGrowth_matrixSemidirect_of_not_quasiUnipotent {m : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin m) ℤ) (h : ¬ IsQuasiUnipotentMatrix M.1) :
    HasExponentialGrowth
      (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) := by
  rcases exists_eigenvalue_gt_one_of_not_quasiUnipotent M h with ⟨μ, hμ, hgt⟩ | ⟨μ, hμ, hgt⟩
  · exact hasExponentialGrowth_matrixSemidirect_of_eigenvalue_gt_one M hμ hgt
  · exact (hasExponentialGrowth_of_mulEquiv (matrixSemidirect_inv_equiv M)).mpr
      (hasExponentialGrowth_matrixSemidirect_of_eigenvalue_gt_one M⁻¹ hμ hgt)

end MatrixSemidirectExp

/-! ### Section 4: Polynomial growth of finitely generated nilpotent groups (Hall collector) -/

section NilpotentGrowth

open Classical in
private lemma commutatorElement_pull {G : Type} [Group G] (y b : G) :
    y * b = b * y * ⁅y⁻¹, b⁻¹⁆ := by
  rw [commutatorElement_def]
  group

private def nilpLayerPair {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    ℕ → Finset G × Finset G
  | 0 =>
    let base := S ∪ S.image Inv.inv
    (base, base)
  | k + 1 =>
    let prev := (nilpLayerPair S k).1
    let unionPrev := (nilpLayerPair S k).2
    let raw := (prev ×ˢ unionPrev ∪ unionPrev ×ˢ prev).image (fun p => ⁅p.1, p.2⁆)
    let cur := raw ∪ raw.image Inv.inv
    (cur, unionPrev ∪ cur)

private def nilpLayer {G : Type} [Group G] [DecidableEq G] (S : Finset G) (k : ℕ) : Finset G :=
  (nilpLayerPair S k).1

private lemma nilpLayer_subset_union {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    ∀ {k w : ℕ}, k ≤ w → nilpLayer S k ⊆ (nilpLayerPair S w).2 := by
  intro k w hkw
  induction hkw with
  | refl =>
    cases k with
    | zero => exact Finset.Subset.rfl
    | succ k => exact Finset.subset_union_right
  | step _ ih =>
    exact ih.trans Finset.subset_union_left

private lemma nilpLayer_inv {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    ∀ (k : ℕ) {x : G}, x ∈ nilpLayer S k → x⁻¹ ∈ nilpLayer S k
  | 0, x, hx => by
    unfold nilpLayer nilpLayerPair at hx ⊢
    dsimp only at hx ⊢
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hy
  | k + 1, x, hx => by
    unfold nilpLayer nilpLayerPair at hx ⊢
    dsimp only at hx ⊢
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hy

private lemma nilpLayer_mem_lowerCentralSeries {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    ∀ (k : ℕ) {x : G}, x ∈ nilpLayer S k → x ∈ (⊤ : Subgroup G).lowerCentralSeries k
  | 0, _, _ => trivial
  | k + 1, x, hx => by
    unfold nilpLayer nilpLayerPair at hx
    dsimp only at hx
    let prev := (nilpLayerPair S k).1
    let unionPrev := (nilpLayerPair S k).2
    have hraw : ∀ y ∈ ((prev ×ˢ unionPrev ∪ unionPrev ×ˢ prev).image (fun p => ⁅p.1, p.2⁆)),
        y ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨a, b⟩, hab, rfl⟩
      rw [Subgroup.lowerCentralSeries_succ]
      rcases Finset.mem_union.mp hab with hab | hab
      · rcases Finset.mem_product.mp hab with ⟨ha, _⟩
        exact Subgroup.commutator_mem_commutator (nilpLayer_mem_lowerCentralSeries S k ha) trivial
      · rcases Finset.mem_product.mp hab with ⟨_, hb⟩
        rw [← inv_inv ⁅a, b⁆, commutatorElement_inv]
        exact inv_mem (Subgroup.commutator_mem_commutator (nilpLayer_mem_lowerCentralSeries S k hb) trivial)
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hraw x hx
    · rcases Finset.mem_image.mp hx with ⟨y, hy, hyx⟩
      rw [← hyx]
      exact inv_mem (hraw y hy)

private lemma nilpLayer_comm_mem {G : Type} [Group G] [DecidableEq G] (S : Finset G)
    {w k : ℕ} (hkw : k ≤ w) {y b : G} (hy : y ∈ nilpLayer S w) (hb : b ∈ nilpLayer S k) :
    ⁅y⁻¹, b⁻¹⁆ ∈ nilpLayer S (w + 1) := by
  unfold nilpLayer nilpLayerPair
  dsimp only
  apply Finset.mem_union_left
  refine Finset.mem_image.mpr ⟨(y⁻¹, b⁻¹), ?_, rfl⟩
  apply Finset.mem_union_left
  refine Finset.mem_product.mpr ⟨nilpLayer_inv S w hy, nilpLayer_subset_union S hkw (nilpLayer_inv S k hb)⟩

private def wordEval {G : Type} [Group G] {c : ℕ} (w : List (Fin c × G)) : G :=
  (w.map Prod.snd).prod

private lemma wordEval_append {G : Type} [Group G] {c : ℕ} (u v : List (Fin c × G)) :
    wordEval (u ++ v) = wordEval u * wordEval v := by
  simp [wordEval]

private def wordCnt {G : Type} {c : ℕ} (w : List (Fin c × G)) (j : Fin c) : ℕ :=
  (w.filter fun p => decide (p.1 = j)).length

private def WordValid {G : Type} [Group G] [DecidableEq G] (S : Finset G) {c : ℕ}
    (w : List (Fin c × G)) : Prop :=
  ∀ p ∈ w, p.2 ∈ nilpLayer S p.1.1

private lemma wordPullLeft {G : Type} [Group G] [DecidableEq G] (S : Finset G) {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (k : Fin c) {b : G} (hb : b ∈ nilpLayer S k.1)
    (u : List (Fin c × G)) (hu_valid : WordValid S u) (hu_ge : ∀ p ∈ u, k ≤ p.1)
    (P : Fin c × G → Prop) (hP_gt : ∀ p : Fin c × G, k < p.1 → P p) (hu_P : ∀ p ∈ u, P p) :
    ∃ u' : List (Fin c × G),
      WordValid S u' ∧
      (∀ p ∈ u', k ≤ p.1) ∧
      (∀ p ∈ u', P p) ∧
      wordEval u * b = b * wordEval u' ∧
      wordCnt u' k = wordCnt u k ∧
      ∀ j : Fin c, k < j →
        wordCnt u' j ≤ wordCnt u j + wordCnt u ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ := by
  induction u with
  | nil =>
    refine ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil, by simp [wordEval], rfl, ?_⟩
    intro j _
    simp [wordCnt]
  | cons hd tl ih =>
    rcases hd with ⟨w, y⟩
    have hw_ge : k ≤ w := hu_ge (w, y) (List.mem_cons_self ..)
    have hy_mem : y ∈ nilpLayer S w.1 := hu_valid (w, y) (List.mem_cons_self ..)
    have hP_hd : P (w, y) := hu_P (w, y) (List.mem_cons_self ..)
    rcases ih (fun p hp => hu_valid p (List.mem_cons_of_mem _ hp))
      (fun p hp => hu_ge p (List.mem_cons_of_mem _ hp))
      (fun p hp => hu_P p (List.mem_cons_of_mem _ hp)) with
      ⟨tl', htl'_valid, htl'_ge, htl'_P, htl'_eval, htl'_cntk, htl'_cntgt⟩
    by_cases hw1 : w.1 + 1 < c
    · let w1 : Fin c := ⟨w.1 + 1, hw1⟩
      let z : G := ⁅y⁻¹, b⁻¹⁆
      have hz_mem : z ∈ nilpLayer S w1.1 := nilpLayer_comm_mem S hw_ge hy_mem hb
      have hw1_gt : k < w1 := Nat.lt_succ_of_le hw_ge
      refine ⟨(w, y) :: (w1, z) :: tl', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hy_mem
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hz_mem
          · exact htl'_valid p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hw_ge
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hw1_gt.le
          · exact htl'_ge p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hP_hd
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hP_gt (w1, z) hw1_gt
          · exact htl'_P p hp
      · simp only [wordEval, List.map_cons, List.prod_cons]
        calc
          y * wordEval tl * b = y * (wordEval tl * b) := mul_assoc _ _ _
          _ = y * (b * wordEval tl') := by rw [htl'_eval]
          _ = (y * b) * wordEval tl' := (mul_assoc _ _ _).symm
          _ = (b * y * z) * wordEval tl' := by rw [commutatorElement_pull y b]
          _ = b * (y * (z * wordEval tl')) := by simp [mul_assoc]
      · have hne : w1 ≠ k := ne_of_gt hw1_gt
        unfold wordCnt at htl'_cntk ⊢
        simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hwk : w = k
        · simp [hwk, htl'_cntk]
        · simp [hwk, htl'_cntk]
      · intro j hj
        have hgt := htl'_cntgt j hj
        have hkj_val : k.1 < j.1 := hj
        let jpred : Fin c := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        have hpred : (w1 = j) ↔ (w = jpred) := by
          constructor
          · intro h; ext; have := congrArg Fin.val h; dsimp [w1, jpred] at this ⊢; omega
          · intro h; ext; have := congrArg Fin.val h; dsimp [w1, jpred] at this ⊢; omega
        have hgt' : (List.filter (fun p => decide (p.1 = j)) tl').length ≤
            (List.filter (fun p => decide (p.1 = j)) tl).length +
            (List.filter (fun p => decide (p.1 = jpred)) tl).length := hgt
        change (List.filter (fun p => decide (p.1 = j)) ((w, y) :: (w1, z) :: tl')).length ≤
          (List.filter (fun p => decide (p.1 = j)) ((w, y) :: tl)).length +
          (List.filter (fun p => decide (p.1 = jpred)) ((w, y) :: tl)).length
        simp only [List.filter_cons]
        by_cases h1 : w = j <;> by_cases h2 : w1 = j
        · exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp [w1] at this; omega
        · have h2' : w ≠ jpred := fun h => h2 (hpred.mpr h)
          simp only [decide_eq_true h1, decide_eq_false h2, decide_eq_false h2', ↓reduceIte,
            Bool.false_eq_true, List.length_cons]
          omega
        · have h2' : w = jpred := hpred.mp h2
          simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h2', ↓reduceIte,
            Bool.false_eq_true, List.length_cons]
          omega
        · have h2' : w ≠ jpred := fun h => h2 (hpred.mpr h)
          simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h2', ↓reduceIte,
            Bool.false_eq_true]
          exact hgt'
    · have hz1 : ⁅y⁻¹, b⁻¹⁆ = 1 := by
        have hw_eq : w.1 + 1 = c := by omega
        have hmem : ⁅y⁻¹, b⁻¹⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (w.1 + 1) :=
          nilpLayer_mem_lowerCentralSeries S (w.1 + 1) (nilpLayer_comm_mem S hw_ge hy_mem hb)
        rw [hw_eq, hc] at hmem
        exact Subgroup.mem_bot.mp hmem
      refine ⟨(w, y) :: tl', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hy_mem
        · exact htl'_valid p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hw_ge
        · exact htl'_ge p hp
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hP_hd
        · exact htl'_P p hp
      · simp only [wordEval, List.map_cons, List.prod_cons]
        calc
          y * wordEval tl * b = y * (wordEval tl * b) := mul_assoc _ _ _
          _ = y * (b * wordEval tl') := by rw [htl'_eval]
          _ = (y * b) * wordEval tl' := (mul_assoc _ _ _).symm
          _ = (b * y * ⁅y⁻¹, b⁻¹⁆) * wordEval tl' := by rw [commutatorElement_pull y b]
          _ = b * (y * wordEval tl') := by rw [hz1, mul_one, mul_assoc]
      · unfold wordCnt at htl'_cntk ⊢
        simp only [List.filter_cons]
        by_cases hwk : w = k
        · simp [hwk, htl'_cntk]
        · simp [hwk, htl'_cntk]
      · intro j hj
        have hgt := htl'_cntgt j hj
        have hkj_val : k.1 < j.1 := hj
        let jpred : Fin c := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
        have hgt' : (List.filter (fun p => decide (p.1 = j)) tl').length ≤
            (List.filter (fun p => decide (p.1 = j)) tl).length +
            (List.filter (fun p => decide (p.1 = jpred)) tl).length := hgt
        change (List.filter (fun p => decide (p.1 = j)) ((w, y) :: tl')).length ≤
          (List.filter (fun p => decide (p.1 = j)) ((w, y) :: tl)).length +
          (List.filter (fun p => decide (p.1 = jpred)) ((w, y) :: tl)).length
        simp only [List.filter_cons]
        by_cases h1 : w = j <;> by_cases h2 : w = jpred
        · exfalso
          have := congrArg Fin.val h1
          have := congrArg Fin.val h2
          dsimp [jpred] at this
          omega
        · simp only [decide_eq_true h1, decide_eq_false h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · simp only [decide_eq_false h1, decide_eq_true h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · simp only [decide_eq_false h1, decide_eq_false h2, ↓reduceIte, Bool.false_eq_true]
          exact hgt'

private lemma wordCollectOneAux {G : Type} [Group G] [DecidableEq G] (S : Finset G) {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
    (k : Fin c) (a : G) (ha : a ∈ nilpLayer S k.1)
    (Q : Fin c × G → Prop) (hQ_gt : ∀ p : Fin c × G, k < p.1 → Q p) (B : ℕ) :
    ∀ (t s : ℕ) (w : List (Fin c × G)),
      WordValid S w →
      (∀ p ∈ w, k ≤ p.1) →
      (∀ p ∈ w, Q p) →
      (w.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length ≤ t →
      (∀ j : Fin c, k ≤ j → wordCnt w j ≤ (s + 1) ^ (j.1 - k.1) * B) →
      ∃ (e : ℤ) (w' : List (Fin c × G)),
        e.natAbs ≤ t ∧
        WordValid S w' ∧
        (∀ p ∈ w', k ≤ p.1) ∧
        (∀ p ∈ w', Q p ∧ ¬ (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))) ∧
        wordEval w = a ^ e * wordEval w' ∧
        ∀ j : Fin c, k ≤ j → wordCnt w' j ≤ (s + t + 1) ^ (j.1 - k.1) * B := by
  intro t
  induction t with
  | zero =>
    intro s w hw_val hw_ge hw_Q ht hB
    have hnone : ∀ p ∈ w, ¬ (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹)) := by
      intro p hp hmatch
      have hlen0 : (w.filter fun q => decide (q.1 = k ∧ (q.2 = a ∨ q.2 = a⁻¹))).length = 0 :=
        Nat.eq_zero_of_le_zero ht
      have hmem : p ∈ w.filter fun q => decide (q.1 = k ∧ (q.2 = a ∨ q.2 = a⁻¹)) :=
        List.mem_filter.mpr ⟨hp, decide_eq_true hmatch⟩
      exact absurd (List.eq_nil_of_length_eq_zero hlen0 ▸ hmem) List.not_mem_nil
    refine ⟨0, w, by simp, hw_val, hw_ge, fun p hp => ⟨hw_Q p hp, hnone p hp⟩, by simp, ?_⟩
    intro j hj
    simpa using hB j hj
  | succ t ih =>
    intro s w hw_val hw_ge hw_Q ht hB
    by_cases hzero : (w.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length = 0
    · rcases ih s w hw_val hw_ge hw_Q (by omega) hB with
        ⟨e, w', he, hval', hge', hQ', heval', hcnt'⟩
      refine ⟨e, w', he.trans (Nat.le_succ t), hval', hge', hQ', heval', fun j hj => ?_⟩
      exact (hcnt' j hj).trans (Nat.mul_le_mul_right B
        (Nat.pow_le_pow_left (by omega : s + t + 1 ≤ s + (t + 1) + 1) _))
    · have hex : ∃ p ∈ w, p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹) := by
        have hne : w.filter (fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))) ≠ [] :=
          fun h => hzero (by rw [h]; rfl)
        rcases List.exists_mem_of_ne_nil _ hne with ⟨p, hp⟩
        exact ⟨p, (List.mem_filter.mp hp).1, of_decide_eq_true (List.mem_filter.mp hp).2⟩
      have hsplit : ∃ (u v : List (Fin c × G)) (b : G),
          w = u ++ (k, b) :: v ∧ (b = a ∨ b = a⁻¹) ∧
          ∀ p ∈ u, ¬ (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹)) := by
        clear ht hB hzero
        induction w with
        | nil => rcases hex with ⟨_, h, _⟩; exact absurd h List.not_mem_nil
        | cons hd tl ihw =>
          by_cases hhd : hd.1 = k ∧ (hd.2 = a ∨ hd.2 = a⁻¹)
          · rcases hd with ⟨w0, b⟩
            dsimp at hhd
            rcases hhd with ⟨rfl, hb⟩
            exact ⟨[], tl, b, rfl, hb, fun _ h => absurd h List.not_mem_nil⟩
          · have hex_tl : ∃ p ∈ tl, p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹) := by
              rcases hex with ⟨p, hp, hpm⟩
              rcases List.mem_cons.mp hp with rfl | hp
              · exact absurd hpm hhd
              · exact ⟨p, hp, hpm⟩
            rcases ihw (fun p hp => hw_val p (List.mem_cons_of_mem _ hp))
              (fun p hp => hw_ge p (List.mem_cons_of_mem _ hp))
              (fun p hp => hw_Q p (List.mem_cons_of_mem _ hp)) hex_tl with
              ⟨u, v, b, htl_eq, hb, hu⟩
            refine ⟨hd :: u, v, b, by simp [htl_eq], hb, ?_⟩
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact hhd
            · exact hu p hp
      rcases hsplit with ⟨u, v, b, hw_eq, hb_eq, hu_none⟩
      have hb_mem : b ∈ nilpLayer S k.1 := by
        rcases hb_eq with rfl | rfl
        · exact ha
        · exact nilpLayer_inv S k.1 ha
      have hu_val : WordValid S u := fun p hp => hw_val p (hw_eq ▸ List.mem_append_left _ hp)
      have hu_ge : ∀ p ∈ u, k ≤ p.1 := fun p hp => hw_ge p (hw_eq ▸ List.mem_append_left _ hp)
      have hu_P : ∀ p ∈ u, Q p ∧ ¬ (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹)) :=
        fun p hp => ⟨hw_Q p (hw_eq ▸ List.mem_append_left _ hp), hu_none p hp⟩
      rcases wordPullLeft S hc k hb_mem u hu_val hu_ge
        (fun p => Q p ∧ ¬ (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹)))
        (fun p hp => ⟨hQ_gt p hp, fun h => (ne_of_gt hp) h.1⟩) hu_P with
        ⟨u', hu'_val, hu'_ge, hu'_P, hu'_eval, hu'_cntk, hu'_cntgt⟩
      let w1 : List (Fin c × G) := u' ++ v
      have hw1_val : WordValid S w1 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hu'_val p hp
        · exact hw_val p (hw_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      have hw1_ge : ∀ p ∈ w1, k ≤ p.1 := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hu'_ge p hp
        · exact hw_ge p (hw_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      have hw1_Q : ∀ p ∈ w1, Q p := by
        intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact (hu'_P p hp).1
        · exact hw_Q p (hw_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hp))
      have hw1_filt : (w1.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length ≤ t := by
        have hu'_filt : (u'.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp
          simp only [decide_eq_true_eq]
          exact (hu'_P p hp).2
        have hw_filt : (w.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length =
            1 + (v.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length := by
          rw [hw_eq, List.filter_append, List.length_append]
          have hu_f : (u.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro p hp
            simp only [decide_eq_true_eq]
            exact hu_none p hp
          rw [hu_f, zero_add, List.filter_cons, if_pos (decide_eq_true ⟨rfl, hb_eq⟩),
            List.length_cons, add_comm]
        rw [List.filter_append, List.length_append, hu'_filt, zero_add]
        omega
      have hw1_B : ∀ j : Fin c, k ≤ j → wordCnt w1 j ≤ (s + 1 + 1) ^ (j.1 - k.1) * B := by
        intro j hj
        by_cases hkj : j = k
        · subst hkj
          have h1 : wordCnt w1 j ≤ wordCnt w j := by
            dsimp [w1, wordCnt]
            rw [List.filter_append, List.length_append]
            have := hu'_cntk
            unfold wordCnt at this
            rw [this, hw_eq, List.filter_append, List.length_append, List.filter_cons]
            simp
          have h2 := hB j le_rfl
          simpa using h1.trans h2
        · have hlt : k < j := lt_of_le_of_ne hj (Ne.symm hkj)
          let jpred : Fin c := ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
          have hjpred_ge : k ≤ jpred := by
            change k.1 ≤ j.1 - 1
            have : k.1 < j.1 := hlt
            omega
          have h1 : wordCnt u' j ≤ wordCnt u j + wordCnt u jpred := hu'_cntgt j hlt
          have hlen_w : wordCnt w j = wordCnt u j + wordCnt v j := by
            dsimp [wordCnt]
            rw [hw_eq, List.filter_append, List.length_append, List.filter_cons,
              if_neg (by simp [Ne.symm hkj])]
          have hlen_u_pred : wordCnt u jpred ≤ wordCnt w jpred := by
            dsimp [wordCnt]
            rw [hw_eq, List.filter_append, List.length_append]
            exact Nat.le_add_right _ _
          have hlen_w1 : wordCnt w1 j = wordCnt u' j + wordCnt v j := by
            dsimp [w1, wordCnt]
            rw [List.filter_append, List.length_append]
          have hstep : wordCnt w1 j ≤ wordCnt w j + wordCnt w jpred := by omega
          have hBj := hB j hj
          have hBp := hB jpred hjpred_ge
          have hsub_eq : j.1 - k.1 = (jpred.1 - k.1) + 1 := by
            dsimp [jpred]
            have : k.1 < j.1 := hlt
            omega
          calc
            wordCnt w1 j ≤ wordCnt w j + wordCnt w jpred := hstep
            _ ≤ (s + 1) ^ (j.1 - k.1) * B + (s + 1) ^ (jpred.1 - k.1) * B := Nat.add_le_add hBj hBp
            _ = ((s + 1) ^ (jpred.1 - k.1) * (s + 1 + 1)) * B := by
                  rw [hsub_eq, pow_succ]
                  ring
            _ ≤ ((s + 1 + 1) ^ (jpred.1 - k.1) * (s + 1 + 1)) * B := by
                  apply Nat.mul_le_mul_right B
                  apply Nat.mul_le_mul_right (s + 1 + 1)
                  exact Nat.pow_le_pow_left (Nat.le_succ _) _
            _ = (s + 1 + 1) ^ (j.1 - k.1) * B := by rw [hsub_eq, pow_succ]
      rcases ih (s + 1) w1 hw1_val hw1_ge hw1_Q hw1_filt hw1_B with
        ⟨e1, w', he1, hval', hge', hQ', heval', hcnt'⟩
      let δ : ℤ := if b = a then 1 else -1
      have hba : b = a ^ δ := by
        dsimp [δ]
        rcases hb_eq with rfl | rfl
        · simp
        · split_ifs with h
          · simp [h]
          · simp
      have hδ_abs : (δ + e1).natAbs ≤ t + 1 := by
        have h1 : δ.natAbs = 1 := by dsimp [δ]; split_ifs <;> rfl
        have htri := Int.natAbs_add_le δ e1
        omega
      refine ⟨δ + e1, w', hδ_abs, hval', hge', hQ', ?_, ?_⟩
      · calc
          wordEval w = wordEval u * (b * wordEval v) := by
            rw [hw_eq, wordEval_append]
            simp [wordEval]
          _ = (wordEval u * b) * wordEval v := (mul_assoc _ _ _).symm
          _ = (b * wordEval u') * wordEval v := by rw [hu'_eval]
          _ = b * (wordEval u' * wordEval v) := mul_assoc _ _ _
          _ = b * wordEval w1 := by rw [← wordEval_append]
          _ = a ^ δ * (a ^ e1 * wordEval w') := by rw [hba, heval']
          _ = a ^ (δ + e1) * wordEval w' := by rw [← mul_assoc, ← zpow_add]
      · intro j hj
        have := hcnt' j hj
        have heq : s + 1 + t + 1 = s + (t + 1) + 1 := by omega
        rwa [heq] at this

private def collectBound (c : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | m + 1, B => collectBound c m ((B + 1) ^ (c + 1))

private lemma collectBound_le_poly (c : ℕ) :
    ∀ m : ℕ, ∃ C d : ℕ, ∀ B : ℕ, collectBound c m B ≤ C * (B + 1) ^ d
  | 0 => ⟨1, 1, fun B => by simp [collectBound]⟩
  | m + 1 => by
    rcases collectBound_le_poly c m with ⟨C, d, hCd⟩
    refine ⟨C * 2 ^ d, (c + 1) * d, fun B => ?_⟩
    have h1 := hCd ((B + 1) ^ (c + 1))
    have h2 : (B + 1) ^ (c + 1) + 1 ≤ 2 * (B + 1) ^ (c + 1) := by
      have hpos : 1 ≤ (B + 1) ^ (c + 1) := Nat.one_le_pow _ _ (Nat.succ_pos B)
      omega
    calc
      collectBound c (m + 1) B = collectBound c m ((B + 1) ^ (c + 1)) := rfl
      _ ≤ C * ((B + 1) ^ (c + 1) + 1) ^ d := h1
      _ ≤ C * (2 * (B + 1) ^ (c + 1)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h2 d)
      _ = C * 2 ^ d * (B + 1) ^ ((c + 1) * d) := by rw [mul_pow, ← pow_mul, mul_assoc]

private lemma collectBound_ge_self (c : ℕ) : ∀ (m B : ℕ), B ≤ collectBound c m B
  | 0, B => le_rfl
  | m + 1, B => by
    have h1 : B ≤ (B + 1) ^ (c + 1) := by
      calc
        B ≤ B + 1 := Nat.le_succ B
        _ = (B + 1) ^ 1 := (pow_one _).symm
        _ ≤ (B + 1) ^ (c + 1) := Nat.pow_le_pow_right (Nat.succ_pos B) (Nat.succ_le_succ (Nat.zero_le c))
    exact h1.trans (collectBound_ge_self c m _)

private lemma wordCollectList {G : Type} [Group G] [DecidableEq G] (S : Finset G) {c : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) :
    ∀ (gens : List (Fin c × G)),
      (∀ p ∈ gens, p.2 ∈ nilpLayer S p.1.1) →
      gens.Pairwise (fun p q => p.1 ≤ q.1) →
      (∀ q ∈ gens, ∀ p : Fin c × G, q.1 < p.1 → p.2 ∈ nilpLayer S p.1.1 → p ∈ gens) →
      ∀ (w : List (Fin c × G)) (B : ℕ),
        WordValid S w →
        (∀ p ∈ w, p ∈ gens) →
        (∀ j : Fin c, wordCnt w j ≤ B) →
        ∃ es : Fin gens.length → ℤ,
          (∀ i : Fin gens.length, (es i).natAbs ≤ collectBound c gens.length B) ∧
          wordEval w = (List.ofFn fun i : Fin gens.length => (gens.get i).2 ^ es i).prod := by
  intro gens
  induction gens with
  | nil =>
    intro _ _ _ w B _ hw_in _
    have hnil : w = [] := by
      cases w with
      | nil => rfl
      | cons hd _ => exact absurd (hw_in hd (List.mem_cons_self ..)) List.not_mem_nil
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hnil, wordEval]⟩
  | cons hd tl ih =>
    intro hgens_val hgens_pw hgens_cl w B hw_val hw_in hB
    rcases hd with ⟨k, a⟩
    have ha : a ∈ nilpLayer S k.1 := hgens_val (k, a) (List.mem_cons_self ..)
    have htl_val : ∀ p ∈ tl, p.2 ∈ nilpLayer S p.1.1 :=
      fun p hp => hgens_val p (List.mem_cons_of_mem _ hp)
    have hpw := List.pairwise_cons.mp hgens_pw
    have htl_ge : ∀ p ∈ tl, k ≤ p.1 := hpw.1
    have htl_pw : tl.Pairwise (fun p q => p.1 ≤ q.1) := hpw.2
    have htl_cl : ∀ q ∈ tl, ∀ p : Fin c × G, q.1 < p.1 → p.2 ∈ nilpLayer S p.1.1 → p ∈ tl := by
      intro q hq p hqp hpv
      have hkp : k < p.1 := lt_of_le_of_lt (htl_ge q hq) hqp
      have hmem := hgens_cl q (List.mem_cons_of_mem _ hq) p hqp hpv
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd rfl (ne_of_lt hkp)
      · exact hmem'
    have hw_ge : ∀ p ∈ w, k ≤ p.1 := by
      intro p hp
      rcases List.mem_cons.mp (hw_in p hp) with rfl | hp'
      · exact le_rfl
      · exact htl_ge p hp'
    have hfilt_le : (w.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length ≤ B := by
      have h1 : (w.filter fun p => decide (p.1 = k ∧ (p.2 = a ∨ p.2 = a⁻¹))).length ≤ wordCnt w k := by
        unfold wordCnt
        clear hw_val hw_in hB hw_ge htl_ge htl_pw htl_val htl_cl ha hgens_val hgens_pw hgens_cl
        induction w with
        | nil => simp
        | cons x xs ihw =>
          simp only [List.filter_cons]
          by_cases h1 : x.1 = k ∧ (x.2 = a ∨ x.2 = a⁻¹)
          · simp only [decide_eq_true h1, decide_eq_true h1.1, ↓reduceIte, List.length_cons]
            omega
          · by_cases h2 : x.1 = k
            · simp only [decide_eq_false h1, decide_eq_true h2, Bool.false_eq_true, ↓reduceIte,
                List.length_cons]
              omega
            · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
              exact ihw
      exact h1.trans (hB k)
    let Q : Fin c × G → Prop := fun p => p.2 ∈ nilpLayer S p.1.1 → p ∈ (k, a) :: tl
    have hQ_gt : ∀ p : Fin c × G, k < p.1 → Q p :=
      fun p hkp hpv => hgens_cl (k, a) (List.mem_cons_self ..) p hkp hpv
    rcases wordCollectOneAux S hc k a ha Q hQ_gt B B 0 w hw_val hw_ge
      (fun p hp _ => hw_in p hp) hfilt_le (fun j _ => by simpa using hB j) with
      ⟨e0, w', he0, hw'_val, hw'_ge, hw'_Q, heval', hcnt'⟩
    have hw'_in_tl : ∀ p ∈ w', p ∈ tl := by
      intro p hp
      have hmem := (hw'_Q p hp).1 (hw'_val p hp)
      have hnot := (hw'_Q p hp).2
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact absurd ⟨rfl, Or.inl rfl⟩ hnot
      · exact hmem'
    have hw'_B' : ∀ j : Fin c, wordCnt w' j ≤ (B + 1) ^ (c + 1) := by
      intro j
      by_cases hkj : k ≤ j
      · have h1 := hcnt' j hkj
        have hsub_le : j.1 - k.1 ≤ c := Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_lt j.2)
        calc
          wordCnt w' j ≤ (0 + B + 1) ^ (j.1 - k.1) * B := h1
          _ = (B + 1) ^ (j.1 - k.1) * B := by rw [zero_add]
          _ ≤ (B + 1) ^ c * (B + 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos B) hsub_le) (Nat.le_succ B)
          _ = (B + 1) ^ (c + 1) := (pow_succ _ _).symm
      · have hzero : wordCnt w' j = 0 := by
          unfold wordCnt
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro p hp
          simp only [decide_eq_true_eq]
          intro hpeq
          exact hkj (hpeq ▸ hw'_ge p hp)
        rw [hzero]
        exact Nat.zero_le _
    rcases ih htl_val htl_pw htl_cl w' ((B + 1) ^ (c + 1)) hw'_val hw'_in_tl hw'_B' with
      ⟨es_tl, hes_tl, heval_tl⟩
    let es : Fin ((k, a) :: tl).length → ℤ := Fin.cons e0 es_tl
    refine ⟨es, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [es, Fin.cons_zero, List.length_cons]
        exact he0.trans (collectBound_ge_self c (tl.length + 1) B)
      · intro j
        simp only [es, Fin.cons_succ, List.length_cons, collectBound]
        exact hes_tl j
    · rw [heval', heval_tl]
      simp only [List.length_cons, List.ofFn_succ, List.prod_cons, es, Fin.cons_zero, Fin.cons_succ]
      rfl

private lemma mem_wordBall_exists_layer0 {G : Type} [Group G] (S : Finset G) {c : ℕ}
    (hc_pos : 0 < c) :
    ∀ (r : ℕ) {g : G}, g ∈ wordBall S r →
      ∃ w : List (Fin c × G),
        @WordValid G _ (Classical.decEq G) S c w ∧ w.length ≤ r ∧ wordEval w = g := by
  let _ := Classical.decEq G
  intro r
  induction r with
  | zero =>
    intro g hg
    simp only [wordBall, Finset.mem_singleton] at hg
    subst hg
    exact ⟨[], fun _ h => absurd h List.not_mem_nil, le_rfl, rfl⟩
  | succ r ih =>
    intro g hg
    unfold wordBall at hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases ih hg with ⟨w, hval, hlen, hev⟩
      exact ⟨w, hval, hlen.trans (Nat.le_succ r), hev⟩
    · rcases Finset.mem_biUnion.mp hg with ⟨g₀, hg₀, hgs⟩
      rcases Finset.mem_image.mp hgs with ⟨s, hs, rfl⟩
      rcases ih hg₀ with ⟨w, hval, hlen, hev⟩
      have hs0 : s ∈ nilpLayer S 0 := hs
      refine ⟨w ++ [(⟨0, hc_pos⟩, s)], ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hval p hp
        · simp only [List.mem_singleton] at hp
          rw [hp]
          exact hs0
      · simp only [List.length_append, List.length_singleton]
        omega
      · rw [wordEval_append, hev]
        simp [wordEval]

lemma hasPolynomialGrowth_of_isNilpotent {G : Type} [Group G] [Group.FG G] [Group.IsNilpotent G] :
    HasPolynomialGrowth G := by
  let _ := Classical.decEq G
  obtain ⟨S, hS⟩ := group_fg_iff_finset.mp (inferInstance : Group.FG G)
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  by_cases hc0 : c = 0
  · subst hc0
    have hbot : (⊤ : Subgroup G) = ⊥ := hc
    refine ⟨S, hS, 1, 0, fun r => ?_⟩
    have hsub : wordBall S r ⊆ ({1} : Finset G) := by
      intro x _
      have hx : x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top x
      exact Finset.mem_singleton.mpr (Subgroup.mem_bot.mp hx)
    simpa using Finset.card_le_card hsub
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
    let gens : List (Fin c × G) :=
      (List.finRange c).flatMap fun k => (nilpLayer S k.1).toList.map fun g => (k, g)
    have hgens_val : ∀ p ∈ gens, p.2 ∈ nilpLayer S p.1.1 := by
      intro p hp
      rcases List.mem_flatMap.mp hp with ⟨k, _, hpk⟩
      rcases List.mem_map.mp hpk with ⟨g, hg, rfl⟩
      exact Finset.mem_toList.mp hg
    have hgens_all : ∀ p : Fin c × G, p.2 ∈ nilpLayer S p.1.1 → p ∈ gens := by
      intro p hp
      refine List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1, ?_⟩
      exact List.mem_map.mpr ⟨p.2, Finset.mem_toList.mpr hp, rfl⟩
    have hgens_pw : gens.Pairwise (fun p q => p.1 ≤ q.1) := by
      dsimp [gens]
      rw [List.pairwise_flatMap]
      refine ⟨fun k _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall fun _ _ => trivial)
      · have hfr : (List.finRange c).Pairwise (fun a b : Fin c => a < b) :=
          List.pairwise_lt_finRange c
        refine List.Pairwise.imp (fun hab => ?_) hfr
        intro p hp q hq
        rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
        exact le_of_lt hab
    rcases collectBound_le_poly c gens.length with ⟨C₀, d₀, hC₀⟩
    let P := gens.length
    refine ⟨S, hS, (2 * C₀ + 1) ^ P, d₀ * P, fun r => ?_⟩
    let B := collectBound c P r
    let box : Finset (Fin P → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) (B : ℤ)
    let evalTuple : (Fin P → ℤ) → G := fun es =>
      (List.ofFn fun i : Fin P => (gens.get i).2 ^ es i).prod
    have hsub : wordBall S r ⊆ box.image evalTuple := by
      intro g hg
      rcases mem_wordBall_exists_layer0 S hc_pos r hg with ⟨w, hw_val, hw_len, hw_eval⟩
      have hw_in : ∀ p ∈ w, p ∈ gens := fun p hp => hgens_all p (hw_val p hp)
      have hw_cnt : ∀ j : Fin c, wordCnt w j ≤ r := fun j =>
        (List.length_filter_le _ _).trans hw_len
      rcases wordCollectList S hc gens hgens_val hgens_pw (fun _ _ p _ hpv => hgens_all p hpv)
        w r hw_val hw_in hw_cnt with ⟨es, hes, hev⟩
      refine Finset.mem_image.mpr ⟨es, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hi : (es i).natAbs ≤ B := hes i
        omega
      · exact hev.symm.trans hw_eval
    have hcard_box : box.card = (2 * B + 1) ^ P := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      simp only [Int.card_Icc]
      omega
    have hB_le : 2 * B + 1 ≤ (2 * C₀ + 1) * (r + 1) ^ d₀ := by
      have h1 : B ≤ C₀ * (r + 1) ^ d₀ := hC₀ r
      have h2 : 1 ≤ (r + 1) ^ d₀ := Nat.one_le_pow _ _ (Nat.succ_pos r)
      calc
        2 * B + 1 ≤ 2 * (C₀ * (r + 1) ^ d₀) + (r + 1) ^ d₀ := by omega
        _ = (2 * C₀ + 1) * (r + 1) ^ d₀ := by ring
    calc
      (wordBall S r).card ≤ (box.image evalTuple).card := Finset.card_le_card hsub
      _ ≤ box.card := Finset.card_image_le
      _ = (2 * B + 1) ^ P := hcard_box
      _ ≤ ((2 * C₀ + 1) * (r + 1) ^ d₀) ^ P := Nat.pow_le_pow_left hB_le P
      _ = (2 * C₀ + 1) ^ P * (r + 1) ^ (d₀ * P) := by rw [mul_pow, ← pow_mul]

end NilpotentGrowth

/-! ### Section 5: Subgroup-Noetherianity of poly-ℤ groups and Fitting's theorem -/

section PolycyclicAndFitting

/-- A group has all subgroups finitely generated (equivalently, satisfies ACC on subgroups). -/
def AllSubgroupsFG (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, Group.FG H

lemma allSubgroupsFG_multiplicative_int : AllSubgroupsFG (Multiplicative ℤ) := by
  intro H
  let A : AddSubgroup ℤ := H.toAddSubgroup
  have hcyclic : ∃ a : ℤ, A = AddSubgroup.zmultiples a := by
    let I : Ideal ℤ :=
      { carrier := A
        add_mem' := A.add_mem'
        zero_mem' := A.zero_mem'
        smul_mem' := fun c x hx => by
          simpa [smul_eq_mul] using A.zsmul_mem hx c }
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I
    refine ⟨a, ?_⟩
    ext x
    change x ∈ I ↔ x ∈ AddSubgroup.zmultiples a
    rw [ha, Ideal.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp [mul_comm]⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, by simp [mul_comm]⟩
  rcases hcyclic with ⟨a, ha⟩
  rw [Group.fg_iff_subgroup_fg]
  refine ⟨{Multiplicative.ofAdd a}, ?_⟩
  ext x
  rw [Finset.coe_singleton]
  change x ∈ Subgroup.closure {Multiplicative.ofAdd a} ↔ Multiplicative.toAdd x ∈ A
  rw [ha, Subgroup.mem_closure_singleton, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg Multiplicative.toAdd hk
    simpa [zsmul_eq_mul] using this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Multiplicative.toAdd.injective
    simpa [zsmul_eq_mul] using hk

lemma allSubgroupsFG_semidirect {N Q : Type} [Group N] [Group Q] {φ : Q →* MulAut N}
    (hN : AllSubgroupsFG N) (hQ : AllSubgroupsFG Q) : AllSubgroupsFG (N ⋊[φ] Q) := by
  classical
  intro H
  let HN : Subgroup N := H.comap SemidirectProduct.inl
  let HQ : Subgroup Q := H.map SemidirectProduct.rightHom
  obtain ⟨SN, hSN⟩ := group_fg_iff_finset.mp (hN HN)
  obtain ⟨SQ, hSQ⟩ := group_fg_iff_finset.mp (hQ HQ)
  have hlift : ∀ q : HQ, ∃ h : H, SemidirectProduct.rightHom h.1 = q.1 := by
    rintro ⟨q, hq⟩
    rcases hq with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  choose liftQ hliftQ using hlift
  let S : Finset H :=
    (SN.image fun n => (⟨SemidirectProduct.inl n.1, n.2⟩ : H)) ∪ SQ.image liftQ
  rw [group_fg_iff_finset]
  refine ⟨S, eq_top_iff.mpr fun h _ => ?_⟩
  let q : HQ := ⟨SemidirectProduct.rightHom h.1, ⟨h.1, h.2, rfl⟩⟩
  have hq_mem : q ∈ Subgroup.closure (SQ : Set HQ) := by rw [hSQ]; trivial
  have hq_lift : ∃ w ∈ Subgroup.closure (S : Set H),
      SemidirectProduct.rightHom w.1 = q.1 := by
    refine Subgroup.closure_induction
      (p := fun y _ => ∃ w ∈ Subgroup.closure (S : Set H), SemidirectProduct.rightHom w.1 = y.1)
      ?_ ?_ ?_ ?_ hq_mem
    · intro y hy
      refine ⟨liftQ y, Subgroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_coe.mp hy, rfl⟩))),
        hliftQ y⟩
    · exact ⟨1, one_mem _, map_one _⟩
    · rintro y₁ y₂ _ _ ⟨w₁, hw₁, hr₁⟩ ⟨w₂, hw₂, hr₂⟩
      exact ⟨w₁ * w₂, mul_mem hw₁ hw₂, by simp [map_mul, hr₁, hr₂]⟩
    · rintro y _ ⟨w, hw, hr⟩
      exact ⟨w⁻¹, inv_mem hw, by simp [map_inv, hr]⟩
  rcases hq_lift with ⟨w, hw_cl, hw_r⟩
  have hker : h.1 * w.1⁻¹ ∈ SemidirectProduct.rightHom.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hw_r]
    exact mul_inv_cancel _
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom] at hker
  rcases hker with ⟨n, hn_eq⟩
  have hn_mem : n ∈ HN := by
    change SemidirectProduct.inl n ∈ H
    rw [hn_eq]
    exact mul_mem h.2 (inv_mem w.2)
  have hn_cl : (⟨n, hn_mem⟩ : HN) ∈ Subgroup.closure (SN : Set HN) := by rw [hSN]; trivial
  have hinl_cl : (⟨SemidirectProduct.inl n, hn_mem⟩ : H) ∈ Subgroup.closure (S : Set H) := by
    refine Subgroup.closure_induction
      (p := fun m _ => (⟨SemidirectProduct.inl m.1, m.2⟩ : H) ∈ Subgroup.closure (S : Set H))
      ?_ ?_ ?_ ?_ hn_cl
    · intro m hm
      exact Subgroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, Finset.mem_coe.mp hm, rfl⟩)))
    · have h1 : (⟨SemidirectProduct.inl (1 : N), one_mem HN⟩ : H) = 1 :=
        Subtype.ext (map_one SemidirectProduct.inl)
      change (⟨SemidirectProduct.inl (1 : N), one_mem HN⟩ : H) ∈ Subgroup.closure (S : Set H)
      rw [h1]
      exact one_mem _
    · intro m₁ m₂ _ _ hm₁ hm₂
      have hm : (⟨SemidirectProduct.inl (m₁ * m₂).1, (m₁ * m₂).2⟩ : H) =
          (⟨SemidirectProduct.inl m₁.1, m₁.2⟩ : H) * (⟨SemidirectProduct.inl m₂.1, m₂.2⟩ : H) :=
        Subtype.ext (map_mul SemidirectProduct.inl m₁.1 m₂.1)
      rw [hm]
      exact mul_mem hm₁ hm₂
    · intro m _ hm
      have hi : (⟨SemidirectProduct.inl m⁻¹.1, m⁻¹.2⟩ : H) =
          (⟨SemidirectProduct.inl m.1, m.2⟩ : H)⁻¹ :=
        Subtype.ext (map_inv SemidirectProduct.inl m.1)
      rw [hi]
      exact inv_mem hm
  have hh_eq : h = (⟨SemidirectProduct.inl n, hn_mem⟩ : H) * w := by
    apply Subtype.ext
    change h.1 = SemidirectProduct.inl n * w.1
    rw [hn_eq, inv_mul_cancel_right]
  rw [hh_eq]
  exact mul_mem hinl_cl hw_cl

lemma allSubgroupsFG_towerGroup : ∀ {n : ℕ} (T : PolyZTower n), AllSubgroupsFG (TowerGroup T)
  | 0, _ => allSubgroupsFG_multiplicative_int
  | _ + 1, ⟨T, _⟩ => allSubgroupsFG_semidirect (allSubgroupsFG_towerGroup T) allSubgroupsFG_multiplicative_int

lemma fg_of_allSubgroupsFG {G : Type} [Group G] (hG : AllSubgroupsFG G) : Group.FG G := by
  have : Group.FG (⊤ : Subgroup G) := hG ⊤
  exact Group.fg_of_surjective (f := (Subgroup.topEquiv (G := G) : (⊤ : Subgroup G) →* G))
    (Subgroup.topEquiv (G := G)).surjective

lemma exists_max_of_allSubgroupsFG_directed {G : Type} [Group G] (hG : AllSubgroupsFG G)
    (P : Subgroup G → Prop) (hbot : P ⊥) (hsup : ∀ A B, P A → P B → P (A ⊔ B)) :
    ∃ M : Subgroup G, P M ∧ ∀ N : Subgroup G, P N → N ≤ M := by
  by_contra hno
  push Not at hno
  have hstep : ∀ A : Subgroup G, P A → ∃ B : Subgroup G, P B ∧ A < B := by
    intro A hA
    rcases hno A hA with ⟨N, hN, hnotle⟩
    refine ⟨A ⊔ N, hsup A N hA hN, lt_of_le_of_ne le_sup_left ?_⟩
    intro heq
    exact hnotle (heq ▸ le_sup_right)
  choose next hnext_P hnext_lt using hstep
  let chain : ℕ → {A : Subgroup G // P A} :=
    Nat.rec ⟨⊥, hbot⟩ fun _ prev => ⟨next prev.1 prev.2, hnext_P prev.1 prev.2⟩
  have hmono : StrictMono (fun k => (chain k).1) :=
    strictMono_nat_of_lt_succ fun k => hnext_lt (chain k).1 (chain k).2
  let U : Subgroup G := ⨆ k : ℕ, (chain k).1
  have hU_fg : U.FG := (Group.fg_iff_subgroup_fg U).mp (hG U)
  rcases hU_fg with ⟨S, hS_eq⟩
  have hmem_U : ∀ x ∈ S, ∃ k : ℕ, x ∈ (chain k).1 := by
    intro x hx
    have hxU : x ∈ U := hS_eq ▸ Subgroup.subset_closure (Finset.mem_coe.mpr hx)
    have hdir : Directed (· ≤ ·) (fun k => (chain k).1) := hmono.monotone.directed_le
    exact (Subgroup.mem_iSup_of_directed hdir).mp hxU
  choose idx hidx using hmem_U
  classical
  let K : ℕ := S.attach.sup fun x => idx x.1 x.2
  have hU_le : U ≤ (chain K).1 := by
    rw [← hS_eq, Subgroup.closure_le]
    intro x hx
    have hxS : x ∈ S := Finset.mem_coe.mp hx
    have hxK : idx x hxS ≤ K :=
      Finset.le_sup (f := fun y : {z // z ∈ S} => idx y.1 y.2) (Finset.mem_attach S ⟨x, hxS⟩)
    exact hmono.monotone hxK (hidx x hxS)
  have hlt : (chain K).1 < (chain (K + 1)).1 := hmono (Nat.lt_succ_self K)
  have hle : (chain (K + 1)).1 ≤ (chain K).1 := (le_iSup (fun k => (chain k).1) (K + 1)).trans hU_le
  exact not_le_of_gt hlt hle

/-! Fitting's theorem: the join of two normal nilpotent subgroups is normal and nilpotent. -/

private lemma normal_commutator_of_normal {G : Type} [Group G]
    (A B : Subgroup G) [A.Normal] [B.Normal] : (⁅A, B⁆ : Subgroup G).Normal := by
  constructor
  intro x hx g
  refine Subgroup.closure_induction
    (p := fun y _ => g * y * g⁻¹ ∈ (⁅A, B⁆ : Subgroup G)) ?_ ?_ ?_ ?_ hx
  · rintro y ⟨a, ha, b, hb, rfl⟩
    rw [conjugate_commutatorElement]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.Normal.conj_mem inferInstance a ha g)
      (Subgroup.Normal.conj_mem inferInstance b hb g)
  · simp
  · intro y z _ _ hy hz
    have : g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) := by group
    rw [this]
    exact mul_mem hy hz
  · intro y _ hy
    have : g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ := by group
    rw [this]
    exact inv_mem hy

private lemma normal_sup_of_normal {G : Type} [Group G]
    (A B : Subgroup G) [A.Normal] [B.Normal] : (A ⊔ B).Normal := by
  constructor
  intro x hx g
  rw [Subgroup.sup_eq_closure] at hx ⊢
  refine Subgroup.closure_induction
    (p := fun y _ => g * y * g⁻¹ ∈ Subgroup.closure ((A : Set G) ∪ (B : Set G))) ?_ ?_ ?_ ?_ hx
  · rintro y (hy | hy)
    · exact Subgroup.subset_closure (Or.inl (Subgroup.Normal.conj_mem inferInstance y hy g))
    · exact Subgroup.subset_closure (Or.inr (Subgroup.Normal.conj_mem inferInstance y hy g))
  · simp
  · intro y z _ _ hy hz
    have : g * (y * z) * g⁻¹ = (g * y * g⁻¹) * (g * z * g⁻¹) := by group
    rw [this]; exact mul_mem hy hz
  · intro y _ hy
    have : g * y⁻¹ * g⁻¹ = (g * y * g⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem hy

private lemma isNilpotent_of_le_subgroup {G : Type} [Group G] {A B : Subgroup G}
    (hAB : A ≤ B) (hB : Group.IsNilpotent B) : Group.IsNilpotent A := by
  obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries B).mp hB
  rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
  refine ⟨c, le_antisymm ?_ bot_le⟩
  have hmono : ∀ n : ℕ, A.lowerCentralSeries n ≤ B.lowerCentralSeries n := by
    intro n
    induction n with
    | zero => exact hAB
    | succ n ih => exact Subgroup.commutator_mono ih hAB
  exact (hmono c).trans hc.le

private lemma commutator_sup_right_le {G : Type} [Group G]
    (N A B : Subgroup G) [N.Normal] [A.Normal] [B.Normal] :
    ⁅N, A ⊔ B⁆ ≤ ⁅N, A⁆ ⊔ ⁅N, B⁆ := by
  let K : Subgroup G := ⁅N, A⁆ ⊔ ⁅N, B⁆
  have : (⁅N, A⁆ : Subgroup G).Normal := normal_commutator_of_normal N A
  have : (⁅N, B⁆ : Subgroup G).Normal := normal_commutator_of_normal N B
  have : K.Normal := normal_sup_of_normal _ _
  let S : Subgroup G :=
    { carrier := {x : G | ∀ n ∈ N, ⁅n, x⁆ ∈ K}
      one_mem' := fun n _ => by simp
      mul_mem' := fun {x y} hx hy n hn => by
        have h : ⁅n, x * y⁆ = ⁅n, x⁆ * (x * ⁅n, y⁆ * x⁻¹) := by
          rw [commutatorElement_mul_right_eq_mul_conj]; group
        rw [h]
        exact mul_mem (hx n hn) (Subgroup.Normal.conj_mem inferInstance _ (hy n hn) x)
      inv_mem' := fun {x} hx n hn => by
        rw [commutatorElement_inv_right, ← commutatorElement_inv]
        simpa using Subgroup.Normal.conj_mem inferInstance _ (inv_mem (hx n hn)) x⁻¹ }
  have hAB : A ⊔ B ≤ S := sup_le
    (fun a ha n hn => Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator hn ha))
    (fun b hb n hn => Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator hn hb))
  rw [Subgroup.commutator_le]
  intro n hn x hx
  exact hAB hx n hn

private lemma commutator_sup_left_le {G : Type} [Group G]
    (A B N : Subgroup G) [A.Normal] [B.Normal] [N.Normal] :
    ⁅A ⊔ B, N⁆ ≤ ⁅A, N⁆ ⊔ ⁅B, N⁆ := by
  rw [Subgroup.commutator_comm, Subgroup.commutator_comm A N, Subgroup.commutator_comm B N]
  exact commutator_sup_right_le N A B

private lemma normal_finset_sup_of_normal {G : Type} [Group G] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Subgroup G) (hf : ∀ i ∈ s, (f i).Normal) :
    (s.sup f).Normal := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t _ iht =>
    rw [Finset.sup_insert]
    have := hf b (Finset.mem_insert_self b t)
    have := iht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact normal_sup_of_normal _ _

private lemma commutator_finset_sup_left_le {G : Type} [Group G] {ι : Type*}
    (s : Finset ι) (f : ι → Subgroup G) (N : Subgroup G) [N.Normal]
    (hf : ∀ i ∈ s, (f i).Normal) :
    ⁅s.sup f, N⁆ ≤ s.sup fun i => ⁅f i, N⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Normal := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, (f i).Normal := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsup_norm : (s.sup f).Normal := normal_finset_sup_of_normal s f hfs
    rw [Finset.sup_insert, Finset.sup_insert]
    exact (commutator_sup_left_le (f a) (s.sup f) N).trans (sup_le_sup_left (ih hfs) _)

private def shiftedLCS {G : Type} [Group G] (A : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊤
  | k + 1 => A.lowerCentralSeries k

private lemma shiftedLCS_normal {G : Type} [Group G] (A : Subgroup G) [A.Normal] :
    ∀ k : ℕ, (shiftedLCS A k).Normal
  | 0 => by simp [shiftedLCS]
  | k + 1 => by
    simp only [shiftedLCS]
    exact Subgroup.lowerCentralSeries_normal A k

private lemma commutator_shiftedLCS_le {G : Type} [Group G] (A : Subgroup G) [A.Normal] (k : ℕ) :
    ⁅shiftedLCS A k, A⁆ ≤ shiftedLCS A (k + 1) := by
  cases k with
  | zero =>
    simp only [shiftedLCS, Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_le_right (H₁ := ⊤) (H₂ := A)
  | succ k =>
    simp only [shiftedLCS, Subgroup.lowerCentralSeries_succ]
    exact le_rfl

lemma isNilpotent_sup_of_normal {G : Type} [Group G] (A B : Subgroup G)
    [A.Normal] [B.Normal] (hA : Group.IsNilpotent A) (hB : Group.IsNilpotent B) :
    Group.IsNilpotent (A ⊔ B : Subgroup G) := by
  obtain ⟨a, ha⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries A).mp hA
  obtain ⟨b, hb⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries B).mp hB
  rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
  let F : ℕ → Subgroup G := fun n =>
    (Finset.range (n + 2)).sup fun i => shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i)
  have hmain : ∀ n : ℕ, (A ⊔ B).lowerCentralSeries n ≤ F n := by
    intro n
    induction n with
    | zero =>
      simp only [Subgroup.lowerCentralSeries_zero, F]
      refine sup_le ?_ ?_
      · have h1 : (1 : ℕ) ∈ Finset.range 2 := Finset.mem_range.mpr (by omega)
        have hle := Finset.le_sup (f := fun i => shiftedLCS A i ⊓ shiftedLCS B (1 - i)) h1
        simpa [shiftedLCS] using hle
      · have h0 : (0 : ℕ) ∈ Finset.range 2 := Finset.mem_range.mpr (by omega)
        have hle := Finset.le_sup (f := fun i => shiftedLCS A i ⊓ shiftedLCS B (1 - i)) h0
        simpa [shiftedLCS] using hle
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      have hstep1 : ⁅(A ⊔ B).lowerCentralSeries n, A ⊔ B⁆ ≤ ⁅F n, A ⊔ B⁆ :=
        Subgroup.commutator_mono ih le_rfl
      have hFn_norm : ∀ i ∈ Finset.range (n + 2),
          (shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i)).Normal := by
        intro i _
        have := shiftedLCS_normal A i
        have := shiftedLCS_normal B (n + 1 - i)
        exact Subgroup.normal_inf_normal _ _
      have : (A ⊔ B).Normal := normal_sup_of_normal A B
      have hstep2 := commutator_finset_sup_left_le (Finset.range (n + 2))
        (fun i => shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i)) (A ⊔ B) hFn_norm
      refine (hstep1.trans hstep2).trans (Finset.sup_le fun i hi => ?_)
      have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have := shiftedLCS_normal A i
      have := shiftedLCS_normal B (n + 1 - i)
      have : (shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i)).Normal := Subgroup.normal_inf_normal _ _
      refine (commutator_sup_right_le (shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i)) A B).trans ?_
      refine sup_le ?_ ?_
      · have hleA : ⁅shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i), A⁆ ≤
            shiftedLCS A (i + 1) ⊓ shiftedLCS B (n + 1 - i) := by
          refine le_inf ?_ ?_
          · exact (Subgroup.commutator_mono inf_le_left le_rfl).trans (commutator_shiftedLCS_le A i)
          · exact (Subgroup.commutator_le_left (H₁ := shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i)) (H₂ := A)).trans inf_le_right
        have hmem : i + 1 ∈ Finset.range (n + 1 + 2) := Finset.mem_range.mpr (by omega)
        have hsup := Finset.le_sup (f := fun j => shiftedLCS A j ⊓ shiftedLCS B (n + 1 + 1 - j)) hmem
        have hsub : n + 1 + 1 - (i + 1) = n + 1 - i := by omega
        rw [hsub] at hsup
        exact hleA.trans hsup
      · have hleB : ⁅shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i), B⁆ ≤
            shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i + 1) := by
          refine le_inf ?_ ?_
          · exact (Subgroup.commutator_le_left (H₁ := shiftedLCS A i ⊓ shiftedLCS B (n + 1 - i)) (H₂ := B)).trans inf_le_left
          · exact (Subgroup.commutator_mono inf_le_right le_rfl).trans
              (commutator_shiftedLCS_le B (n + 1 - i))
        have hmem : i ∈ Finset.range (n + 1 + 2) := Finset.mem_range.mpr (by omega)
        have hsup := Finset.le_sup (f := fun j => shiftedLCS A j ⊓ shiftedLCS B (n + 1 + 1 - j)) hmem
        have hsub : n + 1 + 1 - i = n + 1 - i + 1 := by omega
        rw [hsub] at hsup
        exact hleB.trans hsup
  refine ⟨a + b + 1, le_antisymm ((hmain (a + b + 1)).trans ?_) bot_le⟩
  refine Finset.sup_le fun i _ => ?_
  by_cases hi : a + 1 ≤ i
  · have hbotA : shiftedLCS A i = ⊥ := by
      cases i with
      | zero => omega
      | succ k =>
        simp only [shiftedLCS]
        exact le_antisymm ((Subgroup.lowerCentralSeries_antitone A (by omega : a ≤ k)).trans ha.le) bot_le
    rw [hbotA, bot_inf_eq]
  · have hbotB : shiftedLCS B (a + b + 1 + 1 - i) = ⊥ := by
      have hge : b + 1 ≤ a + b + 1 + 1 - i := by omega
      cases h : a + b + 1 + 1 - i with
      | zero => omega
      | succ k =>
        simp only [shiftedLCS]
        exact le_antisymm ((Subgroup.lowerCentralSeries_antitone B (by omega : b ≤ k)).trans hb.le) bot_le
    rw [hbotB, inf_bot_eq]

lemma fittingSubgroup_normal_and_nilpotent {G : Type} [Group G] (hG : AllSubgroupsFG G) :
    (fittingSubgroup G).Normal ∧ Group.IsNilpotent (fittingSubgroup G) := by
  have hbot : (⊥ : Subgroup G).Normal ∧ Group.IsNilpotent (⊥ : Subgroup G) :=
    ⟨inferInstance, inferInstance⟩
  have hsup : ∀ A B : Subgroup G,
      (A.Normal ∧ Group.IsNilpotent A) → (B.Normal ∧ Group.IsNilpotent B) →
      (A ⊔ B).Normal ∧ Group.IsNilpotent (A ⊔ B : Subgroup G) := by
    rintro A B ⟨hAn, hAnil⟩ ⟨hBn, hBnil⟩
    exact ⟨normal_sup_of_normal A B, isNilpotent_sup_of_normal A B hAnil hBnil⟩
  rcases exists_max_of_allSubgroupsFG_directed hG (fun N => N.Normal ∧ Group.IsNilpotent N)
    hbot hsup with ⟨M, hM, hmax⟩
  have heq : fittingSubgroup G = M := le_antisymm (sSup_le hmax) (le_sSup hM)
  rwa [heq]

lemma fittingSubgroup_finiteIndex_of_virtuallyNilpotent {G : Type} [Group G]
    (hVN : Group.IsVirtuallyNilpotent G) : (fittingSubgroup G).FiniteIndex := by
  rcases hVN with ⟨H, hHnil, hHfi⟩
  have : H.FiniteIndex := hHfi
  have : H.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore H
  have hcore_nil : Group.IsNilpotent H.normalCore := isNilpotent_of_le_subgroup H.normalCore_le hHnil
  have hle : H.normalCore ≤ fittingSubgroup G :=
    le_sSup (s := {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}) ⟨inferInstance, hcore_nil⟩
  exact Subgroup.finiteIndex_of_le hle

end PolycyclicAndFitting

/-! ### Section 6: Hall-Kaloujnine unipotency lifting and virtual nilpotency -/

section UnipotencyLifting

/-- Module finiteness of the additive abelianization of a finitely generated group. -/
lemma moduleFinite_additive_abelianization {H : Type} [Group H] [Group.FG H] :
    Module.Finite ℤ (Additive (Abelianization H)) := by
  obtain ⟨S, hS⟩ := group_fg_iff_finset.mp (inferInstance : Group.FG H)
  classical
  refine Module.finite_def.mpr ?_
  refine ⟨S.image (fun g => Additive.ofMul (Abelianization.of g)), ?_⟩
  rw [eq_top_iff]
  intro x _
  rcases Additive.ofMul.surjective x with ⟨y, rfl⟩
  induction y using QuotientGroup.induction_on with | H g =>
  have hg : g ∈ Subgroup.closure (S : Set H) := by rw [hS]; trivial
  refine Subgroup.closure_induction
    (p := fun z _ => Additive.ofMul (Abelianization.of z) ∈
      Submodule.span ℤ ((S.image fun a => Additive.ofMul (Abelianization.of a) : Finset _) : Set _))
    ?_ ?_ ?_ ?_ hg
  · intro z hz
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, Finset.mem_coe.mp hz, rfl⟩))
  · simp
  · intro z₁ z₂ _ _ h₁ h₂
    simpa [map_mul, ofMul_mul] using Submodule.add_mem _ h₁ h₂
  · intro z _ h₁
    simpa [map_inv, ofMul_inv] using Submodule.neg_mem _ h₁

/-- The torsion submodule of a finitely generated `ℤ`-module is finite. -/
lemma finite_torsion_of_moduleFinite {A : Type} [AddCommGroup A] [Module.Finite ℤ A] :
    Finite (Submodule.torsion ℤ A) := by
  have : IsNoetherian ℤ A := inferInstance
  have hfg : (Submodule.torsion ℤ A).FG := IsNoetherian.noetherian _
  rcases hfg with ⟨T, hT⟩
  have hall : ∀ x : T, ∃ n : ℕ, 0 < n ∧ (n : ℤ) • x.1 = 0 := by
    intro x
    have hx : x.1 ∈ Submodule.torsion ℤ A := hT ▸ Submodule.subset_span x.2
    rcases hx with ⟨a, ha⟩
    have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
    refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr ha0, ?_⟩
    rcases Int.natAbs_eq (a : ℤ) with heq | heq
    · rw [← heq]; exact ha
    · have : ((a : ℤ).natAbs : ℤ) = -(a : ℤ) := by omega
      rw [this, neg_smul]
      change -(a • x.1) = 0
      rw [ha, neg_zero]
  choose ord hord_pos hord_zero using hall
  let N : ℕ := ∏ x : T, ord x
  have hN_pos : 0 < N := Finset.prod_pos fun x _ => hord_pos x
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hN_kills : ∀ y : Submodule.torsion ℤ A, (N : ℤ) • y.1 = 0 := by
    intro y
    have hy : y.1 ∈ Submodule.span ℤ (T : Set A) := hT.symm ▸ y.2
    refine Submodule.span_induction (p := fun z _ => (N : ℤ) • z = 0) ?_ ?_ ?_ ?_ hy
    · intro z hz
      let xt : T := ⟨z, hz⟩
      have hdvd : ord xt ∣ N := Finset.dvd_prod_of_mem ord (Finset.mem_univ xt)
      rcases hdvd with ⟨k, hk⟩
      rw [hk, Nat.cast_mul, mul_comm, mul_smul, hord_zero xt, smul_zero]
    · simp
    · intro z₁ z₂ _ _ h₁ h₂
      rw [smul_add, h₁, h₂, add_zero]
    · intro c z _ hz
      rw [smul_comm, hz, smul_zero]
  let f : (T → ZMod N) → A := fun c => ∑ x : T, ((c x).val : ℤ) • x.1
  have hsurj : ∀ y : Submodule.torsion ℤ A, ∃ c : T → ZMod N, f c = y.1 := by
    intro y
    have hy : y.1 ∈ Submodule.span ℤ (T : Set A) := hT.symm ▸ y.2
    rcases (Finsupp.mem_span_iff_linearCombination ℤ (T : Set A) y.1).mp hy with ⟨l, hl⟩
    refine ⟨fun x => (l x : ZMod N), ?_⟩
    rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hdvd : (N : ℤ) ∣ (((l x : ZMod N).val : ℤ) - l x) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
          ZMod.natCast_zmod_val, sub_self]
      rcases hdvd with ⟨k, hk⟩
      have h1 : (((l x : ZMod N).val : ℤ) - l x) • x.1 = 0 := by
        rw [hk, mul_comm, mul_smul, hN_kills ⟨x.1, hT ▸ Submodule.subset_span x.2⟩, smul_zero]
      rw [sub_smul, sub_eq_zero] at h1
      exact h1
    · intro _; simp
  have hsurj' : Function.Surjective (fun c : T → ZMod N =>
      (⟨f c, Submodule.sum_mem _ fun x _ =>
        Submodule.smul_mem _ ((c x).val : ℤ) (hT ▸ Submodule.subset_span x.2)⟩ :
        Submodule.torsion ℤ A)) := by
    intro y
    rcases hsurj y with ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc⟩
  exact Finite.of_surjective _ hsurj'

/-- Every finitely generated group has a finite `ℤ`-basis on its torsion-free abelianization. -/
lemma exists_basis_tfAb {H : Type} [Group H] [Group.FG H] :
    ∃ (m : ℕ), Nonempty (Module.Basis (Fin m) ℤ (TorsionFreeAbelianization H)) := by
  have : Module.Finite ℤ (Additive (Abelianization H)) := moduleFinite_additive_abelianization
  have : Module.Finite ℤ (TorsionFreeAbelianization H) := inferInstance
  have : Module.Free ℤ (TorsionFreeAbelianization H) := Module.free_of_finite_type_torsion_free'
  let b₀ := Module.Free.chooseBasis ℤ (TorsionFreeAbelianization H)
  let ι := Module.Free.ChooseBasisIndex ℤ (TorsionFreeAbelianization H)
  let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ (TorsionFreeAbelianization H)
  exact ⟨Fintype.card ι, ⟨b₀.reindex (Fintype.equivFin ι)⟩⟩

lemma inducedTFAbEquiv_pow {H : Type} [Group H] (ψ : MulAut H) :
    ∀ k : ℕ, (inducedTFAbEquiv (ψ ^ k)).toLinearMap = (inducedTFAbEquiv ψ).toLinearMap ^ k
  | 0 => by
    apply LinearMap.ext; intro x
    induction x using Submodule.Quotient.induction_on with | H a =>
    rcases Additive.ofMul.surjective a with ⟨y, rfl⟩
    induction y using QuotientGroup.induction_on with | H g =>
    change Submodule.Quotient.mk (Additive.ofMul (MulEquiv.abelianizationCongr 1 (Abelianization.of g))) =
      Submodule.Quotient.mk (Additive.ofMul (Abelianization.of g))
    rw [abelianizationCongr_of]
    rfl
  | k + 1 => by
    have hcomp : ∀ (ψ₁ ψ₂ : MulAut H),
        (inducedTFAbEquiv (ψ₁ * ψ₂)).toLinearMap =
          (inducedTFAbEquiv ψ₁).toLinearMap * (inducedTFAbEquiv ψ₂).toLinearMap := by
      intro ψ₁ ψ₂
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with | H a =>
      rcases Additive.ofMul.surjective a with ⟨y, rfl⟩
      induction y using QuotientGroup.induction_on with | H g =>
      change Submodule.Quotient.mk (Additive.ofMul (MulEquiv.abelianizationCongr (ψ₁ * ψ₂) (Abelianization.of g))) =
        Submodule.Quotient.mk (Additive.ofMul (MulEquiv.abelianizationCongr ψ₁
          (MulEquiv.abelianizationCongr ψ₂ (Abelianization.of g))))
      rw [abelianizationCongr_of, abelianizationCongr_of, abelianizationCongr_of]
      rfl
    rw [pow_succ, hcomp, inducedTFAbEquiv_pow ψ k, pow_succ]

/-- The `ℤ`-linear automorphism of `Additive (Abelianization F)` induced by `ψ : MulAut F`. -/
def inducedAbLinEquiv {F : Type} [Group F] (ψ : MulAut F) :
    Additive (Abelianization F) ≃ₗ[ℤ] Additive (Abelianization F) :=
  let eMul : Abelianization F ≃* Abelianization F := MulEquiv.abelianizationCongr ψ
  ({ toFun := fun x => Additive.ofMul (eMul (Additive.toMul x))
     invFun := fun x => Additive.ofMul (eMul.symm (Additive.toMul x))
     left_inv := fun x => eMul.symm_apply_apply x
     right_inv := fun x => eMul.apply_symm_apply x
     map_add' := fun x y => eMul.map_mul x y } : Additive (Abelianization F) ≃+ Additive (Abelianization F)).toIntLinearEquiv

lemma inducedAbLinEquiv_pow {F : Type} [Group F] (ψ : MulAut F) :
    ∀ k : ℕ, (inducedAbLinEquiv (ψ ^ k)).toLinearMap = (inducedAbLinEquiv ψ).toLinearMap ^ k
  | 0 => by
    apply LinearMap.ext; intro x
    rcases Additive.ofMul.surjective x with ⟨y, rfl⟩
    induction y using QuotientGroup.induction_on with | H g =>
    change Additive.ofMul (MulEquiv.abelianizationCongr 1 (Abelianization.of g)) =
      Additive.ofMul (Abelianization.of g)
    rw [abelianizationCongr_of]
    rfl
  | k + 1 => by
    have hcomp : ∀ (ψ₁ ψ₂ : MulAut F),
        (inducedAbLinEquiv (ψ₁ * ψ₂)).toLinearMap =
          (inducedAbLinEquiv ψ₁).toLinearMap * (inducedAbLinEquiv ψ₂).toLinearMap := by
      intro ψ₁ ψ₂
      apply LinearMap.ext; intro x
      rcases Additive.ofMul.surjective x with ⟨y, rfl⟩
      induction y using QuotientGroup.induction_on with | H g =>
      change Additive.ofMul (MulEquiv.abelianizationCongr (ψ₁ * ψ₂) (Abelianization.of g)) =
        Additive.ofMul (MulEquiv.abelianizationCongr ψ₁
          (MulEquiv.abelianizationCongr ψ₂ (Abelianization.of g)))
      rw [abelianizationCongr_of, abelianizationCongr_of, abelianizationCongr_of]
      rfl
    rw [pow_succ, hcomp, inducedAbLinEquiv_pow ψ k, pow_succ]

lemma exists_unipotent_power_on_ab {F : Type} [Group F] [Group.FG F] (ψ₀ : MulAut F)
    (hq : HasQuasiUnipotentMatrix (inducedTFAbEquiv ψ₀)) :
    ∃ s d : ℕ, 0 < s ∧ ((inducedAbLinEquiv (ψ₀ ^ s)).toLinearMap - 1) ^ d = 0 := by
  rcases hq with ⟨m, b, M, _, hM_eq, hM_qu⟩
  rcases (isQuasiUnipotentMatrix_iff_pow_sub_one_pow_eq_zero M).mp hM_qu with ⟨r, hr_pos, hMr⟩
  have : Module.Finite ℤ (Additive (Abelianization F)) := moduleFinite_additive_abelianization
  have : Finite (Submodule.torsion ℤ (Additive (Abelianization F))) := finite_torsion_of_moduleFinite
  let T := Submodule.torsion ℤ (Additive (Abelianization F))
  let f₀ : Module.End ℤ (Additive (Abelianization F)) := (inducedAbLinEquiv (ψ₀ ^ r)).toLinearMap
  have hf₀_T : ∀ x ∈ T, f₀ x ∈ T := by
    rintro x ⟨a, hax⟩
    refine ⟨a, ?_⟩
    change (a : ℤ) • f₀ x = 0
    rw [← map_smul]
    change f₀ (a • x) = 0
    rw [hax, map_zero]
  have hf₀_inv_T : ∀ x ∈ T, (inducedAbLinEquiv (ψ₀ ^ r)).symm x ∈ T := by
    rintro x ⟨a, hax⟩
    refine ⟨a, ?_⟩
    change (a : ℤ) • (inducedAbLinEquiv (ψ₀ ^ r)).symm x = 0
    rw [← map_smul]
    change (inducedAbLinEquiv (ψ₀ ^ r)).symm (a • x) = 0
    rw [hax, map_zero]
  let σ : Equiv.Perm T :=
    { toFun := fun x => ⟨f₀ x.1, hf₀_T x.1 x.2⟩
      invFun := fun x => ⟨(inducedAbLinEquiv (ψ₀ ^ r)).symm x.1, hf₀_inv_T x.1 x.2⟩
      left_inv := fun x => Subtype.ext ((inducedAbLinEquiv (ψ₀ ^ r)).symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext ((inducedAbLinEquiv (ψ₀ ^ r)).apply_symm_apply x.1) }
  let dT : ℕ := orderOf σ
  have hdT_pos : 0 < dT := orderOf_pos σ
  let s : ℕ := r * dT
  have hs_pos : 0 < s := Nat.mul_pos hr_pos hdT_pos
  have hQ_r : ((inducedTFAbEquiv (ψ₀ ^ r)).toLinearMap - 1) ^ m = 0 := by
    have hmat : LinearMap.toMatrixAlgEquiv b (((inducedTFAbEquiv (ψ₀ ^ r)).toLinearMap - 1) ^ m) =
        (M ^ r - 1) ^ m := by
      rw [inducedTFAbEquiv_pow, map_pow, map_sub, map_pow, map_one]
      change (LinearMap.toMatrix b b (inducedTFAbEquiv ψ₀).toLinearMap ^ r - 1) ^ m = (M ^ r - 1) ^ m
      rw [← hM_eq]
    have hlin : LinearMap.toMatrixAlgEquiv b (((inducedTFAbEquiv (ψ₀ ^ r)).toLinearMap - 1) ^ m) = 0 := by
      rw [hmat, hMr]
    exact (LinearMap.toMatrixAlgEquiv b).injective (by simpa using hlin)
  have hQ_s : ((inducedTFAbEquiv (ψ₀ ^ s)).toLinearMap - 1) ^ m = 0 := by
    let g := (inducedTFAbEquiv (ψ₀ ^ r)).toLinearMap
    have hgs : (inducedTFAbEquiv (ψ₀ ^ s)).toLinearMap = g ^ dT := by
      dsimp [s, g]
      rw [inducedTFAbEquiv_pow, inducedTFAbEquiv_pow, pow_mul]
    rw [hgs]
    have hfac : g ^ dT - 1 = (g - 1) * (∑ j ∈ Finset.range dT, g ^ j) := by
      have := end_pow_sub_smul_eq_mul_geom g (1 : ℤ) dT
      simpa using this
    have hcomm : Commute (g - 1) (∑ j ∈ Finset.range dT, g ^ j) := by
      refine Commute.sum_right _ _ _ fun j _ => ?_
      exact (Commute.sub_left (Commute.refl g) (Commute.one_left g)).pow_right j
    rw [hfac, hcomm.mul_pow, hQ_r, zero_mul]
  have hT_fix : ∀ x ∈ T, (inducedAbLinEquiv (ψ₀ ^ s)).toLinearMap x = x := by
    intro x hx
    have hpow_σ : ∀ k : ℕ, ((f₀ ^ k) x : Additive (Abelianization F)) = ((σ ^ k) ⟨x, hx⟩).1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        rfl
    have heq : (inducedAbLinEquiv (ψ₀ ^ s)).toLinearMap = f₀ ^ dT := by
      dsimp [s, f₀]
      rw [inducedAbLinEquiv_pow, inducedAbLinEquiv_pow, pow_mul]
    rw [heq, hpow_σ dT, pow_orderOf_eq_one σ]
    rfl
  refine ⟨s, m + 1, hs_pos, ?_⟩
  ext x
  have hq_comm : ∀ k : ℕ, ∀ y : Additive (Abelianization F),
      Submodule.Quotient.mk (((inducedAbLinEquiv (ψ₀ ^ s)).toLinearMap - 1) ^ k <| y) =
        (((inducedTFAbEquiv (ψ₀ ^ s)).toLinearMap - 1) ^ k) (Submodule.Quotient.mk y) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      change Submodule.Quotient.mk (inducedAbLinEquiv (ψ₀ ^ s) _ - _) =
        inducedTFAbEquiv (ψ₀ ^ s) (Submodule.Quotient.mk _) - Submodule.Quotient.mk _
      rw [Submodule.Quotient.mk_sub]
      rfl
  have hmemT : (((inducedAbLinEquiv (ψ₀ ^ s)).toLinearMap - 1) ^ m) x ∈ T := by
    rw [← Submodule.Quotient.mk_eq_zero, hq_comm m x, hQ_s]
    rfl
  rw [pow_succ', Module.End.mul_apply]
  change (inducedAbLinEquiv (ψ₀ ^ s)).toLinearMap _ - (1 : Module.End ℤ _) _ = 0
  rw [Module.End.one_apply, hT_fix _ hmemT, sub_self]

/-- General bilinear unipotency lemma (no tensor products needed):
if `B : A →+ C →+ D` is equivariant for `fA, fC, fD`, and `(fA - 1)^p = 0`, `(fC - 1)^q = 0`,
then `(fD - 1)^(p + q)` kills `B a c`. -/
lemma bilinear_unipotent {A C D : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    (fA : Module.End ℤ A) (fC : Module.End ℤ C) (fD : Module.End ℤ D)
    (B : A →+ C →+ D) (heq : ∀ a c, fD (B a c) = B (fA a) (fC c)) :
    ∀ (k p q : ℕ), p + q = k →
      ∀ (a : A) (c : C), ((fA - 1) ^ p) a = 0 → ((fC - 1) ^ q) c = 0 →
        ((fD - 1) ^ k) (B a c) = 0 := by
  intro k
  induction k with
  | zero =>
    intro p q hpq a c ha _
    have hp0 : p = 0 := by omega
    subst hp0
    simp only [pow_zero, Module.End.one_apply] at ha
    simp [ha]
  | succ k ih =>
    intro p q hpq a c ha hc
    have hstep : (fD - 1) (B a c) = B ((fA - 1) a) (fC c) + B a ((fC - 1) c) := by
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, AddMonoidHom.sub_apply, heq]
      abel
    rw [pow_succ, Module.End.mul_apply, hstep, map_add]
    have h1 : ((fD - 1) ^ k) (B ((fA - 1) a) (fC c)) = 0 := by
      cases p with
      | zero =>
        simp only [pow_zero, Module.End.one_apply] at ha
        simp [ha]
      | succ p =>
        refine ih p q (by omega) ((fA - 1) a) (fC c) ?_ ?_
        · rw [← Module.End.mul_apply, ← pow_succ]
          exact ha
        · have hcomm : Commute ((fC - 1) ^ q) fC :=
            (Commute.sub_left (Commute.refl fC) (Commute.one_left fC)).pow_left q
          rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hc, map_zero]
    have h2 : ((fD - 1) ^ k) (B a ((fC - 1) c)) = 0 := by
      cases q with
      | zero =>
        simp only [pow_zero, Module.End.one_apply] at hc
        simp [hc]
      | succ q =>
        refine ih p q (by omega) a ((fC - 1) c) ha ?_
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hc
    rw [h1, h2, add_zero]

/-- Multiplicative lower central factor `L_k / L_{k+1}` of a group `F`. -/
private abbrev LcsQuot (F : Type) [Group F] (k : ℕ) : Type :=
  ((⊤ : Subgroup F).lowerCentralSeries k) ⧸
    ((⊤ : Subgroup F).lowerCentralSeries (k + 1)).subgroupOf ((⊤ : Subgroup F).lowerCentralSeries k)

private local instance instCommGroupLcsQuot (F : Type) [Group F] (k : ℕ) :
    CommGroup (LcsQuot F k) :=
  { (inferInstance : Group (LcsQuot F k)) with
    mul_comm := fun a b => by
      induction a using QuotientGroup.induction_on with | H x =>
      induction b using QuotientGroup.induction_on with | H y =>
      change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
      rw [QuotientGroup.eq]
      change (x * y)⁻¹.1 * (y * x).1 ∈ (⊤ : Subgroup F).lowerCentralSeries (k + 1)
      have hcomm : (x * y)⁻¹.1 * (y * x).1 = ⁅y.1⁻¹, x.1⁻¹⁆ := by
        rw [commutatorElement_def]
        change (x.1 * y.1)⁻¹ * (y.1 * x.1) = _
        group
      rw [hcomm, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (inv_mem y.2) trivial }

private lemma lcs_characteristic_mem {F : Type} [Group F] (ψ : MulAut F) (k : ℕ)
    {x : F} (hx : x ∈ (⊤ : Subgroup F).lowerCentralSeries k) :
    ψ x ∈ (⊤ : Subgroup F).lowerCentralSeries k := by
  have hchar : ((⊤ : Subgroup F).lowerCentralSeries k).Characteristic := inferInstance
  have hcomap := hchar.fixed ψ.symm
  have h1 : ψ x ∈ ((⊤ : Subgroup F).lowerCentralSeries k).comap ψ.symm.toMonoidHom := by
    change ψ.symm (ψ x) ∈ (⊤ : Subgroup F).lowerCentralSeries k
    simpa using hx
  rwa [hcomap] at h1

private def lcsAut {F : Type} [Group F] (ψ : MulAut F) (k : ℕ) :
    Module.End ℤ (Additive (LcsQuot F k)) :=
  let ψk : ((⊤ : Subgroup F).lowerCentralSeries k) →* ((⊤ : Subgroup F).lowerCentralSeries k) :=
    { toFun := fun x => ⟨ψ x.1, lcs_characteristic_mem ψ k x.2⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun x y => Subtype.ext (map_mul ψ x.1 y.1) }
  let qk : LcsQuot F k →* LcsQuot F k :=
    QuotientGroup.map _ _ ψk (fun x hx => lcs_characteristic_mem ψ (k + 1) hx)
  ({ toFun := fun x => Additive.ofMul (qk (Additive.toMul x))
     map_zero' := by change Additive.ofMul (qk 1) = 0; rw [map_one]; rfl
     map_add' := fun x y => by change Additive.ofMul (qk (Additive.toMul x * Additive.toMul y)) = _; rw [map_mul]; rfl } :
      Additive (LcsQuot F k) →+ Additive (LcsQuot F k)).toIntLinearMap

lemma lcsAut_unipotent {F : Type} [Group F] (ψ : MulAut F) {d₀ : ℕ}
    (h0 : ((inducedAbLinEquiv ψ).toLinearMap - 1) ^ d₀ = 0) :
    ∀ k : ℕ, ∃ d : ℕ, (lcsAut ψ k - 1) ^ d = 0 := by
  intro k
  induction k with
  | zero =>
    refine ⟨d₀, ?_⟩
    let eMul : LcsQuot F 0 ≃* Abelianization F :=
      { toFun := QuotientGroup.lift _ (Abelianization.of.comp (Subgroup.subtype _)) (fun x hx => by
          change Abelianization.of x.1 = 1
          rw [← MonoidHom.mem_ker, Abelianization.ker_of]
          exact hx)
        invFun := Abelianization.lift
          { toFun := fun g => QuotientGroup.mk ⟨g, trivial⟩
            map_one' := rfl
            map_mul' := fun a b => rfl }
        left_inv := fun q => by
          induction q using QuotientGroup.induction_on with | H x =>
          change Abelianization.lift _ (Abelianization.of x.1) = QuotientGroup.mk x
          rw [Abelianization.lift_apply_of]
          rfl
        right_inv := fun a => by
          induction a using QuotientGroup.induction_on with | H g =>
          change QuotientGroup.lift _ _ _ (Abelianization.lift _ (Abelianization.of g)) = Abelianization.of g
          rw [Abelianization.lift_apply_of]
          rfl
        map_mul' := map_mul _ }
    let eLin : Additive (LcsQuot F 0) ≃ₗ[ℤ] Additive (Abelianization F) :=
      ({ toFun := fun x => Additive.ofMul (eMul (Additive.toMul x))
         invFun := fun x => Additive.ofMul (eMul.symm (Additive.toMul x))
         left_inv := fun x => eMul.symm_apply_apply x
         right_inv := fun x => eMul.apply_symm_apply x
         map_add' := fun x y => eMul.map_mul x y } :
          Additive (LcsQuot F 0) ≃+ Additive (Abelianization F)).toIntLinearEquiv
    have hinter : ∀ x : Additive (LcsQuot F 0),
        eLin (lcsAut ψ 0 x) = (inducedAbLinEquiv ψ).toLinearMap (eLin x) := by
      intro x
      rcases Additive.ofMul.surjective x with ⟨q, rfl⟩
      induction q using QuotientGroup.induction_on with | H y =>
      change Additive.ofMul (Abelianization.of (ψ y.1)) =
        Additive.ofMul (MulEquiv.abelianizationCongr ψ (Abelianization.of y.1))
      rw [abelianizationCongr_of]
    have hinter_pow : ∀ n : ℕ, ∀ x : Additive (LcsQuot F 0),
        eLin (((lcsAut ψ 0 - 1) ^ n) x) = (((inducedAbLinEquiv ψ).toLinearMap - 1) ^ n) (eLin x) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ihn =>
        intro x
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
          LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
          map_sub, hinter, ihn]
    apply LinearMap.ext
    intro x
    apply eLin.injective
    rw [hinter_pow d₀ x, h0]
    simp
  | succ k ih =>
    rcases ih with ⟨dk, hdk⟩
    let A := Additive (LcsQuot F k)
    let C := Additive (Abelianization F)
    let D := Additive (LcsQuot F (k + 1))
    have hcomm_left_mul : ∀ (x₁ x₂ : (⊤ : Subgroup F).lowerCentralSeries k) (y : F),
        (QuotientGroup.mk ⟨⁅x₁.1 * x₂.1, y⁆,
          Subgroup.commutator_mem_commutator (mul_mem x₁.2 x₂.2) (Subgroup.mem_top y)⟩ : LcsQuot F (k + 1)) =
        QuotientGroup.mk ⟨⁅x₁.1, y⁆, Subgroup.commutator_mem_commutator x₁.2 (Subgroup.mem_top y)⟩ *
        QuotientGroup.mk ⟨⁅x₂.1, y⁆, Subgroup.commutator_mem_commutator x₂.2 (Subgroup.mem_top y)⟩ := by
      intro x₁ x₂ y
      rw [mul_comm (QuotientGroup.mk ⟨⁅x₁.1, y⁆, Subgroup.commutator_mem_commutator x₁.2 (Subgroup.mem_top y)⟩ : LcsQuot F (k + 1))]
      change QuotientGroup.mk _ = QuotientGroup.mk _
      rw [QuotientGroup.eq]
      change (⁅x₁.1 * x₂.1, y⁆)⁻¹ * (⁅x₂.1, y⁆ * ⁅x₁.1, y⁆) ∈ (⊤ : Subgroup F).lowerCentralSeries (k + 2)
      rw [commutatorElement_mul_left_eq_conj_mul]
      have hconj : x₁.1 * ⁅x₂.1, y⁆ * x₁.1⁻¹ = ⁅x₁.1, ⁅x₂.1, y⁆⁆ * ⁅x₂.1, y⁆ := by
        simp [commutatorElement_def, mul_assoc]
      rw [hconj]
      have hsimp : (⁅x₁.1, ⁅x₂.1, y⁆⁆ * ⁅x₂.1, y⁆ * ⁅x₁.1, y⁆)⁻¹ * (⁅x₂.1, y⁆ * ⁅x₁.1, y⁆) =
          ⁅x₁.1, y⁆⁻¹ * ⁅x₁.1, ⁅x₂.1, y⁆⁻¹⁆ * ⁅x₁.1, y⁆ := by
        simp only [commutatorElement_def]
        group
      rw [hsimp]
      have hmem : ⁅x₁.1, ⁅x₂.1, y⁆⁻¹⁆ ∈ (⊤ : Subgroup F).lowerCentralSeries (k + 2) := by
        rw [← inv_inv ⁅x₁.1, ⁅x₂.1, y⁆⁻¹⁆, commutatorElement_inv, Subgroup.lowerCentralSeries_succ]
        exact inv_mem (Subgroup.commutator_mem_commutator
          (inv_mem (Subgroup.commutator_mem_commutator x₂.2 (Subgroup.mem_top y))) (Subgroup.mem_top x₁.1))
      simpa [inv_inv] using Subgroup.Normal.conj_mem inferInstance _ hmem ⁅x₁.1, y⁆⁻¹
    have hcomm_right_mul : ∀ (x : (⊤ : Subgroup F).lowerCentralSeries k) (y₁ y₂ : F),
        (QuotientGroup.mk ⟨⁅x.1, y₁ * y₂⁆, Subgroup.commutator_mem_commutator x.2 (Subgroup.mem_top _)⟩ : LcsQuot F (k + 1)) =
        QuotientGroup.mk ⟨⁅x.1, y₁⁆, Subgroup.commutator_mem_commutator x.2 (Subgroup.mem_top y₁)⟩ *
        QuotientGroup.mk ⟨⁅x.1, y₂⁆, Subgroup.commutator_mem_commutator x.2 (Subgroup.mem_top y₂)⟩ := by
      intro x y₁ y₂
      change QuotientGroup.mk _ = QuotientGroup.mk _
      rw [QuotientGroup.eq]
      change (⁅x.1, y₁ * y₂⁆)⁻¹ * (⁅x.1, y₁⁆ * ⁅x.1, y₂⁆) ∈ (⊤ : Subgroup F).lowerCentralSeries (k + 2)
      have hr : ⁅x.1, y₁ * y₂⁆ = ⁅x.1, y₁⁆ * (y₁ * ⁅x.1, y₂⁆ * y₁⁻¹) := by
        rw [commutatorElement_mul_right_eq_mul_conj]; group
      rw [hr]
      have hconj : y₁ * ⁅x.1, y₂⁆ * y₁⁻¹ = ⁅y₁, ⁅x.1, y₂⁆⁆ * ⁅x.1, y₂⁆ := by
        simp [commutatorElement_def, mul_assoc]
      rw [hconj]
      have hsimp : (⁅x.1, y₁⁆ * (⁅y₁, ⁅x.1, y₂⁆⁆ * ⁅x.1, y₂⁆))⁻¹ * (⁅x.1, y₁⁆ * ⁅x.1, y₂⁆) =
          ⁅x.1, y₂⁆⁻¹ * ⁅⁅x.1, y₂⁆, y₁⁆ * ⁅x.1, y₂⁆ := by
        simp [commutatorElement_def, mul_assoc]
      rw [hsimp]
      have hmem : ⁅⁅x.1, y₂⁆, y₁⁆ ∈ (⊤ : Subgroup F).lowerCentralSeries (k + 2) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator
          (Subgroup.commutator_mem_commutator x.2 (Subgroup.mem_top y₂)) (Subgroup.mem_top y₁)
      simpa [inv_inv] using Subgroup.Normal.conj_mem inferInstance _ hmem ⁅x.1, y₂⁆⁻¹
    let bRaw : ((⊤ : Subgroup F).lowerCentralSeries k) →* (Abelianization F →* LcsQuot F (k + 1)) :=
      { toFun := fun x =>
          Abelianization.lift
            { toFun := fun y => QuotientGroup.mk ⟨⁅x.1, y⁆, Subgroup.commutator_mem_commutator x.2 (Subgroup.mem_top y)⟩
              map_one' := by
                change QuotientGroup.mk _ = 1
                rw [QuotientGroup.eq_one_iff]
                simp only [commutatorElement_one_right, Subgroup.mem_subgroupOf]
                exact one_mem _
              map_mul' := fun y₁ y₂ => hcomm_right_mul x y₁ y₂ }
        map_one' := by
          apply Abelianization.hom_ext
          ext y
          simp only [MonoidHom.comp_apply, Abelianization.lift_apply_of, MonoidHom.one_apply]
          change QuotientGroup.mk _ = 1
          rw [QuotientGroup.eq_one_iff]
          simp only [OneMemClass.coe_one, commutatorElement_one_left, Subgroup.mem_subgroupOf]
          exact one_mem _
        map_mul' := fun x₁ x₂ => by
          apply Abelianization.hom_ext
          ext y
          simp only [MonoidHom.comp_apply, Abelianization.lift_apply_of, MonoidHom.mul_apply]
          exact hcomm_left_mul x₁ x₂ y }
    let bQuot : LcsQuot F k →* (Abelianization F →* LcsQuot F (k + 1)) :=
      QuotientGroup.lift _ bRaw (fun x hx => by
        apply Abelianization.hom_ext
        ext y
        simp only [MonoidHom.comp_apply, bRaw, MonoidHom.coe_mk, OneHom.coe_mk,
          Abelianization.lift_apply_of, MonoidHom.one_apply]
        change QuotientGroup.mk _ = 1
        rw [QuotientGroup.eq_one_iff]
        change ⁅x.1, y⁆ ∈ (⊤ : Subgroup F).lowerCentralSeries (k + 2)
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y))
    let B : A →+ C →+ D :=
      { toFun := fun a =>
          { toFun := fun c => Additive.ofMul (bQuot (Additive.toMul a) (Additive.toMul c))
            map_zero' := by
              change Additive.ofMul (bQuot (Additive.toMul a) 1) = 0
              rw [map_one]; rfl
            map_add' := fun c₁ c₂ => by
              change Additive.ofMul (bQuot (Additive.toMul a) (Additive.toMul c₁ * Additive.toMul c₂)) = _
              rw [map_mul]; rfl }
        map_zero' := by
          apply AddMonoidHom.ext; intro c
          change Additive.ofMul (bQuot 1 (Additive.toMul c)) = 0
          rw [map_one]; rfl
        map_add' := fun a₁ a₂ => by
          apply AddMonoidHom.ext; intro c
          change Additive.ofMul (bQuot (Additive.toMul a₁ * Additive.toMul a₂) (Additive.toMul c)) = _
          rw [map_mul]; rfl }
    have hB_eq : ∀ a c, lcsAut ψ (k + 1) (B a c) =
        B (lcsAut ψ k a) ((inducedAbLinEquiv ψ).toLinearMap c) := by
      intro a c
      rcases Additive.ofMul.surjective a with ⟨a, rfl⟩
      rcases Additive.ofMul.surjective c with ⟨c, rfl⟩
      induction a using QuotientGroup.induction_on with | H x =>
      induction c using QuotientGroup.induction_on with | H y =>
      change Additive.ofMul (QuotientGroup.mk ⟨ψ ⁅x.1, y⁆, _⟩) =
        Additive.ofMul (bQuot (QuotientGroup.mk ⟨ψ x.1, _⟩) (MulEquiv.abelianizationCongr ψ (Abelianization.of y)))
      rw [abelianizationCongr_of]
      congr 1
      change (QuotientGroup.mk ⟨ψ ⁅x.1, y⁆, lcs_characteristic_mem ψ (k + 1)
          (Subgroup.commutator_mem_commutator x.2 (Subgroup.mem_top y))⟩ : LcsQuot F (k + 1)) =
        (QuotientGroup.mk ⟨⁅ψ x.1, ψ y⁆, Subgroup.commutator_mem_commutator
          (lcs_characteristic_mem ψ k x.2) (Subgroup.mem_top (ψ y))⟩ : LcsQuot F (k + 1))
      congr 1
      exact Subtype.ext (map_commutatorElement ψ x.1 y)
    refine ⟨dk + d₀, ?_⟩
    apply LinearMap.ext
    intro d
    rcases Additive.ofMul.surjective d with ⟨d, rfl⟩
    induction d using QuotientGroup.induction_on with | H z =>
    rcases z with ⟨z, hz⟩
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hz
    refine Subgroup.closure_induction
      (p := fun w hw => ((lcsAut ψ (k + 1) - 1) ^ (dk + d₀))
        (Additive.ofMul (QuotientGroup.mk ⟨w, hw⟩ : LcsQuot F (k + 1))) = 0)
      ?_ ?_ ?_ ?_ hz
    · rintro w ⟨x, hx, y, _, rfl⟩
      have hBval : B (Additive.ofMul (QuotientGroup.mk ⟨x, hx⟩ : LcsQuot F k))
          (Additive.ofMul (Abelianization.of y)) =
          Additive.ofMul (QuotientGroup.mk ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator hx trivial⟩ :
            LcsQuot F (k + 1)) := rfl
      rw [← hBval]
      refine bilinear_unipotent (lcsAut ψ k) (inducedAbLinEquiv ψ).toLinearMap (lcsAut ψ (k + 1))
        B hB_eq (dk + d₀) dk d₀ rfl _ _ ?_ ?_
      · rw [hdk]; rfl
      · rw [h0]; rfl
    · change ((lcsAut ψ (k + 1) - 1) ^ (dk + d₀)) 0 = 0
      exact map_zero _
    · intro w₁ w₂ hw₁ hw₂ h₁ h₂
      have hadd : (Additive.ofMul (QuotientGroup.mk ⟨w₁ * w₂, mul_mem hw₁ hw₂⟩ : LcsQuot F (k + 1))) =
          Additive.ofMul (QuotientGroup.mk ⟨w₁, hw₁⟩ : LcsQuot F (k + 1)) +
          Additive.ofMul (QuotientGroup.mk ⟨w₂, hw₂⟩ : LcsQuot F (k + 1)) := rfl
      rw [hadd, map_add, h₁, h₂, add_zero]
    · intro w hw h₁
      have hneg : (Additive.ofMul (QuotientGroup.mk ⟨w⁻¹, inv_mem hw⟩ : LcsQuot F (k + 1))) =
          -(Additive.ofMul (QuotientGroup.mk ⟨w, hw⟩ : LcsQuot F (k + 1))) := rfl
      rw [hneg, map_neg, h₁, neg_zero]

/-- Central extension step: if `N ≤ M` are normal subgroups of `G` with `⁅M, G⁆ ≤ N`
and `G / M` is nilpotent, then `G / N` is nilpotent. -/
lemma isNilpotent_quotient_of_central_step {G : Type} [Group G]
    {N M : Subgroup G} [N.Normal] [M.Normal] (hNM : N ≤ M)
    (hcent : ∀ x ∈ M, ∀ g : G, ⁅x, g⁆ ∈ N)
    (hQ : Group.IsNilpotent (G ⧸ M)) : Group.IsNilpotent (G ⧸ N) := by
  rcases (Subgroup.nilpotent_iff_finite_ascending_central_series (G ⧸ M)).mp hQ with
    ⟨r, H, hH_asc, hHr⟩
  let π : (G ⧸ N) →* (G ⧸ M) := QuotientGroup.map N M (MonoidHom.id G) hNM
  let K : ℕ → Subgroup (G ⧸ N) := fun i =>
    match i with
    | 0 => ⊥
    | j + 1 => (H j).comap π
  rw [Subgroup.nilpotent_iff_finite_ascending_central_series]
  refine ⟨r + 1, K, ⟨rfl, ?_⟩, ?_⟩
  · intro x i hx g
    induction x using QuotientGroup.induction_on with | H x =>
    induction g using QuotientGroup.induction_on with | H g =>
    cases i with
    | zero =>
      change QuotientGroup.mk ⁅x, g⁆ ∈ (⊥ : Subgroup (G ⧸ N))
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      have hxM : QuotientGroup.mk x ∈ H 0 := hx
      rw [hH_asc.1, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hxM
      exact hcent x hxM g
    | succ j =>
      change π (QuotientGroup.mk ⁅x, g⁆) ∈ H j
      have h1 : π (QuotientGroup.mk x) ∈ H (j + 1) := hx
      have h2 := hH_asc.2 (π (QuotientGroup.mk x)) j h1 (π (QuotientGroup.mk g))
      have hmk : (QuotientGroup.mk ⁅x, g⁆ : G ⧸ N) =
          ⁅(QuotientGroup.mk x : G ⧸ N), QuotientGroup.mk g⁆ :=
        map_commutatorElement (QuotientGroup.mk' N) x g
      rw [hmk, map_commutatorElement]
      exact h2
  · simp [K, hHr]

private lemma normal_map_inl_of_aut_invariant {F : Type} [Group F] (ψ : MulAut F)
    (K : Subgroup F) [K.Normal] (hKψ : ∀ x ∈ K, ψ x ∈ K) (hKψi : ∀ x ∈ K, ψ.symm x ∈ K) :
    (K.map (SemidirectProduct.inl : F →* F ⋊[zpowAction ψ] Multiplicative ℤ)).Normal := by
  have hKpow : ∀ (z : Multiplicative ℤ) {x : F}, x ∈ K → zpowAction ψ z x ∈ K := by
    intro z
    change ∀ {x : F}, x ∈ K → (ψ ^ Multiplicative.toAdd z) x ∈ K
    induction Multiplicative.toAdd z with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply]
      exact hKψ _ (ih hx)
    | pred n ih =>
      intro x hx
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, MulAut.mul_apply]
      exact hKψi _ (ih hx)
  constructor
  rintro _ ⟨x, hx, rfl⟩ ⟨a, z⟩
  have hconj : (⟨a, z⟩ : F ⋊[zpowAction ψ] Multiplicative ℤ) * SemidirectProduct.inl x *
      (⟨a, z⟩ : F ⋊[zpowAction ψ] Multiplicative ℤ)⁻¹ =
      SemidirectProduct.inl (a * zpowAction ψ z x * a⁻¹) := by
    ext
    · simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]
    · simp
  rw [hconj]
  exact ⟨a * zpowAction ψ z x * a⁻¹, Subgroup.Normal.conj_mem inferInstance _ (hKpow z hx) a, rfl⟩

/-- Lifting nilpotency through one unipotent central layer of `F ⋊_ψ ℤ`. -/
lemma isNilpotent_semidirect_quot_step {F : Type} [Group F] (ψ : MulAut F)
    (L₁ L₂ : Subgroup F) [L₁.Normal] [L₂.Normal] (hL : L₂ ≤ L₁)
    (hL₁_ψ : ∀ x ∈ L₁, ψ x ∈ L₁) (hL₂_ψ : ∀ x ∈ L₂, ψ x ∈ L₂)
    (hL₁_ψinv : ∀ x ∈ L₁, ψ.symm x ∈ L₁) (hL₂_ψinv : ∀ x ∈ L₂, ψ.symm x ∈ L₂)
    (hcentF : ∀ x ∈ L₁, ∀ y : F, ⁅x, y⁆ ∈ L₂)
    [(L₁.map (SemidirectProduct.inl : F →* F ⋊[zpowAction ψ] Multiplicative ℤ)).Normal]
    [(L₂.map (SemidirectProduct.inl : F →* F ⋊[zpowAction ψ] Multiplicative ℤ)).Normal] :
    ∀ d : ℕ,
      (∀ x ∈ L₁, ((fun u => ψ u * u⁻¹)^[d]) x ∈ L₂) →
      Group.IsNilpotent ((F ⋊[zpowAction ψ] Multiplicative ℤ) ⧸ L₁.map SemidirectProduct.inl) →
      Group.IsNilpotent ((F ⋊[zpowAction ψ] Multiplicative ℤ) ⧸ L₂.map SemidirectProduct.inl) := by
  let G := F ⋊[zpowAction ψ] Multiplicative ℤ
  intro d
  induction d generalizing L₂ with
  | zero =>
    intro h0 hQ
    have heq : L₁ = L₂ := le_antisymm (fun x hx => by simpa using h0 x hx) hL
    subst heq
    exact hQ
  | succ d ih =>
    intro hd hQ
    let U : Subgroup F :=
      { carrier := {x : F | x ∈ L₁ ∧ ψ x * x⁻¹ ∈ L₂}
        one_mem' := ⟨one_mem L₁, by simp⟩
        mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
          have h1 : ψ (x * y) * (x * y)⁻¹ = ψ x * (ψ y * y⁻¹) * x⁻¹ := by
            rw [map_mul, mul_inv_rev]; group
          have h2 : ψ x * (ψ y * y⁻¹) * x⁻¹ =
              (ψ x * x⁻¹) * (x * (ψ y * y⁻¹) * x⁻¹) := by group
          rw [h1, h2]
          exact mul_mem hx.2 (Subgroup.Normal.conj_mem inferInstance _ hy.2 x)⟩
        inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by
          have h1 : ψ x⁻¹ * (x⁻¹)⁻¹ = x⁻¹ * (ψ x * x⁻¹)⁻¹ * x := by
            rw [map_inv, inv_inv]; group
          rw [h1]
          simpa using Subgroup.Normal.conj_mem inferInstance _ (inv_mem hx.2) x⁻¹⟩ }
    have hL₂U : L₂ ≤ U := fun x hx => ⟨hL hx, mul_mem (hL₂_ψ x hx) (inv_mem hx)⟩
    have hUL₁ : U ≤ L₁ := fun _ hx => hx.1
    have hU_norm : U.Normal := by
      constructor
      intro x hx y
      refine ⟨Subgroup.Normal.conj_mem inferInstance x hx.1 y, ?_⟩
      have hyx : y * x * y⁻¹ = ⁅y, x⁆ * x := by simp [commutatorElement_def, mul_assoc]
      have hcomm : ⁅y, x⁆ ∈ L₂ := by
        rw [← inv_inv ⁅y, x⁆, commutatorElement_inv]
        exact inv_mem (hcentF x hx.1 y)
      rw [hyx]
      have h1 : ψ (⁅y, x⁆ * x) * (⁅y, x⁆ * x)⁻¹ =
          ψ ⁅y, x⁆ * (ψ x * x⁻¹) * ⁅y, x⁆⁻¹ := by
        rw [map_mul, mul_inv_rev]; group
      rw [h1]
      exact mul_mem (mul_mem (hL₂_ψ _ hcomm) hx.2) (inv_mem hcomm)
    have hU_ψ : ∀ x ∈ U, ψ x ∈ U := fun x hx => by
      refine ⟨hL₁_ψ x hx.1, ?_⟩
      have h1 : ψ (ψ x) * (ψ x)⁻¹ = ψ (ψ x * x⁻¹) := by rw [map_mul, map_inv]
      rw [h1]
      exact hL₂_ψ _ hx.2
    have hU_ψinv : ∀ x ∈ U, ψ.symm x ∈ U := fun x hx => by
      refine ⟨hL₁_ψinv x hx.1, ?_⟩
      have h2 : ψ (ψ.symm x) * (ψ.symm x)⁻¹ = ψ.symm (ψ x * x⁻¹) := by
        rw [ψ.apply_symm_apply, map_mul, map_inv, ψ.symm_apply_apply]
      rw [h2]
      exact hL₂_ψinv _ hx.2
    have hcentFU : ∀ x ∈ L₁, ∀ y : F, ⁅x, y⁆ ∈ U := fun x hx y => hL₂U (hcentF x hx y)
    have hd_U : ∀ x ∈ L₁, ((fun u => ψ u * u⁻¹)^[d]) x ∈ U := by
      intro x hx
      have hinL₁ : ∀ n : ℕ, ∀ u ∈ L₁, ((fun v => ψ v * v⁻¹)^[n]) u ∈ L₁ := by
        intro n
        induction n with
        | zero => intro u hu; exact hu
        | succ n ihn =>
          intro u hu
          rw [Function.iterate_succ_apply']
          exact mul_mem (hL₁_ψ _ (ihn u hu)) (inv_mem (ihn u hu))
      refine ⟨hinL₁ d x hx, ?_⟩
      have hstep := hd x hx
      rwa [Function.iterate_succ_apply'] at hstep
    have : (U.map (SemidirectProduct.inl : F →* G)).Normal :=
      normal_map_inl_of_aut_invariant ψ U hU_ψ hU_ψinv
    have hQ_U : Group.IsNilpotent (G ⧸ U.map SemidirectProduct.inl) :=
      ih U hUL₁ hU_ψ hU_ψinv hcentFU hd_U hQ
    refine isNilpotent_quotient_of_central_step (Subgroup.map_mono hL₂U) ?_ hQ_U
    rintro _ ⟨x, hxU, rfl⟩ ⟨a, z⟩
    have hcomm_eq : ⁅(SemidirectProduct.inl x : G), (⟨a, z⟩ : G)⁆ =
        SemidirectProduct.inl (x * a * (zpowAction ψ z x)⁻¹ * a⁻¹) := by
      ext
      · simp [commutatorElement_def, SemidirectProduct.mul_left, SemidirectProduct.inv_left,
          mul_assoc]
      · simp [commutatorElement_def]
    rw [hcomm_eq]
    refine ⟨x * a * (zpowAction ψ z x)⁻¹ * a⁻¹, ?_, rfl⟩
    have hact_fix : ∀ z : Multiplicative ℤ, zpowAction ψ z x * x⁻¹ ∈ L₂ := by
      intro z
      change (ψ ^ Multiplicative.toAdd z) x * x⁻¹ ∈ L₂
      induction Multiplicative.toAdd z with
      | zero => simp
      | succ n ihz =>
        rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply]
        have hsplit : ψ ((ψ ^ (n : ℤ)) x) * x⁻¹ =
            (ψ ((ψ ^ (n : ℤ)) x * x⁻¹)) * (ψ x * x⁻¹) := by
          rw [map_mul, map_inv]; group
        rw [hsplit]
        exact mul_mem (hL₂_ψ _ ihz) hxU.2
      | pred n ihz =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, MulAut.mul_apply]
        have hsplit : ψ.symm ((ψ ^ (-↑n : ℤ)) x) * x⁻¹ =
            ψ.symm ((ψ ^ (-↑n : ℤ)) x * x⁻¹) * (ψ.symm (ψ x * x⁻¹))⁻¹ := by
          rw [map_mul, map_inv, map_mul, map_inv, ψ.symm_apply_apply]; group
        change ψ.symm ((ψ ^ (-↑n : ℤ)) x) * x⁻¹ ∈ L₂
        rw [hsplit]
        exact mul_mem (hL₂_ψinv _ ihz) (inv_mem (hL₂_ψinv _ hxU.2))
    have hrew : x * a * (zpowAction ψ z x)⁻¹ * a⁻¹ =
        ⁅x, a⁆ * (a * (zpowAction ψ z x * x⁻¹)⁻¹ * a⁻¹) := by
      rw [commutatorElement_def]; group
    rw [hrew]
    exact mul_mem (hcentF x hxU.1 a)
      (Subgroup.Normal.conj_mem inferInstance _ (inv_mem (hact_fix z)) a)

lemma isNilpotent_semidirect_of_unipotent_ab {F : Type} [Group F] [Group.IsNilpotent F]
    (ψ : MulAut F) {d₀ : ℕ} (h0 : ((inducedAbLinEquiv ψ).toLinearMap - 1) ^ d₀ = 0) :
    Group.IsNilpotent (F ⋊[zpowAction ψ] Multiplicative ℤ) := by
  let G := F ⋊[zpowAction ψ] Multiplicative ℤ
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent F)
  have hnorm_k : ∀ k : ℕ, (((⊤ : Subgroup F).lowerCentralSeries k).map
      (SemidirectProduct.inl : F →* G)).Normal := fun k =>
    normal_map_inl_of_aut_invariant ψ ((⊤ : Subgroup F).lowerCentralSeries k)
      (fun x hx => lcs_characteristic_mem ψ k hx)
      (fun x hx => lcs_characteristic_mem ψ.symm k hx)
  have hiter_eq : ∀ (k : ℕ) (n : ℕ) (x : (⊤ : Subgroup F).lowerCentralSeries k),
      (((lcsAut ψ k - 1) ^ n) (Additive.ofMul (QuotientGroup.mk x : LcsQuot F k))) =
        Additive.ofMul (QuotientGroup.mk
          ⟨((fun u => ψ u * u⁻¹)^[n]) x.1, by
            induction n with
            | zero => exact x.2
            | succ n ihn =>
              rw [Function.iterate_succ_apply']
              exact mul_mem (lcs_characteristic_mem ψ k ihn) (inv_mem ihn)⟩ : LcsQuot F k) := by
    intro k n
    induction n with
    | zero => intro x; rfl
    | succ n ihn =>
      intro x
      rw [pow_succ', Module.End.mul_apply, ihn x]
      have hstep : ∀ y : (⊤ : Subgroup F).lowerCentralSeries k,
          (lcsAut ψ k - 1) (Additive.ofMul (QuotientGroup.mk y : LcsQuot F k)) =
            Additive.ofMul (QuotientGroup.mk ⟨ψ y.1 * y.1⁻¹,
              mul_mem (lcs_characteristic_mem ψ k y.2) (inv_mem y.2)⟩ : LcsQuot F k) := by
        intro y
        rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_add_neg]
        rfl
      rw [hstep]
      congr 2
      apply Subtype.ext
      exact (Function.iterate_succ_apply' (fun u => ψ u * u⁻¹) n x.1).symm
  have hnil_k : ∀ k : ℕ,
      letI := hnorm_k k
      Group.IsNilpotent (G ⧸ ((⊤ : Subgroup F).lowerCentralSeries k).map SemidirectProduct.inl) := by
    intro k
    induction k with
    | zero =>
      have : (((⊤ : Subgroup F).lowerCentralSeries 0).map (SemidirectProduct.inl : F →* G)).Normal :=
        hnorm_k 0
      have hmap : ((⊤ : Subgroup F).lowerCentralSeries 0).map (SemidirectProduct.inl : F →* G) =
          SemidirectProduct.rightHom.ker := by
        rw [Subgroup.lowerCentralSeries_zero, ← MonoidHom.range_eq_map,
          SemidirectProduct.range_inl_eq_ker_rightHom]
      have e : (G ⧸ ((⊤ : Subgroup F).lowerCentralSeries 0).map SemidirectProduct.inl) ≃*
          Multiplicative ℤ :=
        (QuotientGroup.quotientMulEquivOfEq hmap).trans
          (QuotientGroup.quotientKerEquivOfSurjective SemidirectProduct.rightHom
            SemidirectProduct.rightHom_surjective)
      exact (Group.isNilpotent_congr e).mpr inferInstance
    | succ k ihk =>
      have : (((⊤ : Subgroup F).lowerCentralSeries k).map (SemidirectProduct.inl : F →* G)).Normal :=
        hnorm_k k
      have : (((⊤ : Subgroup F).lowerCentralSeries (k + 1)).map (SemidirectProduct.inl : F →* G)).Normal :=
        hnorm_k (k + 1)
      rcases lcsAut_unipotent ψ h0 k with ⟨d, hd⟩
      refine isNilpotent_semidirect_quot_step ψ
        ((⊤ : Subgroup F).lowerCentralSeries k)
        ((⊤ : Subgroup F).lowerCentralSeries (k + 1))
        (Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ k))
        (fun x hx => lcs_characteristic_mem ψ k hx)
        (fun x hx => lcs_characteristic_mem ψ (k + 1) hx)
        (fun x hx => lcs_characteristic_mem ψ.symm k hx)
        (fun x hx => lcs_characteristic_mem ψ.symm (k + 1) hx)
        (fun x hx y => Subgroup.commutator_mem_commutator hx trivial)
        d ?_ ihk
      intro x hx
      have h1 := hiter_eq k d ⟨x, hx⟩
      rw [hd] at h1
      have hmem : ∀ n : ℕ, ((fun u => ψ u * u⁻¹)^[n]) x ∈ (⊤ : Subgroup F).lowerCentralSeries k := by
        intro n
        induction n with
        | zero => exact hx
        | succ n ihn =>
          rw [Function.iterate_succ_apply']
          exact mul_mem (lcs_characteristic_mem ψ k ihn) (inv_mem ihn)
      have h2 : (QuotientGroup.mk ⟨((fun u => ψ u * u⁻¹)^[d]) x, hmem d⟩ : LcsQuot F k) = 1 :=
        congrArg Additive.toMul h1.symm
      exact (QuotientGroup.eq_one_iff
        (⟨((fun u => ψ u * u⁻¹)^[d]) x, hmem d⟩ : (⊤ : Subgroup F).lowerCentralSeries k)).mp h2
  have : (((⊤ : Subgroup F).lowerCentralSeries c).map (SemidirectProduct.inl : F →* G)).Normal :=
    hnorm_k c
  have hbot : (((⊤ : Subgroup F).lowerCentralSeries c).map (SemidirectProduct.inl : F →* G)) = ⊥ := by
    rw [hc, Subgroup.map_bot]
  have e : (G ⧸ ((⊤ : Subgroup F).lowerCentralSeries c).map SemidirectProduct.inl) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  exact (Group.isNilpotent_congr e).mp (hnil_k c)

lemma isVirtuallyNilpotent_semidirect_of_fitting_quasiUnipotent {G : Type} [Group G]
    (hG_fg : AllSubgroupsFG G) (hG_vn : Group.IsVirtuallyNilpotent G) (φ : MulAut G)
    (hq : HasQuasiUnipotentMatrix (inducedTFAbEquiv (restrictToFitting φ))) :
    Group.IsVirtuallyNilpotent (G ⋊[zpowAction φ] Multiplicative ℤ) := by
  let F := fittingSubgroup G
  have hF_prop := fittingSubgroup_normal_and_nilpotent hG_fg
  have : F.Normal := hF_prop.1
  have : Group.IsNilpotent F := hF_prop.2
  have : Group.FG F := hG_fg F
  have : F.FiniteIndex := fittingSubgroup_finiteIndex_of_virtuallyNilpotent hG_vn
  rcases exists_unipotent_power_on_ab (restrictToFitting φ) hq with ⟨s, d, hs_pos, hd⟩
  let ψ : MulAut F := restrictToFitting φ ^ s
  have hnil_H : Group.IsNilpotent (F ⋊[zpowAction ψ] Multiplicative ℤ) :=
    isNilpotent_semidirect_of_unipotent_ab ψ hd
  have hF_pow : ∀ (z : Multiplicative ℤ) {x : G}, x ∈ F → zpowAction φ z x ∈ F := by
    intro z
    change ∀ {x : G}, x ∈ F → (φ ^ Multiplicative.toAdd z) x ∈ F
    induction Multiplicative.toAdd z with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply]
      exact (restrictToFitting φ ⟨_, ih hx⟩).2
    | pred n ih =>
      intro x hx
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, MulAut.mul_apply]
      exact ((restrictToFitting φ).symm ⟨_, ih hx⟩).2
  let K : Subgroup (G ⋊[zpowAction φ] Multiplicative ℤ) :=
    { carrier := {p | p.left ∈ F ∧ (s : ℤ) ∣ Multiplicative.toAdd p.right}
      one_mem' := ⟨one_mem F, dvd_zero _⟩
      mul_mem' := fun {p q} hp hq =>
        ⟨mul_mem hp.1 (hF_pow p.right hq.1), by
          rw [SemidirectProduct.mul_right, toAdd_mul]
          exact dvd_add hp.2 hq.2⟩
      inv_mem' := fun {p} hp =>
        ⟨hF_pow p.right⁻¹ (inv_mem hp.1), by
          rw [SemidirectProduct.inv_right, toAdd_inv]
          exact dvd_neg.mpr hp.2⟩ }
  have hψ_val : ∀ (k : ℤ) (x : F),
      (zpowAction ψ (Multiplicative.ofAdd k) x).1 =
        zpowAction φ (Multiplicative.ofAdd ((s : ℤ) * k)) x.1 := by
    intro k x
    change (((restrictToFitting φ ^ s) ^ k) x).1 = (φ ^ ((s : ℤ) * k)) x.1
    rw [← zpow_natCast, ← zpow_mul]
    induction ((s : ℤ) * k) with
    | zero => simp
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
        MulAut.mul_apply, MulAut.mul_apply]
      change φ (((restrictToFitting φ ^ (n : ℤ)) x).1) = φ ((φ ^ (n : ℤ)) x.1)
      rw [ih]
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
        MulAut.mul_apply, MulAut.mul_apply]
      change φ.symm (((restrictToFitting φ ^ (-↑n : ℤ)) x).1) = φ.symm ((φ ^ (-↑n : ℤ)) x.1)
      rw [ih]
  let eK : (F ⋊[zpowAction ψ] Multiplicative ℤ) ≃* K :=
    { toFun := fun p =>
        ⟨⟨p.left.1, Multiplicative.ofAdd ((s : ℤ) * Multiplicative.toAdd p.right)⟩,
          p.left.2, dvd_mul_right _ _⟩
      invFun := fun q =>
        ⟨⟨q.1.left, q.2.1⟩, Multiplicative.ofAdd (Multiplicative.toAdd q.1.right / (s : ℤ))⟩
      left_inv := fun p => by
        ext
        · rfl
        · change Multiplicative.ofAdd (((s : ℤ) * Multiplicative.toAdd p.right) / (s : ℤ)) = p.right
          rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hs_pos.ne')]
          rfl
      right_inv := fun q => by
        apply Subtype.ext
        ext
        · rfl
        · change Multiplicative.ofAdd ((s : ℤ) * (Multiplicative.toAdd q.1.right / (s : ℤ))) = q.1.right
          rw [Int.mul_ediv_cancel' q.2.2]
          rfl
      map_mul' := fun p q => by
        apply Subtype.ext
        ext
        · change p.left.1 * (zpowAction ψ p.right q.left).1 =
            p.left.1 * zpowAction φ (Multiplicative.ofAdd ((s : ℤ) * Multiplicative.toAdd p.right)) q.left.1
          simpa using congrArg (p.left.1 * ·) (hψ_val (Multiplicative.toAdd p.right) q.left)
        · change Multiplicative.ofAdd ((s : ℤ) * (Multiplicative.toAdd p.right + Multiplicative.toAdd q.right)) =
            Multiplicative.ofAdd ((s : ℤ) * Multiplicative.toAdd p.right) *
            Multiplicative.ofAdd ((s : ℤ) * Multiplicative.toAdd q.right)
          rw [mul_add, ofAdd_add] }
  have hK_nil : Group.IsNilpotent K := (Group.isNilpotent_congr eK).mp hnil_H
  -- Show K.FiniteIndex via injection (G ⋊ ℤ) ⧸ K → (G ⧸ F) × ZMod s
  have hK_fi : K.FiniteIndex := by
    have : NeZero s := ⟨hs_pos.ne'⟩
    have : Finite (G ⧸ F) := Subgroup.finite_quotient_of_finiteIndex
    let f : (G ⋊[zpowAction φ] Multiplicative ℤ) ⧸ K → (G ⧸ F) × ZMod s :=
      Quotient.lift (fun p => (QuotientGroup.mk p.left, ((Multiplicative.toAdd p.right : ℤ) : ZMod s)))
        (fun p q hrel => by
          have hpq : p⁻¹ * q ∈ K := QuotientGroup.leftRel_apply.mp hrel
          ext
          · apply QuotientGroup.eq.mpr
            have h1 : (p⁻¹ * q).left ∈ F := hpq.1
            have h2 : zpowAction φ p.right (p⁻¹ * q).left ∈ F := hF_pow p.right h1
            have h3 : zpowAction φ p.right (p⁻¹ * q).left = p.left⁻¹ * q.left := by
              simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, map_mul]
            rwa [h3] at h2
          · change ((Multiplicative.toAdd p.right : ℤ) : ZMod s) = ((Multiplicative.toAdd q.right : ℤ) : ZMod s)
            rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
            have hdiv : (s : ℤ) ∣ Multiplicative.toAdd (p⁻¹ * q).right := hpq.2
            have hsub : Multiplicative.toAdd p.right - Multiplicative.toAdd q.right =
                -(Multiplicative.toAdd (p⁻¹ * q).right) := by
              simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, sub_eq_add_neg, add_comm]
            rw [hsub]
            exact dvd_neg.mpr hdiv)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      induction x using QuotientGroup.induction_on with | H p =>
      induction y using QuotientGroup.induction_on with | H q =>
      apply QuotientGroup.eq.mpr
      have h1 : QuotientGroup.mk p.left = (QuotientGroup.mk q.left : G ⧸ F) := congrArg Prod.fst hxy
      have h2 : ((Multiplicative.toAdd p.right : ℤ) : ZMod s) = ((Multiplicative.toAdd q.right : ℤ) : ZMod s) :=
        congrArg Prod.snd hxy
      refine ⟨?_, ?_⟩
      · have hmem : p.left⁻¹ * q.left ∈ F := QuotientGroup.eq.mp h1
        have h3 : (p⁻¹ * q).left = zpowAction φ p.right⁻¹ (p.left⁻¹ * q.left) := by
          simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, map_mul]
        rw [h3]
        exact hF_pow p.right⁻¹ hmem
      · have hsub : (s : ℤ) ∣ (Multiplicative.toAdd q.right - Multiplicative.toAdd p.right) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h2, sub_self]
        simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right, sub_eq_add_neg, add_comm] using hsub
    have : Finite ((G ⋊[zpowAction φ] Multiplicative ℤ) ⧸ K) := Finite.of_injective f hf_inj
    exact Subgroup.finiteIndex_of_finite_quotient
  exact ⟨K, hK_nil, hK_fi⟩

end UnipotencyLifting

/-! ### Section 7: Main induction for poly-ℤ towers and the special case ℤ^m ⋊_M ℤ -/

section MainInduction

lemma hasPolynomialGrowth_of_virtuallyNilpotent_allFG {G : Type} [Group G]
    (hFG : AllSubgroupsFG G) (hVN : Group.IsVirtuallyNilpotent G) :
    HasPolynomialGrowth G := by
  rcases hVN with ⟨H, hHnil, hHfi⟩
  have : Group.IsNilpotent H := hHnil
  have : H.FiniteIndex := hHfi
  have : H.normalCore.FiniteIndex := Subgroup.finiteIndex_normalCore H
  have : Group.FG H.normalCore := hFG H.normalCore
  have : Group.IsNilpotent H.normalCore := isNilpotent_of_le_subgroup H.normalCore_le hHnil
  exact hasPolynomialGrowth_of_normal_finiteIndex (N := H.normalCore) hasPolynomialGrowth_of_isNilpotent

/-- Given `F` finitely generated and `ψ : MulAut F`, choosing any `ℤ`-basis `b : Fin m → TFAb F`
yields an invertible matrix `M ∈ GL(m, ℤ)` and a surjection `F ⋊_ψ ℤ →* ℤ^m ⋊_M ℤ`. -/
lemma exists_matrix_quotient_of_fg {F : Type} [Group F] [Group.FG F] (ψ : MulAut F) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) ℤ (TorsionFreeAbelianization F))
      (M : Matrix.GeneralLinearGroup (Fin m) ℤ),
      M.1 = LinearMap.toMatrix b b (inducedTFAbEquiv ψ).toLinearMap ∧
      ∃ π : (F ⋊[zpowAction ψ] Multiplicative ℤ) →*
          (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ),
        Function.Surjective π := by
  rcases exists_basis_tfAb (H := F) with ⟨m, ⟨b⟩⟩
  let Mmat : Matrix (Fin m) (Fin m) ℤ := LinearMap.toMatrix b b (inducedTFAbEquiv ψ).toLinearMap
  let Minv : Matrix (Fin m) (Fin m) ℤ := LinearMap.toMatrix b b (inducedTFAbEquiv ψ).symm.toLinearMap
  have hmul1 : Mmat * Minv = 1 := by
    rw [← LinearMap.toMatrix_mul]
    have hcomp : (inducedTFAbEquiv ψ).toLinearMap * (inducedTFAbEquiv ψ).symm.toLinearMap = 1 := by
      apply LinearMap.ext; intro x; exact (inducedTFAbEquiv ψ).apply_symm_apply x
    rw [hcomp, LinearMap.toMatrix_one]
  have hmul2 : Minv * Mmat = 1 := by
    rw [← LinearMap.toMatrix_mul]
    have hcomp : (inducedTFAbEquiv ψ).symm.toLinearMap * (inducedTFAbEquiv ψ).toLinearMap = 1 := by
      apply LinearMap.ext; intro x; exact (inducedTFAbEquiv ψ).symm_apply_apply x
    rw [hcomp, LinearMap.toMatrix_one]
  let M : Matrix.GeneralLinearGroup (Fin m) ℤ := ⟨Mmat, Minv, hmul1, hmul2⟩
  -- Build surjection qF : F →* Multiplicative (Fin m → ℤ)
  let qF : F →* Multiplicative (Fin m → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd
        (b.equivFun (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of x))))
      map_one' := by simp
      map_mul' := fun x y => by
        simp [map_mul, ofMul_mul, Submodule.Quotient.mk_add, ofAdd_add] }
  have hqF_surj : Function.Surjective qF := by
    intro v
    let a : TorsionFreeAbelianization F := b.equivFun.symm (Multiplicative.toAdd v)
    rcases Submodule.Quotient.mk_surjective _ a with ⟨x, hx⟩
    rcases QuotientGroup.mk_surjective (Additive.toMul x) with ⟨g, hg⟩
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd (b.equivFun (Submodule.Quotient.mk (Additive.ofMul (QuotientGroup.mk g)))) = v
    rw [hg]
    change Multiplicative.ofAdd (b.equivFun (Submodule.Quotient.mk x)) = v
    rw [hx]
    dsimp only [a]
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hqF_eq : ∀ x : F, qF (ψ x) = matrixAut M (qF x) := by
    intro x
    change Multiplicative.ofAdd (b.equivFun (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of (ψ x))))) =
      Multiplicative.ofAdd (Mmat.mulVec (b.equivFun (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of x)))))
    congr 1
    have h1 : Submodule.Quotient.mk (Additive.ofMul (Abelianization.of (ψ x))) =
        (inducedTFAbEquiv ψ).toLinearMap (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of x))) := by
      change Submodule.Quotient.mk (Additive.ofMul (Abelianization.of (ψ x))) =
        Submodule.Quotient.mk (Additive.ofMul (MulEquiv.abelianizationCongr ψ (Abelianization.of x)))
      rw [abelianizationCongr_of]
    rw [h1]
    ext i
    have hrep := congrFun (LinearMap.toMatrix_mulVec_repr b b (inducedTFAbEquiv ψ).toLinearMap
      (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of x)))) i
    simpa [Mmat, Module.Basis.equivFun_apply] using hrep.symm
  have hqF_zpow : ∀ (z : Multiplicative ℤ) (x : F),
      qF (zpowAction ψ z x) = zpowAction (matrixAut M) z (qF x) := by
    intro z
    change ∀ x : F, qF ((ψ ^ Multiplicative.toAdd z) x) =
      ((matrixAut M) ^ Multiplicative.toAdd z) (qF x)
    induction Multiplicative.toAdd z with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
        MulAut.mul_apply, MulAut.mul_apply, hqF_eq, ih]
    | pred n ih =>
      intro x
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
        MulAut.mul_apply, MulAut.mul_apply]
      apply (matrixAut M).injective
      change (matrixAut M) (qF (ψ.symm ((ψ ^ (-↑n : ℤ)) x))) =
        (matrixAut M) ((matrixAut M).symm (((matrixAut M) ^ (-↑n : ℤ)) (qF x)))
      rw [(matrixAut M).apply_symm_apply, ← hqF_eq, ψ.apply_symm_apply, ih]
  let π : (F ⋊[zpowAction ψ] Multiplicative ℤ) →*
      (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) :=
    SemidirectProduct.lift (SemidirectProduct.inl.comp qF) SemidirectProduct.inr (fun z => by
      apply MonoidHom.ext; intro x
      change SemidirectProduct.inl (qF (zpowAction ψ z x)) =
        SemidirectProduct.inr z * SemidirectProduct.inl (qF x) * (SemidirectProduct.inr z)⁻¹
      rw [hqF_zpow, ← map_inv, SemidirectProduct.inl_aut])
  have hπ_surj : Function.Surjective π := by
    rintro ⟨v, z⟩
    rcases hqF_surj v with ⟨x, rfl⟩
    refine ⟨⟨x, z⟩, ?_⟩
    rw [SemidirectProduct.mk_eq_inl_mul_inr, map_mul, SemidirectProduct.lift_inl,
      SemidirectProduct.lift_inr, MonoidHom.comp_apply, ← SemidirectProduct.mk_eq_inl_mul_inr]
  exact ⟨m, b, M, rfl, π, hπ_surj⟩

lemma polyZTower_main_induction :
    ∀ (n : ℕ) (T : PolyZTower n),
      (TowerQuasiUnipotent T → Group.IsVirtuallyNilpotent (TowerGroup T)) ∧
      (Group.IsVirtuallyNilpotent (TowerGroup T) → HasPolynomialGrowth (TowerGroup T)) ∧
      (¬ TowerQuasiUnipotent T → HasExponentialGrowth (TowerGroup T)) := by
  intro n
  induction n with
  | zero =>
    intro T
    have hvn : Group.IsVirtuallyNilpotent (TowerGroup T) :=
      (inferInstance : Group.IsNilpotent (Multiplicative ℤ)).isVirtuallyNilpotent
    refine ⟨fun _ => hvn, fun _ => hasPolynomialGrowth_of_virtuallyNilpotent_allFG
      (allSubgroupsFG_towerGroup T) hvn, fun h => (h trivial).elim⟩
  | succ n ih =>
    intro T'
    let T : PolyZTower n := T'.1
    let φ : MulAut (TowerGroup T) := T'.2
    rcases ih T with ⟨ih_vn, _, ih_exp⟩
    have hFG_T : AllSubgroupsFG (TowerGroup T) := allSubgroupsFG_towerGroup T
    have hFG_step : AllSubgroupsFG (TowerGroup T') := allSubgroupsFG_towerGroup T'
    have : Group.FG (TowerGroup T') := fg_of_allSubgroupsFG hFG_step
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hT_qu, hφ_qu⟩
      exact isVirtuallyNilpotent_semidirect_of_fitting_quasiUnipotent hFG_T (ih_vn hT_qu) φ hφ_qu
    · intro hVN
      exact hasPolynomialGrowth_of_virtuallyNilpotent_allFG hFG_step hVN
    · intro hnot
      by_cases hT_qu : TowerQuasiUnipotent T
      · have hnot_φ : ¬ HasQuasiUnipotentMatrix (inducedTFAbEquiv (restrictToFitting φ)) :=
          fun h => hnot ⟨hT_qu, h⟩
        let F := fittingSubgroup (TowerGroup T)
        have : Group.FG F := hFG_T F
        rcases exists_matrix_quotient_of_fg (restrictToFitting φ) with ⟨m, b, M, hM_eq, π, hπ_surj⟩
        have hM_not_qu : ¬ IsQuasiUnipotentMatrix M.1 := by
          intro hM_qu
          exact hnot_φ ⟨m, b, M.1, M.1.isUnit_iff_isUnit_det.mp M.isUnit, hM_eq, hM_qu⟩
        have hexp_M : HasExponentialGrowth
            (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) :=
          hasExponentialGrowth_matrixSemidirect_of_not_quasiUnipotent M hM_not_qu
        have hFG_F : AllSubgroupsFG F := fun H => by
          have : Group.FG (H.map F.subtype) := hFG_T (H.map F.subtype)
          let e := Subgroup.equivMapOfInjective H F.subtype F.subtype_injective
          exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
        have : Group.FG (F ⋊[zpowAction (restrictToFitting φ)] Multiplicative ℤ) :=
          fg_of_allSubgroupsFG (allSubgroupsFG_semidirect hFG_F allSubgroupsFG_multiplicative_int)
        have hexp_F : HasExponentialGrowth (F ⋊[zpowAction (restrictToFitting φ)] Multiplicative ℤ) :=
          hasExponentialGrowth_of_surjective_fg hπ_surj hexp_M
        -- Embed F ⋊_{φ|_F} ℤ into G_k ⋊_φ ℤ
        have hact_incl : ∀ (z : Multiplicative ℤ) (x : F),
            (zpowAction (restrictToFitting φ) z x).1 = zpowAction φ z x.1 := by
          intro z x
          change ((restrictToFitting φ ^ Multiplicative.toAdd z) x).1 =
            (φ ^ Multiplicative.toAdd z) x.1
          induction Multiplicative.toAdd z with
          | zero => simp
          | succ k ihk =>
            rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
              MulAut.mul_apply, MulAut.mul_apply]
            change φ (((restrictToFitting φ ^ (k : ℤ)) x).1) = φ ((φ ^ (k : ℤ)) x.1)
            rw [ihk]
          | pred k ihk =>
            rw [sub_eq_neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
              MulAut.mul_apply, MulAut.mul_apply]
            change φ.symm (((restrictToFitting φ ^ (-↑k : ℤ)) x).1) = φ.symm ((φ ^ (-↑k : ℤ)) x.1)
            rw [ihk]
        let ι : (F ⋊[zpowAction (restrictToFitting φ)] Multiplicative ℤ) →* (TowerGroup T') :=
          { toFun := fun p => ⟨p.left.1, p.right⟩
            map_one' := rfl
            map_mul' := fun p q => by
              apply SemidirectProduct.ext
              · exact congrArg (p.left.1 * ·) (hact_incl p.right q.left)
              · rfl }
        have hι_inj : Function.Injective ι := by
          intro p q hpq
          apply SemidirectProduct.ext
          · exact Subtype.ext (congrArg (fun x : TowerGroup T ⋊[zpowAction φ] Multiplicative ℤ => x.left) hpq)
          · exact congrArg (fun x : TowerGroup T ⋊[zpowAction φ] Multiplicative ℤ => x.right) hpq
        exact hasExponentialGrowth_of_injective_fg hι_inj hexp_F
      · let inlT : TowerGroup T →* TowerGroup T' := SemidirectProduct.inl
        exact hasExponentialGrowth_of_injective_fg (f := inlT) SemidirectProduct.inl_injective (ih_exp hT_qu)

lemma matrixSemidirect_poly_iff {m : ℕ} (M : Matrix.GeneralLinearGroup (Fin m) ℤ) :
    HasPolynomialGrowth
        (Multiplicative (Fin m → ℤ) ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) ↔
      IsQuasiUnipotentMatrix M.1 := by
  constructor
  · intro hP
    by_contra hnot
    exact not_hasPolynomialGrowth_of_hasExponentialGrowth
      (hasExponentialGrowth_matrixSemidirect_of_not_quasiUnipotent M hnot) hP
  · intro hqu
    rcases (isQuasiUnipotentMatrix_iff_pow_sub_one_pow_eq_zero M.1).mp hqu with ⟨r, hr_pos, hMr⟩
    let F := Multiplicative (Fin m → ℤ)
    let ψ : MulAut F := matrixAut M ^ r
    -- Show ((inducedAbLinEquiv ψ).toLinearMap - 1) ^ m = 0 directly
    have hψ_ab : ((inducedAbLinEquiv ψ).toLinearMap - 1) ^ m = 0 := by
      let eF : Additive (Abelianization F) ≃ₗ[ℤ] (Fin m → ℤ) :=
        ({ toFun := fun x => Multiplicative.toAdd (Abelianization.equivOfComm.symm (Additive.toMul x))
           invFun := fun v => Additive.ofMul (Abelianization.equivOfComm (Multiplicative.ofAdd v))
           left_inv := fun x => by
             change Additive.ofMul (Abelianization.equivOfComm (Abelianization.equivOfComm.symm (Additive.toMul x))) = x
             rw [Abelianization.equivOfComm.apply_symm_apply]; rfl
           right_inv := fun v => by simp
           map_add' := fun x y => by simp [map_mul] } :
            Additive (Abelianization F) ≃+ (Fin m → ℤ)).toIntLinearEquiv
      have hact : ∀ x : Additive (Abelianization F),
          eF (inducedAbLinEquiv ψ x) = (M.1 ^ r).mulVec (eF x) := by
        intro x
        rcases Additive.ofMul.surjective x with ⟨y, rfl⟩
        induction y using QuotientGroup.induction_on with | H v =>
        have hpow_M : ∀ k : ℕ, ∀ w : F,
            Multiplicative.toAdd ((matrixAut M ^ k) w) = (M.1 ^ k).mulVec (Multiplicative.toAdd w) := by
          intro k
          induction k with
          | zero => intro w; simp
          | succ k ihk =>
            intro w
            rw [pow_succ', MulAut.mul_apply, pow_succ', ← Matrix.mulVec_mulVec]
            exact congrArg (M.1.mulVec ·) (ihk w)
        have h1 : Abelianization.equivOfComm.symm (Abelianization.of v) = v := by
          rw [← Abelianization.equivOfComm_apply]
          exact Abelianization.equivOfComm.symm_apply_apply v
        change Multiplicative.toAdd (Abelianization.equivOfComm.symm
          (MulEquiv.abelianizationCongr ψ (Abelianization.of v))) =
          (M.1 ^ r).mulVec (Multiplicative.toAdd (Abelianization.equivOfComm.symm (Abelianization.of v)))
        rw [abelianizationCongr_of, h1]
        have h2 : Abelianization.equivOfComm.symm (Abelianization.of (ψ v)) = ψ v := by
          rw [← Abelianization.equivOfComm_apply]
          exact Abelianization.equivOfComm.symm_apply_apply (ψ v)
        rw [h2]
        exact hpow_M r v
      have hpow_sub : ∀ k : ℕ, ∀ x : Additive (Abelianization F),
          eF (((inducedAbLinEquiv ψ).toLinearMap - 1) ^ k <| x) =
            ((M.1 ^ r - 1) ^ k).mulVec (eF x) := by
        intro k
        induction k with
        | zero => intro x; simp
        | succ k ihk =>
          intro x
          rw [pow_succ', Module.End.mul_apply, pow_succ', ← Matrix.mulVec_mulVec, ← ihk]
          simp [LinearMap.sub_apply, map_sub, hact, Matrix.sub_mulVec]
      apply LinearMap.ext; intro x
      apply eF.injective
      rw [hpow_sub m x, hMr, Matrix.zero_mulVec, LinearMap.zero_apply, map_zero]
    have hnil : Group.IsNilpotent (F ⋊[zpowAction ψ] Multiplicative ℤ) :=
      isNilpotent_semidirect_of_unipotent_ab ψ hψ_ab
    -- Embed F ⋊_ψ ℤ as a normal index-r subgroup of F ⋊_{matrixAut M} ℤ
    let K : Subgroup (F ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) :=
      { carrier := {p | (r : ℤ) ∣ Multiplicative.toAdd p.right}
        one_mem' := dvd_zero _
        mul_mem' := fun {p q} hp hq => by
          change (r : ℤ) ∣ Multiplicative.toAdd (p * q).right
          rw [SemidirectProduct.mul_right, toAdd_mul]; exact dvd_add hp hq
        inv_mem' := fun {p} hp => by
          change (r : ℤ) ∣ Multiplicative.toAdd (p⁻¹).right
          rw [SemidirectProduct.inv_right, toAdd_inv]; exact dvd_neg.mpr hp }
    have : K.Normal := by
      constructor
      intro p hp g
      change (r : ℤ) ∣ Multiplicative.toAdd (g * p * g⁻¹).right
      have hp' : (r : ℤ) ∣ Multiplicative.toAdd p.right := hp
      simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right, add_comm, add_left_comm] using hp'
    have : NeZero r := ⟨hr_pos.ne'⟩
    have : K.FiniteIndex := by
      let f : (F ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) ⧸ K → ZMod r :=
        Quotient.lift (fun p => ((Multiplicative.toAdd p.right : ℤ) : ZMod r)) (fun p q hrel => by
          have hpq : (r : ℤ) ∣ Multiplicative.toAdd (p⁻¹ * q).right := QuotientGroup.leftRel_apply.mp hrel
          rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
          have hsub : Multiplicative.toAdd p.right - Multiplicative.toAdd q.right =
              -(Multiplicative.toAdd (p⁻¹ * q).right) := by
            simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, sub_eq_add_neg, add_comm]
          rw [hsub]; exact dvd_neg.mpr hpq)
      have hf_inj : Function.Injective f := by
        intro x y hxy
        induction x using QuotientGroup.induction_on with | H p =>
        induction y using QuotientGroup.induction_on with | H q =>
        apply QuotientGroup.eq.mpr
        have hxy' : ((Multiplicative.toAdd p.right : ℤ) : ZMod r) =
            ((Multiplicative.toAdd q.right : ℤ) : ZMod r) := hxy
        have hsub : (r : ℤ) ∣ (Multiplicative.toAdd q.right - Multiplicative.toAdd p.right) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hxy', sub_self]
        change (r : ℤ) ∣ Multiplicative.toAdd (p⁻¹ * q).right
        simpa [SemidirectProduct.mul_right, SemidirectProduct.inv_right, sub_eq_add_neg, add_comm] using hsub
      have : Finite ((F ⋊[zpowAction (matrixAut M)] Multiplicative ℤ) ⧸ K) := Finite.of_injective f hf_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    let eK : (F ⋊[zpowAction ψ] Multiplicative ℤ) ≃* K :=
      { toFun := fun p => ⟨⟨p.left, Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd p.right)⟩,
          dvd_mul_right _ _⟩
        invFun := fun q => ⟨q.1.left, Multiplicative.ofAdd (Multiplicative.toAdd q.1.right / (r : ℤ))⟩
        left_inv := fun p => by
          apply SemidirectProduct.ext
          · rfl
          · change Multiplicative.ofAdd (((r : ℤ) * Multiplicative.toAdd p.right) / (r : ℤ)) = p.right
            rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hr_pos.ne')]; rfl
        right_inv := fun q => by
          apply Subtype.ext; apply SemidirectProduct.ext
          · rfl
          · change Multiplicative.ofAdd ((r : ℤ) * (Multiplicative.toAdd q.1.right / (r : ℤ))) = q.1.right
            rw [Int.mul_ediv_cancel' q.2]; rfl
        map_mul' := fun p q => by
          apply Subtype.ext; apply SemidirectProduct.ext
          · change p.left * ((matrixAut M ^ r) ^ Multiplicative.toAdd p.right) q.left =
              p.left * (matrixAut M ^ ((r : ℤ) * Multiplicative.toAdd p.right)) q.left
            rw [← zpow_natCast, ← zpow_mul]
          · change Multiplicative.ofAdd ((r : ℤ) * (Multiplicative.toAdd p.right + Multiplicative.toAdd q.right)) =
              Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd p.right) *
              Multiplicative.ofAdd ((r : ℤ) * Multiplicative.toAdd q.right)
            rw [mul_add, ofAdd_add] }
    have : Group.IsNilpotent K := (Group.isNilpotent_congr eK).mp hnil
    have : Group.FG F := by
      have : AddGroup.FG (Fin m → ℤ) := by
        refine ⟨⟨Finset.univ.image (fun j : Fin m => Pi.single j (1 : ℤ)), eq_top_iff.mpr fun v _ => ?_⟩⟩
        have hsum : v = ∑ j : Fin m, (v j) • Pi.single j (1 : ℤ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        rw [hsum]
        refine AddSubgroup.sum_mem _ fun j _ =>
          zsmul_mem (AddSubgroup.subset_closure (Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))) _
      exact Group.fg_of_mul_group_fg
    have : Group.FG (F ⋊[zpowAction ψ] Multiplicative ℤ) := by
      classical
      obtain ⟨SF, hSF⟩ := group_fg_iff_finset.mp (inferInstance : Group.FG F)
      rw [group_fg_iff_finset]
      let inlψ : F →* (F ⋊[zpowAction ψ] Multiplicative ℤ) := SemidirectProduct.inl
      let inrψ : Multiplicative ℤ →* (F ⋊[zpowAction ψ] Multiplicative ℤ) := SemidirectProduct.inr
      let S : Finset (F ⋊[zpowAction ψ] Multiplicative ℤ) :=
        SF.image inlψ ∪ {inrψ (Multiplicative.ofAdd (1 : ℤ))}
      refine ⟨S, eq_top_iff.mpr fun g _ => ?_⟩
      rw [← SemidirectProduct.inl_left_mul_inr_right g]
      refine mul_mem ?_ ?_
      · have hgl : g.left ∈ Subgroup.closure (SF : Set F) := by rw [hSF]; trivial
        have hmap : Subgroup.map inlψ (Subgroup.closure (SF : Set F)) =
            Subgroup.closure ((SF.image inlψ : Finset _) : Set _) := by
          rw [Finset.coe_image, MonoidHom.map_closure]
        exact Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)
          (hmap ▸ ⟨g.left, hgl, rfl⟩)
      · have hz : g.right = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g.right) := by
          rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one]; rfl
        change inrψ g.right ∈ _
        rw [hz, map_zpow]
        exact zpow_mem (Subgroup.subset_closure (by simp [S])) _
    have : Group.FG K := Group.fg_of_surjective (f := eK.toMonoidHom) eK.surjective
    exact hasPolynomialGrowth_of_normal_finiteIndex (N := K) hasPolynomialGrowth_of_isNilpotent

end MainInduction

/-! ### Section 8: Explicit 4-factor counterexample to naive full abelianization -/

section Counterexample

private def T0 : PolyZTower 0 := PUnit.unit

private def φ1 : MulAut (TowerGroup T0) := MulEquiv.refl _

private def T1 : PolyZTower 1 := ⟨T0, φ1⟩

private def t0ToMul (x : TowerGroup T0) : Multiplicative ℤ := x

private def mulToT0 (x : Multiplicative ℤ) : TowerGroup T0 := x

private lemma zpowAction_φ1 (z : Multiplicative ℤ) (x : TowerGroup T0) :
    zpowAction φ1 z x = x := by
  change ((1 : MulAut (TowerGroup T0)) ^ Multiplicative.toAdd z) x = x
  rw [one_zpow]
  rfl

private def φ2 : MulAut (TowerGroup T1) where
  toFun p := ⟨p.left⁻¹, p.right⁻¹⟩
  invFun p := ⟨p.left⁻¹, p.right⁻¹⟩
  left_inv p := by apply SemidirectProduct.ext <;> simp
  right_inv p := by apply SemidirectProduct.ext <;> simp
  map_mul' p q := by
    let p1 : TowerGroup T0 ⋊[zpowAction φ1] Multiplicative ℤ := p
    let q1 : TowerGroup T0 ⋊[zpowAction φ1] Multiplicative ℤ := q
    apply SemidirectProduct.ext
    · change (p1.left * zpowAction φ1 p1.right q1.left)⁻¹ = p1.left⁻¹ * zpowAction φ1 p1.right⁻¹ q1.left⁻¹
      rw [zpowAction_φ1, zpowAction_φ1]
      let a : Multiplicative ℤ := p1.left
      let b : Multiplicative ℤ := q1.left
      change (a * b)⁻¹ = a⁻¹ * b⁻¹
      rw [mul_inv_rev, mul_comm]
    · change (p1.right * q1.right)⁻¹ = p1.right⁻¹ * q1.right⁻¹
      rw [mul_inv_rev, mul_comm]

private def T2 : PolyZTower 2 := ⟨T1, φ2⟩

private def catAut : MulAut (TowerGroup T1) where
  toFun p :=
    let a : Multiplicative ℤ := p.left
    let b : Multiplicative ℤ := p.right
    ⟨a ^ 2 * b, a * b⟩
  invFun p :=
    let a : Multiplicative ℤ := p.left
    let b : Multiplicative ℤ := p.right
    ⟨a * b⁻¹, a⁻¹ * b ^ 2⟩
  left_inv p := by
    let a : Multiplicative ℤ := p.left
    let b : Multiplicative ℤ := p.right
    apply SemidirectProduct.ext
    · change (a ^ 2 * b) * (a * b)⁻¹ = a
      apply Multiplicative.toAdd.injective; simp; ring
    · change (a ^ 2 * b)⁻¹ * (a * b) ^ 2 = b
      apply Multiplicative.toAdd.injective; simp; ring
  right_inv p := by
    let a : Multiplicative ℤ := p.left
    let b : Multiplicative ℤ := p.right
    apply SemidirectProduct.ext
    · change (a * b⁻¹) ^ 2 * (a⁻¹ * b ^ 2) = a
      apply Multiplicative.toAdd.injective; simp; ring
    · change (a * b⁻¹) * (a⁻¹ * b ^ 2) = b
      apply Multiplicative.toAdd.injective; simp; ring
  map_mul' p q := by
    let p1 : TowerGroup T0 ⋊[zpowAction φ1] Multiplicative ℤ := p
    let q1 : TowerGroup T0 ⋊[zpowAction φ1] Multiplicative ℤ := q
    let a₁ : Multiplicative ℤ := t0ToMul p1.left
    let b₁ : Multiplicative ℤ := p1.right
    let a₂ : Multiplicative ℤ := t0ToMul q1.left
    let b₂ : Multiplicative ℤ := q1.right
    have hz : ∀ z (x : Multiplicative ℤ), t0ToMul (zpowAction φ1 z (mulToT0 x)) = x :=
      fun z x => zpowAction_φ1 z (mulToT0 x)
    apply SemidirectProduct.ext
    · have hL : t0ToMul (p1 * q1).left = a₁ * a₂ := by
        change t0ToMul (p1.left * zpowAction φ1 p1.right q1.left) = a₁ * a₂
        rw [zpowAction_φ1]
        rfl
      have hmul : ∀ x y : Multiplicative ℤ, mulToT0 x * mulToT0 y = mulToT0 (x * y) := fun _ _ => rfl
      change mulToT0 ((t0ToMul (p1 * q1).left) ^ 2 * (b₁ * b₂)) =
        mulToT0 (a₁ ^ 2 * b₁) * zpowAction φ1 (a₁ * b₁) (mulToT0 (a₂ ^ 2 * b₂))
      rw [hL, zpowAction_φ1, hmul]
      congr 1
      apply Multiplicative.toAdd.injective
      simp
      ring
    · change (a₁ * t0ToMul (zpowAction φ1 b₁ (mulToT0 a₂))) * (b₁ * b₂) =
        (a₁ * b₁) * (a₂ * b₂)
      rw [hz]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul]
      ring

private lemma catAut_comm_φ2 (p : TowerGroup T1) : catAut (φ2 p) = φ2 (catAut p) := by
  let a : Multiplicative ℤ := p.left
  let b : Multiplicative ℤ := p.right
  apply SemidirectProduct.ext
  · change (a⁻¹) ^ 2 * b⁻¹ = (a ^ 2 * b)⁻¹
    simp [sq, mul_comm, mul_left_comm, mul_assoc]
  · change a⁻¹ * b⁻¹ = (a * b)⁻¹
    simp [mul_comm]

private lemma catAut_comm_zpowAction_φ2 (z : Multiplicative ℤ) (p : TowerGroup T1) :
    catAut (zpowAction φ2 z p) = zpowAction φ2 z (catAut p) := by
  change catAut ((φ2 ^ Multiplicative.toAdd z) p) = (φ2 ^ Multiplicative.toAdd z) (catAut p)
  have hinv : ∀ q : TowerGroup T1, φ2.symm q = φ2 q := fun _ => rfl
  induction Multiplicative.toAdd z with
  | zero => simp
  | succ k ihk =>
    rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, MulAut.mul_apply, MulAut.mul_apply,
      catAut_comm_φ2, ihk]
  | pred k ihk =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, MulAut.mul_apply, MulAut.mul_apply]
    change catAut (φ2.symm ((φ2 ^ (-↑k : ℤ)) p)) = φ2.symm ((φ2 ^ (-↑k : ℤ)) (catAut p))
    rw [hinv, hinv, catAut_comm_φ2, ihk]

private def φ3 : MulAut (TowerGroup T2) where
  toFun p := ⟨catAut p.left, p.right⟩
  invFun p := ⟨catAut.symm p.left, p.right⟩
  left_inv p := by apply SemidirectProduct.ext <;> simp
  right_inv p := by apply SemidirectProduct.ext <;> simp
  map_mul' p q := by
    apply SemidirectProduct.ext
    · change catAut (p.left * zpowAction φ2 p.right q.left) =
        catAut p.left * zpowAction φ2 p.right (catAut q.left)
      rw [map_mul, catAut_comm_zpowAction_φ2]
    · rfl

private def T3 : PolyZTower 3 := ⟨T2, φ3⟩

private def negLinearEquiv (A : Type) [AddCommGroup A] : A ≃ₗ[ℤ] A where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' := fun r x => by simp

private lemma hasQuasiUnipotentMatrix_id_one {A : Type} [AddCommGroup A]
    (e : A ≃ₗ[ℤ] ℤ) : HasQuasiUnipotentMatrix (LinearEquiv.refl ℤ A) := by
  let b : Module.Basis (Fin 1) ℤ A :=
    Module.Basis.ofEquivFun (e.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm)
  refine ⟨1, b, 1, by simp, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp
  · intro μ hμ
    have h1 : (1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp
    have hcp : ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℂ)).charpoly = Polynomial.X - 1 := by
      rw [h1, Matrix.charpoly_one, Fintype.card_fin, pow_one]
    rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      sub_eq_zero] at hμ
    exact ⟨1, Nat.zero_lt_one, by simp [hμ]⟩

private lemma hasQuasiUnipotentMatrix_neg_two {A : Type} [AddCommGroup A]
    (e : A ≃ₗ[ℤ] (Fin 2 → ℤ)) : HasQuasiUnipotentMatrix (negLinearEquiv A) := by
  let b : Module.Basis (Fin 2) ℤ A := Module.Basis.ofEquivFun e
  refine ⟨2, b, -1, ?_, ?_, ?_⟩
  · have hdet : (-1 : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by decide
    rw [hdet]
    exact isUnit_one
  · ext i j
    have hneg : (negLinearEquiv A).toLinearMap = -(1 : Module.End ℤ A) := by
      apply LinearMap.ext; intro x; rfl
    rw [hneg, map_neg, LinearMap.toMatrix_one]
  · intro μ hμ
    have hmat : ((-1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℂ)) =
        Matrix.diagonal (fun _ : Fin 2 => (-1 : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [hmat, Matrix.charpoly_diagonal, Fin.prod_univ_two] at hμ
    simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_neg_eq_add] at hμ
    have hμ1 : μ = -1 := by
      rcases mul_eq_zero.mp hμ with h | h <;> exact eq_neg_of_add_eq_zero_left h
    exact ⟨2, by norm_num, by rw [hμ1]; norm_num⟩

private lemma counterexample_naive_qu : TowerNaiveAbelianQuasiUnipotent T3 := by
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · -- Step 1: T0 = Multiplicative ℤ, φ1 = id
    have heq : inducedTFAbEquiv φ1 = LinearEquiv.refl ℤ (TorsionFreeAbelianization (TowerGroup T0)) := by
      apply LinearEquiv.ext; intro x
      induction x using Submodule.Quotient.induction_on with | H a =>
      rcases Additive.ofMul.surjective a with ⟨b, rfl⟩
      induction b using QuotientGroup.induction_on with | H g =>
      change Submodule.Quotient.mk (Additive.ofMul (MulEquiv.abelianizationCongr φ1 (Abelianization.of g))) =
        Submodule.Quotient.mk (Additive.ofMul (Abelianization.of g))
      rw [abelianizationCongr_of]
      rfl
    rw [heq]
    let f0 : Additive (Abelianization (Multiplicative ℤ)) →ₗ[ℤ] ℤ :=
      ({ toFun := fun x => Multiplicative.toAdd (Abelianization.equivOfComm.symm (Additive.toMul x))
         map_zero' := by simp
         map_add' := fun x y => by simp [map_mul] } :
          Additive (Abelianization (Multiplicative ℤ)) →+ ℤ).toIntLinearMap
    let e0 : TorsionFreeAbelianization (Multiplicative ℤ) ≃ₗ[ℤ] ℤ :=
      { toFun := Submodule.liftQ (Submodule.torsion ℤ (Additive (Abelianization (Multiplicative ℤ)))) f0
          (fun x ⟨a, ha⟩ => by
            have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
            change (a : ℤ) • x = 0 at ha
            have h1 : (a : ℤ) • f0 x = 0 := by rw [← map_smul, ha, map_zero]
            exact (mul_eq_zero.mp h1).resolve_left ha0)
        invFun := fun k => Submodule.Quotient.mk (Additive.ofMul (Abelianization.of (Multiplicative.ofAdd k)))
        left_inv := fun q => by
          induction q using Submodule.Quotient.induction_on with | H a =>
          rcases Additive.ofMul.surjective a with ⟨b, rfl⟩
          induction b using QuotientGroup.induction_on with | H g =>
          change Submodule.Quotient.mk (Additive.ofMul (Abelianization.of
            (Multiplicative.ofAdd (Multiplicative.toAdd (Abelianization.equivOfComm.symm (Abelianization.of g)))))) =
            Submodule.Quotient.mk (Additive.ofMul (Abelianization.of g))
          have h1 : Abelianization.equivOfComm.symm (Abelianization.of g) = g := by
            rw [← Abelianization.equivOfComm_apply]
            exact Abelianization.equivOfComm.symm_apply_apply g
          rw [h1]
          rfl
        right_inv := fun k => by
          change Multiplicative.toAdd (Abelianization.equivOfComm.symm
            (Abelianization.of (Multiplicative.ofAdd k))) = k
          have h1 : Abelianization.equivOfComm.symm (Abelianization.of (Multiplicative.ofAdd k)) =
              Multiplicative.ofAdd k := by
            rw [← Abelianization.equivOfComm_apply]
            exact Abelianization.equivOfComm.symm_apply_apply _
          rw [h1]
          rfl
        map_add' := map_add _
        map_smul' := map_smul _ }
    exact hasQuasiUnipotentMatrix_id_one e0
  · -- Step 2: T1 ≅ ℤ², φ2 = inv
    have heq : inducedTFAbEquiv φ2 = negLinearEquiv (TorsionFreeAbelianization (TowerGroup T1)) := by
      apply LinearEquiv.ext; intro x
      induction x using Submodule.Quotient.induction_on with | H a =>
      rcases Additive.ofMul.surjective a with ⟨b, rfl⟩
      induction b using QuotientGroup.induction_on with | H g =>
      change Submodule.Quotient.mk (Additive.ofMul (MulEquiv.abelianizationCongr φ2 (Abelianization.of g))) =
        -(Submodule.Quotient.mk (Additive.ofMul (Abelianization.of g)))
      rw [abelianizationCongr_of, ← Submodule.Quotient.mk_neg]
      have hinv : φ2 g = g⁻¹ := by
        let g1 : TowerGroup T0 ⋊[zpowAction φ1] Multiplicative ℤ := g
        apply SemidirectProduct.ext
        · change g1.left⁻¹ = zpowAction φ1 g1.right⁻¹ g1.left⁻¹
          rw [zpowAction_φ1]
        · rfl
      rw [hinv, map_inv]
      rfl
    rw [heq]
    -- Build e1 : TorsionFreeAbelianization (TowerGroup T1) ≃ₗ[ℤ] (Fin 2 → ℤ)
    let toVec : TowerGroup T1 →* Multiplicative (Fin 2 → ℤ) :=
      { toFun := fun p => Multiplicative.ofAdd ![Multiplicative.toAdd (t0ToMul p.left),
          Multiplicative.toAdd p.right]
        map_one' := by
          apply Multiplicative.toAdd.injective
          ext i; fin_cases i <;> rfl
        map_mul' := fun p q => by
          let p1 : TowerGroup T0 ⋊[zpowAction φ1] Multiplicative ℤ := p
          let q1 : TowerGroup T0 ⋊[zpowAction φ1] Multiplicative ℤ := q
          apply Multiplicative.toAdd.injective
          ext i
          fin_cases i
          · change Multiplicative.toAdd (t0ToMul (p1.left * zpowAction φ1 p1.right q1.left)) =
              Multiplicative.toAdd (t0ToMul p1.left) + Multiplicative.toAdd (t0ToMul q1.left)
            rw [zpowAction_φ1]
            exact toAdd_mul (t0ToMul p1.left) (t0ToMul q1.left)
          · change Multiplicative.toAdd (p1.right * q1.right) =
              Multiplicative.toAdd p1.right + Multiplicative.toAdd q1.right
            exact toAdd_mul p1.right q1.right }
    let f1 : Additive (Abelianization (TowerGroup T1)) →ₗ[ℤ] (Fin 2 → ℤ) :=
      ({ toFun := fun x => Multiplicative.toAdd (Abelianization.lift toVec (Additive.toMul x))
         map_zero' := by simp
         map_add' := fun x y => by simp [map_mul] } :
          Additive (Abelianization (TowerGroup T1)) →+ (Fin 2 → ℤ)).toIntLinearMap
    let e1 : TorsionFreeAbelianization (TowerGroup T1) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
      { toFun := Submodule.liftQ (Submodule.torsion ℤ (Additive (Abelianization (TowerGroup T1)))) f1
          (fun x ⟨a, ha⟩ => by
            have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
            change (a : ℤ) • x = 0 at ha
            have h1 : (a : ℤ) • f1 x = 0 := by rw [← map_smul, ha, map_zero]
            ext i
            have hi := congrFun h1 i
            exact (mul_eq_zero.mp hi).resolve_left ha0)
        invFun := fun v => Submodule.Quotient.mk (Additive.ofMul (Abelianization.of
          (⟨mulToT0 (Multiplicative.ofAdd (v 0)), Multiplicative.ofAdd (v 1)⟩ : TowerGroup T1)))
        left_inv := fun q => by
          induction q using Submodule.Quotient.induction_on with | H a =>
          rcases Additive.ofMul.surjective a with ⟨b, rfl⟩
          induction b using QuotientGroup.induction_on with | H p =>
          have hf0 : f1 (Additive.ofMul (Abelianization.of p)) 0 =
              Multiplicative.toAdd (t0ToMul p.left) := by
            change Multiplicative.toAdd (Abelianization.lift toVec (Abelianization.of p)) 0 = _
            rw [Abelianization.lift_apply_of]; rfl
          have hf1 : f1 (Additive.ofMul (Abelianization.of p)) 1 = Multiplicative.toAdd p.right := by
            change Multiplicative.toAdd (Abelianization.lift toVec (Abelianization.of p)) 1 = _
            rw [Abelianization.lift_apply_of]; rfl
          change Submodule.Quotient.mk (Additive.ofMul (Abelianization.of
            (⟨mulToT0 (Multiplicative.ofAdd (f1 (Additive.ofMul (Abelianization.of p)) 0)),
              Multiplicative.ofAdd (f1 (Additive.ofMul (Abelianization.of p)) 1)⟩ : TowerGroup T1))) =
            Submodule.Quotient.mk (Additive.ofMul (Abelianization.of p))
          rw [hf0, hf1]
          rfl
        right_inv := fun v => by
          let g : TowerGroup T1 := ⟨mulToT0 (Multiplicative.ofAdd (v 0)), Multiplicative.ofAdd (v 1)⟩
          ext i
          fin_cases i
          · change Multiplicative.toAdd (Abelianization.lift toVec (Abelianization.of g)) 0 = v 0
            rw [Abelianization.lift_apply_of]; rfl
          · change Multiplicative.toAdd (Abelianization.lift toVec (Abelianization.of g)) 1 = v 1
            rw [Abelianization.lift_apply_of]; rfl
        map_add' := map_add _
        map_smul' := map_smul _ }
    exact hasQuasiUnipotentMatrix_neg_two e1
  · -- Step 3: T2 = T1 ⋊_{φ2} ℤ, where T1 dies in TFAb(T2) so TFAb(T2) ≃ₗ ℤ and φ3 acts as id!
    let inl2 : TowerGroup T1 →* TowerGroup T2 := SemidirectProduct.inl
    let inr2 : Multiplicative ℤ →* TowerGroup T2 := SemidirectProduct.inr
    let rHom2 : TowerGroup T2 →* Multiplicative ℤ := SemidirectProduct.rightHom
    have hkill_inl : ∀ g : TowerGroup T1,
        (Submodule.Quotient.mk (Additive.ofMul (Abelianization.of (inl2 g))) :
          TorsionFreeAbelianization (TowerGroup T2)) = 0 := by
      intro g
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ?_⟩
      change (2 : ℤ) • Additive.ofMul (Abelianization.of (inl2 g)) = 0
      -- Show (Abelianization.of (inl2 g)) ^ 2 = 1 because ⁅inr2 1, inl2 g⁻¹⁆ = (inl2 g) ^ 2
      have hcomm : ⁅inr2 (Multiplicative.ofAdd (1 : ℤ)), inl2 g⁻¹⁆ = (inl2 g) ^ 2 := by
        have h1 : inr2 (Multiplicative.ofAdd (1 : ℤ)) * inl2 g⁻¹ *
            (inr2 (Multiplicative.ofAdd (1 : ℤ)))⁻¹ = inl2 (φ2 g⁻¹) := by
          have h2 : SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) *
              SemidirectProduct.inl g⁻¹ *
              (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ =
              (SemidirectProduct.inl (zpowAction φ2 (Multiplicative.ofAdd (1 : ℤ)) g⁻¹) :
                TowerGroup T1 ⋊[zpowAction φ2] Multiplicative ℤ) := by
            rw [← map_inv, SemidirectProduct.inl_aut]
          have h3 : zpowAction φ2 (Multiplicative.ofAdd (1 : ℤ)) g⁻¹ = φ2 g⁻¹ := by
            change (φ2 ^ (1 : ℤ)) g⁻¹ = φ2 g⁻¹
            rw [zpow_one]
          rw [h3] at h2
          exact h2
        have hφ2_inv : φ2 g⁻¹ = g := by
          let g1 : TowerGroup T0 ⋊[zpowAction φ1] Multiplicative ℤ := g
          apply SemidirectProduct.ext
          · change (zpowAction φ1 g1.right⁻¹ g1.left⁻¹)⁻¹ = g1.left
            rw [zpowAction_φ1, inv_inv]
          · change (g1.right⁻¹)⁻¹ = g1.right
            exact inv_inv g1.right
        rw [commutatorElement_def, h1, hφ2_inv, map_inv, inv_inv, sq]
      have hab1 : Abelianization.of ((inl2 g) ^ 2) = 1 := by
        rw [← hcomm, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm _ _
      have hpow2 : (2 : ℤ) • Additive.ofMul (Abelianization.of (inl2 g)) =
          Additive.ofMul (Abelianization.of ((inl2 g) ^ 2)) := by
        change Additive.ofMul (Abelianization.of (inl2 g) ^ (2 : ℤ)) =
          Additive.ofMul (Abelianization.of ((inl2 g) ^ 2))
        rw [zpow_two, ← map_mul, ← sq]
      rw [hpow2, hab1]
      rfl
    have heq : inducedTFAbEquiv φ3 = LinearEquiv.refl ℤ (TorsionFreeAbelianization (TowerGroup T2)) := by
      apply LinearEquiv.ext; intro x
      induction x using Submodule.Quotient.induction_on with | H a =>
      rcases Additive.ofMul.surjective a with ⟨b, rfl⟩
      induction b using QuotientGroup.induction_on with | H p =>
      change Submodule.Quotient.mk (Additive.ofMul (MulEquiv.abelianizationCongr φ3 (Abelianization.of p))) =
        Submodule.Quotient.mk (Additive.ofMul (Abelianization.of p))
      rw [abelianizationCongr_of]
      have hdecomp1 : p = inl2 p.left * inr2 p.right :=
        (SemidirectProduct.inl_left_mul_inr_right p).symm
      have hdecomp2 : φ3 p = inl2 (catAut p.left) * inr2 p.right :=
        (SemidirectProduct.inl_left_mul_inr_right (φ3 p)).symm
      conv_lhs => rw [hdecomp2]
      conv_rhs => rw [hdecomp1]
      simp only [map_mul, ofMul_mul, Submodule.Quotient.mk_add, hkill_inl, zero_add]
    rw [heq]
    let f2 : Additive (Abelianization (TowerGroup T2)) →ₗ[ℤ] ℤ :=
      ({ toFun := fun x => Multiplicative.toAdd (Abelianization.lift rHom2 (Additive.toMul x))
         map_zero' := by
           change Multiplicative.toAdd (Abelianization.lift rHom2 1) = 0
           rw [map_one]; rfl
         map_add' := fun x y => by
           change Multiplicative.toAdd (Abelianization.lift rHom2 (Additive.toMul x * Additive.toMul y)) = _
           rw [map_mul, toAdd_mul] } :
          Additive (Abelianization (TowerGroup T2)) →+ ℤ).toIntLinearMap
    let e2 : TorsionFreeAbelianization (TowerGroup T2) ≃ₗ[ℤ] ℤ :=
      { toFun := Submodule.liftQ (Submodule.torsion ℤ (Additive (Abelianization (TowerGroup T2)))) f2
          (fun x ⟨a, ha⟩ => by
            have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
            change (a : ℤ) • x = 0 at ha
            have h1 : (a : ℤ) • f2 x = 0 := by rw [← map_smul, ha, map_zero]
            exact (mul_eq_zero.mp h1).resolve_left ha0)
        invFun := fun k => Submodule.Quotient.mk (Additive.ofMul
          (Abelianization.of (inr2 (Multiplicative.ofAdd k))))
        left_inv := fun q => by
          induction q using Submodule.Quotient.induction_on with | H a =>
          rcases Additive.ofMul.surjective a with ⟨b, rfl⟩
          induction b using QuotientGroup.induction_on with | H p =>
          have hf2 : f2 (Additive.ofMul (Abelianization.of p)) = Multiplicative.toAdd p.right := by
            change Multiplicative.toAdd (Abelianization.lift rHom2 (Abelianization.of p)) = _
            rw [Abelianization.lift_apply_of]
            rfl
          change Submodule.Quotient.mk (Additive.ofMul (Abelianization.of
            (inr2 (Multiplicative.ofAdd (f2 (Additive.ofMul (Abelianization.of p))))))) =
            Submodule.Quotient.mk (Additive.ofMul (Abelianization.of p))
          rw [hf2]
          conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right p]
          change Submodule.Quotient.mk (Additive.ofMul (Abelianization.of (inr2 p.right))) =
            Submodule.Quotient.mk (Additive.ofMul (Abelianization.of (inl2 p.left * inr2 p.right)))
          simp only [map_mul, ofMul_mul, Submodule.Quotient.mk_add, hkill_inl, zero_add]
        right_inv := fun k => by
          change Multiplicative.toAdd (Abelianization.lift rHom2
            (Abelianization.of (inr2 (Multiplicative.ofAdd k)))) = k
          rw [Abelianization.lift_apply_of]
          rfl
        map_add' := map_add _
        map_smul' := map_smul _ }
    exact hasQuasiUnipotentMatrix_id_one e2

private def catMatrix : Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], !![1, -1; -1, 2], by decide, by decide⟩

private lemma catMatrix_not_quasiUnipotent : ¬ IsQuasiUnipotentMatrix catMatrix.1 := by
  rw [isQuasiUnipotentMatrix_iff_norm_eq_one]
  push Not
  let μR : ℝ := (3 + Real.sqrt 5) / 2
  let μ : ℂ := (μR : ℂ)
  refine ⟨μ, ?_, ?_⟩
  · have hcp : (catMatrix.1.map (Int.cast : ℤ → ℂ)).charpoly =
        Polynomial.X ^ 2 - Polynomial.C (3 : ℂ) * Polynomial.X + 1 := by
      have hdet : (catMatrix.1.map (Int.cast : ℤ → ℂ)).charpoly =
          (Matrix.charmatrix (catMatrix.1.map (Int.cast : ℤ → ℂ))).det := rfl
      rw [hdet, Matrix.det_fin_two]
      simp [catMatrix, map_ofNat]
      ring
    rw [hcp, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, μ, μR]
    norm_cast
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  · have hgt : 1 < μR := by
      have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      dsimp [μR]; linarith
    have hnorm : ‖μ‖ = μR := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hnorm]
    exact ne_of_gt hgt

private lemma counterexample_exp : HasExponentialGrowth (TowerGroup T3) := by
  have hexp_cat : HasExponentialGrowth
      (Multiplicative (Fin 2 → ℤ) ⋊[zpowAction (matrixAut catMatrix)] Multiplicative ℤ) :=
    hasExponentialGrowth_matrixSemidirect_of_not_quasiUnipotent catMatrix catMatrix_not_quasiUnipotent
  have : Group.FG (TowerGroup T3) := fg_of_allSubgroupsFG (allSubgroupsFG_towerGroup T3)
  let embBase : Multiplicative (Fin 2 → ℤ) →* TowerGroup T2 :=
    { toFun := fun v => ⟨⟨Multiplicative.ofAdd (Multiplicative.toAdd v 0),
        Multiplicative.ofAdd (Multiplicative.toAdd v 1)⟩, 1⟩
      map_one' := rfl
      map_mul' := fun u v => by
        apply SemidirectProduct.ext
        · apply SemidirectProduct.ext
          · have hz1 : ∀ z (x : Multiplicative ℤ), t0ToMul (zpowAction φ1 z (mulToT0 x)) = x :=
              fun z x => zpowAction_φ1 z (mulToT0 x)
            change Multiplicative.ofAdd (Multiplicative.toAdd u 0 + Multiplicative.toAdd v 0) =
              Multiplicative.ofAdd (Multiplicative.toAdd u 0) *
              t0ToMul (zpowAction φ1 (Multiplicative.ofAdd (Multiplicative.toAdd u 1))
                (mulToT0 (Multiplicative.ofAdd (Multiplicative.toAdd v 0))))
            rw [hz1, ofAdd_add]
          · change Multiplicative.ofAdd (Multiplicative.toAdd u 1 + Multiplicative.toAdd v 1) =
              Multiplicative.ofAdd (Multiplicative.toAdd u 1) * Multiplicative.ofAdd (Multiplicative.toAdd v 1)
            rw [ofAdd_add]
        · change (1 : Multiplicative ℤ) = 1 * 1
          simp }
  have hemb_eq : ∀ v : Multiplicative (Fin 2 → ℤ),
      embBase (matrixAut catMatrix v) = φ3 (embBase v) := by
    intro v
    apply SemidirectProduct.ext
    · apply SemidirectProduct.ext
      · change Multiplicative.ofAdd ((catMatrix.1.mulVec (Multiplicative.toAdd v)) 0) =
          Multiplicative.ofAdd (Multiplicative.toAdd v 0) ^ 2 *
          Multiplicative.ofAdd (Multiplicative.toAdd v 1)
        apply Multiplicative.toAdd.injective
        simp [catMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, two_mul, add_assoc]
      · change Multiplicative.ofAdd ((catMatrix.1.mulVec (Multiplicative.toAdd v)) 1) =
          Multiplicative.ofAdd (Multiplicative.toAdd v 0) *
          Multiplicative.ofAdd (Multiplicative.toAdd v 1)
        apply Multiplicative.toAdd.injective
        simp [catMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rfl
  have hemb_zpow : ∀ (z : Multiplicative ℤ) (v : Multiplicative (Fin 2 → ℤ)),
      embBase (zpowAction (matrixAut catMatrix) z v) = zpowAction φ3 z (embBase v) := by
    intro z
    change ∀ v, embBase ((matrixAut catMatrix ^ Multiplicative.toAdd z) v) =
      (φ3 ^ Multiplicative.toAdd z) (embBase v)
    induction Multiplicative.toAdd z with
    | zero => intro v; simp
    | succ k ihk =>
      intro v
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, zpow_add, zpow_one,
        MulAut.mul_apply, MulAut.mul_apply, hemb_eq, ihk]
    | pred k ihk =>
      intro v
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, zpow_add, zpow_neg_one,
        MulAut.mul_apply, MulAut.mul_apply]
      apply φ3.injective
      change φ3 (embBase ((matrixAut catMatrix).symm ((matrixAut catMatrix ^ (-↑k : ℤ)) v))) =
        φ3 (φ3.symm ((φ3 ^ (-↑k : ℤ)) (embBase v)))
      rw [φ3.apply_symm_apply, ← hemb_eq, (matrixAut catMatrix).apply_symm_apply, ihk]
  let inl3 : TowerGroup T2 →* TowerGroup T3 := SemidirectProduct.inl
  let inr3 : Multiplicative ℤ →* TowerGroup T3 := SemidirectProduct.inr
  let ι : (Multiplicative (Fin 2 → ℤ) ⋊[zpowAction (matrixAut catMatrix)] Multiplicative ℤ) →*
      TowerGroup T3 :=
    SemidirectProduct.lift (inl3.comp embBase) inr3 (fun z => by
      apply MonoidHom.ext; intro v
      change inl3 (embBase (zpowAction (matrixAut catMatrix) z v)) =
        inr3 z * inl3 (embBase v) * (inr3 z)⁻¹
      rw [hemb_zpow, ← map_inv]
      exact SemidirectProduct.inl_aut z (embBase v))
  have hι_eval : ∀ p, ι p = ⟨embBase p.left, p.right⟩ := by
    intro p
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right p]
    rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
    apply SemidirectProduct.ext
    · change embBase p.left * zpowAction φ3 1 1 = embBase p.left
      simp
    · change 1 * p.right = p.right
      simp
  have hι_inj : Function.Injective ι := by
    intro p q hpq
    rw [hι_eval, hι_eval] at hpq
    have hleft : embBase p.left = embBase q.left :=
      congrArg (fun x : TowerGroup T2 ⋊[zpowAction φ3] Multiplicative ℤ => x.left) hpq
    have hright : p.right = q.right :=
      congrArg (fun x : TowerGroup T2 ⋊[zpowAction φ3] Multiplicative ℤ => x.right) hpq
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      ext i
      fin_cases i
      · exact congrArg (fun x : TowerGroup T2 => Multiplicative.toAdd x.left.left) hleft
      · exact congrArg (fun x : TowerGroup T2 => Multiplicative.toAdd x.left.right) hleft
    · exact hright
  exact hasExponentialGrowth_of_injective_fg hι_inj hexp_cat

end Counterexample

end Mo429500Proof

theorem OMA.solution : type_of% @OMA.S_mo_429500.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n T
    rcases Mo429500Proof.polyZTower_main_induction n T with ⟨hvn, hpoly, hexp⟩
    have hpoly_qu : HasPolynomialGrowth (TowerGroup T) → TowerQuasiUnipotent T := by
      intro hp
      by_contra hnot
      exact Mo429500Proof.not_hasPolynomialGrowth_of_hasExponentialGrowth (hexp hnot) hp
    refine ⟨⟨fun hp => hvn (hpoly_qu hp), hpoly⟩, ⟨fun hv => hpoly_qu (hpoly hv), hvn⟩, ?_⟩
    constructor
    · intro hp he
      exact Mo429500Proof.not_hasPolynomialGrowth_of_hasExponentialGrowth he hp
    · intro hne
      by_contra hnp
      have hnot_qu : ¬ TowerQuasiUnipotent T := fun hq => hnp (hpoly (hvn hq))
      exact hne (hexp hnot_qu)
  · intro m M
    exact ⟨Mo429500Proof.matrixSemidirect_poly_iff M,
      Mo429500Proof.isQuasiUnipotentMatrix_iff_norm_eq_one M.1,
      Mo429500Proof.isQuasiUnipotentMatrix_iff_pow_sub_one_pow_eq_zero M.1⟩
  · exact ⟨Mo429500Proof.T3, Mo429500Proof.counterexample_naive_qu,
      Mo429500Proof.counterexample_exp,
      Mo429500Proof.not_hasPolynomialGrowth_of_hasExponentialGrowth Mo429500Proof.counterexample_exp⟩

