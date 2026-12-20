import OMAStatements.S_mo_453654

/-!
# Proof for mo-453654: functorial Hilbert-space-valued theories identify parallel maps

Source: https://mathoverflow.net/questions/453654
Credit: @chenyangsu (blueprint notes by @PianothShaveck)

Let `H` be a functor from `TopCat` to complex Hilbert spaces and bounded operators, and `f g : X ⟶ Y`.
Suppose `H f v ≠ H g v`. Let `Z = Σ (_ : ℕ), X`, with inclusions `ι n` and `y n = H (ι n) v`.

1. The `y n` are bounded. Otherwise pick `ψ k` with `‖y (ψ k)‖ > k (‖y k‖ + 1)`. The reindexing map
   `r ψ : Z ⟶ Z` satisfies `ι k ≫ r ψ = ι (ψ k)`, so `‖y (ψ k)‖ ≤ ‖H (r ψ)‖ ‖y k‖`, which fails once `k > ‖H (r ψ)‖`.
2. Greedy signs: `z 0 = 0`, `z (n+1) = z n ∓ y n` with the sign chosen so that the real part of the inner product
   term is not positive. The parallelogram identity gives `‖z N‖^2 ≤ N C^2`.
3. Two piecewise maps `h₁ h₂ : Z ⟶ Y` use `f` and `g` on opposite copies according to the same signs, so
   `(H h₁ - H h₂) (z N) = N • (H f v - H g v)`.
4. Hence `N ‖H f v - H g v‖ ≤ ‖H h₁ - H h₂‖ √N C` for all `N`, a contradiction.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_453654.main := by
  intro H _ _ _ Hmap _ hcomp X Y f g
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, Hmap f v ≠ Hmap g v := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  -- the countable disjoint union of copies of `X`, its inclusions and reindexings
  let Z : TopCat := TopCat.of (Σ _ : ℕ, X)
  let ι : ℕ → (X ⟶ Z) := fun n =>
    TopCat.ofHom ⟨Sigma.mk (β := fun _ : ℕ => (X : Type _)) n, continuous_sigmaMk⟩
  let r : (ℕ → ℕ) → (Z ⟶ Z) := fun ψ => TopCat.ofHom ⟨fun p => (⟨ψ p.1, p.2⟩ : Σ _ : ℕ, X),
    continuous_sigma fun i => (continuous_sigmaMk (σ := fun _ : ℕ => (X : Type _)) (i := ψ i) :)⟩
  have hr : ∀ ψ n, ι n ≫ r ψ = ι (ψ n) := by
    intro ψ n
    exact ConcreteCategory.hom_ext _ _ (fun x => rfl)
  let y : ℕ → H Z := fun n => Hmap (ι n) v
  -- step 1: the orbit of `v` under the inclusions is bounded (diagonal reindexing)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n, ‖y n‖ ≤ C := by
    by_contra hcon
    push Not at hcon
    choose ψ hψ using fun k : ℕ => hcon ((k : ℝ) * (‖y k‖ + 1))
    have key : ∀ k, y (ψ k) = Hmap (r ψ) (y k) := by
      intro k
      change Hmap (ι (ψ k)) v = Hmap (r ψ) (Hmap (ι k) v)
      rw [← hr ψ k, hcomp]
      rfl
    obtain ⟨k, hk⟩ := exists_nat_gt ‖Hmap (r ψ)‖
    have h1 := hψ k
    rw [key] at h1
    have h2 : ‖Hmap (r ψ) (y k)‖ ≤ ‖Hmap (r ψ)‖ * ‖y k‖ := ContinuousLinearMap.le_opNorm _ _
    have h3 : 0 ≤ ‖Hmap (r ψ)‖ := norm_nonneg _
    have h4 : 0 ≤ ‖y k‖ := norm_nonneg _
    nlinarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  -- step 2: greedy signs
  let z : ℕ → H Z := fun n => Nat.rec (motive := fun _ => H Z) 0
    (fun n zn => if 0 ≤ RCLike.re (inner ℂ zn (y n)) then zn - y n else zn + y n) n
  have hzs : ∀ n, z (n + 1) =
      if 0 ≤ RCLike.re (inner ℂ (z n) (y n)) then z n - y n else z n + y n := fun n => rfl
  have hnorm : ∀ N : ℕ, ‖z N‖ ^ 2 ≤ N * C ^ 2 := by
    intro N
    induction N with
    | zero => simp [z]
    | succ n ih =>
      have hy : ‖y n‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC n) 2
      rw [hzs]
      split_ifs with hs
      · rw [norm_sub_sq (𝕜 := ℂ)]
        push_cast
        nlinarith
      · rw [norm_add_sq (𝕜 := ℂ)]
        push_cast
        nlinarith
  -- step 3: two piecewise maps using `f` and `g` on opposite copies
  let pc₁ : ℕ → (X ⟶ Y) := fun n => if 0 ≤ RCLike.re (inner ℂ (z n) (y n)) then g else f
  let pc₂ : ℕ → (X ⟶ Y) := fun n => if 0 ≤ RCLike.re (inner ℂ (z n) (y n)) then f else g
  let h₁ : Z ⟶ Y := TopCat.ofHom ⟨fun p => pc₁ p.1 p.2, continuous_sigma fun i => (pc₁ i).hom.continuous⟩
  let h₂ : Z ⟶ Y := TopCat.ofHom ⟨fun p => pc₂ p.1 p.2, continuous_sigma fun i => (pc₂ i).hom.continuous⟩
  have hh₁ : ∀ n, Hmap h₁ (y n) = Hmap (pc₁ n) v := by
    intro n
    have : ι n ≫ h₁ = pc₁ n := ConcreteCategory.hom_ext _ _ (fun x => rfl)
    change Hmap h₁ (Hmap (ι n) v) = _
    rw [← ContinuousLinearMap.comp_apply, ← hcomp, this]
  have hh₂ : ∀ n, Hmap h₂ (y n) = Hmap (pc₂ n) v := by
    intro n
    have : ι n ≫ h₂ = pc₂ n := ConcreteCategory.hom_ext _ _ (fun x => rfl)
    change Hmap h₂ (Hmap (ι n) v) = _
    rw [← ContinuousLinearMap.comp_apply, ← hcomp, this]
  let D := Hmap h₁ - Hmap h₂
  have hD : ∀ N : ℕ, D (z N) = (N : ℂ) • (Hmap f v - Hmap g v) := by
    intro N
    induction N with
    | zero => simp [z]
    | succ n ih =>
      rw [hzs]
      have e1 := hh₁ n
      have e2 := hh₂ n
      simp only [pc₁, pc₂] at e1 e2
      split_ifs with hs
      · rw [if_pos hs] at e1 e2
        simp only [D, map_sub, sub_apply] at ih ⊢
        rw [ih, e1, e2]
        push_cast
        module
      · rw [if_neg hs] at e1 e2
        simp only [D, map_add, sub_apply] at ih ⊢
        rw [ih, e1, e2]
        push_cast
        module
  -- step 4: linear growth against square-root growth
  have hδ : 0 < ‖Hmap f v - Hmap g v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  set a := ‖Hmap f v - Hmap g v‖ with ha
  set K := ‖D‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (K ^ 2 * C ^ 2 / a ^ 2)
  have hNa : K ^ 2 * C ^ 2 < N * a ^ 2 := by
    rwa [div_lt_iff₀ (by positivity)] at hN
  have hN0 : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hNa; nlinarith [sq_nonneg (K * C)]
    · exact_mod_cast h
  have hle : (N : ℝ) * a ≤ K * ‖z N‖ := by
    have := D.le_opNorm (z N)
    rw [hD N, norm_smul, Complex.norm_natCast] at this
    exact this
  have hsq : ((N : ℝ) * a) ^ 2 ≤ K ^ 2 * (N * C ^ 2) := by
    have h0 : 0 ≤ (N : ℝ) * a := by positivity
    calc ((N : ℝ) * a) ^ 2 ≤ (K * ‖z N‖) ^ 2 := pow_le_pow_left₀ h0 hle 2
      _ = K ^ 2 * ‖z N‖ ^ 2 := by ring
      _ ≤ K ^ 2 * (N * C ^ 2) := mul_le_mul_of_nonneg_left (hnorm N) (by positivity)
  nlinarith
