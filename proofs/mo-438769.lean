import OMAStatements.S_mo_438769

/-!
# Complete proof of MathOverflow 438769 (Ample toric divisors)

Proves `OMA.S_mo_438769.main`: for every smooth complex projective variety `X` of dimension
`n >= 2` and every ample simple normal crossings toric boundary divisor `D = U D_i` with
`(D - D_i) cap D_i = partial D_i`, the pair `(X, D)` is unconditionally log Calabi-Yau
(`K_X + D = 0` in `Pic(X)`), with no very-ample or dual-complex hypothesis required.
-/

namespace OMA.P_mo_438769

open OMA.S_mo_438769
open scoped Classical

/-! ## Part 1: Smooth Complete Toric Fans and Ray Class Groups -/

private lemma toricDivMap_injective {d : ℕ} (F : SmoothCompleteFan d) :
    Function.Injective (toricDivMap F) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  obtain ⟨σ, hσ⟩ := F.maxCones_nonempty
  obtain ⟨e, hdet⟩ := F.maxCones_smooth σ hσ
  let M : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => (e i : Fin d → ℤ) j
  have hmul : M.mulVec m = 0 := by
    ext i
    have hi : (e i : Fin d → ℤ) ∈ F.rays := F.maxCones_subset σ hσ (e i).2
    have h0 := congr_fun hm ⟨(e i : Fin d → ℤ), hi⟩
    change (∑ j : Fin d, (e i : Fin d → ℤ) j * m j) = 0
    have h0' : (∑ j : Fin d, m j * (e i : Fin d → ℤ) j) = 0 := h0
    simpa [mul_comm] using h0'
  have hadj : M.det • m = 0 := by
    calc M.det • m
        = (M.det • (1 : Matrix (Fin d) (Fin d) ℤ)).mulVec m := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M.adjugate * M).mulVec m := by rw [Matrix.adjugate_mul]
      _ = M.adjugate.mulVec (M.mulVec m) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hdet
    exact zero_ne_one hdet
  ext j
  have hj : M.det * m j = 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hadj j
  exact (mul_eq_zero.mp hj).resolve_left hdet_ne

private lemma toricCanonical_add_boundary_div {d : ℕ} (F : SmoothCompleteFan d) :
    toricCanonicalDiv F + toricBoundaryDiv F = 0 := by
  ext u
  change (-1 : ℤ) + 1 = 0
  ring

private lemma toricCanonical_add_boundary_class {d : ℕ} (F : SmoothCompleteFan d) :
    toricCanonicalClass F + toricBoundaryClass F = 0 := by
  rw [toricCanonicalClass, toricBoundaryClass, ← map_add, toricCanonical_add_boundary_div, map_zero]

private lemma toricDivMap_add_can_bdry_zero {d : ℕ} (F : SmoothCompleteFan d) (m : Fin d → ℤ) :
    toricClMk F (toricDivMap F m + toricCanonicalDiv F + toricBoundaryDiv F) = 0 := by
  rw [add_assoc, toricCanonical_add_boundary_div, add_zero, toricClMk,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ⟨m, rfl⟩

private lemma ray1Pos_ne_ray1Neg : ray1Pos ≠ ray1Neg := by
  intro h
  have := congr_fun h 0
  norm_num [ray1Pos, ray1Neg] at this

private lemma smoothCompleteFan1_rays (F : SmoothCompleteFan 1) :
    F.rays = {ray1Pos, ray1Neg} := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hv
    rcases F.rays_primitive v hv (v 0) (fun j => by fin_cases j; exact dvd_refl _) with h1 | hm1
    · left; ext j; fin_cases j; exact h1
    · right; ext j; fin_cases j; exact hm1
  · rintro (rfl | rfl)
    · exact (ray1PosElem F).2
    · exact (ray1NegElem F).2

private lemma toricDeg1_apply_mk (F : SmoothCompleteFan 1) (D : F.rays → ℤ) :
    toricDeg1 F (toricClMk F D) = D (ray1PosElem F) + D (ray1NegElem F) := by
  change (∑ u : F.rays, D u) = D (ray1PosElem F) + D (ray1NegElem F)
  have hne : ray1PosElem F ≠ ray1NegElem F := fun h =>
    ray1Pos_ne_ray1Neg (congr_arg Subtype.val h)
  have huniv : (Finset.univ : Finset F.rays) = {ray1PosElem F, ray1NegElem F} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hu : u.1 ∈ ({ray1Pos, ray1Neg} : Finset (Fin 1 → ℤ)) :=
      smoothCompleteFan1_rays F ▸ u.2
    rcases Finset.mem_insert.mp hu with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext (Finset.mem_singleton.mp h)
  rw [huniv, Finset.sum_pair hne]

private lemma toricDeg1_bijective (F : SmoothCompleteFan 1) :
    Function.Bijective (toricDeg1 F) := by
  have hne : ray1PosElem F ≠ ray1NegElem F := fun h =>
    ray1Pos_ne_ray1Neg (congr_arg Subtype.val h)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨D, rfl⟩ := QuotientAddGroup.mk'_surjective (toricDivMap F).range x
    change toricDeg1 F (toricClMk F D) = 0 at hx
    rw [toricDeg1_apply_mk] at hx
    change toricClMk F D = 0
    rw [toricClMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    refine ⟨![D (ray1PosElem F)], ?_⟩
    ext u
    have hu : u = ray1PosElem F ∨ u = ray1NegElem F := by
      have hm : u.1 ∈ ({ray1Pos, ray1Neg} : Finset (Fin 1 → ℤ)) :=
        smoothCompleteFan1_rays F ▸ u.2
      rcases Finset.mem_insert.mp hm with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext (Finset.mem_singleton.mp h)
    rcases hu with rfl | rfl
    · change (∑ j : Fin 1, (![D (ray1PosElem F)] : Fin 1 → ℤ) j * ray1Pos j) = D (ray1PosElem F)
      simp [ray1Pos]
    · change (∑ j : Fin 1, (![D (ray1PosElem F)] : Fin 1 → ℤ) j * ray1Neg j) = D (ray1NegElem F)
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, ray1Neg]
      omega
  · intro k
    refine ⟨toricClMk F (fun u => if u = ray1PosElem F then k else 0), ?_⟩
    rw [toricDeg1_apply_mk]
    simp [hne.symm]

private lemma toricDeg1_boundary (F : SmoothCompleteFan 1) :
    toricDeg1 F (toricBoundaryClass F) = 2 := by
  rw [toricBoundaryClass, toricDeg1_apply_mk]
  rfl

private lemma toricDeg1_canonical (F : SmoothCompleteFan 1) :
    toricDeg1 F (toricCanonicalClass F) = -2 := by
  rw [toricCanonicalClass, toricDeg1_apply_mk]
  rfl

/-! ## Part 2: SNC Toric Divisors, Dual Graphs, and Cycle Holonomy -/

private lemma snc_card_ge_two {d : ℕ} (hd : 1 ≤ d) (D : SNCToricDivisor d) :
    2 ≤ Fintype.card D.I := by
  obtain ⟨i₀⟩ := D.nonempty_I
  obtain ⟨σ, hσ⟩ := (D.fan i₀).maxCones_nonempty
  have hσcard : 0 < σ.card := by
    have := (D.fan i₀).maxCones_card σ hσ
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hσcard
  let h : D.HalfFace := ⟨i₀, ⟨v, (D.fan i₀).maxCones_subset σ hσ hv⟩⟩
  have hne : (D.glue h).1 ≠ i₀ := D.glue_ne_comp h
  have hsub : ({(D.glue h).1, i₀} : Finset D.I) ⊆ Finset.univ := Finset.subset_univ _
  have hcard : ({(D.glue h).1, i₀} : Finset D.I).card = 2 := Finset.card_pair hne
  calc 2 = ({(D.glue h).1, i₀} : Finset D.I).card := hcard.symm
    _ ≤ Finset.univ.card := Finset.card_le_card hsub
    _ = Fintype.card D.I := Finset.card_univ

private lemma constOne_mem_locallyConst {d : ℕ} (D : SNCToricDivisor d) :
    (fun _ : D.I => (1 : ℂ)) ∈ LocallyConst D :=
  fun _ => rfl

private lemma locallyConst_finrank_ge_one {d : ℕ} (D : SNCToricDivisor d) :
    1 ≤ Module.finrank ℂ (LocallyConst D) := by
  obtain ⟨i₀⟩ := D.nonempty_I
  have hne : (⟨fun _ : D.I => (1 : ℂ), constOne_mem_locallyConst D⟩ : LocallyConst D) ≠ 0 := by
    intro h0
    have := congr_fun (congr_arg Subtype.val h0) i₀
    exact one_ne_zero this
  have : Nontrivial (LocallyConst D) := ⟨⟨_, 0, hne⟩⟩
  exact Module.finrank_pos

private lemma locallyConst_eq_of_reachable {d : ℕ} (D : SNCToricDivisor d)
    (f : LocallyConst D) {i j : D.I} (hreach : (dualGraph D).Reachable i j) :
    f.1 j = f.1 i := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih =>
    rcases hab with ⟨h, rfl, rfl⟩
    rw [ih, f.2 h]

private lemma locallyConst_finrank_eq_one_iff {d : ℕ} (D : SNCToricDivisor d) :
    Module.finrank ℂ (LocallyConst D) = 1 ↔ (dualGraph D).Connected := by
  obtain ⟨i₀⟩ := D.nonempty_I
  constructor
  · intro hfr
    have hreach_all : ∀ i j : D.I, (dualGraph D).Reachable i j := by
      suffices h0 : ∀ j : D.I, (dualGraph D).Reachable i₀ j by
        intro i j
        exact (h0 i).symm.trans (h0 j)
      intro j
      by_contra hnr
      let ind : D.I → ℂ := fun k => if (dualGraph D).Reachable i₀ k then 1 else 0
      have hind : ind ∈ LocallyConst D := by
        intro h
        dsimp only [ind]
        have hadj : (dualGraph D).Adj h.1 (D.glue h).1 := ⟨h, rfl, rfl⟩
        have hiff : (dualGraph D).Reachable i₀ (D.glue h).1 ↔ (dualGraph D).Reachable i₀ h.1 :=
          ⟨fun hr => hr.trans hadj.symm.reachable, fun hr => hr.trans hadj.reachable⟩
        simp [hiff]
      let v : Fin 2 → LocallyConst D := fun k =>
        if k = 0 then ⟨fun _ => 1, constOne_mem_locallyConst D⟩ else ⟨ind, hind⟩
      have hli : LinearIndependent ℂ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : g 0 • v 0 + g 1 • v 1 = 0 := by
          simpa [Fin.sum_univ_two] using hg
        have hj := congr_fun (congr_arg Subtype.val hsum) j
        have hi := congr_fun (congr_arg Subtype.val hsum) i₀
        have h0 : g 0 = 0 := by
          simpa [v, ind, hnr] using hj
        have h1 : g 1 = 0 := by
          have hr0 : (dualGraph D).Reachable i₀ i₀ := SimpleGraph.Reachable.refl i₀
          simpa [v, ind, hr0, h0] using hi
        intro k
        fin_cases k
        · exact h0
        · exact h1
      have hle : Fintype.card (Fin 2) ≤ Module.finrank ℂ (LocallyConst D) :=
        hli.fintype_card_le_finrank
      rw [Fintype.card_fin, hfr] at hle
      omega
    have : Nonempty D.I := D.nonempty_I
    exact ⟨hreach_all⟩
  · intro hconn
    let e : LocallyConst D ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => f.1 i₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun c => ⟨fun _ => c, fun _ => rfl⟩
        left_inv := fun f => by
          apply Subtype.ext
          funext j
          exact (locallyConst_eq_of_reachable D f (hconn i₀ j)).symm
        right_inv := fun _ => rfl }
    rw [e.finrank_eq, Module.finrank_self]

private lemma constOne_mem_rosenlichtSq {d : ℕ} (D : SNCToricDivisor d) :
    (fun _ : D.I => (1 : ℂ)) ∈ RosenlichtSqSpace D := by
  intro h
  have h1 := D.resSign_pm_one h
  have h2 := D.resSign_pm_one (D.glue h)
  have hsq : (-D.resSign h * D.resSign (D.glue h)) ^ 2 = 1 := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  rw [hsq]
  simp

private lemma halfFace1_val_pm_one (D : SNCToricDivisor 1) (h : D.HalfFace) :
    (h.2 : Fin 1 → ℤ) 0 = 1 ∨ (h.2 : Fin 1 → ℤ) 0 = -1 := by
  have hm : (h.2 : Fin 1 → ℤ) ∈ ({ray1Pos, ray1Neg} : Finset (Fin 1 → ℤ)) :=
    smoothCompleteFan1_rays (D.fan h.1) ▸ h.2.2
  rcases Finset.mem_insert.mp hm with heq | heq
  · left; exact congr_fun heq 0
  · right; exact congr_fun (Finset.mem_singleton.mp heq) 0

private lemma halfFace1_eq_pos_or_neg (D : SNCToricDivisor 1) (h : D.HalfFace) :
    h = ⟨h.1, ray1PosElem (D.fan h.1)⟩ ∨ h = ⟨h.1, ray1NegElem (D.fan h.1)⟩ := by
  rcases h with ⟨i, ⟨v, hv⟩⟩
  have hm : v ∈ ({ray1Pos, ray1Neg} : Finset (Fin 1 → ℤ)) :=
    smoothCompleteFan1_rays (D.fan i) ▸ hv
  rcases Finset.mem_insert.mp hm with rfl | hmem
  · left; rfl
  · have hEq : v = ray1Neg := Finset.mem_singleton.mp hmem
    subst hEq
    right; rfl

private lemma cycleFlip_fst (D : SNCToricDivisor 1) (h : D.HalfFace) :
    (cycleFlip D h).1 = h.1 := by
  unfold cycleFlip
  split_ifs <;> rfl

private lemma cycleFlip_val (D : SNCToricDivisor 1) (h : D.HalfFace) :
    ((cycleFlip D h).2 : Fin 1 → ℤ) 0 = -((h.2 : Fin 1 → ℤ) 0) := by
  unfold cycleFlip
  rcases halfFace1_val_pm_one D h with h1 | hm1
  · rw [if_pos h1, h1]; rfl
  · have hne : (h.2 : Fin 1 → ℤ) 0 ≠ 1 := by omega
    rw [if_neg hne, hm1]; rfl

private lemma cycleFlip_invol (D : SNCToricDivisor 1) (h : D.HalfFace) :
    cycleFlip D (cycleFlip D h) = h := by
  rcases halfFace1_eq_pos_or_neg D h with hpos | hneg
  · conv_rhs => rw [hpos]
    conv_lhs => rw [hpos]
    have h1 : (ray1PosElem (D.fan h.1) : Fin 1 → ℤ) 0 = 1 := rfl
    have h2 : (ray1NegElem (D.fan h.1) : Fin 1 → ℤ) 0 ≠ 1 := by norm_num [ray1NegElem, ray1Neg]
    simp [cycleFlip, h1, h2]
  · conv_rhs => rw [hneg]
    conv_lhs => rw [hneg]
    have h1 : (ray1PosElem (D.fan h.1) : Fin 1 → ℤ) 0 = 1 := rfl
    have h2 : (ray1NegElem (D.fan h.1) : Fin 1 → ℤ) 0 ≠ 1 := by norm_num [ray1NegElem, ray1Neg]
    simp [cycleFlip, h1, h2]

private lemma cycleFlip_ne (D : SNCToricDivisor 1) (h : D.HalfFace) :
    cycleFlip D h ≠ h := by
  intro heq
  have hval := cycleFlip_val D h
  rw [heq] at hval
  rcases halfFace1_val_pm_one D h with h1 | hm1 <;> omega

private lemma halfFace1_eq_or_flip (D : SNCToricDivisor 1) {h₁ h₂ : D.HalfFace}
    (hfst : h₁.1 = h₂.1) : h₁ = h₂ ∨ h₁ = cycleFlip D h₂ := by
  rcases h₁ with ⟨i₁, r₁⟩
  rcases h₂ with ⟨i₂, r₂⟩
  dsimp only at hfst
  subst hfst
  rcases halfFace1_eq_pos_or_neg D ⟨i₁, r₁⟩ with h1 | h1 <;>
    rcases halfFace1_eq_pos_or_neg D ⟨i₁, r₂⟩ with h2 | h2
  · left; exact h1.trans h2.symm
  · right
    rw [h1, h2]
    have hne : (ray1NegElem (D.fan i₁) : Fin 1 → ℤ) 0 ≠ 1 := by norm_num [ray1NegElem, ray1Neg]
    simp [cycleFlip, hne]
  · right
    rw [h1, h2]
    have hpos : (ray1PosElem (D.fan i₁) : Fin 1 → ℤ) 0 = 1 := rfl
    simp [cycleFlip, hpos]
  · left; exact h1.trans h2.symm

private def cycleStepPerm (D : SNCToricDivisor 1) : Equiv.Perm D.HalfFace where
  toFun := cycleStep D
  invFun h := D.glue (cycleFlip D h)
  left_inv h := by simp [cycleStep, cycleFlip_invol, D.glue_invol]
  right_inv h := by simp [cycleStep, cycleFlip_invol, D.glue_invol]

private lemma cycleFlip_step (D : SNCToricDivisor 1) (h : D.HalfFace) :
    cycleFlip D (cycleStepPerm D h) = (cycleStepPerm D)⁻¹ (cycleFlip D h) := by
  change cycleFlip D (cycleFlip D (D.glue h)) = D.glue (cycleFlip D (cycleFlip D h))
  rw [cycleFlip_invol, cycleFlip_invol]

private lemma cycleFlip_step_inv (D : SNCToricDivisor 1) (h : D.HalfFace) :
    cycleFlip D ((cycleStepPerm D)⁻¹ h) = cycleStepPerm D (cycleFlip D h) := by
  have := congr_arg (cycleStepPerm D) (cycleFlip_step D ((cycleStepPerm D)⁻¹ h))
  simpa using this.symm

private lemma cycleFlip_step_zpow (D : SNCToricDivisor 1) (n : ℤ) (h : D.HalfFace) :
    cycleFlip D (((cycleStepPerm D) ^ n) h) = ((cycleStepPerm D) ^ (-n)) (cycleFlip D h) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    calc cycleFlip D (((cycleStepPerm D) ^ ((k : ℤ) + 1)) h)
        = cycleFlip D (cycleStepPerm D (((cycleStepPerm D) ^ (k : ℤ)) h)) := by
            rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; rfl
      _ = (cycleStepPerm D)⁻¹ (cycleFlip D (((cycleStepPerm D) ^ (k : ℤ)) h)) :=
            cycleFlip_step D _
      _ = (cycleStepPerm D)⁻¹ (((cycleStepPerm D) ^ (-(k : ℤ))) (cycleFlip D h)) := by
            rw [ih]
      _ = ((cycleStepPerm D) ^ (-((k : ℤ) + 1))) (cycleFlip D h) := by
            have heq : -((k : ℤ) + 1) = -1 + -(k : ℤ) := by ring
            rw [heq, zpow_add, zpow_neg_one]; rfl
  | pred k ih =>
    calc cycleFlip D (((cycleStepPerm D) ^ (-(k : ℤ) - 1)) h)
        = cycleFlip D ((cycleStepPerm D)⁻¹ (((cycleStepPerm D) ^ (-(k : ℤ))) h)) := by
            have heq : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
            rw [heq, zpow_add, zpow_neg_one]; rfl
      _ = cycleStepPerm D (cycleFlip D (((cycleStepPerm D) ^ (-(k : ℤ))) h)) :=
            cycleFlip_step_inv D _
      _ = cycleStepPerm D (((cycleStepPerm D) ^ (-(-(k : ℤ)))) (cycleFlip D h)) := by
            rw [ih]
      _ = ((cycleStepPerm D) ^ (-(-(k : ℤ) - 1))) (cycleFlip D h) := by
            have heq : -(-(k : ℤ) - 1) = 1 + -(-(k : ℤ)) := by ring
            rw [heq, zpow_add, zpow_one]; rfl

private lemma cycle_rosenlicht_connected (D : SNCToricDivisor 1)
    (hconn : (dualGraph D).Connected) :
    Module.finrank ℂ (RosenlichtSpace1 D) = 1 ∧
      ∃ c : D.I → ℂ, c ∈ RosenlichtSpace1 D ∧ ∀ i : D.I, c i = 1 ∨ c i = -1 := by
  obtain ⟨i₀⟩ := D.nonempty_I
  let h₀ : D.HalfFace := ⟨i₀, ray1PosElem (D.fan i₀)⟩
  let S : Equiv.Perm D.HalfFace := cycleStepPerm D
  let posOrbit : Set D.HalfFace := { h | ∃ n : ℤ, (S ^ n) h₀ = h }
  have hS_mem : ∀ {h}, h ∈ posOrbit → S h ∈ posOrbit := by
    rintro h ⟨n, rfl⟩
    refine ⟨1 + n, ?_⟩
    rw [zpow_add, zpow_one]; rfl
  have hSinv_mem : ∀ {h}, h ∈ posOrbit → S⁻¹ h ∈ posOrbit := by
    rintro h ⟨n, rfl⟩
    refine ⟨-1 + n, ?_⟩
    rw [zpow_add, zpow_neg_one]; rfl
  have hflip_disj : ∀ h ∈ posOrbit, cycleFlip D h ∉ posOrbit := by
    rintro h ⟨a, rfl⟩ ⟨b, hb⟩
    let m : ℤ := b - a
    have hm : (S ^ m) ((S ^ a) h₀) = cycleFlip D ((S ^ a) h₀) := by
      have : (S ^ m * S ^ a) h₀ = (S ^ b) h₀ := by
        rw [← zpow_add]; simp [m]
      simpa [Equiv.Perm.mul_apply] using this.trans hb
    rcases Int.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
    · let h₁ : D.HalfFace := (S ^ q) ((S ^ a) h₀)
      have hfix : cycleFlip D h₁ = h₁ := by
        dsimp only [h₁]
        rw [cycleFlip_step_zpow, ← hm]
        change ((S ^ (-q) * S ^ m) ((S ^ a) h₀)) = (S ^ q) ((S ^ a) h₀)
        rw [← zpow_add, hq]
        congr 2; omega
      exact cycleFlip_ne D h₁ hfix
    · let h₁ : D.HalfFace := (S ^ q) ((S ^ a) h₀)
      have hfix : D.glue h₁ = h₁ := by
        have hgl : D.glue h₁ = cycleFlip D (S h₁) := by
          change D.glue h₁ = cycleFlip D (cycleFlip D (D.glue h₁))
          rw [cycleFlip_invol]
        rw [hgl]
        have hstep : S h₁ = (S ^ (q + 1)) ((S ^ a) h₀) := by
          dsimp only [h₁]
          rw [add_comm q 1, zpow_add, zpow_one]; rfl
        rw [hstep, cycleFlip_step_zpow, ← hm]
        change ((S ^ (-(q + 1)) * S ^ m) ((S ^ a) h₀)) = (S ^ q) ((S ^ a) h₀)
        rw [← zpow_add, hq]
        congr 2; omega
      exact D.glue_ne_comp h₁ (congr_arg Sigma.fst hfix)
  have hcover : ∀ h : D.HalfFace, h ∈ posOrbit ∨ cycleFlip D h ∈ posOrbit := by
    intro h
    obtain ⟨w⟩ := hconn h.1 h₀.1
    suffices hwalk : ∀ {a b : D.I} (_ : (dualGraph D).Walk a b),
        b = h₀.1 → ∀ u : D.HalfFace, u.1 = a → u ∈ posOrbit ∨ cycleFlip D u ∈ posOrbit from
      hwalk w rfl h rfl
    intro a b p
    induction p with
    | nil =>
      intro hb u hu
      rcases halfFace1_eq_or_flip D (hu.trans hb) with rfl | rfl
      · left; exact ⟨0, by simp⟩
      · right; rw [cycleFlip_invol]; exact ⟨0, by simp⟩
    | @cons x y z hxy _ ih =>
      intro hz u hu
      rcases hxy with ⟨e, hxe, hye⟩
      have he_or : D.glue e ∈ posOrbit ∨ cycleFlip D (D.glue e) ∈ posOrbit := ih hz (D.glue e) hye
      have he : e ∈ posOrbit ∨ cycleFlip D e ∈ posOrbit := by
        rcases he_or with hge | hfge
        · right
          have hSe : S (D.glue e) = cycleFlip D e := by
            change cycleFlip D (D.glue (D.glue e)) = cycleFlip D e
            rw [D.glue_invol]
          exact hSe ▸ hS_mem hge
        · left
          have hSinve : S⁻¹ (cycleFlip D (D.glue e)) = e := by
            change D.glue (cycleFlip D (cycleFlip D (D.glue e))) = e
            rw [cycleFlip_invol, D.glue_invol]
          exact hSinve ▸ hSinv_mem hfge
      have hue : u.1 = e.1 := hu.trans hxe.symm
      rcases halfFace1_eq_or_flip D hue with rfl | rfl
      · exact he
      · rcases he with he' | hfe'
        · right; rw [cycleFlip_invol]; exact he'
        · left; exact hfe'
  have hglue_iff : ∀ h : D.HalfFace, D.glue h ∈ posOrbit ↔ h ∉ posOrbit := by
    intro h
    constructor
    · intro hgh hh
      have hfl : cycleFlip D (S h) = D.glue h := by
        change cycleFlip D (cycleFlip D (D.glue h)) = D.glue h
        rw [cycleFlip_invol]
      exact hflip_disj (S h) (hS_mem hh) (hfl.symm ▸ hgh)
    · intro hnh
      have hfh : cycleFlip D h ∈ posOrbit := (hcover h).resolve_left hnh
      have heq : S⁻¹ (cycleFlip D h) = D.glue h := by
        change D.glue (cycleFlip D (cycleFlip D h)) = D.glue h
        rw [cycleFlip_invol]
      exact heq ▸ hSinv_mem hfh
  let c₀ : D.I → ℂ := fun i =>
    if (⟨i, ray1PosElem (D.fan i)⟩ : D.HalfFace) ∈ posOrbit then 1 else -1
  have hc₀_pm : ∀ i : D.I, c₀ i = 1 ∨ c₀ i = -1 := by
    intro i; dsimp only [c₀]; split_ifs <;> simp
  have hc₀_psi : ∀ h : D.HalfFace,
      ((h.2 : Fin 1 → ℤ) 0 : ℂ) * c₀ h.1 = if h ∈ posOrbit then 1 else -1 := by
    intro h
    rcases halfFace1_eq_pos_or_neg D h with hpos | hneg
    · conv_lhs => rw [hpos]
      conv_rhs => rw [hpos]
      dsimp only [c₀]
      have hval : (ray1PosElem (D.fan h.1) : Fin 1 → ℤ) 0 = 1 := rfl
      rw [hval]
      split_ifs <;> simp
    · conv_lhs => rw [hneg]
      conv_rhs => rw [hneg]
      dsimp only [c₀]
      have hval : (ray1NegElem (D.fan h.1) : Fin 1 → ℤ) 0 = -1 := rfl
      have hfl : cycleFlip D ⟨h.1, ray1PosElem (D.fan h.1)⟩ = ⟨h.1, ray1NegElem (D.fan h.1)⟩ := by
        have h1 : (ray1PosElem (D.fan h.1) : Fin 1 → ℤ) 0 = 1 := rfl
        simp [cycleFlip, h1]
      rw [hval]
      by_cases hp : (⟨h.1, ray1PosElem (D.fan h.1)⟩ : D.HalfFace) ∈ posOrbit
      · have hnp : (⟨h.1, ray1NegElem (D.fan h.1)⟩ : D.HalfFace) ∉ posOrbit :=
          hfl ▸ hflip_disj _ hp
        simp [hp, hnp]
      · have hnp : (⟨h.1, ray1NegElem (D.fan h.1)⟩ : D.HalfFace) ∈ posOrbit :=
          hfl ▸ (hcover ⟨h.1, ray1PosElem (D.fan h.1)⟩).resolve_left hp
        simp [hp, hnp]
  have hc₀_mem : c₀ ∈ RosenlichtSpace1 D := by
    intro h
    rw [hc₀_psi h, hc₀_psi (D.glue h)]
    by_cases hh : h ∈ posOrbit
    · have hng : D.glue h ∉ posOrbit := by rw [hglue_iff]; exact not_not.mpr hh
      simp [hh, hng]
    · have hg : D.glue h ∈ posOrbit := (hglue_iff h).mpr hh
      simp [hh, hg]
  have hspan : ∀ c : RosenlichtSpace1 D, c.1 = c.1 i₀ • c₀ := by
    intro c
    let ψ : D.HalfFace → ℂ := fun h => ((h.2 : Fin 1 → ℤ) 0 : ℂ) * c.1 h.1
    have hψ_flip : ∀ h, ψ (cycleFlip D h) = -ψ h := by
      intro h
      dsimp only [ψ]
      rw [cycleFlip_val, cycleFlip_fst]
      push_cast
      ring
    have hψ_glue : ∀ h, ψ (D.glue h) = -ψ h := by
      intro h
      have hc := c.2 h
      dsimp only [ψ]
      linear_combination hc
    have hψ_step : ∀ h, ψ (S h) = ψ h := by
      intro h
      change ψ (cycleFlip D (D.glue h)) = ψ h
      rw [hψ_flip, hψ_glue, neg_neg]
    have hψ_step_inv : ∀ h, ψ (S⁻¹ h) = ψ h := by
      intro h
      have := hψ_step (S⁻¹ h)
      simpa using this.symm
    have hψ_zpow : ∀ n : ℤ, ψ ((S ^ n) h₀) = ψ h₀ := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        calc ψ ((S ^ ((k : ℤ) + 1)) h₀)
            = ψ (S ((S ^ (k : ℤ)) h₀)) := by rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]; rfl
          _ = ψ ((S ^ (k : ℤ)) h₀) := hψ_step _
          _ = ψ h₀ := ih
      | pred k ih =>
        calc ψ ((S ^ (-(k : ℤ) - 1)) h₀)
            = ψ (S⁻¹ ((S ^ (-(k : ℤ))) h₀)) := by
                have heq : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by ring
                rw [heq, zpow_add, zpow_neg_one]; rfl
          _ = ψ ((S ^ (-(k : ℤ))) h₀) := hψ_step_inv _
          _ = ψ h₀ := ih
    have hψ_h₀ : ψ h₀ = c.1 i₀ := by
      dsimp only [ψ, h₀]
      have h1 : (ray1PosElem (D.fan i₀) : Fin 1 → ℤ) 0 = 1 := rfl
      rw [h1]; simp
    funext i
    let hi : D.HalfFace := ⟨i, ray1PosElem (D.fan i)⟩
    have hψ_hi : ψ hi = c.1 i := by
      dsimp only [ψ, hi]
      have h1 : (ray1PosElem (D.fan i) : Fin 1 → ℤ) 0 = 1 := rfl
      rw [h1]; simp
    rw [← hψ_hi]
    change ψ hi = c.1 i₀ * c₀ i
    dsimp only [c₀]
    by_cases hmem : hi ∈ posOrbit
    · rcases hmem with ⟨n, hn⟩
      rw [if_pos ⟨n, hn⟩, mul_one, ← hn, hψ_zpow n, hψ_h₀]
    · have hfmem : cycleFlip D hi ∈ posOrbit := (hcover hi).resolve_left hmem
      rcases hfmem with ⟨n, hn⟩
      rw [if_neg hmem]
      have hneg := hψ_flip hi
      rw [← hn, hψ_zpow n, hψ_h₀] at hneg
      linear_combination hneg
  have hc₀_i₀ : c₀ i₀ = 1 := by
    dsimp only [c₀]
    have hm : h₀ ∈ posOrbit := ⟨0, by simp⟩
    exact if_pos hm
  let e : RosenlichtSpace1 D ≃ₗ[ℂ] ℂ :=
    { toFun := fun c => c.1 i₀
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun a => a • ⟨c₀, hc₀_mem⟩
      left_inv := fun c => by
        apply Subtype.ext
        exact (hspan c).symm
      right_inv := fun a => by
        change a * c₀ i₀ = a
        rw [hc₀_i₀, mul_one] }
  exact ⟨by rw [e.finrank_eq, Module.finrank_self], ⟨c₀, hc₀_mem, hc₀_pm⟩⟩

/-! ## Part 3: Algebraic Vanishing `H^0(P^1, Omega^1_{P^1}) = 0` -/

private lemma toLaurentAlg_monomial (k : ℕ) (a : ℂ) :
    Polynomial.toLaurentAlg (Polynomial.monomial k a) =
      LaurentPolynomial.C a * LaurentPolynomial.T (k : ℤ) := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurentAlg_apply,
    Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow, mul_one]

private lemma coeff_toLaurent_neg (f : Polynomial ℂ) {n : ℤ} (hn : n < 0) :
    (Polynomial.toLaurentAlg f).coeff n = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial k a =>
    rw [toLaurentAlg_monomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    have hne : (k : ℤ) ≠ n := by omega
    simp [hne]

private lemma coeff_toLaurent_nat (f : Polynomial ℂ) (k : ℕ) :
    (Polynomial.toLaurentAlg f).coeff (k : ℤ) = f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
  | monomial m a =>
    rw [toLaurentAlg_monomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Polynomial.coeff_monomial]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hmkz : (m : ℤ) ≠ (k : ℤ) := by omega
      simp [hmk, hmkz]

private lemma coeff_T_mul_polyInvLaurent_nonneg (g : Polynomial ℂ) {n : ℤ} (hn : -1 ≤ n) :
    (LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent g).coeff n = 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent (p + q) =
        LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent p +
          LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent q := by
      unfold polyInvLaurent; rw [map_add, mul_add]
    rw [hadd, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial k a =>
    have heq : LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent (Polynomial.monomial k a) =
        LaurentPolynomial.C a * LaurentPolynomial.T (-2 - (k : ℤ)) := by
      unfold polyInvLaurent
      rw [Polynomial.aeval_monomial]
      have hpow : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℂ) ^ k =
          LaurentPolynomial.T (-(k : ℤ)) := by
        rw [LaurentPolynomial.T_pow]
        congr 1; ring
      rw [hpow]
      change LaurentPolynomial.T (-2 : ℤ) * (LaurentPolynomial.C a * LaurentPolynomial.T (-(k : ℤ))) = _
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T (-2 : ℤ)) (LaurentPolynomial.C a),
        mul_assoc, ← LaurentPolynomial.T_add]
      congr 2
    rw [heq, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    have hne : -2 - (k : ℤ) ≠ n := by omega
    simp [hne]

private lemma coeff_T_mul_polyInvLaurent_neg (g : Polynomial ℂ) (k : ℕ) :
    (LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent g).coeff (-2 - (k : ℤ)) = g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent (p + q) =
        LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent p +
          LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent q := by
      unfold polyInvLaurent; rw [map_add, mul_add]
    rw [hadd, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]
  | monomial m a =>
    have heq : LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent (Polynomial.monomial m a) =
        LaurentPolynomial.C a * LaurentPolynomial.T (-2 - (m : ℤ)) := by
      unfold polyInvLaurent
      rw [Polynomial.aeval_monomial]
      have hpow : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℂ) ^ m =
          LaurentPolynomial.T (-(m : ℤ)) := by
        rw [LaurentPolynomial.T_pow]
        congr 1; ring
      rw [hpow]
      change LaurentPolynomial.T (-2 : ℤ) * (LaurentPolynomial.C a * LaurentPolynomial.T (-(m : ℤ))) = _
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T (-2 : ℤ)) (LaurentPolynomial.C a),
        mul_assoc, ← LaurentPolynomial.T_add]
      congr 2
    rw [heq, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Polynomial.coeff_monomial]
    by_cases hmk : m = k
    · subst hmk; simp
    · have hne : -2 - (m : ℤ) ≠ -2 - (k : ℤ) := by omega
      simp [hmk, hne]

private lemma p1_holomorphic_one_form_vanishing (f g : Polynomial ℂ)
    (h : Polynomial.toLaurentAlg f = -(LaurentPolynomial.T (-2 : ℤ) * polyInvLaurent g)) :
    f = 0 ∧ g = 0 := by
  constructor
  · ext k
    have hc := congr_arg (fun p : LaurentPolynomial ℂ => p.coeff (k : ℤ)) h
    rw [coeff_toLaurent_nat, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      coeff_T_mul_polyInvLaurent_nonneg g (by omega : (-1 : ℤ) ≤ (k : ℤ)), neg_zero] at hc
    simpa using hc
  · ext k
    have hc := congr_arg (fun p : LaurentPolynomial ℂ => p.coeff (-2 - (k : ℤ))) h
    rw [coeff_toLaurent_neg f (by omega : -2 - (k : ℤ) < 0), AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply, coeff_T_mul_polyInvLaurent_neg g k] at hc
    simpa using (neg_eq_zero.mp hc.symm)

/-! ## Part 4: Main Theorem for Smooth Complex Projective Surfaces (`n = 2`) -/

private lemma surface_log_cy (X : AmpleToricSurfaceData) :
    (dualGraph X.div).Connected ∧
      2 ≤ Fintype.card X.div.I ∧
      (∀ i : X.div.I, X.res i (X.K + X.DClass) = 0) ∧
      X.inter (X.K + X.DClass) X.DClass = 0 ∧
      Module.finrank ℂ (X.H 1 0) = 0 ∧
      Module.finrank ℂ (X.H 1 X.K) = 0 ∧
      X.K + X.DClass = 0 ∧
      Module.finrank ℂ (X.H 0 X.K) = 0 ∧
      -X.K = X.DClass := by
  have hres : ∀ i : X.div.I, X.res i (X.K + X.DClass) = 0 := by
    intro i
    have hsplit : X.DClass = X.comp i + ∑ j ∈ Finset.univ.erase i, X.comp j :=
      (Finset.add_sum_erase Finset.univ X.comp (Finset.mem_univ i)).symm
    rw [hsplit, ← add_assoc, map_add, X.adjunction i, X.boundary_res i,
      toricCanonical_add_boundary_class]
  have hinter : X.inter (X.K + X.DClass) X.DClass = 0 := by
    change X.inter (X.K + X.DClass) (∑ i : X.div.I, X.comp i) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [X.inter_eq_deg i, hres i, map_zero]
  have hh1_negD : Module.finrank ℂ (X.H 1 (-X.DClass)) = 0 := by
    rw [X.serre_h1 (-X.DClass), sub_neg_eq_add]
    exact X.kodaira_D
  have hloc_le : Module.finrank ℂ (LocallyConst X.div) ≤ 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker X.resO_conn
    have hrng0 : Module.finrank ℂ (LinearMap.range X.resO_conn) = 0 := by
      have hle := Submodule.finrank_le (LinearMap.range X.resO_conn)
      change Module.finrank ℂ (LinearMap.range X.resO_conn) ≤
        Module.finrank ℂ (X.H 1 (-X.DClass)) at hle
      omega
    have hker : Module.finrank ℂ (LinearMap.ker X.resO_conn) =
        Module.finrank ℂ (LocallyConst X.div) := by omega
    rw [X.resO_exact] at hker
    have hrng_le : Module.finrank ℂ (LinearMap.range X.resO_map) ≤
        Module.finrank ℂ (X.space.H 0 0) :=
      LinearMap.finrank_range_le X.resO_map
    have h0 : Module.finrank ℂ (X.space.H 0 0) = 1 := X.h0_trivial
    omega
  have hloc_eq : Module.finrank ℂ (LocallyConst X.div) = 1 :=
    le_antisymm hloc_le (locallyConst_finrank_ge_one X.div)
  have hconn : (dualGraph X.div).Connected :=
    (locallyConst_finrank_eq_one_iff X.div).mp hloc_eq
  have hcard : 2 ≤ Fintype.card X.div.I := snc_card_ge_two le_rfl X.div
  have hq : Module.finrank ℂ (X.H 1 0) = 0 := by
    by_contra hne
    have hpos : 0 < Module.finrank ℂ (X.H 1 0) := Nat.pos_of_ne_zero hne
    obtain ⟨E, hEne, hEpos, hEdeg⟩ := X.albanese_hyperplane hconn hpos
    exact hEne (X.ample_eff_pos E hEpos (le_of_eq hEdeg))
  have hh1K : Module.finrank ℂ (X.H 1 X.K) = 0 := by
    have hs := X.serre_h1 0
    rw [sub_zero] at hs
    exact hs.symm.trans hq
  have hros : Module.finrank ℂ (RosenlichtSpace1 X.div) = 1 :=
    (cycle_rosenlicht_connected X.div hconn).1
  have hrng_adj : Module.finrank ℂ (LinearMap.range X.adj_res) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker X.adj_conn
    have hrng0 : Module.finrank ℂ (LinearMap.range X.adj_conn) = 0 := by
      have hle := Submodule.finrank_le (LinearMap.range X.adj_conn)
      have hh1K' : Module.finrank ℂ (X.space.H 1 X.K) = 0 := hh1K
      omega
    rw [X.adj_exact2] at hrk
    omega
  have hker_adj : Module.finrank ℂ (LinearMap.ker X.adj_res) = Module.finrank ℂ (X.H 0 X.K) := by
    rw [X.adj_exact1]
    exact LinearMap.finrank_range_of_inj X.adj_in_inj
  have hh0_KD : Module.finrank ℂ (X.H 0 (X.K + X.DClass)) = 1 + Module.finrank ℂ (X.H 0 X.K) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker X.adj_res
    rw [hrng_adj, hker_adj] at hrk
    exact hrk.symm
  have hKD : X.K + X.DClass = 0 := by
    have hposKD : 0 < Module.finrank ℂ (X.space.H 0 (X.K + X.DClass)) := by
      change 0 < Module.finrank ℂ (X.H 0 (X.K + X.DClass))
      omega
    exact X.ample_eff_pos (X.K + X.DClass) hposKD (le_of_eq hinter)
  have hpg : Module.finrank ℂ (X.H 0 X.K) = 0 := by
    have h1 : Module.finrank ℂ (X.H 0 (X.K + X.DClass)) = 1 := by
      rw [hKD]; exact X.h0_trivial
    omega
  have hnegK : -X.K = X.DClass := (add_eq_zero_iff_neg_eq.mp hKD)
  exact ⟨hconn, hcard, hres, hinter, hq, hh1K, hKD, hpg, hnegK⟩

/-! ## Part 5: Hodge Index Reverse Cauchy-Schwarz and Higher Dimensions (`n >= 3`) -/

private lemma hodge_index_iff_reverse_cauchy_schwarz
    (V : Type) [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hQ : ∀ a b, Q a b = Q b a) (h : V) (hpos : 0 < Q h h) :
    (∀ x : V, Q x h = 0 → Q x x ≤ 0 ∧ (Q x x = 0 → x = 0)) ↔
      (∀ x : V, Q x x * Q h h ≤ (Q x h) ^ 2 ∧
        (Q x x * Q h h = (Q x h) ^ 2 → ∃ c : ℝ, x = c • h)) := by
  have hne : Q h h ≠ 0 := ne_of_gt hpos
  constructor
  · intro hHI x
    let c : ℝ := Q x h / Q h h
    let y : V := x - c • h
    have hyh : Q y h = 0 := by
      dsimp only [y, c]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ hne, sub_self]
    have hyy : Q y y = (Q x x * Q h h - (Q x h) ^ 2) / Q h h := by
      dsimp only [y, c]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hQ h x]
      field_simp [hne]
      ring
    obtain ⟨hle, heq⟩ := hHI y hyh
    constructor
    · rw [hyy] at hle
      have hnum : Q x x * Q h h - (Q x h) ^ 2 ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hpos)
        rwa [div_mul_cancel₀ _ hne] at this
      linarith
    · intro hcs
      have hyy0 : Q y y = 0 := by
        rw [hyy, hcs, sub_self, zero_div]
      have hy0 : y = 0 := heq hyy0
      exact ⟨c, sub_eq_zero.mp hy0⟩
  · intro hCS x hxh
    obtain ⟨hle, heq⟩ := hCS x
    rw [hxh] at hle heq
    norm_num at hle heq
    constructor
    · by_contra hgt
      push Not at hgt
      have : 0 < Q x x * Q h h := mul_pos hgt hpos
      linarith
    · intro hxx
      obtain ⟨c, rfl⟩ := heq (Or.inl hxx)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at hxh
      have hc : c = 0 := (mul_eq_zero.mp hxh).resolve_right hne
      rw [hc, zero_smul]

private lemma higherDim_log_cy {n : ℕ} (X : AmpleToricHigherDimData n) :
    (∀ i : X.div.I, X.res i (X.K + X.DClass) = 0) ∧
      X.num (X.K + X.DClass) = 0 ∧
      X.num (-X.K) ∈ X.ampleCone ∧
      (∀ q : ℕ, 0 < q → X.h q 0 = 0) ∧
      X.eulerChar 0 = 1 ∧
      X.h 0 (X.K + X.DClass) = 1 ∧
      X.K + X.DClass = 0 := by
  have hres : ∀ i : X.div.I, X.res i (X.K + X.DClass) = 0 := by
    intro i
    have hsplit : X.DClass = X.comp i + ∑ j ∈ Finset.univ.erase i, X.comp j :=
      (Finset.add_sum_erase Finset.univ X.comp (Finset.mem_univ i)).symm
    rw [hsplit, ← add_assoc, map_add, X.adjunction i, X.boundary_res i,
      toricCanonical_add_boundary_class]
  have hQ_zero : ∀ B : X.Pic, X.Q (X.num (X.K + X.DClass)) (X.num B) = 0 := by
    intro B
    rw [X.Q_eq_sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hres i, map_zero, AddMonoidHom.zero_apply]
  have hQD : X.Q (X.num (X.K + X.DClass)) (X.num X.DClass) = 0 := hQ_zero X.DClass
  have hQQ : X.Q (X.num (X.K + X.DClass)) (X.num (X.K + X.DClass)) = 0 := hQ_zero (X.K + X.DClass)
  have hnum_zero : X.num (X.K + X.DClass) = 0 := (X.hodge_index _ hQD).2 hQQ
  have hnegK_eq : X.num (-X.K) = X.num X.DClass := by
    rw [map_neg]
    have hadd : X.num X.K + X.num X.DClass = 0 := by rwa [← map_add]
    exact add_eq_zero_iff_neg_eq.mp hadd
  have hnegK_ample : X.num (-X.K) ∈ X.ampleCone := by
    rw [hnegK_eq]
    exact X.D_ample
  have hq0 : ∀ q : ℕ, 0 < q → X.h q 0 = 0 := by
    intro q hq
    have := X.kodaira (-X.K) hnegK_ample q hq
    rwa [add_neg_cancel] at this
  have hchi0 : X.eulerChar 0 = 1 := by
    unfold AmpleToricHigherDimData.eulerChar
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (k + 1) * (X.h (k + 1) 0 : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hq0 (k + 1) (Nat.succ_pos k)]
      simp
    rw [hrest, zero_add, pow_zero, one_mul, X.h0_trivial]
    rfl
  have hchiKD : X.eulerChar (X.K + X.DClass) = 1 := by
    have hnum_eq : X.num (X.K + X.DClass) = X.num 0 := by rw [hnum_zero, map_zero]
    exact (X.hrr_num (X.K + X.DClass) 0 hnum_eq).trans hchi0
  have hh0KD : X.h 0 (X.K + X.DClass) = 1 := by
    have hchi_eq : X.eulerChar (X.K + X.DClass) = (X.h 0 (X.K + X.DClass) : ℤ) := by
      unfold AmpleToricHigherDimData.eulerChar
      rw [Finset.sum_range_succ']
      have hrest : ∑ k ∈ Finset.range n,
          (-1 : ℤ) ^ (k + 1) * (X.h (k + 1) (X.K + X.DClass) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [X.kodaira X.DClass X.D_ample (k + 1) (Nat.succ_pos k)]
        simp
      rw [hrest, zero_add, pow_zero, one_mul]
    have h1 : (X.h 0 (X.K + X.DClass) : ℤ) = 1 := hchi_eq.symm.trans hchiKD
    exact_mod_cast h1
  have hKD : X.K + X.DClass = 0 :=
    X.ample_eff_pos (X.K + X.DClass) (by omega) (le_of_eq hQD)
  exact ⟨hres, hnum_zero, hnegK_ample, hq0, hchi0, hh0KD, hKD⟩

/-! ## Part 6: Five Lemma and Dual Complex Rational Homology Sphere -/

private lemma five_lemma_injective
    (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Type)
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ A₃) (f₃ : A₃ →+ A₄)
    (g₁ : B₁ →+ B₂) (g₂ : B₂ →+ B₃) (g₃ : B₃ →+ B₄)
    (α₁ : A₁ →+ B₁) (α₂ : A₂ →+ B₂) (α₃ : A₃ →+ B₃) (α₄ : A₄ →+ B₄)
    (hc₁ : ∀ a₁, α₂ (f₁ a₁) = g₁ (α₁ a₁))
    (hc₂ : ∀ a₂, α₃ (f₂ a₂) = g₂ (α₂ a₂))
    (hc₃ : ∀ a₃, α₄ (f₃ a₃) = g₃ (α₃ a₃))
    (hex₁ : ∀ a₁, f₂ (f₁ a₁) = 0)
    (hex₂ : ∀ a₃, f₃ a₃ = 0 → ∃ a₂, f₂ a₂ = a₃)
    (hex₃ : ∀ b₂, g₂ b₂ = 0 → ∃ b₁, g₁ b₁ = b₂)
    (hsurj₁ : Function.Surjective α₁)
    (hinj₂ : Function.Injective α₂)
    (hinj₄ : Function.Injective α₄) :
    Function.Injective α₃ := by
  rw [injective_iff_map_eq_zero]
  intro a₃ ha₃
  have hf₃ : f₃ a₃ = 0 := by
    apply hinj₄
    rw [hc₃, ha₃, map_zero, map_zero]
  obtain ⟨a₂, rfl⟩ := hex₂ a₃ hf₃
  have hg₂ : g₂ (α₂ a₂) = 0 := by
    rw [← hc₂, ha₃]
  obtain ⟨b₁, hb₁⟩ := hex₃ (α₂ a₂) hg₂
  obtain ⟨a₁, rfl⟩ := hsurj₁ b₁
  have ha₂ : f₁ a₁ = a₂ := by
    apply hinj₂
    rw [hc₁, hb₁]
  rw [← ha₂, hex₁]

private lemma dual_complex_sphere_cohomology {n : ℕ} (C : DualComplexCohomologyData n) :
    Module.finrank ℂ (C.HOD 0) = 1 ∧
      Module.finrank ℂ (C.HOD (n - 1)) = 1 ∧
      (∀ k : ℕ, 0 < k → k < n - 1 → Module.finrank ℂ (C.HOD k) = 0) := by
  have hn := C.hn
  have hh0 : Module.finrank ℂ (C.spaces.HOD 0) = 1 := by
    have hrk_conn := LinearMap.finrank_range_add_finrank_ker (C.conn 0)
    have hrng_conn0 : Module.finrank ℂ (LinearMap.range (C.conn 0)) = 0 := by
      have hle := Submodule.finrank_le (LinearMap.range (C.conn 0))
      have h1 : Module.finrank ℂ (C.spaces.HOXD (0 + 1)) = 0 := C.hq_OXD 1 (by omega)
      omega
    have hrk_res := LinearMap.finrank_range_add_finrank_ker (C.restr 0)
    have hker_res0 : Module.finrank ℂ (LinearMap.ker (C.restr 0)) = 0 := by
      rw [C.exact_OX 0]
      have hle := LinearMap.finrank_range_le (C.incl 0)
      have h0 := C.hq_OXD 0 (by omega)
      omega
    rw [C.exact_OD 0] at hrk_conn
    have hOX0 := C.h0_OX
    omega
  have hhn : Module.finrank ℂ (C.spaces.HOD (n - 1)) = 1 := by
    have hnsucc : n - 1 + 1 = n := by omega
    have hrk_conn := LinearMap.finrank_range_add_finrank_ker (C.conn (n - 1))
    have hker_conn0 : Module.finrank ℂ (LinearMap.ker (C.conn (n - 1))) = 0 := by
      rw [C.exact_OD (n - 1)]
      have hle := LinearMap.finrank_range_le (C.restr (n - 1))
      have hq := C.hq_OX (n - 1) (by omega)
      omega
    have hrk_incl := LinearMap.finrank_range_add_finrank_ker (C.incl (n - 1 + 1))
    have hrng_incl0 : Module.finrank ℂ (LinearMap.range (C.incl (n - 1 + 1))) = 0 := by
      have hle := Submodule.finrank_le (LinearMap.range (C.incl (n - 1 + 1)))
      have hq := C.hq_OX (n - 1 + 1) (by omega)
      omega
    rw [C.exact_OXD (n - 1)] at hrk_incl
    have hnD : Module.finrank ℂ (C.spaces.HOXD (n - 1 + 1)) = 1 := by
      rw [hnsucc]; exact C.hn_OXD
    omega
  have hmid : ∀ k : ℕ, 0 < k → k < n - 1 → Module.finrank ℂ (C.spaces.HOD k) = 0 := by
    intro k hk1 hk2
    have hrk_conn := LinearMap.finrank_range_add_finrank_ker (C.conn k)
    have hrng_conn0 : Module.finrank ℂ (LinearMap.range (C.conn k)) = 0 := by
      have hle := Submodule.finrank_le (LinearMap.range (C.conn k))
      have hD := C.hq_OXD (k + 1) (by omega)
      omega
    have hker_conn0 : Module.finrank ℂ (LinearMap.ker (C.conn k)) = 0 := by
      rw [C.exact_OD k]
      have hle := LinearMap.finrank_range_le (C.restr k)
      have hX := C.hq_OX k hk1
      omega
    omega
  exact ⟨hh0, hhn, hmid⟩

/-! ## Part 7: Concrete Geometric Verifications -/

private lemma cubicSurfPoly_homogeneous : cubicSurfPoly.IsHomogeneous 3 := by
  unfold cubicSurfPoly
  have hX : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ
  have h1 : (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 4) ℂ).IsHomogeneous 3 := by
    have h01 := (hX 0).mul (hX 1)
    simpa using h01.mul (hX 2)
  have hsq : ∀ i : Fin 4, ((MvPolynomial.X i : MvPolynomial (Fin 4) ℂ) ^ 2).IsHomogeneous 2 := by
    intro i; simpa using (hX i).pow 2
  have hsum : (MvPolynomial.X (0 : Fin 4) ^ 2 + MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin 4) ℂ).IsHomogeneous 2 :=
    (((hsq 0).add (hsq 1)).add (hsq 2)).add (hsq 3)
  have h2 : (MvPolynomial.X (3 : Fin 4) *
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2) :
      MvPolynomial (Fin 4) ℂ).IsHomogeneous 3 := by
    simpa using (hX 3).mul hsum
  exact h1.add h2

private lemma cubicSurfPoly_smooth (x : Fin 4 → ℂ)
    (hcrit : ∀ j : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv j cubicSurfPoly) = 0) :
    x = 0 := by
  have hp0 : x 1 * x 2 + 2 * x 0 * x 3 = 0 := by
    have h := hcrit 0
    simp only [cubicSurfPoly, sq, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      smul_eq_mul, MvPolynomial.eval_X, map_mul, map_zero, map_one] at h
    linear_combination h
  have hp1 : x 0 * x 2 + 2 * x 1 * x 3 = 0 := by
    have h := hcrit 1
    simp only [cubicSurfPoly, sq, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      smul_eq_mul, MvPolynomial.eval_X, map_mul, map_zero, map_one] at h
    linear_combination h
  have hp2 : x 0 * x 1 + 2 * x 2 * x 3 = 0 := by
    have h := hcrit 2
    simp only [cubicSurfPoly, sq, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      smul_eq_mul, MvPolynomial.eval_X, map_mul, map_zero, map_one] at h
    linear_combination h
  have hp3 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 3 * x 3 ^ 2 = 0 := by
    have h := hcrit 3
    simp only [cubicSurfPoly, sq, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      smul_eq_mul, MvPolynomial.eval_X, map_mul, map_zero, map_one] at h
    linear_combination h
  by_cases hx3 : x 3 = 0
  · rw [hx3] at hp0 hp1 hp2 hp3
    have h12 : x 1 * x 2 = 0 := by linear_combination hp0
    have h02 : x 0 * x 2 = 0 := by linear_combination hp1
    have h01 : x 0 * x 1 = 0 := by linear_combination hp2
    have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by linear_combination hp3
    have hx0 : x 0 = 0 := by
      by_contra hne
      have h1 : x 1 = 0 := (mul_eq_zero.mp h01).resolve_left hne
      have h2 : x 2 = 0 := (mul_eq_zero.mp h02).resolve_left hne
      rw [h1, h2] at hsum
      have : x 0 ^ 2 = 0 := by linear_combination hsum
      exact hne (eq_zero_of_pow_eq_zero this)
    have hx1 : x 1 = 0 := by
      by_contra hne
      have h2 : x 2 = 0 := (mul_eq_zero.mp h12).resolve_left hne
      rw [hx0, h2] at hsum
      have : x 1 ^ 2 = 0 := by linear_combination hsum
      exact hne (eq_zero_of_pow_eq_zero this)
    have hx2 : x 2 = 0 := by
      rw [hx0, hx1] at hsum
      have : x 2 ^ 2 = 0 := by linear_combination hsum
      exact eq_zero_of_pow_eq_zero this
    ext j
    fin_cases j
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
  · exfalso
    have h2x3 : 2 * x 3 ≠ 0 := mul_ne_zero (by norm_num) hx3
    have heq01 : x 0 ^ 2 = x 1 ^ 2 := by
      have hdiff : (2 * x 3) * (x 0 ^ 2 - x 1 ^ 2) = 0 := by
        linear_combination x 0 * hp0 - x 1 * hp1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2x3)
    have heq02 : x 0 ^ 2 = x 2 ^ 2 := by
      have hdiff : (2 * x 3) * (x 0 ^ 2 - x 2 ^ 2) = 0 := by
        linear_combination x 0 * hp0 - x 2 * hp2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2x3)
    have hx0sq : x 0 ^ 2 = -(x 3 ^ 2) := by
      have h3 : 3 * (x 0 ^ 2 + x 3 ^ 2) = 0 := by
        linear_combination hp3 + heq01 + heq02
      have : x 0 ^ 2 + x 3 ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left (by norm_num)
      linear_combination this
    have hx1sq : x 1 ^ 2 = -(x 3 ^ 2) := heq01.symm.trans hx0sq
    have hx2sq : x 2 ^ 2 = -(x 3 ^ 2) := heq02.symm.trans hx0sq
    have hprod : x 0 * x 1 * x 2 = -2 * x 0 ^ 2 * x 3 := by
      linear_combination x 0 * hp0
    have hsq : (x 0 * x 1 * x 2) ^ 2 = (-2 * x 0 ^ 2 * x 3) ^ 2 := congr_arg (· ^ 2) hprod
    have h5 : 5 * x 3 ^ 6 = 0 := by
      have hlhs : (x 0 * x 1 * x 2) ^ 2 = -(x 3 ^ 6) := by
        calc (x 0 * x 1 * x 2) ^ 2 = x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 := by ring
          _ = (-(x 3 ^ 2)) * (-(x 3 ^ 2)) * (-(x 3 ^ 2)) := by rw [hx0sq, hx1sq, hx2sq]
          _ = -(x 3 ^ 6) := by ring
      have hrhs : (-2 * x 0 ^ 2 * x 3) ^ 2 = 4 * x 3 ^ 6 := by
        rw [hx0sq]; ring
      rw [hlhs, hrhs] at hsq
      linear_combination -hsq
    have hx3_6 : x 3 ^ 6 = 0 := (mul_eq_zero.mp h5).resolve_left (by norm_num)
    exact hx3 (eq_zero_of_pow_eq_zero hx3_6)

private lemma cubicSurfaceData_checks :
    cubicSurfaceData.K + cubicSurfaceData.DClass = 0 ∧
      cubicSurfaceData.inter cubicSurfaceData.DClass cubicSurfaceData.DClass = 3 ∧
      Module.finrank ℂ (cubicSurfaceData.H 0 cubicSurfaceData.DClass) = 4 := by
  have hKD := (surface_log_cy cubicSurfaceData).2.2.2.2.2.2.1
  have hD : cubicSurfaceData.DClass = (![3, -1, -1, -1, -1, -1, -1] : Fin 7 → ℤ) := by
    change (∑ i : Fin 3,
      match i with
      | 0 => (![1, -1, -1, 0, 0, 0, 0] : Fin 7 → ℤ)
      | 1 => ![1, 0, 0, -1, -1, 0, 0]
      | 2 => ![1, 0, 0, 0, 0, -1, -1]) = ![3, -1, -1, -1, -1, -1, -1]
    ext j; fin_cases j <;> decide
  have hsq : cubicSurfaceData.inter cubicSurfaceData.DClass cubicSurfaceData.DClass = 3 := by
    change blowUpInter 6 cubicSurfaceData.DClass cubicSurfaceData.DClass = 3
    rw [hD]; decide
  have hh0 : Module.finrank ℂ (cubicSurfaceData.H 0 cubicSurfaceData.DClass) = 4 := by
    change Module.finrank ℂ (Fin (cubicHDim 0 cubicSurfaceData.DClass) → ℂ) = 4
    rw [Module.finrank_pi, Fintype.card_fin]
    change cubicH0Dim cubicSurfaceData.DClass = 4
    rw [hD]
    have hne : (![3, -1, -1, -1, -1, -1, -1] : Fin 7 → ℤ) ≠ 0 := by decide
    have hpos : blowUpInter 6 ![3, -1, -1, -1, -1, -1, -1] ![3, -1, -1, -1, -1, -1, -1] = 3 := by
      decide
    rw [cubicH0Dim, if_neg hne, if_pos]
    · show (blowUpInter 6 ![3, -1, -1, -1, -1, -1, -1] ![3, -1, -1, -1, -1, -1, -1]).toNat + 1 = 4
      rw [hpos]; decide
    · show 0 < blowUpInter 6 ![3, -1, -1, -1, -1, -1, -1] ![3, -1, -1, -1, -1, -1, -1]
      rw [hpos]; omega
  exact ⟨hKD, hsq, hh0⟩

private lemma delPezzo2Data_checks :
    delPezzo2Data.K + delPezzo2Data.DClass = 0 ∧
      delPezzo2Data.inter delPezzo2Data.DClass delPezzo2Data.DClass = 2 ∧
      Module.finrank ℂ (delPezzo2Data.H 0 delPezzo2Data.DClass) = 3 := by
  have hKD := (surface_log_cy delPezzo2Data).2.2.2.2.2.2.1
  have hD : delPezzo2Data.DClass = (![3, -1, -1, -1, -1, -1, -1, -1] : Fin 8 → ℤ) := by
    change (∑ i : Fin 2,
      match i with
      | 0 => (![0, 1, 0, 0, 0, 0, 0, 0] : Fin 8 → ℤ)
      | 1 => ![3, -2, -1, -1, -1, -1, -1, -1]) = ![3, -1, -1, -1, -1, -1, -1, -1]
    ext j; fin_cases j <;> decide
  have hsq : delPezzo2Data.inter delPezzo2Data.DClass delPezzo2Data.DClass = 2 := by
    change blowUpInter 7 delPezzo2Data.DClass delPezzo2Data.DClass = 2
    rw [hD]; decide
  have hh0 : Module.finrank ℂ (delPezzo2Data.H 0 delPezzo2Data.DClass) = 3 := by
    change Module.finrank ℂ (Fin (delPezzo2HDim 0 delPezzo2Data.DClass) → ℂ) = 3
    rw [Module.finrank_pi, Fintype.card_fin]
    change delPezzo2H0Dim delPezzo2Data.DClass = 3
    rw [hD]
    have hne : (![3, -1, -1, -1, -1, -1, -1, -1] : Fin 8 → ℤ) ≠ 0 := by decide
    have hpos : blowUpInter 7 ![3, -1, -1, -1, -1, -1, -1, -1]
        ![3, -1, -1, -1, -1, -1, -1, -1] = 2 := by
      decide
    rw [delPezzo2H0Dim, if_neg hne, if_pos]
    · show (blowUpInter 7 ![3, -1, -1, -1, -1, -1, -1, -1]
        ![3, -1, -1, -1, -1, -1, -1, -1]).toNat + 1 = 3
      rw [hpos]; decide
    · show 0 < blowUpInter 7 ![3, -1, -1, -1, -1, -1, -1, -1]
        ![3, -1, -1, -1, -1, -1, -1, -1]
      rw [hpos]; omega
  exact ⟨hKD, hsq, hh0⟩

end OMA.P_mo_438769

theorem OMA.solution : type_of% @OMA.S_mo_438769.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Smooth complete toric fans and ray class groups
    refine ⟨fun F => ⟨OMA.P_mo_438769.toricDivMap_injective F,
        OMA.P_mo_438769.toricCanonical_add_boundary_div F,
        OMA.P_mo_438769.toricCanonical_add_boundary_class F,
        OMA.P_mo_438769.toricDivMap_add_can_bdry_zero F⟩,
      fun F => ⟨OMA.P_mo_438769.smoothCompleteFan1_rays F,
        OMA.P_mo_438769.toricDeg1_bijective F,
        OMA.P_mo_438769.toricDeg1_boundary F,
        OMA.P_mo_438769.toricDeg1_canonical F⟩⟩
  · -- Part 2: SNC toric boundary divisors and d = 1 cycle holonomy
    refine ⟨fun hd D => ⟨OMA.P_mo_438769.snc_card_ge_two hd D,
        OMA.P_mo_438769.locallyConst_finrank_ge_one D,
        OMA.P_mo_438769.locallyConst_finrank_eq_one_iff D,
        OMA.P_mo_438769.constOne_mem_rosenlichtSq D⟩,
      fun D hconn => OMA.P_mo_438769.cycle_rosenlicht_connected D hconn⟩
  · -- Part 3: Algebraic vanishing H^0(P^1, Omega^1_{P^1}) = 0
    exact OMA.P_mo_438769.p1_holomorphic_one_form_vanishing
  · -- Part 4: Main Theorem for smooth complex projective surfaces (n = 2)
    exact OMA.P_mo_438769.surface_log_cy
  · -- Part 5: Hodge Index reverse Cauchy-Schwarz and Higher Dimensions (n >= 3)
    exact ⟨OMA.P_mo_438769.hodge_index_iff_reverse_cauchy_schwarz,
      fun X => OMA.P_mo_438769.higherDim_log_cy X⟩
  · -- Part 6: Lefschetz Picard injectivity (Five Lemma) and dual complex cohomology
    exact ⟨OMA.P_mo_438769.five_lemma_injective,
      fun C => OMA.P_mo_438769.dual_complex_sphere_cohomology C⟩
  · -- Part 7: Concrete geometric verifications
    refine ⟨⟨OMA.P_mo_438769.toricCanonical_add_boundary_class OMA.S_mo_438769.p1Fan,
        OMA.P_mo_438769.toricCanonical_add_boundary_class OMA.S_mo_438769.p2Fan,
        fun a => OMA.P_mo_438769.toricCanonical_add_boundary_class (OMA.S_mo_438769.hirzebruchFan a),
        OMA.P_mo_438769.toricCanonical_add_boundary_class OMA.S_mo_438769.p3Fan⟩,
      ⟨OMA.P_mo_438769.cubicSurfPoly_homogeneous,
        OMA.P_mo_438769.cubicSurfPoly_smooth,
        fun x hx3 => by simp [OMA.S_mo_438769.cubicSurfPoly, hx3]⟩,
      OMA.P_mo_438769.cubicSurfaceData_checks,
      OMA.P_mo_438769.delPezzo2Data_checks,
      fun Ksq r h1 h2 => by omega,
      ⟨(OMA.P_mo_438769.higherDim_log_cy OMA.S_mo_438769.p3Data).2.2.2.2.2.2,
        (OMA.P_mo_438769.higherDim_log_cy OMA.S_mo_438769.p3Data).2.2.2.2.1⟩⟩
