import OMAStatements.S_mo_82594

/-!
Complete proof of MathOverflow 82594 (negative even coefficients of virtual Poincare polynomials,
with odd coefficients vanishing), following the algebraic-geometric classification blueprint of
@Cameron-Lyons (note #2675304).
-/

namespace Mo82594Proof

open OMA.S_mo_82594
open Polynomial

/-! ### Basic polynomial coefficient and degree utilities -/

private lemma natDegree_eq_of_coeff_top {p : Polynomial ℤ} {n : ℕ}
    (htop : p.coeff n ≠ 0) (hvan : ∀ j : ℕ, n < j → p.coeff j = 0) :
    p.natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hvan
  · exact htop

private lemma ne_zero_of_coeff_ne_zero {p : Polynomial ℤ} {n : ℕ} (h : p.coeff n ≠ 0) :
    p ≠ 0 := by
  intro hp
  rw [hp, Polynomial.coeff_zero] at h
  exact h rfl

private lemma even_coeff_of_admissible {p : Polynomial ℤ} (hp : AdmissibleProjVPP p)
    {k : ℕ} (hk : Odd k) : 2 ∣ p.coeff k := by
  rcases hp with rfl | ⟨_, _, _, hodd⟩
  · simp
  · exact hodd k hk

private lemma even_natDegree_of_admissible {p : Polynomial ℤ} (hp : AdmissibleProjVPP p) :
    Even p.natDegree := by
  rcases hp with rfl | ⟨heven, _, _, _⟩
  · simp
  · exact heven

private lemma coeff_eq_zero_above_even_lt {p : Polynomial ℤ} {d : ℕ}
    (hp : AdmissibleProjVPP p) (hlt : p = 0 ∨ p.natDegree < 2 * d)
    {j : ℕ} (hj : 2 * d - 1 ≤ j) (hd : 1 ≤ d) :
    p.coeff j = 0 := by
  rcases hlt with rfl | hdeg
  · simp
  · have heven : Even p.natDegree := even_natDegree_of_admissible hp
    rcases heven with ⟨m, hm⟩
    have hm_lt : m < d := by omega
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega

/-! ### Part 1A: ResolutionProjVPP -> AdmissibleProjVPP -/

private lemma resolution_imp_admissible {p : Polynomial ℤ} (hp : ResolutionProjVPP p) :
    AdmissibleProjVPP p := by
  induction hp with
  | zero => exact Or.inl rfl
  | @resolve d s e z hs he hz hde hdz ihe ihz =>
    rcases hs with ⟨hsne, hsdeg, hsnonneg, hspos, _, hsodd, _⟩
    by_cases hd0 : d = 0
    · subst hd0
      have he0 : e = 0 := by
        rcases hde with rfl | hlt
        · rfl
        · omega
      have hz0 : z = 0 := by
        rcases hdz with rfl | hlt
        · rfl
        · omega
      subst he0; subst hz0
      have hslead : 0 < s.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hsdeg]
        exact hspos 0 le_rfl
      refine Or.inr ⟨?_, ?_, ?_, ?_⟩
      · simp [hsdeg]
      · simpa using hslead
      · intro h2; simp [hsdeg] at h2
      · intro k hk; simpa using hsodd k hk
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
      have hcoeff_ge : ∀ j : ℕ, 2 * d - 1 ≤ j → (s - e + z).coeff j = s.coeff j := by
        intro j hj
        have hej : e.coeff j = 0 := coeff_eq_zero_above_even_lt ihe hde hj hd1
        have hzj : z.coeff j = 0 := coeff_eq_zero_above_even_lt ihz hdz hj hd1
        simp [hej, hzj]
      have htop_pos : 0 < (s - e + z).coeff (2 * d) := by
        rw [hcoeff_ge (2 * d) (by omega)]
        exact hspos d le_rfl
      have hdeg : (s - e + z).natDegree = 2 * d := by
        apply natDegree_eq_of_coeff_top (ne_of_gt htop_pos)
        intro j hj
        rw [hcoeff_ge j (by omega)]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        omega
      refine Or.inr ⟨⟨d, by omega⟩, ?_, ?_, ?_⟩
      · rw [Polynomial.leadingCoeff, hdeg]
        exact htop_pos
      · intro _
        rw [hdeg, hcoeff_ge (2 * d - 1) le_rfl]
        exact hsnonneg (2 * d - 1)
      · intro k hk
        have hs_k : 2 ∣ s.coeff k := hsodd k hk
        have he_k : 2 ∣ e.coeff k := even_coeff_of_admissible ihe hk
        have hz_k : 2 ∣ z.coeff k := even_coeff_of_admissible ihz hk
        rw [Polynomial.coeff_add, Polynomial.coeff_sub]
        exact dvd_add (dvd_sub hs_k he_k) hz_k

/-! ### Explicit expansions for curves, ruled surfaces, projective spaces, and cones -/

private lemma curvePoly_coeff (g : ℕ) (j : ℕ) :
    (curvePoly g).coeff j =
      if j = 0 then 1 else if j = 1 then 2 * (g : ℤ) else if j = 2 then 1 else 0 := by
  unfold curvePoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private lemma curvePoly_natDegree (g : ℕ) : (curvePoly g).natDegree = 2 := by
  apply natDegree_eq_of_coeff_top
  · simp [curvePoly_coeff]
  · intro j hj
    rw [curvePoly_coeff]
    split_ifs <;> omega

private lemma ruledSurfacePinchPoly_coeff (h m k : ℕ) (j : ℕ) :
    (ruledSurfacePinchPoly h m k).coeff j =
      if j = 0 then 1 + (k : ℤ)
      else if j = 1 then -(6 * (h : ℤ) + 2 * (m : ℤ))
      else if j = 2 then 2 - (k : ℤ)
      else if j = 3 then 2 * (h : ℤ)
      else if j = 4 then 1
      else 0 := by
  have hexp : ruledSurfacePinchPoly h m k =
      Polynomial.C (1 + (k : ℤ)) +
      Polynomial.C (-(6 * (h : ℤ) + 2 * (m : ℤ))) * Polynomial.X +
      Polynomial.C (2 - (k : ℤ)) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (h : ℤ)) * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 := by
    unfold ruledSurfacePinchPoly bisectionFibersPoly curvePoly
    push_cast
    simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_zero, map_one]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private lemma ruledSurfacePinchPoly_natDegree (h m k : ℕ) :
    (ruledSurfacePinchPoly h m k).natDegree = 4 := by
  apply natDegree_eq_of_coeff_top
  · simp [ruledSurfacePinchPoly_coeff]
  · intro j hj
    rw [ruledSurfacePinchPoly_coeff]
    split_ifs <;> omega

/-- Projective space Poincare polynomial `P(P^d) = sum_{i=0}^d t^{2i}` built by iterated cones. -/
private noncomputable def iterCone : ℕ → Polynomial ℤ → Polynomial ℤ
  | 0, p => p
  | r + 1, p => 1 + Polynomial.X ^ 2 * iterCone r p

private noncomputable def projSpacePoly (d : ℕ) : Polynomial ℤ :=
  iterCone d 1

private lemma iterCone_constructed {r : ℕ} {p : Polynomial ℤ} (hp : ConstructedProjVPP p) :
    ConstructedProjVPP (iterCone r p) := by
  induction r with
  | zero => exact hp
  | succ r ih => exact ConstructedProjVPP.cone ih

private lemma projSpacePoly_constructed (d : ℕ) :
    ConstructedProjVPP (projSpacePoly d) :=
  iterCone_constructed ConstructedProjVPP.point

private lemma coeff_X_sq_mul (p : Polynomial ℤ) (j : ℕ) :
    (Polynomial.X ^ 2 * p).coeff j = if j < 2 then 0 else p.coeff (j - 2) := by
  rw [mul_comm]
  by_cases hj : j < 2
  · rw [if_pos hj, Polynomial.coeff_mul_X_pow', if_neg (by omega)]
  · rw [if_neg hj]
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
    rw [add_comm 2 j', Polynomial.coeff_mul_X_pow]
    simp

private lemma iterCone_coeff (r : ℕ) (p : Polynomial ℤ) (j : ℕ) :
    (iterCone r p).coeff j =
      if j < 2 * r then (if Even j then 1 else 0)
      else p.coeff (j - 2 * r) := by
  induction r generalizing j with
  | zero =>
    simp [iterCone]
  | succ r ih =>
    simp only [iterCone, Polynomial.coeff_add, Polynomial.coeff_one, coeff_X_sq_mul]
    by_cases hj0 : j = 0
    · subst hj0
      simp
    · by_cases hj1 : j = 1
      · subst hj1
        have hnot : ¬ Even (1 : ℕ) := by decide
        have hlt1 : 1 < 2 * (r + 1) := by omega
        simp [hnot, hlt1]
      · have hj2 : ¬ j < 2 := by omega
        rw [if_neg hj0, zero_add, if_neg hj2, ih (j - 2)]
        have hlt_iff : j - 2 < 2 * r ↔ j < 2 * (r + 1) := by omega
        have hev_iff : Even (j - 2) ↔ Even j := by
          obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
          simp [Nat.even_add]
        have hsub2 : j - 2 - 2 * r = j - 2 * (r + 1) := by omega
        by_cases hlt : j < 2 * (r + 1)
        · rw [if_pos (hlt_iff.mpr hlt), if_pos hlt]
          by_cases hev : Even j
          · rw [if_pos (hev_iff.mpr hev), if_pos hev]
          · rw [if_neg (mt hev_iff.mp hev), if_neg hev]
        · rw [if_neg (mt hlt_iff.mp hlt), if_neg hlt, hsub2]

private lemma projSpacePoly_coeff (d : ℕ) (j : ℕ) :
    (projSpacePoly d).coeff j = if j ≤ 2 * d ∧ Even j then 1 else 0 := by
  unfold projSpacePoly
  rw [iterCone_coeff]
  by_cases hlt : j < 2 * d
  · rw [if_pos hlt]
    by_cases hev : Even j
    · rw [if_pos hev, if_pos ⟨by omega, hev⟩]
    · rw [if_neg hev, if_neg (by tauto)]
  · rw [if_neg hlt, Polynomial.coeff_one]
    by_cases heq : j = 2 * d
    · subst heq
      simp
    · have hsub_ne : j - 2 * d ≠ 0 := by omega
      rw [if_neg hsub_ne, if_neg (by omega)]

/-! ### Part 1B: ConstructedProjVPP -> AdmissibleProjVPP -/

private lemma admissible_add {p q : Polynomial ℤ}
    (hp : AdmissibleProjVPP p) (hq : AdmissibleProjVPP q) :
    AdmissibleProjVPP (p + q) := by
  rcases hp with rfl | ⟨hp_ev, hp_lead, hp_sub, hp_odd⟩
  · simpa using hq
  rcases hq with rfl | ⟨hq_ev, hq_lead, hq_sub, hq_odd⟩
  · rw [add_zero]
    exact Or.inr ⟨hp_ev, hp_lead, hp_sub, hp_odd⟩
  rcases hp_ev with ⟨dp, hdp⟩
  rcases hq_ev with ⟨dq, hdq⟩
  have hp_deg : p.natDegree = 2 * dp := by omega
  have hq_deg : q.natDegree = 2 * dq := by omega
  have hp_pos : 0 < p.coeff (2 * dp) := by
    rw [← hp_deg]; exact hp_lead
  have hq_pos : 0 < q.coeff (2 * dq) := by
    rw [← hq_deg]; exact hq_lead
  have hodd : ∀ k : ℕ, Odd k → 2 ∣ (p + q).coeff k := by
    intro k hk
    rw [Polynomial.coeff_add]
    exact dvd_add (hp_odd k hk) (hq_odd k hk)
  rcases lt_trichotomy dp dq with hlt | heq | hgt
  · have hvan_p : ∀ j : ℕ, 2 * dq - 1 ≤ j → p.coeff j = 0 := by
      intro j hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    have htop : 0 < (p + q).coeff (2 * dq) := by
      rw [Polynomial.coeff_add, hvan_p (2 * dq) (by omega), zero_add]
      exact hq_pos
    have hdeg : (p + q).natDegree = 2 * dq := by
      apply natDegree_eq_of_coeff_top (ne_of_gt htop)
      intro j hj
      rw [Polynomial.coeff_add, hvan_p j (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
    refine Or.inr ⟨⟨dq, by omega⟩, ?_, ?_, hodd⟩
    · rw [Polynomial.leadingCoeff, hdeg]; exact htop
    · intro h2
      rw [hdeg, Polynomial.coeff_add, hvan_p (2 * dq - 1) le_rfl, zero_add]
      rw [← hq_deg]
      exact hq_sub (by omega)
  · subst heq
    have htop : 0 < (p + q).coeff (2 * dp) := by
      rw [Polynomial.coeff_add]
      linarith
    have hdeg : (p + q).natDegree = 2 * dp := by
      apply natDegree_eq_of_coeff_top (ne_of_gt htop)
      intro j hj
      rw [Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
    refine Or.inr ⟨⟨dp, by omega⟩, ?_, ?_, hodd⟩
    · rw [Polynomial.leadingCoeff, hdeg]; exact htop
    · intro h2
      rw [hdeg, Polynomial.coeff_add]
      have h1 : 0 ≤ p.coeff (2 * dp - 1) := by rw [← hp_deg]; exact hp_sub (by omega)
      have h2' : 0 ≤ q.coeff (2 * dp - 1) := by rw [← hq_deg]; exact hq_sub (by omega)
      linarith
  · have hvan_q : ∀ j : ℕ, 2 * dp - 1 ≤ j → q.coeff j = 0 := by
      intro j hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    have htop : 0 < (p + q).coeff (2 * dp) := by
      rw [Polynomial.coeff_add, hvan_q (2 * dp) (by omega), add_zero]
      exact hp_pos
    have hdeg : (p + q).natDegree = 2 * dp := by
      apply natDegree_eq_of_coeff_top (ne_of_gt htop)
      intro j hj
      rw [Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), hvan_q j (by omega), add_zero]
    refine Or.inr ⟨⟨dp, by omega⟩, ?_, ?_, hodd⟩
    · rw [Polynomial.leadingCoeff, hdeg]; exact htop
    · intro h2
      rw [hdeg, Polynomial.coeff_add, hvan_q (2 * dp - 1) le_rfl, add_zero]
      rw [← hp_deg]
      exact hp_sub (by omega)

private lemma admissible_mul {p q : Polynomial ℤ}
    (hp : AdmissibleProjVPP p) (hq : AdmissibleProjVPP q) :
    AdmissibleProjVPP (p * q) := by
  rcases hp with rfl | ⟨hp_ev, hp_lead, hp_sub, hp_odd⟩
  · simp [AdmissibleProjVPP]
  rcases hq with rfl | ⟨hq_ev, hq_lead, hq_sub, hq_odd⟩
  · simp [AdmissibleProjVPP]
  have hp_ne : p ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hp_lead)
  have hq_ne : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (ne_of_gt hq_lead)
  rcases hp_ev with ⟨dp, hdp⟩
  rcases hq_ev with ⟨dq, hdq⟩
  have hdeg : (p * q).natDegree = p.natDegree + q.natDegree :=
    Polynomial.natDegree_mul hp_ne hq_ne
  have hlead : 0 < (p * q).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul]
    exact mul_pos hp_lead hq_lead
  refine Or.inr ⟨⟨dp + dq, by omega⟩, hlead, ?_, ?_⟩
  · intro h2
    rw [Polynomial.coeff_mul]
    apply Finset.sum_nonneg
    intro x hx
    have hsum : x.1 + x.2 = (p * q).natDegree - 1 :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hxp : p.natDegree < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hxp, zero_mul]
    · by_cases hxq : q.natDegree < x.2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hxq, mul_zero]
      · have hx1_le : x.1 ≤ p.natDegree := Nat.le_of_not_lt hxp
        have hx2_le : x.2 ≤ q.natDegree := Nat.le_of_not_lt hxq
        have hcases : (x.1 = p.natDegree ∧ x.2 = q.natDegree - 1 ∧ 2 ≤ q.natDegree) ∨
                      (x.1 = p.natDegree - 1 ∧ x.2 = q.natDegree ∧ 2 ≤ p.natDegree) := by
          omega
        rcases hcases with ⟨hx1, hx2, hq2⟩ | ⟨hx1, hx2, hp2⟩
        · rw [hx1, hx2]
          exact mul_nonneg (le_of_lt hp_lead) (hq_sub hq2)
        · rw [hx1, hx2]
          exact mul_nonneg (hp_sub hp2) (le_of_lt hq_lead)
  · intro k hk
    rw [Polynomial.coeff_mul]
    apply Finset.dvd_sum
    intro x hx
    have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hx1 : Odd x.1
    · exact dvd_mul_of_dvd_left (hp_odd x.1 hx1) _
    · have hx2 : Odd x.2 := by
        rw [Nat.not_odd_iff_even] at hx1
        rcases hx1 with ⟨a, ha⟩
        rcases hk with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      exact dvd_mul_of_dvd_right (hq_odd x.2 hx2) _

private lemma admissible_cone {p : Polynomial ℤ} (hp : AdmissibleProjVPP p) :
    AdmissibleProjVPP (1 + Polynomial.X ^ 2 * p) := by
  rcases hp with rfl | ⟨hp_ev, hp_lead, hp_sub, hp_odd⟩
  · simp only [mul_zero, add_zero]
    refine Or.inr ⟨⟨0, by simp⟩, by simp, by simp, ?_⟩
    intro k hk
    have hk0 : k ≠ 0 := by rcases hk with ⟨m, rfl⟩; omega
    simp [Polynomial.coeff_one, hk0]
  · rcases hp_ev with ⟨d, hd⟩
    have hp_deg : p.natDegree = 2 * d := by omega
    have hcoeff : ∀ j : ℕ, (1 + Polynomial.X ^ 2 * p).coeff j =
        if j = 0 then 1 else if j = 1 then 0 else p.coeff (j - 2) := by
      intro j
      rw [Polynomial.coeff_add, Polynomial.coeff_one, coeff_X_sq_mul]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hj1 : j = 1
        · subst hj1; simp
        · have hge : ¬ j < 2 := by omega
          simp [hj0, hj1, hge]
    have htop : 0 < (1 + Polynomial.X ^ 2 * p).coeff (2 * d + 2) := by
      rw [hcoeff (2 * d + 2)]
      simp only [show 2 * d + 2 ≠ 0 by omega, ↓reduceIte, show 2 * d + 2 ≠ 1 by omega,
        show 2 * d + 2 - 2 = 2 * d by omega]
      rw [← hp_deg]
      exact hp_lead
    have hdeg : (1 + Polynomial.X ^ 2 * p).natDegree = 2 * d + 2 := by
      apply natDegree_eq_of_coeff_top (ne_of_gt htop)
      intro j hj
      rw [hcoeff j]
      simp only [show j ≠ 0 by omega, ↓reduceIte, show j ≠ 1 by omega]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      omega
    refine Or.inr ⟨⟨d + 1, by omega⟩, ?_, ?_, ?_⟩
    · rw [Polynomial.leadingCoeff, hdeg]; exact htop
    · intro _
      rw [hdeg, show 2 * d + 2 - 1 = 2 * d + 1 by omega, hcoeff (2 * d + 1)]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · simp only [show 2 * d + 1 ≠ 0 by omega, ↓reduceIte, show 2 * d + 1 ≠ 1 by omega]
        have hsub_eq : 2 * d + 1 - 2 = p.natDegree - 1 := by omega
        rw [hsub_eq]
        exact hp_sub (by omega)
    · intro k hk
      rw [hcoeff k]
      have hk0 : k ≠ 0 := by rcases hk with ⟨m, rfl⟩; omega
      rw [if_neg hk0]
      by_cases hk1 : k = 1
      · simp [hk1]
      · rw [if_neg hk1]
        have hk2_odd : Odd (k - 2) := by
          rcases hk with ⟨m, rfl⟩
          exact ⟨m - 1, by omega⟩
        exact hp_odd (k - 2) hk2_odd

private lemma admissible_sub_one {p : Polynomial ℤ}
    (hp : AdmissibleProjVPP p) (hdim : 2 ≤ p.natDegree) :
    AdmissibleProjVPP (p - 1) := by
  rcases hp with rfl | ⟨hp_ev, hp_lead, hp_sub, hp_odd⟩
  · simp at hdim
  have hcoeff_pos : ∀ j : ℕ, 1 ≤ j → (p - 1).coeff j = p.coeff j := by
    intro j hj
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, if_neg (by omega), sub_zero]
  have htop : 0 < (p - 1).coeff p.natDegree := by
    rw [hcoeff_pos p.natDegree (by omega)]
    exact hp_lead
  have hdeg : (p - 1).natDegree = p.natDegree := by
    apply natDegree_eq_of_coeff_top (ne_of_gt htop)
    intro j hj
    rw [hcoeff_pos j (by omega)]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hj
  refine Or.inr ⟨?_, ?_, ?_, ?_⟩
  · rw [hdeg]; exact hp_ev
  · rw [Polynomial.leadingCoeff, hdeg]; exact htop
  · intro _
    rw [hdeg, hcoeff_pos (p.natDegree - 1) (by omega)]
    exact hp_sub hdim
  · intro k hk
    have hk1 : 1 ≤ k := by rcases hk with ⟨m, rfl⟩; omega
    rw [hcoeff_pos k hk1]
    exact hp_odd k hk

private lemma constructed_imp_admissible {p : Polynomial ℤ} (hp : ConstructedProjVPP p) :
    AdmissibleProjVPP p := by
  induction hp with
  | empty => exact Or.inl rfl
  | point =>
    refine Or.inr ⟨⟨0, by simp⟩, by simp, by simp, ?_⟩
    intro k hk
    have hk0 : k ≠ 0 := by rcases hk with ⟨m, rfl⟩; omega
    simp [Polynomial.coeff_one, hk0]
  | smoothCurve g =>
    refine Or.inr ⟨⟨1, by rw [curvePoly_natDegree]⟩, ?_, ?_, ?_⟩
    · rw [Polynomial.leadingCoeff, curvePoly_natDegree, curvePoly_coeff]; norm_num
    · intro _; rw [curvePoly_natDegree, curvePoly_coeff]; simp
    · intro k hk
      rw [curvePoly_coeff]
      have hk0 : k ≠ 0 := by rcases hk with ⟨m, rfl⟩; omega
      have hk2 : k ≠ 2 := by rcases hk with ⟨m, rfl⟩; omega
      simp only [hk0, hk2, ↓reduceIte]
      split_ifs <;> simp
  | ruledSurfacePinch h m k =>
    refine Or.inr ⟨⟨2, by rw [ruledSurfacePinchPoly_natDegree]⟩, ?_, ?_, ?_⟩
    · rw [Polynomial.leadingCoeff, ruledSurfacePinchPoly_natDegree, ruledSurfacePinchPoly_coeff]
      norm_num
    · intro _
      rw [ruledSurfacePinchPoly_natDegree, ruledSurfacePinchPoly_coeff]
      simp
    · intro j hj
      rw [ruledSurfacePinchPoly_coeff]
      have h0 : j ≠ 0 := by rcases hj with ⟨a, rfl⟩; omega
      have h2 : j ≠ 2 := by rcases hj with ⟨a, rfl⟩; omega
      have h4 : j ≠ 4 := by rcases hj with ⟨a, rfl⟩; omega
      simp only [h0, h2, h4, ↓reduceIte]
      split_ifs
      · exact ⟨-(3 * (h : ℤ) + (m : ℤ)), by ring⟩
      · exact ⟨(h : ℤ), by ring⟩
      · exact dvd_zero 2
  | disjointUnion _ _ ihp ihq => exact admissible_add ihp ihq
  | prod _ _ ihp ihq => exact admissible_mul ihp ihq
  | cone _ ihp => exact admissible_cone ihp
  | pinchTwoPoints _ hdim ihp => exact admissible_sub_one ihp hdim

/-! ### Part 1C: AdmissibleProjVPP -> ConstructedProjVPP -/

private lemma constructed_nat_mul (n : ℕ) {p : Polynomial ℤ} (hp : ConstructedProjVPP p) :
    ConstructedProjVPP (Polynomial.C (n : ℤ) * p) := by
  induction n with
  | zero =>
    simpa using ConstructedProjVPP.empty
  | succ n ih =>
    have heq : Polynomial.C ((n + 1 : ℕ) : ℤ) * p = Polynomial.C (n : ℤ) * p + p := by
      push_cast
      simp only [map_add, map_one]
      ring
    rw [heq]
    exact ConstructedProjVPP.disjointUnion ih hp

private lemma constructed_nat_const (n : ℕ) :
    ConstructedProjVPP (Polynomial.C (n : ℤ)) := by
  simpa using constructed_nat_mul n ConstructedProjVPP.point

private lemma constructed_sub_nat_const (m : ℕ) {q : Polynomial ℤ}
    (hq : ConstructedProjVPP q) (hdim : 2 ≤ q.natDegree) :
    ConstructedProjVPP (q - Polynomial.C (m : ℤ)) := by
  induction m with
  | zero =>
    simpa using hq
  | succ m ih =>
    have hdeg_m : (q - Polynomial.C (m : ℤ)).natDegree = q.natDegree := by
      have hcoeff_pos : ∀ j : ℕ, 1 ≤ j → (q - Polynomial.C (m : ℤ)).coeff j = q.coeff j := by
        intro j hj
        rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by omega), sub_zero]
      have hne : q ≠ 0 := by
        intro hq0; rw [hq0] at hdim; simp at hdim
      apply natDegree_eq_of_coeff_top
      · rw [hcoeff_pos q.natDegree (by omega)]
        exact Polynomial.leadingCoeff_ne_zero.mpr hne
      · intro j hj
        rw [hcoeff_pos j (by omega)]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hj
    have hstep : q - Polynomial.C ((m + 1 : ℕ) : ℤ) = (q - Polynomial.C (m : ℤ)) - 1 := by
      push_cast
      simp only [map_add, map_one]
      ring
    rw [hstep]
    exact ConstructedProjVPP.pinchTwoPoints ih (by omega)

private lemma admissible_imp_constructed_by_dim :
    ∀ (d : ℕ) (p : Polynomial ℤ),
      AdmissibleProjVPP p → p ≠ 0 → p.natDegree = 2 * d → ConstructedProjVPP p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp hpne hpdeg
    rcases hp with rfl | ⟨_, hp_lead, hp_sub, hp_odd⟩
    · exact absurd rfl hpne
    match d with
    | 0 =>
      have hp_eq : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by simpa using hpdeg)
      have hc0_pos : 0 < p.coeff 0 := by
        simpa [Polynomial.leadingCoeff, hpdeg] using hp_lead
      have hc0_nat : ((p.coeff 0).toNat : ℤ) = p.coeff 0 :=
        Int.toNat_of_nonneg (le_of_lt hc0_pos)
      rw [hp_eq, ← hc0_nat]
      exact constructed_nat_const (p.coeff 0).toNat
    | 1 =>
      have hc2_pos : 0 < p.coeff 2 := by
        simpa [Polynomial.leadingCoeff, hpdeg] using hp_lead
      have hc1_nonneg : 0 ≤ p.coeff 1 := by
        have h1 := hp_sub (by omega)
        simpa [hpdeg] using h1
      have hc1_even : 2 ∣ p.coeff 1 := hp_odd 1 ⟨0, rfl⟩
      rcases hc1_even with ⟨g_int, hg_int⟩
      have hg_nonneg : 0 ≤ g_int := by omega
      let g : ℕ := g_int.toNat
      have hg_eq : (g : ℤ) = g_int := Int.toNat_of_nonneg hg_nonneg
      let c₂ : ℕ := (p.coeff 2 - 1).toNat
      have hc2_eq : (c₂ : ℤ) + 1 = p.coeff 2 := by
        have h := Int.toNat_of_nonneg (show 0 ≤ p.coeff 2 - 1 by omega)
        omega
      let q : Polynomial ℤ := curvePoly g + Polynomial.C (c₂ : ℤ) * curvePoly 0
      have hq_con : ConstructedProjVPP q :=
        ConstructedProjVPP.disjointUnion (ConstructedProjVPP.smoothCurve g)
          (constructed_nat_mul c₂ (ConstructedProjVPP.smoothCurve 0))
      have hq_coeff : ∀ j : ℕ, q.coeff j =
          if j = 0 then 1 + (c₂ : ℤ)
          else if j = 1 then 2 * (g : ℤ)
          else if j = 2 then 1 + (c₂ : ℤ)
          else 0 := by
        intro j
        simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, curvePoly_coeff]
        split_ifs <;> ring
      have hq_deg : q.natDegree = 2 := by
        apply natDegree_eq_of_coeff_top
        · rw [hq_coeff 2]; simp; omega
        · intro j hj; rw [hq_coeff j]; split_ifs <;> omega
      have hp_diff : p = q + Polynomial.C (p.coeff 0 - (1 + (c₂ : ℤ))) := by
        apply Polynomial.ext
        intro j
        rw [Polynomial.coeff_add, Polynomial.coeff_C, hq_coeff j]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · by_cases hj1 : j = 1
          · subst hj1; simp [hg_int, hg_eq]
          · by_cases hj2 : j = 2
            · subst hj2; simp; omega
            · have hgt : 2 < j := by omega
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
              simp [hj0, hj1, hj2]
      by_cases hle : 1 + (c₂ : ℤ) ≤ p.coeff 0
      · let m : ℕ := (p.coeff 0 - (1 + (c₂ : ℤ))).toNat
        have hm_eq : (m : ℤ) = p.coeff 0 - (1 + (c₂ : ℤ)) := Int.toNat_of_nonneg (by omega)
        rw [hp_diff, ← hm_eq]
        exact ConstructedProjVPP.disjointUnion hq_con (constructed_nat_const m)
      · let m : ℕ := ((1 + (c₂ : ℤ)) - p.coeff 0).toNat
        have hm_eq : (m : ℤ) = (1 + (c₂ : ℤ)) - p.coeff 0 := Int.toNat_of_nonneg (by omega)
        have hp_sub_eq : p = q - Polynomial.C (m : ℤ) := by
          rw [hp_diff, hm_eq]
          simp [sub_eq_add_neg]
        rw [hp_sub_eq]
        exact constructed_sub_nat_const m hq_con (by omega)
    | d' + 2 =>
      have htop_pos : 0 < p.coeff (2 * d' + 4) := by
        have h := hp_lead
        rw [Polynomial.leadingCoeff, hpdeg] at h
        simpa [show 2 * (d' + 2) = 2 * d' + 4 by omega] using h
      have hsub_nonneg : 0 ≤ p.coeff (2 * d' + 3) := by
        have h := hp_sub (by omega)
        simpa [hpdeg, show 2 * (d' + 2) - 1 = 2 * d' + 3 by omega] using h
      have hsub_even : 2 ∣ p.coeff (2 * d' + 3) := hp_odd (2 * d' + 3) ⟨d' + 1, by omega⟩
      rcases hsub_even with ⟨h_int, hh_int⟩
      have hh_nonneg : 0 ≤ h_int := by omega
      let h : ℕ := h_int.toNat
      have hh_eq : (h : ℤ) = h_int := Int.toNat_of_nonneg hh_nonneg
      let c_top : ℕ := (p.coeff (2 * d' + 4) - 1).toNat
      have hctop_eq : (c_top : ℤ) + 1 = p.coeff (2 * d' + 4) := by
        have h1 := Int.toNat_of_nonneg (show 0 ≤ p.coeff (2 * d' + 4) - 1 by omega)
        omega
      have hlow_even : 2 ∣ p.coeff (2 * d' + 1) := hp_odd (2 * d' + 1) ⟨d', by omega⟩
      rcases hlow_even with ⟨b_int, hb_int⟩
      let m : ℕ := (-b_int).toNat
      have hm_ge : -b_int ≤ (m : ℤ) := Int.self_le_toNat (-b_int)
      let k : ℕ := ((c_top : ℤ) + 3 - p.coeff (2 * d' + 2)).toNat
      have hk_ge : (c_top : ℤ) + 3 - p.coeff (2 * d' + 2) ≤ (k : ℤ) :=
        Int.self_le_toNat _
      let q : Polynomial ℤ :=
        iterCone d' (ruledSurfacePinchPoly h m k) +
          Polynomial.C (c_top : ℤ) * projSpacePoly (d' + 2)
      have hq_con : ConstructedProjVPP q :=
        ConstructedProjVPP.disjointUnion
          (iterCone_constructed (ConstructedProjVPP.ruledSurfacePinch h m k))
          (constructed_nat_mul c_top (projSpacePoly_constructed (d' + 2)))
      have hq_adm : AdmissibleProjVPP q := constructed_imp_admissible hq_con
      have hq_coeff_ge : ∀ j : ℕ, 2 * d' ≤ j →
          q.coeff j = (ruledSurfacePinchPoly h m k).coeff (j - 2 * d') +
            (c_top : ℤ) * (if j ≤ 2 * (d' + 2) ∧ Even j then 1 else 0) := by
        intro j hj
        simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, iterCone_coeff,
          projSpacePoly_coeff]
        rw [if_neg (by omega)]
      have hq_top : q.coeff (2 * d' + 4) = p.coeff (2 * d' + 4) := by
        have hpinch4 : (ruledSurfacePinchPoly h m k).coeff 4 = 1 := by
          simp [ruledSurfacePinchPoly_coeff]
        have hev4 : 2 * d' + 4 ≤ 2 * (d' + 2) ∧ Even (2 * d' + 4) :=
          ⟨by omega, ⟨d' + 2, by omega⟩⟩
        rw [hq_coeff_ge (2 * d' + 4) (by omega), show 2 * d' + 4 - 2 * d' = 4 by omega,
          hpinch4, if_pos hev4]
        omega
      have hq_sub : q.coeff (2 * d' + 3) = p.coeff (2 * d' + 3) := by
        have hpinch3 : (ruledSurfacePinchPoly h m k).coeff 3 = 2 * (h : ℤ) := by
          simp [ruledSurfacePinchPoly_coeff]
        have hnot3 : ¬ (2 * d' + 3 ≤ 2 * (d' + 2) ∧ Even (2 * d' + 3)) := by
          rintro ⟨_, ⟨a, ha⟩⟩; omega
        rw [hq_coeff_ge (2 * d' + 3) (by omega), show 2 * d' + 3 - 2 * d' = 3 by omega,
          hpinch3, if_neg hnot3]
        omega
      have hq_above : ∀ j : ℕ, 2 * d' + 4 < j → q.coeff j = 0 := by
        intro j hj
        have hpinch_hi : (ruledSurfacePinchPoly h m k).coeff (j - 2 * d') = 0 := by
          rw [ruledSurfacePinchPoly_coeff]
          split_ifs <;> omega
        have hnot_hi : ¬ (j ≤ 2 * (d' + 2) ∧ Even j) := by omega
        rw [hq_coeff_ge j (by omega), hpinch_hi, if_neg hnot_hi]
        ring
      let r : Polynomial ℤ := p - q
      have hr_top : 0 < r.coeff (2 * d' + 2) := by
        have hpinch2 : (ruledSurfacePinchPoly h m k).coeff 2 = 2 - (k : ℤ) := by
          simp [ruledSurfacePinchPoly_coeff]
        have hev2 : 2 * d' + 2 ≤ 2 * (d' + 2) ∧ Even (2 * d' + 2) :=
          ⟨by omega, ⟨d' + 1, by omega⟩⟩
        change 0 < (p - q).coeff (2 * d' + 2)
        rw [Polynomial.coeff_sub, hq_coeff_ge (2 * d' + 2) (by omega),
          show 2 * d' + 2 - 2 * d' = 2 by omega, hpinch2, if_pos hev2]
        omega
      have hr_sub : 0 ≤ r.coeff (2 * d' + 1) := by
        have hpinch1 : (ruledSurfacePinchPoly h m k).coeff 1 = -(6 * (h : ℤ) + 2 * (m : ℤ)) := by
          simp [ruledSurfacePinchPoly_coeff]
        have hnot1 : ¬ (2 * d' + 1 ≤ 2 * (d' + 2) ∧ Even (2 * d' + 1)) := by
          rintro ⟨_, ⟨a, ha⟩⟩; omega
        change 0 ≤ (p - q).coeff (2 * d' + 1)
        rw [Polynomial.coeff_sub, hq_coeff_ge (2 * d' + 1) (by omega),
          show 2 * d' + 1 - 2 * d' = 1 by omega, hpinch1, if_neg hnot1]
        omega
      have hr_van : ∀ j : ℕ, 2 * d' + 2 < j → r.coeff j = 0 := by
        intro j hj
        change (p - q).coeff j = 0
        rw [Polynomial.coeff_sub]
        by_cases hj3 : j = 2 * d' + 3
        · subst hj3; rw [hq_sub, sub_self]
        · by_cases hj4 : j = 2 * d' + 4
          · subst hj4; rw [hq_top, sub_self]
          · have hgt4 : 2 * d' + 4 < j := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), hq_above j hgt4, sub_self]
      have hr_deg : r.natDegree = 2 * (d' + 1) := by
        have h := natDegree_eq_of_coeff_top (ne_of_gt hr_top) hr_van
        omega
      have hr_ne : r ≠ 0 := ne_zero_of_coeff_ne_zero (ne_of_gt hr_top)
      have hr_adm : AdmissibleProjVPP r := by
        refine Or.inr ⟨⟨d' + 1, by omega⟩, ?_, ?_, ?_⟩
        · rw [Polynomial.leadingCoeff, hr_deg]
          simpa [show 2 * (d' + 1) = 2 * d' + 2 by omega] using hr_top
        · intro _
          rw [hr_deg]
          simpa [show 2 * (d' + 1) - 1 = 2 * d' + 1 by omega] using hr_sub
        · intro j hj
          change 2 ∣ (p - q).coeff j
          rw [Polynomial.coeff_sub]
          exact dvd_sub (hp_odd j hj) (even_coeff_of_admissible hq_adm hj)
      have hr_con : ConstructedProjVPP r :=
        ih (d' + 1) (by omega) r hr_adm hr_ne hr_deg
      have hp_eq : p = q + r := by
        simp [r]
      rw [hp_eq]
      exact ConstructedProjVPP.disjointUnion hq_con hr_con

private lemma admissible_imp_constructed {p : Polynomial ℤ} (hp : AdmissibleProjVPP p) :
    ConstructedProjVPP p := by
  by_cases hp0 : p = 0
  · subst hp0; exact ConstructedProjVPP.empty
  · rcases even_natDegree_of_admissible hp with ⟨d, hd⟩
    exact admissible_imp_constructed_by_dim d p hp hp0 (by omega)

/-! ### Part 1D: AdmissibleProjVPP -> ResolutionProjVPP -/

private lemma isSmoothProjPoincare_const {c : ℤ} (hc : 0 < c) :
    IsSmoothProjPoincare 0 (Polynomial.C c) := by
  refine ⟨Polynomial.C_ne_zero.mpr (ne_of_gt hc), by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [Polynomial.coeff_C]
    split_ifs <;> omega
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using hc
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  · intro j hj
    have hj0 : j ≠ 0 := by rcases hj with ⟨a, rfl⟩; omega
    rw [Polynomial.coeff_C, if_neg hj0]
    exact dvd_zero 2
  · intro j hj; omega

/-- Smooth projective `d`-fold `C_h x P^{d-1} + c_top * P^d` (for `d >= 1`), realizing arbitrary
positive leading coefficient `c_top + 1` and arbitrary even nonnegative subleading coefficient `2h`. -/
private noncomputable def smoothTopModel (d c_top h : ℕ) : Polynomial ℤ :=
  curvePoly h * projSpacePoly (d - 1) + Polynomial.C (c_top : ℤ) * projSpacePoly d

private lemma smoothTopModel_coeff {d : ℕ} (hd : 1 ≤ d) (c_top h j : ℕ) :
    (smoothTopModel d c_top h).coeff j =
      if j > 2 * d then 0
      else if Odd j then 2 * (h : ℤ)
      else if j = 0 ∨ j = 2 * d then 1 + (c_top : ℤ)
      else 2 + (c_top : ℤ) := by
  have hmul : (curvePoly h * projSpacePoly (d - 1)).coeff j =
      if j > 2 * d then 0
      else if Odd j then 2 * (h : ℤ)
      else if j = 0 ∨ j = 2 * d then 1
      else 2 := by
    have hdist : curvePoly h * projSpacePoly (d - 1) =
        projSpacePoly (d - 1) +
        Polynomial.C (2 * (h : ℤ)) * (projSpacePoly (d - 1) * Polynomial.X) +
        Polynomial.X ^ 2 * projSpacePoly (d - 1) := by
      unfold curvePoly
      ring
    rw [hdist, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hx1 : (projSpacePoly (d - 1) * Polynomial.X).coeff j =
        if j = 0 then 0 else (projSpacePoly (d - 1)).coeff (j - 1) := by
      cases j with
      | zero => simp
      | succ j' => simp [Polynomial.coeff_mul_X]
    have hx2 : (Polynomial.X ^ 2 * projSpacePoly (d - 1)).coeff j =
        if j < 2 then 0 else (projSpacePoly (d - 1)).coeff (j - 2) :=
      coeff_X_sq_mul (projSpacePoly (d - 1)) j
    rw [hx1, hx2]
    by_cases hjgt : j > 2 * d
    · have h0 : (projSpacePoly (d - 1)).coeff j = 0 := by
        rw [projSpacePoly_coeff, if_neg (by omega)]
      have h1 : (if j = 0 then 0 else (projSpacePoly (d - 1)).coeff (j - 1)) = 0 := by
        rw [if_neg (by omega), projSpacePoly_coeff, if_neg (by omega)]
      have h2 : (if j < 2 then 0 else (projSpacePoly (d - 1)).coeff (j - 2)) = 0 := by
        rw [if_neg (by omega), projSpacePoly_coeff, if_neg (by omega)]
      rw [h0, h1, h2, if_pos hjgt]
      ring
    · rw [if_neg hjgt]
      by_cases hjodd : Odd j
      · rcases hjodd with ⟨a, ha⟩
        have h0 : (projSpacePoly (d - 1)).coeff j = 0 := by
          rw [projSpacePoly_coeff, if_neg]
          rintro ⟨_, ⟨b, hb⟩⟩; omega
        have h1 : (if j = 0 then 0 else (projSpacePoly (d - 1)).coeff (j - 1)) = 1 := by
          rw [if_neg (by omega), projSpacePoly_coeff, if_pos ⟨by omega, ⟨a, by omega⟩⟩]
        have h2 : (if j < 2 then 0 else (projSpacePoly (d - 1)).coeff (j - 2)) = 0 := by
          split_ifs
          · rfl
          · rw [projSpacePoly_coeff, if_neg]
            rintro ⟨_, ⟨b, hb⟩⟩; omega
        rw [h0, h1, h2, if_pos ⟨a, ha⟩]
        ring
      · rw [if_neg hjodd]
        have hjev : Even j := Nat.not_odd_iff_even.mp hjodd
        rcases hjev with ⟨a, ha⟩
        have h1 : (if j = 0 then 0 else (projSpacePoly (d - 1)).coeff (j - 1)) = 0 := by
          split_ifs
          · rfl
          · rw [projSpacePoly_coeff, if_neg]
            rintro ⟨_, ⟨b, hb⟩⟩; omega
        by_cases hj0 : j = 0
        · have h0 : (projSpacePoly (d - 1)).coeff j = 1 := by
            rw [projSpacePoly_coeff, if_pos ⟨by omega, ⟨a, ha⟩⟩]
          have h2 : (if j < 2 then 0 else (projSpacePoly (d - 1)).coeff (j - 2)) = 0 := by
            rw [if_pos (by omega)]
          rw [h0, h1, h2, if_pos (Or.inl hj0)]
          ring
        · by_cases hjtop : j = 2 * d
          · have h0 : (projSpacePoly (d - 1)).coeff j = 0 := by
              rw [projSpacePoly_coeff, if_neg (by omega)]
            have h2 : (if j < 2 then 0 else (projSpacePoly (d - 1)).coeff (j - 2)) = 1 := by
              rw [if_neg (by omega), projSpacePoly_coeff, if_pos ⟨by omega, ⟨a - 1, by omega⟩⟩]
            rw [h0, h1, h2, if_pos (Or.inr hjtop)]
            ring
          · have h0 : (projSpacePoly (d - 1)).coeff j = 1 := by
              rw [projSpacePoly_coeff, if_pos ⟨by omega, ⟨a, ha⟩⟩]
            have h2 : (if j < 2 then 0 else (projSpacePoly (d - 1)).coeff (j - 2)) = 1 := by
              rw [if_neg (by omega), projSpacePoly_coeff, if_pos ⟨by omega, ⟨a - 1, by omega⟩⟩]
            rw [h0, h1, h2, if_neg (by omega)]
            ring
  unfold smoothTopModel
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hmul, projSpacePoly_coeff]
  by_cases hjgt : j > 2 * d
  · have hp0 : (if j ≤ 2 * d ∧ Even j then (1 : ℤ) else 0) = 0 := if_neg (by omega)
    simp only [hjgt, ↓reduceIte, hp0, mul_zero, add_zero]
  · by_cases hjodd : Odd j
    · have hp0 : (if j ≤ 2 * d ∧ Even j then (1 : ℤ) else 0) = 0 := by
        rw [if_neg]; rintro ⟨_, hev⟩
        exact (Nat.not_even_iff_odd.mpr hjodd) hev
      simp only [hjgt, hjodd, ↓reduceIte, hp0, mul_zero, add_zero]
    · have hjev : Even j := Nat.not_odd_iff_even.mp hjodd
      have hp1 : (if j ≤ 2 * d ∧ Even j then (1 : ℤ) else 0) = 1 :=
        if_pos ⟨by omega, hjev⟩
      simp only [hjgt, hjodd, ↓reduceIte, hp1, mul_one]
      split_ifs <;> ring

private lemma isSmoothProjPoincare_topModel {d : ℕ} (hd : 1 ≤ d) (c_top h : ℕ) :
    IsSmoothProjPoincare d (smoothTopModel d c_top h) := by
  have htop : 0 < (smoothTopModel d c_top h).coeff (2 * d) := by
    rw [smoothTopModel_coeff hd]
    have hnot : ¬ Odd (2 * d) := Nat.not_odd_iff_even.mpr ⟨d, by omega⟩
    rw [if_neg (by omega), if_neg hnot, if_pos (Or.inr rfl)]
    omega
  have hdeg : (smoothTopModel d c_top h).natDegree = 2 * d := by
    apply natDegree_eq_of_coeff_top (ne_of_gt htop)
    intro j hj
    rw [smoothTopModel_coeff hd, if_pos hj]
  refine ⟨ne_zero_of_coeff_ne_zero (ne_of_gt htop), hdeg, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [smoothTopModel_coeff hd]
    split_ifs <;> omega
  · intro i hi
    rw [smoothTopModel_coeff hd]
    have hnot : ¬ Odd (2 * i) := Nat.not_odd_iff_even.mpr ⟨i, by omega⟩
    rw [if_neg (by omega), if_neg hnot]
    split_ifs <;> omega
  · intro j hj
    rw [smoothTopModel_coeff hd, smoothTopModel_coeff hd]
    have hng1 : ¬ (j > 2 * d) := by omega
    have hng2 : ¬ (2 * d - j > 2 * d) := by omega
    simp only [hng1, hng2, ↓reduceIte]
    have hodd_iff : Odd (2 * d - j) ↔ Odd j := by
      constructor
      · rintro ⟨a, ha⟩; exact ⟨d - 1 - a, by omega⟩
      · rintro ⟨a, ha⟩; exact ⟨d - 1 - a, by omega⟩
    by_cases hjo : Odd j
    · simp only [hjo, hodd_iff.mpr hjo, ↓reduceIte]
    · simp only [hjo, mt hodd_iff.mp hjo, ↓reduceIte]
      have hbdry : (j = 0 ∨ j = 2 * d) ↔ (2 * d - j = 0 ∨ 2 * d - j = 2 * d) := by omega
      by_cases hb : j = 0 ∨ j = 2 * d
      · simp only [hb, hbdry.mp hb, ↓reduceIte]
      · simp only [hb, mt hbdry.mpr hb, ↓reduceIte]
  · intro j hj
    rw [smoothTopModel_coeff hd]
    split_ifs
    · exact dvd_zero 2
    · exact ⟨(h : ℤ), by ring⟩
  · intro j hj
    rw [smoothTopModel_coeff hd, smoothTopModel_coeff hd]
    have hng1 : ¬ (j > 2 * d) := by omega
    have hng2 : ¬ (j + 2 > 2 * d) := by omega
    simp only [hng1, hng2, ↓reduceIte]
    have hodd_iff : Odd (j + 2) ↔ Odd j := by
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
      · rintro ⟨a, ha⟩; exact ⟨a + 1, by omega⟩
    by_cases hjo : Odd j
    · simp only [hjo, hodd_iff.mpr hjo, ↓reduceIte, le_refl]
    · simp only [hjo, mt hodd_iff.mp hjo, ↓reduceIte]
      have hnot_top : ¬ (j + 2 = 0 ∨ j + 2 = 2 * d) := by omega
      simp only [hnot_top, ↓reduceIte]
      split_ifs <;> omega

private lemma admissible_imp_resolution_by_dim :
    ∀ (d : ℕ) (p : Polynomial ℤ),
      AdmissibleProjVPP p → p ≠ 0 → p.natDegree = 2 * d → ResolutionProjVPP p := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hp hpne hpdeg
    rcases hp with rfl | ⟨_, hp_lead, hp_sub, hp_odd⟩
    · exact absurd rfl hpne
    match d with
    | 0 =>
      have hp_eq : p = Polynomial.C (p.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (by simpa using hpdeg)
      have hc0_pos : 0 < p.coeff 0 := by
        simpa [Polynomial.leadingCoeff, hpdeg] using hp_lead
      have hsm : IsSmoothProjPoincare 0 p := by
        rw [hp_eq]
        exact isSmoothProjPoincare_const hc0_pos
      simpa using ResolutionProjVPP.resolve hsm ResolutionProjVPP.zero ResolutionProjVPP.zero
        (Or.inl rfl) (Or.inl rfl)
    | d' + 1 =>
      have hd1 : 1 ≤ d' + 1 := Nat.succ_le_succ (Nat.zero_le d')
      have htop_pos : 0 < p.coeff (2 * d' + 2) := by
        have h := hp_lead
        rw [Polynomial.leadingCoeff, hpdeg] at h
        simpa [show 2 * (d' + 1) = 2 * d' + 2 by omega] using h
      have hsub_nonneg : 0 ≤ p.coeff (2 * d' + 1) := by
        have h := hp_sub (by omega)
        simpa [hpdeg, show 2 * (d' + 1) - 1 = 2 * d' + 1 by omega] using h
      have hsub_even : 2 ∣ p.coeff (2 * d' + 1) := hp_odd (2 * d' + 1) ⟨d', by omega⟩
      rcases hsub_even with ⟨h_int, hh_int⟩
      let h : ℕ := h_int.toNat
      have hh_eq : (h : ℤ) = h_int := Int.toNat_of_nonneg (by omega)
      let c_top : ℕ := (p.coeff (2 * d' + 2) - 1).toNat
      have hctop_eq : (c_top : ℤ) + 1 = p.coeff (2 * d' + 2) := by
        have h1 := Int.toNat_of_nonneg (show 0 ≤ p.coeff (2 * d' + 2) - 1 by omega)
        omega
      let s : Polynomial ℤ := smoothTopModel (d' + 1) c_top h
      have hs : IsSmoothProjPoincare (d' + 1) s :=
        isSmoothProjPoincare_topModel hd1 c_top h
      let δ : Polynomial ℤ := p - s
      have hδ_van : ∀ j : ℕ, 2 * d' < j → δ.coeff j = 0 := by
        intro j hj
        change (p - s).coeff j = 0
        rw [Polynomial.coeff_sub]
        by_cases hj1 : j = 2 * d' + 1
        · subst hj1
          rw [smoothTopModel_coeff hd1, if_neg (by omega), if_pos ⟨d', by omega⟩]
          omega
        · by_cases hj2 : j = 2 * d' + 2
          · subst hj2
            have hnot : ¬ Odd (2 * d' + 2) := Nat.not_odd_iff_even.mpr ⟨d' + 1, by omega⟩
            rw [smoothTopModel_coeff hd1, if_neg (by omega), if_neg hnot, if_pos (Or.inr (by omega))]
            omega
          · have hgt : 2 * (d' + 1) < j := by omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              smoothTopModel_coeff hd1, if_pos hgt, sub_self]
      have hδ_odd : ∀ k : ℕ, Odd k → 2 ∣ δ.coeff k := by
        intro k hk
        change 2 ∣ (p - s).coeff k
        rw [Polynomial.coeff_sub]
        exact dvd_sub (hp_odd k hk) (hs.2.2.2.2.2.1 k hk)
      let A : ℕ := (1 - δ.coeff (2 * d')).toNat + 1
      have hA_pos : (0 : ℤ) < (A : ℤ) := by positivity
      have hδA_pos : 0 < δ.coeff (2 * d') + (A : ℤ) := by
        have h1 : 1 - δ.coeff (2 * d') ≤ ((1 - δ.coeff (2 * d')).toNat : ℤ) :=
          Int.self_le_toNat _
        have hA_def : (A : ℤ) = ((1 - δ.coeff (2 * d')).toNat : ℤ) + 1 := by simp [A]
        omega
      let B : ℕ := if d' = 0 then 0 else (-δ.coeff (2 * d' - 1)).toNat
      let e : Polynomial ℤ :=
        Polynomial.C (A : ℤ) * Polynomial.X ^ (2 * d') +
          if d' = 0 then 0 else Polynomial.C (2 * (B : ℤ)) * Polynomial.X ^ (2 * d' - 1)
      have he_coeff : ∀ j : ℕ, e.coeff j =
          if j = 2 * d' then (A : ℤ)
          else if d' ≠ 0 ∧ j = 2 * d' - 1 then 2 * (B : ℤ)
          else 0 := by
        intro j
        by_cases hd'0 : d' = 0
        · subst hd'0
          simp only [e, ↓reduceIte, add_zero, mul_zero, pow_zero, mul_one, Polynomial.coeff_C,
            ne_eq, not_true_eq_false, false_and]
        · simp only [e, hd'0, ↓reduceIte, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow, ne_eq, not_false_eq_true, true_and]
          split_ifs <;> omega
      have he_deg : e.natDegree = 2 * d' := by
        apply natDegree_eq_of_coeff_top
        · rw [he_coeff (2 * d'), if_pos rfl]; omega
        · intro j hj; rw [he_coeff j, if_neg (by omega), if_neg (by omega)]
      have he_ne : e ≠ 0 := ne_zero_of_coeff_ne_zero (by rw [he_coeff (2 * d'), if_pos rfl]; omega)
      have he_adm : AdmissibleProjVPP e := by
        refine Or.inr ⟨⟨d', by omega⟩, ?_, ?_, ?_⟩
        · rw [Polynomial.leadingCoeff, he_deg, he_coeff (2 * d'), if_pos rfl]; exact hA_pos
        · intro h2
          have hd'ne : d' ≠ 0 := by omega
          rw [he_deg, he_coeff (2 * d' - 1), if_neg (by omega), if_pos ⟨hd'ne, rfl⟩]
          positivity
        · intro k hk
          rw [he_coeff k]
          have hne : k ≠ 2 * d' := by rcases hk with ⟨a, rfl⟩; omega
          rw [if_neg hne]
          split_ifs
          · exact ⟨(B : ℤ), by ring⟩
          · exact dvd_zero 2
      have he_res : ResolutionProjVPP e :=
        ih d' (by omega) e he_adm he_ne he_deg
      let z : Polynomial ℤ := δ + e
      have hz_top : 0 < z.coeff (2 * d') := by
        change 0 < (δ + e).coeff (2 * d')
        rw [Polynomial.coeff_add, he_coeff (2 * d'), if_pos rfl]
        exact hδA_pos
      have hz_deg : z.natDegree = 2 * d' := by
        apply natDegree_eq_of_coeff_top (ne_of_gt hz_top)
        intro j hj
        change (δ + e).coeff j = 0
        rw [Polynomial.coeff_add, hδ_van j hj, he_coeff j, if_neg (by omega), if_neg (by omega),
          add_zero]
      have hz_ne : z ≠ 0 := ne_zero_of_coeff_ne_zero (ne_of_gt hz_top)
      have hz_adm : AdmissibleProjVPP z := by
        refine Or.inr ⟨⟨d', by omega⟩, ?_, ?_, ?_⟩
        · rw [Polynomial.leadingCoeff, hz_deg]; exact hz_top
        · intro h2
          have hd'ne : d' ≠ 0 := by omega
          rw [hz_deg]
          change 0 ≤ (δ + e).coeff (2 * d' - 1)
          rw [Polynomial.coeff_add, he_coeff (2 * d' - 1), if_neg (by omega), if_pos ⟨hd'ne, rfl⟩]
          have hB_ge : -δ.coeff (2 * d' - 1) ≤ (B : ℤ) := by
            simp only [B, hd'ne, ↓reduceIte]
            exact Int.self_le_toNat _
          omega
        · intro k hk
          change 2 ∣ (δ + e).coeff k
          rw [Polynomial.coeff_add]
          exact dvd_add (hδ_odd k hk) (even_coeff_of_admissible he_adm hk)
      have hz_res : ResolutionProjVPP z :=
        ih d' (by omega) z hz_adm hz_ne hz_deg
      have hp_eq : p = s - e + z := by
        simp only [z, δ]
        ring
      rw [hp_eq]
      exact ResolutionProjVPP.resolve hs he_res hz_res
        (Or.inr (by omega)) (Or.inr (by omega))

private lemma admissible_imp_resolution {p : Polynomial ℤ} (hp : AdmissibleProjVPP p) :
    ResolutionProjVPP p := by
  by_cases hp0 : p = 0
  · subst hp0; exact ResolutionProjVPP.zero
  · rcases even_natDegree_of_admissible hp with ⟨d, hd⟩
    exact admissible_imp_resolution_by_dim d p hp hp0 (by omega)

/-! ### Part 2: Smooth positivity vs negative evaluations with vanishing odd coefficients -/

private lemma smooth_eval_one_pos {d : ℕ} {p : Polynomial ℤ} (hs : IsSmoothProjPoincare d p) :
    0 < p.eval 1 := by
  rcases hs with ⟨_, _, hnonneg, hpos, _, _, _⟩
  rw [Polynomial.eval_eq_sum_range]
  have h0 : 0 < p.coeff 0 := by simpa using hpos 0 (Nat.zero_le d)
  have hle : p.coeff 0 * (1 : ℤ) ^ 0 ≤
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (1 : ℤ) ^ i := by
    apply Finset.single_le_sum (f := fun i => p.coeff i * (1 : ℤ) ^ i)
    · intro i _
      simpa using hnonneg i
    · exact Finset.mem_range.mpr (Nat.succ_pos _)
  simp only [pow_zero, mul_one] at hle
  linarith

private lemma three_nodal_rational_curve :
    ConstructedProjVPP (Polynomial.X ^ 2 - 2) ∧
      (∀ k : ℕ, Odd k → (Polynomial.X ^ 2 - 2 : Polynomial ℤ).coeff k = 0) ∧
      (Polynomial.X ^ 2 - 2 : Polynomial ℤ).eval 1 = -1 := by
  have h0 : ConstructedProjVPP (curvePoly 0) := ConstructedProjVPP.smoothCurve 0
  have hsub3 : ConstructedProjVPP (curvePoly 0 - Polynomial.C (3 : ℤ)) :=
    constructed_sub_nat_const 3 h0 (by rw [curvePoly_natDegree])
  have heq : curvePoly 0 - Polynomial.C (3 : ℤ) = Polynomial.X ^ 2 - 2 := by
    unfold curvePoly
    simp
    ring
  rw [heq] at hsub3
  refine ⟨hsub3, ?_, ?_⟩
  · intro k hk
    have hk0 : k ≠ 0 := by rcases hk with ⟨a, rfl⟩; omega
    have hk2 : k ≠ 2 := by rcases hk with ⟨a, rfl⟩; omega
    have h2 : (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) := by simp
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, h2, Polynomial.coeff_C,
      if_neg hk2, if_neg hk0, sub_zero]
  · simp

private lemma arbitrary_eval_one_odd_vanish (d : ℕ) (hd : 1 ≤ d) (m : ℤ) :
    ∃ p : Polynomial ℤ, ConstructedProjVPP p ∧ p.natDegree = 2 * d ∧ p.leadingCoeff = 1 ∧
      (∀ k : ℕ, Odd k → p.coeff k = 0) ∧ p.eval 1 = m := by
  let p : Polynomial ℤ := Polynomial.C (m - 1) + Polynomial.X ^ (2 * d)
  have hcoeff : ∀ j : ℕ, p.coeff j =
      if j = 0 then m - 1 else if j = 2 * d then 1 else 0 := by
    intro j
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X_pow]
    split_ifs <;> omega
  have hdeg : p.natDegree = 2 * d := by
    apply natDegree_eq_of_coeff_top
    · rw [hcoeff (2 * d), if_neg (by omega), if_pos rfl]; norm_num
    · intro j hj; rw [hcoeff j, if_neg (by omega), if_neg (by omega)]
  have hlead : p.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff (2 * d), if_neg (by omega), if_pos rfl]
  have hodd : ∀ k : ℕ, Odd k → p.coeff k = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by rcases hk with ⟨a, rfl⟩; omega
    have hk2d : k ≠ 2 * d := by rcases hk with ⟨a, rfl⟩; omega
    rw [hcoeff k, if_neg hk0, if_neg hk2d]
  have hadm : AdmissibleProjVPP p := by
    refine Or.inr ⟨⟨d, by omega⟩, by rw [hlead]; norm_num, ?_, ?_⟩
    · intro _
      rw [hdeg, hodd (2 * d - 1) ⟨d - 1, by omega⟩]
    · intro k hk
      rw [hodd k hk]
      exact dvd_zero 2
  refine ⟨p, admissible_imp_constructed hadm, hdeg, hlead, hodd, ?_⟩
  simp [p]

private theorem main_proof :
    (∀ p : Polynomial ℤ, ConstructedProjVPP p ↔ AdmissibleProjVPP p) ∧
    (∀ p : Polynomial ℤ, ResolutionProjVPP p ↔ AdmissibleProjVPP p) ∧
    (∀ (d : ℕ) (p : Polynomial ℤ), IsSmoothProjPoincare d p → 0 < p.eval 1) ∧
    (ConstructedProjVPP (Polynomial.X ^ 2 - 2) ∧
      (∀ k : ℕ, Odd k → (Polynomial.X ^ 2 - 2 : Polynomial ℤ).coeff k = 0) ∧
      (Polynomial.X ^ 2 - 2 : Polynomial ℤ).eval 1 = -1) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (m : ℤ),
      ∃ p : Polynomial ℤ, ConstructedProjVPP p ∧ p.natDegree = 2 * d ∧ p.leadingCoeff = 1 ∧
        (∀ k : ℕ, Odd k → p.coeff k = 0) ∧ p.eval 1 = m) :=
  ⟨fun _ => ⟨constructed_imp_admissible, admissible_imp_constructed⟩,
   fun _ => ⟨resolution_imp_admissible, admissible_imp_resolution⟩,
   fun _ _ hs => smooth_eval_one_pos hs,
   three_nodal_rational_curve,
   arbitrary_eval_one_odd_vanish⟩

end Mo82594Proof

theorem OMA.solution : type_of% @OMA.S_mo_82594.main :=
  Mo82594Proof.main_proof
