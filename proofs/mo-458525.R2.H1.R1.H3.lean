import OMAReductions.R_mo_458525_R2_H1_R1

-- Step mo-458525.R2.H1.R1.H3: hypothesis H3 of reduction mo-458525.R2.H1.R1
-- Credit: @chenyangsu

open OMA.S_mo_458525

namespace OMA.H3Proof

/-! ### Part 1: Straight-line plane drawing -/

private noncomputable def pt (n : ℕ) (v : Fin (n + 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if v = 0 then ((n : ℝ) + 3) / 2 else (v.val : ℝ),
                  if v = 0 then (-1 : ℝ) else (v.val : ℝ) ^ 2]

private lemma pt_zero_fst (n : ℕ) : pt n 0 0 = ((n : ℝ) + 3) / 2 := by
  simp [pt]

private lemma pt_zero_snd (n : ℕ) : pt n 0 1 = -1 := by
  simp [pt]

private lemma pt_ne_zero_fst {n : ℕ} {v : Fin (n + 3)} (hv : v ≠ 0) :
    pt n v 0 = (v.val : ℝ) := by
  simp [pt, hv]

private lemma pt_ne_zero_snd {n : ℕ} {v : Fin (n + 3)} (hv : v ≠ 0) :
    pt n v 1 = (v.val : ℝ) ^ 2 := by
  simp [pt, hv]

private lemma pt_injective (n : ℕ) : Function.Injective (pt n) := by
  intro v w h
  by_cases hv : v = 0 <;> by_cases hw : w = 0
  · rw [hv, hw]
  · exfalso
    have h1 : pt n v 1 = pt n w 1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
    rw [hv, pt_zero_snd, pt_ne_zero_snd hw] at h1
    nlinarith
  · exfalso
    have h1 : pt n v 1 = pt n w 1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
    rw [hw, pt_zero_snd, pt_ne_zero_snd hv] at h1
    nlinarith
  · have h0 : pt n v 0 = pt n w 0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) h
    rw [pt_ne_zero_fst hv, pt_ne_zero_fst hw] at h0
    exact Fin.ext (Nat.cast_injective h0)

private def F (a b : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q 1 - (a + b) * q 0 + a * b

private lemma F_comb (a b t s : ℝ) (hts : t + s = 1) (u v : EuclideanSpace ℝ (Fin 2)) :
    F a b (t • u + s • v) = t * F a b u + s * F a b v := by
  simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : a * b = (t + s) * (a * b) := by rw [hts, one_mul]
  linarith

private lemma F_pt_ne_zero {n : ℕ} (a b : ℝ) {v : Fin (n + 3)} (hv : v ≠ 0) :
    F a b (pt n v) = ((v.val : ℝ) - a) * ((v.val : ℝ) - b) := by
  rw [F, pt_ne_zero_fst hv, pt_ne_zero_snd hv]
  ring

private lemma F_pt_zero_neg {n : ℕ} {a b : Fin (n + 3)} (ha : a ≠ 0) (hb : b ≠ 0) :
    F (a.val : ℝ) (b.val : ℝ) (pt n 0) < 0 := by
  rw [F, pt_zero_fst, pt_zero_snd]
  have ha1 : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha)
  have ha2 : (a.val : ℝ) ≤ (n : ℝ) + 2 := by
    have : a.val ≤ n + 2 := by omega
    exact_mod_cast this
  have hb1 : (1 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb)
  have hb2 : (b.val : ℝ) ≤ (n : ℝ) + 2 := by
    have : b.val ≤ n + 2 := by omega
    exact_mod_cast this
  have hident :
      -1 - ((a.val : ℝ) + (b.val : ℝ)) * (((n : ℝ) + 3) / 2) + (a.val : ℝ) * (b.val : ℝ) =
      -1 - ((a.val : ℝ) * ((n : ℝ) + 3 - (b.val : ℝ)) +
            (b.val : ℝ) * ((n : ℝ) + 3 - (a.val : ℝ))) / 2 := by ring
  rw [hident]
  nlinarith

private lemma pt_not_mem_openSegment_zero {n : ℕ} {b v : Fin (n + 3)} (hb : b ≠ 0) :
    pt n v ∉ openSegment ℝ (pt n 0) (pt n b) := by
  rintro ⟨t, s, ht, hs, hts, hq⟩
  have hF := congrArg (F (b.val : ℝ) (b.val : ℝ)) hq
  rw [F_comb _ _ _ _ hts, F_pt_ne_zero _ _ hb] at hF
  have h0neg : F (b.val : ℝ) (b.val : ℝ) (pt n 0) < 0 := F_pt_zero_neg hb hb
  by_cases hv : v = 0
  · rw [hv] at hF
    nlinarith
  · rw [F_pt_ne_zero _ _ hv] at hF
    nlinarith

private lemma pt_not_mem_openSegment_lt {n : ℕ} {a b v : Fin (n + 3)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a < b) :
    pt n v ∉ openSegment ℝ (pt n a) (pt n b) := by
  rintro ⟨t, s, ht, hs, hts, hq⟩
  have hF := congrArg (F (a.val : ℝ) (b.val : ℝ)) hq
  rw [F_comb _ _ _ _ hts, F_pt_ne_zero _ _ ha, F_pt_ne_zero _ _ hb] at hF
  by_cases hv : v = 0
  · rw [hv] at hF
    have h0neg : F (a.val : ℝ) (b.val : ℝ) (pt n 0) < 0 := F_pt_zero_neg ha hb
    nlinarith
  · rw [F_pt_ne_zero _ _ hv] at hF
    have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      pt_ne_zero_fst ha, pt_ne_zero_fst hb, pt_ne_zero_fst hv] at h0
    have habR : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hab)
    have hprod : ((v.val : ℝ) - (a.val : ℝ)) * ((v.val : ℝ) - (b.val : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h <;> nlinarith

private lemma pt_not_mem_openSegment {n : ℕ} {a b v : Fin (n + 3)} (hab : a ≠ b) :
    pt n v ∉ openSegment ℝ (pt n a) (pt n b) := by
  by_cases ha : a = 0
  · rw [ha]
    exact pt_not_mem_openSegment_zero (ha ▸ hab.symm)
  · by_cases hb : b = 0
    · rw [hb, openSegment_symm]
      exact pt_not_mem_openSegment_zero ha
    · rcases lt_or_gt_of_ne hab with h | h
      · exact pt_not_mem_openSegment_lt ha hb h
      · rw [openSegment_symm]
        exact pt_not_mem_openSegment_lt hb ha h

private lemma disjoint_nested {n : ℕ} {a b c d : Fin (n + 3)}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0)
    (hcd : c.val < d.val)
    (hac : a.val ≤ c.val) (hdb : d.val ≤ b.val)
    (hne : ¬ (a.val = c.val ∧ b.val = d.val)) :
    Disjoint (openSegment ℝ (pt n a) (pt n b)) (openSegment ℝ (pt n c) (pt n d)) := by
  rw [Set.disjoint_left]
  rintro q ⟨t1, s1, _, _, hts1, hq1⟩ ⟨t2, s2, ht2, hs2, hts2, hq2⟩
  have hF1 := congrArg (F (a.val : ℝ) (b.val : ℝ)) hq1
  have hF2 := congrArg (F (a.val : ℝ) (b.val : ℝ)) hq2
  rw [F_comb _ _ _ _ hts1, F_pt_ne_zero _ _ ha0, F_pt_ne_zero _ _ hb0] at hF1
  rw [F_comb _ _ _ _ hts2, F_pt_ne_zero _ _ hc0, F_pt_ne_zero _ _ hd0] at hF2
  have hca : (a.val : ℝ) ≤ (c.val : ℝ) := by exact_mod_cast hac
  have hcb : (c.val : ℝ) < (b.val : ℝ) := by exact_mod_cast (lt_of_lt_of_le hcd hdb)
  have hda : (a.val : ℝ) < (d.val : ℝ) := by exact_mod_cast (lt_of_le_of_lt hac hcd)
  have hdb' : (d.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hdb
  have hFc : ((c.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (b.val : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hca) (sub_nonpos.mpr hcb.le)
  have hFd : ((d.val : ℝ) - (a.val : ℝ)) * ((d.val : ℝ) - (b.val : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hda.le) (sub_nonpos.mpr hdb')
  have hF0 : F (a.val : ℝ) (b.val : ℝ) q = 0 := by linarith
  have hstrict : a.val < c.val ∨ d.val < b.val := by omega
  rcases hstrict with hlt | hlt
  · have hltR : (a.val : ℝ) < (c.val : ℝ) := by exact_mod_cast hlt
    have hFc_neg : ((c.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (b.val : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hltR) (sub_neg.mpr hcb)
    have h1 : t2 * (((c.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (b.val : ℝ))) < 0 :=
      mul_neg_of_pos_of_neg ht2 hFc_neg
    have h2 : s2 * (((d.val : ℝ) - (a.val : ℝ)) * ((d.val : ℝ) - (b.val : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs2.le hFd
    linarith
  · have hltR : (d.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hlt
    have hFd_neg : ((d.val : ℝ) - (a.val : ℝ)) * ((d.val : ℝ) - (b.val : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hda) (sub_neg.mpr hltR)
    have h1 : t2 * (((c.val : ℝ) - (a.val : ℝ)) * ((c.val : ℝ) - (b.val : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht2.le hFc
    have h2 : s2 * (((d.val : ℝ) - (a.val : ℝ)) * ((d.val : ℝ) - (b.val : ℝ))) < 0 :=
      mul_neg_of_pos_of_neg hs2 hFd_neg
    linarith

private lemma disjoint_openSegment_ordered {n : ℕ} {G : SimpleGraph (Fin (n + 3))}
    (hnc : ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d)
    {a b c d : Fin (n + 3)} (hab : a < b) (hcd : c < d)
    (hadj1 : G.Adj a b) (hadj2 : G.Adj c d) (hne : ¬ (a = c ∧ b = d)) :
    Disjoint (openSegment ℝ (pt n a) (pt n b)) (openSegment ℝ (pt n c) (pt n d)) := by
  have hb0 : b ≠ 0 := by
    intro h; rw [h] at hab; exact Nat.not_lt_zero _ (Fin.lt_def.mp hab)
  have hd0 : d ≠ 0 := by
    intro h; rw [h] at hcd; exact Nat.not_lt_zero _ (Fin.lt_def.mp hcd)
  by_cases ha0 : a = 0
  · rw [Set.disjoint_left]
    rintro q ⟨t1, s1, ht1, hs1, hts1, hq1⟩ ⟨t2, s2, ht2, hs2, hts2, hq2⟩
    by_cases hc0 : c = 0
    · have hbd : b ≠ d := fun h => hne ⟨ha0.trans hc0.symm, h⟩
      rw [ha0] at hq1
      rw [hc0] at hq2
      have hF1 := congrArg (F (b.val : ℝ) (d.val : ℝ)) hq1
      have hF2 := congrArg (F (b.val : ℝ) (d.val : ℝ)) hq2
      rw [F_comb _ _ _ _ hts1, F_pt_ne_zero _ _ hb0] at hF1
      rw [F_comb _ _ _ _ hts2, F_pt_ne_zero _ _ hd0] at hF2
      have h0neg : F (b.val : ℝ) (d.val : ℝ) (pt n 0) < 0 := F_pt_zero_neg hb0 hd0
      have ht_eq : t1 = t2 := by nlinarith
      have hs_eq : s1 = s2 := by linarith
      have hx1 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) => r 0) hq1
      have hx2 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) => r 0) hq2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        pt_ne_zero_fst hb0, pt_ne_zero_fst hd0] at hx1 hx2
      rw [ht_eq, hs_eq] at hx1
      have hbdR : (b.val : ℝ) = (d.val : ℝ) := by nlinarith
      exact hbd (Fin.ext (Nat.cast_injective hbdR))
    · rw [ha0] at hq1
      have hF1 := congrArg (F (b.val : ℝ) (b.val : ℝ)) hq1
      have hF2 := congrArg (F (b.val : ℝ) (b.val : ℝ)) hq2
      rw [F_comb _ _ _ _ hts1, F_pt_ne_zero _ _ hb0] at hF1
      rw [F_comb _ _ _ _ hts2, F_pt_ne_zero _ _ hc0, F_pt_ne_zero _ _ hd0] at hF2
      have h0neg : F (b.val : ℝ) (b.val : ℝ) (pt n 0) < 0 := F_pt_zero_neg hb0 hb0
      nlinarith [sq_nonneg ((c.val : ℝ) - (b.val : ℝ)), sq_nonneg ((d.val : ℝ) - (b.val : ℝ))]
  · by_cases hc0 : c = 0
    · rw [Set.disjoint_left]
      rintro q ⟨t1, s1, ht1, hs1, hts1, hq1⟩ ⟨t2, s2, ht2, hs2, hts2, hq2⟩
      rw [hc0] at hq2
      have hF1 := congrArg (F (d.val : ℝ) (d.val : ℝ)) hq1
      have hF2 := congrArg (F (d.val : ℝ) (d.val : ℝ)) hq2
      rw [F_comb _ _ _ _ hts1, F_pt_ne_zero _ _ ha0, F_pt_ne_zero _ _ hb0] at hF1
      rw [F_comb _ _ _ _ hts2, F_pt_ne_zero _ _ hd0] at hF2
      have h0neg : F (d.val : ℝ) (d.val : ℝ) (pt n 0) < 0 := F_pt_zero_neg hd0 hd0
      nlinarith [sq_nonneg ((a.val : ℝ) - (d.val : ℝ)), sq_nonneg ((b.val : ℝ) - (d.val : ℝ))]
    · have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
      have hc_pos : 0 < c.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hc0)
      have hab_val : a.val < b.val := Fin.lt_def.mp hab
      have hcd_val : c.val < d.val := Fin.lt_def.mp hcd
      have hne_val : ¬ (a.val = c.val ∧ b.val = d.val) :=
        fun ⟨h1, h2⟩ => hne ⟨Fin.ext h1, Fin.ext h2⟩
      by_cases hbc : b.val ≤ c.val
      · rw [Set.disjoint_left]
        rintro q ⟨t1, s1, ht1, hs1, hts1, hq1⟩ ⟨t2, s2, ht2, hs2, hts2, hq2⟩
        have hx1 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) => r 0) hq1
        have hx2 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) => r 0) hq2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          pt_ne_zero_fst ha0, pt_ne_zero_fst hb0, pt_ne_zero_fst hc0, pt_ne_zero_fst hd0] at hx1 hx2
        have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab_val
        have : (b.val : ℝ) ≤ (c.val : ℝ) := by exact_mod_cast hbc
        have : (c.val : ℝ) < (d.val : ℝ) := by exact_mod_cast hcd_val
        nlinarith
      · by_cases hda : d.val ≤ a.val
        · rw [Set.disjoint_left]
          rintro q ⟨t1, s1, ht1, hs1, hts1, hq1⟩ ⟨t2, s2, ht2, hs2, hts2, hq2⟩
          have hx1 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) => r 0) hq1
          have hx2 := congrArg (fun r : EuclideanSpace ℝ (Fin 2) => r 0) hq2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            pt_ne_zero_fst ha0, pt_ne_zero_fst hb0, pt_ne_zero_fst hc0, pt_ne_zero_fst hd0] at hx1 hx2
          have : (c.val : ℝ) < (d.val : ℝ) := by exact_mod_cast hcd_val
          have : (d.val : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hda
          have : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab_val
          nlinarith
        · by_cases hnest1 : a.val ≤ c.val ∧ d.val ≤ b.val
          · exact disjoint_nested ha0 hb0 hc0 hd0 hcd_val hnest1.1 hnest1.2 hne_val
          · by_cases hnest2 : c.val ≤ a.val ∧ b.val ≤ d.val
            · exact (disjoint_nested hc0 hd0 ha0 hb0 hab_val hnest2.1 hnest2.2
                (fun ⟨h1, h2⟩ => hne_val ⟨h1.symm, h2.symm⟩)).symm
            · exfalso
              have hcross : (a.val < c.val ∧ c.val < b.val ∧ b.val < d.val) ∨
                            (c.val < a.val ∧ a.val < d.val ∧ d.val < b.val) := by omega
              rcases hcross with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · exact hnc a c b d ha_pos (Fin.lt_def.mpr h1) (Fin.lt_def.mpr h2) (Fin.lt_def.mpr h3)
                  hadj1 hadj2
              · exact hnc c a d b hc_pos (Fin.lt_def.mpr h1) (Fin.lt_def.mpr h2) (Fin.lt_def.mpr h3)
                  hadj2 hadj1

private theorem hasPlaneDrawing_of_noncrossing {n : ℕ} {G : SimpleGraph (Fin (n + 3))}
    (hnc : ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d) :
    HasPlaneDrawing G := by
  refine ⟨⟨pt n, pt_injective n⟩, ?_, ?_⟩
  · intro a b v hab
    exact pt_not_mem_openSegment hab.ne
  · intro a b c d hab hcd hne
    dsimp only [Function.Embedding.coeFn_mk]
    rcases lt_or_gt_of_ne hab.ne with h1 | h1 <;> rcases lt_or_gt_of_ne hcd.ne with h2 | h2
    · exact disjoint_openSegment_ordered hnc h1 h2 hab hcd (fun ⟨e1, e2⟩ => hne (Or.inl ⟨e1, e2⟩))
    · rw [openSegment_symm ℝ (pt n c) (pt n d)]
      exact disjoint_openSegment_ordered hnc h1 h2 hab hcd.symm (fun ⟨e1, e2⟩ => hne (Or.inr ⟨e1, e2⟩))
    · rw [openSegment_symm ℝ (pt n a) (pt n b)]
      exact disjoint_openSegment_ordered hnc h1 h2 hab.symm hcd (fun ⟨e1, e2⟩ => hne (Or.inr ⟨e2, e1⟩))
    · rw [openSegment_symm ℝ (pt n a) (pt n b), openSegment_symm ℝ (pt n c) (pt n d)]
      exact disjoint_openSegment_ordered hnc h1 h2 hab.symm hcd.symm
        (fun ⟨e1, e2⟩ => hne (Or.inl ⟨e2, e1⟩))

/-! ### Part 2: 3-connectivity -/

private lemma reach_interval {n : ℕ} {G : SimpleGraph (Fin (n + 3))}
    (hside : ∀ a b : Fin (n + 3), 0 < a.val → b.val = a.val + 1 → G.Adj a b)
    (S : Finset (Fin (n + 3))) :
    ∀ d : ℕ, ∀ a b : Fin (n + 3), b.val - a.val = d → 0 < a.val → a.val ≤ b.val →
      (∀ k : Fin (n + 3), a.val ≤ k.val → k.val ≤ b.val → k ∉ S) →
      ∀ (ha : a ∈ (S : Set (Fin (n + 3)))ᶜ) (hb : b ∈ (S : Set (Fin (n + 3)))ᶜ),
        (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro d
  induction d with
  | zero =>
    intro a b hd _ hab _ ha hb
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro a b hd ha0 hab hclear ha hb
    let a' : Fin (n + 3) := ⟨a.val + 1, by omega⟩
    have ha' : a' ∈ (S : Set (Fin (n + 3)))ᶜ :=
      hclear a' (by simp [a']) (by simp [a']; omega)
    have hadj : (G.induce (S : Set (Fin (n + 3)))ᶜ).Adj ⟨a, ha⟩ ⟨a', ha'⟩ :=
      hside a a' ha0 rfl
    have hrest := ih a' b (by simp [a']; omega) (by simp [a']) (by simp [a']; omega)
      (fun k hk1 hk2 => hclear k (by simp only [a'] at hk1; omega) hk2) ha' hb
    exact hadj.reachable.trans hrest

private lemma reach_interval_bi {n : ℕ} {G : SimpleGraph (Fin (n + 3))}
    (hside : ∀ a b : Fin (n + 3), 0 < a.val → b.val = a.val + 1 → G.Adj a b)
    (S : Finset (Fin (n + 3))) {a b : Fin (n + 3)}
    (ha0 : 0 < a.val) (hb0 : 0 < b.val)
    (hclear : ∀ k : Fin (n + 3), min a.val b.val ≤ k.val → k.val ≤ max a.val b.val → k ∉ S)
    (ha : a ∈ (S : Set (Fin (n + 3)))ᶜ) (hb : b ∈ (S : Set (Fin (n + 3)))ᶜ) :
    (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases le_total a.val b.val with h | h
  · exact reach_interval hside S (b.val - a.val) a b rfl ha0 h
      (fun k hk1 hk2 => hclear k (by omega) (by omega)) ha hb
  · exact (reach_interval hside S (a.val - b.val) b a rfl hb0 h
      (fun k hk1 hk2 => hclear k (by omega) (by omega)) hb ha).symm

private lemma fin_one_val {n : ℕ} (hn : 1 ≤ n) : (1 : Fin (n + 3)).val = 1 := by
  change 1 % (n + 3) = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma reach_wrap {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin (n + 3))}
    (hside : ∀ a b : Fin (n + 3), 0 < a.val → b.val = a.val + 1 → G.Adj a b)
    (hbase : G.Adj 1 (Fin.last (n + 2)))
    (S : Finset (Fin (n + 3))) {a b : Fin (n + 3)}
    (ha0 : 0 < a.val) (hb0 : 0 < b.val)
    (hclear1 : ∀ k : Fin (n + 3), 0 < k.val → k.val ≤ a.val → k ∉ S)
    (hclear2 : ∀ k : Fin (n + 3), b.val ≤ k.val → k ∉ S)
    (ha : a ∈ (S : Set (Fin (n + 3)))ᶜ) (hb : b ∈ (S : Set (Fin (n + 3)))ᶜ) :
    (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  have h1val : (1 : Fin (n + 3)).val = 1 := fin_one_val hn
  have h1S : (1 : Fin (n + 3)) ∈ (S : Set (Fin (n + 3)))ᶜ :=
    hclear1 1 (by omega) (by omega)
  have hlastS : Fin.last (n + 2) ∈ (S : Set (Fin (n + 3)))ᶜ :=
    hclear2 (Fin.last (n + 2)) (by simp; omega)
  have h1a : (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨1, h1S⟩ ⟨a, ha⟩ :=
    reach_interval hside S (a.val - 1) 1 a (by omega) (by omega) (by omega)
      (fun k hk1 hk2 => hclear1 k (by omega) hk2) h1S ha
  have hbase' : (G.induce (S : Set (Fin (n + 3)))ᶜ).Adj ⟨1, h1S⟩ ⟨Fin.last (n + 2), hlastS⟩ :=
    hbase
  have hblast : (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨b, hb⟩ ⟨Fin.last (n + 2), hlastS⟩ :=
    reach_interval hside S ((Fin.last (n + 2)).val - b.val) b (Fin.last (n + 2)) rfl hb0
      (by simp; omega) (fun k hk1 _ => hclear2 k hk1) hb hlastS
  exact h1a.symm.trans (hbase'.reachable.trans hblast.symm)

private lemma rim_connected_of_at_most_one_rim {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin (n + 3))}
    (hside : ∀ a b : Fin (n + 3), 0 < a.val → b.val = a.val + 1 → G.Adj a b)
    (hbase : G.Adj 1 (Fin.last (n + 2)))
    (S : Finset (Fin (n + 3)))
    (huniq : ∀ x ∈ S, ∀ y ∈ S, x ≠ 0 → y ≠ 0 → x = y)
    {a b : Fin (n + 3)} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : a ∈ (S : Set (Fin (n + 3)))ᶜ) (hb : b ∈ (S : Set (Fin (n + 3)))ᶜ) :
    (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  have aux : ∀ a b : Fin (n + 3), a ≠ 0 → b ≠ 0 → a.val ≤ b.val →
      ∀ (ha : a ∈ (S : Set (Fin (n + 3)))ᶜ) (hb : b ∈ (S : Set (Fin (n + 3)))ᶜ),
        (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha0 hb0 hab ha hb
    have ha_pos : 0 < a.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
    have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb0)
    by_cases hclear : ∀ k : Fin (n + 3), a.val ≤ k.val → k.val ≤ b.val → k ∉ S
    · exact reach_interval hside S (b.val - a.val) a b rfl ha_pos hab hclear ha hb
    · push Not at hclear
      obtain ⟨x, hax, hxb, hxS⟩ := hclear
      have hx0 : x ≠ 0 := fun h => by rw [h] at hax; exact Nat.not_lt_zero _ (lt_of_lt_of_le ha_pos hax)
      have hxa : x ≠ a := fun h => ha (h ▸ hxS)
      have hxb' : x ≠ b := fun h => hb (h ▸ hxS)
      have hax_lt : a.val < x.val := lt_of_le_of_ne hax (fun h => hxa (Fin.ext h.symm))
      have hxb_lt : x.val < b.val := lt_of_le_of_ne hxb (fun h => hxb' (Fin.ext h))
      refine reach_wrap hn hside hbase S ha_pos hb_pos ?_ ?_ ha hb
      · intro k hk0 hka hkS
        have hk_ne0 : k ≠ 0 := fun h => by rw [h] at hk0; exact Nat.lt_irrefl 0 hk0
        have := huniq k hkS x hxS hk_ne0 hx0
        omega
      · intro k hbk hkS
        have hk_ne0 : k ≠ 0 := fun h => by rw [h] at hbk; exact Nat.not_lt_zero _ (lt_of_lt_of_le hb_pos hbk)
        have := huniq k hkS x hxS hk_ne0 hx0
        omega
  rcases le_total a.val b.val with h | h
  · exact aux a b ha0 hb0 h ha hb
  · exact (aux b a hb0 ha0 h hb ha).symm

private lemma inner_arc_escape {n : ℕ} (G : SimpleGraph (Fin (n + 3)))
    (hnc : ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d)
    (d : ℕ) :
    ∀ l r : ℕ, r - l = d → 1 ≤ l → r ≤ n + 2 → l + 1 < r →
      (∀ x : Fin (n + 3), l < x.val → x.val < r →
        ∃ y : Fin (n + 3), G.Adj x y ∧ l ≤ y.val ∧ y.val ≤ r ∧
          (x.val + 1 < y.val ∨ y.val + 1 < x.val)) →
      False := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro l r hd hl1 hrn hlr hstep
    let x : Fin (n + 3) := ⟨l + 1, by omega⟩
    obtain ⟨y, hxy, hyl, hyr, hgap⟩ := hstep x (by simp [x]) (by simp [x]; omega)
    have hxy_lt : x.val + 1 < y.val := by
      rcases hgap with h | h
      · exact h
      · simp only [x] at h; omega
    apply ih (y.val - x.val) (by simp only [x] at *; omega) x.val y.val rfl
      (by simp [x]) (by omega) hxy_lt
    intro z hxz hzy
    obtain ⟨w, hzw, hwl, hwr, hwgap⟩ := hstep z (by simp only [x] at hxz; omega) (by omega)
    refine ⟨w, hzw, ?_, ?_, hwgap⟩
    · by_contra hlt
      push Not at hlt
      exact hnc w x z y (by omega) (Fin.lt_def.mpr hlt) (Fin.lt_def.mpr hxz) (Fin.lt_def.mpr hzy)
        hzw.symm hxy
    · by_contra hgt
      push Not at hgt
      exact hnc x z y w (by simp [x]) (Fin.lt_def.mpr hxz) (Fin.lt_def.mpr hzy)
        (Fin.lt_def.mpr hgt) hxy hzw

private def rot (n v : ℕ) (_hv : 2 ≤ v) (hvn : v ≤ n + 2) (i : Fin (n + 3)) : Fin (n + 3) :=
  if _ : i.val = 0 then 0
  else if _ : i.val + v - 1 ≤ n + 2 then ⟨i.val + v - 1, by omega⟩
  else ⟨i.val + v - 1 - (n + 2), by omega⟩

private lemma rot_pos {n v : ℕ} (hv : 2 ≤ v) (hvn : v ≤ n + 2) {i : Fin (n + 3)} (hi : 0 < i.val) :
    0 < (rot n v hv hvn i).val := by
  unfold rot
  have hi0 : i.val ≠ 0 := by omega
  simp only [hi0, ↓reduceDIte]
  split_ifs <;> dsimp <;> omega

private lemma rot_noncrossing {n v : ℕ} (hv : 2 ≤ v) (hvn : v ≤ n + 2)
    {G : SimpleGraph (Fin (n + 3))}
    (hnc : ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d) :
    ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d →
      (G.comap (rot n v hv hvn)).Adj a c → ¬ (G.comap (rot n v hv hvn)).Adj b d := by
  intro a b c d ha hab hbc hcd hac hbd
  change G.Adj (rot n v hv hvn a) (rot n v hv hvn c) at hac
  change G.Adj (rot n v hv hvn b) (rot n v hv hvn d) at hbd
  have hab' : a.val < b.val := Fin.lt_def.mp hab
  have hbc' : b.val < c.val := Fin.lt_def.mp hbc
  have hcd' : c.val < d.val := Fin.lt_def.mp hcd
  have hpa := rot_pos hv hvn ha
  have hpb := rot_pos hv hvn (by omega : 0 < b.val)
  have hpc := rot_pos hv hvn (by omega : 0 < c.val)
  have hpd := rot_pos hv hvn (by omega : 0 < d.val)
  have hval : ∀ x : Fin (n + 3), 0 < x.val →
      (x.val + v - 1 ≤ n + 2 → (rot n v hv hvn x).val = x.val + v - 1) ∧
      (¬ (x.val + v - 1 ≤ n + 2) → (rot n v hv hvn x).val = x.val + v - 1 - (n + 2)) := by
    intro x hx
    have hx0 : x.val ≠ 0 := by omega
    constructor <;> intro h <;> simp [rot, hx0, h]
  by_cases hd : d.val + v - 1 ≤ n + 2
  · have := (hval a ha).1 (by omega)
    have := (hval b (by omega)).1 (by omega)
    have := (hval c (by omega)).1 (by omega)
    have := (hval d (by omega)).1 hd
    exact hnc _ _ _ _ hpa (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
      (Fin.lt_def.mpr (by omega)) hac hbd
  · by_cases hc : c.val + v - 1 ≤ n + 2
    · have := (hval a ha).1 (by omega)
      have := (hval b (by omega)).1 (by omega)
      have := (hval c (by omega)).1 hc
      have := (hval d (by omega)).2 hd
      exact hnc _ _ _ _ hpd (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) hbd.symm hac
    · by_cases hb : b.val + v - 1 ≤ n + 2
      · have := (hval a ha).1 (by omega)
        have := (hval b (by omega)).1 hb
        have := (hval c (by omega)).2 hc
        have := (hval d (by omega)).2 hd
        exact hnc _ _ _ _ hpc (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega)) hac.symm hbd.symm
      · by_cases ha' : a.val + v - 1 ≤ n + 2
        · have := (hval a ha).1 ha'
          have := (hval b (by omega)).2 hb
          have := (hval c (by omega)).2 hc
          have := (hval d (by omega)).2 hd
          exact hnc _ _ _ _ hpb (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
            (Fin.lt_def.mpr (by omega)) hbd hac.symm
        · have := (hval a ha).2 ha'
          have := (hval b (by omega)).2 hb
          have := (hval c (by omega)).2 hc
          have := (hval d (by omega)).2 hd
          exact hnc _ _ _ _ hpa (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
            (Fin.lt_def.mpr (by omega)) hac hbd

private lemma rot_step_rim {n v : ℕ} (hn : 1 ≤ n) (hv : 2 ≤ v) (hvn : v ≤ n + 2)
    {i j : Fin (n + 3)} (hi : 0 < i.val) (hj : j.val = i.val + 1) :
    (rot n v hv hvn j).val = (rot n v hv hvn i).val + 1 ∨
    (rot n v hv hvn i = Fin.last (n + 2) ∧ rot n v hv hvn j = 1) := by
  have hi0 : i.val ≠ 0 := by omega
  have hj0 : j.val ≠ 0 := by omega
  have h1val : (1 : Fin (n + 3)).val = 1 := fin_one_val hn
  by_cases h1 : j.val + v - 1 ≤ n + 2
  · left
    have h2 : i.val + v - 1 ≤ n + 2 := by omega
    simp only [rot, hi0, hj0, h1, h2, ↓reduceDIte]
    omega
  · by_cases h2 : i.val + v - 1 ≤ n + 2
    · right
      have hi_eq : i.val + v - 1 = n + 2 := by omega
      constructor
      · apply Fin.ext
        simp only [rot, hi0, h2, ↓reduceDIte, Fin.val_last]
        exact hi_eq
      · apply Fin.ext
        simp only [rot, hj0, h1, ↓reduceDIte, h1val]
        omega
    · left
      simp only [rot, hi0, hj0, h1, h2, ↓reduceDIte]
      omega

private lemma outer_arc_escape {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin (n + 3))}
    (hnc : ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d)
    (hchord : ∀ a : Fin (n + 3), a ≠ 0 → ¬ G.Adj 0 a →
      ∃ b : Fin (n + 3), b ≠ 0 ∧ G.Adj a b ∧
        (a.val + 1 < b.val ∨ b.val + 1 < a.val) ∧
        ¬ ((a = 1 ∧ b = Fin.last (n + 2)) ∨ (b = 1 ∧ a = Fin.last (n + 2))))
    {u v : Fin (n + 3)} (hu0 : u ≠ 0) (huv : u < v)
    (hBne : ∃ z : Fin (n + 3), z ≠ 0 ∧ (z.val < u.val ∨ v.val < z.val))
    (hno0 : ∀ z : Fin (n + 3), z ≠ 0 → (z.val < u.val ∨ v.val < z.val) → ¬ G.Adj 0 z)
    (hnoA : ∀ x y : Fin (n + 3), x ≠ 0 → (x.val < u.val ∨ v.val < x.val) →
      u.val < y.val → y.val < v.val → ¬ G.Adj x y) :
    False := by
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu0)
  have huv_val : u.val < v.val := Fin.lt_def.mp huv
  have hv2 : 2 ≤ v.val := by omega
  have hvn : v.val ≤ n + 2 := by omega
  let R : ℕ := u.val + (n + 2) - v.val + 1
  have hR_le : R ≤ n + 2 := by omega
  have hR_gt : 1 + 1 < R := by
    obtain ⟨z, hz0, hz⟩ := hBne
    have hz_pos : 0 < z.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hz0)
    omega
  apply inner_arc_escape (G.comap (rot n v.val hv2 hvn)) (rot_noncrossing hv2 hvn hnc)
    (R - 1) 1 R rfl le_rfl hR_le hR_gt
  intro i hi1 hiR
  let x := rot n v.val hv2 hvn i
  have hx_pos : 0 < x.val := rot_pos hv2 hvn (by omega)
  have hx0 : x ≠ 0 := by intro h; rw [h] at hx_pos; exact Nat.lt_irrefl 0 hx_pos
  have hxB : x.val < u.val ∨ v.val < x.val := by
    have hi0 : i.val ≠ 0 := by omega
    by_cases h1 : i.val + v.val - 1 ≤ n + 2
    · right
      have : x.val = i.val + v.val - 1 := by simp [x, rot, hi0, h1]
      omega
    · left
      have : x.val = i.val + v.val - 1 - (n + 2) := by simp [x, rot, hi0, h1]
      omega
  obtain ⟨y, hy0, hxy, hgap, hnotbase⟩ := hchord x hx0 (hno0 x hx0 hxB)
  have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0)
  have hy_notA : y.val ≤ u.val ∨ v.val ≤ y.val := by
    by_contra h
    push Not at h
    exact hnoA x y hx0 hxB h.1 h.2 hxy
  let j : Fin (n + 3) :=
    if hvy : v.val ≤ y.val then ⟨y.val - v.val + 1, by omega⟩
    else ⟨y.val + (n + 2) - v.val + 1, by omega⟩
  have hrotj : rot n v.val hv2 hvn j = y := by
    apply Fin.ext
    by_cases hvy : v.val ≤ y.val
    · have hj_val : j.val = y.val - v.val + 1 := by simp [j, hvy]
      have hj0 : j.val ≠ 0 := by omega
      have hle : j.val + v.val - 1 ≤ n + 2 := by omega
      simp only [rot, hj0, hle, ↓reduceDIte]
      omega
    · have hj_val : j.val = y.val + (n + 2) - v.val + 1 := by simp [j, hvy]
      have hj0 : j.val ≠ 0 := by omega
      have hgt : ¬ (j.val + v.val - 1 ≤ n + 2) := by omega
      simp only [rot, hj0, hgt, ↓reduceDIte]
      omega
  have hj1 : 1 ≤ j.val := by
    dsimp [j]; split_ifs <;> dsimp <;> omega
  have hjR : j.val ≤ R := by
    dsimp [j]; split_ifs <;> dsimp <;> omega
  have hadj' : (G.comap (rot n v.val hv2 hvn)).Adj i j := by
    change G.Adj x (rot n v.val hv2 hvn j)
    rw [hrotj]
    exact hxy
  refine ⟨j, hadj', hj1, hjR, ?_⟩
  have hij_ne : i.val ≠ j.val := fun h => hadj'.ne (Fin.ext h)
  have hnot_succ1 : j.val ≠ i.val + 1 := by
    intro h
    rcases rot_step_rim hn hv2 hvn (by omega : 0 < i.val) h with hstep | ⟨hxL, hy1⟩
    · rw [hrotj] at hstep
      change y.val = x.val + 1 at hstep
      omega
    · rw [hrotj] at hy1
      exact hnotbase (Or.inr ⟨hy1, hxL⟩)
  have hnot_succ2 : i.val ≠ j.val + 1 := by
    intro h
    rcases rot_step_rim hn hv2 hvn (by omega : 0 < j.val) h with hstep | ⟨hyL, hx1⟩
    · rw [hrotj] at hstep
      change x.val = y.val + 1 at hstep
      omega
    · rw [hrotj] at hyL
      exact hnotbase (Or.inl ⟨hx1, hyL⟩)
  omega

private lemma exists_neighbor_outside {n : ℕ} {G : SimpleGraph (Fin (n + 3))}
    (hdeg : (G.neighborSet 0).ncard ≥ 3) {S : Finset (Fin (n + 3))} (hS : S.card < 3) :
    ∃ w : Fin (n + 3), G.Adj 0 w ∧ w ∉ S := by
  by_contra h
  push Not at h
  have hsub : G.neighborSet 0 ⊆ (S : Set (Fin (n + 3))) := fun w hw => h w hw
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  omega

private lemma connected_of_two_rim {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin (n + 3))}
    (hside : ∀ a b : Fin (n + 3), 0 < a.val → b.val = a.val + 1 → G.Adj a b)
    (hbase : G.Adj 1 (Fin.last (n + 2)))
    (hnc : ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d)
    (hdeg : (G.neighborSet 0).ncard ≥ 3)
    (hchord : ∀ a : Fin (n + 3), a ≠ 0 → ¬ G.Adj 0 a →
      ∃ b : Fin (n + 3), b ≠ 0 ∧ G.Adj a b ∧
        (a.val + 1 < b.val ∨ b.val + 1 < a.val) ∧
        ¬ ((a = 1 ∧ b = Fin.last (n + 2)) ∨ (b = 1 ∧ a = Fin.last (n + 2))))
    {u v : Fin (n + 3)} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u < v) :
    (G.induce (({u, v} : Finset (Fin (n + 3))) : Set (Fin (n + 3)))ᶜ).Connected := by
  let S : Finset (Fin (n + 3)) := {u, v}
  have hS0 : (0 : Fin (n + 3)) ∈ (S : Set (Fin (n + 3)))ᶜ := by
    simp [S, hu0.symm, hv0.symm]
  have huv_val : u.val < v.val := Fin.lt_def.mp huv
  have hScard : S.card < 3 := by
    have : S.card ≤ 2 := Finset.card_le_two
    omega
  have hA_conn : ∀ x y : Fin (n + 3), u.val < x.val → x.val < v.val →
      u.val < y.val → y.val < v.val →
      ∀ (hx : x ∈ (S : Set (Fin (n + 3)))ᶜ) (hy : y ∈ (S : Set (Fin (n + 3)))ᶜ),
        (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxu hxv hyu hyv hx hy
    refine reach_interval_bi hside S (by omega) (by omega) ?_ hx hy
    intro k hk1 hk2 hkS
    have : k = u ∨ k = v := by simpa [S] using hkS
    rcases this with rfl | rfl <;> omega
  have hB_conn : ∀ x y : Fin (n + 3), x ≠ 0 → (x.val < u.val ∨ v.val < x.val) →
      y ≠ 0 → (y.val < u.val ∨ v.val < y.val) →
      ∀ (hx : x ∈ (S : Set (Fin (n + 3)))ᶜ) (hy : y ∈ (S : Set (Fin (n + 3)))ᶜ),
        (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx0 hxB hy0 hyB hx hy
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx0)
    have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy0)
    rcases hxB with hxu | hxv <;> rcases hyB with hyu | hyv
    · refine reach_interval_bi hside S hx_pos hy_pos ?_ hx hy
      intro k hk1 hk2 hkS
      have : k = u ∨ k = v := by simpa [S] using hkS
      rcases this with rfl | rfl <;> omega
    · refine reach_wrap hn hside hbase S hx_pos hy_pos ?_ ?_ hx hy
      · intro k _ hkx hkS
        have : k = u ∨ k = v := by simpa [S] using hkS
        rcases this with rfl | rfl <;> omega
      · intro k hyk hkS
        have : k = u ∨ k = v := by simpa [S] using hkS
        rcases this with rfl | rfl <;> omega
    · refine (reach_wrap hn hside hbase S hy_pos hx_pos ?_ ?_ hy hx).symm
      · intro k _ hky hkS
        have : k = u ∨ k = v := by simpa [S] using hkS
        rcases this with rfl | rfl <;> omega
      · intro k hxk hkS
        have : k = u ∨ k = v := by simpa [S] using hkS
        rcases this with rfl | rfl <;> omega
    · refine reach_interval_bi hside S hx_pos hy_pos ?_ hx hy
      intro k hk1 hk2 hkS
      have : k = u ∨ k = v := by simpa [S] using hkS
      rcases this with rfl | rfl <;> omega
  have hA_escape : (∃ z : Fin (n + 3), u.val < z.val ∧ z.val < v.val) →
      (∀ z : Fin (n + 3), u.val < z.val → z.val < v.val → ¬ G.Adj 0 z) →
      ∃ x y : Fin (n + 3), u.val < x.val ∧ x.val < v.val ∧
        y ≠ 0 ∧ (y.val < u.val ∨ v.val < y.val) ∧ G.Adj x y := by
    intro ⟨z, hzu, hzv⟩ hno0
    by_contra hnoB
    push Not at hnoB
    have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hu0)
    apply inner_arc_escape G hnc (v.val - u.val) u.val v.val rfl
      (by omega) (by omega) (by omega)
    intro x hxu hxv
    have hx0 : x ≠ 0 := by intro h; rw [h] at hxu; exact Nat.not_lt_zero _ (lt_of_lt_of_le hu_pos hxu.le)
    obtain ⟨y, hy0, hxy, hgap, _⟩ := hchord x hx0 (hno0 x hxu hxv)
    have hyl : u.val ≤ y.val := by
      by_contra hlt; push Not at hlt
      exact hnoB x y hxu hxv hy0 (Or.inl hlt) hxy
    have hyr : y.val ≤ v.val := by
      by_contra hgt; push Not at hgt
      exact hnoB x y hxu hxv hy0 (Or.inr hgt) hxy
    exact ⟨y, hxy, hyl, hyr, hgap⟩
  have hB_escape : (∃ z : Fin (n + 3), z ≠ 0 ∧ (z.val < u.val ∨ v.val < z.val)) →
      (∀ z : Fin (n + 3), z ≠ 0 → (z.val < u.val ∨ v.val < z.val) → ¬ G.Adj 0 z) →
      ∃ x y : Fin (n + 3), x ≠ 0 ∧ (x.val < u.val ∨ v.val < x.val) ∧
        u.val < y.val ∧ y.val < v.val ∧ G.Adj x y := by
    intro hBne hno0
    by_contra hnoA
    push Not at hnoA
    exact outer_arc_escape hn hnc hchord hu0 huv hBne hno0 hnoA
  obtain ⟨w0, hw0_adj, hw0_notS⟩ := exists_neighbor_outside hdeg hScard
  have hw0_ne0 : w0 ≠ 0 := hw0_adj.ne.symm
  have hw0_ne_u : w0 ≠ u := fun h => hw0_notS (by simp [S, h])
  have hw0_ne_v : w0 ≠ v := fun h => hw0_notS (by simp [S, h])
  have hw0_mem : w0 ∈ (S : Set (Fin (n + 3)))ᶜ := hw0_notS
  have h0w0 : (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨0, hS0⟩ ⟨w0, hw0_mem⟩ :=
    SimpleGraph.Adj.reachable hw0_adj
  have hreach0 : ∀ z : ↑((S : Set (Fin (n + 3)))ᶜ),
      (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨0, hS0⟩ z := by
    rintro ⟨z, hz⟩
    by_cases hz0 : z = 0
    · subst hz0; exact SimpleGraph.Reachable.refl _
    · have hzu : z ≠ u := fun h => hz (by simp [S, h])
      have hzv : z ≠ v := fun h => hz (by simp [S, h])
      have hw0_split : (u.val < w0.val ∧ w0.val < v.val) ∨ (w0.val < u.val ∨ v.val < w0.val) := by
        have := Fin.val_ne_of_ne hw0_ne_u
        have := Fin.val_ne_of_ne hw0_ne_v
        omega
      have hz_split : (u.val < z.val ∧ z.val < v.val) ∨ (z.val < u.val ∨ v.val < z.val) := by
        have := Fin.val_ne_of_ne hzu
        have := Fin.val_ne_of_ne hzv
        omega
      rcases hw0_split with ⟨hw0u, hw0v⟩ | hw0B
      · rcases hz_split with ⟨hzu', hzv'⟩ | hzB
        · exact h0w0.trans (hA_conn w0 z hw0u hw0v hzu' hzv' hw0_mem hz)
        · by_cases hB0 : ∃ w1 : Fin (n + 3), w1 ≠ 0 ∧ (w1.val < u.val ∨ v.val < w1.val) ∧ G.Adj 0 w1
          · obtain ⟨w1, hw1_ne0, hw1B, hw1_adj⟩ := hB0
            have hw1S : w1 ∈ (S : Set (Fin (n + 3)))ᶜ := by
              intro h
              have : w1 = u ∨ w1 = v := by simpa [S] using h
              rcases this with rfl | rfl <;> omega
            have h0w1 : (G.induce (S : Set (Fin (n + 3)))ᶜ).Adj ⟨0, hS0⟩ ⟨w1, hw1S⟩ := hw1_adj
            exact h0w1.reachable.trans
              (hB_conn w1 z hw1_ne0 hw1B hz0 hzB hw1S hz)
          · push Not at hB0
            obtain ⟨x, y, hx0, hxB, hyu, hyv, hxy⟩ := hB_escape ⟨z, hz0, hzB⟩ hB0
            have hxS : x ∈ (S : Set (Fin (n + 3)))ᶜ := by
              intro h
              have : x = u ∨ x = v := by simpa [S] using h
              rcases this with rfl | rfl <;> omega
            have hyS : y ∈ (S : Set (Fin (n + 3)))ᶜ := by
              intro h
              have : y = u ∨ y = v := by simpa [S] using h
              rcases this with rfl | rfl <;> omega
            have h0y := h0w0.trans (hA_conn w0 y hw0u hw0v hyu hyv hw0_mem hyS)
            have hyx : (G.induce (S : Set (Fin (n + 3)))ᶜ).Adj ⟨y, hyS⟩ ⟨x, hxS⟩ := hxy.symm
            exact h0y.trans (hyx.reachable.trans (hB_conn x z hx0 hxB hz0 hzB hxS hz))
      · rcases hz_split with ⟨hzu', hzv'⟩ | hzB
        · by_cases hA0 : ∃ w1 : Fin (n + 3), u.val < w1.val ∧ w1.val < v.val ∧ G.Adj 0 w1
          · obtain ⟨w1, hw1u, hw1v, hw1_adj⟩ := hA0
            have hw1S : w1 ∈ (S : Set (Fin (n + 3)))ᶜ := by
              intro h
              have : w1 = u ∨ w1 = v := by simpa [S] using h
              rcases this with rfl | rfl <;> omega
            have h0w1 : (G.induce (S : Set (Fin (n + 3)))ᶜ).Adj ⟨0, hS0⟩ ⟨w1, hw1S⟩ := hw1_adj
            exact h0w1.reachable.trans
              (hA_conn w1 z hw1u hw1v hzu' hzv' hw1S hz)
          · push Not at hA0
            obtain ⟨x, y, hxu, hxv, hy0, hyB, hxy⟩ := hA_escape ⟨z, hzu', hzv'⟩ hA0
            have hxS : x ∈ (S : Set (Fin (n + 3)))ᶜ := by
              intro h
              have : x = u ∨ x = v := by simpa [S] using h
              rcases this with rfl | rfl <;> omega
            have hyS : y ∈ (S : Set (Fin (n + 3)))ᶜ := by
              intro h
              have : y = u ∨ y = v := by simpa [S] using h
              rcases this with rfl | rfl <;> omega
            have h0y := h0w0.trans (hB_conn w0 y hw0_ne0 hw0B hy0 hyB hw0_mem hyS)
            have hyx : (G.induce (S : Set (Fin (n + 3)))ᶜ).Adj ⟨y, hyS⟩ ⟨x, hxS⟩ := hxy.symm
            exact h0y.trans (hyx.reachable.trans (hA_conn x z hxu hxv hzu' hzv' hxS hz))
        · exact h0w0.trans (hB_conn w0 z hw0_ne0 hw0B hz0 hzB hw0_mem hz)
  have : Nonempty ↑((S : Set (Fin (n + 3)))ᶜ) := ⟨⟨0, hS0⟩⟩
  exact SimpleGraph.Connected.mk (fun x y => (hreach0 x).symm.trans (hreach0 y))

private theorem threeConnected_of_hyps {n : ℕ} (hn : 1 ≤ n) {G : SimpleGraph (Fin (n + 3))}
    (hside : ∀ a b : Fin (n + 3), 0 < a.val → b.val = a.val + 1 → G.Adj a b)
    (hbase : G.Adj 1 (Fin.last (n + 2)))
    (hnc : ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d)
    (hdeg : (G.neighborSet 0).ncard ≥ 3)
    (hchord : ∀ a : Fin (n + 3), a ≠ 0 → ¬ G.Adj 0 a →
      ∃ b : Fin (n + 3), b ≠ 0 ∧ G.Adj a b ∧
        (a.val + 1 < b.val ∨ b.val + 1 < a.val) ∧
        ¬ ((a = 1 ∧ b = Fin.last (n + 2)) ∨ (b = 1 ∧ a = Fin.last (n + 2)))) :
    ThreeConnected G := by
  refine ⟨by omega, ?_⟩
  intro S hS
  by_cases h0S : (0 : Fin (n + 3)) ∈ S
  · have huniq : ∀ x ∈ S, ∀ y ∈ S, x ≠ 0 → y ≠ 0 → x = y := by
      intro x hx y hy hx0 hy0
      by_contra hxy
      have hsub : ({0, x, y} : Finset (Fin (n + 3))) ⊆ S := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hx0.symm, hy0.symm]),
          Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton] at hcard
      omega
    obtain ⟨w, _, hwS⟩ := exists_neighbor_outside hdeg hS
    have : Nonempty ↑((S : Set (Fin (n + 3)))ᶜ) := ⟨⟨w, hwS⟩⟩
    apply SimpleGraph.Connected.mk
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a ≠ 0 := fun h => ha (h ▸ h0S)
    have hb0 : b ≠ 0 := fun h => hb (h ▸ h0S)
    exact rim_connected_of_at_most_one_rim hn hside hbase S huniq ha0 hb0 ha hb
  · by_cases hcard2 : S.card = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
      have hu0 : u ≠ 0 := fun h => h0S (by simp [h])
      have hv0 : v ≠ 0 := fun h => h0S (by simp [h])
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact connected_of_two_rim hn hside hbase hnc hdeg hchord hu0 hv0 hlt
      · rw [Finset.pair_comm]
        exact connected_of_two_rim hn hside hbase hnc hdeg hchord hv0 hu0 hgt
    · have hcard1 : S.card ≤ 1 := by omega
      have huniq : ∀ x ∈ S, ∀ y ∈ S, x ≠ 0 → y ≠ 0 → x = y :=
        fun x hx y hy _ _ => Finset.card_le_one.mp hcard1 x hx y hy
      obtain ⟨w, hw_adj, hwS⟩ := exists_neighbor_outside hdeg hS
      have hw0 : w ≠ 0 := hw_adj.ne.symm
      have h0mem : (0 : Fin (n + 3)) ∈ (S : Set (Fin (n + 3)))ᶜ := h0S
      have hwmem : w ∈ (S : Set (Fin (n + 3)))ᶜ := hwS
      have h0w : (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨0, h0mem⟩ ⟨w, hwmem⟩ :=
        SimpleGraph.Adj.reachable hw_adj
      have hreach0 : ∀ z : ↑((S : Set (Fin (n + 3)))ᶜ),
          (G.induce (S : Set (Fin (n + 3)))ᶜ).Reachable ⟨0, h0mem⟩ z := by
        rintro ⟨z, hz⟩
        by_cases hz0 : z = 0
        · subst hz0; exact SimpleGraph.Reachable.refl _
        · exact h0w.trans (rim_connected_of_at_most_one_rim hn hside hbase S huniq hw0 hz0 hwmem hz)
      have : Nonempty ↑((S : Set (Fin (n + 3)))ᶜ) := ⟨⟨0, h0mem⟩⟩
      exact SimpleGraph.Connected.mk (fun x y => (hreach0 x).symm.trans (hreach0 y))

end OMA.H3Proof

theorem OMA.solution : OMA.R_mo_458525_R2_H1_R1.H3 := by
  intro n hn G hside hbase hnc hdeg hchord
  exact ⟨OMA.H3Proof.threeConnected_of_hyps hn hside hbase hnc hdeg hchord,
         OMA.H3Proof.hasPlaneDrawing_of_noncrossing hnc⟩
