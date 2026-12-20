import OMAStatements.S_mo_494957

/-!
# Proof of mo-494957: Synthetic Differential Geometry and Machine Precision

Proves `OMA.S_mo_494957.main`:
1. Functor-of-points Kock-Lawvere theorem via the universal dual number `DualNumber.eps` and
   `DualNumber.lift`.
2. Archimedean collapse on `ℝ`, non-transitivity of threshold indistinguishability, and classical
   set-level failure of Kock-Lawvere on rings with nonzero square-zero elements and on all
   nontrivial commutative rings.
3. Fisher-Rao open-simplex geometry: dual-number 1-jet bijection and positivity of the Fisher-Rao
   metric versus local collapse of a uniform Fisher-Rao neighborhood (and every tangent direction)
   under any nearest-point finite-precision rounding map.
-/

namespace OMA_P_mo_494957

open OMA.S_mo_494957

universe u

private lemma kock_lawvere_functorial (R : Type u) [CommRing R] (η : NaturalInfinitesimalMap R) :
    ∃! ab : R × R, ∀ (A : Type u) [CommRing A] [Algebra R A] (d : Infinitesimals A),
      η.app A d = algebraMap R A ab.1 + algebraMap R A ab.2 * d.1 := by
  let epsD : Infinitesimals (DualNumber R) := ⟨DualNumber.eps, DualNumber.eps_pow_two⟩
  let z : DualNumber R := η.app (DualNumber R) epsD
  refine ⟨(TrivSqZeroExt.fst z, TrivSqZeroExt.snd z), ?_, ?_⟩
  · intro A _ _ d
    let fe : {fe : (R →ₐ[R] A) × A // fe.2 * fe.2 = 0 ∧ ∀ r, Commute fe.2 (fe.1 r)} :=
      ⟨(Algebra.ofId R A, d.1), by rw [← pow_two, d.2], fun _ => Commute.all _ _⟩
    let φ : DualNumber R →ₐ[R] A := DualNumber.lift fe
    have hmap : mapInfinitesimal φ epsD = d := by
      apply Subtype.ext
      exact DualNumber.lift_apply_eps fe
    calc
      η.app A d = η.app A (mapInfinitesimal φ epsD) := by rw [hmap]
      _ = φ z := η.naturality φ epsD
      _ = algebraMap R A (TrivSqZeroExt.fst z) + algebraMap R A (TrivSqZeroExt.snd z) * d.1 :=
        DualNumber.lift_apply_apply fe z
  · rintro ⟨a, b⟩ hab
    have hz : z = algebraMap R (DualNumber R) a + algebraMap R (DualNumber R) b * DualNumber.eps :=
      hab (DualNumber R) epsD
    have hfst : TrivSqZeroExt.fst z = a := by
      have h := congrArg TrivSqZeroExt.fst hz
      simpa [TrivSqZeroExt.algebraMap_eq_inl] using h
    have hsnd : TrivSqZeroExt.snd z = b := by
      have h := congrArg TrivSqZeroExt.snd hz
      simpa [TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul] using h
    exact Prod.ext hfst.symm hsnd.symm

private lemma real_infinitesimal_eq_zero (d : Infinitesimals ℝ) : d.1 = 0 :=
  sq_eq_zero_iff.mp d.2

private lemma archimedean_and_non_transitive (ε : ℝ) (hε : 0 < ε) :
    ε ^ 2 ≠ 0 ∧
    (∃ N : ℕ, 1 < (N : ℝ) * ε) ∧
    (∃ x y z : ℝ, |x - y| < ε ∧ |y - z| < ε ∧ ¬ |x - z| < ε) := by
  refine ⟨pow_ne_zero 2 hε.ne', ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    exact ⟨N, (div_lt_iff₀ hε).mp hN⟩
  · refine ⟨0, (2 / 3) * ε, (4 / 3) * ε, ?_, ?_, ?_⟩
    · rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
      linarith
    · have hsub : (2 / 3) * ε - (4 / 3) * ε = -((2 / 3) * ε) := by ring
      rw [hsub, abs_neg, abs_of_pos (by linarith)]
      linarith
    · rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
      linarith

private lemma classical_nonaffine_of_nonzero_nilpotent (A : Type u) [CommRing A]
    (h : ∃ d : Infinitesimals A, d.1 ≠ 0) :
    ∃ f : Infinitesimals A → A,
      ¬ ∃ ab : A × A, ∀ d : Infinitesimals A, f d = ab.1 + ab.2 * d.1 := by
  classical
  rcases h with ⟨d₀, hd₀⟩
  refine ⟨fun d => if d.1 = 0 then 0 else 1, ?_⟩
  rintro ⟨⟨a, b⟩, hab⟩
  have ha : a = 0 := by
    have h0 := hab ⟨0, zero_pow two_ne_zero⟩
    simpa using h0.symm
  have h1 : (1 : A) = b * d₀.1 := by
    have hd := hab d₀
    simpa [hd₀, ha] using hd
  have hzero : d₀.1 = 0 := by
    calc
      d₀.1 = 1 * d₀.1 := (one_mul _).symm
      _ = (b * d₀.1) * d₀.1 := by rw [h1]
      _ = b * (d₀.1 ^ 2) := by ring
      _ = b * 0 := by rw [d₀.2]
      _ = 0 := mul_zero _
  exact hd₀ hzero

private lemma not_set_level_kock_lawvere (A : Type u) [CommRing A] [Nontrivial A] :
    ¬ HasSetLevelKockLawvere A := by
  intro hKL
  by_cases hnil : ∃ d : Infinitesimals A, d.1 ≠ 0
  · obtain ⟨f, hf⟩ := classical_nonaffine_of_nonzero_nilpotent A hnil
    obtain ⟨ab, hab, _⟩ := hKL f
    exact hf ⟨ab, hab⟩
  · have hzero : ∀ d : Infinitesimals A, d.1 = 0 := by
      intro d
      by_contra hd
      exact hnil ⟨d, hd⟩
    obtain ⟨ab, _, huniq⟩ := hKL (fun _ => (0 : A))
    have h0 : (0, (0 : A)) = ab := huniq (0, 0) (fun d => by simp [hzero d])
    have h1 : (0, (1 : A)) = ab := huniq (0, 1) (fun d => by simp [hzero d])
    have h01 : (0 : A) = 1 := congrArg Prod.snd (h0.trans h1.symm)
    exact zero_ne_one h01

private lemma simplexJet_fst {n : ℕ} (p v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    TrivSqZeroExt.fst (simplexJet p v i) = p i := by
  simp [simplexJet, TrivSqZeroExt.algebraMap_eq_inl]

private lemma simplexJet_snd {n : ℕ} (p v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    TrivSqZeroExt.snd (simplexJet p v i) = v i := by
  simp [simplexJet, TrivSqZeroExt.algebraMap_eq_inl]

private lemma dual_simplex_fiber {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ OpenSimplex n)
    (γ : Fin (n + 1) → DualNumber ℝ)
    (hfst : ∀ i : Fin (n + 1), TrivSqZeroExt.fst (γ i) = p i) :
    (∑ i : Fin (n + 1), γ i = 1) ↔
      (fun i => TrivSqZeroExt.snd (γ i)) ∈ SimplexTangent n ∧
      γ = simplexJet p (fun i => TrivSqZeroExt.snd (γ i)) := by
  have hγ : γ = simplexJet p (fun i => TrivSqZeroExt.snd (γ i)) := by
    funext i
    apply TrivSqZeroExt.ext
    · rw [hfst i, simplexJet_fst]
    · rw [simplexJet_snd]
  constructor
  · intro hsum
    refine ⟨?_, hγ⟩
    change ∑ i : Fin (n + 1), TrivSqZeroExt.snd (γ i) = 0
    have hsnd := congrArg TrivSqZeroExt.snd hsum
    simpa [TrivSqZeroExt.snd_sum] using hsnd
  · rintro ⟨htan, _⟩
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_one]
      simpa [hfst] using hp.2
    · rw [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_one]
      exact htan

private lemma exists_sep_pos_point (F : Finset ℝ) (x₀ : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ y ∈ F, y ≠ x₀ → η ≤ |x₀ - y| := by
  by_cases hS : (F.erase x₀).Nonempty
  · let T : Finset ℝ := (F.erase x₀).image (fun y => |x₀ - y|)
    have hT : T.Nonempty := hS.image _
    refine ⟨T.min' hT, ?_, ?_⟩
    · have hmem : T.min' hT ∈ T := Finset.min'_mem T hT
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyEq⟩
      rw [← hyEq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm)
    · intro y hyF hyne
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyne, hyF⟩, rfl⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro y hyF hyne
    exact absurd ⟨y, Finset.mem_erase.mpr ⟨hyne, hyF⟩⟩ hS

private lemma exists_sep_pos_fin {n : ℕ} (F : Finset ℝ) (p : Fin (n + 1) → ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ i : Fin (n + 1), ∀ y ∈ F, y ≠ p i → η ≤ |p i - y| := by
  choose η hηpos hηle using fun i : Fin (n + 1) => exists_sep_pos_point F (p i)
  let S : Finset ℝ := Finset.univ.image η
  have hS : S.Nonempty := Finset.univ_nonempty.image η
  refine ⟨S.min' hS, ?_, ?_⟩
  · have hmem : S.min' hS ∈ S := Finset.min'_mem S hS
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    rw [← hi]
    exact hηpos i
  · intro i y hyF hyne
    have hmin : S.min' hS ≤ η i :=
      Finset.min'_le S (η i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact hmin.trans (hηle i y hyF hyne)

private lemma round_eq_of_close {F : Finset ℝ} {round : ℝ → ℝ}
    (hround : IsNearestRounding F round) {x₀ x η : ℝ}
    (hx₀ : x₀ ∈ F) (hsep : ∀ y ∈ F, y ≠ x₀ → η ≤ |x₀ - y|) (hclose : |x - x₀| < η / 2) :
    round x = x₀ := by
  by_contra hne
  have hgap : η ≤ |x₀ - round x| := hsep (round x) (hround.1 x) hne
  have hnear : |x - round x| ≤ |x - x₀| := hround.2 x x₀ hx₀
  have htri : |x₀ - round x| ≤ |x₀ - x| + |x - round x| := abs_sub_le x₀ x (round x)
  rw [abs_sub_comm x₀ x] at htri
  linarith

private lemma fisher_rao_pos_of_ne_zero {n : ℕ} {p v : Fin (n + 1) → ℝ}
    (hp : p ∈ OpenSimplex n) (hv : v ≠ 0) :
    0 < fisherRaoMetric p v v := by
  have hex : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := by
    by_contra hall
    apply hv
    funext i
    by_contra hi
    exact hall ⟨i, hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  have hterm_nonneg : ∀ i : Fin (n + 1), 0 ≤ v i * v i / p i :=
    fun i => div_nonneg (mul_self_nonneg (v i)) (hp.1 i).le
  have hterm_pos : 0 < v i₀ * v i₀ / p i₀ :=
    div_pos (mul_self_pos.mpr hi₀) (hp.1 i₀)
  have hle : v i₀ * v i₀ / p i₀ ≤ ∑ i : Fin (n + 1), v i * v i / p i :=
    Finset.single_le_sum (fun i _ => hterm_nonneg i) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le hterm_pos hle

private lemma simplex_rounding_obstruction {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ∈ OpenSimplex n)
    (F : Finset ℝ) (round : ℝ → ℝ) (hround : IsNearestRounding F round)
    (hpF : ∀ i : Fin (n + 1), p i ∈ F) :
    (∃ δ : ℝ, 0 < δ ∧
      ∀ w : Fin (n + 1) → ℝ, w ∈ SimplexTangent n → fisherRaoMetric p w w < δ ^ 2 →
        ∀ i : Fin (n + 1), round (p i + w i) = p i) ∧
    (∀ v : Fin (n + 1) → ℝ, v ∈ SimplexTangent n → v ≠ 0 →
      0 < fisherRaoMetric p v v ∧
      (∑ i : Fin (n + 1), simplexJet p v i = 1) ∧
      (∀ i : Fin (n + 1), IsUnit (simplexJet p v i)) ∧
      simplexJet p v ≠ simplexJet p 0 ∧
      (∀ i : Fin (n + 1),
        TrivSqZeroExt.fst (simplexJet p v i) = p i ∧
        TrivSqZeroExt.snd (simplexJet p v i) = v i) ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, |t| < δ → ∀ i : Fin (n + 1), round (p i + t * v i) = p i) := by
  obtain ⟨η, hηpos, hηsep⟩ := exists_sep_pos_fin F p
  have hδpos : 0 < η / 2 := half_pos hηpos
  constructor
  · refine ⟨η / 2, hδpos, ?_⟩
    intro w _ hw i
    have hpi_pos : 0 < p i := hp.1 i
    have hpi_le_one : p i ≤ 1 := by
      have hle : p i ≤ ∑ j : Fin (n + 1), p j :=
        Finset.single_le_sum (fun j _ => (hp.1 j).le) (Finset.mem_univ i)
      linarith [hp.2]
    have hterm_le : w i * w i / p i ≤ fisherRaoMetric p w w :=
      Finset.single_le_sum
        (fun j _ => div_nonneg (mul_self_nonneg (w j)) (hp.1 j).le)
        (Finset.mem_univ i)
    have hwi_div_lt : w i * w i / p i < (η / 2) ^ 2 := lt_of_le_of_lt hterm_le hw
    have hwi_sq_lt : (w i) ^ 2 < (η / 2) ^ 2 := by
      have hmul : w i * w i < (η / 2) ^ 2 * p i := (div_lt_iff₀ hpi_pos).mp hwi_div_lt
      have hbound : (η / 2) ^ 2 * p i ≤ (η / 2) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hpi_le_one (sq_nonneg (η / 2))
      nlinarith [sq (w i)]
    have hwi_abs_lt : |w i| < η / 2 := by
      have habs : |w i| < |η / 2| := sq_lt_sq.mp hwi_sq_lt
      rwa [abs_of_pos hδpos] at habs
    apply round_eq_of_close hround (hpF i) (hηsep i)
    simpa [add_sub_cancel_left] using hwi_abs_lt
  · intro v hv_tan hv_ne
    refine ⟨fisher_rao_pos_of_ne_zero hp hv_ne, ?_, ?_, ?_, ?_, ?_⟩
    · exact (dual_simplex_fiber hp (simplexJet p v) (simplexJet_fst p v)).mpr
        ⟨by simpa [simplexJet_snd] using hv_tan,
         by funext i; simp [simplexJet_snd]⟩
    · intro i
      rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, simplexJet_fst]
      exact (hp.1 i).ne'.isUnit
    · intro heq
      apply hv_ne
      funext i
      have hi := congrArg (fun f => TrivSqZeroExt.snd (f i)) heq
      simpa [simplexJet_snd] using hi
    · intro i
      exact ⟨simplexJet_fst p v i, simplexJet_snd p v i⟩
    · let M : ℝ := 1 + ∑ i : Fin (n + 1), |v i|
      have hsum_nonneg : 0 ≤ ∑ i : Fin (n + 1), |v i| :=
        Finset.sum_nonneg (fun i _ => abs_nonneg (v i))
      have hMpos : 0 < M := by linarith
      refine ⟨(η / 2) / M, div_pos hδpos hMpos, ?_⟩
      intro t ht i
      have hvi_le : |v i| ≤ M := by
        have hsingle : |v i| ≤ ∑ j : Fin (n + 1), |v j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
        linarith
      have hclose : |(p i + t * v i) - p i| < η / 2 := by
        rw [add_sub_cancel_left, abs_mul]
        calc
          |t| * |v i| ≤ |t| * M := mul_le_mul_of_nonneg_left hvi_le (abs_nonneg t)
          _ < ((η / 2) / M) * M := mul_lt_mul_of_pos_right ht hMpos
          _ = η / 2 := div_mul_cancel₀ (η / 2) hMpos.ne'
      exact round_eq_of_close hround (hpF i) (hηsep i) hclose

end OMA_P_mo_494957

theorem OMA.solution : type_of% @OMA.S_mo_494957.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA_P_mo_494957.kock_lawvere_functorial
  · exact OMA_P_mo_494957.real_infinitesimal_eq_zero
  · exact OMA_P_mo_494957.archimedean_and_non_transitive
  · exact OMA_P_mo_494957.classical_nonaffine_of_nonzero_nilpotent
  · exact OMA_P_mo_494957.not_set_level_kock_lawvere
  · intro n p hp
    exact ⟨OMA_P_mo_494957.dual_simplex_fiber hp,
      OMA_P_mo_494957.simplex_rounding_obstruction hp⟩
