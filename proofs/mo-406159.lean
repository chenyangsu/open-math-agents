import OMAStatements.S_mo_406159

namespace OMA.P_mo_406159

open OMA.S_mo_406159
open scoped DirectSum

universe u v w

/-! ## Section 1: Koszul signs and exterior algebra calculus -/

section ExteriorCalculus

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L]

private lemma sign_zero : sign K 0 = 1 := by
  simp [sign]

private lemma sign_one : sign K 1 = -1 := by
  simp [sign]

private lemma sign_add (m n : ℤ) : sign K (m + n) = sign K m * sign K n := by
  simp only [sign, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

private lemma sign_mul_self (m : ℤ) : sign K m * sign K m = 1 := by
  rw [← sign_add]
  simp only [sign, Int.negOnePow_even _ ⟨m, rfl⟩, Units.val_one, Int.cast_one]

private lemma sign_two : sign K 2 = 1 := by
  simp only [sign, Int.negOnePow_even _ even_two, Units.val_one, Int.cast_one]

private lemma sign_neg (m : ℤ) : sign K (-m) = sign K m := by
  simp only [sign, Int.negOnePow_neg]

private lemma sign_even (m : ℤ) : sign K (2 * m) = 1 := by
  simp only [sign, Int.negOnePow_even _ (even_two_mul m), Units.val_one, Int.cast_one]

private lemma ceParity_ι (f : Module.Dual K L) :
    ceParity K L (ExteriorAlgebra.ι K f) = -(ExteriorAlgebra.ι K f) := by
  simp [ceParity]

private lemma ceParity_algebraMap (r : K) :
    ceParity K L (algebraMap K (CECochain K L) r) = algebraMap K (CECochain K L) r := by
  simp

private lemma ceParity_involutive (a : CECochain K L) :
    ceParity K L (ceParity K L a) = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι f => simp [ceParity_ι]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma ι_mul_eq_ceParity_mul_ι (f : Module.Dual K L) (a : CECochain K L) :
    ExteriorAlgebra.ι K f * a = ceParity K L a * ExteriorAlgebra.ι K f := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι g =>
    rw [ceParity_ι, neg_mul, eq_neg_iff_add_eq_zero]
    exact ExteriorAlgebra.ι_add_mul_swap f g
  | mul a b ha hb =>
    rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul]
  | add a b ha hb =>
    rw [mul_add, ha, hb, ← add_mul, map_add]

private lemma mul_ι_eq_ι_mul_ceParity (a : CECochain K L) (f : Module.Dual K L) :
    a * ExteriorAlgebra.ι K f = ExteriorAlgebra.ι K f * ceParity K L a := by
  rw [ι_mul_eq_ceParity_mul_ι, ceParity_involutive]

private lemma ceParity_of_mem_exteriorPower {p : ℕ} {a : CECochain K L}
    (ha : a ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L)) :
    ceParity K L a = sign K (p : ℤ) • a := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp
  | add x y _ _ _ hx hy =>
    simp [map_add, hx, hy, smul_add]
  | mem_mul x hx k y _ ihy =>
    rcases hx with ⟨f, rfl⟩
    rw [map_mul, ceParity_ι, ihy, neg_mul, mul_smul_comm, ← neg_smul]
    congr 1
    rw [Nat.cast_succ, sign_add, sign_one, mul_neg_one]

private lemma ceParity_of_mem_shifted {n : ℤ} {a : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L n) :
    ceParity K L a = sign K n • a := by
  unfold ceShiftedGrading at ha
  split_ifs at ha with hn
  · rw [ceParity_of_mem_exteriorPower ha]
    have hnat : ((n + 2).toNat : ℤ) = n + 2 := Int.toNat_of_nonneg (by omega)
    rw [hnat, sign_add, sign_two, mul_one]
  · rw [(Submodule.mem_bot K).mp ha, map_zero, smul_zero]

private lemma mul_comm_of_mem_exteriorPower {p q : ℕ} {a b : CECochain K L}
    (ha : a ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L))
    (hb : b ∈ ExteriorAlgebra.exteriorPower K q (Module.Dual K L)) :
    a * b = sign K ((p : ℤ) * (q : ℤ)) • (b * a) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp [Algebra.commutes]
  | add x y _ _ _ hx hy =>
    rw [add_mul, mul_add, hx, hy, smul_add]
  | mem_mul x hx k y _ ihy =>
    rcases hx with ⟨f, rfl⟩
    rw [mul_assoc, ihy, mul_smul_comm, ← mul_assoc, ι_mul_eq_ceParity_mul_ι,
      ceParity_of_mem_exteriorPower hb, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_assoc]
    congr 1
    rw [Nat.cast_succ, add_mul, one_mul, sign_add, mul_comm]

private lemma mul_comm_of_mem_shifted {m n : ℤ} {a b : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L m) (hb : b ∈ ceShiftedGrading K L n) :
    a * b = sign K (m * n) • (b * a) := by
  unfold ceShiftedGrading at ha hb
  split_ifs at ha hb with hm hn
  · rw [mul_comm_of_mem_exteriorPower ha hb]
    have h1 : ((m + 2).toNat : ℤ) = m + 2 := Int.toNat_of_nonneg (by omega)
    have h2 : ((n + 2).toNat : ℤ) = n + 2 := Int.toNat_of_nonneg (by omega)
    rw [h1, h2]
    congr 1
    have hmul : (m + 2) * (n + 2) = m * n + 2 * (m + n + 2) := by ring
    rw [hmul, sign_add, sign_even, mul_one]
  · rw [(Submodule.mem_bot K).mp hb, mul_zero, zero_mul, smul_zero]
  · rw [(Submodule.mem_bot K).mp ha, zero_mul, mul_zero, smul_zero]
  · rw [(Submodule.mem_bot K).mp ha, zero_mul, mul_zero, smul_zero]

private lemma ceContractAlgHom_diag (x : L) (a : CECochain K L) :
    ceContractAlgHom x a 0 0 = ceParity K L a ∧
    ceContractAlgHom x a 1 0 = 0 ∧
    ceContractAlgHom x a 1 1 = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [ceContractAlgHom, Algebra.algebraMap_eq_smul_one]
  | ι f =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [ceContractAlgHom, ceParity_ι]
  | mul a b ha hb =>
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2,
        hb.1, hb.2.1, hb.2.2]
  | add a b ha hb =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [map_add, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

private lemma ceContract_algebraMap (x : L) (r : K) :
    ceContract x (algebraMap K (CECochain K L) r) = 0 := by
  simp [ceContract, ceContractAlgHom, Algebra.algebraMap_eq_smul_one]

private lemma ceContract_ι (x : L) (f : Module.Dual K L) :
    ceContract x (ExteriorAlgebra.ι K f) = algebraMap K (CECochain K L) (f x) := by
  simp [ceContract, ceContractAlgHom]

private lemma ceContract_mul (x : L) (a b : CECochain K L) :
    ceContract x (a * b) = ceContract x a * b + ceParity K L a * ceContract x b := by
  have ha := ceContractAlgHom_diag x a
  have hb := ceContractAlgHom_diag x b
  change (ceContractAlgHom x (a * b)) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.2.2]
  change ceParity K L a * ceContract x b + ceContract x a * b = _
  rw [add_comm]

private lemma ceContract_add_left (x y : L) (a : CECochain K L) :
    ceContract (x + y) a = ceContract x a + ceContract y a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [ceContract_algebraMap]
  | ι f => simp [ceContract_ι, map_add]
  | mul a b ha hb =>
    simp only [ceContract_mul, ha, hb, add_mul, mul_add]
    abel
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel

private lemma ceContract_smul_left (r : K) (x : L) (a : CECochain K L) :
    ceContract (r • x) a = r • ceContract x a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap s => simp [ceContract_algebraMap]
  | ι f => simp [ceContract_ι, map_smul, Algebra.smul_def]
  | mul a b ha hb =>
    simp only [ceContract_mul, ha, hb, smul_mul_assoc, mul_smul_comm, smul_add]
  | add a b ha hb =>
    simp only [map_add, ha, hb, smul_add]

private lemma ceContract_zero_left (a : CECochain K L) :
    ceContract (0 : L) a = 0 := by
  simpa using ceContract_smul_left (K := K) 0 (0 : L) a

private lemma ceContract_sum_left {ι : Type*} (s : Finset ι) (f : ι → L) (a : CECochain K L) :
    ceContract (∑ i ∈ s, f i) a = ∑ i ∈ s, ceContract (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ceContract_zero_left]
  | insert i s hi ih => simp [Finset.sum_insert hi, ceContract_add_left, ih]

private lemma ceContract_ceParity (x : L) (a : CECochain K L) :
    ceContract x (ceParity K L a) = -ceParity K L (ceContract x a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [ceContract_algebraMap]
  | ι f => simp [ceParity_ι, ceContract_ι]
  | mul a b ha hb =>
    simp only [map_mul, map_add, ceContract_mul, ha, hb, ceParity_involutive, neg_mul, mul_neg,
      neg_add]
  | add a b ha hb =>
    simp only [map_add, ha, hb, neg_add]

private lemma ceContract_anticomm (x y : L) (a : CECochain K L) :
    ceContract x (ceContract y a) + ceContract y (ceContract x a) = 0 := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [ceContract_algebraMap]
  | ι f => simp [ceContract_ι, ceContract_algebraMap]
  | mul a b ha hb =>
    simp only [ceContract_mul, map_add, ceContract_ceParity, ceParity_involutive, neg_mul]
    have h1 : ceContract x (ceContract y a) * b + ceContract y (ceContract x a) * b = 0 := by
      rw [← add_mul, ha, zero_mul]
    have h2 : a * ceContract x (ceContract y b) + a * ceContract y (ceContract x b) = 0 := by
      rw [← mul_add, hb, mul_zero]
    calc
      ceContract x (ceContract y a) * b + ceParity K L (ceContract y a) * ceContract x b +
          (-(ceParity K L (ceContract x a) * ceContract y b) + a * ceContract x (ceContract y b)) +
        (ceContract y (ceContract x a) * b + ceParity K L (ceContract x a) * ceContract y b +
          (-(ceParity K L (ceContract y a) * ceContract x b) + a * ceContract y (ceContract x b)))
        = (ceContract x (ceContract y a) * b + ceContract y (ceContract x a) * b) +
          (a * ceContract x (ceContract y b) + a * ceContract y (ceContract x b)) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  | add a b ha hb =>
    simp only [map_add]
    calc
      ceContract x (ceContract y a) + ceContract x (ceContract y b) +
        (ceContract y (ceContract x a) + ceContract y (ceContract x b))
        = (ceContract x (ceContract y a) + ceContract y (ceContract x a)) +
          (ceContract x (ceContract y b) + ceContract y (ceContract x b)) := by abel
      _ = 0 := by rw [ha, hb, add_zero]

private lemma ceContract_mem_exteriorPower (x : L) {p : ℕ} {a : CECochain K L}
    (ha : a ∈ ExteriorAlgebra.exteriorPower K (p + 1) (Module.Dual K L)) :
    ceContract x a ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L) := by
  induction p generalizing a with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, pow_one] at ha
    rcases ha with ⟨f, rfl⟩
    rw [ceContract_ι, ExteriorAlgebra.exteriorPower, pow_zero]
    exact Submodule.algebraMap_mem _
  | succ p ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at ha
    refine Submodule.mul_induction_on ha ?_ (fun _ _ h1 h2 => by
      rw [map_add]; exact Submodule.add_mem _ h1 h2)
    rintro _ ⟨f, rfl⟩ b hb
    rw [ceContract_mul, ceContract_ι, ceParity_ι]
    refine Submodule.add_mem _ ?_ ?_
    · rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hb
    · rw [neg_mul]
      refine Submodule.neg_mem _ ?_
      rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ f) (ih hb)

private lemma ceContract_eq_zero_of_mem_zero (x : L) {a : CECochain K L}
    (ha : a ∈ ExteriorAlgebra.exteriorPower K 0 (Module.Dual K L)) :
    ceContract x a = 0 := by
  rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at ha
  rcases ha with ⟨r, rfl⟩
  exact ceContract_algebraMap x r

private lemma ceContract_mem_shifted (x : L) {n : ℤ} {a : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L n) :
    ceContract x a ∈ ceShiftedGrading K L (n - 1) := by
  unfold ceShiftedGrading at ha ⊢
  by_cases hn : -2 ≤ n
  · rw [if_pos hn] at ha
    by_cases hn1 : -2 ≤ n - 1
    · rw [if_pos hn1]
      have hsucc : (n + 2).toNat = (n - 1 + 2).toNat + 1 := by omega
      rw [hsucc] at ha
      exact ceContract_mem_exteriorPower x ha
    · rw [if_neg hn1]
      have h0 : (n + 2).toNat = 0 := by omega
      rw [h0] at ha
      rw [ceContract_eq_zero_of_mem_zero x ha]
      exact Submodule.zero_mem _
  · rw [if_neg hn] at ha
    rw [(Submodule.mem_bot K).mp ha, map_zero]
    exact Submodule.zero_mem _

private lemma ceLieDerivAlgHom_diag (x : L) (a : CECochain K L) :
    ceLieDerivAlgHom x a 0 0 = a ∧
    ceLieDerivAlgHom x a 1 0 = 0 ∧
    ceLieDerivAlgHom x a 1 1 = a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [ceLieDerivAlgHom, Algebra.algebraMap_eq_smul_one]
  | ι f =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [ceLieDerivAlgHom]
  | mul a b ha hb =>
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2,
        hb.1, hb.2.1, hb.2.2]
  | add a b ha hb =>
    refine ⟨?_, ?_, ?_⟩ <;> simp [map_add, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

private lemma ceLieDeriv_algebraMap (x : L) (r : K) :
    ceLieDeriv x (algebraMap K (CECochain K L) r) = 0 := by
  simp [ceLieDeriv, ceLieDerivAlgHom, Algebra.algebraMap_eq_smul_one]

private lemma ceLieDeriv_ι (x : L) (f : Module.Dual K L) :
    ceLieDeriv x (ExteriorAlgebra.ι K f) = ExteriorAlgebra.ι K (coadjointLinear x f) := by
  simp [ceLieDeriv, ceLieDerivAlgHom]

private lemma ceLieDeriv_mul (x : L) (a b : CECochain K L) :
    ceLieDeriv x (a * b) = ceLieDeriv x a * b + a * ceLieDeriv x b := by
  have ha := ceLieDerivAlgHom_diag x a
  have hb := ceLieDerivAlgHom_diag x b
  change (ceLieDerivAlgHom x (a * b)) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.2.2]
  change a * ceLieDeriv x b + ceLieDeriv x a * b = _
  rw [add_comm]

private lemma ceLieDeriv_add_left (x y : L) (a : CECochain K L) :
    ceLieDeriv (x + y) a = ceLieDeriv x a + ceLieDeriv y a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [ceLieDeriv_algebraMap]
  | ι f =>
    rw [ceLieDeriv_ι, ceLieDeriv_ι, ceLieDeriv_ι, ← map_add]
    congr 1; ext z; simp [coadjointLinear, add_lie]; ring
  | mul a b ha hb =>
    simp only [ceLieDeriv_mul, ha, hb, add_mul, mul_add]
    abel
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel

private lemma ceLieDeriv_smul_left (r : K) (x : L) (a : CECochain K L) :
    ceLieDeriv (r • x) a = r • ceLieDeriv x a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap s => simp [ceLieDeriv_algebraMap]
  | ι f =>
    rw [ceLieDeriv_ι, ceLieDeriv_ι, ← map_smul]
    congr 1; ext z; simp [coadjointLinear, smul_lie]
  | mul a b ha hb =>
    simp only [ceLieDeriv_mul, ha, hb, smul_mul_assoc, mul_smul_comm, smul_add]
  | add a b ha hb =>
    simp only [map_add, ha, hb, smul_add]

private lemma ceLieDeriv_zero_left (a : CECochain K L) :
    ceLieDeriv (0 : L) a = 0 := by
  simpa using ceLieDeriv_smul_left (K := K) 0 (0 : L) a

private lemma ceLieDeriv_sum_left {ι : Type*} (s : Finset ι) (f : ι → L) (a : CECochain K L) :
    ceLieDeriv (∑ i ∈ s, f i) a = ∑ i ∈ s, ceLieDeriv (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ceLieDeriv_zero_left]
  | insert i s hi ih => simp [Finset.sum_insert hi, ceLieDeriv_add_left, ih]

private lemma ceLieDeriv_ceParity (x : L) (a : CECochain K L) :
    ceLieDeriv x (ceParity K L a) = ceParity K L (ceLieDeriv x a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [ceLieDeriv_algebraMap]
  | ι f => simp [ceParity_ι, ceLieDeriv_ι]
  | mul a b ha hb => simp [map_mul, ceLieDeriv_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma ceLieDeriv_lie (x y : L) (a : CECochain K L) :
    ceLieDeriv ⁅x, y⁆ a = ceLieDeriv x (ceLieDeriv y a) - ceLieDeriv y (ceLieDeriv x a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [ceLieDeriv_algebraMap]
  | ι f =>
    rw [ceLieDeriv_ι, ceLieDeriv_ι, ceLieDeriv_ι, ceLieDeriv_ι, ceLieDeriv_ι, ← map_sub]
    congr 1; ext z
    simp only [coadjointLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply]
    have hjac : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ := by
      rw [leibniz_lie x y z]; abel
    rw [hjac, map_sub]
    ring
  | mul a b ha hb =>
    simp only [ceLieDeriv_mul, map_add, ha, hb, sub_mul, mul_sub]
    abel
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel

private lemma ceLieDeriv_ceContract (x y : L) (a : CECochain K L) :
    ceLieDeriv x (ceContract y a) - ceContract y (ceLieDeriv x a) = ceContract ⁅x, y⁆ a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => simp [ceContract_algebraMap, ceLieDeriv_algebraMap]
  | ι f =>
    simp [ceContract_ι, ceLieDeriv_algebraMap, ceLieDeriv_ι, coadjointLinear]
  | mul a b ha hb =>
    simp only [ceContract_mul, ceLieDeriv_mul, map_add, ceLieDeriv_ceParity]
    have h1 : (ceLieDeriv x (ceContract y a) - ceContract y (ceLieDeriv x a)) * b =
        ceContract ⁅x, y⁆ a * b := by rw [ha]
    have h2 : ceParity K L a * (ceLieDeriv x (ceContract y b) - ceContract y (ceLieDeriv x b)) =
        ceParity K L a * ceContract ⁅x, y⁆ b := by rw [hb]
    rw [← h1, ← h2, sub_mul, mul_sub]
    abel
  | add a b ha hb =>
    simp only [map_add]
    calc
      ceLieDeriv x (ceContract y a) + ceLieDeriv x (ceContract y b) -
        (ceContract y (ceLieDeriv x a) + ceContract y (ceLieDeriv x b))
        = (ceLieDeriv x (ceContract y a) - ceContract y (ceLieDeriv x a)) +
          (ceLieDeriv x (ceContract y b) - ceContract y (ceLieDeriv x b)) := by abel
      _ = ceContract ⁅x, y⁆ a + ceContract ⁅x, y⁆ b := by rw [ha, hb]

private lemma ceLieDeriv_mem_exteriorPower (x : L) {p : ℕ} {a : CECochain K L}
    (ha : a ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L)) :
    ceLieDeriv x a ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [ceLieDeriv_algebraMap]
    exact Submodule.zero_mem _
  | add u v _ _ _ hu hv =>
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  | mem_mul u hu k v hv ihv =>
    rcases hu with ⟨f, rfl⟩
    rw [ceLieDeriv_mul, ceLieDeriv_ι]
    refine Submodule.add_mem _ ?_ ?_
    · rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hv
    · rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ihv

private lemma ceLieDeriv_mem_shifted (x : L) {n : ℤ} {a : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L n) :
    ceLieDeriv x a ∈ ceShiftedGrading K L n := by
  unfold ceShiftedGrading at ha ⊢
  by_cases hn : -2 ≤ n
  · rw [if_pos hn] at ha ⊢
    exact ceLieDeriv_mem_exteriorPower x ha
  · rw [if_neg hn] at ha ⊢
    rw [(Submodule.mem_bot K).mp ha, map_zero]
    exact Submodule.zero_mem _

end ExteriorCalculus

/-! ## Section 2: Chevalley-Eilenberg differential and Cartan calculus -/

section CartanCalculus

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]

private lemma ceDiff_apply (a : CECochain K L) :
    ceDiff K L a = (2 : K)⁻¹ •
      ∑ i, ExteriorAlgebra.ι K ((Module.finBasis K L).dualBasis i) *
        ceLieDeriv (Module.finBasis K L i) a := by
  simp [ceDiff, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.mulLeft_apply]

private lemma ceDiff_algebraMap (r : K) :
    ceDiff K L (algebraMap K (CECochain K L) r) = 0 := by
  simp [ceDiff_apply, ceLieDeriv_algebraMap]

private lemma ceDiff_mul (a b : CECochain K L) :
    ceDiff K L (a * b) = ceDiff K L a * b + ceParity K L a * ceDiff K L b := by
  simp only [ceDiff_apply, ceLieDeriv_mul, mul_add, Finset.sum_add_distrib, smul_add,
    smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ι_mul_eq_ceParity_mul_ι, mul_assoc]

private lemma ceDiff_ceParity (a : CECochain K L) :
    ceDiff K L (ceParity K L a) = -ceParity K L (ceDiff K L a) := by
  simp only [ceDiff_apply, ceLieDeriv_ceParity, map_smul, map_sum, map_mul, ceParity_ι,
    neg_mul, Finset.sum_neg_distrib, smul_neg, neg_neg]

private lemma ceDiff_mem_exteriorPower {p : ℕ} {a : CECochain K L}
    (ha : a ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L)) :
    ceDiff K L a ∈ ExteriorAlgebra.exteriorPower K (p + 1) (Module.Dual K L) := by
  rw [ceDiff_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  rw [ExteriorAlgebra.exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (ceLieDeriv_mem_exteriorPower _ ha)

private lemma ceDiff_mem_shifted {n : ℤ} {a : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L n) :
    ceDiff K L a ∈ ceShiftedGrading K L (n + 1) := by
  unfold ceShiftedGrading at ha ⊢
  by_cases hn : -2 ≤ n
  · rw [if_pos hn] at ha
    have hn1 : -2 ≤ n + 1 := by omega
    rw [if_pos hn1]
    have hsucc : (n + 1 + 2).toNat = (n + 2).toNat + 1 := by omega
    rw [hsucc]
    exact ceDiff_mem_exteriorPower ha
  · rw [if_neg hn] at ha
    rw [(Submodule.mem_bot K).mp ha, map_zero]
    exact Submodule.zero_mem _

private lemma cartan_magic [CharZero K] (x : L) (a : CECochain K L) :
    ceDiff K L (ceContract x a) + ceContract x (ceDiff K L a) = ceLieDeriv x a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [ceContract_algebraMap, ceDiff_algebraMap, ceLieDeriv_algebraMap]
  | ι f =>
    rw [ceContract_ι, ceDiff_algebraMap, zero_add, ceDiff_apply, map_smul, map_sum]
    set b := Module.finBasis K L
    have hterm : ∀ i, ceContract x
        (ExteriorAlgebra.ι K (b.dualBasis i) * ceLieDeriv (b i) (ExteriorAlgebra.ι K f)) =
        (b.dualBasis i x) • ExteriorAlgebra.ι K (coadjointLinear (b i) f) +
        (coadjointLinear x f (b i)) • ExteriorAlgebra.ι K (b.dualBasis i) := by
      intro i
      rw [ceLieDeriv_ι, ceContract_mul, ceContract_ι, ceParity_ι, ceContract_ι,
        ← Algebra.smul_def, neg_mul, ← Algebra.commutes, ← Algebra.smul_def, ← neg_smul]
      congr 2
      simp only [coadjointLinear, LinearMap.coe_mk, AddHom.coe_mk, neg_neg]
      rw [← lie_skew x (b i), map_neg, neg_neg]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ i, (b.dualBasis i x) • ExteriorAlgebra.ι K (coadjointLinear (b i) f) =
        ExteriorAlgebra.ι K (coadjointLinear x f) := by
      simp_rw [← ceLieDeriv_ι, ← ceLieDeriv_smul_left, ← ceLieDeriv_sum_left]
      have hx : ∑ i, b.dualBasis i x • b i = x := by
        simp [b.sum_repr x]
      rw [hx, ceLieDeriv_ι]
    have hsum2 : ∑ i, (coadjointLinear x f (b i)) • ExteriorAlgebra.ι K (b.dualBasis i) =
        ExteriorAlgebra.ι K (coadjointLinear x f) := by
      simp_rw [← map_smul]
      rw [← map_sum]
      congr 1
      ext y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      have hy : ∑ i, b.dualBasis i y • b i = y := by
        simp [b.sum_repr y]
      conv_rhs => rw [← hy, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hsum1, hsum2, ceLieDeriv_ι, ← two_smul K, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul]
  | mul a c ha hc =>
    simp only [ceContract_mul, ceDiff_mul, map_add, ceLieDeriv_mul, ceDiff_ceParity,
      ceContract_ceParity, ceParity_involutive, neg_mul]
    have h1 : (ceDiff K L (ceContract x a) + ceContract x (ceDiff K L a)) * c =
        ceLieDeriv x a * c := by rw [ha]
    have h2 : a * (ceDiff K L (ceContract x c) + ceContract x (ceDiff K L c)) =
        a * ceLieDeriv x c := by rw [hc]
    rw [← h1, ← h2, add_mul, mul_add]
    abel
  | add a c ha hc =>
    simp only [map_add]
    calc
      ceDiff K L (ceContract x a) + ceDiff K L (ceContract x c) +
        (ceContract x (ceDiff K L a) + ceContract x (ceDiff K L c))
        = (ceDiff K L (ceContract x a) + ceContract x (ceDiff K L a)) +
          (ceDiff K L (ceContract x c) + ceContract x (ceDiff K L c)) := by abel
      _ = ceLieDeriv x a + ceLieDeriv x c := by rw [ha, hc]

private lemma sum_dualBasis_coadjoint_add_lie {M : Type*} [AddCommGroup M] [Module K M]
    (F : Module.Dual K L →ₗ[K] L →ₗ[K] M) (x : L) :
    let b := Module.finBasis K L
    ∑ i, F (coadjointLinear x (b.dualBasis i)) (b i) +
      ∑ i, F (b.dualBasis i) ⁅x, b i⁆ = 0 := by
  intro b
  have h1 : ∀ j, coadjointLinear x (b.dualBasis j) =
      ∑ i, (-(b.dualBasis j ⁅x, b i⁆)) • b.dualBasis i := by
    intro j
    ext y
    have hy : ∑ i, b.dualBasis i y • b i = y := by simp [b.sum_repr y]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, coadjointLinear,
      LinearMap.coe_mk, AddHom.coe_mk]
    conv_lhs => rw [← hy, lie_sum, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_smul, map_smul, smul_eq_mul]
    ring
  have h2 : ∀ i, ⁅x, b i⁆ = ∑ j, (b.dualBasis j ⁅x, b i⁆) • b j := by
    intro i
    exact (by simp [b.sum_repr ⁅x, b i⁆] : ∑ j, b.dualBasis j ⁅x, b i⁆ • b j = ⁅x, b i⁆).symm
  calc
    ∑ j, F (coadjointLinear x (b.dualBasis j)) (b j) + ∑ i, F (b.dualBasis i) ⁅x, b i⁆
      = ∑ j, F (∑ i, (-(b.dualBasis j ⁅x, b i⁆)) • b.dualBasis i) (b j) +
        ∑ i, F (b.dualBasis i) (∑ j, (b.dualBasis j ⁅x, b i⁆) • b j) := by
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by rw [h1 j]
          · refine Finset.sum_congr rfl fun i _ => by conv_lhs => rw [h2 i]
    _ = ∑ j, ∑ i, (-(b.dualBasis j ⁅x, b i⁆)) • F (b.dualBasis i) (b j) +
        ∑ i, ∑ j, (b.dualBasis j ⁅x, b i⁆) • F (b.dualBasis i) (b j) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ i, ∑ j, (-(b.dualBasis j ⁅x, b i⁆)) • F (b.dualBasis i) (b j) +
        ∑ i, ∑ j, (b.dualBasis j ⁅x, b i⁆) • F (b.dualBasis i) (b j) := by
          rw [Finset.sum_comm]
    _ = 0 := by
          simp only [neg_smul, Finset.sum_neg_distrib, neg_add_cancel]

private lemma ceDiff_ceLieDeriv (x : L) (a : CECochain K L) :
    ceDiff K L (ceLieDeriv x a) = ceLieDeriv x (ceDiff K L a) := by
  rw [eq_comm, ← sub_eq_zero]
  simp only [ceDiff_apply, map_smul, map_sum, ceLieDeriv_mul, ceLieDeriv_ι, ← smul_sub,
    ← Finset.sum_sub_distrib]
  set b := Module.finBasis K L
  have hterm : ∀ i,
      ExteriorAlgebra.ι K (coadjointLinear x (b.dualBasis i)) * ceLieDeriv (b i) a +
        ExteriorAlgebra.ι K (b.dualBasis i) * ceLieDeriv x (ceLieDeriv (b i) a) -
        ExteriorAlgebra.ι K (b.dualBasis i) * ceLieDeriv (b i) (ceLieDeriv x a) =
      ExteriorAlgebra.ι K (coadjointLinear x (b.dualBasis i)) * ceLieDeriv (b i) a +
        ExteriorAlgebra.ι K (b.dualBasis i) * ceLieDeriv ⁅x, b i⁆ a := by
    intro i
    rw [ceLieDeriv_lie, mul_sub]
    abel
  simp_rw [hterm, Finset.sum_add_distrib]
  let F : Module.Dual K L →ₗ[K] L →ₗ[K] CECochain K L :=
    { toFun := fun f =>
        { toFun := fun y => ExteriorAlgebra.ι K f * ceLieDeriv y a
          map_add' := fun y z => by rw [ceLieDeriv_add_left, mul_add]
          map_smul' := fun r y => by rw [ceLieDeriv_smul_left, mul_smul_comm]; rfl }
      map_add' := fun f g => by
        ext y
        change ExteriorAlgebra.ι K (f + g) * ceLieDeriv y a =
          ExteriorAlgebra.ι K f * ceLieDeriv y a + ExteriorAlgebra.ι K g * ceLieDeriv y a
        rw [map_add, add_mul]
      map_smul' := fun r f => by
        ext y
        change ExteriorAlgebra.ι K (r • f) * ceLieDeriv y a =
          r • (ExteriorAlgebra.ι K f * ceLieDeriv y a)
        rw [map_smul, smul_mul_assoc] }
  have hzero := sum_dualBasis_coadjoint_add_lie F x
  change (2 : K)⁻¹ • (∑ i, F (coadjointLinear x (b.dualBasis i)) (b i) +
      ∑ i, F (b.dualBasis i) ⁅x, b i⁆) = 0
  rw [hzero, smul_zero]

private lemma euler_op {p : ℕ} {a : CECochain K L}
    (ha : a ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L)) :
    ∑ i, ExteriorAlgebra.ι K ((Module.finBasis K L).dualBasis i) *
      ceContract (Module.finBasis K L i) a = (p : K) • a := by
  set b := Module.finBasis K L
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp [ceContract_algebraMap]
  | add x y _ _ _ hx hy =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, smul_add]
  | mem_mul x hx k y _ ihy =>
    rcases hx with ⟨f, rfl⟩
    have hterm : ∀ i, ExteriorAlgebra.ι K (b.dualBasis i) *
        ceContract (b i) (ExteriorAlgebra.ι K f * y) =
        f (b i) • (ExteriorAlgebra.ι K (b.dualBasis i) * y) +
        ExteriorAlgebra.ι K f * (ExteriorAlgebra.ι K (b.dualBasis i) * ceContract (b i) y) := by
      intro i
      rw [ceContract_mul, ceContract_ι, ceParity_ι, mul_add, ← Algebra.smul_def,
        mul_smul_comm, neg_mul, mul_neg, ← mul_assoc]
      have hswap : ExteriorAlgebra.ι K (b.dualBasis i) * ExteriorAlgebra.ι K f =
          -(ExteriorAlgebra.ι K f * ExteriorAlgebra.ι K (b.dualBasis i)) := by
        rw [eq_neg_iff_add_eq_zero]
        exact ExteriorAlgebra.ι_add_mul_swap _ _
      rw [hswap, neg_mul, neg_neg, mul_assoc]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ i, f (b i) • (ExteriorAlgebra.ι K (b.dualBasis i) * y) =
        ExteriorAlgebra.ι K f * y := by
      have hf : ∑ i, f (b i) • ExteriorAlgebra.ι K (b.dualBasis i) = ExteriorAlgebra.ι K f := by
        simp_rw [← map_smul]
        rw [← map_sum]
        congr 1; ext z
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        have hz : ∑ i, b.dualBasis i z • b i = z := by simp [b.sum_repr z]
        conv_rhs => rw [← hz, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      rw [← hf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc]
    rw [hsum1, ← Finset.mul_sum, ihy, mul_smul_comm, Nat.cast_succ, add_smul,
      one_smul, add_comm]

private lemma eq_zero_of_forall_ceContract_eq_zero [CharZero K] {p : ℕ} {a : CECochain K L}
    (ha : a ∈ ExteriorAlgebra.exteriorPower K (p + 1) (Module.Dual K L))
    (h : ∀ x : L, ceContract x a = 0) : a = 0 := by
  have he := euler_op ha
  have hzero : ((p + 1 : ℕ) : K) • a = 0 := by
    rw [← he]
    exact Finset.sum_eq_zero fun i _ => by rw [h, mul_zero]
  have hne : ((p + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  exact (smul_eq_zero.mp hzero).resolve_left hne

private lemma ceDiff_sq_of_mem_exteriorPower [CharZero K] :
    ∀ (p : ℕ) {a : CECochain K L},
      a ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L) →
      ceDiff K L (ceDiff K L a) = 0 := by
  intro p
  induction p with
  | zero =>
    intro a ha
    rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at ha
    rcases ha with ⟨r, rfl⟩
    simp [ceDiff_algebraMap]
  | succ p ih =>
    intro a ha
    have hmem : ceDiff K L (ceDiff K L a) ∈
        ExteriorAlgebra.exteriorPower K (p + 1 + 1 + 1) (Module.Dual K L) :=
      ceDiff_mem_exteriorPower (ceDiff_mem_exteriorPower ha)
    refine eq_zero_of_forall_ceContract_eq_zero hmem fun x => ?_
    have h1 := cartan_magic x (ceDiff K L a)
    have h2 := cartan_magic x a
    have hcomm := ceDiff_ceLieDeriv x a
    have hstep : ceContract x (ceDiff K L (ceDiff K L a)) =
        ceDiff K L (ceDiff K L (ceContract x a)) := by
      have h1' : ceContract x (ceDiff K L (ceDiff K L a)) =
          ceLieDeriv x (ceDiff K L a) - ceDiff K L (ceContract x (ceDiff K L a)) :=
        eq_sub_of_add_eq' h1
      have h2' : ceContract x (ceDiff K L a) = ceLieDeriv x a - ceDiff K L (ceContract x a) :=
        eq_sub_of_add_eq' h2
      rw [h1', h2', map_sub, hcomm]
      abel
    rw [hstep]
    exact ih (ceContract_mem_exteriorPower x ha)

private lemma ceDiff_sq [CharZero K] (a : CECochain K L) :
    ceDiff K L (ceDiff K L a) = 0 := by
  let _ := GradedRing.toDecomposition (self := ExteriorAlgebra.gradedAlgebra K (Module.Dual K L))
  induction a using DirectSum.Decomposition.inductionOn
      (fun i => ExteriorAlgebra.exteriorPower K i (Module.Dual K L)) with
  | zero => simp
  | homogeneous m =>
    exact ceDiff_sq_of_mem_exteriorPower _ m.2
  | add x y hx hy =>
    simp [map_add, hx, hy]

omit [Module.Finite K L] in
private lemma ceShiftedGrading_isInternal :
    DirectSum.IsInternal (ceShiftedGrading K L) := by
  let _ := GradedRing.toDecomposition (self := ExteriorAlgebra.gradedAlgebra K (Module.Dual K L))
  let e : (⨁ p : ℕ, ExteriorAlgebra.exteriorPower K p (Module.Dual K L)) →+
      (⨁ n : ℤ, ceShiftedGrading K L n) :=
    DirectSum.toAddMonoid fun p =>
      (DirectSum.of (fun n => ceShiftedGrading K L n) ((p : ℤ) - 2)).comp
        { toFun := fun x => ⟨x.1, by
            unfold ceShiftedGrading
            have hge : (-2 : ℤ) ≤ (p : ℤ) - 2 := by omega
            simp [hge, x.2]⟩
          map_zero' := Subtype.ext rfl
          map_add' := fun _ _ => Subtype.ext rfl }
  let inv : CECochain K L →+ (⨁ n : ℤ, ceShiftedGrading K L n) :=
    e.comp (DirectSum.decomposeAddEquiv
      (fun p => ExteriorAlgebra.exteriorPower K p (Module.Dual K L))).toAddMonoidHom
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n y =>
      by_cases hn : -2 ≤ n
      · let p : ℕ := (n + 2).toNat
        have hnp : (p : ℤ) - 2 = n := by omega
        have hy : y.1 ∈ ExteriorAlgebra.exteriorPower K p (Module.Dual K L) := by
          have := y.2
          unfold ceShiftedGrading at this
          simpa [hn, p] using this
        simp only [DirectSum.coeAddMonoidHom_of, inv, AddMonoidHom.coe_comp, Function.comp_apply,
          AddEquiv.coe_toAddMonoidHom]
        have hdec : DirectSum.decomposeAddEquiv
            (fun k => ExteriorAlgebra.exteriorPower K k (Module.Dual K L)) y.1 =
            DirectSum.of (fun k => ExteriorAlgebra.exteriorPower K k (Module.Dual K L)) p ⟨y.1, hy⟩ := by
          change DirectSum.decompose _ y.1 = _
          exact DirectSum.decompose_of_mem _ hy
        rw [hdec]
        simp only [e, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        have hof : ∀ {i j : ℤ} (hij : i = j) (u : ceShiftedGrading K L i) (v : ceShiftedGrading K L j),
            u.1 = v.1 →
            DirectSum.of (fun k => ceShiftedGrading K L k) i u =
            DirectSum.of (fun k => ceShiftedGrading K L k) j v := by
          rintro i _ rfl u v huv
          congr 1; exact Subtype.ext huv
        exact hof hnp _ _ rfl
      · have hy0 : y = 0 := by
          apply Subtype.ext
          have := y.2
          unfold ceShiftedGrading at this
          simpa [hn] using this
        subst hy0
        simp
    | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
  · intro a
    induction a using DirectSum.Decomposition.inductionOn
        (fun i => ExteriorAlgebra.exteriorPower K i (Module.Dual K L)) with
    | zero => simp
    | homogeneous m =>
      simp only [inv, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom]
      have hdec : DirectSum.decomposeAddEquiv
          (fun k => ExteriorAlgebra.exteriorPower K k (Module.Dual K L)) m.1 =
          DirectSum.of (fun k => ExteriorAlgebra.exteriorPower K k (Module.Dual K L)) _ m :=
        DirectSum.decompose_of_mem _ m.2
      rw [hdec]
      simp [e, DirectSum.toAddMonoid_of, DirectSum.coeAddMonoidHom_of]
    | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]

end CartanCalculus

/-! ## Section 3: 2-shifted Poisson bracket and dgLa axioms -/

section PoissonDGLA

variable {K : Type u} {L : Type v} [Field K] [LieRing L] [LieAlgebra K L] [Module.Finite K L]

private lemma bilin_dual_symm (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) {M : Type*} [AddCommGroup M] [Module K M]
    (F : L →ₗ[K] L →ₗ[K] M) :
    let b := Module.finBasis K L
    let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
    ∑ i, F (e_dual i) (b i) = ∑ i, F (b i) (e_dual i) := by
  intro b e_dual
  have hexp : ∀ i, e_dual i = ∑ j, B (e_dual j) (e_dual i) • b j := by
    intro i
    conv_lhs => rw [← b.sum_repr (e_dual i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← b.dualBasis_apply]
    exact (LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg)
      (b.dualBasis j) (e_dual i)).symm
  calc
    ∑ i, F (e_dual i) (b i)
      = ∑ i, F (∑ j, B (e_dual j) (e_dual i) • b j) (b i) := by
          refine Finset.sum_congr rfl fun i _ => by conv_lhs => rw [hexp i]
    _ = ∑ i, ∑ j, B (e_dual j) (e_dual i) • F (b j) (b i) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ j, ∑ i, B (e_dual i) (e_dual j) • F (b j) (b i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [hB_symm.eq]
    _ = ∑ j, F (b j) (∑ i, B (e_dual i) (e_dual j) • b i) := by
          simp only [map_sum, map_smul]
    _ = ∑ j, F (b j) (e_dual j) := by
          refine Finset.sum_congr rfl fun j _ => by conv_rhs => rw [hexp j]

private lemma bilin_dual_lie_inv (B : LinearMap.BilinForm K L) (_hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L)
    {M : Type*} [AddCommGroup M] [Module K M] (F : L →ₗ[K] L →ₗ[K] M) (y : L) :
    let b := Module.finBasis K L
    let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
    ∑ i, F ⁅y, b i⁆ (e_dual i) + ∑ i, F (b i) ⁅y, e_dual i⁆ = 0 := by
  intro b e_dual
  have h1 : ∀ i, ⁅y, b i⁆ = ∑ j, B (e_dual j) ⁅y, b i⁆ • b j := by
    intro i
    conv_lhs => rw [← b.sum_repr ⁅y, b i⁆]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [← b.dualBasis_apply]
    exact (LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg)
      (b.dualBasis j) ⁅y, b i⁆).symm
  have h2 : ∀ j, ⁅y, e_dual j⁆ = ∑ i, B ⁅y, e_dual j⁆ (b i) • e_dual i := by
    intro j
    apply (B.toDual hB_nondeg).injective
    apply b.ext
    intro m
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.toDual_def]
    have hterm : ∀ i, B ⁅y, e_dual j⁆ (b i) * B (e_dual i) (b m) =
        if i = m then B ⁅y, e_dual j⁆ (b m) else 0 := by
      intro i
      rw [LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg)]
      by_cases him : i = m
      · subst him; simp
      · simp [him]
    simp_rw [hterm]
    simp
  have h3 : ∀ i j, B (e_dual j) ⁅y, b i⁆ = -B ⁅y, e_dual j⁆ (b i) := by
    intro i j
    have := hB_inv y (e_dual j) (b i)
    rw [this, neg_neg]
  calc
    ∑ i, F ⁅y, b i⁆ (e_dual i) + ∑ j, F (b j) ⁅y, e_dual j⁆
      = ∑ i, F (∑ j, B (e_dual j) ⁅y, b i⁆ • b j) (e_dual i) +
        ∑ j, F (b j) (∑ i, B ⁅y, e_dual j⁆ (b i) • e_dual i) := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by conv_lhs => rw [h1 i]
          · refine Finset.sum_congr rfl fun j _ => by conv_lhs => rw [h2 j]
    _ = ∑ i, ∑ j, B (e_dual j) ⁅y, b i⁆ • F (b j) (e_dual i) +
        ∑ j, ∑ i, B ⁅y, e_dual j⁆ (b i) • F (b j) (e_dual i) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ j, ∑ i, (-B ⁅y, e_dual j⁆ (b i)) • F (b j) (e_dual i) +
        ∑ j, ∑ i, B ⁅y, e_dual j⁆ (b i) • F (b j) (e_dual i) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [h3 i j]
    _ = 0 := by
          simp only [neg_smul, Finset.sum_neg_distrib, neg_add_cancel]

private lemma ceBracket_apply (B : LinearMap.BilinForm K L) (hB_nondeg : B.Nondegenerate)
    (a c : CECochain K L) :
    ceBracket B hB_nondeg a c =
      ∑ i, ceParity K L (ceContract (Module.finBasis K L i) a) *
        ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c := by
  simp only [ceBracket, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
    AlgHom.toLinearMap_apply, LinearMap.mul_apply']

private lemma ceBracket_ι_right (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (a : CECochain K L) (f : Module.Dual K L) :
    ceBracket B hB_nondeg a (ExteriorAlgebra.ι K f) =
      ceParity K L (ceContract ((B.toDual hB_nondeg).symm f) a) := by
  rw [ceBracket_apply]
  set b := Module.finBasis K L
  have hterm : ∀ i, ceParity K L (ceContract (b i) a) *
      ceContract ((B.toDual hB_nondeg).symm (b.dualBasis i)) (ExteriorAlgebra.ι K f) =
      ceParity K L (ceContract (f ((B.toDual hB_nondeg).symm (b.dualBasis i)) • b i) a) := by
    intro i
    rw [ceContract_ι, ← Algebra.commutes, ← Algebra.smul_def, ceContract_smul_left, map_smul]
  simp_rw [hterm]
  rw [← map_sum (ceParity K L), ← ceContract_sum_left]
  apply congrArg (ceParity K L)
  apply congrArg (fun x => ceContract x a)
  conv_rhs => rw [← b.sum_repr ((B.toDual hB_nondeg).symm f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have h1 := LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg) f
    ((B.toDual hB_nondeg).symm (b.dualBasis i))
  have h2 := LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg)
    (b.dualBasis i) ((B.toDual hB_nondeg).symm f)
  rw [← h1, hB_symm.eq, h2, b.dualBasis_apply]

private lemma ceBracket_mem_shifted (B : LinearMap.BilinForm K L) (hB_nondeg : B.Nondegenerate)
    {m n : ℤ} {a c : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L m) (hc : c ∈ ceShiftedGrading K L n) :
    ceBracket B hB_nondeg a c ∈ ceShiftedGrading K L (m + n) := by
  rw [ceBracket_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h1 := ceContract_mem_shifted (Module.finBasis K L i) ha
  have h2 := ceContract_mem_shifted ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) hc
  rw [ceParity_of_mem_shifted h1, smul_mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  unfold ceShiftedGrading at h1 h2 ⊢
  by_cases hm1 : -2 ≤ m - 1
  · rw [if_pos hm1] at h1
    by_cases hn1 : -2 ≤ n - 1
    · rw [if_pos hn1] at h2
      have hmn : -2 ≤ m + n := by omega
      rw [if_pos hmn]
      have hdeg : (m + n + 2).toNat = (m - 1 + 2).toNat + (n - 1 + 2).toNat := by omega
      rw [hdeg, ExteriorAlgebra.exteriorPower, pow_add]
      exact Submodule.mul_mem_mul h1 h2
    · rw [if_neg hn1] at h2
      rw [(Submodule.mem_bot K).mp h2, mul_zero]
      exact Submodule.zero_mem _
  · rw [if_neg hm1] at h1
    rw [(Submodule.mem_bot K).mp h1, zero_mul]
    exact Submodule.zero_mem _

private lemma ceBracket_skew (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) {m n : ℤ} {a c : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L m) (hc : c ∈ ceShiftedGrading K L n) :
    ceBracket B hB_nondeg c a = -(sign K (m * n) • ceBracket B hB_nondeg a c) := by
  rw [ceBracket_apply, ceBracket_apply]
  set b := Module.finBasis K L
  let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
  change ∑ i, ceParity K L (ceContract (b i) c) * ceContract (e_dual i) a =
    -(sign K (m * n) • ∑ i, ceParity K L (ceContract (b i) a) * ceContract (e_dual i) c)
  have hterm_lhs : ∀ i, ceParity K L (ceContract (b i) c) * ceContract (e_dual i) a =
      sign K (n - 1) • (ceContract (b i) c * ceContract (e_dual i) a) := by
    intro i
    rw [ceParity_of_mem_shifted (ceContract_mem_shifted _ hc), smul_mul_assoc]
  have hterm_rhs : ∀ i, ceParity K L (ceContract (b i) a) * ceContract (e_dual i) c =
      sign K (m - 1) • (ceContract (b i) a * ceContract (e_dual i) c) := by
    intro i
    rw [ceParity_of_mem_shifted (ceContract_mem_shifted _ ha), smul_mul_assoc]
  simp_rw [hterm_lhs, hterm_rhs, ← Finset.smul_sum]
  let F : L →ₗ[K] L →ₗ[K] CECochain K L :=
    { toFun := fun x =>
        { toFun := fun y => ceContract x a * ceContract y c
          map_add' := fun y₁ y₂ => by rw [ceContract_add_left, mul_add]
          map_smul' := fun r y => by rw [ceContract_smul_left, mul_smul_comm]; rfl }
      map_add' := fun x₁ x₂ => by ext y; simp [ceContract_add_left, add_mul]
      map_smul' := fun r x => by
        ext y
        change ceContract (r • x) a * ceContract y c = r • (ceContract x a * ceContract y c)
        rw [ceContract_smul_left, smul_mul_assoc] }
  have hcomm : ∑ i, ceContract (b i) c * ceContract (e_dual i) a =
      sign K ((n - 1) * (m - 1)) • ∑ i, ceContract (e_dual i) a * ceContract (b i) c := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ =>
      mul_comm_of_mem_shifted (ceContract_mem_shifted _ hc) (ceContract_mem_shifted _ ha)
  have hsym := bilin_dual_symm B hB_symm hB_nondeg F
  change sign K (n - 1) • ∑ i, ceContract (b i) c * ceContract (e_dual i) a =
    -(sign K (m * n) • (sign K (m - 1) • ∑ i, F (b i) (e_dual i)))
  rw [hcomm, ← hsym, smul_smul, smul_smul, ← neg_smul]
  congr 1
  have h1 : (n - 1) + (n - 1) * (m - 1) = m * (n - 1) := by ring
  have h2 : m * n + (m - 1) = m * (n - 1) + 2 * m + (-1) := by ring
  rw [← sign_add, h1, ← sign_add, h2, sign_add, sign_add, sign_even, sign_neg, sign_one]
  ring

private lemma ceBracket_mul_right (B : LinearMap.BilinForm K L) (hB_nondeg : B.Nondegenerate)
    {m k : ℤ} {a u : CECochain K L} (w : CECochain K L)
    (ha : a ∈ ceShiftedGrading K L m) (hu : u ∈ ceShiftedGrading K L k) :
    ceBracket B hB_nondeg a (u * w) =
      ceBracket B hB_nondeg a u * w + sign K (m * k) • (u * ceBracket B hB_nondeg a w) := by
  set b := Module.finBasis K L
  let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
  rw [ceBracket_apply, ceBracket_apply, ceBracket_apply]
  change ∑ i, ceParity K L (ceContract (b i) a) * ceContract (e_dual i) (u * w) =
    (∑ i, ceParity K L (ceContract (b i) a) * ceContract (e_dual i) u) * w +
    sign K (m * k) • (u * ∑ i, ceParity K L (ceContract (b i) a) * ceContract (e_dual i) w)
  simp only [ceContract_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ceParity_of_mem_shifted hu, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      ceParity_of_mem_shifted (ceContract_mem_shifted (b i) ha), smul_mul_assoc, smul_mul_assoc,
      smul_smul, mul_comm_of_mem_shifted (ceContract_mem_shifted (b i) ha) hu,
      smul_mul_assoc, smul_smul, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    refine congrArg₂ (· • ·) ?_ (mul_assoc _ _ _)
    rw [← sign_add, ← sign_add, ← sign_add]
    congr 1
    ring

private lemma ceBracket_mul_ι_left (B : LinearMap.BilinForm K L) (hB_nondeg : B.Nondegenerate)
    {m : ℤ} {a : CECochain K L} (ha : a ∈ ceShiftedGrading K L m)
    (f : Module.Dual K L) (c : CECochain K L) :
    ceBracket B hB_nondeg a (ExteriorAlgebra.ι K f * c) =
      ceBracket B hB_nondeg a (ExteriorAlgebra.ι K f) * c +
      sign K m • (ExteriorAlgebra.ι K f * ceBracket B hB_nondeg a c) := by
  have hι : ExteriorAlgebra.ι K f ∈ ceShiftedGrading K L (-1) := by
    unfold ceShiftedGrading
    have hge : (-2 : ℤ) ≤ -1 := by omega
    simp [hge, ExteriorAlgebra.exteriorPower]
  have h := ceBracket_mul_right B hB_nondeg c ha hι
  rw [mul_neg_one, sign_neg] at h
  exact h

private lemma ceBracket_jacobi_ι (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) {m n : ℤ} {a c : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L m) (hc : c ∈ ceShiftedGrading K L n) (h : Module.Dual K L) :
    ceBracket B hB_nondeg a (ceBracket B hB_nondeg c (ExteriorAlgebra.ι K h)) =
      ceBracket B hB_nondeg (ceBracket B hB_nondeg a c) (ExteriorAlgebra.ι K h) +
      sign K (m * n) • ceBracket B hB_nondeg c (ceBracket B hB_nondeg a (ExteriorAlgebra.ι K h)) := by
  set b := Module.finBasis K L
  let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
  let x := (B.toDual hB_nondeg).symm h
  rw [ceBracket_ι_right B hB_symm hB_nondeg c h,
      ceBracket_ι_right B hB_symm hB_nondeg (ceBracket B hB_nondeg a c) h,
      ceBracket_ι_right B hB_symm hB_nondeg a h]
  have h1 : ceBracket B hB_nondeg a (ceParity K L (ceContract x c)) =
      - ∑ i, ceParity K L (ceContract (b i) a) * ceParity K L (ceContract (e_dual i) (ceContract x c)) := by
    rw [ceBracket_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [ceContract_ceParity, mul_neg]
  have h2 : ceParity K L (ceContract x (ceBracket B hB_nondeg a c)) =
      ∑ i, ceContract (b i) (ceContract x a) * ceParity K L (ceContract (e_dual i) c) -
      ∑ i, ceParity K L (ceContract (b i) a) * ceParity K L (ceContract (e_dual i) (ceContract x c)) := by
    rw [ceBracket_apply]
    change ceParity K L (ceContract x (∑ i, ceParity K L (ceContract (b i) a) * ceContract (e_dual i) c)) = _
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ceContract_mul, ceContract_ceParity, ceParity_involutive, map_add, map_mul, map_mul,
      map_neg, ceParity_involutive]
    have ha1 : ceContract x (ceContract (b i) a) = -ceContract (b i) (ceContract x a) :=
      eq_neg_of_add_eq_zero_left (ceContract_anticomm x (b i) a)
    have hc1 : ceContract x (ceContract (e_dual i) c) = -ceContract (e_dual i) (ceContract x c) :=
      eq_neg_of_add_eq_zero_left (ceContract_anticomm x (e_dual i) c)
    rw [ha1, hc1, map_neg, neg_neg, mul_neg, sub_eq_add_neg]
  have h3 : sign K (m * n) • ceBracket B hB_nondeg c (ceParity K L (ceContract x a)) =
      - ∑ i, ceContract (b i) (ceContract x a) * ceParity K L (ceContract (e_dual i) c) := by
    have hmem_xa : ceParity K L (ceContract x a) ∈ ceShiftedGrading K L (m - 1) := by
      rw [ceParity_of_mem_shifted (ceContract_mem_shifted x ha)]
      exact Submodule.smul_mem _ _ (ceContract_mem_shifted x ha)
    rw [ceBracket_skew B hB_symm hB_nondeg hmem_xa hc, smul_neg, smul_smul, ceBracket_apply]
    change -((sign K (m * n) * sign K ((m - 1) * n)) •
        ∑ i, ceParity K L (ceContract (b i) (ceParity K L (ceContract x a))) * ceContract (e_dual i) c) =
      - ∑ i, ceContract (b i) (ceContract x a) * ceParity K L (ceContract (e_dual i) c)
    rw [Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ceContract_ceParity, map_neg, ceParity_involutive, neg_mul, smul_neg,
      ceParity_of_mem_shifted (ceContract_mem_shifted (e_dual i) hc), mul_smul_comm, ← neg_smul]
    congr 1
    have hexp : m * n + (m - 1) * n = 2 * (m * n) + (-n) := by ring
    have hsub : n - 1 = n + (-1) := by omega
    rw [← sign_add, hexp, sign_add, sign_even, one_mul, sign_neg, hsub, sign_add, sign_neg,
      sign_one]
    ring
  rw [h1, h2, h3]
  abel

private lemma ceBracket_jacobi_of_mem_exteriorPower (B : LinearMap.BilinForm K L)
    (hB_symm : B.IsSymm) (hB_nondeg : B.Nondegenerate)
    {m n : ℤ} {a c : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L m) (hc : c ∈ ceShiftedGrading K L n)
    {k : ℕ} {z : CECochain K L} (hz : z ∈ ExteriorAlgebra.exteriorPower K k (Module.Dual K L)) :
    ceBracket B hB_nondeg a (ceBracket B hB_nondeg c z) =
      ceBracket B hB_nondeg (ceBracket B hB_nondeg a c) z +
      sign K (m * n) • ceBracket B hB_nondeg c (ceBracket B hB_nondeg a z) := by
  induction hz using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simp [ceBracket_apply, ceContract_algebraMap]
  | add u v _ _ _ hu hv =>
    simp only [map_add, hu, hv, smul_add]
    abel
  | mem_mul u hu j v _ ihv =>
    rcases hu with ⟨f, rfl⟩
    have hac : ceBracket B hB_nondeg a c ∈ ceShiftedGrading K L (m + n) :=
      ceBracket_mem_shifted B hB_nondeg ha hc
    have hι : ExteriorAlgebra.ι K f ∈ ceShiftedGrading K L (-1) := by
      unfold ceShiftedGrading
      have hge : (-2 : ℤ) ≤ -1 := by omega
      simp [hge, ExteriorAlgebra.exteriorPower]
    have hcf : ceBracket B hB_nondeg c (ExteriorAlgebra.ι K f) ∈ ceShiftedGrading K L (n - 1) :=
      ceBracket_mem_shifted B hB_nondeg hc hι
    have haf : ceBracket B hB_nondeg a (ExteriorAlgebra.ι K f) ∈ ceShiftedGrading K L (m - 1) :=
      ceBracket_mem_shifted B hB_nondeg ha hι
    rw [ceBracket_mul_ι_left B hB_nondeg hc f v, map_add, map_smul,
        ceBracket_mul_right B hB_nondeg v ha hcf,
        ceBracket_mul_ι_left B hB_nondeg ha f (ceBracket B hB_nondeg c v),
        ceBracket_mul_ι_left B hB_nondeg hac f v,
        ceBracket_mul_ι_left B hB_nondeg ha f v, map_add, map_smul,
        ceBracket_mul_right B hB_nondeg v hc haf,
        ceBracket_mul_ι_left B hB_nondeg hc f (ceBracket B hB_nondeg a v)]
    rw [ceBracket_jacobi_ι B hB_symm hB_nondeg ha hc f, ihv]
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hs2 : sign K n * sign K m = sign K (m + n) := by rw [mul_comm, sign_add]
    have hs3 : sign K (m * n) * sign K (n * (m - 1)) = sign K n := by
      rw [← sign_add]
      have hexp : m * n + n * (m - 1) = 2 * (m * n) + (-n) := by ring
      rw [hexp, sign_add, sign_even, one_mul, sign_neg]
    have hs4 : sign K (m * n) * sign K m = sign K (m * (n - 1)) := by
      rw [← sign_add]
      have hexp : m * n + m = m * (n - 1) + 2 * m := by ring
      rw [hexp, sign_add, sign_even, mul_one]
    have hs_last : sign K n * (sign K m * sign K (m * n)) =
        sign K (m * n) * (sign K m * sign K n) := by ring
    rw [hs2, hs3, hs4, hs_last]
    abel

private lemma ceBracket_jacobi (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) {m n p : ℤ} {a c z : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L m) (hc : c ∈ ceShiftedGrading K L n)
    (_hz : z ∈ ceShiftedGrading K L p) :
    ceBracket B hB_nondeg a (ceBracket B hB_nondeg c z) =
      ceBracket B hB_nondeg (ceBracket B hB_nondeg a c) z +
      sign K (m * n) • ceBracket B hB_nondeg c (ceBracket B hB_nondeg a z) := by
  clear _hz
  let _ := GradedRing.toDecomposition (self := ExteriorAlgebra.gradedAlgebra K (Module.Dual K L))
  induction z using DirectSum.Decomposition.inductionOn
      (fun i => ExteriorAlgebra.exteriorPower K i (Module.Dual K L)) with
  | zero => simp
  | homogeneous m =>
    exact ceBracket_jacobi_of_mem_exteriorPower B hB_symm hB_nondeg ha hc m.2
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, smul_add]
    abel

private noncomputable def ceBracketError (B : LinearMap.BilinForm K L) (hB_nondeg : B.Nondegenerate)
    (a c : CECochain K L) : CECochain K L :=
  let b := Module.finBasis K L
  let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
  ∑ i, (ceContract (b i) a * ceLieDeriv (e_dual i) c -
    ceParity K L (ceLieDeriv (b i) a) * ceContract (e_dual i) c)

private lemma ceBracketError_ι_ι (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) (f g : Module.Dual K L) :
    ceBracketError B hB_nondeg (ExteriorAlgebra.ι K f) (ExteriorAlgebra.ι K g) = 0 := by
  set b := Module.finBasis K L
  let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
  let x := (B.toDual hB_nondeg).symm f
  let y := (B.toDual hB_nondeg).symm g
  unfold ceBracketError
  change ∑ i, (ceContract (b i) (ExteriorAlgebra.ι K f) * ceLieDeriv (e_dual i) (ExteriorAlgebra.ι K g) -
    ceParity K L (ceLieDeriv (b i) (ExteriorAlgebra.ι K f)) *
      ceContract (e_dual i) (ExteriorAlgebra.ι K g)) = 0
  have hterm : ∀ i,
      ceContract (b i) (ExteriorAlgebra.ι K f) * ceLieDeriv (e_dual i) (ExteriorAlgebra.ι K g) -
        ceParity K L (ceLieDeriv (b i) (ExteriorAlgebra.ι K f)) *
          ceContract (e_dual i) (ExteriorAlgebra.ι K g) =
      ExteriorAlgebra.ι K (f (b i) • coadjointLinear (e_dual i) g +
        g (e_dual i) • coadjointLinear (b i) f) := by
    intro i
    rw [ceContract_ι, ceLieDeriv_ι, ceLieDeriv_ι, ceParity_ι, ceContract_ι,
      ← Algebra.smul_def, neg_mul, sub_neg_eq_add, ← Algebra.commutes, ← Algebra.smul_def,
      map_add, map_smul, map_smul]
  simp_rw [hterm]
  rw [← map_sum]
  suffices ∑ i, (f (b i) • coadjointLinear (e_dual i) g +
      g (e_dual i) • coadjointLinear (b i) f) = 0 by
    rw [this, map_zero]
  ext z
  simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    coadjointLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Finset.sum_add_distrib]
  have hx : ∑ i, f (b i) • e_dual i = x := by
    apply (B.toDual hB_nondeg).injective
    apply b.ext
    intro m
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.toDual_def, x]
    rw [LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg)]
    have ht : ∀ i, f (b i) * B (e_dual i) (b m) = if i = m then f (b m) else 0 := by
      intro i
      rw [LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg)]
      by_cases him : i = m
      · subst him; simp
      · simp [him]
    simp_rw [ht]
    simp
  have hy : ∑ i, g (e_dual i) • b i = y := by
    conv_rhs => rw [← b.sum_repr y]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have h1 := LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg) g (e_dual i)
    have h2 := LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg)
      (b.dualBasis i) y
    rw [← h1, hB_symm.eq, h2, b.dualBasis_apply]
  have hs1 : ∑ i, f (b i) * -g ⁅e_dual i, z⁆ = -g ⁅x, z⁆ := by
    rw [← hx, sum_lie, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_lie, map_smul, smul_eq_mul]; ring
  have hs2 : ∑ i, g (e_dual i) * -f ⁅b i, z⁆ = -f ⁅y, z⁆ := by
    rw [← hy, sum_lie, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [smul_lie, map_smul, smul_eq_mul]; ring
  rw [hs1, hs2]
  have hfx : f ⁅y, z⁆ = B x ⁅y, z⁆ :=
    (LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg) f ⁅y, z⁆).symm
  have hgy : g ⁅x, z⁆ = B y ⁅x, z⁆ :=
    (LinearMap.BilinForm.apply_toDual_symm_apply (B := B) (hB := hB_nondeg) g ⁅x, z⁆).symm
  rw [hfx, hgy]
  have hinv1 := hB_inv x y z
  have hinv2 := hB_inv y x z
  have hskew : B ⁅y, x⁆ z = -B ⁅x, y⁆ z := by rw [← lie_skew x y, map_neg, LinearMap.neg_apply, neg_neg]
  have e1 : B y ⁅x, z⁆ = -B ⁅x, y⁆ z := by rw [hinv1, neg_neg]
  have e2 : B x ⁅y, z⁆ = B ⁅x, y⁆ z := by rw [← neg_neg (B x ⁅y, z⁆), ← hinv2, hskew, neg_neg]
  rw [e1, e2]
  ring

private lemma ceBracketError_eq_zero_ι_left (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L)
    (f : Module.Dual K L) (c : CECochain K L) :
    ceBracketError B hB_nondeg (ExteriorAlgebra.ι K f) c = 0 := by
  let _ := GradedRing.toDecomposition (self := ExteriorAlgebra.gradedAlgebra K (Module.Dual K L))
  have hpow : ∀ (k : ℕ) {w : CECochain K L},
      w ∈ ExteriorAlgebra.exteriorPower K k (Module.Dual K L) →
      ceBracketError B hB_nondeg (ExteriorAlgebra.ι K f) w = 0 := by
    intro k w hw
    induction hw using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      simp [ceBracketError, ceLieDeriv_algebraMap, ceContract_algebraMap]
    | add u v _ _ _ hu hv =>
      unfold ceBracketError at hu hv ⊢
      simp only [map_add, mul_add, sub_eq_add_neg, neg_add, Finset.sum_add_distrib] at hu hv ⊢
      calc
        ∑ i, ceContract (Module.finBasis K L i) (ExteriorAlgebra.ι K f) *
            ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) u +
          ∑ i, ceContract (Module.finBasis K L i) (ExteriorAlgebra.ι K f) *
            ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) v +
          (∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) (ExteriorAlgebra.ι K f)) *
            ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) u) +
          ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) (ExteriorAlgebra.ι K f)) *
            ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) v))
          = (∑ i, ceContract (Module.finBasis K L i) (ExteriorAlgebra.ι K f) *
              ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) u +
            ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) (ExteriorAlgebra.ι K f)) *
              ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) u)) +
            (∑ i, ceContract (Module.finBasis K L i) (ExteriorAlgebra.ι K f) *
              ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) v +
            ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) (ExteriorAlgebra.ι K f)) *
              ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) v)) := by
            abel
        _ = 0 := by rw [hu, hv, add_zero]
    | mem_mul u hu j v _ ihv =>
      rcases hu with ⟨g, rfl⟩
      have hstep : ceBracketError B hB_nondeg (ExteriorAlgebra.ι K f) (ExteriorAlgebra.ι K g * v) =
          ceBracketError B hB_nondeg (ExteriorAlgebra.ι K f) (ExteriorAlgebra.ι K g) * v +
          ExteriorAlgebra.ι K g * ceBracketError B hB_nondeg (ExteriorAlgebra.ι K f) v := by
        unfold ceBracketError
        simp only [ceLieDeriv_mul, ceContract_mul, ceParity_ι, mul_add, Finset.sum_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ceContract_ι, ceLieDeriv_ι, ceParity_ι, sub_mul, mul_sub, neg_mul, mul_neg,
          neg_neg, ← mul_assoc]
        rw [Algebra.commutes (f (Module.finBasis K L i)) (ExteriorAlgebra.ι K g)]
        have hswap : ExteriorAlgebra.ι K (coadjointLinear (Module.finBasis K L i) f) *
            ExteriorAlgebra.ι K g =
            -(ExteriorAlgebra.ι K g * ExteriorAlgebra.ι K (coadjointLinear (Module.finBasis K L i) f)) := by
          rw [eq_neg_iff_add_eq_zero]
          exact ExteriorAlgebra.ι_add_mul_swap _ _
        rw [hswap, neg_mul]
        abel
      rw [hstep, ceBracketError_ι_ι B hB_symm hB_nondeg hB_inv f g, ihv, zero_mul, mul_zero,
        add_zero]
  induction c using DirectSum.Decomposition.inductionOn
      (fun i => ExteriorAlgebra.exteriorPower K i (Module.Dual K L)) with
  | zero => simp [ceBracketError]
  | homogeneous m => exact hpow _ m.2
  | add c₁ c₂ h₁ h₂ =>
    unfold ceBracketError at h₁ h₂ ⊢
    simp only [map_add, mul_add, sub_eq_add_neg, neg_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
    calc
      ∑ i, ceContract (Module.finBasis K L i) (ExteriorAlgebra.ι K f) *
          ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c₁ +
        ∑ i, ceContract (Module.finBasis K L i) (ExteriorAlgebra.ι K f) *
          ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c₂ +
        (∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) (ExteriorAlgebra.ι K f)) *
          ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c₁) +
        ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) (ExteriorAlgebra.ι K f)) *
          ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c₂))
        = (∑ i, ceContract (Module.finBasis K L i) (ExteriorAlgebra.ι K f) *
            ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c₁ +
          ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) (ExteriorAlgebra.ι K f)) *
            ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c₁)) +
          (∑ i, ceContract (Module.finBasis K L i) (ExteriorAlgebra.ι K f) *
            ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c₂ +
          ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) (ExteriorAlgebra.ι K f)) *
            ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c₂)) := by
          abel
      _ = 0 := by rw [h₁, h₂, add_zero]

private lemma ceBracketError_eq_zero (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L)
    (a c : CECochain K L) :
    ceBracketError B hB_nondeg a c = 0 := by
  let _ := GradedRing.toDecomposition (self := ExteriorAlgebra.gradedAlgebra K (Module.Dual K L))
  have hpow : ∀ (k : ℕ) {w : CECochain K L},
      w ∈ ExteriorAlgebra.exteriorPower K k (Module.Dual K L) →
      ceBracketError B hB_nondeg w c = 0 := by
    intro k w hw
    induction hw using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      simp [ceBracketError, ceLieDeriv_algebraMap, ceContract_algebraMap]
    | add u v _ _ _ hu hv =>
      unfold ceBracketError at hu hv ⊢
      simp only [map_add, add_mul, sub_eq_add_neg, neg_add, Finset.sum_add_distrib] at hu hv ⊢
      calc
        ∑ i, ceContract (Module.finBasis K L i) u *
            ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c +
          ∑ i, ceContract (Module.finBasis K L i) v *
            ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c +
          (∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) u) *
            ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c) +
          ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) v) *
            ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c))
          = (∑ i, ceContract (Module.finBasis K L i) u *
              ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c +
            ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) u) *
              ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c)) +
            (∑ i, ceContract (Module.finBasis K L i) v *
              ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c +
            ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) v) *
              ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c)) := by
            abel
        _ = 0 := by rw [hu, hv, add_zero]
    | mem_mul u hu j v _ ihv =>
      rcases hu with ⟨f, rfl⟩
      have hstep : ceBracketError B hB_nondeg (ExteriorAlgebra.ι K f * v) c =
          v * ceBracketError B hB_nondeg (ExteriorAlgebra.ι K f) c -
          ExteriorAlgebra.ι K f * ceBracketError B hB_nondeg v c := by
        unfold ceBracketError
        simp only [ceContract_mul, ceLieDeriv_mul, ceParity_ι, map_add, map_mul,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ceContract_ι, ceLieDeriv_ι, ceParity_ι, neg_mul, neg_mul, neg_mul,
          add_mul, add_mul, neg_mul, neg_mul, mul_sub, mul_sub,
          Algebra.commutes (f (Module.finBasis K L i)) v,
          ι_mul_eq_ceParity_mul_ι (coadjointLinear (Module.finBasis K L i) f) (ceParity K L v),
          ceParity_involutive]
        simp only [neg_mul, mul_neg, mul_assoc]
        abel
      rw [hstep, ceBracketError_eq_zero_ι_left B hB_symm hB_nondeg hB_inv f c, ihv,
        mul_zero, mul_zero, sub_self]
  induction a using DirectSum.Decomposition.inductionOn
      (fun i => ExteriorAlgebra.exteriorPower K i (Module.Dual K L)) with
  | zero => simp [ceBracketError]
  | homogeneous m => exact hpow _ m.2
  | add a₁ a₂ h₁ h₂ =>
    unfold ceBracketError at h₁ h₂ ⊢
    simp only [map_add, add_mul, sub_eq_add_neg, neg_add, Finset.sum_add_distrib] at h₁ h₂ ⊢
    calc
      ∑ i, ceContract (Module.finBasis K L i) a₁ *
          ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c +
        ∑ i, ceContract (Module.finBasis K L i) a₂ *
          ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c +
        (∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) a₁) *
          ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c) +
        ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) a₂) *
          ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c))
        = (∑ i, ceContract (Module.finBasis K L i) a₁ *
            ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c +
          ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) a₁) *
            ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c)) +
          (∑ i, ceContract (Module.finBasis K L i) a₂ *
            ceLieDeriv ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c +
          ∑ i, -(ceParity K L (ceLieDeriv (Module.finBasis K L i) a₂) *
            ceContract ((B.toDual hB_nondeg).symm ((Module.finBasis K L).dualBasis i)) c)) := by
          abel
      _ = 0 := by rw [h₁, h₂, add_zero]

private lemma ceDiff_ceBracket [CharZero K] (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L)
    {m n : ℤ} {a c : CECochain K L}
    (ha : a ∈ ceShiftedGrading K L m) (_hc : c ∈ ceShiftedGrading K L n) :
    ceDiff K L (ceBracket B hB_nondeg a c) =
      ceBracket B hB_nondeg (ceDiff K L a) c +
      sign K m • ceBracket B hB_nondeg a (ceDiff K L c) := by
  set b := Module.finBasis K L
  let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
  have h1 : ceDiff K L (ceBracket B hB_nondeg a c) -
      (ceBracket B hB_nondeg (ceDiff K L a) c +
        ceBracket B hB_nondeg (ceParity K L a) (ceDiff K L c)) =
      ceBracketError B hB_nondeg a c := by
    rw [ceBracket_apply, ceBracket_apply, ceBracket_apply, map_sum]
    unfold ceBracketError
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ceDiff_mul, ceDiff_ceParity, ceParity_involutive, ceContract_ceParity,
      map_neg, ceParity_involutive, neg_mul]
    have hm1 : ceDiff K L (ceContract (b i) a) =
        ceLieDeriv (b i) a - ceContract (b i) (ceDiff K L a) :=
      eq_sub_of_add_eq (cartan_magic (b i) a)
    have hm2 : ceDiff K L (ceContract (e_dual i) c) =
        ceLieDeriv (e_dual i) c - ceContract (e_dual i) (ceDiff K L c) :=
      eq_sub_of_add_eq (cartan_magic (e_dual i) c)
    rw [hm1, hm2, map_sub, sub_mul, mul_sub, neg_sub]
    dsimp only [b, e_dual]
    simp only [neg_mul]
    abel
  have herr := ceBracketError_eq_zero B hB_symm hB_nondeg hB_inv a c
  rw [herr, sub_eq_zero] at h1
  rw [h1, ceParity_of_mem_shifted ha, map_smul, LinearMap.smul_apply]

private lemma ce_isDGLA [CharZero K] (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) :
    IsDGLA K (CECochain K L) (ceShiftedGrading K L) (ceDiff K L) (ceBracket B hB_nondeg) :=
  ⟨ceShiftedGrading_isInternal,
   fun _ _ ha => ceDiff_mem_shifted ha,
   ceDiff_sq,
   fun _ _ _ _ ha hc => ceBracket_mem_shifted B hB_nondeg ha hc,
   fun _ _ _ _ ha hc => ceBracket_skew B hB_symm hB_nondeg ha hc,
   fun _ _ _ _ _ _ ha hc hz => ceBracket_jacobi B hB_symm hB_nondeg ha hc hz,
   fun _ _ _ _ ha hc => ceDiff_ceBracket B hB_symm hB_nondeg hB_inv ha hc⟩

end PoissonDGLA

/-! ## Section 4: Direct Casimir proof that `{I*, I*} = 0` -/

section InvariantBracketVanishing

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [Module.Finite K L] [LieAlgebra.IsSemisimple K L]

private lemma killing_casimir_eq_id (x : L) :
    let b := Module.finBasis K L
    let hK := LieAlgebra.IsKilling.killingForm_nondegenerate K L
    let u_dual := fun r => ((killingForm K L).toDual hK).symm (b.dualBasis r)
    ∑ r, ⁅b r, ⁅u_dual r, x⁆⁆ = x := by
  intro b hK u_dual
  rw [← sub_eq_zero]
  apply hK.1
  intro y
  rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
  have hterm : ∀ r, killingForm K L ⁅b r, ⁅u_dual r, x⁆⁆ y =
      b.dualBasis r ((LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) (b r)) := by
    intro r
    have hinv := LieModule.traceForm_lieInvariant K L L
    have h1 : killingForm K L ⁅b r, ⁅u_dual r, x⁆⁆ y =
        -killingForm K L ⁅u_dual r, x⁆ ⁅b r, y⁆ := hinv (b r) ⁅u_dual r, x⁆ y
    have h2 : -killingForm K L ⁅u_dual r, x⁆ ⁅b r, y⁆ =
        killingForm K L ⁅x, u_dual r⁆ ⁅b r, y⁆ := by
      rw [← lie_skew x (u_dual r), map_neg, LinearMap.neg_apply]
    have h3 : killingForm K L ⁅x, u_dual r⁆ ⁅b r, y⁆ =
        -killingForm K L (u_dual r) ⁅x, ⁅b r, y⁆⁆ := hinv x (u_dual r) ⁅b r, y⁆
    have h4 : -killingForm K L (u_dual r) ⁅x, ⁅b r, y⁆⁆ =
        killingForm K L (u_dual r) ⁅x, ⁅y, b r⁆⁆ := by
      rw [← lie_skew y (b r), lie_neg, map_neg]
    rw [h1, h2, h3, h4]
    exact LinearMap.BilinForm.apply_toDual_symm_apply (B := killingForm K L) (hB := hK)
      (b.dualBasis r) ⁅x, ⁅y, b r⁆⁆
  simp_rw [hterm]
  have htr : ∑ r, b.dualBasis r ((LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) (b r)) =
      LinearMap.trace K L (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) := by
    rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [LinearMap.toMatrix_apply]
  rw [htr]
  change LinearMap.trace K L (LieAlgebra.ad K L x ∘ₗ LieAlgebra.ad K L y) -
      killingForm K L x y = 0
  rw [LieModule.traceForm_apply_apply]
  exact sub_self _

omit [CharZero K] [LieAlgebra.IsSemisimple K L] in
private lemma ceDiff_eq_zero_of_invariant {a : CECochain K L}
    (ha : ∀ x : L, ceLieDeriv x a = 0) : ceDiff K L a = 0 := by
  simp [ceDiff_apply, ha]

private lemma ceBracket_eq_zero_of_invariant (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L)
    {a c : CECochain K L}
    (ha : ∀ x : L, ceLieDeriv x a = 0) (hc : ∀ x : L, ceLieDeriv x c = 0) :
    ceBracket B hB_nondeg a c = 0 := by
  set b := Module.finBasis K L
  let hK := LieAlgebra.IsKilling.killingForm_nondegenerate K L
  have hK_symm : (killingForm K L).IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L L)
  let hK_inv := LieModule.traceForm_lieInvariant K L L
  let u_dual := fun r => ((killingForm K L).toDual hK).symm (b.dualBasis r)
  let e_dual := fun i => (B.toDual hB_nondeg).symm (b.dualBasis i)
  have hda : ceDiff K L a = 0 := ceDiff_eq_zero_of_invariant ha
  have hdc : ceDiff K L c = 0 := ceDiff_eq_zero_of_invariant hc
  have hd_con_a : ∀ z : L, ceDiff K L (ceContract z a) = 0 := fun z => by
    have h := cartan_magic z a
    rw [hda, map_zero, add_zero, ha z] at h
    exact h
  have hd_con_c : ∀ z : L, ceDiff K L (ceContract z c) = 0 := fun z => by
    have h := cartan_magic z c
    rw [hdc, map_zero, add_zero, hc z] at h
    exact h
  let η : L → CECochain K L := fun x =>
    ∑ r, ceContract (b r) (ceContract ⁅u_dual r, x⁆ a)
  have hdη : ∀ x : L, ceDiff K L (η x) = ceContract x a := by
    intro x
    simp only [η, map_sum]
    have hterm : ∀ r, ceDiff K L (ceContract (b r) (ceContract ⁅u_dual r, x⁆ a)) =
        ceContract ⁅b r, ⁅u_dual r, x⁆⁆ a := by
      intro r
      have h1 := cartan_magic (b r) (ceContract ⁅u_dual r, x⁆ a)
      rw [hd_con_a, map_zero, add_zero] at h1
      rw [h1]
      have h2 := ceLieDeriv_ceContract (b r) ⁅u_dual r, x⁆ a
      rw [ha (b r), map_zero, sub_zero] at h2
      exact h2
    simp_rw [hterm, ← ceContract_sum_left]
    rw [killing_casimir_eq_id x]
  let Γ : CECochain K L := - ∑ i, ceParity K L (η (b i)) * ceContract (e_dual i) c
  have hdΓ : ceDiff K L Γ = ceBracket B hB_nondeg a c := by
    simp only [Γ, map_neg, map_sum, ceBracket_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ceDiff_mul, ceDiff_ceParity, hdη (b i), hd_con_c (e_dual i), mul_zero, add_zero,
      neg_mul, neg_neg]
  have hLΓ : ∀ y : L, ceLieDeriv y Γ = 0 := by
    intro y
    simp only [Γ, map_neg, map_sum, neg_eq_zero]
    have hLη : ∀ x : L, ceLieDeriv y (η x) =
        ∑ r, (ceContract ⁅y, b r⁆ (ceContract ⁅u_dual r, x⁆ a) +
          ceContract (b r) (ceContract ⁅⁅y, u_dual r⁆, x⁆ a) +
          ceContract (b r) (ceContract ⁅u_dual r, ⁅y, x⁆⁆ a)) := by
      intro x
      simp only [η, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 := ceLieDeriv_ceContract y (b r) (ceContract ⁅u_dual r, x⁆ a)
      have h2 := ceLieDeriv_ceContract y ⁅u_dual r, x⁆ a
      rw [ha y, map_zero, sub_zero] at h2
      have h3 : ceLieDeriv y (ceContract (b r) (ceContract ⁅u_dual r, x⁆ a)) =
          ceContract ⁅y, b r⁆ (ceContract ⁅u_dual r, x⁆ a) +
          ceContract (b r) (ceContract ⁅y, ⁅u_dual r, x⁆⁆ a) := by
        rw [← h2]
        exact eq_add_of_sub_eq h1
      rw [h3, leibniz_lie y (u_dual r) x, ceContract_add_left, map_add]
      abel
    have hLη_simp : ∀ x : L, ceLieDeriv y (η x) = η ⁅y, x⁆ := by
      intro x
      rw [hLη x]
      simp only [Finset.sum_add_distrib]
      let F_K : L →ₗ[K] L →ₗ[K] CECochain K L :=
        { toFun := fun u =>
            { toFun := fun v => ceContract u (ceContract ⁅v, x⁆ a)
              map_add' := fun v₁ v₂ => by rw [add_lie, ceContract_add_left, map_add]
              map_smul' := fun s v => by rw [smul_lie, ceContract_smul_left, map_smul]; rfl }
          map_add' := fun u₁ u₂ => by ext v; simp [ceContract_add_left]
          map_smul' := fun s u => by ext v; simp [ceContract_smul_left] }
      have hK_zero := bilin_dual_lie_inv (killingForm K L) hK_symm hK hK_inv F_K y
      change (∑ r, F_K ⁅y, b r⁆ (u_dual r) + ∑ r, F_K (b r) ⁅y, u_dual r⁆) + η ⁅y, x⁆ = η ⁅y, x⁆
      rw [hK_zero, zero_add]
    have hterm : ∀ i, ceLieDeriv y (ceParity K L (η (b i)) * ceContract (e_dual i) c) =
        ceParity K L (η ⁅y, b i⁆) * ceContract (e_dual i) c +
        ceParity K L (η (b i)) * ceContract ⁅y, e_dual i⁆ c := by
      intro i
      rw [ceLieDeriv_mul, ceLieDeriv_ceParity, hLη_simp (b i)]
      have h2 := ceLieDeriv_ceContract y (e_dual i) c
      rw [hc y, map_zero, sub_zero] at h2
      rw [h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    let ηLin : L →ₗ[K] CECochain K L :=
      { toFun := η
        map_add' := fun x₁ x₂ => by
          simp only [η, lie_add, ceContract_add_left, map_add, Finset.sum_add_distrib]
        map_smul' := fun s x => by
          simp only [η, lie_smul, ceContract_smul_left, map_smul, Finset.smul_sum, RingHom.id_apply] }
    let F_B : L →ₗ[K] L →ₗ[K] CECochain K L :=
      { toFun := fun u =>
          { toFun := fun v => ceParity K L (ηLin u) * ceContract v c
            map_add' := fun v₁ v₂ => by rw [ceContract_add_left, mul_add]
            map_smul' := fun s v => by rw [ceContract_smul_left, mul_smul_comm]; rfl }
        map_add' := fun u₁ u₂ => by ext v; simp [map_add, add_mul]
        map_smul' := fun s u => by ext v; simp [map_smul] }
    exact bilin_dual_lie_inv B hB_symm hB_nondeg hB_inv F_B y
  rw [← hdΓ]
  exact ceDiff_eq_zero_of_invariant hLΓ

end InvariantBracketVanishing

/-! ## Section 5: Weyl complete reducibility, quasi-isomorphism, and formality -/

section WeylAndFormality

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [Module.Finite K L] [LieAlgebra.IsSemisimple K L]

private lemma lie_top_eq_top :
    (⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ : LieIdeal K L) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← killing_casimir_eq_id (K := K) x]
  refine Submodule.sum_mem _ fun r _ => ?_
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

private def moduleKernel (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] : LieIdeal K L where
  carrier := { x : L | ∀ v : V, ⁅x, v⁆ = 0 }
  zero_mem' := fun v => zero_lie v
  add_mem' := fun hx hy v => by rw [add_lie, hx v, hy v, add_zero]
  smul_mem' := fun r x hx v => by rw [smul_lie, hx v, smul_zero]
  lie_mem := fun {x y} hy v => by rw [lie_lie, hy v, hy ⁅x, v⁆, lie_zero, sub_zero]

private lemma trivial_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (hdim : Module.finrank K V = 1)
    (x : L) (v : V) : ⁅x, v⁆ = 0 := by
  have hcomm : ∀ f g : Module.End K V, f * g = g * f := by
    have _ : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
    let e : V ≃ₗ[K] K := LinearEquiv.ofFinrankEq V K (by rw [hdim, Module.finrank_self])
    intro f g
    ext w
    apply e.injective
    have hf : ∀ u : V, e (f u) = e (f (e.symm 1)) * e u := by
      intro u
      have hu : u = e u • e.symm 1 := by
        apply e.injective; simp
      conv_lhs => rw [hu, map_smul, map_smul, smul_eq_mul, mul_comm]
    have hg : ∀ u : V, e (g u) = e (g (e.symm 1)) * e u := by
      intro u
      have hu : u = e u • e.symm 1 := by
        apply e.injective; simp
      conv_lhs => rw [hu, map_smul, map_smul, smul_eq_mul, mul_comm]
    rw [Module.End.mul_apply, Module.End.mul_apply, hf (g w), hg w, hg (f w), hf w]
    ring
  have hker : (⊤ : LieIdeal K L) ≤ moduleKernel (K := K) (L := L) V := by
    rw [← lie_top_eq_top (K := K) (L := L), LieSubmodule.lieIdeal_oper_eq_span,
      LieSubmodule.lieSpan_le]
    rintro _ ⟨a, b, rfl⟩
    intro w
    rw [lie_lie]
    let fa : Module.End K V :=
      { toFun := fun u => ⁅a, u⁆, map_add' := lie_add a, map_smul' := fun r => lie_smul r a }
    let fb : Module.End K V :=
      { toFun := fun u => ⁅b, u⁆, map_add' := lie_add b, map_smul' := fun r => lie_smul r b }
    have hc : fa (fb w) = fb (fa w) := LinearMap.congr_fun (hcomm fa fb) w
    change fa (fb w) - fb (fa w) = 0
    rw [hc, sub_self]
  exact hker (LieSubmodule.mem_top x) v

private lemma traceForm_nondegenerate_on_faithful_ideal {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [Module.Finite K V]
    (hV : ∃ x : L, ∃ v : V, ⁅x, v⁆ ≠ 0) :
    let L₁ : LieIdeal K L := (moduleKernel (K := K) (L := L) V).killingCompl
    Nontrivial L₁ ∧ (LieModule.traceForm K L₁ V).Nondegenerate := by
  let K_V : LieIdeal K L := moduleKernel (K := K) (L := L) V
  intro L₁
  have hcompl : IsCompl K_V L₁ := LieIdeal.isCompl_killingCompl K_V
  have hnt : Nontrivial L₁ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hL₁_bot : L₁ = ⊥ := eq_bot_iff.mpr fun x hx =>
      (LieSubmodule.mem_bot x).mpr (congrArg Subtype.val (@Subsingleton.elim L₁ hsub ⟨x, hx⟩ 0))
    have hK_top : K_V = ⊤ := by
      have := hcompl.codisjoint.eq_top
      rwa [hL₁_bot, sup_bot_eq] at this
    rcases hV with ⟨x, v, hxv⟩
    have hx : x ∈ K_V := hK_top.symm ▸ LieSubmodule.mem_top x
    exact hxv (hx v)
  refine ⟨hnt, ?_⟩
  let β := LieModule.traceForm K L₁ V
  have hβ_symm : β.IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L₁ V)
  have hβ_inv : β.lieInvariant L₁ := LieModule.traceForm_lieInvariant K L₁ V
  change β.Nondegenerate
  suffices hker_bot : LinearMap.ker β = ⊥ by
    exact hβ_symm.isRefl.nondegenerate_iff_separatingLeft.mpr
      (LinearMap.separatingLeft_iff_ker_eq_bot.mpr hker_bot)
  let I : LieIdeal K L₁ :=
    { __ := LinearMap.ker β
      lie_mem := by
        intro x y hy
        change β y = 0 at hy
        change β ⁅x, y⁆ = 0
        ext z
        simp only [LinearMap.zero_apply]
        have := hβ_inv x y z
        rw [this, hy, LinearMap.zero_apply, neg_zero] }
  have htf : LieModule.traceForm K I V = 0 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    change β x y = 0
    have hker : β x = 0 := LinearMap.mem_ker.mp hx
    exact LinearMap.congr_fun hker y
  have hnil_mod : LieModule.IsNilpotent (LieAlgebra.derivedSeries K I 1) V :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero htf
  let _ : LieRing (Module.End K V) := LieRing.ofAssociativeRing
  have hinj : Function.Injective (LieModule.toEnd K L₁ V) := by
    intro x y hxy
    rw [← sub_eq_zero]
    have hsub : ((x - y : L₁) : L) ∈ K_V := fun v => by
      have hEq : ⁅(x : L), v⁆ = ⁅(y : L), v⁆ := LinearMap.congr_fun hxy v
      change ⁅(x : L) - (y : L), v⁆ = 0
      rw [sub_lie, hEq, sub_self]
    have hxbot : ((x - y : L₁) : L) ∈ K_V ⊓ L₁ := ⟨hsub, (x - y).2⟩
    rw [hcompl.disjoint.eq_bot] at hxbot
    exact Subtype.ext ((LieSubmodule.mem_bot _).mp hxbot)
  have hnil_DI : LieRing.IsNilpotent (LieAlgebra.derivedSeries K I 1) := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
    rintro ⟨x, hx⟩
    have hx_nil : IsNilpotent (LieModule.toEnd K (LieAlgebra.derivedSeries K I 1) V ⟨x, hx⟩) :=
      (LieModule.isNilpotent_iff_forall' (R := K)).mp hnil_mod ⟨x, hx⟩
    have had_end : IsNilpotent
        (LieAlgebra.ad K (Module.End K V)
          (LieModule.toEnd K (LieAlgebra.derivedSeries K I 1) V ⟨x, hx⟩)) :=
      LieAlgebra.ad_nilpotent_of_nilpotent hx_nil
    rcases had_end with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    refine LinearMap.ext fun ⟨y, hy⟩ => Subtype.ext (Subtype.ext ?_)
    apply hinj
    have hmap : ∀ n (w : LieAlgebra.derivedSeries K I 1),
        LieModule.toEnd K L₁ V (((LieAlgebra.ad K (LieAlgebra.derivedSeries K I 1) ⟨x, hx⟩) ^ n) w).1.1 =
        ((LieAlgebra.ad K (Module.End K V)
          (LieModule.toEnd K (LieAlgebra.derivedSeries K I 1) V ⟨x, hx⟩)) ^ n)
          (LieModule.toEnd K L₁ V w.1.1) := by
      intro n
      induction n with
      | zero => intro w; rfl
      | succ n ih =>
        intro w
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
        change LieModule.toEnd K L₁ V ⁅(x : L₁), (((LieAlgebra.ad K _ ⟨x, hx⟩) ^ n) w).1.1⁆ = _
        rw [LieHom.map_lie]
        rfl
    have h0 := LinearMap.congr_fun hk (LieModule.toEnd K L₁ V y.1)
    rw [LinearMap.zero_apply] at h0
    rw [hmap k ⟨y, hy⟩, h0, LinearMap.zero_apply, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero,
      map_zero]
  have hsolv_I : LieAlgebra.IsSolvable I := by
    rcases LieAlgebra.IsSolvable.solvable K (LieAlgebra.derivedSeries K I 1) with ⟨k, hk⟩
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    refine LieAlgebra.IsSolvable.mk (R := K) (k := k + 1) ?_
    rwa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]
  let I' : LieIdeal K L :=
    { __ := I.toSubmodule.map L₁.incl.toLinearMap
      lie_mem := by
        rintro x _ ⟨y, hy, rfl⟩
        have hx : x ∈ K_V ⊔ L₁ := hcompl.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top x
        rw [LieSubmodule.mem_sup] at hx
        rcases hx with ⟨a, ha, b, hb, rfl⟩
        change ⁅a + b, (y : L)⁆ ∈ Submodule.map L₁.incl.toLinearMap I.toSubmodule
        rw [add_lie]
        have hay : ⁅a, (y : L)⁆ = 0 := by
          have : ⁅a, (y : L)⁆ ∈ K_V ⊓ L₁ :=
            ⟨by rw [← lie_skew]; exact K_V.neg_mem (K_V.lie_mem ha),
             L₁.lie_mem y.2⟩
          rw [hcompl.disjoint.eq_bot] at this
          exact (LieSubmodule.mem_bot _).mp this
        rw [hay, zero_add]
        exact ⟨⁅⟨b, hb⟩, y⁆, I.lie_mem hy, rfl⟩ }
  have heq_I : I ≃ₗ⁅K⁆ I' :=
    { toFun := fun x => ⟨(x.1 : L), ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl
      invFun := fun y =>
        ⟨⟨y.1, by rcases y.2 with ⟨z, _, hz⟩; exact hz ▸ z.2⟩,
         by
           rcases y.2 with ⟨z, hz, hzy⟩
           have hEq : z = ⟨y.1, hzy ▸ z.2⟩ := Subtype.ext hzy
           exact hEq ▸ hz⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl }
  have hsolv_I' : LieAlgebra.IsSolvable I' :=
    (LieAlgebra.solvable_iff_equiv_solvable heq_I).mp hsolv_I
  have hI'_bot : I' = ⊥ := LieAlgebra.HasTrivialRadical.eq_bot_of_isSolvable I'
  rw [eq_bot_iff]
  intro x hx
  have hx' : (x : L) ∈ I' := ⟨x, hx, rfl⟩
  rw [hI'_bot] at hx'
  exact Subtype.ext ((LieSubmodule.mem_bot _).mp hx')

private noncomputable def idealCasimir {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M]
    (L₁ : LieIdeal K L) (β : LinearMap.BilinForm K L₁) (hβ_symm : β.IsSymm)
    (hβ_nondeg : β.Nondegenerate) (hβ_inv : β.lieInvariant L₁) :
    M →ₗ⁅K, L⁆ M :=
  let b := Module.finBasis K L₁
  let w_dual := fun r => (β.toDual hβ_nondeg).symm (b.dualBasis r)
  { toFun := fun m => ∑ r, ⁅(b r : L), ⁅(w_dual r : L), m⁆⁆
    map_add' := fun m₁ m₂ => by simp only [lie_add, Finset.sum_add_distrib]
    map_smul' := fun s m => by simp only [lie_smul, Finset.smul_sum, RingHom.id_apply]
    map_lie' := fun {y m} => by
      have hcompl : IsCompl L₁ L₁.killingCompl := LieIdeal.isCompl_killingCompl L₁
      have hy : y ∈ L₁ ⊔ L₁.killingCompl := hcompl.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top y
      rw [LieSubmodule.mem_sup] at hy
      rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      simp only [add_lie, lie_sum]
      have hy₂_comm : ∀ (z : L₁) (u : M), ⁅y₂, ⁅(z : L), u⁆⁆ = ⁅(z : L), ⁅y₂, u⁆⁆ := by
        intro z u
        have hbr : ⁅y₂, (z : L)⁆ = 0 := by
          have : ⁅y₂, (z : L)⁆ ∈ L₁ ⊓ L₁.killingCompl :=
            ⟨L₁.lie_mem z.2,
             by rw [← lie_skew]; exact L₁.killingCompl.neg_mem (L₁.killingCompl.lie_mem hy₂)⟩
          rw [hcompl.disjoint.eq_bot] at this
          exact (LieSubmodule.mem_bot _).mp this
        rw [leibniz_lie y₂ (z : L) u, hbr, zero_lie, zero_add]
      have h2 : ∑ r, ⁅y₂, ⁅(b r : L), ⁅(w_dual r : L), m⁆⁆⁆ =
          ∑ r, ⁅(b r : L), ⁅(w_dual r : L), ⁅y₂, m⁆⁆⁆ := by
        refine Finset.sum_congr rfl fun r _ => by rw [hy₂_comm, hy₂_comm]
      have h1 : ∑ r, ⁅y₁, ⁅(b r : L), ⁅(w_dual r : L), m⁆⁆⁆ =
          ∑ r, ⁅(b r : L), ⁅(w_dual r : L), ⁅y₁, m⁆⁆⁆ := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        have hterm : ∀ r,
            ⁅y₁, ⁅(b r : L), ⁅(w_dual r : L), m⁆⁆⁆ - ⁅(b r : L), ⁅(w_dual r : L), ⁅y₁, m⁆⁆⁆ =
            ⁅(⁅(⟨y₁, hy₁⟩ : L₁), b r⁆ : L), ⁅(w_dual r : L), m⁆⁆ +
            ⁅(b r : L), ⁅(⁅(⟨y₁, hy₁⟩ : L₁), w_dual r⁆ : L), m⁆⁆ := by
          intro r
          rw [leibniz_lie y₁ (b r : L) ⁅(w_dual r : L), m⁆,
            leibniz_lie y₁ (w_dual r : L) m, lie_add]
          abel
        simp_rw [hterm, Finset.sum_add_distrib]
        let F : L₁ →ₗ[K] L₁ →ₗ[K] M :=
          { toFun := fun u =>
              { toFun := fun v => ⁅(u : L), ⁅(v : L), m⁆⁆
                map_add' := fun v₁ v₂ => by simp [add_lie, lie_add]
                map_smul' := fun s v => by simp [smul_lie, lie_smul] }
            map_add' := fun u₁ u₂ => by ext v; simp [add_lie]
            map_smul' := fun s u => by ext v; simp [smul_lie] }
        exact bilin_dual_lie_inv β hβ_symm hβ_nondeg hβ_inv F ⟨y₁, hy₁⟩
      simp only [lie_add, Finset.sum_add_distrib]
      rw [← h1, ← h2] }

private lemma idealCasimir_bijective_of_nontrivial_irred {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [Module.Finite K V]
    [LieModule.IsIrreducible K L V] (hV : ∃ x : L, ∃ v : V, ⁅x, v⁆ ≠ 0) :
    let L₁ : LieIdeal K L := (moduleKernel (K := K) (L := L) V).killingCompl
    let h := traceForm_nondegenerate_on_faithful_ideal (K := K) (L := L) hV
    Function.Bijective
      (idealCasimir (K := K) (L := L) (M := V) L₁ (LieModule.traceForm K L₁ V)
        (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L₁ V))
        h.2 (LieModule.traceForm_lieInvariant K L₁ V)) := by
  intro L₁ h
  set C := idealCasimir (K := K) (L := L) (M := V) L₁ (LieModule.traceForm K L₁ V)
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L₁ V))
    h.2 (LieModule.traceForm_lieInvariant K L₁ V)
  have htr : LinearMap.trace K V (C : V →ₗ[K] V) = (Module.finrank K L₁ : K) := by
    set b := Module.finBasis K L₁
    let β := LieModule.traceForm K L₁ V
    let w_dual := fun r => (β.toDual h.2).symm (b.dualBasis r)
    have hC_eq : (C : V →ₗ[K] V) =
        ∑ r, LieModule.toEnd K L₁ V (b r) ∘ₗ LieModule.toEnd K L₁ V (w_dual r) := by
      ext v
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LieModule.toEnd_apply_apply]
      rfl
    rw [hC_eq, map_sum]
    have hterm : ∀ r, LinearMap.trace K V
        (LieModule.toEnd K L₁ V (b r) ∘ₗ LieModule.toEnd K L₁ V (w_dual r)) = 1 := by
      intro r
      rw [← LieModule.traceForm_apply_apply, LieModule.traceForm_comm]
      have h1 := LinearMap.BilinForm.apply_toDual_symm_apply (B := β) (hB := h.2)
        (b.dualBasis r) (b r)
      change β (w_dual r) (b r) = 1
      rw [show β (w_dual r) (b r) = b.dualBasis r (b r) from h1, b.dualBasis_apply_self, if_pos rfl]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin]
  have hC_ne : (C : V →ₗ[K] V) ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at htr
    have hpos : 0 < Module.finrank K L₁ := by
      have : Nontrivial L₁ := h.1
      exact Module.finrank_pos
    have hne : (Module.finrank K L₁ : K) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    exact hne htr.symm
  have hker : C.ker = ⊥ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top C.ker with hbot | htop
    · exact hbot
    · exfalso; apply hC_ne
      ext v
      have hv : v ∈ C.ker := htop.symm ▸ LieSubmodule.mem_top v
      exact LieModuleHom.mem_ker.mp hv
  have hrange : C.range = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top C.range with hbot | htop
    · exfalso; apply hC_ne
      ext v
      have hv : C v ∈ C.range := ⟨v, rfl⟩
      rw [hbot] at hv
      exact (LieSubmodule.mem_bot _).mp hv
    · exact htop
  exact ⟨(LieModuleHom.ker_eq_bot (f := C)).mp hker,
    fun v => by
      have hv : v ∈ C.range := hrange.symm ▸ LieSubmodule.mem_top v
      exact hv⟩

private lemma weyl_codim_one :
    ∀ (d : ℕ) {M : Type w} [AddCommGroup M] [Module K M]
      [LieRingModule L M] [LieModule K L M] [Module.Finite K M]
      (N : LieSubmodule K L M),
      Module.finrank K N = d →
      Module.finrank K (M ⧸ N) = 1 →
      ∃ N' : LieSubmodule K L M, IsCompl N N' := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro M _ _ _ _ _ N hdimN hcodim
    by_cases hbot : N = ⊥
    · refine ⟨⊤, ?_⟩
      rw [hbot]; exact isCompl_bot_top
    by_cases hred : ∃ N₁ : LieSubmodule K L M, ⊥ < N₁ ∧ N₁ < N
    · rcases hred with ⟨N₁, hN₁_pos, hN₁_lt⟩
      let Q := M ⧸ N₁
      let q₁ : M →ₗ⁅K, L⁆ Q := LieSubmodule.Quotient.mk' N₁
      let NQ : LieSubmodule K L Q := N.map q₁
      have hdim_NQ : Module.finrank K NQ < d := by
        rw [← hdimN]
        have hsum := LinearMap.finrank_range_add_finrank_ker (q₁.comp N.incl).toLinearMap
        have hpos_ker : 0 < Module.finrank K (LinearMap.ker (q₁.comp N.incl).toLinearMap) := by
          rw [Module.finrank_pos_iff]
          have hne : N₁ ≠ ⊥ := hN₁_pos.ne'
          obtain ⟨x, hx, hx0⟩ : ∃ x ∈ N₁, x ≠ 0 := by
            by_contra h; push Not at h
            exact hne (eq_bot_iff.mpr fun x hx => (LieSubmodule.mem_bot x).mpr (h x hx))
          refine ⟨⟨⟨x, hN₁_lt.le hx⟩, ?_⟩, 0, fun heq => hx0 (congrArg (fun z => z.1.1) heq)⟩
          change q₁ x = 0
          exact (LieSubmodule.Quotient.mk_eq_zero N₁).mpr hx
        have hrg_sub : LinearMap.range (q₁.comp N.incl).toLinearMap = NQ.toSubmodule := by
          ext y
          simp only [LinearMap.mem_range, LieModuleHom.coe_toLinearMap, LieModuleHom.comp_apply,
            LieSubmodule.incl_apply, LieSubmodule.mem_toSubmodule, LieSubmodule.mem_map, NQ]
          constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hrg : Module.finrank K (LinearMap.range (q₁.comp N.incl).toLinearMap) =
            Module.finrank K NQ := by
          rw [hrg_sub]
          rfl
        omega
      have hcodim_NQ : Module.finrank K (Q ⧸ NQ) = 1 := by
        let e : (Q ⧸ NQ) ≃ₗ[K] (M ⧸ N) :=
          Submodule.quotEquivOfEq _ _ (by
            ext x
            simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule, LieSubmodule.mem_map,
              NQ, q₁]
            rfl) ≪≫ₗ
          (Submodule.quotientQuotientEquivQuotient N₁.toSubmodule N.toSubmodule hN₁_lt.le)
        rw [e.finrank_eq, hcodim]
      obtain ⟨NQ', hcompl_Q⟩ := ih (Module.finrank K NQ) hdim_NQ NQ rfl hcodim_NQ
      let M₁ : LieSubmodule K L M := NQ'.comap q₁
      have hN₁_le : N₁ ≤ M₁ := fun x hx => by
        show q₁ x ∈ NQ'
        rw [(LieSubmodule.Quotient.mk_eq_zero N₁).mpr hx]
        exact NQ'.zero_mem
      let N₁' : LieSubmodule K L M₁ := N₁.comap M₁.incl
      have hdim_N₁' : Module.finrank K N₁' < d := by
        rw [← hdimN]
        have hlt : Module.finrank K N₁ < Module.finrank K N :=
          Submodule.finrank_lt_finrank_of_lt (show N₁.toSubmodule < N.toSubmodule from hN₁_lt)
        have heq : Module.finrank K N₁' = Module.finrank K N₁ := by
          refine LinearEquiv.finrank_eq
            { toFun := fun x => ⟨x.1.1, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              invFun := fun y => ⟨⟨y.1, hN₁_le y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        omega
      have hcodim_N₁' : Module.finrank K (M₁ ⧸ N₁') = 1 := by
        have heq1 : Module.finrank K (M₁ ⧸ N₁') = Module.finrank K NQ' := by
          let f : M₁ →ₗ[K] NQ' :=
            { toFun := fun x => ⟨q₁ x.1, x.2⟩
              map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
              map_smul' := fun r _ => Subtype.ext (map_smul _ r _) }
          have hf_surj : Function.Surjective f := by
            rintro ⟨q, hq⟩
            obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N₁ q
            exact ⟨⟨x, hq⟩, rfl⟩
          have hf_ker : LinearMap.ker f = N₁'.toSubmodule := by
            ext ⟨x, hx⟩
            simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, f,
              LinearMap.coe_mk, AddHom.coe_mk, q₁,
              LieSubmodule.mem_toSubmodule, LieSubmodule.mem_comap, N₁']
            exact LieSubmodule.Quotient.mk_eq_zero N₁
          let e : (M₁ ⧸ N₁'.toSubmodule) ≃ₗ[K] NQ' :=
            Submodule.quotEquivOfEq _ _ hf_ker.symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective f hf_surj
          exact e.finrank_eq
        have hdim_NQ' : Module.finrank K NQ' = 1 := by
          have hadd := Submodule.finrank_add_eq_of_isCompl
            (LieSubmodule.isCompl_toSubmodule.mpr hcompl_Q)
          change Module.finrank K NQ + Module.finrank K NQ' = Module.finrank K Q at hadd
          have hquot := Submodule.finrank_quotient_add_finrank NQ.toSubmodule
          change Module.finrank K (Q ⧸ NQ) + Module.finrank K NQ = Module.finrank K Q at hquot
          rw [hcodim_NQ] at hquot
          omega
        rw [heq1, hdim_NQ']
      obtain ⟨N'₁, hcompl_M₁⟩ := ih (Module.finrank K N₁') hdim_N₁' N₁' rfl hcodim_N₁'
      let N' : LieSubmodule K L M := N'₁.map M₁.incl
      refine ⟨N', ?_⟩
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        rintro x ⟨hxN, ⟨⟨y, hyM₁⟩, hyN'₁, rfl⟩⟩
        have hq : q₁ y ∈ NQ ⊓ NQ' := ⟨⟨y, hxN, rfl⟩, hyM₁⟩
        rw [hcompl_Q.disjoint.eq_bot] at hq
        have hyN₁ : y ∈ N₁ :=
          (LieSubmodule.Quotient.mk_eq_zero N₁).mp ((LieSubmodule.mem_bot _).mp hq)
        have hybot : (⟨y, hyM₁⟩ : M₁) ∈ N₁' ⊓ N'₁ := ⟨hyN₁, hyN'₁⟩
        rw [hcompl_M₁.disjoint.eq_bot] at hybot
        exact (LieSubmodule.mem_bot _).mpr
          (congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hybot))
      · rw [codisjoint_iff, eq_top_iff]
        intro x _
        have hqx : q₁ x ∈ NQ ⊔ NQ' := hcompl_Q.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top _
        rw [LieSubmodule.mem_sup] at hqx
        rcases hqx with ⟨_, ⟨n, hn, rfl⟩, q', hq', hsum⟩
        obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N₁ q'
        have hxy : x - (n + y) ∈ N₁ := by
          rw [← LieSubmodule.Quotient.mk_eq_zero N₁]
          change q₁ (x - (n + y)) = 0
          have hsum' : q₁ n + q₁ y = q₁ x := hsum
          rw [map_sub, map_add, ← hsum']
          abel
        have hyM₁ : y ∈ M₁ := hq'
        have hy_decomp : (⟨y, hyM₁⟩ : M₁) ∈ N₁' ⊔ N'₁ :=
          hcompl_M₁.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top _
        rw [LieSubmodule.mem_sup] at hy_decomp
        rcases hy_decomp with ⟨⟨u, huM₁⟩, huN₁', ⟨v, hvM₁⟩, hvN'₁, huv⟩
        have huv_val : u + v = y := congrArg Subtype.val huv
        rw [LieSubmodule.mem_sup]
        refine ⟨(x - (n + y)) + n + u, ?_, v, ⟨⟨v, hvM₁⟩, hvN'₁, rfl⟩, ?_⟩
        · exact N.add_mem (N.add_mem (hN₁_lt.le hxy) hn) (hN₁_lt.le huN₁')
        · rw [← huv_val]; abel
    · push Not at hred
      have hN_nt : Nontrivial N := by
        obtain ⟨x, hx, hx0⟩ : ∃ x ∈ N, x ≠ 0 := by
          by_contra h; push Not at h
          exact hbot (eq_bot_iff.mpr fun x hx => (LieSubmodule.mem_bot x).mpr (h x hx))
        exact ⟨⟨x, hx⟩, 0, fun heq => hx0 (congrArg Subtype.val heq)⟩
      have hN_irred : LieModule.IsIrreducible K L N := by
        refine LieModule.IsIrreducible.mk fun P hPbot => ?_
        let P' : LieSubmodule K L M := P.map N.incl
        have hP'_pos : ⊥ < P' := by
          rw [bot_lt_iff_ne_bot]
          intro h0
          apply hPbot
          rw [eq_bot_iff]
          intro x hx
          have : (x : M) ∈ P' := ⟨x, hx, rfl⟩
          rw [h0] at this
          exact Subtype.ext ((LieSubmodule.mem_bot _).mp this)
        have hP'_le : P' ≤ N := by
          rintro _ ⟨x, _, rfl⟩; exact x.2
        have hP'_eq : P' = N := by
          by_contra hne
          exact hred P' hP'_pos (lt_of_le_of_ne hP'_le hne)
        rw [eq_top_iff]
        intro x _
        have hx : (x : M) ∈ P' := hP'_eq.symm ▸ x.2
        rcases hx with ⟨y, hy, hyx⟩
        exact (Subtype.ext hyx) ▸ hy
      have htriv_Q : ∀ (x : L) (m : M), ⁅x, m⁆ ∈ N := fun x m => by
        have := trivial_of_finrank_eq_one hcodim x (LieSubmodule.Quotient.mk' N m)
        rw [← LieModuleHom.map_lie] at this
        exact (LieSubmodule.Quotient.mk_eq_zero N).mp this
      by_cases hN_triv : ∀ (x : L) (v : N), ⁅x, v⁆ = 0
      · have hM_triv : ∀ (x : L) (m : M), ⁅x, m⁆ = 0 := by
          have hker : (⊤ : LieIdeal K L) ≤ moduleKernel (K := K) (L := L) M := by
            rw [← lie_top_eq_top (K := K) (L := L), LieSubmodule.lieIdeal_oper_eq_span,
              LieSubmodule.lieSpan_le]
            rintro _ ⟨a, b, rfl⟩
            intro m
            rw [lie_lie]
            have h1 : ⁅(a : L), ⁅(b : L), m⁆⁆ = 0 :=
              congrArg Subtype.val (hN_triv (a : L) ⟨⁅(b : L), m⁆, htriv_Q (b : L) m⟩)
            have h2 : ⁅(b : L), ⁅(a : L), m⁆⁆ = 0 :=
              congrArg Subtype.val (hN_triv (b : L) ⟨⁅(a : L), m⁆, htriv_Q (a : L) m⟩)
            rw [h1, h2, sub_self]
          intro x m
          exact hker (LieSubmodule.mem_top x) m
        obtain ⟨W, hW⟩ := Submodule.exists_isCompl N.toSubmodule
        refine ⟨{ __ := W, lie_mem := fun {x m} _ => by rw [hM_triv x m]; exact W.zero_mem }, ?_⟩
        exact LieSubmodule.isCompl_toSubmodule.mp hW
      · push Not at hN_triv
        let L₁ : LieIdeal K L := (moduleKernel (K := K) (L := L) N).killingCompl
        have htf := traceForm_nondegenerate_on_faithful_ideal (K := K) (L := L) hN_triv
        let β := LieModule.traceForm K L₁ N
        let C_M : M →ₗ⁅K, L⁆ M := idealCasimir (K := K) (L := L) (M := M) L₁ β
          (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L₁ N))
          htf.2 (LieModule.traceForm_lieInvariant K L₁ N)
        let C_N : N →ₗ⁅K, L⁆ N := idealCasimir (K := K) (L := L) (M := N) L₁ β
          (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L₁ N))
          htf.2 (LieModule.traceForm_lieInvariant K L₁ N)
        have hC_bij : Function.Bijective C_N :=
          idealCasimir_bijective_of_nontrivial_irred (K := K) (L := L) hN_triv
        have hC_mem : ∀ m : M, C_M m ∈ N := fun m => by
          change ∑ r, ⁅(Module.finBasis K L₁ r : L),
            ⁅(((β.toDual htf.2).symm ((Module.finBasis K L₁).dualBasis r) : L₁) : L), m⁆⁆ ∈ N
          exact Submodule.sum_mem N.toSubmodule fun r _ => htriv_Q _ _
        have hC_res : ∀ v : N, C_M v.1 = (C_N v).1 := fun v => by
          simp [C_M, C_N, idealCasimir]
        refine ⟨C_M.ker, ?_⟩
        constructor
        · rw [disjoint_iff, eq_bot_iff]
          rintro x ⟨hxN, hxker⟩
          have h0 : C_N ⟨x, hxN⟩ = 0 := by
            apply Subtype.ext
            rw [← hC_res ⟨x, hxN⟩]
            exact LieModuleHom.mem_ker.mp hxker
          have hzero : (⟨x, hxN⟩ : N) = 0 := hC_bij.1 (by simpa using h0)
          exact (LieSubmodule.mem_bot _).mpr (congrArg Subtype.val hzero)
        · rw [codisjoint_iff, eq_top_iff]
          intro m _
          obtain ⟨n, hn⟩ := hC_bij.2 ⟨C_M m, hC_mem m⟩
          rw [LieSubmodule.mem_sup]
          refine ⟨n.1, n.2, m - n.1, ?_, by abel⟩
          rw [LieModuleHom.mem_ker, map_sub, hC_res n, hn, sub_self]

omit [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] in
private def weylHomSubmodule {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (N : LieSubmodule K L M) :
    LieSubmodule K L (M →ₗ[K] N) where
  carrier := { f | ∃ c : K, ∀ n : N, f n.1 = c • n }
  zero_mem' := ⟨0, fun n => by simp⟩
  add_mem' := by
    rintro f g ⟨cf, hcf⟩ ⟨cg, hcg⟩
    exact ⟨cf + cg, fun n => by simp [hcf n, hcg n, add_smul]⟩
  smul_mem' := by
    rintro r f ⟨cf, hcf⟩
    exact ⟨r * cf, fun n => by simp [hcf n, mul_smul]⟩
  lie_mem := by
    rintro x f ⟨cf, hcf⟩
    refine ⟨0, fun n => ?_⟩
    simp only [zero_smul]
    change ⁅x, f n.1⁆ - f ⁅x, n.1⁆ = 0
    have hxn : ⁅x, n.1⁆ = (⁅x, n⁆ : N).1 := rfl
    rw [hcf n, hxn, hcf ⁅x, n⁆, lie_smul, sub_self]

omit [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] in
private def weylHomZeroSubmodule {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (N : LieSubmodule K L M) :
    LieSubmodule K L (weylHomSubmodule (K := K) (L := L) N) where
  carrier := { f | ∀ n : N, f.1 n.1 = 0 }
  zero_mem' := fun _ => rfl
  add_mem' := fun hf hg n => by simp [hf n, hg n]
  smul_mem' := fun _ _ hf n => by simp [hf n]
  lie_mem := by
    rintro x f hf n
    change ⁅x, f.1 n.1⁆ - f.1 ⁅x, n.1⁆ = 0
    have hxn : ⁅x, n.1⁆ = (⁅x, n⁆ : N).1 := rfl
    rw [hf n, hxn, hf ⁅x, n⁆, lie_zero, sub_self]

private lemma weyl_complete_reducibility {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [Module.Finite K M]
    (N : LieSubmodule K L M) :
    ∃ N' : LieSubmodule K L M, IsCompl N N' := by
  by_cases hNbot : N = ⊥
  · refine ⟨⊤, ?_⟩; rw [hNbot]; exact isCompl_bot_top
  let E := weylHomSubmodule (K := K) (L := L) N
  let E₀ := weylHomZeroSubmodule (K := K) (L := L) N
  obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ : ∃ n₀ ∈ N, n₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hNbot (eq_bot_iff.mpr fun x hx => (LieSubmodule.mem_bot x).mpr (h x hx))
  have hscalar_unique : ∀ (f : E) (c₁ c₂ : K),
      (∀ n : N, f.1 n.1 = c₁ • n) → (∀ n : N, f.1 n.1 = c₂ • n) → c₁ = c₂ := by
    intro f c₁ c₂ h₁ h₂
    have heq : (c₁ - c₂) • (⟨n₀, hn₀_mem⟩ : N) = 0 := by
      rw [sub_smul, ← h₁ ⟨n₀, hn₀_mem⟩, ← h₂ ⟨n₀, hn₀_mem⟩, sub_self]
    have hne : (⟨n₀, hn₀_mem⟩ : N) ≠ 0 := fun h => hn₀_ne (congrArg Subtype.val h)
    exact sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_right hne)
  let φ : E →ₗ[K] K :=
    { toFun := fun f => Classical.choose f.2
      map_add' := fun f g => by
        apply hscalar_unique (f + g) _ _ (Classical.choose_spec (f + g).2)
        intro n
        change f.1 n.1 + g.1 n.1 = (Classical.choose f.2 + Classical.choose g.2) • n
        rw [Classical.choose_spec f.2 n, Classical.choose_spec g.2 n, add_smul]
      map_smul' := fun r f => by
        apply hscalar_unique (r • f) _ _ (Classical.choose_spec (r • f).2)
        intro n
        change r • f.1 n.1 = (r * Classical.choose f.2) • n
        rw [Classical.choose_spec f.2 n, mul_smul] }
  have hφ_ker : LinearMap.ker φ = E₀.toSubmodule := by
    ext f
    simp only [LinearMap.mem_ker, E₀]
    constructor
    · intro hf n
      have hc : Classical.choose f.2 = 0 := hf
      rw [Classical.choose_spec f.2 n, hc, zero_smul]
    · intro hf
      exact hscalar_unique f (Classical.choose f.2) 0 (Classical.choose_spec f.2)
        (fun n => by simp [hf n])
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl N.toSubmodule
  let proj : M →ₗ[K] N :=
    Submodule.projectionOnto N.toSubmodule W hW
  have hproj_apply : ∀ n : N, proj n.1 = n := fun n =>
    Submodule.projectionOnto_apply_left hW n
  have hproj_mem : proj ∈ E := ⟨1, fun n => by rw [one_smul, hproj_apply n]⟩
  have hφ_proj : φ ⟨proj, hproj_mem⟩ = 1 :=
    hscalar_unique ⟨proj, hproj_mem⟩ _ 1 (Classical.choose_spec hproj_mem)
      (fun n => by rw [one_smul]; exact hproj_apply n)
  have hφ_surj : Function.Surjective φ := by
    intro c
    refine ⟨c • ⟨proj, hproj_mem⟩, ?_⟩
    rw [map_smul, smul_eq_mul, hφ_proj, mul_one]
  have hcodim : Module.finrank K (E ⧸ E₀) = 1 := by
    let e : (E ⧸ E₀.toSubmodule) ≃ₗ[K] K :=
      Submodule.quotEquivOfEq _ _ hφ_ker.symm ≪≫ₗ LinearMap.quotKerEquivOfSurjective φ hφ_surj
    change Module.finrank K (E ⧸ E₀.toSubmodule) = 1
    rw [e.finrank_eq, Module.finrank_self]
  obtain ⟨F, hF_compl⟩ := weyl_codim_one (K := K) (L := L) (Module.finrank K E₀) E₀ rfl hcodim
  have hdim_F : Module.finrank K F = 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl (LieSubmodule.isCompl_toSubmodule.mpr hF_compl)
    change Module.finrank K E₀ + Module.finrank K F = Module.finrank K E at hadd
    have hquot := Submodule.finrank_quotient_add_finrank E₀.toSubmodule
    change Module.finrank K (E ⧸ E₀) + Module.finrank K E₀ = Module.finrank K E at hquot
    rw [hcodim] at hquot
    omega
  have hp_mem : (⟨proj, hproj_mem⟩ : E) ∈ E₀ ⊔ F :=
    hF_compl.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top _
  rw [LieSubmodule.mem_sup] at hp_mem
  rcases hp_mem with ⟨f₀, hf₀, f₁, hf₁, hsum⟩
  have hφ_f₁ : φ f₁ = 1 := by
    have h0 : φ f₀ = 0 := LinearMap.mem_ker.mp (hφ_ker.symm ▸ hf₀)
    have h1 : φ ⟨proj, hproj_mem⟩ = 1 := hφ_proj
    rw [← hsum, map_add, h0, zero_add] at h1
    exact h1
  have hf₁_id : ∀ n : N, f₁.1 n.1 = n := fun n => by
    have := Classical.choose_spec f₁.2 n
    have hc : Classical.choose f₁.2 = 1 := hφ_f₁
    rw [hc, one_smul] at this
    exact this
  have hf₁_inv : ∀ x : L, ∀ m : M, f₁.1 ⁅x, m⁆ = ⁅x, f₁.1 m⁆ := fun x m => by
    have htriv : ⁅x, (⟨f₁, hf₁⟩ : F)⁆ = 0 := trivial_of_finrank_eq_one hdim_F x ⟨f₁, hf₁⟩
    have h0 : ⁅x, f₁.1⁆ = 0 := congrArg (fun z => z.1.1) htriv
    have hm := LinearMap.congr_fun h0 m
    change ⁅x, f₁.1 m⁆ - f₁.1 ⁅x, m⁆ = 0 at hm
    exact (sub_eq_zero.mp hm).symm
  let pHom : M →ₗ⁅K, L⁆ N :=
    { __ := f₁.1
      map_lie' := fun {x m} => hf₁_inv x m }
  refine ⟨pHom.ker, ?_⟩
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxN, hxker⟩
    have h0 : pHom x = 0 := LieModuleHom.mem_ker.mp hxker
    have hx : (⟨x, hxN⟩ : N) = 0 := (hf₁_id ⟨x, hxN⟩).symm.trans h0
    exact (LieSubmodule.mem_bot _).mpr (congrArg Subtype.val hx)
  · rw [codisjoint_iff, eq_top_iff]
    intro m _
    rw [LieSubmodule.mem_sup]
    refine ⟨(f₁.1 m).1, (f₁.1 m).2, m - (f₁.1 m).1, ?_, by abel⟩
    change f₁.1 (m - (f₁.1 m).1) = 0
    rw [map_sub, hf₁_id (f₁.1 m), sub_self]

/-! ### Applying Weyl complete reducibility to the Chevalley-Eilenberg complex -/

omit [CharZero K] [LieAlgebra.IsSemisimple K L] in
private lemma ceCochain_finite : Module.Finite K (CECochain K L) := by
  let b := Module.finBasis K (Module.Dual K L)
  exact Module.Finite.of_basis b.ExteriorAlgebra

private lemma ce_irred_coboundary
    [LieRingModule L (CECochain K L)] [LieModule K L (CECochain K L)]
    [Module.Finite K (CECochain K L)]
    (n : ℤ)
    (Gn : LieSubmodule K L (CECochain K L))
    (hGn : ∀ u : Gn, u.1 ∈ ceShiftedGrading K L n)
    (hbr : ∀ (x : L) (a : CECochain K L), ⁅x, a⁆ = ceLieDeriv x a)
    (W : LieSubmodule K L Gn)
    [LieModule.IsIrreducible K L W]
    (hW_nontriv : ∃ x : L, ∃ u : W, ⁅x, u⁆ ≠ 0)
    (hW_ker : ∀ u : W, ceDiff K L u.1.1 = 0)
    (w : Gn) (hw : w ∈ W) :
    ∃ u ∈ ceShiftedGrading K L (n - 1), ceDiff K L u = w.1 := by
  have hC_bij := idealCasimir_bijective_of_nontrivial_irred (K := K) (L := L) hW_nontriv
  obtain ⟨v, hv⟩ := hC_bij.2 ⟨w, hw⟩
  let L₁ : LieIdeal K L := (moduleKernel (K := K) (L := L) W).killingCompl
  have htf := traceForm_nondegenerate_on_faithful_ideal (K := K) (L := L) hW_nontriv
  let β := LieModule.traceForm K L₁ W
  let b₁ := Module.finBasis K L₁
  let w_dual := fun r => (β.toDual htf.2).symm (b₁.dualBasis r)
  have hdv : ceDiff K L v.1.1 = 0 := hW_ker v
  refine ⟨∑ r, ceContract (b₁ r : L) (ceLieDeriv (w_dual r : L) v.1.1), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun r _ => ?_
    exact ceContract_mem_shifted (b₁ r : L) (ceLieDeriv_mem_shifted (w_dual r : L) (hGn v.1))
  · rw [map_sum]
    have hterm : ∀ r, ceDiff K L (ceContract (b₁ r : L) (ceLieDeriv (w_dual r : L) v.1.1)) =
        ceLieDeriv (b₁ r : L) (ceLieDeriv (w_dual r : L) v.1.1) := by
      intro r
      have hm := cartan_magic (b₁ r : L) (ceLieDeriv (w_dual r : L) v.1.1)
      rw [ceDiff_ceLieDeriv, hdv, map_zero, map_zero, add_zero] at hm
      exact hm
    simp_rw [hterm]
    have hv_val : ∑ r, ⁅(b₁ r : L), ⁅(w_dual r : L), v.1.1⁆⁆ = w.1 := by
      have h1 := congrArg (fun z : W => z.1.1) hv
      change (∑ r, (⁅(b₁ r : L), ⁅(w_dual r : L), v⁆⁆ : W)).1.1 = w.1 at h1
      rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum] at h1
      exact h1
    simp_rw [← hbr]
    exact hv_val

private lemma ce_submodule_coboundary
    [LieRingModule L (CECochain K L)] [LieModule K L (CECochain K L)]
    [Module.Finite K (CECochain K L)]
    (n : ℤ)
    (Gn : LieSubmodule K L (CECochain K L))
    (hGn : ∀ u : Gn, u.1 ∈ ceShiftedGrading K L n)
    (hbr : ∀ (x : L) (a : CECochain K L), ⁅x, a⁆ = ceLieDeriv x a)
    (In Sn ker_d : LieSubmodule K L Gn)
    (hSn : IsCompl In Sn)
    (hIn : ∀ u : Gn, u ∈ In ↔ ∀ x : L, ceLieDeriv x u.1 = 0)
    (hker : ∀ u : Gn, u ∈ ker_d → ceDiff K L u.1 = 0)
    (d : ℕ) (W : LieSubmodule K L Gn)
    (hdimW : Module.finrank K W = d) (hW_le : W ≤ Sn ⊓ ker_d)
    (w : Gn) (hw : w ∈ W) :
    ∃ u ∈ ceShiftedGrading K L (n - 1), ceDiff K L u = w.1 := by
  revert W w
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W hdimW hW_le w hw
    by_cases hWbot : W = ⊥
    · rw [hWbot] at hw
      have hw0 : w.1 = 0 := congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hw)
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero, hw0]⟩
    by_cases hred : ∃ W₁ : LieSubmodule K L Gn, ⊥ < W₁ ∧ W₁ < W
    · rcases hred with ⟨W₁, hW₁_pos, hW₁_lt⟩
      let W₁' : LieSubmodule K L W := W₁.comap W.incl
      obtain ⟨W₂', hW₂'⟩ := weyl_complete_reducibility (K := K) (L := L) W₁'
      let W₂ : LieSubmodule K L Gn := W₂'.map W.incl
      have hW₁_dim : Module.finrank K W₁ < d := by
        rw [← hdimW]
        exact Submodule.finrank_lt_finrank_of_lt
          (show W₁.toSubmodule < W.toSubmodule from hW₁_lt)
      have hW₂_lt : W₂ < W := by
        refine lt_of_le_of_ne (by rintro _ ⟨u, _, rfl⟩; exact u.2) ?_
        intro heq
        have hW₂'_top : W₂' = ⊤ := by
          rw [eq_top_iff]
          intro u _
          have : u.1 ∈ W₂ := heq.symm ▸ u.2
          rcases this with ⟨v, hv, hvu⟩
          exact (Subtype.ext hvu) ▸ hv
        have hW₁'_bot : W₁' = ⊥ := by
          have := hW₂'.disjoint.eq_bot
          rwa [hW₂'_top, inf_top_eq] at this
        apply hW₁_pos.ne'
        rw [eq_bot_iff]
        intro u hu
        have : (⟨u, hW₁_lt.le hu⟩ : W) ∈ W₁' := hu
        rw [hW₁'_bot] at this
        exact (LieSubmodule.mem_bot _).mpr
          (congrArg Subtype.val ((LieSubmodule.mem_bot _).mp this))
      have hW₂_dim : Module.finrank K W₂ < d := by
        rw [← hdimW]
        exact Submodule.finrank_lt_finrank_of_lt
          (show W₂.toSubmodule < W.toSubmodule from hW₂_lt)
      have hw_decomp : (⟨w, hw⟩ : W) ∈ W₁' ⊔ W₂' :=
        hW₂'.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top _
      rw [LieSubmodule.mem_sup] at hw_decomp
      rcases hw_decomp with ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩
      have hval : u₁.1.1 + u₂.1.1 = w.1 :=
        congrArg (fun z => z.1.1) hu_sum
      obtain ⟨v₁, hv₁_mem, hv₁_eq⟩ :=
        ih (Module.finrank K W₁) hW₁_dim W₁ rfl (hW₁_lt.le.trans hW_le) u₁.1 hu₁
      obtain ⟨v₂, hv₂_mem, hv₂_eq⟩ :=
        ih (Module.finrank K W₂) hW₂_dim W₂ rfl (hW₂_lt.le.trans hW_le) u₂.1 ⟨u₂, hu₂, rfl⟩
      exact ⟨v₁ + v₂, Submodule.add_mem _ hv₁_mem hv₂_mem, by rw [map_add, hv₁_eq, hv₂_eq, hval]⟩
    · push Not at hred
      have hW_nt : Nontrivial W := by
        obtain ⟨u, hu, hu0⟩ : ∃ u ∈ W, u ≠ 0 := by
          by_contra h; push Not at h
          exact hWbot (eq_bot_iff.mpr fun u hu => (LieSubmodule.mem_bot u).mpr (h u hu))
        exact ⟨⟨u, hu⟩, 0, fun heq => hu0 (congrArg Subtype.val heq)⟩
      have hW_irred : LieModule.IsIrreducible K L W := by
        refine LieModule.IsIrreducible.mk fun P hPbot => ?_
        let P' : LieSubmodule K L Gn := P.map W.incl
        have hP'_pos : ⊥ < P' := by
          rw [bot_lt_iff_ne_bot]
          intro h0; apply hPbot; rw [eq_bot_iff]
          intro u hu
          have : u.1 ∈ P' := ⟨u, hu, rfl⟩
          rw [h0] at this
          exact Subtype.ext ((LieSubmodule.mem_bot _).mp this)
        have hP'_le : P' ≤ W := by rintro _ ⟨u, _, rfl⟩; exact u.2
        have hP'_eq : P' = W := by
          by_contra hne
          exact hred P' hP'_pos (lt_of_le_of_ne hP'_le hne)
        rw [eq_top_iff]
        intro u _
        have hu : u.1 ∈ P' := hP'_eq.symm ▸ u.2
        rcases hu with ⟨v, hv, hvu⟩
        exact (Subtype.ext hvu) ▸ hv
      have hW_nontriv : ∃ x : L, ∃ u : W, ⁅x, u⁆ ≠ 0 := by
        by_contra htriv; push Not at htriv
        have hW_le_In : W ≤ In := by
          intro u hu
          rw [hIn u]
          intro x
          rw [← hbr x u.1]
          exact congrArg (fun z => z.1.1) (htriv x ⟨u, hu⟩)
        have hbot : W ≤ In ⊓ Sn := le_inf hW_le_In (hW_le.trans inf_le_left)
        rw [hSn.disjoint.eq_bot, le_bot_iff] at hbot
        exact hWbot hbot
      exact ce_irred_coboundary n Gn hGn hbr W hW_nontriv (fun u => hker u.1 (hW_le u.2).2) w hw

private lemma ceInvariant_quasiIso_aux
    (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) :
    let hA := ce_isDGLA B hB_symm hB_nondeg hB_inv
    let A := DGLA.ofIsDGLA hA
    (∀ (n : ℤ) (a : CECochain K L),
      a ∈ ceShiftedGrading K L n → (∀ x : L, ceLieDeriv x a = 0) →
      a ∈ A.coboundaries n → a = 0) ∧
    (∀ (n : ℤ) (y : CECochain K L),
      y ∈ A.cocycles n →
      ∃ a : CECochain K L, a ∈ ceShiftedGrading K L n ∧
        (∀ x : L, ceLieDeriv x a = 0) ∧ y - a ∈ A.coboundaries n) := by
  let _ : LieRingModule L (CECochain K L) :=
    { bracket := fun x a => ceLieDeriv x a
      add_lie := fun x y a => ceLieDeriv_add_left x y a
      lie_add := fun x a b => map_add (ceLieDeriv x) a b
      leibniz_lie := fun x y a => eq_add_of_sub_eq (ceLieDeriv_lie x y a).symm }
  have _ : LieModule K L (CECochain K L) :=
    { smul_lie := fun r x a => ceLieDeriv_smul_left r x a
      lie_smul := fun r x a => map_smul (ceLieDeriv x) r a }
  have _ : Module.Finite K (CECochain K L) := ceCochain_finite
  let I : LieSubmodule K L (CECochain K L) := LieModule.maxTrivSubmodule K L (CECochain K L)
  let S : LieSubmodule K L (CECochain K L) :=
    LieSubmodule.lieSpan K L { z | ∃ (x : L) (a : CECochain K L), ceLieDeriv x a = z }
  have hIS : IsCompl I S := by
    constructor
    · obtain ⟨M', hM'⟩ := weyl_complete_reducibility (K := K) (L := L) I
      have hS_le : S ≤ M' := by
        rw [LieSubmodule.lieSpan_le]
        rintro _ ⟨x, a, rfl⟩
        have ha : a ∈ I ⊔ M' := hM'.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top a
        rw [LieSubmodule.mem_sup] at ha
        rcases ha with ⟨a₀, ha₀, a₁, ha₁, rfl⟩
        have h0 : ceLieDeriv x a₀ = 0 := (LieModule.mem_maxTrivSubmodule K L _ a₀).mp ha₀ x
        rw [map_add, h0, zero_add]
        exact M'.lie_mem ha₁
      exact hM'.disjoint.mono_right hS_le
    · obtain ⟨W, hW⟩ := weyl_complete_reducibility (K := K) (L := L) S
      have hW_le : W ≤ I := by
        intro w hw
        rw [LieModule.mem_maxTrivSubmodule]
        intro x
        have h1 : ⁅x, w⁆ ∈ W := W.lie_mem hw
        have h2 : ⁅x, w⁆ ∈ S := LieSubmodule.subset_lieSpan ⟨x, w, rfl⟩
        have hbot : ⁅x, w⁆ ∈ S ⊓ W := ⟨h2, h1⟩
        rw [hW.disjoint.eq_bot] at hbot
        exact (LieSubmodule.mem_bot _).mp hbot
      exact hW.codisjoint.symm.mono_left hW_le
  have hd_S : ∀ u ∈ S, ceDiff K L u ∈ S := by
    intro u hu
    let dHom : CECochain K L →ₗ⁅K, L⁆ CECochain K L :=
      { __ := ceDiff K L
        map_lie' := fun {x a} => ceDiff_ceLieDeriv x a }
    have hle : S ≤ S.comap dHom := by
      rw [LieSubmodule.lieSpan_le]
      rintro _ ⟨x, a, rfl⟩
      show ceDiff K L (ceLieDeriv x a) ∈ S
      rw [ceDiff_ceLieDeriv]
      exact LieSubmodule.subset_lieSpan ⟨x, ceDiff K L a, rfl⟩
    exact hle hu
  intro hA A
  constructor
  · intro n a _ ha_inv ha_cob
    rcases ha_cob with ⟨u, _, rfl⟩
    let u' : CECochain K L := u
    have hu : u' ∈ I ⊔ S := hIS.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top u'
    rw [LieSubmodule.mem_sup] at hu
    rcases hu with ⟨u₀, hu₀, u₁, hu₁, hu_eq⟩
    have hd0 : ceDiff K L u₀ = 0 :=
      ceDiff_eq_zero_of_invariant ((LieModule.mem_maxTrivSubmodule K L _ u₀).mp hu₀)
    have hdu : A.d u = ceDiff K L u₁ := by
      change ceDiff K L u' = ceDiff K L u₁
      rw [← hu_eq, map_add, hd0, zero_add]
    rw [hdu] at ha_inv ⊢
    have hmemI : ceDiff K L u₁ ∈ I := (LieModule.mem_maxTrivSubmodule K L _ _).mpr ha_inv
    have hmemS : ceDiff K L u₁ ∈ S := hd_S u₁ hu₁
    have hbot : ceDiff K L u₁ ∈ I ⊓ S := ⟨hmemI, hmemS⟩
    rw [hIS.disjoint.eq_bot] at hbot
    exact (LieSubmodule.mem_bot _).mp hbot
  · intro n y hy
    let Gn : LieSubmodule K L (CECochain K L) :=
      { __ := ceShiftedGrading K L n
        lie_mem := fun {x a} ha => ceLieDeriv_mem_shifted x ha }
    let In : LieSubmodule K L Gn := I.comap Gn.incl
    obtain ⟨Sn, hSn⟩ := weyl_complete_reducibility (K := K) (L := L) In
    have hy_mem : (⟨y, hy.1⟩ : Gn) ∈ In ⊔ Sn :=
      hSn.codisjoint.eq_top.symm ▸ LieSubmodule.mem_top _
    rw [LieSubmodule.mem_sup] at hy_mem
    rcases hy_mem with ⟨a₀, ha₀, a₁, ha₁, hsum⟩
    have ha₀_inv : ∀ x : L, ceLieDeriv x a₀.1 = 0 :=
      (LieModule.mem_maxTrivSubmodule K L _ a₀.1).mp ha₀
    refine ⟨a₀.1, a₀.2, ha₀_inv, ?_⟩
    have hdiff_eq : y - a₀.1 = a₁.1 := by
      have : a₀.1 + a₁.1 = y := congrArg Subtype.val hsum
      rw [← this]; abel
    rw [hdiff_eq]
    let ker_d : LieSubmodule K L Gn :=
      { carrier := { z | ceDiff K L z.1 = 0 }
        zero_mem' := map_zero _
        add_mem' := fun {z₁ z₂} hz₁ hz₂ => by
          change ceDiff K L (z₁.1 + z₂.1) = 0
          rw [map_add, hz₁, hz₂, add_zero]
        smul_mem' := fun r {z} hz => by
          change ceDiff K L (r • z.1) = 0
          rw [map_smul, hz, smul_zero]
        lie_mem := fun {x z} hz => by
          show ceDiff K L (ceLieDeriv x z.1) = 0
          rw [ceDiff_ceLieDeriv, hz, map_zero] }
    have ha₁_ker : a₁ ∈ Sn ⊓ ker_d := by
      refine ⟨ha₁, ?_⟩
      show ceDiff K L a₁.1 = 0
      have hdy : ceDiff K L y = 0 := LinearMap.mem_ker.mp hy.2
      rw [← hdiff_eq, map_sub, hdy, ceDiff_eq_zero_of_invariant ha₀_inv, sub_self]
    let T : LieSubmodule K L Gn := Sn ⊓ ker_d
    exact ce_submodule_coboundary n Gn (fun u => u.2) (fun _ _ => rfl) In Sn ker_d hSn
      (fun u => LieModule.mem_maxTrivSubmodule K L _ u.1) (fun _ hz => hz)
      (Module.finrank K T) T rfl le_rfl a₁ ha₁_ker

omit [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] in
private def ceInvariantSubmodule : Submodule K (CECochain K L) where
  carrier := { a | ∀ x : L, ceLieDeriv x a = 0 }
  add_mem' := fun ha hb x => by simp [ha x, hb x]
  zero_mem' := fun x => map_zero _
  smul_mem' := fun r a ha x => by simp [ha x]

omit [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] in
private def ceInvariantGrading (n : ℤ) :
    Submodule K (ceInvariantSubmodule (K := K) (L := L)) where
  carrier := { a | a.1 ∈ ceShiftedGrading K L n }
  add_mem' := fun ha hb => Submodule.add_mem _ ha hb
  zero_mem' := Submodule.zero_mem _
  smul_mem' := fun r _ ha => Submodule.smul_mem _ r ha

omit [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] in
private lemma ceInvariant_dec_inv (a : CECochain K L) (x : L)
    (ha : ∀ y : L, ceLieDeriv y a = 0) (n : ℤ) :
    ceLieDeriv x
      (((AddEquiv.ofBijective (DirectSum.coeAddMonoidHom (ceShiftedGrading K L))
        (ceShiftedGrading_isInternal (K := K) (L := L))).symm a) n).1 = 0 := by
  let hI := ceShiftedGrading_isInternal (K := K) (L := L)
  let dec : CECochain K L ≃+ ⨁ k : ℤ, ceShiftedGrading K L k :=
    (AddEquiv.ofBijective (DirectSum.coeAddMonoidHom (ceShiftedGrading K L)) hI).symm
  let f : (⨁ k : ℤ, ceShiftedGrading K L k) →+ (⨁ k : ℤ, ceShiftedGrading K L k) :=
    DirectSum.toAddMonoid fun k =>
      (DirectSum.of (fun j => ceShiftedGrading K L j) k).comp
        { toFun := fun u => ⟨ceLieDeriv x u.1, ceLieDeriv_mem_shifted x u.2⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun u v => Subtype.ext (map_add _ _ _) }
  have hcomm : DirectSum.coeAddMonoidHom (ceShiftedGrading K L) (f (dec a)) = ceLieDeriv x a := by
    have hsum : ∀ z : ⨁ k : ℤ, ceShiftedGrading K L k,
        DirectSum.coeAddMonoidHom (ceShiftedGrading K L) (f z) =
        ceLieDeriv x (DirectSum.coeAddMonoidHom (ceShiftedGrading K L) z) := by
      intro z
      induction z using DirectSum.induction_on with
      | zero => simp
      | of k u => simp [f, DirectSum.toAddMonoid_of, DirectSum.coeAddMonoidHom_of]
      | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
    rw [hsum, show DirectSum.coeAddMonoidHom (ceShiftedGrading K L) (dec a) = a from
      (AddEquiv.ofBijective _ hI).apply_symm_apply a]
  rw [ha x] at hcomm
  have hf0 : f (dec a) = 0 := hI.1 (by rw [hcomm, map_zero])
  have hfn : (f (dec a)) n = 0 := by rw [hf0]; rfl
  have hfn_eval : ∀ z : ⨁ k : ℤ, ceShiftedGrading K L k,
      ((f z) n).1 = ceLieDeriv x (z n).1 := by
    intro z
    induction z using DirectSum.induction_on with
    | zero =>
      rw [f.map_zero]
      exact (map_zero (ceLieDeriv x)).symm
    | of k u =>
      simp only [f, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      by_cases hkn : k = n
      · subst hkn
        rw [DirectSum.of_eq_same k, DirectSum.of_eq_same k]
      · rw [DirectSum.of_eq_of_ne k n _ (Ne.symm hkn),
          DirectSum.of_eq_of_ne k n _ (Ne.symm hkn)]
        exact (map_zero _).symm
    | add z₁ z₂ h₁ h₂ =>
      rw [f.map_add]
      show (f z₁ n).1 + (f z₂ n).1 = ceLieDeriv x ((z₁ n).1 + (z₂ n).1)
      rw [h₁, h₂, map_add]
  rw [← hfn_eval (dec a), hfn]
  rfl

omit [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] in
private lemma ceInvariantGrading_isInternal :
    DirectSum.IsInternal (ceInvariantGrading (K := K) (L := L)) := by
  let hI := ceShiftedGrading_isInternal (K := K) (L := L)
  let dec : CECochain K L ≃+ ⨁ n : ℤ, ceShiftedGrading K L n :=
    (AddEquiv.ofBijective (DirectSum.coeAddMonoidHom (ceShiftedGrading K L)) hI).symm
  let lift : (⨁ n : ℤ, ceInvariantGrading (K := K) (L := L) n) →+
      (⨁ n : ℤ, ceShiftedGrading K L n) :=
    DFinsupp.mapRange.addMonoidHom fun n =>
      { toFun := fun u => ⟨u.1.1, u.2⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  have hlift_hom :
      (DirectSum.coeAddMonoidHom (ceShiftedGrading K L)).comp lift =
      (AddSubmonoidClass.subtype (ceInvariantSubmodule (K := K) (L := L))).comp
        (DirectSum.coeAddMonoidHom (ceInvariantGrading (K := K) (L := L))) := by
    refine DirectSum.addHom_ext' fun n => AddMonoidHom.ext fun u => ?_
    change DirectSum.coeAddMonoidHom (ceShiftedGrading K L)
        (DFinsupp.mapRange (fun k (v : ceInvariantGrading (K := K) (L := L) k) =>
          (⟨v.1.1, v.2⟩ : ceShiftedGrading K L k)) (fun _ => rfl)
          (DirectSum.of (fun k => ceInvariantGrading (K := K) (L := L) k) n u)) =
      (DirectSum.coeAddMonoidHom (ceInvariantGrading (K := K) (L := L))
        (DirectSum.of (fun k => ceInvariantGrading (K := K) (L := L) k) n u)).1
    rw [DirectSum.coeAddMonoidHom_of]
    have hof : DFinsupp.mapRange (fun k (v : ceInvariantGrading (K := K) (L := L) k) =>
          (⟨v.1.1, v.2⟩ : ceShiftedGrading K L k)) (fun _ => rfl)
        (DirectSum.of (fun k => ceInvariantGrading (K := K) (L := L) k) n u) =
        DirectSum.of (fun k => ceShiftedGrading K L k) n ⟨u.1.1, u.2⟩ :=
      DFinsupp.mapRange_single
    rw [hof, DirectSum.coeAddMonoidHom_of]
  have hlift_coe : ∀ x : ⨁ n : ℤ, ceInvariantGrading (K := K) (L := L) n,
      DirectSum.coeAddMonoidHom (ceShiftedGrading K L) (lift x) =
      (DirectSum.coeAddMonoidHom (ceInvariantGrading (K := K) (L := L)) x).1 :=
    fun x => DFunLike.congr_fun hlift_hom x
  constructor
  · intro x y hxy
    have hlift_eq : lift x = lift y := hI.1 (by rw [hlift_coe, hlift_coe, hxy])
    ext n
    exact congrArg (fun f => (f n).1) hlift_eq
  · intro a
    classical
    let x : ⨁ n : ℤ, ceInvariantGrading (K := K) (L := L) n :=
      DFinsupp.mapRange
        (fun n (u : ceShiftedGrading K L n) =>
          if h : ∀ y : L, ceLieDeriv y u.1 = 0 then ⟨⟨u.1, h⟩, u.2⟩ else 0)
        (fun n => by simp)
        (dec a.1)
    have hlift_x : lift x = dec a.1 := by
      ext n
      change (if h : ∀ y : L, ceLieDeriv y (dec a.1 n).1 = 0 then
        (⟨⟨(dec a.1 n).1, h⟩, (dec a.1 n).2⟩ : ceInvariantGrading (K := K) (L := L) n) else 0).1.1 =
        (dec a.1 n).1
      rw [dif_pos (fun y => ceInvariant_dec_inv a.1 y a.2 n)]
    refine ⟨x, Subtype.ext ?_⟩
    rw [← hlift_coe x, hlift_x]
    exact (AddEquiv.ofBijective _ hI).apply_symm_apply a.1

omit [CharZero K] [Module.Finite K L] [LieAlgebra.IsSemisimple K L] in
private noncomputable def ceInvariantDGLA : DGLA.{u, max u v} K where
  Carrier := ceInvariantSubmodule (K := K) (L := L)
  addCommGroup := inferInstance
  module := inferInstance
  grading := ceInvariantGrading (K := K) (L := L)
  grading_internal := ceInvariantGrading_isInternal (K := K) (L := L)
  d := 0
  bracket := 0
  d_mem := fun _ _ _ => Submodule.zero_mem _
  d_sq := fun _ => rfl
  bracket_mem := fun _ _ _ _ _ _ => Submodule.zero_mem _
  bracket_skew := fun _ _ _ _ _ _ => by simp
  bracket_jacobi := fun _ _ _ _ _ _ _ _ _ => by simp
  d_bracket := fun _ _ _ _ _ _ => by simp

private noncomputable def ceInvariantIncl
    (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) :
    DGLAHom (ceInvariantDGLA (K := K) (L := L))
      (DGLA.ofIsDGLA (ce_isDGLA B hB_symm hB_nondeg hB_inv)) where
  toLinearMap :=
    { toFun := fun a => a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_grading := fun _ _ ha => ha
  map_d := fun a => (ceDiff_eq_zero_of_invariant a.2).symm
  map_bracket := fun a c => (ceBracket_eq_zero_of_invariant B hB_symm hB_nondeg hB_inv a.2 c.2).symm

private lemma ceInvariantIncl_isQuasiIso
    (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) :
    (ceInvariantIncl B hB_symm hB_nondeg hB_inv).IsQuasiIso := by
  have haux := ceInvariant_quasiIso_aux B hB_symm hB_nondeg hB_inv
  intro n
  constructor
  · intro x hx hcob
    have hx0 : x.1 = 0 := haux.1 n x.1 hx.1 x.2 hcob
    have : x = 0 := Subtype.ext hx0
    rw [this]
    exact Submodule.zero_mem _
  · intro y hy
    obtain ⟨a, ha_grad, ha_inv, hdiff⟩ := haux.2 n y hy
    refine ⟨⟨a, ha_inv⟩, ⟨ha_grad, LinearMap.mem_ker.mpr rfl⟩, hdiff⟩

private lemma ce_cohomology_bracket_eq_zero
    (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) :
    (DGLA.ofIsDGLA (ce_isDGLA B hB_symm hB_nondeg hB_inv)).cohomologyDGLA.bracket = 0 := by
  set A := DGLA.ofIsDGLA (ce_isDGLA B hB_symm hB_nondeg hB_inv)
  have haux := ceInvariant_quasiIso_aux B hB_symm hB_nondeg hB_inv
  have hdeg : ∀ (m n : ℤ), A.cohomologyBracketDeg m n = 0 := by
    intro m n
    refine LinearMap.ext fun x => ?_
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      refine LinearMap.ext fun y => ?_
      induction y using Submodule.Quotient.induction_on with
      | _ y =>
        obtain ⟨a, ha_grad, ha_inv, hx_cob⟩ := haux.2 m x.1 x.2
        obtain ⟨c, hc_grad, hc_inv, hy_cob⟩ := haux.2 n y.1 y.2
        let ax : A.cocycles m := ⟨a, ha_grad, LinearMap.mem_ker.mpr (ceDiff_eq_zero_of_invariant ha_inv)⟩
        let cy : A.cocycles n := ⟨c, hc_grad, LinearMap.mem_ker.mpr (ceDiff_eq_zero_of_invariant hc_inv)⟩
        have hxq : (Submodule.Quotient.mk x : A.cohomology m) = Submodule.Quotient.mk ax := by
          rw [Submodule.Quotient.eq]
          exact hx_cob
        have hyq : (Submodule.Quotient.mk y : A.cohomology n) = Submodule.Quotient.mk cy := by
          rw [Submodule.Quotient.eq]
          exact hy_cob
        rw [hxq, hyq]
        simp only [DGLA.cohomologyBracketDeg, Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply]
        rw [Submodule.Quotient.mk_eq_zero]
        change A.bracket a c ∈ A.coboundaries (m + n)
        have hzero : A.bracket a c = 0 :=
          ceBracket_eq_zero_of_invariant B hB_symm hB_nondeg hB_inv ha_inv hc_inv
        rw [hzero]
        exact Submodule.zero_mem _
  have hbr : ∀ (m : ℤ) (a : A.cohomology m) (n : ℤ) (c : A.cohomology n),
      (DirectSum.toModule K ℤ ((⨁ i : ℤ, A.cohomology i) →ₗ[K] ⨁ i : ℤ, A.cohomology i) fun m =>
        { toFun := fun a =>
            DirectSum.toModule K ℤ (⨁ i : ℤ, A.cohomology i) fun n =>
              (DirectSum.lof K ℤ (fun k => A.cohomology k) (m + n)) ∘ₗ (A.cohomologyBracketDeg m n a)
          map_add' := fun a₁ a₂ => by ext n b; simp
          map_smul' := fun r a => by ext n b; simp })
        (DirectSum.lof K ℤ (fun k => A.cohomology k) m a)
        (DirectSum.lof K ℤ (fun k => A.cohomology k) n c) = 0 := by
    intro m a n c
    rw [DirectSum.toModule_lof]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [DirectSum.toModule_lof, LinearMap.comp_apply, hdeg m n,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  exact DirectSum.linearMap_ext K fun m => LinearMap.ext fun a =>
    DirectSum.linearMap_ext K fun n => LinearMap.ext fun c => hbr m a n c

private noncomputable def ceInvariantToCohom
    (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) :
    DGLAHom (ceInvariantDGLA (K := K) (L := L))
      (DGLA.ofIsDGLA (ce_isDGLA B hB_symm hB_nondeg hB_inv)).cohomologyDGLA :=
  let hA := ce_isDGLA B hB_symm hB_nondeg hB_inv
  let A := DGLA.ofIsDGLA hA
  let invD := ceInvariantDGLA (K := K) (L := L)
  let e : invD.Carrier ≃ₗ[K] ⨁ n : ℤ, invD.grading n :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap invD.grading) invD.grading_internal).symm
  let f : invD.Carrier →ₗ[K] A.cohomologyDGLA.Carrier :=
    (DirectSum.toModule K ℤ A.cohomologyDGLA.Carrier fun n =>
      (DirectSum.lof K ℤ (fun k => A.cohomology k) n) ∘ₗ
        { toFun := fun u => Submodule.Quotient.mk
            ⟨u.1.1, u.2, LinearMap.mem_ker.mpr (ceDiff_eq_zero_of_invariant u.1.2)⟩
          map_add' := fun u₁ u₂ => by
            rw [← Submodule.Quotient.mk_add]; rfl
          map_smul' := fun r u => by
            rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; rfl }) ∘ₗ e.toLinearMap
  have hf_of : ∀ (n : ℤ) (u : invD.grading n),
      f u.1 = DirectSum.lof K ℤ (fun k => A.cohomology k) n
        (Submodule.Quotient.mk ⟨u.1.1, u.2, LinearMap.mem_ker.mpr (ceDiff_eq_zero_of_invariant u.1.2)⟩) := by
    intro n u
    have heu : e u.1 = DirectSum.of (fun k => invD.grading k) n u := by
      apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap invD.grading) invD.grading_internal).injective
      rw [LinearEquiv.apply_symm_apply]
      change u.1 = DirectSum.coeAddMonoidHom invD.grading (DirectSum.of (fun k => invD.grading k) n u)
      rw [DirectSum.coeAddMonoidHom_of]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, heu]
    rw [← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
    rfl
  { toLinearMap := f
    map_grading := fun n x hx => by
      rw [hf_of n ⟨x, hx⟩]
      exact ⟨_, rfl⟩
    map_d := fun x => by
      change f 0 = 0
      exact map_zero f
    map_bracket := fun x y => by
      change f 0 = A.cohomologyDGLA.bracket (f x) (f y)
      rw [ce_cohomology_bracket_eq_zero B hB_symm hB_nondeg hB_inv]
      simp }

private lemma ceInvariantToCohom_isQuasiIso
    (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) :
    (ceInvariantToCohom B hB_symm hB_nondeg hB_inv).IsQuasiIso := by
  set A := DGLA.ofIsDGLA (ce_isDGLA B hB_symm hB_nondeg hB_inv)
  set invD := ceInvariantDGLA (K := K) (L := L)
  have haux := ceInvariant_quasiIso_aux B hB_symm hB_nondeg hB_inv
  have hf_of : ∀ (n : ℤ) (x : invD.Carrier) (hx : x ∈ invD.grading n),
      (ceInvariantToCohom B hB_symm hB_nondeg hB_inv).toLinearMap x =
      DirectSum.lof K ℤ (fun k => A.cohomology k) n
        (Submodule.Quotient.mk ⟨x.1, hx, LinearMap.mem_ker.mpr (ceDiff_eq_zero_of_invariant x.2)⟩) := by
    intro n x hx
    change (DirectSum.toModule K ℤ A.cohomologyDGLA.Carrier _)
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap invD.grading) invD.grading_internal).symm x) = _
    have heu : (LinearEquiv.ofBijective (DirectSum.coeLinearMap invD.grading) invD.grading_internal).symm x =
        DirectSum.of (fun k => invD.grading k) n ⟨x, hx⟩ := by
      apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap invD.grading) invD.grading_internal).injective
      rw [LinearEquiv.apply_symm_apply]
      change x = DirectSum.coeAddMonoidHom invD.grading (DirectSum.of (fun k => invD.grading k) n ⟨x, hx⟩)
      rw [DirectSum.coeAddMonoidHom_of]
    rw [heu, ← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
    rfl
  intro n
  constructor
  · intro x hx hcob
    rcases hcob with ⟨u, _, hux⟩
    have h0 : (ceInvariantToCohom B hB_symm hB_nondeg hB_inv).toLinearMap x = 0 :=
      hux.symm.trans rfl
    rw [hf_of n x hx.1] at h0
    have hq0 : (Submodule.Quotient.mk
        ⟨x.1, hx.1, LinearMap.mem_ker.mpr (ceDiff_eq_zero_of_invariant x.2)⟩ : A.cohomology n) = 0 := by
      have hcomp := congrArg (DirectSum.component K ℤ (fun k => A.cohomology k) n) h0
      rw [DirectSum.component.lof_self] at hcomp
      exact hcomp.trans (map_zero _)
    rw [Submodule.Quotient.mk_eq_zero] at hq0
    have hx0 : x.1 = 0 := haux.1 n x.1 hx.1 x.2 hq0
    have : x = 0 := Subtype.ext hx0
    rw [this]
    exact Submodule.zero_mem _
  · intro y hy
    rcases hy.1 with ⟨q, rfl⟩
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨a, ha_grad, ha_inv, hdiff⟩ := haux.2 n z.1 z.2
      let ax : invD.Carrier := ⟨a, ha_inv⟩
      refine ⟨ax, ⟨ha_grad, LinearMap.mem_ker.mpr rfl⟩, ?_⟩
      have hqeq : (Submodule.Quotient.mk z : A.cohomology n) =
          Submodule.Quotient.mk
            ⟨ax.1, ha_grad, LinearMap.mem_ker.mpr (ceDiff_eq_zero_of_invariant ax.2)⟩ := by
        rw [Submodule.Quotient.eq]
        exact hdiff
      have hEq : (DirectSum.lof K ℤ (fun k => A.cohomology k) n (Submodule.Quotient.mk z) :
          A.cohomologyDGLA.Carrier) =
          (ceInvariantToCohom B hB_symm hB_nondeg hB_inv).toLinearMap ax := by
        rw [hf_of n ax ha_grad, hqeq]
      rw [hEq, sub_self]
      exact Submodule.zero_mem _

private lemma ce_isFormal
    (B : LinearMap.BilinForm K L) (hB_symm : B.IsSymm)
    (hB_nondeg : B.Nondegenerate) (hB_inv : B.lieInvariant L) :
    (DGLA.ofIsDGLA (ce_isDGLA B hB_symm hB_nondeg hB_inv)).IsFormal := by
  refine Relation.EqvGen.trans _ (ceInvariantDGLA (K := K) (L := L)) _ ?_ ?_
  · exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _
        ⟨ceInvariantIncl B hB_symm hB_nondeg hB_inv,
         ceInvariantIncl_isQuasiIso B hB_symm hB_nondeg hB_inv⟩)
  · exact Relation.EqvGen.rel _ _
      ⟨ceInvariantToCohom B hB_symm hB_nondeg hB_inv,
       ceInvariantToCohom_isQuasiIso B hB_symm hB_nondeg hB_inv⟩

end WeylAndFormality

end OMA.P_mo_406159

theorem OMA.solution : type_of% @OMA.S_mo_406159.main := by
  intro K _ _ L _ _ _ _ B hB_symm hB_nondeg hB_inv
  exact ⟨OMA.P_mo_406159.ce_isDGLA B hB_symm hB_nondeg hB_inv,
    OMA.P_mo_406159.ce_cohomology_bracket_eq_zero B hB_symm hB_nondeg hB_inv,
    OMA.P_mo_406159.ce_isFormal B hB_symm hB_nondeg hB_inv⟩


