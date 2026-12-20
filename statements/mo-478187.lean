import Mathlib

/-!
# Non-vanishing of a push-forward Fourier-Harish-Chandra transform on a compact set

Source: https://mathoverflow.net/questions/478187
Credit: @chenyangsu (mathematical blueprint building on @meta1529-dev, Left to Solve desk note #2536973)

Let `G ⊂ GL_d(ℝ)` be a non-compact semisimple Lie group with maximal compact subgroup `K ⊂ G`,
Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭`, maximal abelian subspace `𝔞 ⊂ 𝔭`, and spherical functions
`φ_{-λ}` (`λ ∈ 𝔞_ℂ^*`). Given `v ∈ ℝ^d` with stabilizer `H = Stab_G(v)` and closed orbit
`X = G · v ≅ H \ G`, MathOverflow question 478187 asks whether for every compact set
`C ⊂ 𝔞_ℂ^*` there exists `s ∈ C_c^∞(X)` whose push-forward Fourier-Harish-Chandra transform
`s̃(λ) = ∫_G s(g⁻¹ · v) φ_{-λ}(g) dg` does not vanish on `C`, highlighting the case
`G = O(n, m)` and `H = O(n)` for `n > m ≥ 1`.

We define the indefinite orthogonal group `O(n, m)`, its maximal compact subgroup
`K = O(n) × O(m)` with normalized Haar probability measure, the exact Iwasawa projection
`H : O(n, m) → ℝ^m` via leading principal minors of the isotropic-flag Gram matrix, and the
genuine Harish-Chandra spherical integral
`φ_{-λ}(g) = ∫_{k ∈ K} exp(∑_j (-λ_j - ρ_j) H_j(g k)) dk`, where `ρ_j = (n + m - 2j - 2) / 2`.

Theorem `main` gives a complete three-part resolution:
1. Affirmative when `H ⊆ K`, in particular for `G = O(n, m)` (`n > m ≥ 1`) acting diagonally
   on `(ℝ^{n+m})^m` with standard positive `m`-frame `v_0`: the orbit `X = G · v_0` is the closed
   algebraic subvariety of `J`-orthonormal `m`-frames, the stabilizer is `H = O(n) × {I_m} ⊆ K`,
   and for every compact `C ⊂ ℂ^m` and every left Haar measure `μ` on `O(n, m)`, there exists
   a globally smooth compactly supported function `S ∈ C_c^∞((ℝ^{n+m})^m)` (whose restriction to
   `X` lies in `C_c^∞(X)`) such that `s̃(λ)` is integrable and nonvanishing for every `λ ∈ C`.
2. Negative in general, even when `H` is compact and `X` is a closed algebraic subvariety:
   for `G = O(3, 1)` and the hyperbolic boost `a_π` of distance `π`, the vector `v_π = a_π · e_4`
   has closed orbit `X = { x ∈ ℝ^4 | x_4^2 - x_1^2 - x_2^2 - x_3^2 = 1 }` and compact stabilizer
   `H_π = a_π (O(3) × {1}) a_π⁻¹ ≅ O(3)`, yet at the compact singleton `C = { i }` we have
   `∫_{O(3, 1)} s(g⁻¹ · v_π) φ_{-i}(g) dμ(g) = 0` for every continuous compactly supported
   function `s : X → ℂ` (in particular every `s ∈ C_c^∞(X)`).
3. Obstruction for noncompact stabilizers: on any locally compact Hausdorff topological group `G`
   with left Haar measure `μ` and any closed noncompact subgroup `H ≤ G`, no nonzero continuous
   left `H`-invariant function `F : G → ℂ` is `μ`-integrable. Concretely, in `G = O(3, 1)` the
   spacelike vector `v_sp = e_1` has closed algebraic orbit
   `X_sp = { x ∈ ℝ^4 | x_4^2 - x_1^2 - x_2^2 - x_3^2 = -1 }` and noncompact stabilizer
   `H_sp ≅ O(2, 1)`, and at `λ = -ρ = -1` (where `φ_{-λ} ≡ 1`) the integrand
   `g ↦ s(g⁻¹ · v_sp) φ_{-λ}(g)` fails to be integrable for every nonzero continuous `s : X_sp → ℂ`.
-/

namespace OMA.S_mo_478187

open Matrix MeasureTheory

/-- The signature matrix `J = diag(-I_n, I_m)` on `Fin n ⊕ Fin m`. -/
def sigMatrix (n m : ℕ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)))

/-- The indefinite orthogonal group `O(n, m) = { g ∈ M_{n+m}(ℝ) | gᵀ J g = J }`. -/
def IndefiniteOrthogonal (n m : ℕ) : Type :=
  { g : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ // gᵀ * sigMatrix n m * g = sigMatrix n m }

instance instGroupIndefiniteOrthogonal (n m : ℕ) : Group (IndefiniteOrthogonal n m) where
  one := ⟨1, by simp⟩
  mul g h := ⟨g.1 * h.1, by
    calc (g.1 * h.1)ᵀ * sigMatrix n m * (g.1 * h.1)
        = h.1ᵀ * (g.1ᵀ * sigMatrix n m * g.1) * h.1 := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = h.1ᵀ * sigMatrix n m * h.1 := by rw [g.2]
      _ = sigMatrix n m := h.2⟩
  inv g := ⟨sigMatrix n m * g.1ᵀ * sigMatrix n m, by
    have hJsq : sigMatrix n m * sigMatrix n m = 1 := by
      rw [sigMatrix, Matrix.diagonal_mul_diagonal]
      ext i j
      cases i <;> cases j <;> simp [Matrix.diagonal, Matrix.one_apply]
    have hJt : (sigMatrix n m)ᵀ = sigMatrix n m := Matrix.diagonal_transpose _
    have hleft : (sigMatrix n m * g.1ᵀ * sigMatrix n m) * g.1 = 1 := by
      calc (sigMatrix n m * g.1ᵀ * sigMatrix n m) * g.1
          = sigMatrix n m * (g.1ᵀ * sigMatrix n m * g.1) := by simp [Matrix.mul_assoc]
        _ = sigMatrix n m * sigMatrix n m := by rw [g.2]
        _ = 1 := hJsq
    have hright : g.1 * (sigMatrix n m * g.1ᵀ * sigMatrix n m) = 1 :=
      mul_eq_one_comm.mp hleft
    calc (sigMatrix n m * g.1ᵀ * sigMatrix n m)ᵀ * sigMatrix n m *
            (sigMatrix n m * g.1ᵀ * sigMatrix n m)
        = sigMatrix n m * g.1 * (sigMatrix n m * sigMatrix n m) *
            (sigMatrix n m * g.1ᵀ * sigMatrix n m) := by
          simp [Matrix.transpose_mul, hJt, Matrix.mul_assoc]
      _ = sigMatrix n m * (g.1 * (sigMatrix n m * g.1ᵀ * sigMatrix n m)) := by
          rw [hJsq, Matrix.mul_one, Matrix.mul_assoc]
      _ = sigMatrix n m := by rw [hright, Matrix.mul_one]⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel g := Subtype.ext <| by
    have hJsq : sigMatrix n m * sigMatrix n m = 1 := by
      rw [sigMatrix, Matrix.diagonal_mul_diagonal]
      ext i j
      cases i <;> cases j <;> simp [Matrix.diagonal, Matrix.one_apply]
    change (sigMatrix n m * g.1ᵀ * sigMatrix n m) * g.1 = 1
    calc (sigMatrix n m * g.1ᵀ * sigMatrix n m) * g.1
        = sigMatrix n m * (g.1ᵀ * sigMatrix n m * g.1) := by simp [Matrix.mul_assoc]
      _ = sigMatrix n m * sigMatrix n m := by rw [g.2]
      _ = 1 := hJsq

instance instTopologicalSpaceIndefiniteOrthogonal (n m : ℕ) :
    TopologicalSpace (IndefiniteOrthogonal n m) :=
  inferInstanceAs (TopologicalSpace { _g : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ // _ })

instance instT2SpaceIndefiniteOrthogonal (n m : ℕ) :
    T2Space (IndefiniteOrthogonal n m) :=
  inferInstanceAs (T2Space { _g : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ // _ })

instance instSecondCountableTopologyIndefiniteOrthogonal (n m : ℕ) :
    SecondCountableTopology (IndefiniteOrthogonal n m) := by
  have hind : Topology.IsInducing
      (fun g : IndefiniteOrthogonal n m => (Matrix.of.symm g.1 :
        (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m) → ℝ)) :=
    (Topology.IsInducing.id).comp Topology.IsInducing.subtypeVal
  exact hind.secondCountableTopology

instance instLocallyCompactSpaceIndefiniteOrthogonal (n m : ℕ) :
    LocallyCompactSpace (IndefiniteOrthogonal n m) := by
  have hclosed : IsClosed
      { g : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ |
        gᵀ * sigMatrix n m * g = sigMatrix n m } :=
    isClosed_eq ((continuous_id.matrix_transpose.mul continuous_const).mul continuous_id)
      continuous_const
  have hind : Topology.IsInducing
      (fun g : IndefiniteOrthogonal n m => (Matrix.of.symm g.1 :
        (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m) → ℝ)) :=
    (Topology.IsInducing.id).comp Topology.IsInducing.subtypeVal
  have hrange : Set.range (fun g : IndefiniteOrthogonal n m => (Matrix.of.symm g.1 :
      (Fin n ⊕ Fin m) → (Fin n ⊕ Fin m) → ℝ)) =
      { g : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ |
        gᵀ * sigMatrix n m * g = sigMatrix n m } := by
    ext A
    exact ⟨by rintro ⟨⟨a, ha⟩, rfl⟩; exact ha, fun hA => ⟨⟨Matrix.of A, hA⟩, rfl⟩⟩
  exact hind.locallyCompactSpace (hrange.symm ▸ hclosed.isLocallyClosed)

instance instIsTopologicalGroupIndefiniteOrthogonal (n m : ℕ) :
    IsTopologicalGroup (IndefiniteOrthogonal n m) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
    _
  continuous_inv := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtype_val.matrix_transpose).mul continuous_const)
    _

instance instMeasurableSpaceIndefiniteOrthogonal (n m : ℕ) :
    MeasurableSpace (IndefiniteOrthogonal n m) :=
  borel (IndefiniteOrthogonal n m)

instance instBorelSpaceIndefiniteOrthogonal (n m : ℕ) :
    BorelSpace (IndefiniteOrthogonal n m) :=
  ⟨rfl⟩

/-- The real orthogonal group `O(k) = { A ∈ M_k(ℝ) | Aᵀ A = I_k }`. -/
def OrthogonalMat (k : ℕ) : Type :=
  { A : Matrix (Fin k) (Fin k) ℝ // Aᵀ * A = 1 }

instance instGroupOrthogonalMat (k : ℕ) : Group (OrthogonalMat k) where
  one := ⟨1, by simp⟩
  mul A B := ⟨A.1 * B.1, by
    calc (A.1 * B.1)ᵀ * (A.1 * B.1)
        = B.1ᵀ * (A.1ᵀ * A.1) * B.1 := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B.1ᵀ * 1 * B.1 := by rw [A.2]
      _ = 1 := by rw [Matrix.mul_one, B.2]⟩
  inv A := ⟨A.1ᵀ, by
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp A.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext a.2

instance instTopologicalSpaceOrthogonalMat (k : ℕ) : TopologicalSpace (OrthogonalMat k) :=
  inferInstanceAs (TopologicalSpace { A : Matrix (Fin k) (Fin k) ℝ // Aᵀ * A = 1 })

instance instT2SpaceOrthogonalMat (k : ℕ) : T2Space (OrthogonalMat k) :=
  inferInstanceAs (T2Space { A : Matrix (Fin k) (Fin k) ℝ // Aᵀ * A = 1 })

instance instSecondCountableTopologyOrthogonalMat (k : ℕ) :
    SecondCountableTopology (OrthogonalMat k) := by
  have hind : Topology.IsInducing
      (fun A : OrthogonalMat k => (Matrix.of.symm A.1 : Fin k → Fin k → ℝ)) :=
    (Topology.IsInducing.id).comp Topology.IsInducing.subtypeVal
  exact hind.secondCountableTopology

instance instCompactSpaceOrthogonalMat (k : ℕ) : CompactSpace (OrthogonalMat k) := by
  have hclosed : IsClosed { A : Matrix (Fin k) (Fin k) ℝ | Aᵀ * A = 1 } :=
    isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const
  have hbox : IsCompact
      { A : Matrix (Fin k) (Fin k) ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1 } := by
    have hpi : IsCompact
        (Set.univ.pi fun (_ : Fin k) => Set.univ.pi fun (_ : Fin k) => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have heq : (Set.univ.pi fun (_ : Fin k) => Set.univ.pi fun (_ : Fin k) => Set.Icc (-1 : ℝ) 1) =
        { A : Fin k → Fin k → ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1 } := by
      ext A
      simp only [Set.mem_univ_pi, Set.mem_ofPred_eq]
    exact heq ▸ hpi
  have hsub : { A : Matrix (Fin k) (Fin k) ℝ | Aᵀ * A = 1 } ⊆
      { A : Matrix (Fin k) (Fin k) ℝ | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1 } := by
    intro A hA i j
    have hdiag : (Aᵀ * A) j j = 1 := by rw [hA]; simp
    rw [Matrix.mul_apply] at hdiag
    have hsq : (A i j) ^ 2 ≤ 1 := by
      rw [← hdiag]
      calc (A i j) ^ 2 = Aᵀ j i * A i j := by simp [sq]
        _ ≤ ∑ r : Fin k, Aᵀ j r * A r j := by
          refine Finset.single_le_sum (f := fun r => Aᵀ j r * A r j) (fun r _ => ?_)
            (Finset.mem_univ i)
          simp only [Matrix.transpose_apply]
          exact mul_self_nonneg (A r j)
    exact ⟨by nlinarith, by nlinarith⟩
  have hcomp : IsCompact { A : Matrix (Fin k) (Fin k) ℝ | Aᵀ * A = 1 } :=
    hbox.of_isClosed_subset hclosed hsub
  exact ⟨isCompact_iff_isCompact_univ.mp hcomp⟩

instance instIsTopologicalGroupOrthogonalMat (k : ℕ) : IsTopologicalGroup (OrthogonalMat k) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
    _
  continuous_inv := Continuous.subtype_mk continuous_subtype_val.matrix_transpose _

instance instMeasurableSpaceOrthogonalMat (k : ℕ) : MeasurableSpace (OrthogonalMat k) :=
  borel (OrthogonalMat k)

instance instBorelSpaceOrthogonalMat (k : ℕ) : BorelSpace (OrthogonalMat k) :=
  ⟨rfl⟩

/-- The maximal compact subgroup `K = O(n) × O(m)` of `O(n, m)`. -/
abbrev MaxCompact (n m : ℕ) : Type :=
  OrthogonalMat n × OrthogonalMat m

/-- The block-diagonal embedding `O(n) × O(m) ↪ O(n, m)`. -/
def maxCompactEmb (n m : ℕ) : MaxCompact n m →* IndefiniteOrthogonal n m where
  toFun k := ⟨Matrix.fromBlocks k.1.1 0 0 k.2.1, by
    have hsig : sigMatrix n m = Matrix.fromBlocks (-1 : Matrix (Fin n) (Fin n) ℝ) 0 0 1 := by
      ext i j
      cases i <;> cases j <;>
        simp [sigMatrix, Matrix.fromBlocks, Matrix.diagonal, Matrix.one_apply]
      split_ifs <;> simp
    rw [hsig, Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [k.1.2, k.2.2]⟩
  map_one' := Subtype.ext <| by
    change Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 1 = 1
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  map_mul' a b := Subtype.ext <| by
    change Matrix.fromBlocks (a.1.1 * b.1.1) 0 0 (a.2.1 * b.2.1) =
      Matrix.fromBlocks a.1.1 0 0 a.2.1 * Matrix.fromBlocks b.1.1 0 0 b.2.1
    rw [Matrix.fromBlocks_multiply]
    simp

/-- Normalized Haar probability measure on the compact group `K = O(n) × O(m)`. -/
noncomputable def haarMaxCompact (n m : ℕ) : Measure (MaxCompact n m) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Standard isotropic basis vectors `ξ_j = e_{inl j} + e_{inr j}` (`j : Fin m`, `m ≤ n`)
generating the maximal isotropic flag used for the Iwasawa decomposition `O(n, m) = K A N`. -/
def isotropicVec {n m : ℕ} (hnm : m ≤ n) (j : Fin m) : Fin n ⊕ Fin m → ℝ :=
  Pi.single (Sum.inl (Fin.castLE hnm j)) 1 + Pi.single (Sum.inr j) 1

/-- The `m × m` positive-block projection matrix `M(g)_{r, j} = (g · ξ_j)_{inr r}`. -/
def iwasawaMat {n m : ℕ} (hnm : m ≤ n) (g : IndefiniteOrthogonal n m) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun r j => (g.1.mulVec (isotropicVec hnm j)) (Sum.inr r)

/-- Leading `k × k` principal minor `Δ_k(g) = det((M(g)ᵀ M(g))_{1..k, 1..k})`. -/
def iwasawaMinor {n m : ℕ} (hnm : m ≤ n) (g : IndefiniteOrthogonal n m)
    (k : ℕ) (hk : k ≤ m) : ℝ :=
  (((iwasawaMat hnm g)ᵀ * iwasawaMat hnm g).submatrix (Fin.castLE hk) (Fin.castLE hk)).det

/-- The Iwasawa projection `H : O(n, m) → ℝ^m`, defined by
`H_j(g) = (1/2) log (Δ_{j+1}(g) / Δ_j(g))`. -/
noncomputable def iwasawaH {n m : ℕ} (hnm : m ≤ n) (g : IndefiniteOrthogonal n m) (j : Fin m) :
    ℝ :=
  (1 / 2 : ℝ) *
    Real.log (iwasawaMinor hnm g (j.1 + 1) j.2 / iwasawaMinor hnm g j.1 (Nat.le_of_lt j.2))

/-- The half-sum of positive restricted roots `ρ_j = (n + m - 2j - 2) / 2` for `O(n, m)`. -/
noncomputable def rhoVec (n m : ℕ) (j : Fin m) : ℝ :=
  ((n : ℝ) + (m : ℝ) - 2 * (j : ℝ) - 2) / 2

/-- The Harish-Chandra spherical function `φ_{-λ}` on `O(n, m)` (`m ≤ n`),
`φ_{-λ}(g) = ∫_{k ∈ K} exp(∑_j (-λ_j - ρ_j) H_j(g k)) dk`. -/
noncomputable def sphericalFn {n m : ℕ} (hnm : m ≤ n) (lam : Fin m → ℂ)
    (g : IndefiniteOrthogonal n m) : ℂ :=
  ∫ k : MaxCompact n m,
    Complex.exp (∑ j : Fin m,
      (-lam j - (rhoVec n m j : ℂ)) * (iwasawaH hnm (g * maxCompactEmb n m k) j : ℂ))
    ∂(haarMaxCompact n m)

/-- The indefinite bilinear form `⟨x, y⟩_J = ∑_j x_{inr j} y_{inr j} - ∑_i x_{inl i} y_{inl i}`
preserved by `O(n, m)`. -/
def indefInner (n m : ℕ) (x y : Fin n ⊕ Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, x (Sum.inr j) * y (Sum.inr j)) - (∑ i : Fin n, x (Sum.inl i) * y (Sum.inl i))

/-- Diagonal left linear action of `O(n, m)` on `m`-frames `(ℝ^{n+m})^m`. -/
def frameAction {n m : ℕ} (g : IndefiniteOrthogonal n m) (x : Fin m → Fin n ⊕ Fin m → ℝ) :
    Fin m → Fin n ⊕ Fin m → ℝ :=
  fun j => g.1.mulVec (x j)

/-- The standard positive `m`-frame `v_0 = (e_{inr 0}, ..., e_{inr (m-1)}) ∈ (ℝ^{n+m})^m`,
whose stabilizer in `O(n, m)` is `O(n) × {I_m} ⊆ K`. -/
def baseFrame (n m : ℕ) : Fin m → Fin n ⊕ Fin m → ℝ :=
  fun j => Pi.single (Sum.inr j) 1

/-- The `O(n, m)`-orbit of the standard positive `m`-frame `v_0`. -/
def frameOrbit (n m : ℕ) : Set (Fin m → Fin n ⊕ Fin m → ℝ) :=
  Set.range (fun g : IndefiniteOrthogonal n m => frameAction g (baseFrame n m))

/-- The stabilizer in `O(n, m)` of the standard positive `m`-frame `v_0`. -/
def frameStab (n m : ℕ) : Set (IndefiniteOrthogonal n m) :=
  { g : IndefiniteOrthogonal n m | frameAction g (baseFrame n m) = baseFrame n m }

/-- The hyperbolic boost matrix of distance `r` in the `(inl 0, inr 0)` plane of `ℝ^{3,1}`. -/
noncomputable def boost31Mat (r : ℝ) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl 0, Sum.inl 0 => Real.cosh r
    | Sum.inl 0, Sum.inr 0 => Real.sinh r
    | Sum.inr 0, Sum.inl 0 => Real.sinh r
    | Sum.inr 0, Sum.inr 0 => Real.cosh r
    | Sum.inl 1, Sum.inl 1 => 1
    | Sum.inl 2, Sum.inl 2 => 1
    | _, _ => 0

/-- The hyperbolic boost `a_r ∈ O(3, 1)` of distance `r`. -/
noncomputable def boost31 (r : ℝ) : IndefiniteOrthogonal 3 1 :=
  ⟨boost31Mat r, by
    ext i j
    have hcs : Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq r
    fin_cases i <;> fin_cases j <;>
      simp [boost31Mat, sigMatrix, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three] <;>
      nlinarith⟩

/-- The boosted timelike vector `v_r = a_r · e_{inr 0} ∈ ℝ^4`. -/
noncomputable def boostedVec31 (r : ℝ) : Fin 3 ⊕ Fin 1 → ℝ :=
  (boost31 r).1.mulVec (Pi.single (Sum.inr 0) 1)

/-- The standard spacelike unit vector `v_sp = e_{inl 0} ∈ ℝ^4`. -/
def spacelikeVec31 : Fin 3 ⊕ Fin 1 → ℝ :=
  Pi.single (Sum.inl 0) 1

/-- The `O(3, 1)`-orbit of a vector `v ∈ ℝ^4`. -/
def orbit31 (v : Fin 3 ⊕ Fin 1 → ℝ) : Set (Fin 3 ⊕ Fin 1 → ℝ) :=
  Set.range (fun g : IndefiniteOrthogonal 3 1 => g.1.mulVec v)

/-- The stabilizer in `O(3, 1)` of a vector `v ∈ ℝ^4`. -/
def stab31 (v : Fin 3 ⊕ Fin 1 → ℝ) : Set (IndefiniteOrthogonal 3 1) :=
  { g : IndefiniteOrthogonal 3 1 | g.1.mulVec v = v }

theorem main :
    (∀ (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n),
      frameOrbit n m =
        { x : Fin m → Fin n ⊕ Fin m → ℝ |
          ∀ i j : Fin m, indefInner n m (x i) (x j) = if i = j then 1 else 0 } ∧
      frameStab n m =
        Set.range (fun A : OrthogonalMat n => maxCompactEmb n m (A, 1)) ∧
      ∀ (μ : Measure (IndefiniteOrthogonal n m)) [Measure.IsHaarMeasure μ]
        (C : Set (Fin m → ℂ)), IsCompact C →
        ∃ S : (Fin m → Fin n ⊕ Fin m → ℝ) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) S ∧ HasCompactSupport S ∧
          ∀ lam ∈ C,
            Integrable (fun g : IndefiniteOrthogonal n m =>
              (S (frameAction g⁻¹ (baseFrame n m)) : ℂ) *
                sphericalFn (Nat.le_of_lt hmn) lam g) μ ∧
            (∫ g : IndefiniteOrthogonal n m,
              (S (frameAction g⁻¹ (baseFrame n m)) : ℂ) *
                sphericalFn (Nat.le_of_lt hmn) lam g ∂μ) ≠ 0) ∧
    (orbit31 (boostedVec31 Real.pi) =
        { x : Fin 3 ⊕ Fin 1 → ℝ | indefInner 3 1 x x = 1 } ∧
      IsCompact (stab31 (boostedVec31 Real.pi)) ∧
      ∀ (μ : Measure (IndefiniteOrthogonal 3 1)) [Measure.IsHaarMeasure μ]
        (s : orbit31 (boostedVec31 Real.pi) → ℂ),
        Continuous s → HasCompactSupport s →
        Integrable (fun g : IndefiniteOrthogonal 3 1 =>
          s ⟨g⁻¹.1.mulVec (boostedVec31 Real.pi), ⟨g⁻¹, rfl⟩⟩ *
            sphericalFn (by decide : 1 ≤ 3) (fun _ => Complex.I) g) μ ∧
        (∫ g : IndefiniteOrthogonal 3 1,
          s ⟨g⁻¹.1.mulVec (boostedVec31 Real.pi), ⟨g⁻¹, rfl⟩⟩ *
            sphericalFn (by decide : 1 ≤ 3) (fun _ => Complex.I) g ∂μ) = 0) ∧
    ((∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
        (μ : Measure G) [Measure.IsHaarMeasure μ] (H : Subgroup G),
        IsClosed (H : Set G) → ¬ IsCompact (H : Set G) →
        ∀ (F : G → ℂ), Continuous F → (∀ h ∈ H, ∀ g : G, F (h * g) = F g) →
          (∃ g : G, F g ≠ 0) → ¬ Integrable F μ) ∧
      orbit31 spacelikeVec31 =
        { x : Fin 3 ⊕ Fin 1 → ℝ | indefInner 3 1 x x = -1 } ∧
      IsClosed (stab31 spacelikeVec31) ∧
      ¬ IsCompact (stab31 spacelikeVec31) ∧
      (∀ g : IndefiniteOrthogonal 3 1,
        sphericalFn (by decide : 1 ≤ 3) (fun _ => (-1 : ℂ)) g = 1) ∧
      ∀ (μ : Measure (IndefiniteOrthogonal 3 1)) [Measure.IsHaarMeasure μ]
        (s : orbit31 spacelikeVec31 → ℂ),
        Continuous s → (∃ x, s x ≠ 0) →
        ¬ Integrable (fun g : IndefiniteOrthogonal 3 1 =>
          s ⟨g⁻¹.1.mulVec spacelikeVec31, ⟨g⁻¹, rfl⟩⟩ *
            sphericalFn (by decide : 1 ≤ 3) (fun _ => (-1 : ℂ)) g) μ) := by
  sorry

end OMA.S_mo_478187
