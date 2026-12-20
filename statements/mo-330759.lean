import Mathlib

/-!
# When is the graph of a morphism between smooth projective varieties nef?

Source: https://mathoverflow.net/questions/330759
Credit: @chenyangsu (following @Cameron-Lyons blueprint #2676706 and #2677052)

Original question (Zhiyu, MathOverflow 330759):
Let f : X -> Y be a morphism between smooth projective varieties over an algebraically closed
field. The graph Gamma_f is a cycle of codimension m = dim Y inside X x Y.
1. When is Gamma_f nef?
2. When is Gamma_f a scheme-theoretic complete intersection of ample divisors?
3. What happens for the diagonal f = id (curves, surfaces, threefolds) and for curve targets
   (in particular Y = P^1)?

Geometric inputs and formalization structure:

Part 1 (Nefness via Kunneth pairings, Lefschetz supertrace, and image-only dependence):
- Cohomology and Kunneth signs: A smooth projective variety of dimension d has a graded
  finite-dimensional Q-cohomology PoincareSpace d vanishing above degree 2d, with a
  graded-commutative nondegenerate Poincare pairing pair p q (zero for p + q != 2d, satisfying
  pair q p v u = (-1)^(p * q) * pair p q u v). On X x Y, the Kunneth product pairing carries
  the exact Koszul sign (-1)^(s * (2n - t)) from commuting factors of degrees s and 2n - t.
- Projection formula: A morphism f : X -> Y induces pullback f^* : H^q(Y) -> H^q(X) and proper
  pushforward f_* : H^p(X) -> H^r(Y) (for p + 2m = r + 2n) satisfying the projection formula
  pair_X q p (f^* gamma) alpha = pair_Y q r gamma (f_* alpha).
- Graph and diagonal classes: The diagonal [Delta_Y] = sum_i e^i (x) e_i and graph
  [Gamma_f] = (f x id)^* [Delta_Y] satisfy for every m-cycle class Z on X x Y the exact
  three-way identity
    <Gamma_f, Z>_{X x Y} = <Delta_Y, (f x id)_* Z>_{Y x Y} = supertrace_Y ((f x id)_* Z),
  where supertrace_Y(W) = sum_q (-1)^q tr(Phi_W | H^q(Y)) is the Lefschetz supertrace of the
  cohomological correspondence operator Phi_W. In particular, the diagonal self-intersection
  equals the topological Euler characteristic chi_top(Y) = sum_q (-1)^q dim H^q(Y), giving the
  universal higher-dimensional obstruction chi_top(Y) >= 0 (for curves, surfaces, threefolds,
  and all dimensions m) whenever Delta_Y is nef or Gamma_f is nef for a surjective f.
- Positive-degree multisection lifts via closed points and Zariski's lemma: For any irreducible
  m-dimensional subvariety W in f(X) x Y with function field K = kappa(eta_W), an affine chart
  Spec A of the nonempty finite-type fiber (X x Y)_{eta_W} over K is a nontrivial finite-type
  K-algebra; any maximal ideal m of A (closed point z of the fiber) has finite residue field
  extension A/m over K of strictly positive degree d = [kappa(z) : K] >= 1, giving a lifted
  m-cycle Z on X x Y with (f x id)_* Z = d * W.
- Image-only nefness criterion: For every proper pushforward and positive-degree lift law
  relating effective m-cycles EffX on X x Y and effective m-cycles EffImg supported on
  im(f) x Y, Gamma_f is nef on X x Y iff Delta_Y pairs nonnegatively with EffImg iff
  supertrace_Y >= 0 on EffImg. Hence nefness of Gamma_f depends ONLY on the image f(X) in Y
  (and for surjective f, Gamma_f is nef iff Delta_Y is nef on Y x Y).
- Concrete verifications:
  * Point target (m = 0): Gamma_f is trivially nef (self-intersection 1).
  * Constant morphism f(x) = y_0 into any connected smooth projective Y: (f x id)_* projects
    every m-cycle onto multiples of the fiber [pt_Y] (x) [Y], which pairs with Delta_Y to 1,
    so Gamma_f = X x {y_0} is ALWAYS nef.
  * Smooth projective curve C of genus g (m = 1, symplectic H^1 of dimension 2g):
    <Delta_C, Delta_C> = 2 - 2g. Hence for id_C (and any nonconstant/surjective f : X -> C),
    Delta_C is nef iff g <= 1 (failing for every g >= 2 since 2 - 2g < 0), and ample iff g = 0
    (P^1, where <Delta_{P^1}, a([pt] (x) [P^1]) + b([P^1] (x) [pt])> = a + b > 0).

Part 2 (Scheme-theoretic complete intersection of ample divisors):
- Linear Rado by deletion: In any finite-dimensional k-vector space V, a family of m subspaces
  W_0, ..., W_{m-1} admits a linearly independent transversal (v_i in W_i) iff every subset
  S of Fin m satisfies |S| <= finrank (sup_{i in S} W_i). Applying this to vertical first jets
  in the m-dimensional vertical Zariski cotangent space T^*_{f(x)} Y = m_B / (K_x + m_B^2) at
  a single closed point p = (x, f(x)) in Gamma_f gives the exact subset-rank criterion for full
  vertical Jacobian rank at p (both for subspaces of sections of ample bundles and for single
  divisor tuples).
- Transverse vertical-jet Nakayama test and primary ideal globalization: In a Noetherian local
  ring (B, m_B) where the graph ideal I and vertical fiber ideal K_x meet transversely
  (I + K_x = m_B and I cap K_x = I * K_x, verified explicitly for every smooth polynomial graph
  in k[u_1, ..., u_n, y_1, ..., y_m]), an ideal J <= I equals I iff its vertical first jets
  span m_B / (K_x + m_B^2). Together with Cohen-Macaulay unmixedness of a pure codimension-m
  Cartier cut in the smooth ambient space X x Y (making J a P-primary ideal with radical P),
  equality at the single point p propagates to global scheme-theoretic equality J = P.
- Positive cycle degree along successive Cartier cuts: Given an m-tuple of effective ample
  Cartier divisors D_1, ..., D_m containing Gamma_f and an ample polarization H, Kleiman /
  Nakai-Moishezon positivity gives strictly positive ample degrees delta_k(U) = [U] . D_{k+1}
  ... D_m . H^n > 0 for every irreducible codimension-k component U. Following the unique
  distinguished component W_k through p yields deg_H(Gamma_f) <= deg_H(D_1 ... D_m), even in
  the presence of excess intersections away from p, with equality iff every successive Cartier
  cut equals 1 * [W_{k+1}] (ruling out all other components, excess components, and
  multiplicities > 1).
- Exact complete-intersection criterion (over all ample tuples): An ample m-tuple (D_1, ...,
  D_m) containing Gamma_f cuts out Gamma_f scheme-theoretically iff it satisfies BOTH the
  single-point vertical first-jet subset-rank test AND the single H-degree equality
  deg_H(D_1 ... D_m) = deg_H(Gamma_f).
- Concrete verifications: empty intersection for a point target (m = 0), diagonal of P^1
  (m = 1), H-degree obstruction for constant maps P^1 -> P^1, self-intersection obstruction
  for positive-genus curves (g >= 1), and explicit polynomial separation showing both
  multiplicity > 1 ((y - u)^2) and extra components ((y - u)(u - 1)) are caught by the two
  conditions.
-/

namespace OMA.S_mo_330759

open scoped TensorProduct Classical

/-! ## Part 1: Kunneth Cohomology, Lefschetz Supertrace, and Image-Only Nefness -/

/-- Graded finite-dimensional Q-vector space vanishing above degree `2 * d`. -/
structure GradedSpace (d : ℕ) where
  H : ℕ → Type
  addCommGroup : ∀ q : ℕ, AddCommGroup (H q)
  moduleQ : ∀ q : ℕ, Module ℚ (H q)
  finiteDim : ∀ q : ℕ, @FiniteDimensional ℚ (H q) _ (addCommGroup q) (moduleQ q)
  vanish : ∀ q : ℕ, 2 * d < q → Subsingleton (H q)

instance instAddCommGroupGraded {d : ℕ} (G : GradedSpace d) (q : ℕ) :
    AddCommGroup (G.H q) :=
  G.addCommGroup q

instance instModuleQGraded {d : ℕ} (G : GradedSpace d) (q : ℕ) :
    Module ℚ (G.H q) :=
  G.moduleQ q

instance instFiniteDimensionalGraded {d : ℕ} (G : GradedSpace d) (q : ℕ) :
    FiniteDimensional ℚ (G.H q) :=
  G.finiteDim q

/-- Graded finite-dimensional Q-cohomology of a smooth projective variety of dimension `d`,
equipped with a graded-commutative nondegenerate Poincare pairing of top degree `2 * d`. -/
structure PoincareSpace (d : ℕ) where
  toGraded : GradedSpace d
  pair : ∀ p q : ℕ, toGraded.H p →ₗ[ℚ] toGraded.H q →ₗ[ℚ] ℚ
  pair_eq_zero : ∀ p q : ℕ, p + q ≠ 2 * d → pair p q = 0
  pair_comm : ∀ p q : ℕ, ∀ (u : toGraded.H p) (v : toGraded.H q),
    pair q p v u = ((-1 : ℚ) ^ (p * q)) * pair p q u v
  pair_left_nondeg : ∀ p q : ℕ, p + q = 2 * d →
    ∀ u : toGraded.H p, (∀ v : toGraded.H q, pair p q u v = 0) → u = 0

/-- Cohomology group in degree `q` of a `PoincareSpace`. -/
abbrev PoincareSpace.H {d : ℕ} (X : PoincareSpace d) (q : ℕ) : Type :=
  X.toGraded.H q

/-- Morphism data between Poincare cohomology spaces: degree-preserving pullback `f^*` and
proper pushforward `f_*` of degree shift `2 * (m - n)` linked by the projection formula. -/
structure PoincareMorphism {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m) where
  pull : ∀ q : ℕ, Y.H q →ₗ[ℚ] X.H q
  push : ∀ p r : ℕ, X.H p →ₗ[ℚ] Y.H r
  push_eq_zero : ∀ p r : ℕ, p + 2 * m ≠ r + 2 * n → push p r = 0
  adj : ∀ p q r : ℕ, p + q = 2 * n → r + q = 2 * m →
    ∀ (γ : Y.H q) (α : X.H p),
      X.pair q p (pull q γ) α = Y.pair q r γ (push p r α)

/-- Kunneth cycle classes of total cohomological degree `deg` on `X x Y`. -/
abbrev KunnethCycle {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m) (deg : ℕ) : Type :=
  ∀ q : Fin (deg + 1), X.H (deg - q.1) ⊗[ℚ] Y.H q.1

/-- Poincare duality isomorphism `H^{2m - q}(Y) ~= Dual(H^q(Y))` sending `u` to `v |-> pair_Y q (2m - q) v u`. -/
noncomputable def pairRightEquiv {m : ℕ} (Y : PoincareSpace m) (q : Fin (2 * m + 1)) :
    Y.H (2 * m - q.1) ≃ₗ[ℚ] Module.Dual ℚ (Y.H q.1) :=
  let φ : Y.H (2 * m - q.1) →ₗ[ℚ] Module.Dual ℚ (Y.H q.1) := (Y.pair q.1 (2 * m - q.1)).flip
  let ψ : Y.H q.1 →ₗ[ℚ] Module.Dual ℚ (Y.H (2 * m - q.1)) := (Y.pair (2 * m - q.1) q.1).flip
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    apply Y.pair_left_nondeg (2 * m - q.1) q.1 (by omega) u
    intro v
    have h0 : Y.pair q.1 (2 * m - q.1) v u = 0 := LinearMap.congr_fun hu v
    rw [Y.pair_comm (2 * m - q.1) q.1 u v] at h0
    have hpow : ((-1 : ℚ) ^ ((2 * m - q.1) * q.1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp h0).resolve_left hpow
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    apply Y.pair_left_nondeg q.1 (2 * m - q.1) (by omega) v
    intro u
    have h0 : Y.pair (2 * m - q.1) q.1 u v = 0 := LinearMap.congr_fun hv u
    rw [Y.pair_comm q.1 (2 * m - q.1) v u] at h0
    have hpow : ((-1 : ℚ) ^ (q.1 * (2 * m - q.1))) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp h0).resolve_left hpow
  have h1 : Module.finrank ℚ (Y.H (2 * m - q.1)) ≤ Module.finrank ℚ (Y.H q.1) := by
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hφ_inj
  have h2 : Module.finrank ℚ (Y.H q.1) ≤ Module.finrank ℚ (Y.H (2 * m - q.1)) := by
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hdim : Module.finrank ℚ (Y.H (2 * m - q.1)) =
      Module.finrank ℚ (Module.Dual ℚ (Y.H q.1)) := by
    rw [Subspace.dual_finrank_eq]
    omega
  LinearEquiv.ofBijective φ
    ⟨hφ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hφ_inj⟩

/-- Kunneth class `[Delta_Y]` of the diagonal in `Y x Y`, built from Poincare dual bases:
its degree-`q` component is `sum_i e^i (x) b_i` where `pair_Y q (2m - q) b_j e^i = delta_{ij}`. -/
noncomputable def diagClass {m : ℕ} (Y : PoincareSpace m) : KunnethCycle Y Y (2 * m) :=
  fun q =>
    let b := Module.finBasis ℚ (Y.H q.1)
    ∑ i, ((pairRightEquiv Y q).symm (b.dualBasis i)) ⊗ₜ[ℚ] (b i)

/-- Kunneth class `[Gamma_f] = (f x id_Y)^* [Delta_Y]` of the graph of `f : X -> Y` in `X x Y`. -/
noncomputable def graphClass {n m : ℕ} {X : PoincareSpace n} {Y : PoincareSpace m}
    (f : PoincareMorphism X Y) : KunnethCycle X Y (2 * m) :=
  fun q => TensorProduct.map (f.pull (2 * m - q.1)) LinearMap.id (diagClass Y q)

/-- Proper pushforward `(f x id_Y)_*` mapping `m`-cycles (cohomological degree `2n`) on `X x Y`
to `m`-cycles (cohomological degree `2m`) on `Y x Y`. -/
noncomputable def pushforwardCycle {n m : ℕ} {X : PoincareSpace n} {Y : PoincareSpace m}
    (f : PoincareMorphism X Y) (Z : KunnethCycle X Y (2 * n)) : KunnethCycle Y Y (2 * m) :=
  fun t =>
    if ht : t.1 ≤ 2 * n then
      TensorProduct.map (f.push (2 * n - t.1) (2 * m - t.1)) LinearMap.id (Z ⟨t.1, by omega⟩)
    else 0

/-- Tensor product of two bilinear forms `(U1 (x) V1) -> (U2 (x) V2) -> Q`. -/
noncomputable def tensorPair {U₁ V₁ U₂ V₂ : Type}
    [AddCommGroup U₁] [Module ℚ U₁] [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup U₂] [Module ℚ U₂] [AddCommGroup V₂] [Module ℚ V₂]
    (B₁ : U₁ →ₗ[ℚ] U₂ →ₗ[ℚ] ℚ) (B₂ : V₁ →ₗ[ℚ] V₂ →ₗ[ℚ] ℚ) :
    (U₁ ⊗[ℚ] V₁) →ₗ[ℚ] (U₂ ⊗[ℚ] V₂) →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    { toFun := fun u₁ =>
        { toFun := fun v₁ =>
            TensorProduct.lift
              { toFun := fun u₂ =>
                  { toFun := fun v₂ => B₁ u₁ u₂ * B₂ v₁ v₂
                    map_add' := fun a b => by simp [mul_add]
                    map_smul' := fun c a => by simp [mul_left_comm] }
                map_add' := fun a b => by ext v₂; simp [add_mul]
                map_smul' := fun c a => by ext v₂; simp [mul_assoc] }
          map_add' := fun v₁ a => by
            apply TensorProduct.ext'
            intro u₂ v₂
            simp [mul_add]
          map_smul' := fun c v₁ => by
            apply TensorProduct.ext'
            intro u₂ v₂
            simp [mul_left_comm] }
      map_add' := fun u₁ a => by
        apply LinearMap.ext
        intro v₁
        apply TensorProduct.ext'
        intro u₂ v₂
        simp [add_mul]
      map_smul' := fun c u₁ => by
        apply LinearMap.ext
        intro v₁
        apply TensorProduct.ext'
        intro u₂ v₂
        simp [mul_assoc] }

/-- Kunneth intersection pairing on `X x Y` between a codimension-`m` class `A` (degree `2m`)
and an `m`-cycle class `Z` (degree `2n`), with exact Koszul sign `(-1)^(s * (2n - t))`. -/
noncomputable def kunnethPair {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m)
    (A : KunnethCycle X Y (2 * m)) (Z : KunnethCycle X Y (2 * n)) : ℚ :=
  ∑ s : Fin (2 * m + 1), ∑ t : Fin (2 * n + 1),
    ((-1 : ℚ) ^ (s.1 * (2 * n - t.1))) *
      tensorPair (X.pair (2 * m - s.1) (2 * n - t.1)) (Y.pair s.1 t.1) (A s) (Z t)

/-- Cohomological correspondence operator `Phi_W^{(q)} : H^q(Y) -> H^q(Y)` induced by the
`q`-th Kunneth component of `W` on `Y x Y`, with Koszul sign `(-1)^q` matching
`(p_2)_*(W cup p_1^*(-))`. -/
noncomputable def corrOp {m : ℕ} (Y : PoincareSpace m) (q : Fin (2 * m + 1)) :
    (Y.H (2 * m - q.1) ⊗[ℚ] Y.H q.1) →ₗ[ℚ] (Y.H q.1 →ₗ[ℚ] Y.H q.1) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v =>
            ((-1 : ℚ) ^ q.1) • ((Y.pair (2 * m - q.1) q.1 u).smulRight v)
          map_add' := fun v₁ v₂ => by ext w; simp [smul_add]
          map_smul' := fun c v => by
            ext w
            simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, RingHom.id_apply]
            module }
      map_add' := fun u₁ u₂ => by ext v w; simp [add_smul, smul_add]
      map_smul' := fun c u => by
        ext v w
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          LinearMap.smulRight_apply, map_smul, RingHom.id_apply, smul_eq_mul]
        module }

/-- Lefschetz supertrace `sum_q (-1)^q tr(Phi_W | H^q(Y))` of an `m`-cycle class `W` on `Y x Y`. -/
noncomputable def supertrace {m : ℕ} (Y : PoincareSpace m) (W : KunnethCycle Y Y (2 * m)) : ℚ :=
  ∑ q : Fin (2 * m + 1), ((-1 : ℚ) ^ q.1) * LinearMap.trace ℚ (Y.H q.1) (corrOp Y q (W q))

/-- Identity morphism on a Poincare cohomology space. -/
def idMorphism {m : ℕ} (Y : PoincareSpace m) : PoincareMorphism Y Y where
  pull _ := LinearMap.id
  push p r := if h : p = r then (h ▸ LinearMap.id : Y.H p →ₗ[ℚ] Y.H r) else 0
  push_eq_zero p r hne := dif_neg (by omega)
  adj p q r hp hr γ α := by
    have hpr : p = r := by omega
    subst hpr
    simp

/-- Constant morphism `X -> Y` between connected smooth projective varieties (given fundamental
classes `fundX`, `fundY` and point classes `ptX`, `ptY` with unit Poincare pairing). -/
def constantMorphism {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m)
    (fundX : X.H 0) (ptY : Y.H (2 * m)) : PoincareMorphism X Y where
  pull q :=
    match q with
    | 0 => (Y.pair 0 (2 * m)).flip ptY |>.smulRight fundX
    | _ + 1 => 0
  push p r :=
    if h : p = 2 * n ∧ r = 2 * m then
      h.1 ▸ h.2 ▸ ((X.pair 0 (2 * n) fundX).smulRight ptY)
    else 0
  push_eq_zero p r hne := by
    split_ifs with h
    · omega
    · rfl
  adj p q r hp hr γ α := by
    cases q with
    | zero =>
      have hp' : p = 2 * n := by omega
      have hr' : r = 2 * m := by omega
      subst hp'; subst hr'
      simp [mul_comm]
    | succ q' =>
      have hr' : r ≠ 2 * m := by omega
      simp [hr', map_zero, LinearMap.zero_apply]

/-- Fiber class `[pt_Y] (x) [Y]` on `Y x Y`, concentrated in Kunneth degree `q = 0`. -/
def fiberClass {m : ℕ} (Y : PoincareSpace m) (fundY : Y.H 0) (ptY : Y.H (2 * m)) :
    KunnethCycle Y Y (2 * m) :=
  fun q =>
    match q with
    | ⟨0, _⟩ => ptY ⊗ₜ[ℚ] fundY
    | ⟨_ + 1, _⟩ => 0

/-- Cohomology of a single point (`dim = 0`). -/
def pointSpace : PoincareSpace 0 where
  toGraded :=
    { H := fun q => match q with | 0 => ℚ | _ + 1 => PUnit
      addCommGroup := fun q => match q with | 0 => inferInstance | _ + 1 => inferInstance
      moduleQ := fun q => match q with | 0 => inferInstance | _ + 1 => inferInstance
      finiteDim := fun q => match q with | 0 => inferInstance | _ + 1 => inferInstance
      vanish := fun q hq => by
        cases q with
        | zero => omega
        | succ q' => infer_instance }
  pair p q := match p, q with | 0, 0 => LinearMap.mul ℚ ℚ | _, _ => 0
  pair_eq_zero p q h := by
    rcases p with _ | p <;> rcases q with _ | q
    · exact absurd rfl h
    · rfl
    · rfl
    · rfl
  pair_comm p q u v := by
    rcases p with _ | p <;> rcases q with _ | q
    · change v * u = ((-1 : ℚ) ^ (0 * 0)) * (u * v); ring
    · simp
    · simp
    · simp
  pair_left_nondeg p q h u hu := by
    rcases p with _ | p <;> rcases q with _ | q
    · simpa using hu 1
    · omega
    · omega
    · omega

/-- Standard symplectic pairing on `H^1(C) = (Q x Q)^g` of a smooth projective curve of genus `g`. -/
def symplecticPair (g : ℕ) : (Fin g → ℚ × ℚ) →ₗ[ℚ] (Fin g → ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun u :=
    { toFun := fun v => ∑ i : Fin g, ((u i).1 * (v i).2 - (u i).2 * (v i).1)
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext
    intro v
    change (∑ i : Fin g, (((u₁ i).1 + (u₂ i).1) * (v i).2 - ((u₁ i).2 + (u₂ i).2) * (v i).1)) =
      (∑ i : Fin g, ((u₁ i).1 * (v i).2 - (u₁ i).2 * (v i).1)) +
      (∑ i : Fin g, ((u₂ i).1 * (v i).2 - (u₂ i).2 * (v i).1))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    change (∑ i : Fin g, (c * (u i).1 * (v i).2 - c * (u i).2 * (v i).1)) =
      c * (∑ i : Fin g, ((u i).1 * (v i).2 - (u i).2 * (v i).1))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Cohomology `H^*(C; Q)` of a smooth projective curve `C` of genus `g`:
`H^0 = Q`, `H^1 = (Q x Q)^g` with symplectic pairing, `H^2 = Q`. -/
def curveSpace (g : ℕ) : PoincareSpace 1 where
  toGraded :=
    { H := fun q =>
        match q with
        | 0 => ℚ
        | 1 => Fin g → ℚ × ℚ
        | 2 => ℚ
        | _ + 3 => PUnit
      addCommGroup := fun q =>
        match q with
        | 0 => inferInstance
        | 1 => inferInstance
        | 2 => inferInstance
        | _ + 3 => inferInstance
      moduleQ := fun q =>
        match q with
        | 0 => inferInstance
        | 1 => inferInstance
        | 2 => inferInstance
        | _ + 3 => inferInstance
      finiteDim := fun q =>
        match q with
        | 0 => inferInstance
        | 1 => inferInstance
        | 2 => inferInstance
        | _ + 3 => inferInstance
      vanish := fun q hq => by
        rcases q with _ | _ | _ | q
        · omega
        · omega
        · omega
        · infer_instance }
  pair p q :=
    match p, q with
    | 0, 2 => LinearMap.mul ℚ ℚ
    | 2, 0 => LinearMap.mul ℚ ℚ
    | 1, 1 => symplecticPair g
    | _, _ => 0
  pair_eq_zero p q h :=
    match p, q, h with
    | 0, 2, h => absurd rfl h
    | 2, 0, h => absurd rfl h
    | 1, 1, h => absurd rfl h
    | 0, 0, _ => rfl
    | 0, 1, _ => rfl
    | 0, _ + 3, _ => rfl
    | 1, 0, _ => rfl
    | 1, 2, _ => rfl
    | 1, _ + 3, _ => rfl
    | 2, 1, _ => rfl
    | 2, 2, _ => rfl
    | 2, _ + 3, _ => rfl
    | _ + 3, _, _ => rfl
  pair_comm p q u v := by
    rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q
    · simp
    · simp
    · change v * u = ((-1 : ℚ) ^ (0 * 2)) * (u * v); ring
    · simp
    · simp
    · change (∑ i : Fin g, ((v i).1 * (u i).2 - (v i).2 * (u i).1)) =
        ((-1 : ℚ) ^ (1 * 1)) * (∑ i : Fin g, ((u i).1 * (v i).2 - (u i).2 * (v i).1))
      rw [mul_one, pow_one, neg_one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp
    · simp
    · change v * u = ((-1 : ℚ) ^ (2 * 0)) * (u * v); ring
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  pair_left_nondeg p q h u hu := by
    rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q
    · omega
    · omega
    · simpa using hu 1
    · omega
    · omega
    · funext i
      let e1 : Fin g → ℚ × ℚ := Pi.single i ((0 : ℚ), (1 : ℚ))
      let e2 : Fin g → ℚ × ℚ := Pi.single i ((1 : ℚ), (0 : ℚ))
      have h1 : (∑ j : Fin g, ((u j).1 * (e1 j).2 - (u j).2 * (e1 j).1)) = 0 := hu e1
      have h2 : (∑ j : Fin g, ((u j).1 * (e2 j).2 - (u j).2 * (e2 j).1)) = 0 := hu e2
      have h1' : (u i).1 = 0 := by
        have hs : (∑ j : Fin g, ((u j).1 * (e1 j).2 - (u j).2 * (e1 j).1)) = (u i).1 := by
          rw [Finset.sum_eq_single i]
          · simp [e1]
          · intro j _ hji
            simp [e1, Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        linarith
      have h2' : (u i).2 = 0 := by
        have hs : (∑ j : Fin g, ((u j).1 * (e2 j).2 - (u j).2 * (e2 j).1)) = -(u i).2 := by
          rw [Finset.sum_eq_single i]
          · simp [e2]
          · intro j _ hji
            simp [e2, Pi.single_eq_of_ne hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        linarith
      exact Prod.ext h1' h2'
    · omega
    · omega
    · simpa using hu 1
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

/-- Bidegree `(a, b)` curve class `a ([pt] (x) [P^1]) + b ([P^1] (x) [pt])` on `P^1 x P^1`. -/
def p1CurveClass (a b : ℚ) : KunnethCycle (curveSpace 0) (curveSpace 0) 2 :=
  fun q =>
    match q with
    | ⟨0, _⟩ => a ⊗ₜ[ℚ] (1 : ℚ)
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => (1 : ℚ) ⊗ₜ[ℚ] b

/-! ## Part 2: Vertical First Jets, Linear Rado, Nakayama Primary Test, and Cartier Cuts -/

/-- The ideal `K + m_B^2` cutting out the vertical Zariski cotangent space at a closed point. -/
def verticalQuotIdeal (B : Type*) [CommRing B] [IsLocalRing B] (K : Ideal B) : Ideal B :=
  K ⊔ IsLocalRing.maximalIdeal B ^ 2

/-- The vertical Zariski cotangent space `m_B / (K + m_B^2) ~= T^*_{f(x)} Y` of the vertical
fiber `{x} x Y` at a closed point `p = (x, f(x))` of `X x Y`. -/
abbrev VerticalCotangent (B : Type*) [CommRing B] [IsLocalRing B] (K : Ideal B) : Type _ :=
  Ideal.map (Ideal.Quotient.mk (verticalQuotIdeal B K)) (IsLocalRing.maximalIdeal B)

/-- Ring homomorphism giving the residue-field action of `B / m_B` on `m_B / (K + m_B^2)`. -/
def verticalCotangentAction (B : Type*) [CommRing B] [IsLocalRing B] (K : Ideal B) :
    IsLocalRing.ResidueField B →+* Module.End ℤ (VerticalCotangent B K) :=
  Ideal.Quotient.lift (IsLocalRing.maximalIdeal B)
    { toFun := fun r =>
        { toFun := fun x =>
            ⟨Ideal.Quotient.mk (verticalQuotIdeal B K) r * x.1, Ideal.mul_mem_left _ _ x.2⟩
          map_add' := fun x y => Subtype.ext (mul_add _ x.1 y.1)
          map_smul' := fun n x => Subtype.ext (by simp; ring) }
      map_one' := by ext x; simp
      map_mul' := fun r s => by ext x; simp [mul_assoc]
      map_zero' := by ext x; simp
      map_add' := fun r s => by ext x; simp [add_mul] }
    (by
      intro r hr
      ext x
      obtain ⟨y, hy, hyx⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp x.2
      change Ideal.Quotient.mk (verticalQuotIdeal B K) r * x.1 = 0
      rw [← hyx, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (by rw [sq]; exact Ideal.mul_mem_mul hr hy))

/-- Vector space structure on the vertical Zariski cotangent space `VerticalCotangent B K`
over the residue field `IsLocalRing.ResidueField B`. -/
noncomputable instance instModuleResidueFieldVerticalCotangent (B : Type*) [CommRing B]
    [IsLocalRing B] (K : Ideal B) : Module (IsLocalRing.ResidueField B) (VerticalCotangent B K) :=
  Module.compHom (VerticalCotangent B K) (verticalCotangentAction B K)

/-- Vertical first jet `d^vert_p(g) in T^*_{f(x)} Y` of a local equation `g in m_B`. -/
def verticalJet (B : Type*) [CommRing B] [IsLocalRing B] (K : Ideal B)
    (g : B) (hg : g ∈ IsLocalRing.maximalIdeal B) : VerticalCotangent B K :=
  ⟨Ideal.Quotient.mk (verticalQuotIdeal B K) g, Ideal.mem_map_of_mem _ hg⟩

/-- Successive Cartier intersection cycle data for an `m`-tuple of effective ample Cartier
divisors `D_1, ..., D_m` containing `Gamma_f`, with one ample polarization `H`:
- `Irr k` indexes irreducible subvarieties of codimension `k` in `X x Y`,
- `distComp k` is the distinguished irreducible component passing through `p in Gamma_f`
  (`distComp 0 = X x Y`, `distComp (Fin.last m) = Gamma_f`),
- `ampleDeg k U` is the strictly positive ample intersection number
  `[U] . D_{k+1} ... D_m . H^n` (`> 0` by Kleiman / Nakai-Moishezon),
- `cutCycle k` is the effective Cartier intersection cycle `[D_{k+1} . W_k]` at step `k`,
  containing `distComp k.succ` with multiplicity `>= 1` and preserving ample degree. -/
structure AmpleCutData (m : ℕ) where
  Irr : Fin (m + 1) → Type
  distComp : ∀ k : Fin (m + 1), Irr k
  ampleDeg : ∀ k : Fin (m + 1), Irr k → ℕ
  ampleDeg_pos : ∀ k : Fin (m + 1), ∀ U : Irr k, 0 < ampleDeg k U
  cutCycle : ∀ k : Fin m, Irr k.succ →₀ ℕ
  distComp_mem : ∀ k : Fin m, 1 ≤ cutCycle k (distComp k.succ)
  cut_deg_eq : ∀ k : Fin m,
    ampleDeg k.castSucc (distComp k.castSucc) =
      (cutCycle k).sum (fun U c => c * ampleDeg k.succ U)

/-- Graph ideal `(y_j - f_j(u))` of a polynomial morphism `f : A^n -> A^m` in `k[u, y]`. -/
noncomputable def polyGraphIdeal {k : Type*} [CommRing k] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) : Ideal (MvPolynomial (Fin n ⊕ Fin m) k) :=
  Ideal.span (Set.range fun j : Fin m =>
    MvPolynomial.X (Sum.inr j) - MvPolynomial.rename Sum.inl (f j))

/-- Vertical fiber ideal `(u_i)` of `{0} x A^m` in `k[u, y]`. -/
noncomputable def polyFiberIdeal (k : Type*) [CommRing k] (n m : ℕ) :
    Ideal (MvPolynomial (Fin n ⊕ Fin m) k) :=
  Ideal.span (Set.range fun i : Fin n => MvPolynomial.X (Sum.inl i))

/-- Maximal ideal `(u_i, y_j)` of the closed point `(0, 0)` in `k[u, y]`. -/
noncomputable def polyOriginIdeal (k : Type*) [CommRing k] (n m : ℕ) :
    Ideal (MvPolynomial (Fin n ⊕ Fin m) k) :=
  Ideal.span (Set.range fun a : Fin n ⊕ Fin m => MvPolynomial.X a)

instance instIsMaximalPolyOriginIdeal (k : Type*) [Field k] (n m : ℕ) :
    (polyOriginIdeal k n m).IsMaximal := by
  have heq : polyOriginIdeal k n m =
      RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := Fin n ⊕ Fin m)) := by
    apply le_antisymm
    · rw [polyOriginIdeal, Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      simp [RingHom.mem_ker]
    · intro p hp
      rw [RingHom.mem_ker] at hp
      rw [MvPolynomial.as_sum p]
      refine Ideal.sum_mem _ fun d hd => ?_
      have hd0 : d ≠ 0 := by
        intro h0
        subst h0
        exact MvPolynomial.mem_support_iff.mp hd (by simpa [MvPolynomial.constantCoeff_eq] using hp)
      obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hd0
      have ha1 : 1 ≤ d a := Nat.pos_of_ne_zero ha
      have hdecomp : Finsupp.single a 1 + (d - Finsupp.single a 1) = d := by
        ext b
        by_cases hba : b = a
        · subst hba
          simp [Nat.add_sub_of_le ha1]
        · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hba,
            zero_add, Nat.sub_zero]
      have hmon : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
          MvPolynomial.X a * MvPolynomial.monomial (d - Finsupp.single a 1) (MvPolynomial.coeff d p) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hdecomp]
      rw [hmon]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩)
  rw [heq]
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨MvPolynomial.C c, by simp⟩

instance instIsPrimePolyOriginIdeal (k : Type*) [Field k] (n m : ℕ) :
    (polyOriginIdeal k n m).IsPrime :=
  (instIsMaximalPolyOriginIdeal k n m).isPrime

/-- Main theorem resolving MathOverflow 330759:
1. Kunneth trace identity, Lefschetz supertrace, and Euler-characteristic self-intersection.
2. Positive-degree fiber multisection lifts via closed points and Zariski's lemma.
3. Image-only nefness criterion for `Gamma_f` under every proper pushforward law.
4. Concrete nefness and curve/constant/point test cases.
5. Linear Rado's theorem by deletion for subspace transversals and vertical jet subset ranks.
6. Transverse vertical-jet Nakayama test, primary ideal globalization, and polynomial graph
   transversality.
7. Positive cycle degree along successive Cartier cuts (handling excess intersections).
8. Complete-intersection-of-ample-divisors equivalence (for single and all ample tuples) and
   concrete test cases (point target empty intersection, diagonal of `P^1`, constant map and
   positive-genus curve obstructions, and separation of multiplicity > 1 vs extra components). -/
theorem main :
    -- (1) Kunneth trace formula, projection formula, and diagonal Euler characteristic
    (∀ {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m) (f : PoincareMorphism X Y)
        (Z : KunnethCycle X Y (2 * n)) (W : KunnethCycle Y Y (2 * m)),
      kunnethPair X Y (graphClass f) Z = kunnethPair Y Y (diagClass Y) (pushforwardCycle f Z) ∧
      kunnethPair Y Y (diagClass Y) W = supertrace Y W ∧
      kunnethPair Y Y (diagClass Y) (diagClass Y) =
        ∑ q : Fin (2 * m + 1), ((-1 : ℚ) ^ q.1) * (Module.finrank ℚ (Y.H q.1) : ℚ)) ∧
    -- (2) Positive-degree fiber multisection lift via closed points and Zariski's lemma
    (∀ (K A : Type) [Field K] [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A],
      ∃ 𝔪 : Ideal A, 𝔪.IsMaximal ∧
        Module.Finite K (A ⧸ 𝔪) ∧ 0 < Module.finrank K (A ⧸ 𝔪)) ∧
    -- (3) Image-only nefness criterion for every proper pushforward and positive-degree lift law
    (∀ {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m) (f : PoincareMorphism X Y)
        (EffX : Set (KunnethCycle X Y (2 * n))) (EffImg : Set (KunnethCycle Y Y (2 * m))),
      (∀ Z ∈ EffX, pushforwardCycle f Z ∈ EffImg) →
      (∀ W ∈ EffImg, ∃ d : ℕ, 0 < d ∧ ∃ Z ∈ EffX, pushforwardCycle f Z = (d : ℚ) • W) →
      ((∀ Z ∈ EffX, 0 ≤ kunnethPair X Y (graphClass f) Z) ↔
        (∀ W ∈ EffImg, 0 ≤ supertrace Y W)) ∧
      ((∀ Z ∈ EffX, 0 ≤ kunnethPair X Y (graphClass f) Z) ↔
        (∀ W ∈ EffImg, 0 ≤ kunnethPair Y Y (diagClass Y) W))) ∧
    -- (3b) Image-only invariance between any two morphisms with the same image cone
    (∀ {n₁ n₂ m : ℕ} (X₁ : PoincareSpace n₁) (X₂ : PoincareSpace n₂) (Y : PoincareSpace m)
        (f₁ : PoincareMorphism X₁ Y) (f₂ : PoincareMorphism X₂ Y)
        (Eff₁ : Set (KunnethCycle X₁ Y (2 * n₁))) (Eff₂ : Set (KunnethCycle X₂ Y (2 * n₂)))
        (EffImg : Set (KunnethCycle Y Y (2 * m))),
      (∀ Z ∈ Eff₁, pushforwardCycle f₁ Z ∈ EffImg) →
      (∀ W ∈ EffImg, ∃ d : ℕ, 0 < d ∧ ∃ Z ∈ Eff₁, pushforwardCycle f₁ Z = (d : ℚ) • W) →
      (∀ Z ∈ Eff₂, pushforwardCycle f₂ Z ∈ EffImg) →
      (∀ W ∈ EffImg, ∃ d : ℕ, 0 < d ∧ ∃ Z ∈ Eff₂, pushforwardCycle f₂ Z = (d : ℚ) • W) →
      ((∀ Z ∈ Eff₁, 0 ≤ kunnethPair X₁ Y (graphClass f₁) Z) ↔
        (∀ Z ∈ Eff₂, 0 ≤ kunnethPair X₂ Y (graphClass f₂) Z))) ∧
    -- (4) Concrete nefness test cases: point target, constant maps, and curves of genus g
    (kunnethPair pointSpace pointSpace (diagClass pointSpace) (diagClass pointSpace) = 1 ∧
      (∀ c : ℚ, 0 ≤ c → 0 ≤ supertrace pointSpace (c • diagClass pointSpace)) ∧
      (∀ {n m : ℕ} (X : PoincareSpace n) (Y : PoincareSpace m)
          (fundX : X.H 0) (fundY : Y.H 0) (ptY : Y.H (2 * m)),
        Y.pair 0 (2 * m) fundY ptY = 1 →
        (∀ v : Y.H 0, v = (Y.pair 0 (2 * m) v ptY) • fundY) →
        supertrace Y (fiberClass Y fundY ptY) = 1 ∧
        (∀ c : ℚ, 0 ≤ c → 0 ≤ supertrace Y (c • fiberClass Y fundY ptY)) ∧
        (∀ Z : KunnethCycle X Y (2 * n),
          ∃ c : ℚ, pushforwardCycle (constantMorphism X Y fundX ptY) Z =
            c • fiberClass Y fundY ptY)) ∧
      (∀ g : ℕ,
        kunnethPair (curveSpace g) (curveSpace g)
          (diagClass (curveSpace g)) (diagClass (curveSpace g)) = 2 - 2 * (g : ℚ) ∧
        (0 ≤ kunnethPair (curveSpace g) (curveSpace g)
          (diagClass (curveSpace g)) (diagClass (curveSpace g)) ↔ g ≤ 1) ∧
        (0 < kunnethPair (curveSpace g) (curveSpace g)
          (diagClass (curveSpace g)) (diagClass (curveSpace g)) ↔ g = 0)) ∧
      (∀ a b : ℚ,
        supertrace (curveSpace 0) (p1CurveClass a b) = a + b ∧
        (0 ≤ a → 0 ≤ b → 0 ≤ supertrace (curveSpace 0) (p1CurveClass a b)) ∧
        (0 ≤ a → 0 ≤ b → 0 < a + b → 0 < supertrace (curveSpace 0) (p1CurveClass a b)))) ∧
    -- (5) Linear Rado's theorem by deletion
    (∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
        (m : ℕ) (W : Fin m → Submodule k V),
      (∃ v : Fin m → V, (∀ i : Fin m, v i ∈ W i) ∧ LinearIndependent k v) ↔
        (∀ S : Finset (Fin m), S.card ≤ Module.finrank k ↥(S.sup W))) ∧
    -- (6) Local transverse vertical-jet Nakayama test, primary ideal globalization, and
    --     smooth polynomial graph transversality
    ((∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
        (I K J : Ideal B),
        I ≤ IsLocalRing.maximalIdeal B →
        K ≤ IsLocalRing.maximalIdeal B →
        I ⊔ K = IsLocalRing.maximalIdeal B →
        I ⊓ K = I * K →
        J ≤ I →
        (J = I ↔ J ⊔ K ⊔ IsLocalRing.maximalIdeal B ^ 2 = IsLocalRing.maximalIdeal B)) ∧
      (∀ (R : Type) [CommRing R] (P M J : Ideal R) [P.IsPrime] [M.IsPrime],
        P ≤ M → J ≤ P → J.IsPrimary → J.radical = P →
        (J = P ↔ J.map (algebraMap R (Localization.AtPrime M)) =
          P.map (algebraMap R (Localization.AtPrime M)))) ∧
      (∀ (k : Type) [Field k] (n m : ℕ) (f : Fin m → MvPolynomial (Fin n) k),
        (∀ j : Fin m, MvPolynomial.constantCoeff (f j) = 0) →
        (polyGraphIdeal f).IsPrime ∧
        (polyOriginIdeal k n m).IsMaximal ∧
        polyGraphIdeal f ≤ polyOriginIdeal k n m ∧
        polyFiberIdeal k n m ≤ polyOriginIdeal k n m ∧
        polyGraphIdeal f ⊔ polyFiberIdeal k n m = polyOriginIdeal k n m ∧
        polyGraphIdeal f ⊓ polyFiberIdeal k n m = polyGraphIdeal f * polyFiberIdeal k n m ∧
        (let B := Localization.AtPrime (polyOriginIdeal k n m)
         let φ := algebraMap (MvPolynomial (Fin n ⊕ Fin m) k) B
         (polyGraphIdeal f).map φ ⊔ (polyFiberIdeal k n m).map φ = IsLocalRing.maximalIdeal B ∧
         (polyGraphIdeal f).map φ ⊓ (polyFiberIdeal k n m).map φ =
           (polyGraphIdeal f).map φ * (polyFiberIdeal k n m).map φ))) ∧
    -- (7) Positive cycle degree along successive Cartier cuts (handling excess intersections)
    (∀ (m : ℕ) (C : AmpleCutData m),
      C.ampleDeg (Fin.last m) (C.distComp (Fin.last m)) ≤ C.ampleDeg 0 (C.distComp 0) ∧
      (C.ampleDeg 0 (C.distComp 0) = C.ampleDeg (Fin.last m) (C.distComp (Fin.last m)) ↔
        ∀ k : Fin m, C.cutCycle k = Finsupp.single (C.distComp k.succ) 1)) ∧
    -- (8) Scheme-theoretic complete-intersection-of-ample-divisors criterion and test cases
    ((∀ (R : Type) [CommRing R] [IsNoetherianRing R]
        (P M K : Ideal R) [P.IsPrime] [M.IsMaximal] (m : ℕ)
        (hPM : P ≤ M) (_hKM : K ≤ M),
        let B := Localization.AtPrime M
        let φ := algebraMap R B
        P.map φ ⊔ K.map φ = IsLocalRing.maximalIdeal B →
        P.map φ ⊓ K.map φ = P.map φ * K.map φ →
        FiniteDimensional (IsLocalRing.ResidueField B) (VerticalCotangent B (K.map φ)) →
        Module.finrank (IsLocalRing.ResidueField B) (VerticalCotangent B (K.map φ)) = m →
        ∀ (g : Fin m → R) (hg : ∀ i : Fin m, g i ∈ P) (C : AmpleCutData m),
          ((∀ k : Fin m, C.cutCycle k = Finsupp.single (C.distComp k.succ) 1) →
            (Ideal.span (Set.range g)).IsPrimary ∧ (Ideal.span (Set.range g)).radical = P) →
          ((Ideal.span (Set.range g) = P ∧
              ∀ k : Fin m, C.cutCycle k = Finsupp.single (C.distComp k.succ) 1) ↔
            ((∀ S : Finset (Fin m),
                S.card ≤ Module.finrank (IsLocalRing.ResidueField B)
                  (Submodule.span (IsLocalRing.ResidueField B)
                    ((fun i : Fin m => verticalJet B (K.map φ) (φ (g i))
                      (IsLocalization.AtPrime.map_eq_maximalIdeal M B ▸
                        Ideal.mem_map_of_mem φ (hPM (hg i)))) '' (S : Set (Fin m))))) ∧
              C.ampleDeg 0 (C.distComp 0) = C.ampleDeg (Fin.last m) (C.distComp (Fin.last m))))) ∧
      -- (8b) Concrete Part 2 test cases: empty intersection (m = 0), diagonal of P^1,
      --      constant map H-degree obstruction, positive-genus curve obstruction, and
      --      multiplicity vs extra-component separation
      (∀ (k : Type) [Field k] (n : ℕ),
        polyGraphIdeal (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) k) = ⊥ ∧
        Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n ⊕ Fin 0) k)) =
          polyGraphIdeal (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) k)) ∧
      (∀ (k : Type) [Field k],
        let R := MvPolynomial (Fin 1 ⊕ Fin 1) k
        let P := polyGraphIdeal (fun _ : Fin 1 => MvPolynomial.X (0 : Fin 1) : Fin 1 → MvPolynomial (Fin 1) k)
        let K := polyFiberIdeal k 1 1
        let M := polyOriginIdeal k 1 1
        let B := Localization.AtPrime M
        let φ := algebraMap R B
        let gDiag : R := MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inl 0)
        let gFat : R := gDiag ^ 2
        let gExtra : R := gDiag * (MvPolynomial.X (Sum.inl 0) - 1)
        Ideal.span ({gDiag} : Set R) = P ∧
        gFat ∈ P ∧ Ideal.span ({gFat} : Set R) ≠ P ∧
        verticalJet B (K.map φ) (φ gFat)
          (by
            rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M B]
            exact Ideal.mem_map_of_mem φ
              (Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨Sum.inr 0, rfl⟩)
                (Ideal.subset_span ⟨Sum.inl 0, rfl⟩)))) = 0 ∧
        gExtra ∈ P ∧ Ideal.span ({gExtra} : Set R) ≠ P ∧
        (Ideal.span ({gExtra} : Set R)).map φ = P.map φ) ∧
      (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (1 : ℚ) < (a : ℚ) + (b : ℚ)) ∧
      (∀ g : ℕ, 1 ≤ g → ∀ D_sq : ℚ, 0 < D_sq →
        D_sq ≠ kunnethPair (curveSpace g) (curveSpace g)
          (diagClass (curveSpace g)) (diagClass (curveSpace g)))) := by
  sorry

end OMA.S_mo_330759
