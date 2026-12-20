import OMAStatements.S_mo_144456
import Mathlib
namespace OMA.P_mo_144456
open MeasureTheory Set Filter Complex OMA.S_mo_144456
open scoped ENNReal NNReal Topology InnerProductSpace
open ContinuousLinearMap (adjoint star_eq_adjoint adjoint_inner_right adjoint_inner_left mul_apply mul_def comp_assoc adjoint_comp adjoint_adjoint opNorm_comp_le le_opNorm opNorm_le_bound)
open MeasureTheory.Measure (restrict_apply' map_apply comap_apply prod_prod prod_apply real_def restrict_restrict map_map restrict_univ restrict_le_self)
open ENNReal (ofReal_pos ofReal_lt_top ofReal_ne_top toReal_ofReal toReal_mul mul_ne_top ofNat_ne_top mul_lt_top tsum_eq_zero)
open Submodule (mem_orthogonal orthogonal_eq_bot_iff span_le subtypeL subset_span)
open VonNeumannAlgebra (mem_commutant_iff)
open MeasurableEmbedding (subtype_coe)
private abbrev MSt {α:Type*} [MeasurableSpace α]:=@MeasurableSet α _
private abbrev MEm {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:=@MeasurableEmbedding α β _ _
private abbrev Mbl {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:=@Measurable α β _ _
private abbrev MPr {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]:=@MeasurePreserving α β _ _
private abbrev VNA (H:Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]:=VonNeumannAlgebra H
private lemma mSC {α:Type*} [MeasurableSpace α] {p:α -> Prop}:Measurable (Subtype.val:Subtype p -> α):=measurable_subtype_coe
private lemma mCs {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] {a:β}:Measurable (fun _:α=>a):=measurable_const
private lemma sEA {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A:H →L[ℂ] H):star A=adjoint A:=star_eq_adjoint A
private lemma aIR {H1 H2:Type*} [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1] [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2] (A:H1 →L[ℂ] H2) (x:H1) (y:H2):@inner ℂ H1 _ x (adjoint A y)=@inner ℂ H2 _ (A x) y:=adjoint_inner_right A x y
private lemma aIL {H1 H2:Type*} [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1] [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2] (A:H1 →L[ℂ] H2) (x:H1) (y:H2):@inner ℂ H1 _ (adjoint A y) x=@inner ℂ H2 _ y (A x):=adjoint_inner_left A x y
private lemma iOM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a ∈ s) (f:α -> β):s.indicator f a=f a:=indicator_of_mem h f
private lemma iNM {α β:Type*} [Zero β] {s:Set α} {a:α} (h:a ∉ s) (f:α -> β):s.indicator f a=0:=indicator_of_notMem h f
private lemma mPI {α β:Type*} {f:α -> β} {s:Set β} {a:α}:a ∈ f ⁻¹' s ↔ f a ∈ s:=mem_preimage
private lemma cCA {R E F G:Type*} [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E] [AddCommMonoid F] [Module R F] [TopologicalSpace F] [AddCommMonoid G] [Module R G] [TopologicalSpace G] (g:F →L[R] G) (f:E →L[R] F) (x:E):(g.comp f) x=g (f x):=ContinuousLinearMap.comp_apply g f x
private lemma mSU {α:Type*} [MeasurableSpace α]:MeasurableSet (Set.univ:Set α):=MeasurableSet.univ
section GeneralVN
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma z1 {S:Set (H →L[ℂ] H)} {T:H →L[ℂ] H} (hT:T ∈ S):T ∈ generateVN S := by
 change T ∈ StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S:Set (H →L[ℂ] H));rw [<- SetLike.mem_coe,StarSubalgebra.coe_centralizer_centralizer];exact Set.subset_centralizer_centralizer (Set.mem_union_left _ hT)
private lemma v3 {S:Set (H →L[ℂ] H)} {Z:H →L[ℂ] H}:Z ∈ (generateVN S).commutant ↔ ∀ T ∈ S,T*Z=Z*T /\ star T*Z=Z*star T := by
 rw [mem_commutant_iff];change (∀ g ∈ (StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S:Set (H →L[ℂ] H)):Set (H →L[ℂ] H)),g*Z=Z*g) ↔ _;rw [StarSubalgebra.coe_centralizer_centralizer]
 have h1:(∀ g ∈ (S ∪ star S).centralizer.centralizer,g*Z=Z*g) ↔
   Z ∈ (S ∪ star S).centralizer.centralizer.centralizer:=Iff.rfl
 rw [h1,Set.centralizer_centralizer_centralizer];exact StarSubalgebra.mem_centralizer_iff (R:=ℂ) (s:=S)
private lemma z11 {N:VNA H} {f:ℕ -> H →L[ℂ] H} {T:H →L[ℂ] H} (hf:∀ n,f n ∈ N) (htend:∀ u v:H,Tendsto (fun n=>⟪u,f n v⟫_ℂ) atTop (𝓝 ⟪u,T v⟫_ℂ)):T ∈ N := by
 rw [<- SetLike.mem_coe,<- N.centralizer_centralizer];intro Z hZ
 have hZ':Z ∈ N.commutant := by
  rw [<- SetLike.mem_coe,VonNeumannAlgebra.coe_commutant];exact hZ
 ext v
 apply ext_inner_left ℂ
 intro u
 have hL:Tendsto (fun n=>⟪u,(Z*f n) v⟫_ℂ) atTop (𝓝 ⟪u,(Z*T) v⟫_ℂ) := by
  have h8:(fun n=>⟪u,(Z*f n) v⟫_ℂ)=(fun n=>⟪(star Z) u,f n v⟫_ℂ) := by
   funext n
   change ⟪u,Z (f n v)⟫_ℂ=⟪(star Z) u,f n v⟫_ℂ;rw [sEA,aIL]
  have h7:⟪u,(Z*T) v⟫_ℂ=⟪(star Z) u,T v⟫_ℂ := by
   change ⟪u,Z (T v)⟫_ℂ=⟪(star Z) u,T v⟫_ℂ;rw [sEA,aIL]
  rw [h8,h7];exact htend (star Z u) v
 have hR:Tendsto (fun n=>⟪u,(f n*Z) v⟫_ℂ) atTop (𝓝 ⟪u,(T*Z) v⟫_ℂ) := by exact htend u (Z v)
 have h6:∀ n,⟪u,(Z*f n) v⟫_ℂ=⟪u,(f n*Z) v⟫_ℂ:=fun n=>by
  have h:=(mem_commutant_iff.mp hZ' (f n) (hf n)).symm
  exact congrArg (fun A:H →L[ℂ] H=>⟪u,A v⟫_ℂ) h
 have hL':Tendsto (fun n=>⟪u,(Z*f n) v⟫_ℂ) atTop (𝓝 ⟪u,(T*Z) v⟫_ℂ) := by simpa only [h6] using hR
 exact tendsto_nhds_unique hL hL'
private lemma q52 {N:VNA H} {f:ℕ -> H →L[ℂ] H}
  {T:H →L[ℂ] H} (hf:∀ n,f n ∈ N)
  (htend:∀ v:H,Tendsto (fun n=>f n v) atTop (𝓝 (T v))) :
  T ∈ N :=
 z11 hf fun _ v =>
  (continuous_const.inner continuous_id).continuousAt.tendsto.comp (htend v)
private lemma q21 {N:VNA H} (K:Submodule ℂ H) [K.HasOrthogonalProjection] (hinv:∀ Z ∈ N.commutant,∀ v ∈ K,Z v ∈ K):K.starProjection ∈ N := by
 rw [<- SetLike.mem_coe,<- N.centralizer_centralizer];intro Z hZ
 have hZ':Z ∈ N.commutant := by rw [<- SetLike.mem_coe,VonNeumannAlgebra.coe_commutant];exact hZ
 have hZs':star Z ∈ N.commutant:=star_mem hZ';have hK:∀ v ∈ K,Z v ∈ K:=hinv Z hZ'
 have h6:∀ w ∈ Kᗮ,Z w ∈ Kᗮ:=fun w hw=>by
  rw [mem_orthogonal];intro v hv
  calc
    ⟪v,Z w⟫_ℂ=⟪(star Z) v,w⟫_ℂ := by rw [sEA,aIL]
    _=0:=(mem_orthogonal _ _).mp hw _ (hinv (star Z) hZs' v hv)
 ext u;change Z (K.starProjection u)=K.starProjection (Z u)
 have hu:u=K.starProjection u+(u - K.starProjection u) := by abel
 conv_rhs=>rw [hu,map_add,map_add]
 have h1:K.starProjection (Z (K.starProjection u))=Z (K.starProjection u) :=
  Submodule.starProjection_eq_self_iff.mpr (hK _ (K.starProjection_apply_mem u))
 have h2:K.starProjection (Z (u - K.starProjection u))=0 := by rw [Submodule.starProjection_apply,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (h6 _ (K.sub_starProjection_mem_orthogonal u)),ZeroMemClass.coe_zero]
 rw [h1,h2,add_zero]
private noncomputable def k7 (T:H →L[ℂ] H):H →L[ℂ] H:=(LinearMap.range T.toLinearMap).topologicalClosure.starProjection
private noncomputable def w1 (T:H →L[ℂ] H):H →L[ℂ] H:=k7 (star T)
omit [CompleteSpace H] in
private lemma q53 {U V:Submodule ℂ H} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h:U=V):U.starProjection=V.starProjection := by
 subst h;rfl
private lemma v9 (T:H →L[ℂ] H):IsStarProjection (k7 T):=isStarProjection_starProjection
private lemma q25 (T:H →L[ℂ] H):IsStarProjection (w1 T):=v9 (star T)
private lemma q89 {N:VNA H} {T:H →L[ℂ] H} (hT:T ∈ N):k7 T ∈ N := by
 refine q21 _ fun Z hZ v hv=>?_
 have h7:(LinearMap.range T.toLinearMap:Set H) ⊆
   Z ⁻¹' (LinearMap.range T.toLinearMap).topologicalClosure := by
  rintro _ ⟨u,rfl⟩;change Z (T u) ∈ (LinearMap.range T.toLinearMap).topologicalClosure;have h6:T*Z=Z*T:=mem_commutant_iff.mp hZ T hT
  have h8:Z (T u)=T (Z u):=congrArg (fun A:H →L[ℂ] H=>A u) h6.symm
  rw [h8];exact Submodule.le_topologicalClosure _ ⟨Z u,rfl⟩
 have h9:=closure_minimal h7
  ((LinearMap.range T.toLinearMap).isClosed_topologicalClosure.preimage Z.continuous)
 exact h9 hv
private lemma q98 {N:VNA H} {T:H →L[ℂ] H} (hT:T ∈ N) :
  w1 T ∈ N :=
 q89 (star_mem hT)
private lemma q62 (T:H →L[ℂ] H):k7 T*T=T := by
 ext u;change (LinearMap.range T.toLinearMap).topologicalClosure.starProjection (T u)=T u;exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨u,rfl⟩)
private lemma z19 (T:H →L[ℂ] H):T*w1 T=T := by
 have h:=congrArg star (q62 (star T));simp only [star_mul,star_star] at h
 have h6:star (k7 (star T))=k7 (star T) :=
  (v9 (star T)).isSelfAdjoint.star_eq
 rw [h6] at h;exact h
private lemma q84 {T:H →L[ℂ] H} (hT:T ≠ 0):w1 T ≠ 0 := by
 intro h0
 apply hT
 rw [<- z19 T,h0,mul_zero]
private lemma q17 {T e:H →L[ℂ] H} (he:IsStarProjection e) (heT:e*T=T):e*k7 T=k7 T /\ k7 T*e=k7 T := by
 have h8:(LinearMap.range T.toLinearMap).topologicalClosure <= LinearMap.ker (1 - e).toLinearMap := by
  have h0:(LinearMap.range T.toLinearMap:Set H) ⊆ (LinearMap.ker (1 - e).toLinearMap:Set H) := by
   rintro _ ⟨u,rfl⟩;change (1 - e) (T u)=0
   have:e (T u)=T u:=congrArg (fun A:H →L[ℂ] H=>A u) heT
   simp [this]
  exact closure_minimal h0 (1 - e).isClosed_ker
 have h6:e*k7 T=k7 T := by
  ext u;have h7:=h8 ((LinearMap.range T.toLinearMap).topologicalClosure.starProjection_apply_mem u);change (1 - e) (k7 T u)=0 at h7;exact (sub_eq_zero.mp h7).symm
 refine ⟨h6,?_⟩
 have h:=congrArg star h6;simpa [he.isSelfAdjoint.star_eq,(v9 T).isSelfAdjoint.star_eq] using h
private lemma q34 {T p:H →L[ℂ] H} (hp:IsStarProjection p) (hTp:T*p=T):w1 T*p=w1 T /\ p*w1 T=w1 T := by
 have h6:p*star T=star T := by
  have h:=congrArg star hTp;simpa [hp.isSelfAdjoint.star_eq] using h
 exact (q17 hp h6).symm
private lemma v4 (T:H →L[ℂ] H):star T*T=0 ↔ T=0 := by
 constructor
 · intro h;ext ξ
   have h0:⟪T ξ,T ξ⟫_ℂ=0 := by
    calc
      ⟪T ξ,T ξ⟫_ℂ=⟪ξ,(star T*T) ξ⟫_ℂ := by
        change ⟪T ξ,T ξ⟫_ℂ=⟪ξ,(star T) (T ξ)⟫_ℂ;rw [sEA,aIR]
      _=0 := by rw [h];simp
   exact inner_self_eq_zero.mp h0
 · rintro rfl;simp
private lemma q42 {N:VNA H} {x:H →L[ℂ] H} (hx:x ∈ N):∃ v ∈ N,star v*v=w1 x /\ v*star v=k7 x := by
 let a:H →L[ℂ] H:=star x*x;have c4:a ∈ N:=N.mul_mem (N.toStarSubalgebra.star_mem' hx) hx;have a6:0 <= a:=star_mul_self_nonneg x;let b:H →L[ℂ] H:=CFC.sqrt a;have a7:0 <= b:=CFC.sqrt_nonneg a;have b9:IsSelfAdjoint b:=a7.isSelfAdjoint;have c8:b*b=a:=CFC.sqrt_mul_sqrt_self a
 have a8:b ∈ N := by
  rw [<- SetLike.mem_coe,<- N.centralizer_centralizer];intro Z hZ
  have hZ':Z ∈ N.commutant := by rw [<- SetLike.mem_coe,VonNeumannAlgebra.coe_commutant];exact hZ
  have c0:Commute a Z:=mem_commutant_iff.mp hZ' a c4
  have c1:Commute b Z := by
   change Commute (CFC.sqrt a) Z;rw [CFC.sqrt_eq_real_sqrt a a6];exact c0.cfcₙ_real Real.sqrt
  exact c1.symm
 have a0:∀ ξ:H,‖x ξ‖=‖b ξ‖:=fun ξ=>by
  have d8:‖x ξ‖ ^ 2=‖b ξ‖ ^ 2 := by
   have h1:((‖x ξ‖ ^ 2:ℝ):ℂ)=⟪ξ,a ξ⟫_ℂ := by
    have hsq':((‖x ξ‖ ^ 2:ℝ):ℂ)=⟪x ξ,x ξ⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    rw [hsq'];change ⟪x ξ,x ξ⟫_ℂ=⟪ξ,(star x) (x ξ)⟫_ℂ;rw [sEA,aIR]
   have h2:((‖b ξ‖ ^ 2:ℝ):ℂ)=⟪ξ,(b*b) ξ⟫_ℂ := by
    have hsq':((‖b ξ‖ ^ 2:ℝ):ℂ)=⟪b ξ,b ξ⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    rw [hsq']
    calc
      ⟪b ξ,b ξ⟫_ℂ=⟪ξ,(star b) (b ξ)⟫_ℂ := by rw [sEA,aIR]
      _=⟪ξ,(b*b) ξ⟫_ℂ := by rw [b9.star_eq];rfl
   rw [c8] at h2;exact Complex.ofReal_injective (h1.trans h2.symm)
  nlinarith [norm_nonneg (x ξ),norm_nonneg (b ξ)]
 let K:Submodule ℂ H:=(LinearMap.range b.toLinearMap).topologicalClosure
 have a5:K=(LinearMap.range (star x).toLinearMap).topologicalClosure := by
  have d0:LinearMap.ker b.toLinearMap=LinearMap.ker x.toLinearMap := by
   ext ξ;simp only [LinearMap.mem_ker,ContinuousLinearMap.coe_coe];rw [<- norm_eq_zero (a:=b ξ),<- norm_eq_zero (a:=x ξ),a0]
  have h1:K=(LinearMap.ker b.toLinearMap)ᗮ := by
   have h:=ContinuousLinearMap.orthogonal_ker b;rw [<- sEA,b9.star_eq] at h;exact h.symm
  have h2:(LinearMap.range (star x).toLinearMap).topologicalClosure =
    (LinearMap.ker x.toLinearMap)ᗮ := by
   have h:=ContinuousLinearMap.orthogonal_ker x;rw [<- sEA] at h;exact h.symm
  rw [h1,h2,d0]
 let e:H →ₗ[ℂ] K:=b.toLinearMap.codRestrict K fun ξ=>Submodule.le_topologicalClosure _ ⟨ξ,rfl⟩
 have h6:DenseRange e := by
  rw [denseRange_iff_closure_range];ext ⟨y,hy⟩;simp only [mem_univ,iff_true,Metric.mem_closure_iff];intro ε hε;have hy':y ∈ closure (LinearMap.range b.toLinearMap:Set H):=hy;obtain ⟨z,⟨ξ,rfl⟩,hz⟩:=Metric.mem_closure_iff.mp hy' ε hε;exact ⟨e ξ,⟨ξ,rfl⟩,hz⟩
 have c2:∀ ξ:H,‖x.toLinearMap ξ‖ <= 1*‖e ξ‖:=fun ξ=>by
  rw [one_mul];exact (a0 ξ).le
 let v₀:K →L[ℂ] H:=LinearMap.extendOfNorm x.toLinearMap e
 have a1:∀ ξ:H,v₀ (e ξ)=x ξ :=
  LinearMap.extendOfNorm_eq h6 ⟨1,c2⟩
 have a9:∀ y:K,‖v₀ y‖=‖y‖ := by
  have a3:IsClosed {y:K | ‖v₀ y‖=‖y‖} :=
   isClosed_eq (continuous_norm.comp v₀.continuous) continuous_norm
  intro y
  refine h6.induction_on y a3 fun ξ=>?_
  change ‖v₀ (e ξ)‖=‖b ξ‖;rw [a1 ξ,a0 ξ]
 let v:H →L[ℂ] H:=v₀.comp K.orthogonalProjectionOnto
 have h7:∀ ξ:H,v (b ξ)=x ξ:=fun ξ=>by
  change v₀ (K.orthogonalProjectionOnto (e ξ:H))=x ξ;rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e ξ)];exact a1 ξ
 have h8:∀ w ∈ Kᗮ,v w=0:=fun w hw=>by
  change v₀ (K.orthogonalProjectionOnto w)=0;rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hw,map_zero]
 have c5:v ∈ N := by
  rw [<- SetLike.mem_coe,<- N.centralizer_centralizer];intro Z hZ
  have hZ':Z ∈ N.commutant := by rw [<- SetLike.mem_coe,VonNeumannAlgebra.coe_commutant];exact hZ
  have d3:b*Z=Z*b:=mem_commutant_iff.mp hZ' b a8;have d4:x*Z=Z*x:=mem_commutant_iff.mp hZ' x hx
  have b0:∀ w ∈ Kᗮ,Z w ∈ Kᗮ:=fun w hw=>by
   have c6:∀ y ∈ K,(star Z) y ∈ K := by
    have hZs':star Z ∈ N.commutant:=star_mem hZ';have d1:b*star Z=star Z*b:=mem_commutant_iff.mp hZs' b a8
    have b3:(LinearMap.range b.toLinearMap:Set H) ⊆
      (fun y:H=>(star Z) y) ⁻¹' (K:Set H) := by
     rintro _ ⟨ξ,rfl⟩;change (star Z) (b ξ) ∈ K
     have:(star Z) (b ξ)=b ((star Z) ξ):=congrArg (fun A:H →L[ℂ] H=>A ξ) d1.symm
     rw [this];exact Submodule.le_topologicalClosure _ ⟨(star Z) ξ,rfl⟩
    exact closure_minimal b3
     ((LinearMap.range b.toLinearMap).isClosed_topologicalClosure.preimage (star Z).continuous)
   rw [mem_orthogonal];intro y hy
   calc
     ⟪y,Z w⟫_ℂ=⟪(star Z) y,w⟫_ℂ := by rw [sEA,aIL]
     _=0:=(mem_orthogonal _ _).mp hw _ (c6 y hy)
  have c3:∀ y:K,Z (v y.1)=v (Z y.1) := by
   have a3:IsClosed {y:K | Z (v y.1)=v (Z y.1)} :=
    isClosed_eq (Z.continuous.comp (v.continuous.comp continuous_subtype_val))
     (v.continuous.comp (Z.continuous.comp continuous_subtype_val))
   intro y
   refine h6.induction_on y a3 fun ξ=>?_
   change Z (v (b ξ))=v (Z (b ξ))
   have d5:Z (b ξ)=b (Z ξ):=congrArg (fun A:H →L[ℂ] H=>A ξ) d3.symm
   have d6:Z (x ξ)=x (Z ξ):=congrArg (fun A:H →L[ℂ] H=>A ξ) d4.symm
   rw [h7,d5,h7,d6]
  ext u;change Z (v u)=v (Z u)
  have hu:u=(K.orthogonalProjectionOnto u:H)+(u - K.starProjection u) := by simp [Submodule.coe_orthogonalProjectionOnto_apply]
  conv_lhs=>rw [hu,map_add,map_add]
  conv_rhs=>rw [hu,map_add,map_add]
  rw [h8 _ (K.sub_starProjection_mem_orthogonal u),map_zero,add_zero,h8 _ (b0 _ (K.sub_starProjection_mem_orthogonal u)),add_zero];exact c3 (K.orthogonalProjectionOnto u)
 let a2:K →ₗᵢ[ℂ] H:=⟨v₀.toLinearMap,a9⟩
 have h9:star v*v=w1 x := by
  have d7:star v*v=K.starProjection := by
   ext w
   apply ext_inner_left ℂ
   intro u
   calc
     ⟪u,(star v*v) w⟫_ℂ=⟪v u,v w⟫_ℂ := by
       change ⟪u,(star v) (v w)⟫_ℂ=⟪v u,v w⟫_ℂ;rw [sEA,aIR]
     _=⟪a2 (K.orthogonalProjectionOnto u),a2 (K.orthogonalProjectionOnto w)⟫_ℂ:=rfl
     _=⟪K.orthogonalProjectionOnto u,K.orthogonalProjectionOnto w⟫_ℂ :=
       a2.inner_map_map _ _
     _=⟪K.starProjection u,K.starProjection w⟫_ℂ:=rfl
     _=⟪u,K.starProjection w⟫_ℂ := by
       have c9:IsStarProjection K.starProjection:=isStarProjection_starProjection
       have h1:⟪K.starProjection u,K.starProjection w⟫_ℂ =
           ⟪u,(star K.starProjection) (K.starProjection w)⟫_ℂ := by
         rw [sEA,aIR]
       rw [h1,c9.isSelfAdjoint.star_eq]
       exact congrArg (fun A:H →L[ℂ] H=>⟪u,A w⟫_ℂ) c9.isIdempotentElem
  rw [d7,w1,k7];exact q53 a5
 have b4:v*star v=k7 x := by
  let L:Submodule ℂ H:=(LinearMap.range x.toLinearMap).topologicalClosure
  have b5:∀ u:H,v u ∈ L:=fun u=>by
   change v₀ (K.orthogonalProjectionOnto u) ∈ L
   have a3:IsClosed {y:K | v₀ y ∈ L} :=
    (LinearMap.range x.toLinearMap).isClosed_topologicalClosure.preimage v₀.continuous
   exact h6.induction_on (K.orthogonalProjectionOnto u) a3 fun ξ=>by
    change v₀ (e ξ) ∈ L;rw [a1 ξ];exact Submodule.le_topologicalClosure _ ⟨ξ,rfl⟩
  have d2:v*K.starProjection=v := by
   ext u;change v₀ (K.orthogonalProjectionOnto (K.starProjection u))=v₀ (K.orthogonalProjectionOnto u);congr 1
   ext
   simp only [Submodule.coe_orthogonalProjectionOnto_apply]
   exact congrArg (fun A:H →L[ℂ] H=>A u)
    (isStarProjection_starProjection (U:=K)).isIdempotentElem
  have a4:IsStarProjection (v*star v) := by
   refine ⟨?_,?_⟩
   · change (v*star v)*(v*star v)=v*star v
     have b6:star v*v=K.starProjection := by
      rw [h9,w1,k7];exact (q53 a5).symm
     calc
       (v*star v)*(v*star v)=v*(star v*v)*star v := by noncomm_ring
       _=(v*K.starProjection)*star v := by rw [b6]
       _=v*star v := by rw [d2]
   · simp [IsSelfAdjoint,star_mul]
  have b7:∀ u:H,(v*star v) u ∈ L:=fun u=>b5 (star v u)
  have b8:∀ w ∈ L,(v*star v) w=w := by
   have b3:(LinearMap.range x.toLinearMap:Set H) ⊆
     {w:H | (v*star v) w=w} := by
    rintro _ ⟨ξ,rfl⟩;change v (star v (x ξ))=x ξ
    have b6:star v*v=K.starProjection := by
     rw [h9,w1,k7];exact (q53 a5).symm
    rw [<- h7 ξ]
    have h1:(star v*v) (b ξ)=K.starProjection (b ξ) :=
     congrArg (fun A:H →L[ℂ] H=>A (b ξ)) b6
    have h2:K.starProjection (b ξ)=b ξ :=
     Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ ⟨ξ,rfl⟩)
    change v ((star v*v) (b ξ))=v (b ξ);rw [h1,h2]
   have a3:IsClosed {w:H | (v*star v) w=w} :=
    isClosed_eq (v*star v).continuous continuous_id
   exact closure_minimal b3 a3
  ext u
  have hu:u=L.starProjection u+(u - L.starProjection u) := by abel
  conv_lhs=>rw [hu,map_add]
  have h1:(v*star v) (L.starProjection u)=L.starProjection u :=
   b8 _ (L.starProjection_apply_mem u)
  have h2:(v*star v) (u - L.starProjection u)=0 := by
   set w:=u - L.starProjection u
   have hw:w ∈ Lᗮ:=L.sub_starProjection_mem_orthogonal u
   have c7:⟪(v*star v) w,(v*star v) w⟫_ℂ=0 := by
    set P:H →L[ℂ] H:=v*star v
    calc
      ⟪P w,P w⟫_ℂ=⟪(star P) (P w),w⟫_ℂ := by rw [sEA,aIL]
      _=⟪(P*P) w,w⟫_ℂ := by rw [a4.isSelfAdjoint.star_eq];rfl
      _=⟪P w,w⟫_ℂ := by rw [show P*P=P from a4.isIdempotentElem]
      _=0:=(mem_orthogonal _ _).mp hw _ (b7 w)
   exact inner_self_eq_zero.mp c7
  rw [h1,h2,add_zero];rfl
 exact ⟨v,c5,h9,b4⟩
private lemma q78 {N:VNA H} (hF:IsFactor N) {p:H →L[ℂ] H} (hpM:p ∈ N) (hp:IsStarProjection p) (hp0:p ≠ 0):IsFullProjection N p := by
 refine ⟨hpM,hp,?_⟩
 let K:Submodule ℂ H :=
  (Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ N /\ ∃ ξ:H,v=a (p ξ)}).topologicalClosure
 have h7:K.starProjection ∈ N := by
  refine q21 K fun Z hZ v hv=>?_
  have h8:(Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ N /\ ∃ ξ:H,v=a (p ξ)}:Set H) ⊆
    Z ⁻¹' (K:Set H) := by
   intro w hw;change w ∈ (K.comap Z.toLinearMap)
   refine span_le.mpr ?_ hw
   rintro _ ⟨a,ha,ξ,rfl⟩;change Z (a (p ξ)) ∈ K
   have a1:Z (a (p ξ))=a (Z (p ξ)) :=
    congrArg (fun A:H →L[ℂ] H=>A (p ξ))
     (mem_commutant_iff.mp hZ a ha).symm
   have a2:Z (p ξ)=p (Z ξ) :=
    congrArg (fun A:H →L[ℂ] H=>A ξ)
     (mem_commutant_iff.mp hZ p hpM).symm
   rw [a1,a2];exact Submodule.le_topologicalClosure _ (subset_span ⟨a,ha,Z ξ,rfl⟩)
  exact closure_minimal h8
   ((Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ N /\ ∃ ξ:H,v=a (p ξ)}).isClosed_topologicalClosure.preimage Z.continuous) hv
 have h6:K.starProjection ∈ N.commutant := by
  rw [mem_commutant_iff];intro a ha
  have h9:∀ b ∈ N,∀ v ∈ K,b v ∈ K:=fun b hb v hv=>by
   have h8:(Submodule.span ℂ {v:H | ∃ c:H →L[ℂ] H,c ∈ N /\ ∃ ξ:H,v=c (p ξ)}:Set H) ⊆
     b ⁻¹' (K:Set H) := by
    intro w hw;change w ∈ (K.comap b.toLinearMap)
    refine span_le.mpr ?_ hw
    rintro _ ⟨c,hc,ξ,rfl⟩;change b (c (p ξ)) ∈ K
    exact Submodule.le_topologicalClosure _
     (subset_span ⟨b*c,N.mul_mem hb hc,ξ,rfl⟩)
   exact closure_minimal h8
    ((Submodule.span ℂ {v:H | ∃ c:H →L[ℂ] H,c ∈ N /\ ∃ ξ:H,v=c (p ξ)}).isClosed_topologicalClosure.preimage b.continuous) hv
  have a0:∀ w ∈ Kᗮ,a w ∈ Kᗮ:=fun w hw=>by
   rw [mem_orthogonal];intro v hv
   calc
     ⟪v,a w⟫_ℂ=⟪(star a) v,w⟫_ℂ := by rw [sEA,aIL]
     _=0:=(mem_orthogonal _ _).mp hw _ (h9 (star a) (star_mem ha) v hv)
  ext u;change a (K.starProjection u)=K.starProjection (a u)
  have hu:u=K.starProjection u+(u - K.starProjection u) := by abel
  have h1:K.starProjection (a (K.starProjection u))=a (K.starProjection u) :=
   Submodule.starProjection_eq_self_iff.mpr (h9 a ha _ (K.starProjection_apply_mem u))
  have h2:K.starProjection (a (u - K.starProjection u))=0 := by rw [Submodule.starProjection_apply,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (a0 _ (K.sub_starProjection_mem_orthogonal u)),ZeroMemClass.coe_zero]
  conv_rhs=>rw [hu,map_add,map_add]
  rw [h1,h2,add_zero]
 obtain ⟨c,hc⟩:=hF.2 K.starProjection h7 h6
 have a3:∀ ξ:H,p ξ ∈ K:=fun ξ =>
  Submodule.le_topologicalClosure _ (subset_span ⟨1,N.one_mem,ξ,by simp⟩)
 have a4:∀ ξ:H,c • p ξ=p ξ:=fun ξ=>by
  have h1:K.starProjection (p ξ)=p ξ:=Submodule.starProjection_eq_self_iff.mpr (a3 ξ);rw [hc] at h1;simpa using h1
 have a5:∃ ξ:H,p ξ ≠ 0 := by
  by_contra! h
  exact hp0 (by ext ξ;exact h ξ)
 obtain ⟨ξ,hξ⟩:=a5
 have a6:c=1 := by
  have h:(c - 1) • p ξ=0 := by
   rw [sub_smul,one_smul,sub_eq_zero];exact a4 ξ
  rcases smul_eq_zero.mp h with h0 | h0
  · exact sub_eq_zero.mp h0
  · exact absurd h0 hξ
 rw [eq_top_iff];intro u _
 have h1:K.starProjection u=u := by simp [hc,a6]
 rw [<- h1];exact K.starProjection_apply_mem u
private lemma q26 {N:VNA H} (hF:IsFactor N) {p q:H →L[ℂ] H} (hpM:p ∈ N) (hp:IsStarProjection p) (hp0:p ≠ 0) (hq0:q ≠ 0):∃ a ∈ N,q*a*p ≠ 0 := by
 by_contra! hall
 have h6:=(q78 hF hpM hp hp0).2.2
 have h7:∀ v ∈ (Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ N /\ ∃ ξ:H,v=a (p ξ)}).topologicalClosure,
   q v=0 := by
  have h8:(Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ N /\ ∃ ξ:H,v=a (p ξ)}:Set H) ⊆
    (LinearMap.ker q.toLinearMap:Set H) := by
   intro w hw
   refine span_le.mpr ?_ hw
   rintro _ ⟨a,ha,ξ,rfl⟩;change q (a (p ξ))=0
   exact congrArg (fun A:H →L[ℂ] H=>A ξ) (hall a ha)
  exact closure_minimal h8 q.isClosed_ker
 apply hq0
 ext u
 exact h7 u (by rw [h6];trivial)
private lemma q43 {N:VNA H} (hF:IsFactor N) {p:H →L[ℂ] H} (hp:IsAbelianProjection N p) {e:H →L[ℂ] H} (heM:e ∈ N) (he:IsStarProjection e) (hep:e*p=e):e=0 \/ e=p := by
 by_contra h
 push Not at h
 obtain ⟨he0,hene⟩:=h
 have a1:p*e=e := by
  have:=congrArg star hep;simpa [he.isSelfAdjoint.star_eq,hp.2.1.isSelfAdjoint.star_eq] using this
 have a2:IsStarProjection (p - e):=he.sub_of_mul_eq_left hp.2.1 hep;have h7:p - e ∈ N:=N.sub_mem hp.1 heM;have h8:p - e ≠ 0:=sub_ne_zero.mpr hene.symm;obtain ⟨a,haM,hne⟩:=q26 hF heM he he0 h8
 have h9:(p - e)*a*e=p*((p - e)*a*e)*p := by
  calc
    (p - e)*a*e=(p*(p - e))*a*(e*p) := by rw [hep,mul_sub,show p*p=p from hp.2.1.isIdempotentElem,a1]
    _=p*((p - e)*a*e)*p := by noncomm_ring
 have a0:e=p*e*p := by rw [a1,hep]
 have h6:=hp.2.2 ((p - e)*a*e) (N.mul_mem (N.mul_mem h7 haM) heM) e heM;rw [<- h9,<- a0] at h6
 have h1:((p - e)*a*e)*e=(p - e)*a*e := by rw [mul_assoc,show e*e=e from he.isIdempotentElem]
 have h2:e*((p - e)*a*e)=0 := by
  have:e*(p - e)=0 := by rw [mul_sub,hep,show e*e=e from he.isIdempotentElem,sub_self]
  calc
    e*((p - e)*a*e)=(e*(p - e))*(a*e) := by noncomm_ring
    _=0 := by rw [this,zero_mul]
 rw [h1,h2] at h6;exact hne h6
private lemma q66 {N:VNA H} (hF:IsFactor N) (τ:(H →L[ℂ] H) -> ℂ) (htrace:∀ a ∈ N,∀ b ∈ N,τ (a*b)=τ (b*a)) (hsub:∀ a b:H →L[ℂ] H,τ (a - b)=τ a - τ b) (hproj_pos:∀ p ∈ N,IsStarProjection p -> 0 <= (τ p).re /\ ((τ p).re=0 ↔ p=0)) (hsmall:∀ ε:ℝ,0 < ε -> ∃ e ∈ N,IsStarProjection e /\ e ≠ 0 /\ (τ e).re < ε):∀ p:H →L[ℂ] H,IsAbelianProjection N p -> p=0 := by
 intro p hp
 by_contra hp0
 have a0:0 < (τ p).re :=
  lt_of_le_of_ne (hproj_pos p hp.1 hp.2.1).1 (Ne.symm (mt (hproj_pos p hp.1 hp.2.1).2.mp hp0))
 obtain ⟨e,heM,he,he0,he_lt⟩:=hsmall (τ p).re a0;obtain ⟨a,haM,hne⟩:=q26 hF hp.1 hp.2.1 hp0 he0;let x:H →L[ℂ] H:=e*a*p;have a1:x ∈ N:=N.mul_mem (N.mul_mem heM haM) hp.1;obtain ⟨v,hvM,hv_src,hv_ran⟩:=q42 a1
 have a4:x*p=x := by
  change (e*a*p)*p=e*a*p;rw [mul_assoc,show p*p=p from hp.2.1.isIdempotentElem]
 have a5:e*x=x := by
  change e*(e*a*p)=e*a*p;rw [<- mul_assoc,<- mul_assoc,show e*e=e from he.isIdempotentElem]
 have a2:w1 x*p=w1 x:=(q34 hp.2.1 a4).1;have a3:k7 x*e=k7 x:=(q17 he a5).2
 have h8:w1 x=p := by
  rcases q43 hF hp (q98 a1)
   (q25 x) a2 with h0 | heq
  · exact absurd h0 (q84 hne)
  · exact heq
 have h7:IsStarProjection (e - k7 x) :=
  (v9 x).sub_of_mul_eq_left he a3
 have h6:0 <= (τ (e - k7 x)).re :=
  (hproj_pos _ (N.sub_mem heM (q89 a1)) h7).1
 rw [hsub,Complex.sub_re] at h6
 have h9:τ p=τ (k7 x) := by rw [<- h8,<- hv_src,htrace (star v) (star_mem hvM) v hvM,hv_ran]
 linarith [congrArg Complex.re h9]
private lemma q79 {M:VNA H} {q:H →L[ℂ] H} (hq:IsFullProjection M q) (hF:IsFactor (cornerVN M hq.1 hq.2.1)):IsFactor M := by
 have a6:Nontrivial H := by
  obtain ⟨⟨x,_⟩,⟨y,_⟩,hxy⟩:=hF.1
  exact ⟨⟨x,y,fun h=>hxy (Subtype.ext h)⟩⟩
 refine ⟨a6,fun z hzM hzC=>?_⟩
 let K:Submodule ℂ H:=(LinearMap.ker q.toLinearMap)ᗮ
 have h6:∀ u:H,q u ∈ K:=fun u=>by
  rw [mem_orthogonal];intro y hy;have a7:q y=0:=hy
  calc
    ⟪y,q u⟫_ℂ=⟪(star q) y,u⟫_ℂ := by rw [sEA,aIL]
    _=⟪q y,u⟫_ℂ := by rw [hq.2.1.isSelfAdjoint.star_eq]
    _=0 := by simp [a7]
 have a2:∀ x:K,q x.1=x.1:=fun x=>by
  have h8:x.1 - q x.1 ∈ LinearMap.ker q.toLinearMap := by
   change q (x.1 - q x.1)=0
   rw [map_sub,show q (q x.1)=q x.1 from congrArg (fun A:H →L[ℂ] H=>A x.1) hq.2.1.isIdempotentElem,
    sub_self]
  have h1:=(mem_orthogonal _ _).mp x.2 _ h8;have h2:=(mem_orthogonal _ _).mp (h6 x.1) _ h8
  have h3:⟪x.1 - q x.1,x.1 - q x.1⟫_ℂ=0 := by rw [inner_sub_right,h1,h2,sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp h3)).symm
 let Zc:K →L[ℂ] K :=
  (ContinuousLinearMap.codRestrict q K h6).comp (z.comp K.subtypeL)
 have a3:Zc ∈ cornerVN M hq.1 hq.2.1:=⟨z,hzM,fun _=>rfl⟩
 have a0:Zc ∈ (cornerVN M hq.1 hq.2.1).commutant := by
  rw [mem_commutant_iff];rintro A ⟨T,hTM,hAT⟩;ext x;have h7:∀ A' ∈ M,A'*z=z*A':=mem_commutant_iff.mp hzC
  have a1:∀ u:H,q (z u)=z (q u) :=
   fun u=>congrArg (fun F:H →L[ℂ] H=>F u) (h7 q hq.1)
  have a8:∀ u:H,T (z u)=z (T u) :=
   fun u=>congrArg (fun F:H →L[ℂ] H=>F u) (h7 T hTM)
  change (A (Zc x):H)=q (z (A x:H));rw [hAT,hAT];change q (T (q (z x.1)))=q (z (q (T x.1)));rw [a1,a2 x,a8,<- a1]
  exact (congrArg (fun F:H →L[ℂ] H=>F (z (T x.1))) hq.2.1.isIdempotentElem).symm
 obtain ⟨c,hc⟩:=hF.2 Zc a3 a0
 refine ⟨c,?_⟩
 have a4:∀ u:H,(z - c • (1:H →L[ℂ] H)) (q u)=0:=fun u=>by
  let qu:K:=⟨q u,h6 u⟩
  have h1:=congrArg (fun A:K →L[ℂ] K=>(A qu:H)) hc
  change q (z (q u))=c • q u at h1
  have a1:q (z (q u))=z (q u) := by
   have h9:=mem_commutant_iff.mp hzC q hq.1
   calc
     q (z (q u))=z (q (q u)):=congrArg (fun F:H →L[ℂ] H=>F (q u)) h9
     _=z (q u):=congrArg z (congrArg (fun F:H →L[ℂ] H=>F u) hq.2.1.isIdempotentElem)
  rw [a1] at h1;change z (q u) - c • q u=0;exact sub_eq_zero.mpr h1
 have h8:∀ v ∈ (Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ M /\ ∃ ξ:H,v=a (q ξ)}).topologicalClosure,
   (z - c • (1:H →L[ℂ] H)) v=0 := by
  have a5:(Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ M /\ ∃ ξ:H,v=a (q ξ)}:Set H) ⊆
    (LinearMap.ker (z - c • (1:H →L[ℂ] H)).toLinearMap:Set H) := by
   intro w hw
   refine span_le.mpr ?_ hw
   rintro _ ⟨a,haM,ξ,rfl⟩;change (z - c • (1:H →L[ℂ] H)) (a (q ξ))=0
   have h9:a*(z - c • (1:H →L[ℂ] H))=(z - c • (1:H →L[ℂ] H))*a := by
    have:=mem_commutant_iff.mp hzC a haM;simp [mul_sub,sub_mul,this]
   have a9:(z - c • (1:H →L[ℂ] H)) (a (q ξ))=a ((z - c • (1:H →L[ℂ] H)) (q ξ)) :=
    congrArg (fun F:H →L[ℂ] H=>F (q ξ)) h9.symm
   rw [a9,a4 ξ,map_zero]
  exact closure_minimal a5 (z - c • (1:H →L[ℂ] H)).isClosed_ker
 ext u
 have h0:=h8 u (by rw [hq.2.2];trivial)
 exact sub_eq_zero.mp h0
private lemma q60 {M:VNA H} {q:H →L[ℂ] H} (hqM:q ∈ M) (hq:IsStarProjection q) (hfin:IsFiniteProjection (cornerVN M hqM hq) 1):IsFiniteProjection M q := by
 refine ⟨hqM,hq,fun v hvM hvv hle=>?_⟩
 let K:Submodule ℂ H:=(LinearMap.ker q.toLinearMap)ᗮ
 have h6:∀ u:H,q u ∈ K:=fun u=>by
  rw [mem_orthogonal];intro y hy;have a7:q y=0:=hy
  calc
    ⟪y,q u⟫_ℂ=⟪(star q) y,u⟫_ℂ := by rw [sEA,aIL]
    _=⟪q y,u⟫_ℂ := by rw [hq.isSelfAdjoint.star_eq]
    _=0 := by simp [a7]
 have a1:∀ x:K,q x.1=x.1:=fun x=>by
  have h9:x.1 - q x.1 ∈ LinearMap.ker q.toLinearMap := by
   change q (x.1 - q x.1)=0
   rw [map_sub,show q (q x.1)=q x.1 from congrArg (fun A:H →L[ℂ] H=>A x.1) hq.isIdempotentElem,
    sub_self]
  have h1:=(mem_orthogonal _ _).mp x.2 _ h9;have h2:=(mem_orthogonal _ _).mp (h6 x.1) _ h9
  have h3:⟪x.1 - q x.1,x.1 - q x.1⟫_ℂ=0 := by rw [inner_sub_right,h1,h2,sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp h3)).symm
 have a8:v*q=v := by
  have h0:star (v*(1 - q))*(v*(1 - q))=0 := by
   calc
     star (v*(1 - q))*(v*(1 - q))
        =(1 - q)*(star v*v)*(1 - q) := by simp [star_mul,hq.isSelfAdjoint.star_eq,mul_assoc]
     _=(1 - q)*q*(1 - q) := by rw [hvv]
     _=0 := by rw [hq.one_sub_mul_self,zero_mul]
  have h1:v*(1 - q)=0:=(v4 _).mp h0;rw [mul_sub,mul_one,sub_eq_zero] at h1;exact h1.symm
 have a3:q*v=v := by
  have a4:q*(v*star v)=v*star v := by
   have:=congrArg star hle;simpa [hq.isSelfAdjoint.star_eq,star_mul] using this
  have h0:((1 - q)*v)*star ((1 - q)*v)=0 := by
   calc
     ((1 - q)*v)*star ((1 - q)*v)
        =(1 - q)*(v*star v)*(1 - q) := by simp [star_mul,hq.isSelfAdjoint.star_eq,mul_assoc]
     _=(1 - q)*(q*(v*star v))*(1 - q) := by rw [a4]
     _=((1 - q)*q)*(v*star v)*(1 - q) := by noncomm_ring
     _=0 := by rw [hq.one_sub_mul_self,zero_mul,zero_mul]
  have h1:(1 - q)*v=0 := by
   have h0':star (star ((1 - q)*v))*star ((1 - q)*v)=0 := by simpa using h0
   have h2:=(v4 _).mp h0';simpa using congrArg star h2
  rw [sub_mul,one_mul,sub_eq_zero] at h1;exact h1.symm
 let vc:K →L[ℂ] K :=
  (ContinuousLinearMap.codRestrict q K h6).comp (v.comp K.subtypeL)
 have h7:∀ x:K,(vc x:H)=v x.1:=fun x=>by
  change q (v x.1)=v x.1
  exact congrArg (fun A:H →L[ℂ] H=>A x.1) a3
 have h8:∀ x:K,(star vc x:H)=star v x.1:=fun x=>by
  apply ext_inner_right ℂ
  intro y
  have a9:⟪(star vc x:H),y⟫_ℂ=⟪(star vc x:H),q y⟫_ℂ := by
   have h9:y - q y ∈ LinearMap.ker q.toLinearMap := by
    change q (y - q y)=0
    rw [map_sub,show q (q y)=q y from congrArg (fun A:H →L[ℂ] H=>A y) hq.isIdempotentElem,
     sub_self]
   exact sub_eq_zero.mp (by rw [<- inner_sub_right];exact inner_eq_zero_symm.mp ((mem_orthogonal _ _).mp (star vc x).2 _ h9))
  have b0:⟪star v x.1,y⟫_ℂ=⟪star v x.1,q y⟫_ℂ := by
   calc
     ⟪star v x.1,y⟫_ℂ=⟪x.1,v y⟫_ℂ := by rw [sEA,aIL]
     _=⟪x.1,v (q y)⟫_ℂ := by rw [<- congrArg (fun A:H →L[ℂ] H=>A y) a8];rfl
     _=⟪star v x.1,q y⟫_ℂ := by rw [sEA,aIL]
  rw [a9,b0];let qy:K:=⟨q y,h6 y⟩;change ⟪star vc x,qy⟫_ℂ=⟪star v x.1,q y⟫_ℂ;rw [sEA,aIL];change ⟪x.1,(vc qy:H)⟫_ℂ=⟪star v x.1,q y⟫_ℂ;rw [h7,sEA,aIL]
 have a5:vc ∈ cornerVN M hqM hq:=⟨v,hvM,fun _=>rfl⟩
 have a2:star vc*vc=1 := by
  ext x;change (star vc (vc x):H)=x.1;rw [h8,h7]
  have:=congrArg (fun A:H →L[ℂ] H=>A x.1) hvv
  change (star v*v) x.1=x.1;rw [this,a1 x]
 have a0:=hfin.2.2 vc a5 a2 (by simp)
 ext u
 have h1:=congrArg (fun A:K →L[ℂ] K=>(A ⟨q u,h6 u⟩:H)) a0
 change (vc (star vc ⟨q u,h6 u⟩):H)=q u at h1;rw [h7,h8] at h1;change v (star v u)=q u
 have a6:star v*q=star v := by
  have:=congrArg star a3;simpa [hq.isSelfAdjoint.star_eq] using this
 have h2:star v (q u)=star v u:=congrArg (fun A:H →L[ℂ] H=>A u) a6
 rw [<- h2];exact h1
private lemma q80 {M:VNA H} (hF:IsFactor M) {q:H →L[ℂ] H} (hqM:q ∈ M) (hq:IsStarProjection q) (hq0:q ≠ 0) (hno:∀ e:(LinearMap.ker q.toLinearMap)ᗮ →L[ℂ] (LinearMap.ker q.toLinearMap)ᗮ,IsAbelianProjection (cornerVN M hqM hq) e -> e=0):∀ p:H →L[ℂ] H,IsAbelianProjection M p -> p=0 := by
 intro p hp
 by_contra hp0
 obtain ⟨a,haM,hne⟩:=q26 hF hp.1 hp.2.1 hp0 hq0;let x:H →L[ℂ] H:=q*a*p;have a5:x ∈ M:=M.mul_mem (M.mul_mem hqM haM) hp.1;obtain ⟨v,hvM,hv_src,hv_ran⟩:=q42 a5
 have b7:x*p=x := by
  change (q*a*p)*p=q*a*p;rw [mul_assoc,show p*p=p from hp.2.1.isIdempotentElem]
 have b0:q*x=x := by
  change q*(q*a*p)=q*a*p;rw [<- mul_assoc,<- mul_assoc,show q*q=q from hq.isIdempotentElem]
 have a1:w1 x=p := by
  rcases q43 hF hp (q98 a5)
   (q25 x) (q34 hp.2.1 b7).1 with h0 | heq
  · exact absurd h0 (q84 hne)
  · exact heq
 rw [a1] at hv_src;let e:H →L[ℂ] H:=k7 x;have b3:e ∈ M:=q89 a5;have he:IsStarProjection e:=v9 x;have h9:e*q=e:=(q17 hq b0).2;have a6:q*e=e:=(q17 hq b0).1
 have b8:e ≠ 0 := by
  intro h0;have h0':k7 x=0:=h0
  have:x=0 := by rw [<- q62 x,h0',zero_mul]
  exact hne this
 have b4:v*p=v := by
  have h0:star (v*(1 - p))*(v*(1 - p))=0 := by
   calc
     star (v*(1 - p))*(v*(1 - p))
        =(1 - p)*(star v*v)*(1 - p) := by simp [star_mul,hp.2.1.isSelfAdjoint.star_eq,mul_assoc]
     _=(1 - p)*p*(1 - p) := by rw [hv_src]
     _=0 := by rw [hp.2.1.one_sub_mul_self,zero_mul]
  have h1:=(v4 _).mp h0;rw [mul_sub,mul_one,sub_eq_zero] at h1;exact h1.symm
 have a4:IsAbelianProjection M e := by
  refine ⟨b3,he,fun b1 hb₁ b2 hb₂=>?_⟩
  have h8:star v ∈ M:=M.toStarSubalgebra.star_mem' hvM
  have a8:=hp.2.2 (star v*b1*v) (M.mul_mem (M.mul_mem h8 hb₁) hvM)
   (star v*b2*v) (M.mul_mem (M.mul_mem h8 hb₂) hvM)
  have a3:=congrArg (fun T:H →L[ℂ] H=>v*T*star v) a8
  have a7:∀ b1 b2:H →L[ℂ] H,
    v*((p*(star v*b1*v)*p)*(p*(star v*b2*v)*p))*star v =
     (e*b1*e)*(e*b2*e):=fun b1 b2=>by
   have b5:p*star v=star v := by
    have:=congrArg star b4;simpa [hp.2.1.isSelfAdjoint.star_eq] using this
   have b9:p*p=p:=hp.2.1.isIdempotentElem;have c0:e*e=e:=he.isIdempotentElem;have a9:v*star v=e:=hv_ran
   calc
     v*((p*(star v*b1*v)*p)*(p*(star v*b2*v)*p))*star v
        =(v*(p*star v))*b1*((v*(p*p))*star v)*b2*((v*p)*star v) := by noncomm_ring
     _=(v*star v)*b1*(v*star v)*b2*(v*star v) := by rw [b5,b9,b4]
     _=e*b1*e*b2*e := by rw [a9]
     _=e*b1*(e*e)*b2*e := by rw [c0]
     _=(e*b1*e)*(e*b2*e) := by noncomm_ring
  rw [a7 b1 b2,a7 b2 b1] at a3;exact a3
 let K:Submodule ℂ H:=(LinearMap.ker q.toLinearMap)ᗮ
 have a0:∀ u:H,q u ∈ K:=fun u=>by
  rw [mem_orthogonal];intro y hy;have c1:q y=0:=hy
  calc
    ⟪y,q u⟫_ℂ=⟪(star q) y,u⟫_ℂ := by rw [sEA,aIL]
    _=⟪q y,u⟫_ℂ := by rw [hq.isSelfAdjoint.star_eq]
    _=0 := by simp [c1]
 let ec:K →L[ℂ] K :=
  (ContinuousLinearMap.codRestrict q K a0).comp (e.comp K.subtypeL)
 have h6:∀ u:K,(ec u:H)=e u.1:=fun u=>by
  change q (e u.1)=e u.1
  exact congrArg (fun A:H →L[ℂ] H=>A u.1) a6
 have a2:IsAbelianProjection (cornerVN M hqM hq) ec := by
  refine ⟨⟨e,b3,fun _=>rfl⟩,⟨?_,?_⟩,?_⟩
  · ext u;change (ec (ec u):H)=(ec u:H);rw [h6,h6]
    exact congrArg (fun A:H →L[ℂ] H=>A u.1) he.isIdempotentElem
  · refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun w=>?_
    rw [sEA,aIL];change ⟪u.1,(ec w:H)⟫_ℂ=⟪(ec u:H),w.1⟫_ℂ;rw [h6,h6,<- aIL,<- sEA,he.isSelfAdjoint.star_eq]
  · rintro A ⟨T1,hT₁,hA⟩ B ⟨T2,hT₂,hB⟩;ext u
    have h7:∀ (C:K →L[ℂ] K) (T:H →L[ℂ] H)
      (hC:∀ z:K,(C z:H)=q (T z.1)) (z:K),
      ((ec*C*ec) z:H)=(e*T*e) z.1:=fun C T hC z=>by
     change (ec (C (ec z)):H)=e (T (e z.1));rw [h6,hC,h6]
     have h1:=congrArg (fun F:H →L[ℂ] H=>F (T (e z.1))) h9
     exact h1
    change (((ec*A*ec) ((ec*B*ec) u)):H)=(((ec*B*ec) ((ec*A*ec) u)):H);rw [h7 A T1 hA,h7 B T2 hB,h7 B T2 hB,h7 A T1 hA]
    exact congrArg (fun F:H →L[ℂ] H=>F u.1) (a4.2.2 T1 hT₁ T2 hT₂)
 have b6:ec=0:=hno ec a2
 apply b8
 ext u
 have h1:=congrArg (fun A:K →L[ℂ] K=>(A ⟨q u,a0 u⟩:H)) b6
 rw [h6] at h1;change e u=0
 have h2:=congrArg (fun A:H →L[ℂ] H=>A u) h9
 rw [<- h2];exact h1
private lemma q71 {H1 H2:Type*} [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1] [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2] {N1:VNA H1} {N2:VNA H2} (e:N1.toStarSubalgebra ≃⋆ₐ[ℂ] N2.toStarSubalgebra) (h2_:IsTypeIIOneFactor N2):IsTypeIIOneFactor N1 := by
 have a5:(1:N1.toStarSubalgebra) ≠ 0 := by
  intro h
  have h2:(1:N2.toStarSubalgebra)=0 := by simpa using congrArg e h
  obtain ⟨x,y,hxy⟩:=h2_.1.1;have h0:(1:H2 →L[ℂ] H2)=0:=congrArg Subtype.val h2
  have hx:x=0 := by simpa using congrArg (fun A:H2 →L[ℂ] H2=>A x) h0
  have hy:y=0 := by simpa using congrArg (fun A:H2 →L[ℂ] H2=>A y) h0
  exact hxy (hx.trans hy.symm)
 have a1:Nontrivial H1 := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  apply a5
  ext u;exact Subsingleton.elim _ _
 have h9:IsFactor N1 := by
  refine ⟨a1,fun T hTM hTC=>?_⟩
  let T':N1.toStarSubalgebra:=⟨T,hTM⟩
  have a4:(e T':H2 →L[ℂ] H2) ∈ N2.commutant := by
   rw [mem_commutant_iff];intro g hg
   have h6:e.symm ⟨g,hg⟩*T'=T'*e.symm ⟨g,hg⟩ := by
    ext u
    exact congrArg (fun A:H1 →L[ℂ] H1=>A u)
     (mem_commutant_iff.mp hTC _ (e.symm ⟨g,hg⟩).2)
   have h7:=congrArg (fun x=>(e x:H2 →L[ℂ] H2)) h6
   simpa using h7
  obtain ⟨c,hc⟩:=h2_.1.2 (e T':H2 →L[ℂ] H2) (e T').2 a4
  refine ⟨c,?_⟩
  have a6:e T'=c • (1:N2.toStarSubalgebra):=Subtype.ext hc;have hEq':=congrArg e.symm a6;simp only [StarAlgEquiv.symm_apply_apply,map_smul,map_one] at hEq';exact congrArg Subtype.val hEq'
 have a0:IsFiniteProjection N1 1 := by
  refine ⟨N1.one_mem,IsStarProjection.one _,fun v hvM hvv _=>?_⟩
  let v':N1.toStarSubalgebra:=⟨v,hvM⟩
  have a7:star (e v':H2 →L[ℂ] H2)*(e v':H2 →L[ℂ] H2)=1 := by
   have:star v'*v'=1:=Subtype.ext hvv
   have:=congrArg (fun x=>(e x:H2 →L[ℂ] H2)) this
   simpa [map_star] using this
  have a2:=h2_.2.1.2.2 (e v':H2 →L[ℂ] H2) (e v').2 a7 (by simp)
  have h1:e (v'*star v')=1:=Subtype.ext (by simpa [map_star] using a2)
  have h2:=congrArg e.symm h1;simp only [StarAlgEquiv.symm_apply_apply,map_one] at h2;exact congrArg Subtype.val h2
 have h8:∀ p:H1 →L[ℂ] H1,IsAbelianProjection N1 p -> p=0 := by
  intro p hp;let p':N1.toStarSubalgebra:=⟨p,hp.1⟩
  have a8:IsAbelianProjection N2 (e p':H2 →L[ℂ] H2) := by
   refine ⟨(e p').2,⟨?_,?_⟩,fun a ha b hb=>?_⟩
   · have:p'*p'=p':=Subtype.ext hp.2.1.isIdempotentElem;change (e p':H2 →L[ℂ] H2)*(e p':H2 →L[ℂ] H2)=(e p':H2 →L[ℂ] H2)
     simpa using congrArg (fun x=>(e x:H2 →L[ℂ] H2)) this
   · have:star p'=p':=Subtype.ext hp.2.1.isSelfAdjoint.star_eq;change star (e p':H2 →L[ℂ] H2)=(e p':H2 →L[ℂ] H2)
     simpa [map_star] using congrArg (fun x=>(e x:H2 →L[ℂ] H2)) this
   · let a':=e.symm ⟨a,ha⟩;let b':=e.symm ⟨b,hb⟩
     have h6:(p'*a'*p')*(p'*b'*p')=(p'*b'*p')*(p'*a'*p') :=
      Subtype.ext (hp.2.2 a'.1 a'.2 b'.1 b'.2)
     have h7:=congrArg (fun x=>(e x:H2 →L[ℂ] H2)) h6
     simpa [a',b'] using h7
  have a9:e p'=0:=Subtype.ext (h2_.2.2 _ a8);have a3:=congrArg e.symm a9;simp only [StarAlgEquiv.symm_apply_apply,map_zero] at a3;exact congrArg Subtype.val a3
 exact ⟨h9,a0,h8⟩
end GeneralVN
section TransversalMeasure
variable {d:ℕ} {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace.CountablySeparated Ω]
 {μ:Measure Ω} [IsFiniteMeasure μ]
 [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
 {X0:Set Ω} {r:ℝ}
private lemma j1 (d:ℕ) (r:ℝ):MSt (openCube d r) :=
 MeasurableSet.univ_pi fun _=>measurableSet_Ioo
private lemma q31 (d:ℕ) {r:ℝ} (hr:0 < r):(volume:Measure (Fin d -> ℝ)) (openCube d r)=ENNReal.ofReal (2*r) ^ d := by
 rw [openCube,MeasureTheory.volume_pi_pi];simp only [Real.volume_Ioo,Finset.prod_const,Finset.card_univ,Fintype.card_fin];congr 2;ring
private lemma q68 (d:ℕ) {r:ℝ} (hr:0 < r):(volume:Measure (Fin d -> ℝ)) (openCube d r) ≠ 0 := by
 rw [q31 d hr]
 exact pow_ne_zero d (ofReal_pos.mpr (by linarith)).ne'
private lemma q28 (d:ℕ) {r:ℝ} (hr:0 < r):(volume:Measure (Fin d -> ℝ)) (openCube d r) ≠ ∞ := by
 rw [q31 d hr];exact ENNReal.pow_ne_top ofReal_ne_top
private lemma v0 (hΦ:MEm (flowBoxMap (d:=d) X0 r)) {A:Set X0} (hA:MSt A):transverseMeasure (d:=d) μ X0 r A=(volume (openCube d r))⁻¹*μ (flowBoxMap (d:=d) X0 r '' (A ×ˢ Set.univ)) := by
 rw [transverseMeasure,Measure.smul_apply,smul_eq_mul,map_apply measurable_fst hA,
  comap_apply _ hΦ.injective (fun s hs=>hΦ.measurableSet_image.mpr hs) _
   (hA.preimage measurable_fst)]
 have h6:(Prod.fst ⁻¹' A:Set (X0 × openCube d r))=A ×ˢ Set.univ := by ext ⟨x,b⟩;simp
 rw [h6]
private lemma q1 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)):IsFiniteMeasure (transverseMeasure (d:=d) μ X0 r) := by
 refine ⟨?_⟩
 rw [v0 hΦ mSU]
 exact mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (q68 d hr)))
  (measure_lt_top μ _)
private lemma w6 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):transverseMeasure (d:=d) μ X0 r Set.univ ≠ 0 := by
 rw [v0 hΦ mSU,Set.univ_prod_univ,image_univ];exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (q28 d hr)) hU
private lemma q0 (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):Nonempty X0 := by
 by_contra h
 rw [not_nonempty_iff] at h
 have h0:Set.range (flowBoxMap (d:=d) X0 r)=∅ := by
  ext ω;simp only [Set.mem_range,Set.mem_empty_iff_false,iff_false,not_exists];intro p;exact (IsEmpty.false p.1).elim
 rw [h0,measure_empty] at hU;exact hU rfl
private lemma q22 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) {A:Set X0} (hA:MSt A) {E:Set (Fin d -> ℝ)} (hE:MSt E) (hEsub:E ⊆ openCube d r):μ (flowBoxMap (d:=d) X0 r '' (A ×ˢ {b:openCube d r | b.1 ∈ E}))=transverseMeasure (d:=d) μ X0 r A*volume E := by
 let νA:Measure (Fin d -> ℝ) :=
  ((μ.comap (flowBoxMap (d:=d) X0 r)).restrict (A ×ˢ Set.univ)).map (fun p=>p.2.1)
 have h9:∀ S:Set (Fin d -> ℝ),MSt S →
   νA S=μ (flowBoxMap (d:=d) X0 r '' (A ×ˢ {b:openCube d r | b.1 ∈ S})):=fun S hS=>by
  have a5:Mbl (fun p:X0 × openCube d r=>p.2.1) :=
   measurable_subtype_coe.comp measurable_snd
  rw [map_apply a5 hS,Measure.restrict_apply (hS.preimage a5),
   comap_apply _ hΦ.injective (fun s hs=>hΦ.measurableSet_image.mpr hs) _
    ((hS.preimage a5).inter (hA.prod mSU))]
  congr 2;ext ⟨x,b⟩;simp [and_comm]
 have e6:IsFiniteMeasure νA := by
  refine ⟨?_⟩
  rw [h9 Set.univ mSU];exact measure_lt_top μ _
 have a8:∀ (S:Set (Fin d -> ℝ)) (t:Fin d -> ℝ),
   MSt S -> S ⊆ openCube d r -> (fun x=>t+x) '' S ⊆ openCube d r →
   νA ((fun x=>t+x) '' S)=νA S := by
  intro S t hS hSsub htSsub
  have c5:MSt ((fun x=>t+x) '' S) := by
   have:(fun x=>t+x) '' S=(fun x=>-t+x) ⁻¹' S := by
    ext y;simp only [mem_image,mPI];constructor
    · rintro ⟨x,hx,rfl⟩;simpa using hx
    · intro hy;exact ⟨-t+y,hy,by simp⟩
   rw [this];exact hS.preimage (measurable_const_add (-t))
  rw [h9 _ c5,h9 _ hS]
  have e7:flowBoxMap (d:=d) X0 r '' (A ×ˢ {b:openCube d r | b.1 ∈ (fun x=>t+x) '' S}) =
    (fun ω:Ω=>(-t) +ᵥ ω) ⁻¹' (flowBoxMap (d:=d) X0 r '' (A ×ˢ {b:openCube d r | b.1 ∈ S})) := by
   ext ω;simp only [mem_image,mem_prod,mem_ofPred_eq,mPI]
   constructor
   · rintro ⟨⟨x,b⟩,⟨hx,⟨u,huS,htu⟩⟩,rfl⟩
     refine ⟨⟨x,⟨u,hSsub huS⟩⟩,⟨hx,huS⟩,?_⟩
     change u +ᵥ (x:Ω)=(-t) +ᵥ (b.1 +ᵥ (x:Ω));rw [<- htu,<- add_vadd,neg_add_cancel_left]
   · rintro ⟨⟨x,b⟩,⟨hx,hbS⟩,a9⟩
     refine ⟨⟨x,⟨t+b.1,htSsub ⟨b.1,hbS,rfl⟩⟩⟩,⟨hx,⟨b.1,hbS,rfl⟩⟩,?_⟩
     change (t+b.1) +ᵥ (x:Ω)=ω;rw [add_vadd];have hEq':b.1 +ᵥ (x:Ω)=(-t) +ᵥ ω:=a9
     have:=congrArg (fun z:Ω=>t +ᵥ z) hEq'
     simpa [vadd_neg_vadd] using this
  rw [e7]
  exact VAddInvariantMeasure.measure_preimage_vadd (-t)
   (hΦ.measurableSet_image.mpr (hA.prod (hS.preimage mSC)))
 let s:ℝ:=r / 2;have f5:s=r / 2:=rfl
 have a1:0 < s := by linarith
 let Q:Set (Fin d -> ℝ):=Set.pi Set.univ (fun _:Fin d=>Set.Ico (0:ℝ) s)
 have a2:MSt Q:=MeasurableSet.univ_pi fun _=>measurableSet_Ico
 have b3:Q ⊆ openCube d r:=fun x hx i _=>by
  have b9:0 <= x i /\ x i < s:=hx i trivial
  exact ⟨by linarith [b9.1],by linarith [b9.2]⟩
 let h6 (k:Fin d -> ℤ):(Fin d -> ℝ) -> (Fin d -> ℝ):=fun x i=>(k i:ℝ)*s+x i
 have a3:∀ k,Mbl (h6 k):=fun k =>
  measurable_pi_lambda _ fun i=>measurable_const.add (measurable_pi_apply i)
 let m:Measure (Fin d -> ℝ) :=
  Measure.sum (fun k:Fin d -> ℤ=>(νA.restrict Q).map (h6 k))
 have a4:∀ S:Set (Fin d -> ℝ),MSt S →
   m S=∑' k:Fin d -> ℤ,νA ((h6 k ⁻¹' S) ∩ Q):=fun S hS=>by
  rw [Measure.sum_apply _ hS]
  refine tsum_congr fun k=>?_
  rw [map_apply (a3 k) hS,Measure.restrict_apply (hS.preimage (a3 k))]
 have h7:∀ v:Fin d -> ℝ,
   ∃! j:Fin d -> ℤ,(fun i=>v i - (j i:ℝ)*s) ∈ Q:=fun v=>by
  refine ⟨fun i=>⌊v i / s⌋,fun i _=>?_,fun j hj=>?_⟩
  · constructor
    · have h1:(⌊v i / s⌋:ℝ) <= v i / s:=Int.floor_le (v i / s);have h2:=mul_le_mul_of_nonneg_right h1 a1.le;rw [div_mul_cancel₀ _ a1.ne'] at h2;linarith
    · have h1:v i / s < (⌊v i / s⌋:ℝ)+1:=Int.lt_floor_add_one (v i / s);have h2:=mul_lt_mul_of_pos_right h1 a1;rw [div_mul_cancel₀ _ a1.ne'] at h2;linarith
  · ext i;have d9:=hj i trivial
    have h1:(j i:ℝ) <= v i / s:=(le_div_iff₀ a1).mpr (by linarith [d9.1])
    have h2:v i / s < (j i:ℝ)+1:=(div_lt_iff₀ a1).mpr (by linarith [d9.2])
    exact (Int.floor_eq_iff.mpr ⟨h1,h2⟩).symm
 have f6:Measure.IsAddLeftInvariant m := by
  refine ⟨fun t=>Measure.ext fun S hS=>?_⟩
  rw [map_apply (measurable_const_add t) hS,a4 _ (hS.preimage (measurable_const_add t)),a4 _ hS]
  let E:(Fin d -> ℤ) -> (Fin d -> ℤ) -> Set (Fin d -> ℝ):=fun k j =>
   {x:Fin d -> ℝ | x ∈ Q /\ (fun i=>x i+t i - (j i:ℝ)*s) ∈ Q ∧
    (fun i=>(k i:ℝ)*s+t i+x i) ∈ S}
  have b6:∀ k j,MSt (E k j):=fun k j=>by
   have h1:Mbl (fun x:Fin d -> ℝ=>fun i=>x i+t i - (j i:ℝ)*s) :=
    measurable_pi_lambda _ fun i=>((measurable_pi_apply i).add mCs).sub mCs
   have h2:Mbl (fun x:Fin d -> ℝ=>fun i=>(k i:ℝ)*s+t i+x i) :=
    measurable_pi_lambda _ fun i=>(measurable_const.add mCs).add (measurable_pi_apply i)
   exact a2.inter ((a2.preimage h1).inter (hS.preimage h2))
  have c9:∀ k,Pairwise (Function.onFun Disjoint (E k)):=fun k j₁ j₂ hne=>by
   rw [Function.onFun,Set.disjoint_left];intro x hx₁ hx₂
   apply hne
   obtain ⟨_,_,huniq⟩:=h7 (fun i=>x i+t i)
   exact (huniq j₁ hx₁.2.1).trans (huniq j₂ hx₂.2.1).symm
  have e8:∀ k:Fin d -> ℤ,
    νA ((h6 k ⁻¹' ((t+·) ⁻¹' S)) ∩ Q)=∑' j:Fin d -> ℤ,νA (E k j):=fun k=>by
   have b4:(h6 k ⁻¹' ((t+·) ⁻¹' S)) ∩ Q=⋃ j:Fin d -> ℤ,E k j := by
    ext x;simp only [mem_inter_iff,mPI,mem_iUnion,E,mem_ofPred_eq]
    constructor
    · rintro ⟨hSx,hxQ⟩
      obtain ⟨j,hj,_⟩:=h7 (fun i=>x i+t i)
      refine ⟨j,hxQ,hj,?_⟩
      have a9:(fun i=>(k i:ℝ)*s+t i+x i)=t+h6 k x := by ext i;simp [h6];ring
      rw [a9];exact hSx
    · rintro ⟨j,hxQ,_,hSx⟩
      refine ⟨?_,hxQ⟩
      have a9:t+h6 k x=(fun i=>(k i:ℝ)*s+t i+x i) := by ext i;simp [h6];ring
      rw [a9];exact hSx
   rw [b4,measure_iUnion (c9 k) (b6 k)]
  have c0:∀ k j:Fin d -> ℤ,
    νA (E k j)=νA ((fun x=>(fun i=>t i - (j i:ℝ)*s)+x) '' E k j):=fun k j=>by
   refine (a8 (E k j) (fun i=>t i - (j i:ℝ)*s) (b6 k j)
    (fun x hx=>b3 hx.1) ?_).symm
   rintro _ ⟨x,hx,rfl⟩
   apply b3
   dsimp only
   have a9:(fun i=>t i - (j i:ℝ)*s)+x=fun i=>x i+t i - (j i:ℝ)*s := by ext i;simp;ring
   rw [a9];exact hx.2.1
  let F:(Fin d -> ℤ) -> (Fin d -> ℤ) -> Set (Fin d -> ℝ):=fun k' j =>
   {y:Fin d -> ℝ | y ∈ Q /\ (fun i=>y i - t i+(j i:ℝ)*s) ∈ Q /\ h6 k' y ∈ S}
  have d0:∀ k j:Fin d -> ℤ,
    (fun x=>(fun i=>t i - (j i:ℝ)*s)+x) '' E k j=F (k+j) j:=fun k j=>by
   ext y;simp only [mem_image,E,F,mem_ofPred_eq]
   constructor
   · rintro ⟨x,⟨hxQ,hxtQ,hxS⟩,rfl⟩
     have a6:(fun i=>t i - (j i:ℝ)*s)+x ∈ Q := by
      have:(fun i=>t i - (j i:ℝ)*s)+x=fun i=>x i+t i - (j i:ℝ)*s := by ext i;simp;ring
      rw [this];exact hxtQ
     have d6:(fun i=>((fun i=>t i - (j i:ℝ)*s)+x) i - t i+(j i:ℝ)*s)=x := by ext i;simp only [Pi.add_apply];ring
     have hS':h6 (k+j) ((fun i=>t i - (j i:ℝ)*s)+x) =
       fun i=>(k i:ℝ)*s+t i+x i := by
      ext i;simp only [h6,Pi.add_apply,Int.cast_add];ring
     exact ⟨a6,d6.symm ▸ hxQ,hS'.symm ▸ hxS⟩
   · rintro ⟨a6,hybackQ,hyS⟩
     refine ⟨fun i=>y i - t i+(j i:ℝ)*s,⟨hybackQ,?_,?_⟩,?_⟩
     · have:(fun i=>(y i - t i+(j i:ℝ)*s)+t i - (j i:ℝ)*s)=y := by
        ext i;ring
       rw [this];exact a6
     · have:(fun i=>(k i:ℝ)*s+t i+(y i - t i+(j i:ℝ)*s))=h6 (k+j) y := by
        ext i;simp only [h6,Pi.add_apply,Int.cast_add];ring
       rw [this];exact hyS
     · ext i;simp [Pi.add_apply]
  have d1:∀ k' j,MSt (F k' j):=fun k' j=>by
   have h1:Mbl (fun y:Fin d -> ℝ=>fun i=>y i - t i+(j i:ℝ)*s) :=
    measurable_pi_lambda _ fun i=>((measurable_pi_apply i).sub mCs).add mCs
   exact a2.inter ((a2.preimage h1).inter (hS.preimage (a3 k')))
  have d2:∀ k',Pairwise (Function.onFun Disjoint (F k')):=fun k' j₁ j₂ hne=>by
   rw [Function.onFun,Set.disjoint_left];intro y hy₁ hy₂
   apply hne
   obtain ⟨_,_,huniq⟩:=h7 (fun i=>y i - t i)
   have h1:-j₁=-j₂ := by
    have ha:(fun i=>y i - t i - ((-j₁) i:ℝ)*s) ∈ Q := by convert hy₁.2.1 using 1;ext i;simp only [Pi.neg_apply,Int.cast_neg];ring
    have hb:(fun i=>y i - t i - ((-j₂) i:ℝ)*s) ∈ Q := by convert hy₂.2.1 using 1;ext i;simp only [Pi.neg_apply,Int.cast_neg];ring
    exact (huniq (-j₁) ha).trans (huniq (-j₂) hb).symm
   exact neg_injective h1
  have e9:∀ k':Fin d -> ℤ,
    νA ((h6 k' ⁻¹' S) ∩ Q)=∑' j:Fin d -> ℤ,νA (F k' j):=fun k'=>by
   have b4:(h6 k' ⁻¹' S) ∩ Q=⋃ j:Fin d -> ℤ,F k' j := by
    ext y;simp only [mem_inter_iff,mPI,mem_iUnion,F,mem_ofPred_eq]
    constructor
    · rintro ⟨hyS,a6⟩
      obtain ⟨j₀,hj₀,_⟩:=h7 (fun i=>y i - t i)
      refine ⟨-j₀,a6,?_,hyS⟩
      convert hj₀ using 1;ext i;simp only [Pi.neg_apply,Int.cast_neg];ring
    · rintro ⟨j,a6,_,hyS⟩;exact ⟨hyS,a6⟩
   rw [b4,measure_iUnion (d2 k') (d1 k')]
  calc
    ∑' k:Fin d -> ℤ,νA ((h6 k ⁻¹' ((t+·) ⁻¹' S)) ∩ Q)
       =∑' k:Fin d -> ℤ,∑' j:Fin d -> ℤ,νA (E k j):=tsum_congr e8
    _=∑' k:Fin d -> ℤ,∑' j:Fin d -> ℤ,νA (F (k+j) j) :=
          tsum_congr fun k=>tsum_congr fun j=>(c0 k j).trans (congrArg νA (d0 k j))
    _=∑' j:Fin d -> ℤ,∑' k:Fin d -> ℤ,νA (F (k+j) j):=ENNReal.tsum_comm
    _=∑' j:Fin d -> ℤ,∑' k':Fin d -> ℤ,νA (F k' j) :=
          tsum_congr fun j=>(Equiv.addRight j).tsum_eq (fun k'=>νA (F k' j))
    _=∑' k':Fin d -> ℤ,∑' j:Fin d -> ℤ,νA (F k' j):=ENNReal.tsum_comm
    _=∑' k':Fin d -> ℤ,νA ((h6 k' ⁻¹' S) ∩ Q):=tsum_congr fun k'=>(e9 k').symm
 have f4:IsFiniteMeasureOnCompacts m := by
  refine ⟨fun K hK=>?_⟩
  obtain ⟨R,hR⟩:=hK.isBounded.subset_closedBall (0:Fin d -> ℝ);let N:ℤ:=⌈max R 0 / s⌉+1;let c7:Set (Fin d -> ℤ):={k:Fin d -> ℤ | ∀ i:Fin d,k i ∈ Set.Icc (-N) N}
  have a7:c7.Finite :=
   Set.Finite.pi' fun _=>Set.finite_Icc (-N) N
  have f0:K ⊆ ⋃ k ∈ c7,h6 k '' Q := by
   intro x hx;obtain ⟨k,hkQ,_⟩:=h7 x
   refine Set.mem_biUnion ?_ ⟨fun i=>x i - (k i:ℝ)*s,hkQ,by ext i;simp only [h6];ring⟩
   intro i
   have e0:|x i| <= max R 0 := by
    have h1:dist x 0 <= R:=Metric.mem_closedBall.mp (hR hx);have h2:‖x i‖ <= ‖x‖:=norm_le_pi_norm x i;rw [dist_zero_right] at h1
    have h3:|x i| <= R := by simpa [Real.norm_eq_abs] using h2.trans h1
    exact h3.trans (le_max_left R 0)
   have c1:=hkQ i trivial;have f7:max R 0 / s <= (⌈max R 0 / s⌉:ℝ):=Int.le_ceil _
   have g3:max R 0 <= (⌈max R 0 / s⌉:ℝ)*s := by
    have:=mul_le_mul_of_nonneg_right f7 a1.le
    rwa [div_mul_cancel₀ _ a1.ne'] at this
   have e3:-(N:ℝ) <= (k i:ℝ) := by
    have f8:-max R 0 - s < (k i:ℝ)*s := by
     have:=(abs_le.mp e0).1;linarith [c1.2]
    have:-(N:ℝ)*s < (k i:ℝ)*s := by
     have b7:(N:ℝ)=(⌈max R 0 / s⌉:ℝ)+1 := by push_cast [N];ring
     rw [b7];nlinarith
    nlinarith
   have e4:(k i:ℝ) <= (N:ℝ) := by
    have f8:(k i:ℝ)*s <= max R 0 := by
     have:=(abs_le.mp e0).2;linarith [c1.1]
    have:(k i:ℝ)*s <= (N:ℝ)*s := by
     have b7:(N:ℝ)=(⌈max R 0 / s⌉:ℝ)+1 := by push_cast [N];ring
     rw [b7];nlinarith
    nlinarith
   exact ⟨by exact_mod_cast e3,by exact_mod_cast e4⟩
  have f9:m K <= ∑ k ∈ a7.toFinset,m (h6 k '' Q) := by
   calc
     m K <= m (⋃ k ∈ c7,h6 k '' Q):=measure_mono f0
     _=m (⋃ k ∈ a7.toFinset,h6 k '' Q) := by congr 1;ext x;simp
     _ <= ∑ k ∈ a7.toFinset,m (h6 k '' Q):=measure_biUnion_finset_le _ _
  have c6:∀ k:Fin d -> ℤ,m (h6 k '' Q) < ∞:=fun k=>by
   have d3:MSt (h6 k '' Q) := by
    have:h6 k '' Q=(fun x i=>x i - (k i:ℝ)*s) ⁻¹' Q := by
     ext y;simp only [mem_image,mPI];constructor
     · rintro ⟨x,hx,rfl⟩;convert hx using 1;ext i;simp [h6]
     · intro hy;exact ⟨fun i=>y i - (k i:ℝ)*s,hy,by ext i;simp [h6]⟩
    rw [this]
    exact a2.preimage (measurable_pi_lambda _ fun i=>(measurable_pi_apply i).sub mCs)
   rw [a4 _ d3]
   have b8:∀ j:Fin d -> ℤ,
     νA ((h6 j ⁻¹' (h6 k '' Q)) ∩ Q)=if j=k then νA Q else 0:=fun j=>by
    by_cases hjk:j=k
    · subst hjk;rw [if_pos rfl];congr 1;ext x;simp only [mem_inter_iff,mPI,mem_image,and_iff_right_iff_imp];intro hx;exact ⟨x,hx,rfl⟩
    · rw [if_neg hjk]
      have b5:(h6 j ⁻¹' (h6 k '' Q)) ∩ Q=∅ := by
       ext x;simp only [mem_inter_iff,mPI,mem_image,Set.mem_empty_iff_false,iff_false,not_and];rintro ⟨y,a6,hyx⟩ hxQ
       apply hjk
       obtain ⟨_,_,huniq⟩:=h7 (h6 j x)
       have h1:(fun i=>h6 j x i - (j i:ℝ)*s) ∈ Q := by convert hxQ using 1;ext i;simp [h6]
       have h2:(fun i=>h6 j x i - (k i:ℝ)*s) ∈ Q := by rw [<- hyx];convert a6 using 1;ext i;simp [h6]
       exact (huniq j h1).trans (huniq k h2).symm
      rw [b5,measure_empty]
   simp_rw [b8,tsum_ite_eq];exact measure_lt_top νA Q
  exact lt_of_le_of_lt f9 (ENNReal.sum_lt_top.mpr fun k _=>c6 k)
 have d7:=m.isAddLeftInvariant_eq_smul (volume:Measure (Fin d -> ℝ));let c:ℝ≥0∞:=(Measure.addHaarScalarFactor m (volume:Measure (Fin d -> ℝ)):ℝ≥0∞)
 have d5:∀ S:Set (Fin d -> ℝ),MSt S -> S ⊆ Q -> νA S=c*volume S:=fun S hS hSQ=>by
  have g0:m S=νA S := by
   rw [a4 S hS]
   have b8:∀ k:Fin d -> ℤ,νA ((h6 k ⁻¹' S) ∩ Q)=if k=0 then νA S else 0:=fun k=>by
    by_cases hk:k=0
    · subst hk;rw [if_pos rfl];congr 1;ext x
      have h0:h6 0 x=x := by ext i;simp [h6]
      simp only [mem_inter_iff,mPI,h0]
      exact ⟨fun h=>h.1,fun h=>⟨h,hSQ h⟩⟩
    · rw [if_neg hk]
      have b5:(h6 k ⁻¹' S) ∩ Q=∅ := by
       ext x;simp only [mem_inter_iff,mPI,Set.mem_empty_iff_false,iff_false,not_and];intro hxS hxQ
       apply hk
       obtain ⟨_,_,huniq⟩:=h7 (h6 k x)
       have h1:(fun i=>h6 k x i - (k i:ℝ)*s) ∈ Q := by convert hxQ using 1;ext i;simp [h6]
       have h2:(fun i=>h6 k x i - ((0:Fin d -> ℤ) i:ℝ)*s) ∈ Q := by convert hSQ hxS using 1;ext i;simp
       exact (huniq k h1).trans (huniq 0 h2).symm
      rw [b5,measure_empty]
   simp_rw [b8,tsum_ite_eq]
  rw [<- g0,d7,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
 have b0:∀ S:Set (Fin d -> ℝ),MSt S -> S ⊆ openCube d r →
   νA S=c*volume S:=fun S hS hSsub=>by
  let idx:Set (Fin d -> ℤ):={k:Fin d -> ℤ | ∀ i:Fin d,k i ∈ ({-2,-1,0,1}:Set ℤ)}
  have h8:idx.Finite:=Set.Finite.pi' fun _ =>
   ((Set.finite_singleton (1:ℤ)).insert 0).insert (-1) |>.insert (-2)
  have c2:S=⋃ k ∈ h8.toFinset,S ∩ (h6 k '' Q) := by
   ext x;simp only [mem_iUnion,mem_inter_iff,mem_image,h8.mem_toFinset]
   constructor
   · intro hxS;obtain ⟨k,hkQ,_⟩:=h7 x
     refine ⟨k,fun i=>?_,hxS,fun i=>x i - (k i:ℝ)*s,hkQ,by ext i;simp [h6]⟩
     have b9:=hSsub hxS i trivial;have c1:=hkQ i trivial
     have e3:(-2:ℤ) <= k i := by
      have:(-3:ℝ)*s < (k i:ℝ)*s := by linarith [b9.1,c1.2]
      have:(-3:ℝ) < (k i:ℝ) := by nlinarith
      have:(-3:ℤ) < k i := by exact_mod_cast this
      omega
     have e4:k i <= (1:ℤ) := by
      have:(k i:ℝ)*s < (2:ℝ)*s := by linarith [b9.2,c1.1]
      have:(k i:ℝ) < (2:ℝ) := by nlinarith
      have:k i < (2:ℤ) := by exact_mod_cast this
      omega
     simp only [Set.mem_insert_iff,Set.mem_singleton_iff];omega
   · rintro ⟨_,_,hxS,_⟩;exact hxS
  have c8:Set.PairwiseDisjoint (h8.toFinset:Set (Fin d -> ℤ))
    (fun k=>S ∩ (h6 k '' Q)):=fun k1_ _ k2_ _ hne=>by
   rw [Function.onFun,Set.disjoint_left];rintro x ⟨_,y1,hy₁,rfl⟩ ⟨_,y2,hy₂,a9⟩
   apply hne
   obtain ⟨_,_,huniq⟩:=h7 (h6 k1_ y1)
   have h1:(fun i=>h6 k1_ y1 i - (k1_ i:ℝ)*s) ∈ Q := by convert hy₁ using 1;ext i;simp [h6]
   have h2:(fun i=>h6 k1_ y1 i - (k2_ i:ℝ)*s) ∈ Q := by rw [<- a9];convert hy₂ using 1;ext i;simp [h6]
   exact (huniq k1_ h1).trans (huniq k2_ h2).symm
  have a0:∀ k:Fin d -> ℤ,MSt (S ∩ (h6 k '' Q)):=fun k=>by
   refine hS.inter ?_
   have:h6 k '' Q=(fun x i=>x i - (k i:ℝ)*s) ⁻¹' Q := by
    ext y;simp only [mem_image,mPI];constructor
    · rintro ⟨x,hx,rfl⟩;convert hx using 1;ext i;simp [h6]
    · intro hy;exact ⟨fun i=>y i - (k i:ℝ)*s,hy,by ext i;simp [h6]⟩
   rw [this]
   exact a2.preimage (measurable_pi_lambda _ fun i=>(measurable_pi_apply i).sub mCs)
  have c3:∀ k:Fin d -> ℤ,
    νA (S ∩ (h6 k '' Q))=c*volume (S ∩ (h6 k '' Q)):=fun k=>by
   let t:Fin d -> ℝ:=fun i=>-((k i:ℝ)*s)
   let T:Set (Fin d -> ℝ):=(fun x=>t+x) '' (S ∩ (h6 k '' Q))
   have e5:T ⊆ Q := by
    rintro _ ⟨_,⟨_,y,a6,rfl⟩,rfl⟩
    convert a6 using 1;ext i;simp [t,h6]
   have c4:T=(fun x=>-t+x) ⁻¹' (S ∩ (h6 k '' Q)) := by
    ext y;simp only [T,mem_image,mPI];constructor
    · rintro ⟨x,hx,rfl⟩;simpa using hx
    · intro hy;exact ⟨-t+y,hy,by simp⟩
   have d4:MSt T :=
    c4 ▸ (a0 k).preimage (measurable_const_add (-t))
   have h1:νA T=νA (S ∩ (h6 k '' Q)) :=
    a8 (S ∩ (h6 k '' Q)) t (a0 k)
     (inter_subset_left.trans hSsub) (e5.trans b3)
   have h2:volume T=volume (S ∩ (h6 k '' Q)) := by rw [c4,measure_preimage_add]
   rw [<- h1,d5 T d4 e5,h2]
  calc
    νA S=νA (⋃ k ∈ h8.toFinset,S ∩ (h6 k '' Q)) := by rw [<- c2]
    _=∑ k ∈ h8.toFinset,νA (S ∩ (h6 k '' Q)) :=
          measure_biUnion_finset c8 fun k _=>a0 k
    _=∑ k ∈ h8.toFinset,c*volume (S ∩ (h6 k '' Q)) :=
          Finset.sum_congr rfl fun k _=>c3 k
    _=c*∑ k ∈ h8.toFinset,volume (S ∩ (h6 k '' Q)):=(Finset.mul_sum ..).symm
    _=c*volume (⋃ k ∈ h8.toFinset,S ∩ (h6 k '' Q)) := by
          rw [measure_biUnion_finset c8 fun k _=>a0 k]
    _=c*volume S := by rw [<- c2]
 have d8:c=transverseMeasure (d:=d) μ X0 r A := by
  have h1:=b0 (openCube d r) (j1 d r) Subset.rfl
  have h2:νA (openCube d r)=μ (flowBoxMap (d:=d) X0 r '' (A ×ˢ Set.univ)) := by
   rw [h9 (openCube d r) (j1 d r)]
   have f3:(A ×ˢ {b:openCube d r | b.1 ∈ openCube d r})=A ×ˢ Set.univ := by ext ⟨x,b⟩;simp [b.2]
   rw [f3]
  rw [h2] at h1;rw [v0 hΦ hA,h1,mul_comm c,<- mul_assoc,ENNReal.inv_mul_cancel (q68 d hr) (q28 d hr),one_mul]
 rw [<- h9 E hE,b0 E hE hEsub,d8]
private lemma q92 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)):μ.comap (flowBoxMap (d:=d) X0 r)=(transverseMeasure (d:=d) μ X0 r).prod ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:openCube d r -> Fin d -> ℝ)) := by
 haveI:IsFiniteMeasure (transverseMeasure (d:=d) μ X0 r):=q1 hr hΦ
 have h8:IsFiniteMeasure
   ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:openCube d r -> Fin d -> ℝ)) := by
  refine ⟨?_⟩
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun s hs=>(subtype_coe (j1 d r)).measurableSet_image.mpr hs)
   _ mSU,image_univ,Subtype.range_coe]
  exact lt_top_iff_ne_top.mpr (q28 d hr)
 symm
 refine Measure.prod_eq fun A E hA hE=>?_
 rw [comap_apply _ hΦ.injective (fun s hs=>hΦ.measurableSet_image.mpr hs) _ (hA.prod hE)]
 have h6:MEm (Subtype.val:openCube d r -> Fin d -> ℝ) :=
  subtype_coe (j1 d r)
 rw [comap_apply Subtype.val Subtype.val_injective
  (fun s hs=>h6.measurableSet_image.mpr hs) _ hE]
 have h7:{b:openCube d r | b.1 ∈ (Subtype.val '' E)}=E := by ext b;simp
 have h1:=q22 (μ:=μ) hr hΦ hA (h6.measurableSet_image.mpr hE)
  (fun x ⟨b,_,hb⟩=>hb ▸ b.2)
 rwa [h7] at h1
private lemma q41 [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  {L:ℝ} (hL0:0 < L) (hLr:L <= r) :
  let B0:Set (Fin d -> ℝ):=Set.pi Set.univ (fun _:Fin d=>Set.Ico (0:ℝ) L)
  let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
  μ (⋃ q:Fin d -> ℚ,(fun ω:Ω=>(fun i=>(q i:ℝ)) +ᵥ ω) ⁻¹' U0)ᶜ=0 := by
 intro B0 U0
 have a3:MSt B0:=MeasurableSet.univ_pi fun _=>measurableSet_Ico
 have a4:B0 ⊆ openCube d r:=fun b hb i _=>by
  have a5:=hb i trivial
  exact ⟨by linarith [a5.1],by linarith [a5.2]⟩
 have a7:MSt U0 :=
  hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod (a3.preimage mSC))
 have h6:μ U0 ≠ 0 := by
  rw [q22 hr hΦ mSU a3 a4]
  have a6:volume B0 ≠ 0 := by
   rw [show B0=Set.pi Set.univ (fun _:Fin d=>Set.Ico (0:ℝ) L) from rfl,
    MeasureTheory.volume_pi_pi]
   simp only [Real.volume_Ico,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin];exact pow_ne_zero d (ofReal_pos.mpr hL0).ne'
  exact mul_ne_zero (w6 hr hΦ hU) a6
 let S:Set Ω:=⋃ q:Fin d -> ℚ,(fun ω:Ω=>(fun i=>(q i:ℝ)) +ᵥ ω) ⁻¹' U0
 have a1:MSt S :=
  MeasurableSet.iUnion fun q=>a7.preimage (measurable_const_vadd _)
 have h7:S={ω:Ω | ∃ t:Fin d -> ℝ,∃ x:X0,t +ᵥ (x:Ω)=ω} := by
  ext ω;simp only [S,mem_iUnion,mPI,mem_ofPred_eq]
  constructor
  · rintro ⟨q,⟨⟨x,b⟩,⟨_,_⟩,hEq⟩⟩
    refine ⟨b.1 - (fun i=>(q i:ℝ)),x,?_⟩
    change (b.1 - fun i=>(q i:ℝ)) +ᵥ (x:Ω)=ω
    rw [sub_eq_add_neg,add_comm,add_vadd]
    have h1:b.1 +ᵥ (x:Ω)=(fun i=>(q i:ℝ)) +ᵥ ω:=hEq
    rw [h1,neg_vadd_vadd]
  · rintro ⟨t,x,rfl⟩
    have:∀ i:Fin d,∃ q:ℚ,(q:ℝ)+t i ∈ Set.Ioo (0:ℝ) L:=fun i=>by
     obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show -t i < L - t i by linarith)
     exact ⟨q,by constructor <;> linarith⟩
    choose q hq using this
    have h8:(fun i=>(q i:ℝ)+t i) ∈ B0:=fun i _ =>
     ⟨(hq i).1.le,(hq i).2⟩
    refine ⟨q,⟨x,⟨fun i=>(q i:ℝ)+t i,a4 h8⟩⟩,⟨trivial,h8⟩,?_⟩
    change (fun i=>(q i:ℝ)+t i) +ᵥ (x:Ω)=(fun i=>(q i:ℝ)) +ᵥ (t +ᵥ (x:Ω))
    rw [<- add_vadd];rfl
 have a2:∀ g:Fin d -> ℝ,(fun ω:Ω=>g +ᵥ ω) ⁻¹' S =ᵐ[μ] S:=fun g=>by
  apply Filter.EventuallyEq.of_eq
  ext ω;simp only [h7,mPI,mem_ofPred_eq]
  constructor
  · rintro ⟨t,x,hEq⟩
    refine ⟨(-g)+t,x,?_⟩
    rw [add_vadd,hEq,neg_vadd_vadd]
  · rintro ⟨t,x,rfl⟩;exact ⟨g+t,x,add_vadd g t (x:Ω)⟩
 have h9:=ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G:=Fin d -> ℝ) a1 a2;rw [Filter.eventuallyConst_set'] at h9;rcases h9 with h0 | h1
 · exfalso
   have a8:μ S=0:=ae_eq_empty.mp h0
   have a0:U0 ⊆ S:=Set.subset_iUnion_of_subset (0:Fin d -> ℚ) fun ω hω=>by
    change (fun i:Fin d=>((0:Fin d -> ℚ) i:ℝ)) +ᵥ ω ∈ U0
    have h0:(fun i:Fin d=>((0:Fin d -> ℚ) i:ℝ))=0 := by ext i;simp
    rw [h0,zero_vadd];exact hω
   exact h6 (measure_mono_null a0 a8)
 · exact ae_eq_univ.mp h1
private lemma q51 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) {A B:Set X0} (hA:MSt A) (hB:MSt B) {φ ψ:X0 -> X0} (hφ:Mbl φ) (hψ:Mbl ψ) (hAB:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x /\ (x,φ x) ∈ transversalRel d X0) (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y):MPr φ ((transverseMeasure (d:=d) μ X0 r).restrict A) ((transverseMeasure (d:=d) μ X0 r).restrict B) := by
 classical
 let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 refine ⟨hφ,Measure.ext fun S hS=>?_⟩
 rw [map_apply hφ hS,Measure.restrict_apply (hS.preimage hφ),Measure.restrict_apply hS];let A':Set X0:=φ ⁻¹' S ∩ A;let B':Set X0:=S ∩ B;have hA':MSt A':=(hS.preimage hφ).inter hA;have hB':MSt B':=hS.inter hB
 have f4:φ '' A'=B' := by
  ext y;simp only [A',B',mem_image,mem_inter_iff,mPI]
  constructor
  · rintro ⟨x,⟨hxS,f9⟩,rfl⟩;exact ⟨hxS,(hAB x f9).1⟩
  · rintro ⟨hyS,hyB⟩
    refine ⟨ψ y,⟨?_,(hBA y hyB).1⟩,(hBA y hyB).2⟩
    rw [(hBA y hyB).2];exact hyS
 by_cases hX0:Nonempty X0
 · have:Nonempty X0:=hX0
   have c8:(0:Fin d -> ℝ) ∈ openCube d r:=fun _ _=>⟨neg_lt_zero.mpr hr,hr⟩
   let x₀:X0:=Classical.arbitrary X0;let U:Set Ω:=Set.range (flowBoxMap (d:=d) X0 r);have d4:MSt U:=hΦ.measurableSet_range
   let iF:Ω -> X0 × openCube d r:=fun ω =>
    if h:ω ∈ U then Classical.choose h else (x₀,⟨0,c8⟩)
   have h8:∀ p:X0 × openCube d r,iF (flowBoxMap (d:=d) X0 r p)=p:=fun p=>by
    have a4:flowBoxMap (d:=d) X0 r p ∈ U:=Set.mem_range_self p;simp only [iF,a4,↓reduceDIte];exact hΦ.injective (Classical.choose_spec a4)
   have h9:Mbl iF := by
    intro t ht
    have c3:iF ⁻¹' t =
      (flowBoxMap (d:=d) X0 r '' t) ∪ (if (x₀,⟨0,c8⟩) ∈ t then Uᶜ else ∅) := by
     ext ω
     by_cases hω:ω ∈ U
     · simp only [iF,hω,↓reduceDIte,mPI,mem_union,mem_image]
       have h1:(Classical.choose hω ∈ t) ↔ ∃ p ∈ t,flowBoxMap (d:=d) X0 r p=ω := by
        constructor
        · intro hm;exact ⟨Classical.choose hω,hm,Classical.choose_spec hω⟩
        · rintro ⟨p,hp,rfl⟩;rw [hΦ.injective (Classical.choose_spec hω)];exact hp
       split_ifs <;> simpa [hω] using h1
     · simp only [iF,hω,↓reduceDIte,mPI,mem_union,mem_image]
       have e7:¬ ∃ p ∈ t,flowBoxMap (d:=d) X0 r p=ω:=fun ⟨p,_,hp⟩=>hω ⟨p,hp⟩
       split_ifs with a4 <;> simp [e7,a4,hω]
    rw [c3]
    exact (hΦ.measurableSet_image.mpr ht).union (by split_ifs <;> simp [d4.compl])
   let τ:X0 -> (Fin d -> ℝ):=fun x =>
    if hx:x ∈ A' then Classical.choose (hAB x hx.2).2.2 else 0
   have hτ_spec:∀ x ∈ A',τ x +ᵥ (x:Ω)=(φ x:Ω):=fun x hx=>by
    simp only [τ,hx,↓reduceDIte];exact Classical.choose_spec (hAB x hx.2).2.2
   have hτ_meas:Mbl τ := by
    let C:Set (openCube d r):={b:openCube d r | b.1 ∈ openCube d (r / 2)}
    have d5:MSt C :=
     (j1 d (r / 2)).preimage mSC
    let eQ:ℕ -> (Fin d -> ℝ):=fun n i =>
     ((Classical.choose (exists_surjective_nat (Fin d -> ℚ)) n i:ℚ):ℝ)
    have a0:∀ q:Fin d -> ℚ,∃ n:ℕ,eQ n=fun i=>(q i:ℝ):=fun q=>by
     obtain ⟨n,hn⟩:=Classical.choose_spec (exists_surjective_nat (Fin d -> ℚ)) q
     exact ⟨n,by simp [eQ,hn]⟩
    let G:ℕ -> Set X0:=fun n =>
     A' ∩ {x:X0 | (eQ n +ᵥ (x:Ω)) ∈ flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ C) ∧
      (iF (eQ n +ᵥ (x:Ω))).1=φ x}
    have b4:MSt (Set.diagonal X0) := by
     obtain ⟨g,hg_meas,hg_inj⟩:=MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Ω
     have f5:Set.diagonal X0 =
       (fun p:X0 × X0=>(g p.1.1,g p.2.1)) ⁻¹' Set.diagonal (ℕ -> Bool) := by
      ext ⟨x,y⟩;simp [Set.mem_diagonal_iff,hg_inj.eq_iff,Subtype.ext_iff]
     rw [f5]
     exact measurableSet_diagonal.preimage
      ((hg_meas.comp (measurable_subtype_coe.comp measurable_fst)).prodMk (hg_meas.comp (measurable_subtype_coe.comp measurable_snd)))
    have d6:∀ n,MSt (G n):=fun n=>by
     refine hA'.inter ?_
     have f6:MSt {x:X0 | (eQ n +ᵥ (x:Ω)) ∈ flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ C)} :=
      (hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod d5)).preimage
       ((measurable_const_vadd (eQ n)).comp mSC)
     have f7:MSt {x:X0 | (iF (eQ n +ᵥ (x:Ω))).1=φ x} :=
      b4.preimage
       ((measurable_fst.comp (h9.comp ((measurable_const_vadd (eQ n)).comp mSC))).prodMk hφ)
     exact f6.inter f7
    have c9:∀ n x,x ∈ G n -> τ x=eQ n - (iF (eQ n +ᵥ (x:Ω))).2.1:=fun n x hx=>by
     rcases hx.2.1 with ⟨⟨y,c⟩,⟨_,_⟩,hyc⟩
     have b5:iF (eQ n +ᵥ (x:Ω))=(y,c) := by rw [<- hyc];exact h8 (y,c)
     have e8:y=φ x := by
      have:=hx.2.2;rw [b5] at this;exact this
     have h1:(eQ n - c.1) +ᵥ (x:Ω)=(φ x:Ω) := by
      rw [<- e8,sub_eq_add_neg,add_comm,add_vadd];have hf:flowBoxMap (d:=d) X0 r (y,c)=c.1 +ᵥ (y:Ω):=rfl;rw [<- hyc,hf,neg_vadd_vadd]
     have h2:τ x +ᵥ (x:Ω)=(eQ n - c.1) +ᵥ (x:Ω):=(hτ_spec x hx.1).trans h1.symm
     have h3:(τ x - (eQ n - c.1)) +ᵥ (x:Ω)=(x:Ω) := by rw [sub_eq_add_neg,add_comm,add_vadd,h2,neg_vadd_vadd]
     have h4:τ x - (eQ n - c.1)=0:=hFr _ _ h3;rw [b5];exact sub_eq_zero.mp h4
    have c4:A'=⋃ n:ℕ,G n := by
     ext x;simp only [mem_iUnion]
     constructor
     · intro hxA'
       have:∀ i:Fin d,∃ q:ℚ,((q:ℝ) - τ x i) ∈ Set.Ioo (-(r / 2)) (r / 2):=fun i=>by
        obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show τ x i - r / 2 < τ x i+r / 2 by linarith)
        exact ⟨q,by constructor <;> linarith⟩
       choose q hq using this
       obtain ⟨n,hn⟩:=a0 q
       have a9:(eQ n - τ x) ∈ openCube d (r / 2):=fun i _=>by simpa [hn] using hq i
       have a5:(eQ n - τ x) ∈ openCube d r:=fun i _=>by
        have:=a9 i trivial;exact ⟨by linarith [this.1],by linarith [this.2]⟩
       have d0:flowBoxMap (d:=d) X0 r (φ x,⟨eQ n - τ x,a5⟩)=eQ n +ᵥ (x:Ω) := by
        change (eQ n - τ x) +ᵥ (φ x:Ω)=eQ n +ᵥ (x:Ω);rw [<- hτ_spec x hxA',<- add_vadd,sub_add_cancel]
       refine ⟨n,hxA',⟨(φ x,⟨eQ n - τ x,a5⟩),⟨trivial,a9⟩,d0⟩,?_⟩
       have b5:iF (eQ n +ᵥ (x:Ω))=(φ x,⟨eQ n - τ x,a5⟩) := by rw [<- d0];exact h8 _
       exact congrArg Prod.fst b5
     · rintro ⟨n,hx⟩;exact hx.1
    intro T hT
    have c3:τ ⁻¹' T =
      (⋃ n:ℕ,G n ∩ {x:X0 | eQ n - (iF (eQ n +ᵥ (x:Ω))).2.1 ∈ T}) ∪
      (if (0:Fin d -> ℝ) ∈ T then A'ᶜ else ∅) := by
     ext x
     by_cases hxA':x ∈ A'
     · have f8:∃ n,x ∈ G n:=mem_iUnion.mp (c4 ▸ hxA');simp only [mPI,mem_union,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
       constructor
       · intro hτT;obtain ⟨n,hn⟩:=f8
         exact Or.inl ⟨n,hn,by rwa [<- c9 n x hn]⟩
       · rintro (⟨n,hn,a4⟩ | hbad)
         · rwa [c9 n x hn]
         · split_ifs at hbad <;> simp [hxA'] at hbad
     · simp only [mPI,mem_union,mem_iUnion,mem_inter_iff,
        mem_ofPred_eq,τ,hxA',↓reduceDIte]
       have e9:¬ ∃ n,x ∈ G n /\ eQ n - (iF (eQ n +ᵥ (x:Ω))).2.1 ∈ T:=fun ⟨n,hn,_⟩ =>
        hxA' hn.1
       split_ifs with h0T <;> simp [e9,h0T,hxA']
    rw [c3]
    refine (MeasurableSet.iUnion fun n=>(d6 n).inter ?_).union
     (by split_ifs <;> simp [hA'.compl])
    have hτn_meas:Mbl (fun x:X0=>eQ n - (iF (eQ n +ᵥ (x:Ω))).2.1) :=
     measurable_const.sub (measurable_subtype_coe.comp (measurable_snd.comp (h9.comp ((measurable_const_vadd (eQ n)).comp mSC))))
    exact hT.preimage hτn_meas
   have d1:∀ δ:ℝ,0 < δ -> δ < r / 4 →
     ENNReal.ofReal (r - 2*δ) ^ d*m0 B' <= ENNReal.ofReal r ^ d*m0 A' ∧
     ENNReal.ofReal r ^ d*m0 A' <= ENNReal.ofReal (r+2*δ) ^ d*m0 B' := by
    intro δ hδ0 hδr
    let eQ:ℕ -> (Fin d -> ℝ):=fun n i =>
     ((Classical.choose (exists_surjective_nat (Fin d -> ℚ)) n i:ℚ):ℝ)
    have a0:∀ q:Fin d -> ℚ,∃ n:ℕ,eQ n=fun i=>(q i:ℝ):=fun q=>by
     obtain ⟨n,hn⟩:=Classical.choose_spec (exists_surjective_nat (Fin d -> ℚ)) q
     exact ⟨n,by simp [eQ,hn]⟩
    let P:ℕ -> Set X0:=fun n =>
     A' ∩ {x:X0 | (τ x - eQ n) ∈ openCube d δ}
    have b0:∀ n,MSt (P n):=fun n =>
     hA'.inter ((j1 d δ).preimage (hτ_meas.sub mCs))
    let A_k:ℕ -> Set X0:=fun n=>P n \ ⋃ j < n,P j
    have h6:∀ n,MSt (A_k n):=fun n =>
     (b0 n).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _=>b0 j)
    have a6:Pairwise (Function.onFun Disjoint A_k):=fun m n hmn=>by
     rw [Function.onFun,Set.disjoint_left];intro x hxm hxn;rcases lt_trichotomy m n with hlt | rfl | hgt
     · exact hxn.2 (Set.mem_biUnion hlt hxm.1)
     · exact hmn rfl
     · exact hxm.2 (Set.mem_biUnion hgt hxn.1)
    have a2:A'=⋃ n:ℕ,A_k n := by
     ext x;simp only [mem_iUnion]
     constructor
     · intro hxA'
       have d7:∃ n:ℕ,x ∈ P n := by
        have:∀ i:Fin d,∃ q:ℚ,τ x i - (q:ℝ) ∈ Set.Ioo (-δ) δ:=fun i=>by
         obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show τ x i - δ < τ x i+δ by linarith)
         exact ⟨q,by constructor <;> linarith⟩
        choose q hq using this
        obtain ⟨n,hn⟩:=a0 q
        exact ⟨n,hxA',fun i _=>by simpa [hn] using hq i⟩
       exact ⟨Nat.find d7,Nat.find_spec d7,fun hbad=>by
        rcases Set.mem_iUnion₂.mp hbad with ⟨j,hjn,hjP⟩;exact Nat.find_min d7 hjn hjP⟩
     · rintro ⟨n,hxn⟩;exact hxn.1.1
    let B_k:ℕ -> Set X0:=fun n=>B' ∩ ψ ⁻¹' (A_k n)
    have a1:∀ n,MSt (B_k n):=fun n=>hB'.inter ((h6 n).preimage hψ)
    have c5:Pairwise (Function.onFun Disjoint B_k):=fun m n hmn=>by
     rw [Function.onFun,Set.disjoint_left];intro y hym hyn;exact Set.disjoint_left.mp (a6 hmn) hym.2 hyn.2
    have b7:B'=⋃ n:ℕ,B_k n := by
     ext y;simp only [mem_iUnion,B_k,mem_inter_iff,mPI]
     constructor
     · intro hyB'
       have hψA':ψ y ∈ A' := by
        refine ⟨?_,(hBA y hyB'.2).1⟩
        change φ (ψ y) ∈ S;rw [(hBA y hyB'.2).2];exact hyB'.1
       obtain ⟨n,hn⟩:=mem_iUnion.mp (a2 ▸ hψA');exact ⟨n,hyB',hn⟩
     · rintro ⟨n,hyB',_⟩;exact hyB'
    have b8:∀ n,B_k n=φ '' (A_k n):=fun n=>by
     ext y;simp only [B_k,mem_inter_iff,mPI,mem_image]
     constructor
     · rintro ⟨hyB',hψy⟩;exact ⟨ψ y,hψy,(hBA y hyB'.2).2⟩
     · rintro ⟨x,hx,rfl⟩;have hxA':x ∈ A':=hx.1.1
       exact ⟨⟨hxA'.1,(hAB x hxA'.2).1⟩,by rwa [(hAB x hxA'.2).2.1]⟩
    let d8:=openCube d (r / 2 - δ);let h7:=openCube d (r / 2);let c7:=openCube d (r / 2+δ)
    have c6:d8 ⊆ openCube d r:=fun b hb i _=>by
     have:=hb i trivial;exact ⟨by linarith [this.1],by linarith [this.2]⟩
    have a3:h7 ⊆ openCube d r:=fun b hb i _=>by
     have:=hb i trivial;exact ⟨by linarith [this.1],by linarith [this.2]⟩
    have a7:c7 ⊆ openCube d r:=fun b hb i _=>by
     have:=hb i trivial;exact ⟨by linarith [this.1],by linarith [this.2]⟩
    have b9:∀ n:ℕ,
      ENNReal.ofReal (r - 2*δ) ^ d*m0 (B_k n) <= ENNReal.ofReal r ^ d*m0 (A_k n) ∧
      ENNReal.ofReal r ^ d*m0 (A_k n) <= ENNReal.ofReal (r+2*δ) ^ d*m0 (B_k n):=fun n=>by
     have d9:flowBoxMap (d:=d) X0 r '' (B_k n ×ˢ {b:openCube d r | b.1 ∈ d8}) ⊆
       (fun ω:Ω=>(-eQ n) +ᵥ ω) ⁻¹'
        (flowBoxMap (d:=d) X0 r '' (A_k n ×ˢ {b:openCube d r | b.1 ∈ h7})) := by
      rintro _ ⟨⟨y,b⟩,⟨hyB,hbC⟩,rfl⟩;rw [b8 n] at hyB;rcases hyB with ⟨x,hxAk,rfl⟩;have hτdiff:=hxAk.1.2;let b':Fin d -> ℝ:=b.1+(τ x - eQ n)
      have b3:b' ∈ h7:=fun i _=>by
       have h1:-(r / 2 - δ) < b.1 i /\ b.1 i < r / 2 - δ:=hbC i trivial;have h2:-δ < (τ x - eQ n) i /\ (τ x - eQ n) i < δ:=hτdiff i trivial;change -(r / 2) < b.1 i+(τ x - eQ n) i /\ b.1 i+(τ x - eQ n) i < r / 2
       exact ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩
      refine ⟨(x,⟨b',a3 b3⟩),⟨hxAk,b3⟩,?_⟩
      change b' +ᵥ (x:Ω)=(-eQ n) +ᵥ (b.1 +ᵥ (φ x:Ω));rw [<- hτ_spec x hxAk.1.1,<- add_vadd,<- add_vadd];congr 1;ext i;simp [b'];ring
     have e0:(fun ω:Ω=>(-eQ n) +ᵥ ω) ⁻¹'
        (flowBoxMap (d:=d) X0 r '' (A_k n ×ˢ {b:openCube d r | b.1 ∈ h7})) ⊆
       flowBoxMap (d:=d) X0 r '' (B_k n ×ˢ {b:openCube d r | b.1 ∈ c7}) := by
      rintro ω ⟨⟨x,b⟩,⟨hxAk,hbC⟩,g0⟩;have hτdiff:=hxAk.1.2;let b':Fin d -> ℝ:=b.1 - (τ x - eQ n)
      have c0:b' ∈ c7:=fun i _=>by
       have h1:-(r / 2) < b.1 i /\ b.1 i < r / 2:=hbC i trivial;have h2:-δ < (τ x - eQ n) i /\ (τ x - eQ n) i < δ:=hτdiff i trivial;change -(r / 2+δ) < b.1 i - (τ x - eQ n) i /\ b.1 i - (τ x - eQ n) i < r / 2+δ
       exact ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
      refine ⟨(φ x,⟨b',a7 c0⟩),⟨(b8 n).symm ▸ ⟨x,hxAk,rfl⟩,c0⟩,?_⟩
      change b' +ᵥ (φ x:Ω)=ω;rw [<- hτ_spec x hxAk.1.1,<- add_vadd]
      have h1:b'+τ x=eQ n+b.1 := by ext i;simp [b'];ring
      rw [h1,add_vadd];have hEq':b.1 +ᵥ (x:Ω)=(-eQ n) +ᵥ ω:=g0
      have h2:=congrArg (fun z:Ω=>eQ n +ᵥ z) hEq'
      simpa [vadd_neg_vadd] using h2
     have e3:=q22 (μ:=μ) hr hΦ (a1 n) (j1 d (r / 2 - δ)) c6;have c1:=q22 (μ:=μ) hr hΦ (h6 n) (j1 d (r / 2)) a3;have e4:=q22 (μ:=μ) hr hΦ (a1 n) (j1 d (r / 2+δ)) a7
     have a8:μ ((fun ω:Ω=>(-eQ n) +ᵥ ω) ⁻¹'
       (flowBoxMap (d:=d) X0 r '' (A_k n ×ˢ {b:openCube d r | b.1 ∈ h7}))) =
       μ (flowBoxMap (d:=d) X0 r '' (A_k n ×ˢ {b:openCube d r | b.1 ∈ h7})) :=
      VAddInvariantMeasure.measure_preimage_vadd (μ:=μ) (-eQ n)
       (hΦ.measurableSet_image.mpr ((h6 n).prod ((j1 d (r / 2)).preimage mSC)))
     have h1:=(measure_mono d9).trans_eq a8;have h2:=a8.symm.trans_le (measure_mono e0)
     rw [e3,c1,q31 d (by linarith:0 < r / 2 - δ),
      q31 d (by linarith:0 < r / 2)] at h1
     rw [c1,e4,q31 d (by linarith:0 < r / 2),
      q31 d (by linarith:0 < r / 2+δ)] at h2
     have g3:2*(r / 2 - δ)=r - 2*δ := by ring
     have e6:2*(r / 2)=r := by ring
     have g4:2*(r / 2+δ)=r+2*δ := by ring
     rw [g3,e6,mul_comm (m0 (B_k n)),mul_comm (m0 (A_k n))] at h1;rw [e6,g4,mul_comm (m0 (A_k n)),mul_comm (m0 (B_k n))] at h2;exact ⟨h1,h2⟩
    have hμA':m0 A'=∑' n:ℕ,m0 (A_k n) := by rw [a2,measure_iUnion a6 h6]
    have hμB':m0 B'=∑' n:ℕ,m0 (B_k n) := by rw [b7,measure_iUnion c5 a1]
    rw [hμA',hμB',<- ENNReal.tsum_mul_left,<- ENNReal.tsum_mul_left,<- ENNReal.tsum_mul_left]
    exact ⟨ENNReal.tsum_le_tsum fun n=>(b9 n).1,
     ENNReal.tsum_le_tsum fun n=>(b9 n).2⟩
   have d2:m0 A' ≠ ∞:=measure_ne_top m0 A';have d3:m0 B' ≠ ∞:=measure_ne_top m0 B'
   have e5:(m0 A').toReal=(m0 B').toReal := by
    have g5:r ^ d*(m0 B').toReal <= r ^ d*(m0 A').toReal := by
     have b6:Tendsto (fun n:ℕ=>(r - 2*(r / (5+(n:ℝ)))) ^ d*(m0 B').toReal)
       atTop (𝓝 (r ^ d*(m0 B').toReal)) := by
      have h0:Tendsto (fun n:ℕ=>r / (5+(n:ℝ))) atTop (𝓝 0) :=
       tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop (5:ℝ) tendsto_natCast_atTop_atTop)
      have h1:Tendsto (fun n:ℕ=>r - 2*(r / (5+(n:ℝ)))) atTop (𝓝 r) := by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
      exact (h1.pow d).mul tendsto_const_nhds
     refine le_of_tendsto b6 (Eventually.of_forall fun n=>?_)
     set δ:=r / (5+(n:ℝ))
     have hδ0:0 < δ:=div_pos hr (by positivity)
     have hδr:δ < r / 4 := by
      apply div_lt_div_of_pos_left hr (by norm_num) (by linarith)
     have h1:=(d1 δ hδ0 hδr).1;have c2:=ENNReal.toReal_mono (mul_ne_top (ENNReal.pow_ne_top ofReal_ne_top) d2) h1
     rw [toReal_mul,toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
      toReal_ofReal (show 0 <= r - 2*δ by linarith),toReal_ofReal hr.le] at c2
     exact c2
    have g6:r ^ d*(m0 A').toReal <= r ^ d*(m0 B').toReal := by
     have b6:Tendsto (fun n:ℕ=>(r+2*(r / (5+(n:ℝ)))) ^ d*(m0 B').toReal)
       atTop (𝓝 (r ^ d*(m0 B').toReal)) := by
      have h0:Tendsto (fun n:ℕ=>r / (5+(n:ℝ))) atTop (𝓝 0) :=
       tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop (5:ℝ) tendsto_natCast_atTop_atTop)
      have h1:Tendsto (fun n:ℕ=>r+2*(r / (5+(n:ℝ)))) atTop (𝓝 r) := by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
      exact (h1.pow d).mul tendsto_const_nhds
     refine ge_of_tendsto b6 (Eventually.of_forall fun n=>?_)
     set δ:=r / (5+(n:ℝ))
     have hδ0:0 < δ:=div_pos hr (by positivity)
     have hδr:δ < r / 4 := by
      apply div_lt_div_of_pos_left hr (by norm_num) (by linarith)
     have h2:=(d1 δ hδ0 hδr).2;have c2:=ENNReal.toReal_mono (mul_ne_top (ENNReal.pow_ne_top ofReal_ne_top) d3) h2
     rw [toReal_mul,toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
      toReal_ofReal (show 0 <= r+2*δ by linarith),toReal_ofReal hr.le] at c2
     exact c2
    have g7:0 < r ^ d:=pow_pos hr d;nlinarith
   exact (ENNReal.toReal_eq_toReal_iff' d2 d3).mp e5
 · haveI:IsEmpty X0:=not_nonempty_iff.mp hX0
   change m0 A'=m0 B';have f0:A'=∅:=Set.eq_empty_of_isEmpty A';have f3:B'=∅:=Set.eq_empty_of_isEmpty B';rw [f0,f3]
private lemma q99 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) {E:Set X0} (hE:MSt E) (hsat:∀ x y:X0,x ∈ E -> (x,y) ∈ transversalRel d X0 -> y ∈ E):transverseMeasure (d:=d) μ X0 r E=0 \/ transverseMeasure (d:=d) μ X0 r Eᶜ=0 := by
 let U_E:Set Ω:=flowBoxMap (d:=d) X0 r '' (E ×ˢ Set.univ);have h7:MSt U_E:=hΦ.measurableSet_image.mpr (hE.prod mSU)
 let S:Set Ω:=⋃ q:Fin d -> ℚ,(fun ω:Ω=>(fun i=>(q i:ℝ)) +ᵥ ω) ⁻¹' U_E
 have a0:MSt S :=
  MeasurableSet.iUnion fun q=>h7.preimage (measurable_const_vadd _)
 have h9:S={ω:Ω | ∃ t:Fin d -> ℝ,∃ x:X0,x ∈ E /\ t +ᵥ (x:Ω)=ω} := by
  ext ω;simp only [S,mem_iUnion,mPI,mem_ofPred_eq]
  constructor
  · rintro ⟨q,⟨⟨x,b⟩,⟨hxE,_⟩,hEq⟩⟩
    refine ⟨b.1 - fun i=>(q i:ℝ),x,hxE,?_⟩
    change (b.1 - fun i=>(q i:ℝ)) +ᵥ (x:Ω)=ω
    rw [sub_eq_add_neg,add_comm,add_vadd]
    have h1:b.1 +ᵥ (x:Ω)=(fun i=>(q i:ℝ)) +ᵥ ω:=hEq
    rw [h1,neg_vadd_vadd]
  · rintro ⟨t,x,hxE,rfl⟩
    have:∀ i:Fin d,∃ q:ℚ,(q:ℝ)+t i ∈ Set.Ioo (-r) r:=fun i=>by
     obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show -r - t i < r - t i by linarith)
     exact ⟨q,by constructor <;> linarith⟩
    choose q hq using this
    refine ⟨q,⟨x,⟨fun i=>(q i:ℝ)+t i,fun i _=>hq i⟩⟩,⟨hxE,trivial⟩,?_⟩
    change (fun i=>(q i:ℝ)+t i) +ᵥ (x:Ω)=(fun i=>(q i:ℝ)) +ᵥ (t +ᵥ (x:Ω))
    rw [<- add_vadd];rfl
 have a1:∀ g:Fin d -> ℝ,(fun ω:Ω=>g +ᵥ ω) ⁻¹' S =ᵐ[μ] S:=fun g=>by
  apply Filter.EventuallyEq.of_eq
  ext ω;simp only [h9,mPI,mem_ofPred_eq]
  constructor
  · rintro ⟨t,x,hxE,hEq⟩
    exact ⟨(-g)+t,x,hxE,by rw [add_vadd,hEq,neg_vadd_vadd]⟩
  · rintro ⟨t,x,hxE,rfl⟩;exact ⟨g+t,x,hxE,add_vadd g t (x:Ω)⟩
 have h6:=ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G:=Fin d -> ℝ) a0 a1;rw [Filter.eventuallyConst_set'] at h6;rcases h6 with h0 | h1
 · left
   have a3:μ S=0:=ae_eq_empty.mp h0
   have h8:U_E ⊆ S:=Set.subset_iUnion_of_subset (0:Fin d -> ℚ) fun ω hω=>by
    change (fun i:Fin d=>((0:Fin d -> ℚ) i:ℝ)) +ᵥ ω ∈ U_E
    have h0:(fun i:Fin d=>((0:Fin d -> ℚ) i:ℝ))=0 := by ext i;simp
    rw [h0,zero_vadd];exact hω
   rw [v0 hΦ hE,measure_mono_null h8 a3,mul_zero]
 · right
   have a2:μ Sᶜ=0:=ae_eq_univ.mp h1
   have h8:flowBoxMap (d:=d) X0 r '' (Eᶜ ×ˢ Set.univ) ⊆ Sᶜ := by
    rintro _ ⟨⟨y,b⟩,⟨hyEc,_⟩,rfl⟩ hmemS;rw [h9] at hmemS;rcases hmemS with ⟨t,x,hxE,hEq⟩
    have a4:(x,y) ∈ transversalRel d X0 := by
     refine ⟨(-b.1)+t,?_⟩
     rw [add_vadd,hEq];change (-b.1) +ᵥ (b.1 +ᵥ (y:Ω))=(y:Ω);exact neg_vadd_vadd b.1 (y:Ω)
    exact hyEc (hsat x y hxE a4)
   rw [v0 hΦ hE.compl,measure_mono_null h8 a2,mul_zero]
private lemma q63 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hd:0 < d) (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)):NullSingletonClass (transverseMeasure (d:=d) μ X0 r) := by
 let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have c4:MeasurableSingletonClass Ω :=
  MeasurableSpace.measurableSingletonClass_of_countablySeparated
 have a8:MeasurableSingletonClass X0:=inferInstance
 let v:Fin d -> ℝ:=fun _=>1
 let T:Ω -> Ω:=fun ω=>v +ᵥ ω
 have a9:MPr T μ μ :=
  ⟨measurable_const_vadd v,Measure.ext fun s hs=>by
   rw [map_apply (measurable_const_vadd v) hs];exact VAddInvariantMeasure.measure_preimage_vadd v hs⟩
 have a3:Conservative T μ:=a9.conservative;let U:Set Ω:=Set.range (flowBoxMap (d:=d) X0 r);have a4:MSt U:=hΦ.measurableSet_range
 have a0:∀ᵐ ω ∂μ,ω ∈ U -> ∃ᶠ n:ℕ in atTop,T^[n] ω ∈ U :=
  a3.ae_mem_imp_frequently_image_mem a4.nullMeasurableSet
 have c5:∀ (n:ℕ) (ω:Ω),T^[n] ω=(n • v) +ᵥ ω:=fun n ω=>by
  induction n with
  | zero=>simp [T]
  | succ k ih =>
   rw [Function.iterate_succ_apply',ih,show (k+1) • v=v+k • v by rw [add_smul,one_smul,add_comm],
    add_vadd]
 refine ⟨fun x₀=>?_⟩
 by_contra hx₀
 let Ux₀:Set Ω:=flowBoxMap (d:=d) X0 r '' ({x₀} ×ˢ Set.univ)
 have a7:MSt Ux₀ :=
  hΦ.measurableSet_image.mpr ((MeasurableSet.singleton x₀).prod mSU)
 have h7:μ Ux₀ ≠ 0 := by
  intro h0
  apply hx₀
  rw [v0 hΦ (MeasurableSet.singleton x₀),h0,mul_zero]
 have a5:∃ ω ∈ Ux₀,∃ᶠ n:ℕ in atTop,T^[n] ω ∈ U := by
  by_contra! hnone
  have b8:Ux₀ ⊆ {ω:Ω | ¬ (ω ∈ U -> ∃ᶠ n:ℕ in atTop,T^[n] ω ∈ U)} := by
   intro ω hω a0ω;rcases hω with ⟨p,hp,rfl⟩;exact (Filter.not_frequently.mpr (hnone _ ⟨p,hp,rfl⟩)) (a0ω (Set.mem_range_self p))
  exact h7 (measure_mono_null b8 (ae_iff.mp a0))
 obtain ⟨_,⟨⟨x',b₀⟩,⟨hx'eq,_⟩,rfl⟩,hfreq⟩:=a5;have hx':x'=x₀:=hx'eq;subst x'
 have a1:{y:X0 | (x₀,y) ∈ transversalRel d X0}.Infinite := by
  intro hfin
  have a2:{n:ℕ | T^[n] (b₀.1 +ᵥ (x₀:Ω)) ∈ U}.Infinite :=
   Nat.frequently_atTop_iff_infinite.mp hfreq
  have b9:∀ n ∈ {n:ℕ | T^[n] (b₀.1 +ᵥ (x₀:Ω)) ∈ U},
    ∃ y:X0,∃ b:openCube d r,((n • v)+b₀.1 - b.1) +ᵥ (x₀:Ω)=(y:Ω) := by
   intro n hn;dsimp only [mem_ofPred_eq] at hn;rw [c5] at hn;rcases hn with ⟨⟨y,b⟩,a6⟩
   refine ⟨y,b,?_⟩
   change ((n • v)+b₀.1 - b.1) +ᵥ (x₀:Ω)=(y:Ω);rw [sub_eq_add_neg,add_comm,add_vadd,add_vadd];have h1:b.1 +ᵥ (y:Ω)=(n • v) +ᵥ (b₀.1 +ᵥ (x₀:Ω)):=a6;rw [<- h1,neg_vadd_vadd]
  choose yF bF hEqF using b9
  let f:{n:ℕ | T^[n] (b₀.1 +ᵥ (x₀:Ω)) ∈ U} -> X0:=fun n=>yF n.1 n.2
  have h8:∀ n,f n ∈ {y:X0 | (x₀,y) ∈ transversalRel d X0}:=fun n =>
   ⟨(n.1 • v)+b₀.1 - (bF n.1 n.2).1,hEqF n.1 n.2⟩
  haveI:Infinite {n:ℕ | T^[n] (b₀.1 +ᵥ (x₀:Ω)) ∈ U}:=a2.to_subtype
  haveI:Finite {y:X0 | (x₀,y) ∈ transversalRel d X0}:=hfin.to_subtype
  obtain ⟨y,b0⟩:=Finite.exists_infinite_fiber
   (fun n:{n:ℕ | T^[n] (b₀.1 +ᵥ (x₀:Ω)) ∈ U} =>
    (⟨f n,h8 n⟩:{y:X0 | (x₀,y) ∈ transversalRel d X0}))
  have hyinf':((fun n:{n:ℕ | T^[n] (b₀.1 +ᵥ (x₀:Ω)) ∈ U} =>
    (⟨f n,h8 n⟩:{y:X0 | (x₀,y) ∈ transversalRel d X0})) ⁻¹' {y}).Infinite :=
   Set.infinite_coe_iff.mp b0
  let S_y:Set ℕ:={n:ℕ | ∃ h:T^[n] (b₀.1 +ᵥ (x₀:Ω)) ∈ U,yF n h=y.1}
  have h6:S_y.Infinite := by
   intro hSy_fin
   apply hyinf'
   refine (hSy_fin.preimage (Subtype.val_injective.injOn)).subset ?_
   rintro ⟨n,hn⟩ hmem;simp only [mPI,Set.mem_singleton_iff] at hmem;exact ⟨hn,congrArg Subtype.val hmem⟩
  obtain ⟨n1,hn₁⟩:=h6.nonempty;obtain ⟨n2,hn₂,hgt⟩:=h6.exists_gt (n1+⌈2*r⌉₊+1);rcases hn₁ with ⟨h1,hy1⟩;rcases hn₂ with ⟨h2,hy2⟩
  have hvEq':((n1 • v)+b₀.1 - (bF n1 h1).1) +ᵥ (x₀:Ω) =
    ((n2 • v)+b₀.1 - (bF n2 h2).1) +ᵥ (x₀:Ω) :=
   (hEqF n1 h1).trans ((congrArg Subtype.val (hy1.trans hy2.symm)).trans (hEqF n2 h2).symm)
  have htEq':(n1 • v)+b₀.1 - (bF n1 h1).1=(n2 • v)+b₀.1 - (bF n2 h2).1 := by
   have h0:(((n1 • v)+b₀.1 - (bF n1 h1).1) -
     ((n2 • v)+b₀.1 - (bF n2 h2).1)) +ᵥ (x₀:Ω)=(x₀:Ω) := by
    rw [sub_eq_add_neg,add_comm,add_vadd,hvEq',neg_vadd_vadd]
   exact sub_eq_zero.mp (hFr _ _ h0)
  have h9:=congrFun htEq' ⟨0,hd⟩;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul] at h9;change (n1:ℝ)*1+b₀.1 ⟨0,hd⟩ - (bF n1 h1).1 ⟨0,hd⟩=(n2:ℝ)*1+b₀.1 ⟨0,hd⟩ - (bF n2 h2).1 ⟨0,hd⟩ at h9;have b6:-r < (bF n1 h1).1 ⟨0,hd⟩ /\ (bF n1 h1).1 ⟨0,hd⟩ < r:=(bF n1 h1).2 ⟨0,hd⟩ trivial;have b7:-r < (bF n2 h2).1 ⟨0,hd⟩ /\ (bF n2 h2).1 ⟨0,hd⟩ < r:=(bF n2 h2).2 ⟨0,hd⟩ trivial;have c8:2*r <= (⌈2*r⌉₊:ℝ):=Nat.le_ceil (2*r)
  have c9:(n1:ℝ)+(⌈2*r⌉₊:ℝ)+1 < (n2:ℝ) := by exact_mod_cast hgt
  linarith [b6.1,b6.2,b7.1,b7.2]
 have b3:∀ y ∈ {y:X0 | (x₀,y) ∈ transversalRel d X0},m0 {y}=m0 {x₀} := by
  intro y ⟨t,ht⟩;rw [v0 hΦ (MeasurableSet.singleton y),v0 hΦ (MeasurableSet.singleton x₀)];congr 1
  have c0:flowBoxMap (d:=d) X0 r '' ({y} ×ˢ Set.univ) =
    (fun ω:Ω=>(-t) +ᵥ ω) ⁻¹' (flowBoxMap (d:=d) X0 r '' ({x₀} ×ˢ Set.univ)) := by
   ext ω;simp only [mem_image,mem_prod,Set.mem_singleton_iff,mem_univ,and_true,mPI]
   constructor
   · rintro ⟨⟨z,b⟩,hzy,rfl⟩;subst hzy
     refine ⟨⟨x₀,b⟩,rfl,?_⟩
     change b.1 +ᵥ (x₀:Ω)=(-t) +ᵥ (b.1 +ᵥ (z:Ω));rw [<- ht,<- add_vadd,<- add_vadd,add_comm (-t),add_assoc,neg_add_cancel,add_zero]
   · rintro ⟨⟨z,b⟩,hzx,a6⟩;subst hzx
     refine ⟨⟨y,b⟩,rfl,?_⟩
     change b.1 +ᵥ (y:Ω)=ω;rw [<- ht,<- add_vadd,add_comm b.1 t,add_vadd];have hEq':b.1 +ᵥ (z:Ω)=(-t) +ᵥ ω:=a6
     have:=congrArg (fun u:Ω=>t +ᵥ u) hEq'
     simpa [vadd_neg_vadd] using this
  rw [c0]
  exact VAddInvariantMeasure.measure_preimage_vadd (μ:=μ) (-t)
   (hΦ.measurableSet_image.mpr ((MeasurableSet.singleton x₀).prod mSU))
 have b4:0 < (m0 {x₀}).toReal:=ENNReal.toReal_pos hx₀ (measure_ne_top m0 _);let N:ℕ:=⌈(m0 Set.univ).toReal / (m0 {x₀}).toReal⌉₊+1;obtain ⟨F,hFsub,hFcard⟩:=a1.exists_subset_card_eq N
 have b5:m0 (F:Set X0)=(N:ℝ≥0∞)*m0 {x₀} := by
  have c6:(F:Set X0)=⋃ y ∈ F,({y}:Set X0) := by
   ext z
   constructor
   · intro hz;exact Set.mem_biUnion hz rfl
   · intro hz;rcases Set.mem_iUnion₂.mp hz with ⟨y,hy,rfl⟩;exact hy
  rw [c6,measure_biUnion_finset]
  · have c1:∑ y ∈ F,m0 {y}=∑ _y ∈ F,m0 {x₀} :=
     Finset.sum_congr rfl fun y hy=>b3 y (hFsub hy)
    rw [c1,Finset.sum_const,hFcard,nsmul_eq_mul]
  · intro y1 _ y2 _ hne;exact Set.disjoint_singleton.mpr hne
  · intro y _;exact MeasurableSet.singleton y
 have c7:(N:ℝ≥0∞)*m0 {x₀} <= m0 Set.univ:=b5 ▸ measure_mono (Set.subset_univ _);have c2:=ENNReal.toReal_mono (measure_ne_top m0 Set.univ) c7;rw [toReal_mul,ENNReal.toReal_natCast] at c2
 have c3:(m0 Set.univ).toReal / (m0 {x₀}).toReal < (N:ℝ) := by
  have h1:=Nat.le_ceil ((m0 Set.univ).toReal / (m0 {x₀}).toReal)
  have h2:(N:ℝ)=(⌈(m0 Set.univ).toReal / (m0 {x₀}).toReal⌉₊:ℝ)+1 := by push_cast [N];ring
  linarith
 have:=(div_lt_iff₀ b4).mp c3;linarith
private lemma q72 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hd:0 < d) (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):∀ ε:ℝ,0 < ε → ∃ A:Set X0,MSt A ∧ 0 < transverseMeasure (d:=d) μ X0 r A ∧ transverseMeasure (d:=d) μ X0 r A < ENNReal.ofReal ε := by
 let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 haveI:NullSingletonClass m0:=q63 hd hFr hr hΦ
 have a4:∀ A:Set X0,MSt A -> 0 < m0 A →
   ∃ B:Set X0,MSt B /\ B ⊆ A /\ 0 < m0 B /\ m0 B <= m0 A / 2 := by
  intro A hA hApos;obtain ⟨S,hSct,hSmeas,hSsep⟩:=(MeasurableSpace.countablySeparated_def.mp (inferInstance:MeasurableSpace.CountablySeparated Ω))
  have b4:∃ s ∈ S,0 < m0 (A ∩ (Subtype.val ⁻¹' s)) /\ 0 < m0 (A \ (Subtype.val ⁻¹' s)) := by
   by_contra! hall
   let T:S -> Set X0:=fun s =>
    if m0 (A ∩ (Subtype.val ⁻¹' s.1))=0 then (Subtype.val ⁻¹' s.1)ᶜ else Subtype.val ⁻¹' s.1
   have a2:∀ s:S,m0 (A \ T s)=0:=fun s=>by
    by_cases h0:m0 (A ∩ (Subtype.val ⁻¹' s.1))=0
    · simp only [T,h0,↓reduceIte]
      have:A \ (Subtype.val ⁻¹' s.1)ᶜ=A ∩ (Subtype.val ⁻¹' s.1) := by ext x;simp
      rw [this];exact h0
    · simp only [T,h0,↓reduceIte];exact le_antisymm (hall s.1 s.2 (pos_iff_ne_zero.mpr h0)) zero_le'
   let A₀:Set X0:=A ∩ ⋂ s:S,T s
   have b0:A₀.Subsingleton := by
    intro x hx y hy
    apply Subtype.ext
    apply hSsep x.1 trivial y.1 trivial
    intro s hs;have h9:=Set.mem_iInter.mp hx.2 ⟨s,hs⟩;have a0:=Set.mem_iInter.mp hy.2 ⟨s,hs⟩
    by_cases h0:m0 (A ∩ (Subtype.val ⁻¹' s))=0
    · simp only [T,h0,↓reduceIte,Set.mem_compl_iff,mPI] at h9 a0;exact iff_of_false h9 a0
    · simp only [T,h0,↓reduceIte,mPI] at h9 a0;exact iff_of_true h9 a0
   have h6:m0 A₀=0:=b0.measure_zero m0
   have a7:A \ A₀=⋃ s:S,A \ T s := by
    ext x;simp only [A₀,Set.mem_diff,mem_inter_iff,Set.mem_iInter,mem_iUnion,not_and,not_forall]
    constructor
    · rintro ⟨hxA,hnot⟩;obtain ⟨s,hs⟩:=hnot hxA;exact ⟨s,hxA,hs⟩
    · rintro ⟨s,hxA,hs⟩;exact ⟨hxA,fun _=>⟨s,hs⟩⟩
   haveI:Countable S:=hSct.to_subtype
   have h7:m0 (A \ A₀)=0 := by
    rw [a7,measure_iUnion_null_iff];exact a2
   have a3:m0 A=0 := by
    have a1:m0 A <= m0 A₀+m0 (A \ A₀) := by
     calc
       m0 A <= m0 (A₀ ∪ (A \ A₀)):=measure_mono fun x hx=>by
         by_cases h:x ∈ A₀ <;> simp [hx,h]
       _ <= m0 A₀+m0 (A \ A₀):=measure_union_le _ _
    rw [h6,h7,add_zero] at a1;exact le_antisymm a1 zero_le'
   exact hApos.ne' a3
  obtain ⟨s,hsS,h1,h2⟩:=b4;have a5:MSt (Subtype.val ⁻¹' s:Set X0):=(hSmeas s hsS).preimage mSC
  have a8:Disjoint (A ∩ (Subtype.val ⁻¹' s)) (A \ (Subtype.val ⁻¹' s)) :=
   Set.disjoint_left.mpr fun x h1 h2=>h2.2 h1.2
  have a6:m0 (A ∩ (Subtype.val ⁻¹' s))+m0 (A \ (Subtype.val ⁻¹' s))=m0 A := by
   rw [<- measure_union a8 (hA.diff a5)];congr 1;ext x;by_cases h:x ∈ Subtype.val ⁻¹' s <;> simp [h]
  rcases le_total (m0 (A ∩ (Subtype.val ⁻¹' s))) (m0 (A \ (Subtype.val ⁻¹' s))) with a1 | a1
  · refine ⟨A ∩ (Subtype.val ⁻¹' s),hA.inter a5,inter_subset_left,h1,?_⟩
    have h8:m0 (A ∩ (Subtype.val ⁻¹' s))*2 <= m0 A := by rw [mul_two,<- a6];gcongr
    exact ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ofNat_ne_top) |>.mpr h8
  · refine ⟨A \ (Subtype.val ⁻¹' s),hA.diff a5,Set.diff_subset,h2,?_⟩
    have h8:m0 (A \ (Subtype.val ⁻¹' s))*2 <= m0 A := by rw [mul_two,<- a6];gcongr
    exact ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ofNat_ne_top) |>.mpr h8
 have a9:∀ n:ℕ,∃ A:Set X0,MSt A /\ 0 < m0 A /\ m0 A <= m0 Set.univ / 2 ^ n := by
  intro n
  induction n with
  | zero =>
   exact ⟨Set.univ,mSU,pos_iff_ne_zero.mpr (w6 hr hΦ hU),
    by simp⟩
  | succ k ih =>
   obtain ⟨A,hA,hApos,hAle⟩:=ih;obtain ⟨B,hB,_,hBpos,hBle⟩:=a4 A hA hApos
   refine ⟨B,hB,hBpos,hBle.trans ?_⟩
   rw [ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul,pow_succ,ENNReal.mul_inv (Or.inr ofNat_ne_top) (Or.inr two_ne_zero)]
   calc
     (2:ℝ≥0∞)⁻¹*m0 A <= (2:ℝ≥0∞)⁻¹*((2 ^ k)⁻¹*m0 Set.univ) := by
       gcongr
       simpa only [ENNReal.div_eq_inv_mul] using hAle
     _=(2 ^ k)⁻¹*(2:ℝ≥0∞)⁻¹*m0 Set.univ := by ring
 intro ε hε
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (div_pos hε (ENNReal.toReal_pos (w6 hr hΦ hU) (measure_ne_top m0 Set.univ)))
  (show (1 / 2:ℝ) < 1 by norm_num)
 obtain ⟨A,hA,hApos,hAle⟩:=a9 n
 refine ⟨A,hA,hApos,lt_of_le_of_lt hAle ?_⟩
 have b3:(m0 Set.univ / 2 ^ n).toReal < ε := by
  rw [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat]
  have h1:(1 / 2:ℝ) ^ n=(2 ^ n:ℝ)⁻¹ := by simp [one_div,inv_pow]
  rw [h1] at hn
  have h2:=(lt_div_iff₀ (ENNReal.toReal_pos (w6 hr hΦ hU)
   (measure_ne_top m0 Set.univ))).mp hn
  simpa [div_eq_mul_inv,mul_comm] using h2
 have b5:m0 Set.univ / 2 ^ n ≠ ∞ :=
  ENNReal.div_ne_top (measure_ne_top m0 Set.univ) (pow_ne_zero n two_ne_zero)
 rw [<- ENNReal.ofReal_toReal b5];exact ENNReal.ofReal_lt_ofReal_iff hε |>.mpr b3
private structure k8 (d:ℕ) {Ω:Type} [MeasurableSpace Ω]
  [MeasurableSpace.CountablySeparated Ω]
  (μ:Measure Ω) [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
  (X0:Set Ω) (r:ℝ) (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r)) where
 E:ℕ -> Set X0
 F:ℕ -> Set X0
 φ:ℕ -> X0 -> X0
 ψ:ℕ -> X0 -> X0
 τ:ℕ -> X0 -> (Fin d -> ℝ)
 hE_meas:∀ n,MSt (E n)
 hF_meas:∀ n,MSt (F n)
 hφ_meas:∀ n,Mbl (φ n)
 hψ_meas:∀ n,Mbl (ψ n)
 hτ_meas:∀ n,Mbl (τ n)
 hEF:∀ n,∀ x ∈ E n,φ n x ∈ F n /\ ψ n (φ n x)=x /\ τ n x +ᵥ (x:Ω)=(φ n x:Ω)
 hFE:∀ n,∀ y ∈ F n,ψ n y ∈ E n /\ φ n (ψ n y)=y
 hmp_φ:∀ n,MPr (φ n)
  ((transverseMeasure (d:=d) μ X0 r).restrict (E n))
  ((transverseMeasure (d:=d) μ X0 r).restrict (F n))
 hmp_ψ:∀ n,MPr (ψ n)
  ((transverseMeasure (d:=d) μ X0 r).restrict (F n))
  ((transverseMeasure (d:=d) μ X0 r).restrict (E n))
 hcover:∀ x y:X0,(x,y) ∈ transversalRel d X0 ↔ ∃ n:ℕ,x ∈ E n /\ φ n x=y
 huniq:∀ n1 n2 x,x ∈ E n1 -> x ∈ E n2 -> φ n1 x=φ n2 x -> n1=n2
private lemma q8 (X0:Set Ω):MSt (Set.diagonal X0) := by
 obtain ⟨g,hg_meas,hg_inj⟩:=MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Ω
 have h6:Set.diagonal X0 =
   (fun p:X0 × X0=>(g p.1.1,g p.2.1)) ⁻¹' Set.diagonal (ℕ -> Bool) := by
  ext ⟨x,y⟩;simp [Set.mem_diagonal_iff,hg_inj.eq_iff,Subtype.ext_iff]
 rw [h6]
 exact measurableSet_diagonal.preimage
  ((hg_meas.comp (measurable_subtype_coe.comp measurable_fst)).prodMk (hg_meas.comp (measurable_subtype_coe.comp measurable_snd)))
private lemma w2 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hX0:Nonempty X0):Nonempty (k8 d μ X0 r hr hΦ) := by
 classical
 have:Nonempty X0:=hX0
 have c1:(0:Fin d -> ℝ) ∈ openCube d r:=fun _ _=>⟨neg_lt_zero.mpr hr,hr⟩
 let x₀:X0:=Classical.arbitrary X0;let C:Set (openCube d r):={b:openCube d r | b.1 ∈ openCube d (r / 2)}
 have a9:MSt C :=
  (j1 d (r / 2)).preimage mSC
 have b6:MSt (flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ C)) :=
  hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod a9)
 let eQ:ℕ -> (Fin d -> ℝ):=fun n i =>
  ((Classical.choose (exists_surjective_nat (Fin d -> ℚ)) n i:ℚ):ℝ)
 have b8:∀ q:Fin d -> ℚ,∃ n:ℕ,eQ n=fun i=>(q i:ℝ):=fun q=>by
  obtain ⟨n,hn⟩:=Classical.choose_spec (exists_surjective_nat (Fin d -> ℚ)) q
  exact ⟨n,by simp [eQ,hn]⟩
 let U:Set Ω:=Set.range (flowBoxMap (d:=d) X0 r);have c3:MSt U:=hΦ.measurableSet_range
 let iF:Ω -> X0 × openCube d r:=fun ω =>
  if h:ω ∈ U then Classical.choose h else (x₀,⟨0,c1⟩)
 have h6:∀ p:X0 × openCube d r,iF (flowBoxMap (d:=d) X0 r p)=p:=fun p=>by
  have b5:flowBoxMap (d:=d) X0 r p ∈ U:=Set.mem_range_self p;simp only [iF,b5,↓reduceDIte];exact hΦ.injective (Classical.choose_spec b5)
 have h9:Mbl iF := by
  intro t ht
  have d2:iF ⁻¹' t =
    (flowBoxMap (d:=d) X0 r '' t) ∪ (if (x₀,⟨0,c1⟩) ∈ t then Uᶜ else ∅) := by
   ext ω
   by_cases hω:ω ∈ U
   · simp only [iF,hω,↓reduceDIte,mPI,mem_union,mem_image]
     have h1:(Classical.choose hω ∈ t) ↔ ∃ p ∈ t,flowBoxMap (d:=d) X0 r p=ω := by
      constructor
      · intro hm;exact ⟨Classical.choose hω,hm,Classical.choose_spec hω⟩
      · rintro ⟨p,hp,rfl⟩;rw [hΦ.injective (Classical.choose_spec hω)];exact hp
     split_ifs <;> simpa [hω] using h1
   · simp only [iF,hω,↓reduceDIte,mPI,mem_union,mem_image]
     have d3:¬ ∃ p ∈ t,flowBoxMap (d:=d) X0 r p=ω:=fun ⟨p,_,hp⟩=>hω ⟨p,hp⟩
     split_ifs with b5 <;> simp [d3,b5,hω]
  rw [d2]
  exact (hΦ.measurableSet_image.mpr ht).union (by split_ifs <;> simp [c3.compl])
 let D:ℕ -> Set X0:=fun n =>
  {x:X0 | (eQ n +ᵥ (x:Ω)) ∈ flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ C)}
 have a4:∀ n,MSt (D n):=fun n =>
  b6.preimage ((measurable_const_vadd (eQ n)).comp mSC)
 let φ:ℕ -> X0 -> X0:=fun n x=>(iF (eQ n +ᵥ (x:Ω))).1
 have h8:∀ n,Mbl (φ n):=fun n =>
  measurable_fst.comp (h9.comp ((measurable_const_vadd (eQ n)).comp mSC))
 let ψ:ℕ -> X0 -> X0:=fun n y=>(iF ((-eQ n) +ᵥ (y:Ω))).1
 have a2:∀ n,Mbl (ψ n):=fun n =>
  measurable_fst.comp (h9.comp ((measurable_const_vadd (-eQ n)).comp mSC))
 let τ:ℕ -> X0 -> (Fin d -> ℝ):=fun n x=>eQ n - (iF (eQ n +ᵥ (x:Ω))).2.1
 have hτ_meas:∀ n,Mbl (τ n):=fun n =>
  measurable_const.sub (measurable_subtype_coe.comp (measurable_snd.comp (h9.comp ((measurable_const_vadd (eQ n)).comp mSC))))
 have d0:MSt (Set.diagonal X0):=q8 X0
 let E:ℕ -> Set X0:=fun n =>
  D n \ ⋃ j < n,(D n ∩ D j ∩ {x:X0 | φ n x=φ j x})
 have a1:∀ n,MSt (E n):=fun n =>
  (a4 n).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ =>
   ((a4 n).inter (a4 j)).inter (d0.preimage ((h8 n).prodMk (h8 j))))
 let F:ℕ -> Set X0:=fun n =>
  {y:X0 | ((-eQ n) +ᵥ (y:Ω)) ∈ flowBoxMap (d:=d) X0 r '' (E n ×ˢ C)}
 have a5:∀ n,MSt (F n):=fun n =>
  (hΦ.measurableSet_image.mpr ((a1 n).prod a9)).preimage
   ((measurable_const_vadd (-eQ n)).comp mSC)
 have a6:∀ n,∀ x ∈ E n,φ n x ∈ F n /\ ψ n (φ n x)=x /\ τ n x +ᵥ (x:Ω)=(φ n x:Ω) := by
  intro n x hx;rcases hx.1 with ⟨⟨y,c⟩,⟨_,hcC⟩,hyc⟩
  have c4:iF (eQ n +ᵥ (x:Ω))=(y,c) := by rw [<- hyc];exact h6 (y,c)
  have b9:φ n x=y:=congrArg Prod.fst c4
  have hτx:τ n x=eQ n - c.1 := by simp [τ,c4]
  have b0:-c.1 ∈ openCube d (r / 2):=fun i _=>by
   have a7:-(r / 2) < c.1 i /\ c.1 i < r / 2:=hcC i trivial;change -(r / 2) < -c.1 i /\ -c.1 i < r / 2
   exact ⟨by linarith [a7.2],by linarith [a7.1]⟩
  have h7:-c.1 ∈ openCube d r:=fun i _=>by
   have a7:-(r / 2) < -c.1 i /\ -c.1 i < r / 2:=b0 i trivial;change -r < -c.1 i /\ -c.1 i < r
   exact ⟨by linarith [a7.1],by linarith [a7.2]⟩
  have a3:flowBoxMap (d:=d) X0 r (x,⟨-c.1,h7⟩)=(-eQ n) +ᵥ (y:Ω) := by
   change (-c.1) +ᵥ (x:Ω)=(-eQ n) +ᵥ (y:Ω);have h1:c.1 +ᵥ (y:Ω)=eQ n +ᵥ (x:Ω):=hyc
   have h2:=congrArg (fun z:Ω=>(-eQ n - c.1) +ᵥ z) h1
   rw [<- add_vadd,<- add_vadd] at h2
   have ha:(-eQ n - c.1)+c.1=-eQ n := by ext i;simp [Pi.add_apply,Pi.sub_apply]
   have hb:(-eQ n - c.1)+eQ n=-c.1 := by ext i;simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply];ring
   rw [ha,hb] at h2;exact h2.symm
  have a0:iF ((-eQ n) +ᵥ (y:Ω))=(x,⟨-c.1,h7⟩) := by rw [<- a3];exact h6 _
  refine ⟨?_,?_,?_⟩
  · rw [b9];exact ⟨(x,⟨-c.1,h7⟩),⟨hx,b0⟩,a3⟩
  · rw [b9];exact congrArg Prod.fst a0
  · rw [b9,hτx,sub_eq_add_neg,add_comm,add_vadd];have h1:c.1 +ᵥ (y:Ω)=eQ n +ᵥ (x:Ω):=hyc;rw [<- h1,neg_vadd_vadd]
 have b3:∀ n,∀ y ∈ F n,ψ n y ∈ E n /\ φ n (ψ n y)=y := by
  intro n y hy;rcases hy with ⟨⟨x,c⟩,⟨hxE,hcC⟩,hxc⟩
  have a0:iF ((-eQ n) +ᵥ (y:Ω))=(x,c) := by rw [<- hxc];exact h6 (x,c)
  have c5:ψ n y=x:=congrArg Prod.fst a0
  have h7:-c.1 ∈ openCube d r:=fun i _=>by
   have a7:-(r / 2) < c.1 i /\ c.1 i < r / 2:=hcC i trivial;change -r < -c.1 i /\ -c.1 i < r
   exact ⟨by linarith [a7.2],by linarith [a7.1]⟩
  have b7:flowBoxMap (d:=d) X0 r (y,⟨-c.1,h7⟩)=eQ n +ᵥ (x:Ω) := by
   change (-c.1) +ᵥ (y:Ω)=eQ n +ᵥ (x:Ω);have h1:c.1 +ᵥ (x:Ω)=(-eQ n) +ᵥ (y:Ω):=hxc
   have h2:=congrArg (fun z:Ω=>(eQ n - c.1) +ᵥ z) h1
   rw [<- add_vadd,<- add_vadd] at h2
   have ha:(eQ n - c.1)+c.1=eQ n := by ext i;simp [Pi.add_apply,Pi.sub_apply]
   have hb:(eQ n - c.1)+(-eQ n)=-c.1 := by ext i;simp only [Pi.add_apply,Pi.sub_apply,Pi.neg_apply];ring
   rw [ha,hb] at h2;exact h2.symm
  have c0:iF (eQ n +ᵥ (x:Ω))=(y,⟨-c.1,h7⟩) := by rw [<- b7];exact h6 _
  exact ⟨c5 ▸ hxE,by rw [c5];exact congrArg Prod.fst c0⟩
 have c6:∀ n,MPr (φ n)
   ((transverseMeasure (d:=d) μ X0 r).restrict (E n))
   ((transverseMeasure (d:=d) μ X0 r).restrict (F n)):=fun n =>
  q51 hFr hr hΦ (a1 n) (a5 n) (h8 n) (a2 n)
   (fun x hx=>⟨(a6 n x hx).1,(a6 n x hx).2.1,⟨τ n x,(a6 n x hx).2.2⟩⟩)
   (b3 n)
 have c7:∀ n,MPr (ψ n)
   ((transverseMeasure (d:=d) μ X0 r).restrict (F n))
   ((transverseMeasure (d:=d) μ X0 r).restrict (E n)):=fun n =>
  q51 hFr hr hΦ (a5 n) (a1 n) (a2 n) (h8 n)
   (fun y hy=>⟨(b3 n y hy).1,(b3 n y hy).2,
    ⟨-τ n (ψ n y),by
     have h1:=(a6 n (ψ n y) (b3 n y hy).1).2.2;rw [(b3 n y hy).2] at h1
     rw [<- h1,neg_vadd_vadd]⟩⟩)
   (fun x hx=>⟨(a6 n x hx).1,(a6 n x hx).2.1⟩)
 have c8:∀ x y:X0,(x,y) ∈ transversalRel d X0 ↔ ∃ n:ℕ,x ∈ E n /\ φ n x=y := by
  intro x y
  constructor
  · rintro ⟨t,ht⟩
    have:∀ i:Fin d,∃ q:ℚ,((q:ℝ) - t i) ∈ Set.Ioo (-(r / 2)) (r / 2):=fun i=>by
     obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show t i - r / 2 < t i+r / 2 by linarith)
     exact ⟨q,by constructor <;> linarith⟩
    choose q hq using this
    obtain ⟨n₀,hn₀⟩:=b8 q
    have c9:∃ n:ℕ,x ∈ D n /\ φ n x=y := by
     have b4:(eQ n₀ - t) ∈ openCube d (r / 2):=fun i _=>by simpa [hn₀] using hq i
     have a8:(eQ n₀ - t) ∈ openCube d r:=fun i _=>by
      have:=b4 i trivial;exact ⟨by linarith [this.1],by linarith [this.2]⟩
     have c2:flowBoxMap (d:=d) X0 r (y,⟨eQ n₀ - t,a8⟩)=eQ n₀ +ᵥ (x:Ω) := by
      change (eQ n₀ - t) +ᵥ (y:Ω)=eQ n₀ +ᵥ (x:Ω);rw [<- ht,<- add_vadd,sub_add_cancel]
     refine ⟨n₀,⟨(y,⟨eQ n₀ - t,a8⟩),⟨trivial,b4⟩,c2⟩,?_⟩
     exact congrArg Prod.fst (show iF (eQ n₀ +ᵥ (x:Ω))=(y,⟨eQ n₀ - t,a8⟩) by
      rw [<- c2];exact h6 _)
    let m:=Nat.find c9;have hm:=Nat.find_spec c9
    refine ⟨m,⟨hm.1,?_⟩,hm.2⟩
    intro hbad;rcases Set.mem_iUnion₂.mp hbad with ⟨j,hjm,⟨_,hDj⟩,hEq⟩;exact Nat.find_min c9 hjm ⟨hDj,hEq.symm.trans hm.2⟩
  · rintro ⟨n,hxE,rfl⟩;exact ⟨τ n x,(a6 n x hxE).2.2⟩
 have d1:∀ n1 n2 x,x ∈ E n1 -> x ∈ E n2 -> φ n1 x=φ n2 x -> n1=n2 := by
  intro n1 n2 x hx₁ hx₂ hEq;rcases lt_trichotomy n1 n2 with hlt | rfl | hgt
  · exfalso
    exact hx₂.2 (Set.mem_iUnion₂.mpr ⟨n1,hlt,⟨hx₂.1,hx₁.1⟩,hEq.symm⟩)
  · rfl
  · exfalso
    exact hx₁.2 (Set.mem_iUnion₂.mpr ⟨n2,hgt,⟨hx₁.1,hx₂.1⟩,hEq⟩)
 exact ⟨⟨E,F,φ,ψ,τ,a1,a5,h8,a2,hτ_meas,a6,b3,c6,c7,c8,d1⟩⟩
private lemma j7 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (D:k8 d μ X0 r hr hΦ):transversalLeftMeasure d μ X0 r hr hΦ=Measure.sum (fun n:ℕ=>((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)).map (fun x=>(x,D.φ n x))) := by
 classical
 let m0:=transverseMeasure (d:=d) μ X0 r
 have a3:MeasurableSingletonClass Ω :=
  MeasurableSpace.measurableSingletonClass_of_countablySeparated
 refine Measure.ext fun s hs=>?_
 rw [Measure.sum_apply _ hs]
 have hL:transversalLeftMeasure d μ X0 r hr hΦ s =
   ∫⁻ x:X0,Measure.count {y:X0 | (x,y) ∈ s ∩ transversalRel d X0} ∂m0 := by
  dsimp only [transversalLeftMeasure];exact Measure.ofMeasurable_apply _ hs
 rw [hL]
 have a4:∀ x:X0,
   Measure.count {y:X0 | (x,y) ∈ s ∩ transversalRel d X0} =
    ∑' n:ℕ,{z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ s}.indicator (fun _=>(1:ℝ≥0∞)) x := by
  intro x;let A:Set ℕ:={n:ℕ | x ∈ D.E n /\ (x,D.φ n x) ∈ s}
  have h7:Set.BijOn (fun n=>D.φ n x) A {y:X0 | (x,y) ∈ s ∩ transversalRel d X0} := by
   refine ⟨fun n hn=>⟨hn.2,(D.hcover x (D.φ n x)).mpr ⟨n,hn.1,rfl⟩⟩,
    fun n1 hn₁ n2 hn₂ hEq=>D.huniq n1 n2 x hn₁.1 hn₂.1 hEq,
    fun y hy=>?_⟩
   obtain ⟨n,hxE,hφ⟩:=(D.hcover x y).mp hy.2;exact ⟨n,⟨hxE,hφ.symm ▸ hy.1⟩,hφ⟩
  have h9:Measure.count {y:X0 | (x,y) ∈ s ∩ transversalRel d X0}=Measure.count A := by
   by_cases h6:A.Finite
   · have hfin':{y:X0 | (x,y) ∈ s ∩ transversalRel d X0}.Finite :=
      (h6.image _).subset fun y hy=>by
       obtain ⟨n,hn,rfl⟩:=h7.2.2 hy;exact ⟨n,hn,rfl⟩
     rw [Measure.count_apply_finite _ hfin',Measure.count_apply_finite _ h6];congr 1;symm
     exact Finset.card_bij (fun n _=>D.φ n x)
      (fun n hn=>hfin'.mem_toFinset.mpr (h7.mapsTo (h6.mem_toFinset.mp hn)))
      (fun n1 hn₁ n2 hn₂ hEq =>
       h7.injOn (h6.mem_toFinset.mp hn₁) (h6.mem_toFinset.mp hn₂) hEq)
      (fun y hy=>by
       obtain ⟨n,hn,rfl⟩:=h7.2.2 (hfin'.mem_toFinset.mp hy)
       exact ⟨n,h6.mem_toFinset.mpr hn,rfl⟩)
   · have hinf':{y:X0 | (x,y) ∈ s ∩ transversalRel d X0}.Infinite:=fun hfin' =>
      h6 (Set.Finite.of_finite_image (hfin'.subset h7.mapsTo.image_subset) h7.injOn)
     rw [Measure.count_apply_infinite hinf',Measure.count_apply_infinite h6]
  have a2:Measure.count A=∑' n:ℕ,A.indicator (fun _=>(1:ℝ≥0∞)) n := by rw [<- lintegral_indicator_one (MeasurableSet.of_discrete (s:=A)),lintegral_count];rfl
  rw [h9]
  exact a2.trans (tsum_congr fun n=>by
   by_cases hn:x ∈ D.E n /\ (x,D.φ n x) ∈ s <;> simp [A,hn])
 simp_rw [a4]
 have a0:∀ n:ℕ,
   Mbl ({z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ s}.indicator (fun _=>(1:ℝ≥0∞))):=fun n =>
  measurable_const.indicator ((D.hE_meas n).inter (hs.preimage (measurable_id.prodMk (D.hφ_meas n))))
 rw [lintegral_tsum fun n=>(a0 n).aemeasurable]
 refine tsum_congr fun n=>?_
 have a1:MSt {z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ s} :=
  (D.hE_meas n).inter (hs.preimage (measurable_id.prodMk (D.hφ_meas n)))
 have h1:(∫⁻ x:X0,{z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ s}.indicator (fun _=>(1:ℝ≥0∞)) x ∂m0) =
   m0 {z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ s} :=
  lintegral_indicator_one a1
 have h8:Mbl (fun x:X0=>(x,D.φ n x)):=measurable_id.prodMk (D.hφ_meas n)
 rw [h1,map_apply h8 hs,Measure.restrict_apply (hs.preimage h8)];congr 1;ext x;simp [and_comm]
private lemma k0 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (D:k8 d μ X0 r hr hΦ):(transversalLeftMeasure d μ X0 r hr hΦ).map Prod.swap=transversalLeftMeasure d μ X0 r hr hΦ := by
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ;let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:MeasurableSingletonClass Ω:=MeasurableSpace.measurableSingletonClass_of_countablySeparated
 have a4:=j7 hr hΦ D
 refine Measure.ext fun s hs=>?_
 rw [map_apply measurable_swap hs]
 have h1:ν (Prod.swap ⁻¹' s) =
   ∑' n:ℕ,m0 ({x:X0 | x ∈ D.E n /\ (D.φ n x,x) ∈ s}) := by
  dsimp only [ν];rw [a4,Measure.sum_apply _ (hs.preimage measurable_swap)]
  refine tsum_congr fun n=>?_
  have h9:Mbl (fun x:X0=>(x,D.φ n x)):=measurable_id.prodMk (D.hφ_meas n)
  rw [map_apply h9 (hs.preimage measurable_swap),Measure.restrict_apply ((hs.preimage measurable_swap).preimage h9)];congr 1;ext x;simp [and_comm]
 have h2:ν s=∑' n:ℕ,m0 ({y:X0 | y ∈ D.F n /\ (y,D.ψ n y) ∈ s}) := by
  have a0:∀ y:X0,
    Measure.count {x:X0 | (y,x) ∈ s ∩ transversalRel d X0} =
     ∑' n:ℕ,{z:X0 | z ∈ D.F n /\ (z,D.ψ n z) ∈ s}.indicator (fun _=>(1:ℝ≥0∞)) y := by
   classical
   have b5:MeasurableSingletonClass Ω :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
   intro y;let A:Set ℕ:={n:ℕ | y ∈ D.F n /\ (y,D.ψ n y) ∈ s}
   have h7:Set.BijOn (fun n=>D.ψ n y) A {x:X0 | (y,x) ∈ s ∩ transversalRel d X0} := by
    refine ⟨fun n hn=>⟨hn.2,?_⟩,?_,?_⟩
    · have a5:(D.ψ n y,y) ∈ transversalRel d X0 :=
       (D.hcover (D.ψ n y) y).mpr ⟨n,(D.hFE n y hn.1).1,(D.hFE n y hn.1).2⟩
      rcases a5 with ⟨t,ht⟩
      exact ⟨-t,by rw [<- ht,neg_vadd_vadd]⟩
    · intro n1 hn₁ n2 hn₂ hEq;change D.ψ n1 y=D.ψ n2 y at hEq;have a8:=(D.hFE n1 y hn₁.1).1;have a3:=(D.hFE n2 y hn₂.1).1;have a6:=(D.hFE n1 y hn₁.1).2;have a2:=(D.hFE n2 y hn₂.1).2;rw [<- hEq] at a3 a2;exact D.huniq n1 n2 (D.ψ n1 y) a8 a3 (a6.trans a2.symm)
    · intro x hx;rcases hx.2 with ⟨t,ht⟩
      have a5:(x,y) ∈ transversalRel d X0:=⟨-t,by rw [<- ht,neg_vadd_vadd]⟩
      obtain ⟨n,hxE,hφ⟩:=(D.hcover x y).mp a5;have b6:y ∈ D.F n:=hφ ▸ (D.hEF n x hxE).1
      have hψ:D.ψ n y=x := by rw [<- hφ];exact (D.hEF n x hxE).2.1
      exact ⟨n,⟨b6,hψ.symm ▸ hx.1⟩,hψ⟩
   have a9:MeasurableSingletonClass X0:=inferInstance
   have a1:Measure.count {x:X0 | (y,x) ∈ s ∩ transversalRel d X0}=Measure.count A := by
    by_cases h6:A.Finite
    · have hfin':{x:X0 | (y,x) ∈ s ∩ transversalRel d X0}.Finite :=
       (h6.image _).subset fun x hx=>by
        obtain ⟨n,hn,rfl⟩:=h7.2.2 hx;exact ⟨n,hn,rfl⟩
      rw [Measure.count_apply_finite _ hfin',Measure.count_apply_finite _ h6];congr 1;symm
      exact Finset.card_bij (fun n _=>D.ψ n y)
       (fun n hn=>hfin'.mem_toFinset.mpr (h7.mapsTo (h6.mem_toFinset.mp hn)))
       (fun n1 hn₁ n2 hn₂ hEq =>
        h7.injOn (h6.mem_toFinset.mp hn₁) (h6.mem_toFinset.mp hn₂) hEq)
       (fun x hx=>by
        obtain ⟨n,hn,rfl⟩:=h7.2.2 (hfin'.mem_toFinset.mp hx)
        exact ⟨n,h6.mem_toFinset.mpr hn,rfl⟩)
    · have hinf':{x:X0 | (y,x) ∈ s ∩ transversalRel d X0}.Infinite:=fun hfin' =>
       h6 (Set.Finite.of_finite_image (hfin'.subset h7.mapsTo.image_subset) h7.injOn)
      rw [Measure.count_apply_infinite hinf',Measure.count_apply_infinite h6]
   have b0:Measure.count A=∑' n:ℕ,A.indicator (fun _=>(1:ℝ≥0∞)) n := by rw [<- lintegral_indicator_one (MeasurableSet.of_discrete (s:=A)),lintegral_count];rfl
   rw [a1]
   exact b0.trans (tsum_congr fun n=>by
    by_cases hn:y ∈ D.F n /\ (y,D.ψ n y) ∈ s <;> simp [A,hn])
  have hL:ν s=∫⁻ y:X0,Measure.count {x:X0 | (y,x) ∈ s ∩ transversalRel d X0} ∂m0 := by
   dsimp only [ν,transversalLeftMeasure];exact Measure.ofMeasurable_apply _ hs
  rw [hL];simp_rw [a0]
  have hm:∀ n:ℕ,MSt {z:X0 | z ∈ D.F n /\ (z,D.ψ n z) ∈ s}:=fun n =>
   (D.hF_meas n).inter (hs.preimage (measurable_id.prodMk (D.hψ_meas n)))
  rw [lintegral_tsum fun n=>(measurable_const.indicator (hm n)).aemeasurable]
  exact tsum_congr fun n=>lintegral_indicator_one (hm n)
 rw [h1,h2]
 refine tsum_congr fun n=>?_
 have h8:MSt {y:X0 | (y,D.ψ n y) ∈ s} :=
  hs.preimage (measurable_id.prodMk (D.hψ_meas n))
 have a7:=congrArg (fun m:Measure X0=>m {y:X0 | (y,D.ψ n y) ∈ s}) (D.hmp_φ n).map_eq
 rw [map_apply (D.hφ_meas n) h8,Measure.restrict_apply (h8.preimage (D.hφ_meas n)),Measure.restrict_apply h8] at a7
 have b3:D.φ n ⁻¹' {y:X0 | (y,D.ψ n y) ∈ s} ∩ D.E n =
   {x:X0 | x ∈ D.E n /\ (D.φ n x,x) ∈ s} := by
  ext x;simp only [mem_inter_iff,mPI,mem_ofPred_eq]
  constructor
  · rintro ⟨hmem,hxE⟩;exact ⟨hxE,by rwa [(D.hEF n x hxE).2.1] at hmem⟩
  · rintro ⟨hxE,hmem⟩;exact ⟨by rwa [(D.hEF n x hxE).2.1],hxE⟩
 have b4:{y:X0 | (y,D.ψ n y) ∈ s} ∩ D.F n =
   {y:X0 | y ∈ D.F n /\ (y,D.ψ n y) ∈ s} := by
  ext y;simp [and_comm]
 rw [b3,b4] at a7;exact a7
private lemma q39 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)):transversalLeftMeasure d μ X0 r hr hΦ (Set.diagonal X0)=transverseMeasure (d:=d) μ X0 r Set.univ := by
 have h8:MeasurableSingletonClass Ω :=
  MeasurableSpace.measurableSingletonClass_of_countablySeparated
 have h6:MSt (Set.diagonal X0):=q8 X0
 have hL:transversalLeftMeasure d μ X0 r hr hΦ (Set.diagonal X0) =
   ∫⁻ x:X0,Measure.count {y:X0 | (x,y) ∈ Set.diagonal X0 ∩ transversalRel d X0}
    ∂(transverseMeasure (d:=d) μ X0 r) := by
  dsimp only [transversalLeftMeasure];exact Measure.ofMeasurable_apply _ h6
 rw [hL]
 have h9:∀ x:X0,
   Measure.count {y:X0 | (x,y) ∈ Set.diagonal X0 ∩ transversalRel d X0}=1:=fun x=>by
  have h7:{y:X0 | (x,y) ∈ Set.diagonal X0 ∩ transversalRel d X0}={x} := by
   ext y;simp only [mem_ofPred_eq,mem_inter_iff,Set.mem_diagonal_iff,Set.mem_singleton_iff]
   constructor
   · intro h;exact h.1.symm
   · rintro rfl;exact ⟨rfl,⟨0,by simp⟩⟩
  rw [h7,Measure.count_singleton]
 simp_rw [h9,lintegral_const,one_mul]
end TransversalMeasure
section GroupoidCommutant
variable {d:ℕ} {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace.CountablySeparated Ω]
 {μ:Measure Ω} [IsFiniteMeasure μ]
 [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
 {X0:Set Ω} {r:ℝ}
private noncomputable def q73 {X:Type*} [MeasurableSpace X] {ν:Measure X}
  (ξ:Lp ℂ 2 ν):Lp ℂ 2 ν :=
 have hmem:MemLp (fun p:X=>star (ξ p)) 2 ν := by
  refine ⟨(continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ξ)),?_⟩
  have h6:eLpNorm (fun p:X=>star (ξ p)) 2 ν=eLpNorm (fun p:X=>ξ p) 2 ν :=
   eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun p=>by simp)
  rw [h6];exact Lp.eLpNorm_lt_top ξ
 hmem.toLp (fun p:X=>star (ξ p))
private lemma q44 {X:Type*} [MeasurableSpace X] {ν:Measure X} (ξ:Lp ℂ 2 ν):(q73 ξ:X -> ℂ) =ᵐ[ν] fun p=>star (ξ p) := by
 unfold q73;exact MemLp.coeFn_toLp _
private lemma z16 {X:Type*} [MeasurableSpace X] {ν:Measure X} (u v:Lp ℂ 2 ν):⟪q73 u,q73 v⟫_ℂ=⟪v,u⟫_ℂ := by
 rw [L2.inner_def,L2.inner_def]
 refine integral_congr_ae ?_
 filter_upwards [q44 u,q44 v] with p hu hv
 simp only [RCLike.inner_apply,Complex.star_def,hu,hv,starRingEnd_self_apply];ring
private lemma q2 {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν:Measure (X × Y)} (f:X -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C) (ξ:Lp ℂ 2 ν):(mulLeftOp ν f hf C hC ξ:X × Y -> ℂ) =ᵐ[ν] fun p=>f p.1*ξ p := by
 unfold mulLeftOp;dsimp only [LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk];exact MemLp.coeFn_toLp _
private lemma q45 {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν:Measure (X × Y)} (f:X -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C) :
  star (mulLeftOp ν f hf C hC) =
   mulLeftOp ν (fun x=>star (f x)) (continuous_star.measurable.comp hf) C
    (fun x=>by simpa using hC x) := by
 refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun v=>?_
 rw [sEA,aIL,L2.inner_def,L2.inner_def]
 refine integral_congr_ae ?_
 filter_upwards [q2 f hf C hC v,
  q2 (fun x=>star (f x)) (continuous_star.measurable.comp hf) C
   (fun x=>by simpa using hC x) u] with p h1 h2
 rw [h1,h2];simp only [RCLike.inner_apply,Complex.star_def,map_mul,starRingEnd_self_apply];ring
private lemma z3 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (A B:Set X0) (hA:MSt A) (hB:MSt B) (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ) (hAB:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x) (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0) (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A)) (ξ:Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ)):(bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmp ξ:X0 × X0 -> ℂ) =ᵐ[transversalLeftMeasure d μ X0 r hr hΦ] (B ×ˢ (Set.univ:Set X0)).indicator (fun p=>ξ (ψ p.1,p.2)) := by
 unfold bisectionShiftOp;dsimp only [LinearMap.mkContinuous_apply,LinearMap.coe_mk,AddHom.coe_mk];exact MemLp.coeFn_toLp _
private lemma k3 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (A B:Set X0) (hA:MSt A) (hB:MSt B) (φ ψ:X0 -> X0) (hψ:Mbl ψ) (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0) (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A)) (D:k8 d μ X0 r hr hΦ):MPr (fun p:X0 × X0=>(ψ p.1,p.2)) ((transversalLeftMeasure d μ X0 r hr hΦ).restrict (B ×ˢ Set.univ)) ((transversalLeftMeasure d μ X0 r hr hΦ).restrict (A ×ˢ Set.univ)) := by
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ;let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:MeasurableSingletonClass Ω:=MeasurableSpace.measurableSingletonClass_of_countablySeparated
 let R:=transversalRel d X0
 let F:X0 × X0 -> X0 × X0:=fun p=>(ψ p.1,p.2)
 have h7:Mbl F:=(hψ.comp measurable_fst).prodMk measurable_snd
 refine ⟨h7,Measure.ext fun s hs=>?_⟩
 rw [map_apply h7 hs,Measure.restrict_apply (hs.preimage h7),Measure.restrict_apply hs]
 have h1:ν (F ⁻¹' s ∩ (B ×ˢ Set.univ)) =
   ∫⁻ x:X0,Measure.count {y:X0 | (x,y) ∈ (F ⁻¹' s ∩ (B ×ˢ Set.univ)) ∩ R} ∂m0 := by
  dsimp only [ν,transversalLeftMeasure];exact Measure.ofMeasurable_apply _ ((hs.preimage h7).inter (hB.prod mSU))
 have h2:ν (s ∩ (A ×ˢ Set.univ)) =
   ∫⁻ x:X0,Measure.count {y:X0 | (x,y) ∈ (s ∩ (A ×ˢ Set.univ)) ∩ R} ∂m0 := by
  dsimp only [ν,transversalLeftMeasure];exact Measure.ofMeasurable_apply _ (hs.inter (hA.prod mSU))
 rw [h1,h2]
 let g:X0 -> ℝ≥0∞:=fun z=>Measure.count {y:X0 | (z,y) ∈ s ∩ R}
 have a3:∀ x:X0,
   Measure.count {y:X0 | (x,y) ∈ (F ⁻¹' s ∩ (B ×ˢ Set.univ)) ∩ R} =
    B.indicator (fun x=>g (ψ x)) x:=fun x=>by
  by_cases hx:x ∈ B
  · rw [iOM hx];congr 1;ext y;simp only [mem_ofPred_eq,mem_inter_iff,mPI,mem_prod,mem_univ,and_true,F,hx]
    refine and_congr_right fun _=>?_
    obtain ⟨_,_,t₀,ht₀⟩:=hBA x hx
    constructor
    · rintro ⟨t,ht⟩;exact ⟨t+t₀,by rw [add_vadd,ht₀,ht]⟩
    · rintro ⟨t,ht⟩;exact ⟨t - t₀,by rw [sub_eq_add_neg,add_vadd,<- ht₀,neg_vadd_vadd,ht]⟩
  · rw [iNM hx]
    have:{y:X0 | (x,y) ∈ (F ⁻¹' s ∩ (B ×ˢ Set.univ)) ∩ R}=∅ := by ext y;simp [hx]
    rw [this,measure_empty]
 have a4:∀ z:X0,
   Measure.count {y:X0 | (z,y) ∈ (s ∩ (A ×ˢ Set.univ)) ∩ R}=A.indicator g z:=fun z=>by
  by_cases hz:z ∈ A
  · rw [iOM hz];congr 1;ext y;simp [hz]
  · rw [iNM hz]
    have:{y:X0 | (z,y) ∈ (s ∩ (A ×ˢ Set.univ)) ∩ R}=∅ := by ext y;simp [hz]
    rw [this,measure_empty]
 simp_rw [a3,a4,lintegral_indicator hB,lintegral_indicator hA]
 have a0:Mbl g := by
  classical
  have a5:MeasurableSingletonClass Ω :=
   MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have a1:g=fun x:X0=>∑' n:ℕ,
    {z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ s}.indicator (fun _=>(1:ℝ≥0∞)) x := by
   ext x;let Sx:Set ℕ:={n:ℕ | x ∈ D.E n /\ (x,D.φ n x) ∈ s}
   have h8:Set.BijOn (fun n=>D.φ n x) Sx {y:X0 | (x,y) ∈ s ∩ R} := by
    refine ⟨fun n hn=>⟨hn.2,(D.hcover x (D.φ n x)).mpr ⟨n,hn.1,rfl⟩⟩,
     fun n1 hn₁ n2 hn₂ hEq=>D.huniq n1 n2 x hn₁.1 hn₂.1 hEq,
     fun y hy=>?_⟩
    obtain ⟨n,hxE,hφ⟩:=(D.hcover x y).mp hy.2;exact ⟨n,⟨hxE,hφ.symm ▸ hy.1⟩,hφ⟩
   have h9:Measure.count {y:X0 | (x,y) ∈ s ∩ R}=Measure.count Sx := by
    by_cases h6:Sx.Finite
    · have hfin':{y:X0 | (x,y) ∈ s ∩ R}.Finite :=
       (h6.image _).subset fun y hy=>by obtain ⟨n,hn,rfl⟩:=h8.2.2 hy;exact ⟨n,hn,rfl⟩
      rw [Measure.count_apply_finite _ hfin',Measure.count_apply_finite _ h6];congr 1;symm
      exact Finset.card_bij (fun n _=>D.φ n x)
       (fun n hn=>hfin'.mem_toFinset.mpr (h8.mapsTo (h6.mem_toFinset.mp hn)))
       (fun n1 hn₁ n2 hn₂ hEq =>
        h8.injOn (h6.mem_toFinset.mp hn₁) (h6.mem_toFinset.mp hn₂) hEq)
       (fun y hy=>by
        obtain ⟨n,hn,rfl⟩:=h8.2.2 (hfin'.mem_toFinset.mp hy)
        exact ⟨n,h6.mem_toFinset.mpr hn,rfl⟩)
    · have hinf':{y:X0 | (x,y) ∈ s ∩ R}.Infinite:=fun hfin' =>
       h6 (Set.Finite.of_finite_image (hfin'.subset h8.mapsTo.image_subset) h8.injOn)
      rw [Measure.count_apply_infinite hinf',Measure.count_apply_infinite h6]
   have a2:Measure.count Sx=∑' n:ℕ,Sx.indicator (fun _=>(1:ℝ≥0∞)) n := by rw [<- lintegral_indicator_one (MeasurableSet.of_discrete (s:=Sx)),lintegral_count];rfl
   rw [show g x=Measure.count {y:X0 | (x,y) ∈ s ∩ R} from rfl,h9]
   exact a2.trans (tsum_congr fun n=>by
    by_cases hn:x ∈ D.E n /\ (x,D.φ n x) ∈ s <;> simp [Sx,hn])
  rw [a1]
  exact Measurable.tsum fun n =>
   measurable_const.indicator ((D.hE_meas n).inter (hs.preimage (measurable_id.prodMk (D.hφ_meas n))))
 exact hmp.lintegral_comp a0
private lemma q75 (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (D:k8 d μ X0 r hr hΦ)
  (A B:Set X0) (hA:MSt A) (hB:MSt B)
  (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
  (hAB:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x)
  (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
  (hmpψ:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A))
  (hmpφ:MPr φ ((transverseMeasure (d:=d) μ X0 r).restrict A) ((transverseMeasure (d:=d) μ X0 r).restrict B)) :
  let hAB':∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x /\ (φ x,x) ∈ transversalRel d X0:=fun x hx=>by
   refine ⟨(hAB x hx).1,(hAB x hx).2,?_⟩
   obtain ⟨t,ht⟩:=(hBA (φ x) (hAB x hx).1).2.2
   rw [(hAB x hx).2] at ht
   exact ⟨-t,by rw [<- ht,neg_vadd_vadd]⟩
  star (bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmpψ)=bisectionShiftOp d μ X0 r hr hΦ B A hB hA ψ φ hψ hφ
    (fun y hy=>⟨(hBA y hy).1,(hBA y hy).2.1⟩) hAB' hmpφ := by
 intro hAB';let ν:=transversalLeftMeasure d μ X0 r hr hΦ
 let F:X0 × X0 -> X0 × X0:=fun p=>(ψ p.1,p.2)
 have h6:MPr F (ν.restrict (B ×ˢ Set.univ)) (ν.restrict (A ×ˢ Set.univ)) :=
  k3 hr hΦ A B hA hB φ ψ hψ hBA hmpψ D
 refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun v=>?_
 rw [sEA,aIL,L2.inner_def,L2.inner_def]
 have hL:(∫ p,⟪u p,(bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmpψ v) p⟫_ℂ ∂ν) =
   ∫ p in B ×ˢ Set.univ,⟪u p,v (F p)⟫_ℂ ∂ν := by
  rw [<- integral_indicator (hB.prod mSU)]
  refine integral_congr_ae ?_
  filter_upwards [z3 hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmpψ v] with p hp
  by_cases hpb:p ∈ B ×ˢ (Set.univ:Set X0)
  · simp [hp,hpb,F]
  · simp [hp,hpb]
 have hR:(∫ p,⟪(bisectionShiftOp d μ X0 r hr hΦ B A hB hA ψ φ hψ hφ
    (fun y hy=>⟨(hBA y hy).1,(hBA y hy).2.1⟩) hAB' hmpφ u) p,v p⟫_ℂ ∂ν) =
   ∫ p in A ×ˢ Set.univ,⟪u (φ p.1,p.2),v p⟫_ℂ ∂ν := by
  rw [<- integral_indicator (hA.prod mSU)]
  refine integral_congr_ae ?_
  filter_upwards [z3 hr hΦ B A hB hA ψ φ hψ hφ
   (fun y hy=>⟨(hBA y hy).1,(hBA y hy).2.1⟩) hAB' hmpφ u] with p hp
  by_cases hpa:p ∈ A ×ˢ (Set.univ:Set X0)
  · simp [hp,hpa]
  · simp [hp,hpa]
 rw [hL,hR]
 have h7:MPr (fun q:X0 × X0=>(φ q.1,q.2))
   (ν.restrict (A ×ˢ Set.univ)) (ν.restrict (B ×ˢ Set.univ)) :=
  k3 hr hΦ B A hB hA ψ φ hφ hAB' hmpφ D
 have h9:AEStronglyMeasurable (fun q:X0 × X0=>⟪u (φ q.1,q.2),v q⟫_ℂ)
   ((ν.restrict (B ×ˢ Set.univ)).map F) := by
  rw [h6.map_eq]
  exact (((Lp.aestronglyMeasurable u).mono_measure restrict_le_self).comp_measurePreserving h7).inner
   ((Lp.aestronglyMeasurable v).mono_measure restrict_le_self)
 rw [<- h6.map_eq,integral_map h6.measurable.aemeasurable h9]
 refine setIntegral_congr_fun (hB.prod mSU) fun p hp=>?_
 have h8:φ (ψ p.1)=p.1:=(hBA p.1 hp.1).2.1;simp [F,h8]
private noncomputable def v2 (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (D:k8 d μ X0 r hr hΦ) :
  Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ) →L[ℂ]
   Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ) :=
 (Lp.compMeasurePreservingₗᵢ ℂ (Prod.swap:X0 × X0 -> X0 × X0) ⟨measurable_swap,k0 hr hΦ D⟩).toContinuousLinearMap
private lemma k5 (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (D:k8 d μ X0 r hr hΦ)
  (ξ:Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ)) :
  (v2 hr hΦ D ξ:X0 × X0 -> ℂ) =ᵐ[transversalLeftMeasure d μ X0 r hr hΦ]
   fun p=>ξ p.swap :=
 Lp.coeFn_compMeasurePreserving ξ ⟨measurable_swap,k0 hr hΦ D⟩
private lemma q32 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (D:k8 d μ X0 r hr hΦ):v2 hr hΦ D*v2 hr hΦ D=1 := by
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ
 have h6:MPr (Prod.swap:X0 × X0 -> X0 × X0) ν ν :=
  ⟨measurable_swap,k0 hr hΦ D⟩
 ext1 ξ
 apply Lp.ext
 have h1:=k5 hr hΦ D (v2 hr hΦ D ξ);have h2:=h6.quasiMeasurePreserving.ae_eq_comp (k5 hr hΦ D ξ)
 filter_upwards [h1,h2] with p hp1 hp2
 dsimp only [Function.comp_apply] at hp2;change (v2 hr hΦ D (v2 hr hΦ D ξ)) p=ξ p;rw [hp1,hp2];simp
private lemma q55 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (D:k8 d μ X0 r hr hΦ):star (v2 hr hΦ D)=v2 hr hΦ D := by
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ
 have h6:MPr (Prod.swap:X0 × X0 -> X0 × X0) ν ν :=
  ⟨measurable_swap,k0 hr hΦ D⟩
 refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun v=>?_
 rw [sEA,aIL,L2.inner_def,L2.inner_def]
 have h1:(∫ p,⟪u p,(v2 hr hΦ D v) p⟫_ℂ ∂ν)=∫ p,⟪u p,v p.swap⟫_ℂ ∂ν := by
  refine integral_congr_ae ?_
  filter_upwards [k5 hr hΦ D v] with p hp;rw [hp]
 have h2:(∫ p,⟪(v2 hr hΦ D u) p,v p⟫_ℂ ∂ν)=∫ p,⟪u p.swap,v p⟫_ℂ ∂ν := by
  refine integral_congr_ae ?_
  filter_upwards [k5 hr hΦ D u] with p hp;rw [hp]
 rw [h1,h2]
 have h7:AEStronglyMeasurable (fun p:X0 × X0=>⟪u p.swap,v p⟫_ℂ) (ν.map Prod.swap) := by
  rw [h6.map_eq];exact ((Lp.aestronglyMeasurable u).comp_measurePreserving h6).inner (Lp.aestronglyMeasurable v)
 conv_rhs=>rw [<- h6.map_eq]
 rw [integral_map measurable_swap.aemeasurable h7]
 refine integral_congr_ae (Filter.Eventually.of_forall fun p=>by simp)
private noncomputable def q13 (hr:0 < r)
    (hΦ:MEm (flowBoxMap (d:=d) X0 r))
    (D:k8 d μ X0 r hr hΦ) :
    VNA (Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ)) :=
  let ν:=transversalLeftMeasure d μ X0 r hr hΦ
  let S:=v2 hr hΦ D
  generateVN
    ({T | ∃ (f:X0 -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C),
        T=S*mulLeftOp ν f hf C hC*S} ∪
     {T | ∃ (A B:Set X0) (hA:MSt A) (hB:MSt B)
        (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
        (hAB:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x)
        (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
        (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A)),
        T=S*bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmp*S})
private lemma q35 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (D:k8 d μ X0 r hr hΦ):transversalGroupoidVN d μ X0 r hr hΦ <= (q13 hr hΦ D).commutant := by
  let ν:=transversalLeftMeasure d μ X0 r hr hΦ;let S:=v2 hr hΦ D
  have a1:MPr (Prod.swap:X0 × X0 -> X0 × X0) ν ν :=
    ⟨measurable_swap,k0 hr hΦ D⟩
  have h7:∀ (g:X0 -> ℂ) (hg:Mbl g) (C:ℝ) (hC:∀ x,‖g x‖ <= C)
      (ξ:Lp ℂ 2 ν),((S*mulLeftOp ν g hg C hC*S) ξ:X0 × X0 -> ℂ) =ᵐ[ν]
        fun p=>g p.2*ξ p:=fun g hg C hC ξ=>by
    have h1:=k5 hr hΦ D (mulLeftOp ν g hg C hC (S ξ));have h2:=a1.quasiMeasurePreserving.ae_eq_comp (q2 g hg C hC (S ξ));have h3:=a1.quasiMeasurePreserving.ae_eq_comp (k5 hr hΦ D ξ)
    filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
    dsimp only [Function.comp_apply] at hp2 hp3;change (S (mulLeftOp ν g hg C hC (S ξ))) p=g p.2*ξ p;rw [hp1,hp2,hp3];simp
  have h8:∀ (A B:Set X0) (hA:MSt A) (hB:MSt B)
      (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
      (h6:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x)
      (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
      (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A))
      (ξ:Lp ℂ 2 ν),
      ((S*bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ h6 hBA hmp*S) ξ:X0 × X0 -> ℂ) =ᵐ[ν]
        ((Set.univ:Set X0) ×ˢ B).indicator (fun p=>ξ (p.1,ψ p.2)) := by
    intro A B hA hB φ ψ hφ hψ h6 hBA hmp ξ;let U:=bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ h6 hBA hmp;have h1:=k5 hr hΦ D (U (S ξ));have h2:=a1.quasiMeasurePreserving.ae_eq_comp (z3 hr hΦ A B hA hB φ ψ hφ hψ h6 hBA hmp (S ξ));have b8:=k3 hr hΦ A B hA hB φ ψ hψ hBA hmp D
    have b5:=b8.quasiMeasurePreserving.ae_eq_comp
      ((k5 hr hΦ D ξ).filter_mono (ae_mono restrict_le_self))
    have b6:∀ᵐ p ∂ν,
        (B ×ˢ (Set.univ:Set X0)).indicator (fun q=>(S ξ) (ψ q.1,q.2)) p =
          (B ×ˢ (Set.univ:Set X0)).indicator (fun q=>ξ (q.2,ψ q.1)) p := by
      rw [ae_iff]
      have a2:{p | ¬ (B ×ˢ (Set.univ:Set X0)).indicator (fun q=>(S ξ) (ψ q.1,q.2)) p =
          (B ×ˢ (Set.univ:Set X0)).indicator (fun q=>ξ (q.2,ψ q.1)) p} ⊆
          {p | ¬ (S ξ) (ψ p.1,p.2)=ξ (p.2,ψ p.1)} ∩ (B ×ˢ Set.univ) := by
        intro p hp
        by_cases hpb:p ∈ B ×ˢ (Set.univ:Set X0)
        · simp only [mem_ofPred_eq,iOM hpb] at hp;exact ⟨hp,hpb⟩
        · simp [iNM hpb] at hp
      have h0:(ν.restrict (B ×ˢ Set.univ)) {p | ¬ (S ξ) (ψ p.1,p.2)=ξ (p.2,ψ p.1)}=0 :=
        ae_iff.mp (by filter_upwards [b5] with p hp;simpa using hp)
      rw [restrict_apply' (hB.prod mSU)] at h0;exact measure_mono_null a2 h0
    have h3:=a1.quasiMeasurePreserving.ae_eq_comp b6
    filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
    dsimp only [Function.comp_apply] at hp2 hp3
    change (S (U (S ξ))) p=((Set.univ:Set X0) ×ˢ B).indicator (fun q=>ξ (q.1,ψ q.2)) p
    rw [hp1,hp2,hp3]
    by_cases hpb:p.2 ∈ B
    · simp [hpb]
    · simp [hpb]
  have a7:∀ L,L ∈
      ({T | ∃ (f:X0 -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C),
          T=mulLeftOp ν f hf C hC} ∪
       {T | ∃ (A B:Set X0) (hA:MSt A) (hB:MSt B)
          (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
          (h6:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x)
          (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
          (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A)),
          T=bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ h6 hBA hmp}) →
      L ∈ (q13 hr hΦ D).commutant := by
    have a5:∀ (L R:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν),
        (L ∈ ({T | ∃ (f:X0 -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C),
            T=mulLeftOp ν f hf C hC} ∪
         {T | ∃ (A B:Set X0) (hA:MSt A) (hB:MSt B)
            (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
            (h6:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x)
            (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
            (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A)),
            T=bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ h6 hBA hmp})) →
        (R ∈ ({T | ∃ (g:X0 -> ℂ) (hg:Mbl g) (C:ℝ) (hC:∀ x,‖g x‖ <= C),
            T=S*mulLeftOp ν g hg C hC*S} ∪
         {T | ∃ (A B:Set X0) (hA:MSt A) (hB:MSt B)
            (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
            (h6:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x)
            (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
            (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A)),
            T=S*bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ h6 hBA hmp*S})) →
        R*L=L*R := by
      rintro L R (⟨f,hf,Cf,hCf,rfl⟩ | ⟨A1,B1,hA₁,hB₁,ph1,ps1,hφ₁,hψ₁,hAB₁,hBA₁,hmp₁,rfl⟩)
        (⟨g,hg,Cg,hCg,rfl⟩ | ⟨A2,B2,hA₂,hB₂,ph2,ps2,hφ₂,hψ₂,hAB₂,hBA₂,hmp₂,rfl⟩)
      ·
        ext1 ξ;apply Lp.ext
        filter_upwards [h7 g hg Cg hCg (mulLeftOp ν f hf Cf hCf ξ),q2 f hf Cf hCf ξ,q2 f hf Cf hCf ((S*mulLeftOp ν g hg Cg hCg*S) ξ),h7 g hg Cg hCg ξ] with p h1 h2 h3 h4
        change ((S*mulLeftOp ν g hg Cg hCg*S) (mulLeftOp ν f hf Cf hCf ξ)) p=(mulLeftOp ν f hf Cf hCf ((S*mulLeftOp ν g hg Cg hCg*S) ξ)) p;rw [h1,h2,h3,h4];ring
      ·
        ext1 ξ;apply Lp.ext;have a3:=k3 hr hΦ A2 B2 hA₂ hB₂ ph2 ps2 hψ₂ hBA₂ hmp₂ D
        have a0:MPr (fun p:X0 × X0=>(p.1,ps2 p.2))
            (ν.restrict (Set.univ ×ˢ B2)) (ν.restrict (Set.univ ×ˢ A2)) := by
          have h1:(fun p:X0 × X0=>(p.1,ps2 p.2)) =
              Prod.swap ∘ (fun p:X0 × X0=>(ps2 p.1,p.2)) ∘ Prod.swap := by ext ⟨x,y⟩ <;> rfl
          rw [h1]
          have a9:MPr (Prod.swap:X0 × X0 -> X0 × X0)
              (ν.restrict (Set.univ ×ˢ B2)) (ν.restrict (B2 ×ˢ Set.univ)) := by
            refine ⟨measurable_swap,Measure.ext fun s hs=>?_⟩
            rw [map_apply measurable_swap hs,Measure.restrict_apply (hs.preimage measurable_swap),Measure.restrict_apply hs]
            have h9:=congrArg (fun m:Measure (X0 × X0)=>m (s ∩ (B2 ×ˢ Set.univ)))
              (k0 hr hΦ D)
            rw [map_apply measurable_swap (hs.inter (hB₂.prod mSU))] at h9
            convert h9 using 2
            ext ⟨x,y⟩;simp
          have b0:MPr (Prod.swap:X0 × X0 -> X0 × X0)
              (ν.restrict (A2 ×ˢ Set.univ)) (ν.restrict (Set.univ ×ˢ A2)) := by
            refine ⟨measurable_swap,Measure.ext fun s hs=>?_⟩
            rw [map_apply measurable_swap hs,Measure.restrict_apply (hs.preimage measurable_swap),Measure.restrict_apply hs]
            have h9:=congrArg (fun m:Measure (X0 × X0)=>m (s ∩ (Set.univ ×ˢ A2)))
              (k0 hr hΦ D)
            rw [map_apply measurable_swap (hs.inter (MeasurableSet.univ.prod hA₂))] at h9
            convert h9 using 2
            ext ⟨x,y⟩;simp
          exact b0.comp (a3.comp a9)
        have a6:=a0.quasiMeasurePreserving.ae_eq_comp
          ((q2 f hf Cf hCf ξ).filter_mono (ae_mono restrict_le_self))
        have b3:∀ᵐ p ∂ν,
            ((Set.univ:Set X0) ×ˢ B2).indicator (fun q=>(mulLeftOp ν f hf Cf hCf ξ) (q.1,ps2 q.2)) p =
              ((Set.univ:Set X0) ×ˢ B2).indicator (fun q=>f q.1*ξ (q.1,ps2 q.2)) p := by
          rw [ae_iff]
          have a2:{p | ¬ ((Set.univ:Set X0) ×ˢ B2).indicator
              (fun q=>(mulLeftOp ν f hf Cf hCf ξ) (q.1,ps2 q.2)) p =
              ((Set.univ:Set X0) ×ˢ B2).indicator (fun q=>f q.1*ξ (q.1,ps2 q.2)) p} ⊆
              {p | ¬ (mulLeftOp ν f hf Cf hCf ξ) (p.1,ps2 p.2)=f p.1*ξ (p.1,ps2 p.2)} ∩ (Set.univ ×ˢ B2) := by
            intro p hp
            by_cases hpb:p ∈ (Set.univ:Set X0) ×ˢ B2
            · simp only [mem_ofPred_eq,iOM hpb] at hp;exact ⟨hp,hpb⟩
            · simp [iNM hpb] at hp
          have h0:=ae_iff.mp a6;rw [restrict_apply' (MeasurableSet.univ.prod hB₂)] at h0;exact measure_mono_null a2 h0
        filter_upwards [h8 A2 B2 hA₂ hB₂ ph2 ps2 hφ₂ hψ₂ hAB₂ hBA₂ hmp₂ (mulLeftOp ν f hf Cf hCf ξ),b3,q2 f hf Cf hCf ((S*bisectionShiftOp d μ X0 r hr hΦ A2 B2 hA₂ hB₂ ph2 ps2 hφ₂ hψ₂ hAB₂ hBA₂ hmp₂*S) ξ),h8 A2 B2 hA₂ hB₂ ph2 ps2 hφ₂ hψ₂ hAB₂ hBA₂ hmp₂ ξ] with p h1 h2 h3 h4
        change ((S*bisectionShiftOp d μ X0 r hr hΦ A2 B2 hA₂ hB₂ ph2 ps2 hφ₂ hψ₂ hAB₂ hBA₂ hmp₂*S) (mulLeftOp ν f hf Cf hCf ξ)) p=(mulLeftOp ν f hf Cf hCf ((S*bisectionShiftOp d μ X0 r hr hΦ A2 B2 hA₂ hB₂ ph2 ps2 hφ₂ hψ₂ hAB₂ hBA₂ hmp₂*S) ξ)) p;rw [h1,h2,h3,h4]
        by_cases hpb:p.2 ∈ B2 <;> simp [hpb]
      ·
        ext1 ξ;apply Lp.ext;have a4:=k3 hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hψ₁ hBA₁ hmp₁ D
        have a6:=a4.quasiMeasurePreserving.ae_eq_comp
          ((h7 g hg Cg hCg ξ).filter_mono (ae_mono restrict_le_self))
        have b3:∀ᵐ p ∂ν,
            (B1 ×ˢ (Set.univ:Set X0)).indicator
              (fun q=>((S*mulLeftOp ν g hg Cg hCg*S) ξ) (ps1 q.1,q.2)) p =
            (B1 ×ˢ (Set.univ:Set X0)).indicator (fun q=>g q.2*ξ (ps1 q.1,q.2)) p := by
          rw [ae_iff]
          have a2:{p | ¬ (B1 ×ˢ (Set.univ:Set X0)).indicator
              (fun q=>((S*mulLeftOp ν g hg Cg hCg*S) ξ) (ps1 q.1,q.2)) p =
              (B1 ×ˢ (Set.univ:Set X0)).indicator (fun q=>g q.2*ξ (ps1 q.1,q.2)) p} ⊆
              {p | ¬ ((S*mulLeftOp ν g hg Cg hCg*S) ξ) (ps1 p.1,p.2)=g p.2*ξ (ps1 p.1,p.2)} ∩
                (B1 ×ˢ Set.univ) := by
            intro p hp
            by_cases hpb:p ∈ B1 ×ˢ (Set.univ:Set X0)
            · simp only [mem_ofPred_eq,iOM hpb] at hp;exact ⟨hp,hpb⟩
            · simp [iNM hpb] at hp
          have h0:=ae_iff.mp a6;rw [restrict_apply' (hB₁.prod mSU)] at h0;exact measure_mono_null a2 h0
        filter_upwards [h7 g hg Cg hCg (bisectionShiftOp d μ X0 r hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hφ₁ hψ₁ hAB₁ hBA₁ hmp₁ ξ),z3 hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hφ₁ hψ₁ hAB₁ hBA₁ hmp₁ ξ,z3 hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hφ₁ hψ₁ hAB₁ hBA₁ hmp₁ ((S*mulLeftOp ν g hg Cg hCg*S) ξ),b3] with p h1 h2 h3 h4
        change ((S*mulLeftOp ν g hg Cg hCg*S) (bisectionShiftOp d μ X0 r hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hφ₁ hψ₁ hAB₁ hBA₁ hmp₁ ξ)) p=(bisectionShiftOp d μ X0 r hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hφ₁ hψ₁ hAB₁ hBA₁ hmp₁ ((S*mulLeftOp ν g hg Cg hCg*S) ξ)) p;rw [h1,h2,h3,h4]
        by_cases hpb:p.1 ∈ B1 <;> simp [hpb]
      ·
        ext1 ξ;apply Lp.ext;have a4:=k3 hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hψ₁ hBA₁ hmp₁ D;have a3:=k3 hr hΦ A2 B2 hA₂ hB₂ ph2 ps2 hψ₂ hBA₂ hmp₂ D
        have a0:MPr (fun p:X0 × X0=>(p.1,ps2 p.2))
            (ν.restrict (Set.univ ×ˢ B2)) (ν.restrict (Set.univ ×ˢ A2)) := by
          have h1:(fun p:X0 × X0=>(p.1,ps2 p.2)) =
              Prod.swap ∘ (fun p:X0 × X0=>(ps2 p.1,p.2)) ∘ Prod.swap := by ext ⟨x,y⟩ <;> rfl
          rw [h1]
          have a9:MPr (Prod.swap:X0 × X0 -> X0 × X0)
              (ν.restrict (Set.univ ×ˢ B2)) (ν.restrict (B2 ×ˢ Set.univ)) := by
            refine ⟨measurable_swap,Measure.ext fun s hs=>?_⟩
            rw [map_apply measurable_swap hs,Measure.restrict_apply (hs.preimage measurable_swap),Measure.restrict_apply hs]
            have h9:=congrArg (fun m:Measure (X0 × X0)=>m (s ∩ (B2 ×ˢ Set.univ)))
              (k0 hr hΦ D)
            rw [map_apply measurable_swap (hs.inter (hB₂.prod mSU))] at h9
            convert h9 using 2
            ext ⟨x,y⟩;simp
          have b0:MPr (Prod.swap:X0 × X0 -> X0 × X0)
              (ν.restrict (A2 ×ˢ Set.univ)) (ν.restrict (Set.univ ×ˢ A2)) := by
            refine ⟨measurable_swap,Measure.ext fun s hs=>?_⟩
            rw [map_apply measurable_swap hs,Measure.restrict_apply (hs.preimage measurable_swap),Measure.restrict_apply hs]
            have h9:=congrArg (fun m:Measure (X0 × X0)=>m (s ∩ (Set.univ ×ˢ A2)))
              (k0 hr hΦ D)
            rw [map_apply measurable_swap (hs.inter (MeasurableSet.univ.prod hA₂))] at h9
            convert h9 using 2
            ext ⟨x,y⟩;simp
          exact b0.comp (a3.comp a9)
        let U1:=bisectionShiftOp d μ X0 r hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hφ₁ hψ₁ hAB₁ hBA₁ hmp₁;let V2:=S*bisectionShiftOp d μ X0 r hr hΦ A2 B2 hA₂ hB₂ ph2 ps2 hφ₂ hψ₂ hAB₂ hBA₂ hmp₂*S
        have c3:=a0.quasiMeasurePreserving.ae_eq_comp
          ((z3 hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hφ₁ hψ₁ hAB₁ hBA₁ hmp₁ ξ).filter_mono (ae_mono restrict_le_self))
        have c4:=a4.quasiMeasurePreserving.ae_eq_comp
          ((h8 A2 B2 hA₂ hB₂ ph2 ps2 hφ₂ hψ₂ hAB₂ hBA₂ hmp₂ ξ).filter_mono (ae_mono restrict_le_self))
        have b9:∀ᵐ p ∂ν,
            ((Set.univ:Set X0) ×ˢ B2).indicator (fun q=>(U1 ξ) (q.1,ps2 q.2)) p =
              ((Set.univ:Set X0) ×ˢ B2).indicator
                (fun q=>(B1 ×ˢ (Set.univ:Set X0)).indicator (fun z=>ξ (ps1 z.1,z.2)) (q.1,ps2 q.2)) p := by
          rw [ae_iff]
          have a2:{p | ¬ ((Set.univ:Set X0) ×ˢ B2).indicator (fun q=>(U1 ξ) (q.1,ps2 q.2)) p =
              ((Set.univ:Set X0) ×ˢ B2).indicator
                (fun q=>(B1 ×ˢ (Set.univ:Set X0)).indicator (fun z=>ξ (ps1 z.1,z.2)) (q.1,ps2 q.2)) p} ⊆
              {p | ¬ (U1 ξ) (p.1,ps2 p.2) =
                (B1 ×ˢ (Set.univ:Set X0)).indicator (fun z=>ξ (ps1 z.1,z.2)) (p.1,ps2 p.2)} ∩
                (Set.univ ×ˢ B2) := by
            intro p hp
            by_cases hpb:p ∈ (Set.univ:Set X0) ×ˢ B2
            · simp only [mem_ofPred_eq,iOM hpb] at hp;exact ⟨hp,hpb⟩
            · simp [iNM hpb] at hp
          have h0:=ae_iff.mp c3;rw [restrict_apply' (MeasurableSet.univ.prod hB₂)] at h0;exact measure_mono_null a2 h0
        have c0:∀ᵐ p ∂ν,
            (B1 ×ˢ (Set.univ:Set X0)).indicator (fun q=>(V2 ξ) (ps1 q.1,q.2)) p =
              (B1 ×ˢ (Set.univ:Set X0)).indicator
                (fun q=>((Set.univ:Set X0) ×ˢ B2).indicator (fun z=>ξ (z.1,ps2 z.2)) (ps1 q.1,q.2)) p := by
          rw [ae_iff]
          have a2:{p | ¬ (B1 ×ˢ (Set.univ:Set X0)).indicator (fun q=>(V2 ξ) (ps1 q.1,q.2)) p =
              (B1 ×ˢ (Set.univ:Set X0)).indicator
                (fun q=>((Set.univ:Set X0) ×ˢ B2).indicator (fun z=>ξ (z.1,ps2 z.2)) (ps1 q.1,q.2)) p} ⊆
              {p | ¬ (V2 ξ) (ps1 p.1,p.2) =
                ((Set.univ:Set X0) ×ˢ B2).indicator (fun z=>ξ (z.1,ps2 z.2)) (ps1 p.1,p.2)} ∩
                (B1 ×ˢ Set.univ) := by
            intro p hp
            by_cases hpb:p ∈ B1 ×ˢ (Set.univ:Set X0)
            · simp only [mem_ofPred_eq,iOM hpb] at hp;exact ⟨hp,hpb⟩
            · simp [iNM hpb] at hp
          have h0:=ae_iff.mp c4;rw [restrict_apply' (hB₁.prod mSU)] at h0;exact measure_mono_null a2 h0
        filter_upwards [h8 A2 B2 hA₂ hB₂ ph2 ps2 hφ₂ hψ₂ hAB₂ hBA₂ hmp₂ (U1 ξ),b9,z3 hr hΦ A1 B1 hA₁ hB₁ ph1 ps1 hφ₁ hψ₁ hAB₁ hBA₁ hmp₁ (V2 ξ),c0] with p h1 h2 h3 h4
        change (V2 (U1 ξ)) p=(U1 (V2 ξ)) p;rw [h1,h2,h3,h4]
        by_cases hp1:p.1 ∈ B1 <;> by_cases hp2:p.2 ∈ B2 <;> simp [hp1,hp2]
    intro L hL;dsimp only [q13];rw [v3];intro R hR
    refine ⟨a5 L R hL hR,?_⟩
    have b7:star L ∈
        ({T | ∃ (f:X0 -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C),
            T=mulLeftOp ν f hf C hC} ∪
         {T | ∃ (A B:Set X0) (hA:MSt A) (hB:MSt B)
            (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
            (h6:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x)
            (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
            (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A)),
            T=bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ h6 hBA hmp}) := by
      rcases hL with ⟨f,hf,Cf,hCf,rfl⟩ | ⟨A,B,hA,hB,φ,ψ,hφ,hψ,h6,hBA,hmp,rfl⟩
      · exact Or.inl ⟨fun x=>star (f x),continuous_star.measurable.comp hf,Cf,
          fun x=>by simpa using hCf x,q45 f hf Cf hCf⟩
      ·
        have b4:MPr φ
            ((transverseMeasure (d:=d) μ X0 r).restrict A)
            ((transverseMeasure (d:=d) μ X0 r).restrict B) := by
          refine ⟨hφ,Measure.ext fun s hs=>?_⟩
          rw [map_apply hφ hs,Measure.restrict_apply (hs.preimage hφ),Measure.restrict_apply hs]
          have h1:=congrArg (fun m:Measure X0=>m (φ ⁻¹' s ∩ A)) hmp.map_eq
          rw [map_apply hψ ((hs.preimage hφ).inter hA),Measure.restrict_apply (((hs.preimage hφ).inter hA).preimage hψ),Measure.restrict_apply ((hs.preimage hφ).inter hA)] at h1
          have c1:ψ ⁻¹' (φ ⁻¹' s ∩ A) ∩ B=s ∩ B := by
            ext y;simp only [mem_inter_iff,mPI]
            constructor
            · rintro ⟨⟨hy1,_⟩,hyB⟩;rw [(hBA y hyB).2.1] at hy1;exact ⟨hy1,hyB⟩
            · rintro ⟨hys,hyB⟩;exact ⟨⟨by rwa [(hBA y hyB).2.1],(hBA y hyB).1⟩,hyB⟩
          have c2:(φ ⁻¹' s ∩ A) ∩ A=φ ⁻¹' s ∩ A := by ext x;simp [and_assoc]
          rw [c1,c2] at h1;exact h1.symm
        have hAB':∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x /\ (φ x,x) ∈ transversalRel d X0:=fun x hx=>by
          refine ⟨(h6 x hx).1,(h6 x hx).2,?_⟩
          obtain ⟨t,ht⟩:=(hBA (φ x) (h6 x hx).1).2.2;rw [(h6 x hx).2] at ht
          exact ⟨-t,by rw [<- ht,neg_vadd_vadd]⟩
        exact Or.inr ⟨B,A,hB,hA,ψ,φ,hψ,hφ,fun y hy=>⟨(hBA y hy).1,(hBA y hy).2.1⟩,
          hAB',b4,q75 hr hΦ D A B hA hB φ ψ hφ hψ h6 hBA hmp b4⟩
    have h1:=a5 (star L) R b7 hR;have h2:=congrArg star h1;simpa [star_mul] using h2.symm
  intro T hT;rw [<- SetLike.mem_coe,<- (q13 hr hΦ D).commutant.centralizer_centralizer];intro Z hZ
  have a8:Z ∈ (transversalGroupoidVN d μ X0 r hr hΦ).commutant := by
    dsimp only [transversalGroupoidVN];rw [v3];intro L hL;have hL':L ∈ (q13 hr hΦ D).commutant:=a7 L hL;have hLs':star L ∈ (q13 hr hΦ D).commutant:=star_mem hL';exact ⟨hZ L hL',hZ (star L) hLs'⟩
  exact (mem_commutant_iff.mp a8 T hT).symm
private noncomputable def q58 (μ:Measure Ω) [IsFiniteMeasure μ] (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r)) :
  Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ) :=
 haveI:IsFiniteMeasure (transverseMeasure (d:=d) μ X0 r):=q1 hr hΦ
 indicatorConstLp 2 (q8 X0)
  (by rw [q39 hr hΦ];exact measure_ne_top (transverseMeasure (d:=d) μ X0 r) Set.univ) (1:ℂ)
private lemma j8 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)):(q58 μ hr hΦ:X0 × X0 -> ℂ) =ᵐ[transversalLeftMeasure d μ X0 r hr hΦ] (Set.diagonal X0).indicator (fun _=>(1:ℂ)) := by
 unfold q58;exact indicatorConstLp_coeFn
private lemma z17 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)):⟪q58 μ hr hΦ,q58 μ hr hΦ⟫_ℂ=(((transverseMeasure (d:=d) μ X0 r Set.univ).toReal:ℝ):ℂ) := by
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ
 haveI:IsFiniteMeasure (transverseMeasure (d:=d) μ X0 r):=q1 hr hΦ
 rw [L2.inner_def]
 have h1:(∫ p,⟪q58 μ hr hΦ p,q58 μ hr hΦ p⟫_ℂ ∂ν) =
   ∫ p,(Set.diagonal X0).indicator (fun _=>(1:ℂ)) p ∂ν := by
  refine integral_congr_ae ?_
  filter_upwards [j8 hr hΦ] with p hp
  rw [hp]
  by_cases hpd:p ∈ Set.diagonal X0 <;> simp [hpd]
 rw [h1,integral_indicator_const (1:ℂ) (q8 X0),real_def,q39 hr hΦ];simp [real_smul]
private lemma v5 (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (D:k8 d μ X0 r hr hΦ) :
  let ν:=transversalLeftMeasure d μ X0 r hr hΦ
  let L_R:=transversalGroupoidVN d μ X0 r hr hΦ
  let R_R:=q13 hr hΦ D
  let S:=v2 hr hΦ D
  let J:Lp ℂ 2 ν -> Lp ℂ 2 ν:=fun ξ=>q73 (S ξ)
  let ξΔ:=q58 μ hr hΦ
  L_R=R_R.commutant ∧
  (∀ T ∈ L_R,T ξΔ=J (star T ξΔ)) ∧
  (∀ T ∈ L_R,T ξΔ=0 -> T=0) := by
 intro ν L_R R_R S J ξΔ
 classical
 have h8:MPr (Prod.swap:X0 × X0 -> X0 × X0) ν ν :=
  ⟨measurable_swap,k0 hr hΦ D⟩
 have c5:∀ ξ:Lp ℂ 2 ν,J (J ξ)=ξ:=fun ξ=>by
  dsimp only [J]
  apply Lp.ext
  have h1:=q44 (S (q73 (S ξ)));have h2:=k5 hr hΦ D (q73 (S ξ));have h3:=h8.quasiMeasurePreserving.ae_eq_comp (q44 (S ξ));have h4:=h8.quasiMeasurePreserving.ae_eq_comp (k5 hr hΦ D ξ)
  filter_upwards [h1,h2,h3,h4] with p hp1 hp2 hp3 hp4
  dsimp only [Function.comp_apply] at hp3 hp4;rw [hp1,hp2,hp3,hp4];simp
 have b4:∀ u v:Lp ℂ 2 ν,⟪J u,J v⟫_ℂ=⟪v,u⟫_ℂ:=fun u v=>by
  dsimp only [J];rw [z16];change ⟪S v,S u⟫_ℂ=⟪v,u⟫_ℂ;rw [<- aIR,<- sEA,q55 hr hΦ D]
  have h1:=congrArg (fun A:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν=>A u) (q32 hr hΦ D)
  change S (S u)=u at h1;rw [h1]
 have a3:L_R <= R_R.commutant:=q35 hr hΦ D
 have d9:R_R <= L_R.commutant := by
  intro R hR;rw [mem_commutant_iff];intro L hL;exact (mem_commutant_iff.mp (a3 hL) R hR).symm
 let a1:∀ n:ℕ,∀ x ∈ D.E n,D.φ n x ∈ D.F n /\ D.ψ n (D.φ n x)=x ∧
   (D.φ n x,x) ∈ transversalRel d X0:=fun n x hx=>by
  refine ⟨(D.hEF n x hx).1,(D.hEF n x hx).2.1,-D.τ n x,?_⟩
  rw [<- (D.hEF n x hx).2.2,neg_vadd_vadd]
 let a2:∀ n:ℕ,∀ y ∈ D.F n,D.ψ n y ∈ D.E n /\ D.φ n (D.ψ n y)=y ∧
   (D.ψ n y,y) ∈ transversalRel d X0:=fun n y hy=>by
  refine ⟨(D.hFE n y hy).1,(D.hFE n y hy).2,D.τ n (D.ψ n y),?_⟩
  have h1:=(D.hEF n (D.ψ n y) (D.hFE n y hy).1).2.2
  rwa [(D.hFE n y hy).2] at h1
 let h7:ℕ -> (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν):=fun n =>
  bisectionShiftOp d μ X0 r hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n)
   (D.ψ n) (D.φ n) (D.hψ_meas n) (D.hφ_meas n) (D.hFE n) (a1 n) (D.hmp_φ n)
 let h6:ℕ -> (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν):=fun n =>
  bisectionShiftOp d μ X0 r hr hΦ (D.E n) (D.F n) (D.hE_meas n) (D.hF_meas n)
   (D.φ n) (D.ψ n) (D.hφ_meas n) (D.hψ_meas n)
   (fun x hx=>⟨(D.hEF n x hx).1,(D.hEF n x hx).2.1⟩) (a2 n) (D.hmp_ψ n)
 have d4:∀ n,h7 n ∈ L_R:=fun n =>
  z1 (Or.inr ⟨D.F n,D.E n,D.hF_meas n,D.hE_meas n,D.ψ n,D.φ n,D.hψ_meas n,D.hφ_meas n,D.hFE n,a1 n,D.hmp_φ n,rfl⟩)
 have g8:∀ n,h6 n ∈ L_R:=fun n =>
  z1 (Or.inr ⟨D.E n,D.F n,D.hE_meas n,D.hF_meas n,D.φ n,D.ψ n,
   D.hφ_meas n,D.hψ_meas n,fun x hx=>⟨(D.hEF n x hx).1,(D.hEF n x hx).2.1⟩,
   a2 n,D.hmp_ψ n,rfl⟩)
 have b8:∀ n,star (h7 n)=h6 n:=fun n =>
  q75 hr hΦ D (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n)
   (D.ψ n) (D.φ n) (D.hψ_meas n) (D.hφ_meas n) (D.hFE n) (a1 n) (D.hmp_φ n) (D.hmp_ψ n)
 have d1:∀ n,star (h6 n)=h7 n:=fun n=>by
  rw [<- b8 n,star_star]
 let Lop (n:ℕ) (a:X0 -> ℂ) (ha:Mbl a) (C:ℝ) (hC:∀ x,‖a x‖ <= C) :
   Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  mulLeftOp ν a ha C hC*h7 n
 let Rop (n:ℕ) (a:X0 -> ℂ) (ha:Mbl a) (C:ℝ) (hC:∀ x,‖a x‖ <= C) :
   Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  (S*mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y))*S) *
  (S*h6 n*S)
 have c6:∀ n a ha C hC,Lop n a ha C hC ∈ L_R:=fun n a ha C hC =>
  L_R.mul_mem (z1 (Or.inl ⟨a,ha,C,hC,rfl⟩)) (d4 n)
 have b5:∀ n a ha C hC,Rop n a ha C hC ∈ R_R:=fun n a ha C hC =>
  R_R.mul_mem
   (z1 (Or.inl ⟨a ∘ D.ψ n,ha.comp (D.hψ_meas n),C,fun y=>hC (D.ψ n y),rfl⟩))
   (z1 (Or.inr ⟨D.E n,D.F n,D.hE_meas n,D.hF_meas n,D.φ n,D.ψ n,
    D.hφ_meas n,D.hψ_meas n,fun x hx=>⟨(D.hEF n x hx).1,(D.hEF n x hx).2.1⟩,
    a2 n,D.hmp_ψ n,rfl⟩))
 have a5:∀ n a ha C hC,
   (Lop n a ha C hC ξΔ:X0 × X0 -> ℂ) =ᵐ[ν]
    fun p=>if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then a p.1 else 0 := by
  intro n a ha C hC
  have a6:=k3 hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n)
   (D.ψ n) (D.φ n) (D.hφ_meas n) (a1 n) (D.hmp_φ n) D
  have a7:=a6.quasiMeasurePreserving.ae_eq_comp
   ((j8 hr hΦ).filter_mono (ae_mono restrict_le_self))
  have b6:∀ᵐ p ∂ν,
    (D.E n ×ˢ (Set.univ:Set X0)).indicator (fun q=>ξΔ (D.φ n q.1,q.2)) p =
     (D.E n ×ˢ (Set.univ:Set X0)).indicator
      (fun q=>(Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.φ n q.1,q.2)) p := by
   rw [ae_iff]
   have b7:{p | ¬ (D.E n ×ˢ (Set.univ:Set X0)).indicator (fun q=>ξΔ (D.φ n q.1,q.2)) p =
     (D.E n ×ˢ (Set.univ:Set X0)).indicator
      (fun q=>(Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.φ n q.1,q.2)) p} ⊆
     {p | ¬ ξΔ (D.φ n p.1,p.2) =
      (Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.φ n p.1,p.2)} ∩ (D.E n ×ˢ Set.univ) := by
    intro p hp
    by_cases h9:p ∈ D.E n ×ˢ (Set.univ:Set X0)
    · simp only [mem_ofPred_eq,iOM h9] at hp;exact ⟨hp,h9⟩
    · simp [iNM h9] at hp
   have h0:=ae_iff.mp a7;rw [restrict_apply' ((D.hE_meas n).prod mSU)] at h0;exact measure_mono_null b7 h0
  filter_upwards [q2 a ha C hC (h7 n ξΔ),z3 hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n) (D.ψ n) (D.φ n) (D.hψ_meas n) (D.hφ_meas n) (D.hFE n) (a1 n) (D.hmp_φ n) ξΔ,b6] with p h1 h2 h3
  change (mulLeftOp ν a ha C hC (h7 n ξΔ)) p=if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then a p.1 else 0
  rw [h1,h2,h3]
  by_cases h9:p.1 ∈ D.E n <;> by_cases hφ:D.φ n p.1=p.2 <;> simp [h9,hφ]
 have a0:∀ n a ha C hC,Lop n a ha C hC ξΔ=Rop n a ha C hC ξΔ := by
  intro n a ha C hC
  have d5:Rop n a ha C hC =
    S*(mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y))*h6 n)*S := by
   dsimp only [Rop];have f5:S*S=1:=q32 hr hΦ D
   calc
     (S*mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y))*S) *
         (S*h6 n*S)
        =S*mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y)) *
             (S*S)*h6 n*S := by noncomm_ring
     _=S*(mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y))*h6 n)*S := by rw [f5];noncomm_ring
  have hSξΔ:S ξΔ=ξΔ := by
   apply Lp.ext
   filter_upwards [k5 hr hΦ D ξΔ,h8.quasiMeasurePreserving.ae_eq_comp (j8 hr hΦ),j8 hr hΦ] with p h1 h2 h3
   dsimp only [Function.comp_apply] at h2;rw [h1,h2,h3]
   by_cases hpd:p.1=p.2 <;> simp [hpd,eq_comm]
  have a6:=k3 hr hΦ (D.E n) (D.F n) (D.hE_meas n) (D.hF_meas n)
   (D.φ n) (D.ψ n) (D.hψ_meas n) (a2 n) (D.hmp_ψ n) D
  have a7:=a6.quasiMeasurePreserving.ae_eq_comp
   ((j8 hr hΦ).filter_mono (ae_mono restrict_le_self))
  have b6:∀ᵐ p ∂ν,
    (D.F n ×ˢ (Set.univ:Set X0)).indicator (fun q=>ξΔ (D.ψ n q.1,q.2)) p =
     (D.F n ×ˢ (Set.univ:Set X0)).indicator
      (fun q=>(Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.ψ n q.1,q.2)) p := by
   rw [ae_iff]
   have b7:{p | ¬ (D.F n ×ˢ (Set.univ:Set X0)).indicator (fun q=>ξΔ (D.ψ n q.1,q.2)) p =
     (D.F n ×ˢ (Set.univ:Set X0)).indicator
      (fun q=>(Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.ψ n q.1,q.2)) p} ⊆
     {p | ¬ ξΔ (D.ψ n p.1,p.2) =
      (Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.ψ n p.1,p.2)} ∩ (D.F n ×ˢ Set.univ) := by
    intro p hp
    by_cases hpf:p ∈ D.F n ×ˢ (Set.univ:Set X0)
    · simp only [mem_ofPred_eq,iOM hpf] at hp;exact ⟨hp,hpf⟩
    · simp [iNM hpf] at hp
   have h0:=ae_iff.mp a7;rw [restrict_apply' ((D.hF_meas n).prod mSU)] at h0;exact measure_mono_null b7 h0
  have e0:(mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y)) (h6 n ξΔ):X0 × X0 -> ℂ) =ᵐ[ν]
    fun p=>if p.1 ∈ D.F n /\ D.ψ n p.1=p.2 then a (D.ψ n p.1) else 0 := by
   filter_upwards [q2 (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y)) (h6 n ξΔ),
    z3 hr hΦ (D.E n) (D.F n) (D.hE_meas n) (D.hF_meas n)
     (D.φ n) (D.ψ n) (D.hφ_meas n) (D.hψ_meas n)
     (fun x hx=>⟨(D.hEF n x hx).1,(D.hEF n x hx).2.1⟩) (a2 n) (D.hmp_ψ n) ξΔ,
    b6] with p h1 h2 h3
   rw [h1,h2,h3]
   by_cases hpf:p.1 ∈ D.F n <;> by_cases hψ:D.ψ n p.1=p.2 <;> simp [hpf,hψ]
  rw [d5]
  apply Lp.ext
  have l5:((S*(mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y))*h6 n)*S) ξΔ:X0 × X0 -> ℂ) =ᵐ[ν]
    fun p=>if p.2 ∈ D.F n /\ D.ψ n p.2=p.1 then a (D.ψ n p.2) else 0 := by
   have f6:(S*(mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y))*h6 n)*S) ξΔ =
     S (mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y)) (h6 n ξΔ)) := by
    change S (mulLeftOp ν (a ∘ D.ψ n) (ha.comp (D.hψ_meas n)) C (fun y=>hC (D.ψ n y)) (h6 n (S ξΔ)))=_
    rw [hSξΔ]
   rw [f6]
   filter_upwards [k5 hr hΦ D _,h8.quasiMeasurePreserving.ae_eq_comp e0] with p hp1 hp2
   dsimp only [Function.comp_apply] at hp2;rw [hp1,hp2];rfl
  filter_upwards [a5 n a ha C hC,l5] with p hL hR
  rw [hL,hR]
  by_cases h1:p.1 ∈ D.E n /\ D.φ n p.1=p.2
  · have h2:p.2 ∈ D.F n /\ D.ψ n p.2=p.1 :=
     ⟨h1.2 ▸ (D.hEF n p.1 h1.1).1,by rw [<- h1.2];exact (D.hEF n p.1 h1.1).2.1⟩
    rw [if_pos h1,if_pos h2,h2.2]
  · have h2:¬ (p.2 ∈ D.F n /\ D.ψ n p.2=p.1):=fun ⟨hpf,hψ⟩ =>
     h1 ⟨hψ ▸ (D.hFE n p.2 hpf).1,by rw [<- hψ];exact (D.hFE n p.2 hpf).2⟩
    rw [if_neg h1,if_neg h2]
 have c1:∀ n a ha C hC,
   star (Lop n a ha C hC) ξΔ=J (Lop n a ha C hC ξΔ) := by
  intro n a ha C hC
  have g3:star (Lop n a ha C hC) =
    h6 n*mulLeftOp ν (fun x=>star (a x)) (continuous_star.measurable.comp ha) C
     (fun x=>by simpa using hC x) := by
   dsimp only [Lop];rw [star_mul,b8 n,q45]
  rw [g3]
  have a6:=k3 hr hΦ (D.E n) (D.F n) (D.hE_meas n) (D.hF_meas n)
   (D.φ n) (D.ψ n) (D.hψ_meas n) (a2 n) (D.hmp_ψ n) D
  have e3:(mulLeftOp ν (fun x=>star (a x)) (continuous_star.measurable.comp ha) C
    (fun x=>by simpa using hC x) ξΔ:X0 × X0 -> ℂ) =ᵐ[ν]
    fun p=>if p.1=p.2 then star (a p.1) else 0 := by
   filter_upwards [q2 (fun x=>star (a x)) (continuous_star.measurable.comp ha) C
    (fun x=>by simpa using hC x) ξΔ,j8 hr hΦ] with p h1 h2
   rw [h1,h2]
   by_cases hpd:p.1=p.2 <;> simp [hpd]
  have d2:=a6.quasiMeasurePreserving.ae_eq_comp
   (e3.filter_mono (ae_mono restrict_le_self))
  have b6:∀ᵐ p ∂ν,
    (D.F n ×ˢ (Set.univ:Set X0)).indicator
     (fun q=>(mulLeftOp ν (fun x=>star (a x)) (continuous_star.measurable.comp ha) C
      (fun x=>by simpa using hC x) ξΔ) (D.ψ n q.1,q.2)) p =
    (D.F n ×ˢ (Set.univ:Set X0)).indicator
     (fun q=>if D.ψ n q.1=q.2 then star (a (D.ψ n q.1)) else 0) p := by
   rw [ae_iff]
   have b7:{p | ¬ (D.F n ×ˢ (Set.univ:Set X0)).indicator
     (fun q=>(mulLeftOp ν (fun x=>star (a x)) (continuous_star.measurable.comp ha) C
      (fun x=>by simpa using hC x) ξΔ) (D.ψ n q.1,q.2)) p =
     (D.F n ×ˢ (Set.univ:Set X0)).indicator
      (fun q=>if D.ψ n q.1=q.2 then star (a (D.ψ n q.1)) else 0) p} ⊆
     {p | ¬ (mulLeftOp ν (fun x=>star (a x)) (continuous_star.measurable.comp ha) C
      (fun x=>by simpa using hC x) ξΔ) (D.ψ n p.1,p.2) =
      if D.ψ n p.1=p.2 then star (a (D.ψ n p.1)) else 0} ∩ (D.F n ×ˢ Set.univ) := by
    intro p hp
    by_cases hpf:p ∈ D.F n ×ˢ (Set.univ:Set X0)
    · simp only [mem_ofPred_eq,iOM hpf] at hp;exact ⟨hp,hpf⟩
    · simp [iNM hpf] at hp
   have h0:=ae_iff.mp d2;rw [restrict_apply' ((D.hF_meas n).prod mSU)] at h0;exact measure_mono_null b7 h0
  apply Lp.ext
  filter_upwards [z3 hr hΦ (D.E n) (D.F n) (D.hE_meas n) (D.hF_meas n) (D.φ n) (D.ψ n) (D.hφ_meas n) (D.hψ_meas n)
    (fun x hx=>⟨(D.hEF n x hx).1,(D.hEF n x hx).2.1⟩) (a2 n) (D.hmp_ψ n) _,
   b6,q44 (S (Lop n a ha C hC ξΔ)),
   k5 hr hΦ D (Lop n a ha C hC ξΔ),
   h8.quasiMeasurePreserving.ae_eq_comp (a5 n a ha C hC)] with p h1 h2 h3 h4 h5
  dsimp only [Function.comp_apply] at h5
  change (h6 n (mulLeftOp ν (fun x=>star (a x)) _ C _ ξΔ)) p=(q73 (S (Lop n a ha C hC ξΔ))) p
  rw [h1,h2,h3,h4,h5]
  by_cases hpf:p.1 ∈ D.F n /\ D.ψ n p.1=p.2
  · have h9:p.2 ∈ D.E n /\ D.φ n p.2=p.1 :=
     ⟨hpf.2 ▸ (D.hFE n p.1 hpf.1).1,by rw [<- hpf.2];exact (D.hFE n p.1 hpf.1).2⟩
    simp [hpf.1,hpf.2,h9.1,h9.2]
  · have h9:¬ (p.2 ∈ D.E n /\ D.φ n p.2=p.1):=fun ⟨he,hφ⟩ =>
     hpf ⟨hφ ▸ (D.hEF n p.2 he).1,by rw [<- hφ];exact (D.hEF n p.2 he).2.1⟩
    by_cases hf1:p.1 ∈ D.F n
    · have l6:D.ψ n p.1 ≠ p.2:=fun heq=>hpf ⟨hf1,heq⟩
      simp [hf1,l6,h9]
    · simp [hf1,h9]
 have c2:∀ n a ha C hC,
   star (Rop n a ha C hC) ξΔ=J (Rop n a ha C hC ξΔ) := by
  intro n a ha C hC;rw [<- a0 n a ha C hC]
  have hSξΔ:S ξΔ=ξΔ := by
   apply Lp.ext
   filter_upwards [k5 hr hΦ D ξΔ,h8.quasiMeasurePreserving.ae_eq_comp (j8 hr hΦ),j8 hr hΦ] with p h1 h2 h3
   dsimp only [Function.comp_apply] at h2;rw [h1,h2,h3];by_cases hpd:p.1=p.2 <;> simp [hpd,eq_comm]
  have f7:star (Rop n a ha C hC) =
    S*(h7 n*mulLeftOp ν (fun y=>star (a (D.ψ n y)))
     (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
     (fun y=>by simpa using hC (D.ψ n y)))*S := by
   dsimp only [Rop];have f5:S*S=1:=q32 hr hΦ D;have l0:star S=S:=q55 hr hΦ D;rw [star_mul,star_mul,star_mul,star_mul,star_mul,l0,d1 n,q45]
   calc
     S*h7 n*S*(S*mulLeftOp ν (fun y=>star (a (D.ψ n y)))
         (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
         (fun y=>by simpa using hC (D.ψ n y))*S)
        =S*h7 n*(S*S)*mulLeftOp ν (fun y=>star (a (D.ψ n y)))
           (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
           (fun y=>by simpa using hC (D.ψ n y))*S := by noncomm_ring
     _=S*(h7 n*mulLeftOp ν (fun y=>star (a (D.ψ n y)))
           (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
           (fun y=>by simpa using hC (D.ψ n y)))*S := by rw [f5];noncomm_ring
  rw [f7]
  have a6:=k3 hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n)
   (D.ψ n) (D.φ n) (D.hφ_meas n) (a1 n) (D.hmp_φ n) D
  have e3:(mulLeftOp ν (fun y=>star (a (D.ψ n y)))
    (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
    (fun y=>by simpa using hC (D.ψ n y)) ξΔ:X0 × X0 -> ℂ) =ᵐ[ν]
    fun p=>if p.1=p.2 then star (a (D.ψ n p.1)) else 0 := by
   filter_upwards [q2 (fun y=>star (a (D.ψ n y)))
    (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
    (fun y=>by simpa using hC (D.ψ n y)) ξΔ,j8 hr hΦ] with p h1 h2
   rw [h1,h2];by_cases hpd:p.1=p.2 <;> simp [hpd]
  have d2:=a6.quasiMeasurePreserving.ae_eq_comp
   (e3.filter_mono (ae_mono restrict_le_self))
  have b6:∀ᵐ p ∂ν,
    (D.E n ×ˢ (Set.univ:Set X0)).indicator
     (fun q=>(mulLeftOp ν (fun y=>star (a (D.ψ n y)))
      (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
      (fun y=>by simpa using hC (D.ψ n y)) ξΔ) (D.φ n q.1,q.2)) p =
    (D.E n ×ˢ (Set.univ:Set X0)).indicator
     (fun q=>if D.φ n q.1=q.2 then star (a (D.ψ n (D.φ n q.1))) else 0) p := by
   rw [ae_iff]
   have b7:{p | ¬ (D.E n ×ˢ (Set.univ:Set X0)).indicator
     (fun q=>(mulLeftOp ν (fun y=>star (a (D.ψ n y)))
      (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
      (fun y=>by simpa using hC (D.ψ n y)) ξΔ) (D.φ n q.1,q.2)) p =
     (D.E n ×ˢ (Set.univ:Set X0)).indicator
      (fun q=>if D.φ n q.1=q.2 then star (a (D.ψ n (D.φ n q.1))) else 0) p} ⊆
     {p | ¬ (mulLeftOp ν (fun y=>star (a (D.ψ n y)))
      (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
      (fun y=>by simpa using hC (D.ψ n y)) ξΔ) (D.φ n p.1,p.2) =
      if D.φ n p.1=p.2 then star (a (D.ψ n (D.φ n p.1))) else 0} ∩ (D.E n ×ˢ Set.univ) := by
    intro p hp
    by_cases h9:p ∈ D.E n ×ˢ (Set.univ:Set X0)
    · simp only [mem_ofPred_eq,iOM h9] at hp;exact ⟨hp,h9⟩
    · simp [iNM h9] at hp
   have h0:=ae_iff.mp d2;rw [restrict_apply' ((D.hE_meas n).prod mSU)] at h0;exact measure_mono_null b7 h0
  have e0:(h7 n (mulLeftOp ν (fun y=>star (a (D.ψ n y)))
    (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
    (fun y=>by simpa using hC (D.ψ n y)) ξΔ):X0 × X0 -> ℂ) =ᵐ[ν]
    fun p=>if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then star (a p.1) else 0 := by
   filter_upwards [z3 hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n) (D.ψ n) (D.φ n) (D.hψ_meas n) (D.hφ_meas n) (D.hFE n) (a1 n) (D.hmp_φ n) _,b6] with p h1 h2
   rw [h1,h2]
   by_cases h9:p.1 ∈ D.E n
   · by_cases hφ:D.φ n p.1=p.2
     · simp [h9,hφ];rw [<- hφ,(D.hEF n p.1 h9).2.1]
     · simp [h9,hφ]
   · simp [h9]
  have f6:(S*(h7 n*mulLeftOp ν (fun y=>star (a (D.ψ n y)))
    (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
    (fun y=>by simpa using hC (D.ψ n y)))*S) ξΔ =
    S (h7 n (mulLeftOp ν (fun y=>star (a (D.ψ n y)))
     (continuous_star.measurable.comp (ha.comp (D.hψ_meas n))) C
     (fun y=>by simpa using hC (D.ψ n y)) ξΔ)) := by
   change S (h7 n (mulLeftOp ν _ _ _ _ (S ξΔ)))=_;rw [hSξΔ]
  rw [f6]
  apply Lp.ext
  filter_upwards [k5 hr hΦ D _,h8.quasiMeasurePreserving.ae_eq_comp e0,q44 (S (Lop n a ha C hC ξΔ)),k5 hr hΦ D (Lop n a ha C hC ξΔ),h8.quasiMeasurePreserving.ae_eq_comp (a5 n a ha C hC)] with p h1 h2 h3 h4 h5
  dsimp only [Function.comp_apply] at h2 h5
  change (S (h7 n (mulLeftOp ν (fun y=>star (a (D.ψ n y))) _ C _ ξΔ))) p =
   (q73 (S (Lop n a ha C hC ξΔ))) p
  rw [h1,h2,h3,h4,h5]
  by_cases h9:p.2 ∈ D.E n /\ D.φ n p.2=p.1 <;> simp [h9]
 have b3:∀ η:Lp ℂ 2 ν,
   (∀ (n:ℕ) (a:X0 -> ℂ) (ha:Mbl a) (C:ℝ) (hC:∀ x,‖a x‖ <= C),
    ⟪Lop n a ha C hC ξΔ,η⟫_ℂ=0) -> η=0 := by
  intro η horth;let η₀:X0 × X0 -> ℂ:=(Lp.aestronglyMeasurable η).mk η;have hη₀_meas:Mbl η₀:=(Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable;have hη₀_ae:(η:X0 × X0 -> ℂ) =ᵐ[ν] η₀:=(Lp.aestronglyMeasurable η).ae_eq_mk
  have e4:∀ n:ℕ,∀ᵐ x ∂((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)),
    η₀ (x,D.φ n x)=0 := by
   intro n
   have e5:∀ M:ℕ,∀ᵐ x ∂((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)),
     ‖η₀ (x,D.φ n x)‖ <= (M:ℝ) -> η₀ (x,D.φ n x)=0 := by
    intro M
    let a:X0 -> ℂ:=fun x=>if ‖η₀ (x,D.φ n x)‖ <= (M:ℝ) then η₀ (x,D.φ n x) else 0
    have a4:Mbl a := by
     have hf:Mbl (fun x:X0=>η₀ (x,D.φ n x)) :=
      hη₀_meas.comp (measurable_id.prodMk (D.hφ_meas n))
     exact Measurable.ite (measurableSet_le hf.norm mCs) hf mCs
    have b9:∀ x,‖a x‖ <= (M:ℝ):=fun x=>by
     dsimp only [a];split_ifs with h
     · exact h
     · simp
    have h0:=horth n a a4 (M:ℝ) b9;rw [L2.inner_def] at h0
    have e6:(∫ p,⟪Lop n a a4 (M:ℝ) b9 ξΔ p,η p⟫_ℂ ∂ν) =
      ∫ x in D.E n,(if ‖η₀ (x,D.φ n x)‖ <= (M:ℝ) then ((‖η₀ (x,D.φ n x)‖ ^ 2:ℝ):ℂ) else 0)
       ∂(transverseMeasure (d:=d) μ X0 r) := by
     have h1:(∫ p,⟪Lop n a a4 (M:ℝ) b9 ξΔ p,η p⟫_ℂ ∂ν) =
       ∫ p,(if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then ⟪a p.1,η₀ p⟫_ℂ else 0) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [a5 n a a4 (M:ℝ) b9,hη₀_ae] with p hp1 hp2
      rw [hp1,hp2]
      split_ifs <;> simp
     rw [h1];let G_n:Set (X0 × X0):=(D.E n ×ˢ Set.univ) ∩ {p:X0 × X0 | D.φ n p.1=p.2}
     have a8:MSt G_n :=
      ((D.hE_meas n).prod mSU).inter
       ((q8 X0).preimage (((D.hφ_meas n).comp measurable_fst).prodMk measurable_snd))
     have e7:ν.restrict G_n =
       ((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)).map (fun x=>(x,D.φ n x)) := by
      refine Measure.ext fun s hs=>?_
      rw [Measure.restrict_apply hs];dsimp only [ν];rw [j7 hr hΦ D,Measure.sum_apply _ (hs.inter a8)]
      have a9:∀ k,Mbl (fun x:X0=>(x,D.φ k x)):=fun k =>
       measurable_id.prodMk (D.hφ_meas k)
      have g4:∀ k:ℕ,
        ((transverseMeasure (d:=d) μ X0 r).restrict (D.E k)).map (fun x=>(x,D.φ k x)) (s ∩ G_n) =
        if k=n then
         ((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)).map (fun x=>(x,D.φ n x)) s
        else 0:=fun k=>by
       rw [map_apply (a9 k) (hs.inter a8),Measure.restrict_apply ((hs.inter a8).preimage (a9 k))]
       by_cases hkn:k=n
       · subst hkn;rw [if_pos rfl,map_apply (a9 k) hs,
          Measure.restrict_apply (hs.preimage (a9 k))]
         congr 1;ext x;simp [G_n,and_assoc]
       · rw [if_neg hkn]
         have f8:(fun x=>(x,D.φ k x)) ⁻¹' (s ∩ G_n) ∩ D.E k=∅ := by
          ext x;simp only [mem_inter_iff,mPI,G_n,mem_prod,mem_univ,and_true,mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and];rintro ⟨_,hxEn,hφeq⟩ hxEk;exact hkn (D.huniq k n x hxEk hxEn hφeq.symm)
         rw [f8,measure_empty]
      simp_rw [g4,tsum_ite_eq]
     have g5:(fun p:X0 × X0=>if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then ⟪a p.1,η₀ p⟫_ℂ else 0) =
       G_n.indicator (fun p=>⟪a p.1,η₀ p⟫_ℂ) := by
      ext p;by_cases h1:p.1 ∈ D.E n <;> by_cases h2:D.φ n p.1=p.2 <;> simp [G_n,h1,h2]
     rw [g5,integral_indicator a8,e7]
     have d6:Mbl (fun x:X0=>(x,D.φ n x)):=measurable_id.prodMk (D.hφ_meas n)
     have d7:AEStronglyMeasurable (fun p:X0 × X0=>⟪a p.1,η₀ p⟫_ℂ)
       (((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)).map (fun x=>(x,D.φ n x))) :=
      ((a4.comp measurable_fst).inner hη₀_meas).aestronglyMeasurable
     rw [integral_map d6.aemeasurable d7]
     refine integral_congr_ae (Filter.Eventually.of_forall fun x=>?_)
     dsimp only [a]
     split_ifs with hM
     · simp [inner_self_eq_norm_sq_to_K]
     · simp
    rw [e6] at h0
    have l1:(∫ x in D.E n,(if ‖η₀ (x,D.φ n x)‖ <= (M:ℝ) then ‖η₀ (x,D.φ n x)‖ ^ 2 else 0)
      ∂(transverseMeasure (d:=d) μ X0 r))=0 := by
     have g9:=congrArg (RCLike.re (K:=ℂ)) h0;rw [<- integral_re] at g9
     · simpa only [map_zero,apply_ite (RCLike.re (K:=ℂ)),RCLike.re_to_complex,
        Complex.ofReal_re] using g9
     · haveI:IsFiniteMeasure (transverseMeasure (d:=d) μ X0 r) :=
        q1 hr hΦ
       refine Integrable.of_bound ?_ ((M:ℝ) ^ 2) (Filter.Eventually.of_forall fun x=>?_)
       · have hf:Mbl (fun x:X0=>η₀ (x,D.φ n x)) :=
          hη₀_meas.comp (measurable_id.prodMk (D.hφ_meas n))
         exact (Measurable.ite (measurableSet_le hf.norm mCs) (Complex.continuous_ofReal.measurable.comp (hf.norm.pow_const 2)) mCs).aestronglyMeasurable
       · split_ifs with hM
         · rw [norm_real,Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) hM 2
         · simp
    have e8:0 ≤ᵐ[(transverseMeasure (d:=d) μ X0 r).restrict (D.E n)]
      fun x=>if ‖η₀ (x,D.φ n x)‖ <= (M:ℝ) then ‖η₀ (x,D.φ n x)‖ ^ 2 else 0 :=
     Filter.Eventually.of_forall fun x=>by dsimp only [Pi.zero_apply];split_ifs <;> positivity
    have f9:Integrable (fun x=>if ‖η₀ (x,D.φ n x)‖ <= (M:ℝ) then ‖η₀ (x,D.φ n x)‖ ^ 2 else 0)
      ((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)) := by
     haveI:IsFiniteMeasure (transverseMeasure (d:=d) μ X0 r):=q1 hr hΦ
     refine Integrable.of_bound ?_ ((M:ℝ) ^ 2) (Filter.Eventually.of_forall fun x=>?_)
     · have hf:Mbl (fun x:X0=>η₀ (x,D.φ n x)) :=
        hη₀_meas.comp (measurable_id.prodMk (D.hφ_meas n))
       exact (Measurable.ite (measurableSet_le hf.norm mCs) (hf.norm.pow_const 2) mCs).aestronglyMeasurable
     · split_ifs with hM
       · rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) hM 2
       · simp [sq_nonneg]
    have l2:=(integral_eq_zero_iff_of_nonneg_ae e8 f9).mp l1
    filter_upwards [l2] with x hx hle
    simp only [hle,↓reduceIte,Pi.zero_apply,sq_eq_zero_iff,norm_eq_zero] at hx;exact hx
   filter_upwards [ae_all_iff.mpr e5] with x hx
   exact hx ⌈‖η₀ (x,D.φ n x)‖⌉₊ (Nat.le_ceil _)
  have hη₀_zero:∀ᵐ p ∂ν,η₀ p=0 := by
   rw [ae_iff]
   have c9:MSt {p:X0 × X0 | ¬ η₀ p=0} :=
    (hη₀_meas (measurableSet_singleton 0)).compl
   dsimp only [ν];rw [j7 hr hΦ D,Measure.sum_apply _ c9]
   refine tsum_eq_zero.mpr fun n=>?_
   have l3:Mbl (fun x:X0=>(x,D.φ n x)):=measurable_id.prodMk (D.hφ_meas n)
   rw [map_apply l3 c9];exact ae_iff.mp (e4 n)
  apply Lp.ext
  filter_upwards [hη₀_ae,hη₀_zero,Lp.coeFn_zero ℂ 2 ν] with p hp1 hp2 hp3
  rw [hp1,hp2,hp3];rfl
 have d0:∀ T ∈ R_R.commutant,T ξΔ=J (star T ξΔ) := by
  intro T hT
  have d3:T ξΔ - J (star T ξΔ)=0 := by
   apply b3
   intro n a ha C hC;rw [inner_sub_right,sub_eq_zero]
   have e9:star (Rop n a ha C hC)*T=T*star (Rop n a ha C hC) :=
    mem_commutant_iff.mp hT _ (star_mem (b5 n a ha C hC))
   calc
     ⟪Lop n a ha C hC ξΔ,T ξΔ⟫_ℂ
        =⟪Rop n a ha C hC ξΔ,T ξΔ⟫_ℂ := by rw [a0]
     _=⟪ξΔ,(star (Rop n a ha C hC)) (T ξΔ)⟫_ℂ := by rw [sEA,aIR]
     _=⟪ξΔ,T ((star (Rop n a ha C hC)) ξΔ)⟫_ℂ := by
           exact congrArg (fun u=>⟪ξΔ,u⟫_ℂ)
             (congrArg (fun A:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν=>A ξΔ) e9)
     _=⟪star T ξΔ,(star (Rop n a ha C hC)) ξΔ⟫_ℂ := by rw [sEA T,<- aIL]
     _=⟪star T ξΔ,J (Rop n a ha C hC ξΔ)⟫_ℂ := by rw [c2 n a ha C hC]
     _=⟪J (J (Rop n a ha C hC ξΔ)),J (star T ξΔ)⟫_ℂ:=(b4 _ _).symm
     _=⟪Rop n a ha C hC ξΔ,J (star T ξΔ)⟫_ℂ := by rw [c5]
     _=⟪Lop n a ha C hC ξΔ,J (star T ξΔ)⟫_ℂ := by rw [a0]
  exact sub_eq_zero.mp d3
 have f0:∀ B ∈ L_R.commutant,B ξΔ=J (star B ξΔ) := by
  intro B hB
  have d3:B ξΔ - J (star B ξΔ)=0 := by
   apply b3
   intro n a ha C hC;rw [inner_sub_right,sub_eq_zero]
   have f3:star (Lop n a ha C hC)*B=B*star (Lop n a ha C hC) :=
    mem_commutant_iff.mp hB _ (star_mem (c6 n a ha C hC))
   calc
     ⟪Lop n a ha C hC ξΔ,B ξΔ⟫_ℂ
        =⟪ξΔ,(star (Lop n a ha C hC)) (B ξΔ)⟫_ℂ := by rw [sEA,aIR]
     _=⟪ξΔ,B ((star (Lop n a ha C hC)) ξΔ)⟫_ℂ := by
           exact congrArg (fun u=>⟪ξΔ,u⟫_ℂ)
             (congrArg (fun A:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν=>A ξΔ) f3)
     _=⟪star B ξΔ,(star (Lop n a ha C hC)) ξΔ⟫_ℂ := by rw [sEA B,<- aIL]
     _=⟪star B ξΔ,J (Lop n a ha C hC ξΔ)⟫_ℂ := by rw [c1 n a ha C hC]
     _=⟪J (J (Lop n a ha C hC ξΔ)),J (star B ξΔ)⟫_ℂ:=(b4 _ _).symm
     _=⟪Lop n a ha C hC ξΔ,J (star B ξΔ)⟫_ℂ := by rw [c5]
  exact sub_eq_zero.mp d3
 have d8:∀ T ∈ R_R.commutant,∀ B ∈ L_R.commutant,
   ⟪star T ξΔ,B ξΔ⟫_ℂ=⟪star B ξΔ,T ξΔ⟫_ℂ := by
  intro T hT B hB;have h1:=d0 (star T) (star_mem hT);rw [star_star] at h1;rw [h1,f0 B hB,b4]
 have g6:∀ T ∈ R_R.commutant,∀ B ∈ L_R.commutant,T*B=B*T := by
  intro T hT B hB
  have f4:∀ n2 a₂ ha₂ C₂ hC₂,
    (T*B - B*T) (Lop n2 a₂ ha₂ C₂ hC₂ ξΔ)=0 := by
   intro n2 a₂ ha₂ C₂ hC₂;let L₂:=Lop n2 a₂ ha₂ C₂ hC₂;have c3:L₂ ∈ L_R:=c6 n2 a₂ ha₂ C₂ hC₂
   apply b3
   intro n1 a₁ ha₁ C₁ hC₁;let R₁:=Rop n1 a₁ ha₁ C₁ hC₁;have c4:R₁ ∈ R_R:=b5 n1 a₁ ha₁ C₁ hC₁;rw [a0 n1 a₁ ha₁ C₁ hC₁];change ⟪R₁ ξΔ,T (B (L₂ ξΔ)) - B (T (L₂ ξΔ))⟫_ℂ=0;rw [inner_sub_right,sub_eq_zero];have g0:B*L₂=L₂*B:=(mem_commutant_iff.mp hB L₂ c3).symm;have c0:T*L₂ ∈ R_R.commutant:=R_R.commutant.mul_mem hT (a3 c3)
   have c7:star (T*L₂)*R₁=R₁*star (T*L₂) :=
    (mem_commutant_iff.mp (star_mem c0) R₁ c4).symm
   have c8:star R₁*B ∈ L_R.commutant :=
    L_R.commutant.mul_mem (d9 (star_mem c4)) hB
   calc
     ⟪R₁ ξΔ,T (B (L₂ ξΔ))⟫_ℂ
        =⟪R₁ ξΔ,(T*L₂) (B ξΔ)⟫_ℂ := by
           exact congrArg (fun u=>⟪R₁ ξΔ,T u⟫_ℂ)
             (congrArg (fun A:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν=>A ξΔ) g0)
     _=⟪(star (T*L₂)) (R₁ ξΔ),B ξΔ⟫_ℂ := by rw [sEA,<- aIL]
     _=⟪R₁ ((star (T*L₂)) ξΔ),B ξΔ⟫_ℂ := by
           exact congrArg (fun u=>⟪u,B ξΔ⟫_ℂ)
             (congrArg (fun A:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν=>A ξΔ) c7)
     _=⟪(star (T*L₂)) ξΔ,(star R₁*B) ξΔ⟫_ℂ := by
           change ⟪R₁ ((star (T*L₂)) ξΔ),B ξΔ⟫_ℂ=⟪(star (T*L₂)) ξΔ,(star R₁) (B ξΔ)⟫_ℂ;rw [sEA R₁,aIR]
     _=⟪star (star R₁*B) ξΔ,(T*L₂) ξΔ⟫_ℂ:=d8 (T*L₂) c0 (star R₁*B) c8
     _=⟪star B (R₁ ξΔ),T (L₂ ξΔ)⟫_ℂ := by rw [star_mul,star_star];rfl
     _=⟪R₁ ξΔ,B (T (L₂ ξΔ))⟫_ℂ := by rw [sEA,aIL]
  have b0:star (T*B - B*T)=0 := by
   ext1 ξ
   apply b3
   intro n a ha C hC;rw [sEA,aIR,f4 n a ha C hC,inner_zero_left]
  have g7:T*B - B*T=0 := by rw [<- star_star (T*B - B*T),b0,star_zero]
  exact sub_eq_zero.mp g7
 refine ⟨le_antisymm a3 ?_,fun T hT=>d0 T (a3 hT),?_⟩
 · intro T hT;rw [<- SetLike.mem_coe,<- L_R.centralizer_centralizer];intro B hB;exact (g6 T hT B (mem_commutant_iff.mpr hB)).symm
 · intro T hT hT0
   have b0:star T=0 := by
    ext1 ξ
    apply b3
    intro n a ha C hC;rw [sEA,aIR,a0 n a ha C hC]
    have l7:T*Rop n a ha C hC=Rop n a ha C hC*T :=
     (mem_commutant_iff.mp (a3 hT) _ (b5 n a ha C hC)).symm
    have l4:T (Rop n a ha C hC ξΔ)=0 := by
     change (T*Rop n a ha C hC) ξΔ=0;rw [l7];change Rop n a ha C hC (T ξΔ)=0;rw [hT0,map_zero]
    rw [l4,inner_zero_left]
   rw [<- star_star T,b0,star_zero]
end GroupoidCommutant
section GroupoidTypeIIOne
variable {d:ℕ} {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace.CountablySeparated Ω]
 {μ:Measure Ω} [IsFiniteMeasure μ]
 [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
 {X0:Set Ω} {r:ℝ}
private lemma j2 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)):(transversalLeftMeasure d μ X0 r hr hΦ).restrict (Set.diagonal X0)=(transverseMeasure (d:=d) μ X0 r).map (fun x:X0=>(x,x)) := by
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ;let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:MeasurableSingletonClass Ω:=MeasurableSpace.measurableSingletonClass_of_countablySeparated
 have h7:MSt (Set.diagonal X0):=q8 X0
 have h6:Mbl (fun x:X0=>(x,x)):=measurable_id.prodMk measurable_id
 refine Measure.ext fun s hs=>?_
 rw [Measure.restrict_apply hs,map_apply h6 hs]
 have h1:ν (s ∩ Set.diagonal X0) =
   ∫⁻ x:X0,Measure.count {y:X0 | (x,y) ∈ (s ∩ Set.diagonal X0) ∩ transversalRel d X0} ∂m0 := by
  dsimp only [ν,transversalLeftMeasure];exact Measure.ofMeasurable_apply _ (hs.inter h7)
 rw [h1]
 have h9:∀ x:X0,
   Measure.count {y:X0 | (x,y) ∈ (s ∩ Set.diagonal X0) ∩ transversalRel d X0} =
    ((fun z:X0=>(z,z)) ⁻¹' s).indicator 1 x:=fun x=>by
  by_cases hx:x ∈ (fun z:X0=>(z,z)) ⁻¹' s
  · rw [iOM hx]
    have h8:{y:X0 | (x,y) ∈ (s ∩ Set.diagonal X0) ∩ transversalRel d X0}={x} := by
     ext y;simp only [mem_ofPred_eq,mem_inter_iff,Set.mem_diagonal_iff,Set.mem_singleton_iff]
     constructor
     · rintro ⟨⟨_,hxy⟩,_⟩;exact hxy.symm
     · rintro rfl;exact ⟨⟨hx,rfl⟩,⟨0,zero_vadd _ _⟩⟩
    rw [h8,Measure.count_singleton];rfl
  · rw [iNM hx]
    have h8:{y:X0 | (x,y) ∈ (s ∩ Set.diagonal X0) ∩ transversalRel d X0}=∅ := by
     ext y;simp only [mem_ofPred_eq,mem_inter_iff,Set.mem_diagonal_iff,Set.mem_empty_iff_false,iff_false,not_and];rintro ⟨hxy,hEq⟩ _;rw [<- hEq] at hxy;exact hx hxy
    rw [h8,measure_empty]
 simp_rw [h9];rw [lintegral_indicator_one (hs.preimage h6)]
private lemma q61 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (D:k8 d μ X0 r hr hΦ) (n:ℕ):(transversalLeftMeasure d μ X0 r hr hΦ).restrict ((D.E n ×ˢ (Set.univ:Set X0)) ∩ {p:X0 × X0 | D.φ n p.1=p.2})=((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)).map (fun x:X0=>(x,D.φ n x)) := by
 let G_n:Set (X0 × X0):=(D.E n ×ˢ Set.univ) ∩ {p:X0 × X0 | D.φ n p.1=p.2}
 have h7:MSt G_n :=
  ((D.hE_meas n).prod mSU).inter
   ((q8 X0).preimage (((D.hφ_meas n).comp measurable_fst).prodMk measurable_snd))
 refine Measure.ext fun s hs=>?_
 rw [Measure.restrict_apply hs,j7 hr hΦ D,Measure.sum_apply _ (hs.inter h7)]
 have h6:∀ k,Mbl (fun x:X0=>(x,D.φ k x)):=fun k =>
  measurable_id.prodMk (D.hφ_meas k)
 have h9:∀ k:ℕ,
   ((transverseMeasure (d:=d) μ X0 r).restrict (D.E k)).map (fun x=>(x,D.φ k x)) (s ∩ G_n) =
   if k=n then
    ((transverseMeasure (d:=d) μ X0 r).restrict (D.E n)).map (fun x=>(x,D.φ n x)) s
   else 0:=fun k=>by
  rw [map_apply (h6 k) (hs.inter h7),Measure.restrict_apply ((hs.inter h7).preimage (h6 k))]
  by_cases hkn:k=n
  · subst hkn;rw [if_pos rfl,map_apply (h6 k) hs,
     Measure.restrict_apply (hs.preimage (h6 k))]
    congr 1;ext x;simp [G_n]
  · rw [if_neg hkn]
    have h8:(fun x=>(x,D.φ k x)) ⁻¹' (s ∩ G_n) ∩ D.E k=∅ := by
     ext x;simp only [mem_inter_iff,mPI,G_n,mem_prod,mem_univ,and_true,mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_and];rintro ⟨_,hxEn,hφeq⟩ hxEk;exact hkn (D.huniq k n x hxEk hxEn hφeq.symm)
    rw [h8,measure_empty]
 simp_rw [h9,tsum_ite_eq]
private lemma w0 {X Y:Type*} [MeasurableSpace X]
  [MeasurableSpace Y] (ν:Measure (X × Y)) {A:Set X} (hA:MSt A) :
  let f:X -> ℂ:=A.indicator (fun _=>(1:ℂ))
  have hf:Mbl f:=measurable_const.indicator hA
  have hC:∀ x,‖f x‖ <= (1:ℝ):=fun x=>by
   by_cases hx:x ∈ A <;> simp [f,hx]
  IsStarProjection (mulLeftOp ν f hf 1 hC) := by
 intro f hf hC
 refine ⟨?_,?_⟩
 · ext1 ξ;apply Lp.ext
   filter_upwards [q2 f hf 1 hC (mulLeftOp ν f hf 1 hC ξ),q2 f hf 1 hC ξ] with p h1 h2
   change (mulLeftOp ν f hf 1 hC (mulLeftOp ν f hf 1 hC ξ)) p=(mulLeftOp ν f hf 1 hC ξ) p;rw [h1,h2]
   by_cases hx:p.1 ∈ A <;> simp [f,hx]
 · change star (mulLeftOp ν f hf 1 hC)=mulLeftOp ν f hf 1 hC;rw [q45];ext1 ξ;apply Lp.ext
   filter_upwards [q2 (fun x=>star (f x)) (continuous_star.measurable.comp hf) 1
     (fun x=>by simpa using hC x) ξ,q2 f hf 1 hC ξ] with p h1 h2
   rw [h1,h2]
   by_cases hx:p.1 ∈ A <;> simp [f,hx]
private lemma q46 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) {T:Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ) →L[ℂ] Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ)} (hTM:T ∈ transversalGroupoidVN d μ X0 r hr hΦ) (hTC:T ∈ (transversalGroupoidVN d μ X0 r hr hΦ).commutant):∃ (h:X0 -> ℂ) (hh_meas:Mbl h) (hh_bdd:∀ x,‖h x‖ <= ‖T‖),T=mulLeftOp (transversalLeftMeasure d μ X0 r hr hΦ) h hh_meas ‖T‖ hh_bdd := by
 classical
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ;let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:MeasurableSingletonClass Ω:=MeasurableSpace.measurableSingletonClass_of_countablySeparated
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 let L_R:=transversalGroupoidVN d μ X0 r hr hΦ
 obtain ⟨D⟩:=w2 (d:=d) (μ:=μ) (X0:=X0) hFr hr hΦ
  (q0 hU)
 let R_R:=q13 hr hΦ D;let S:=v2 hr hΦ D;let ξΔ:=q58 μ hr hΦ;obtain ⟨hcomm_eq,_,hsep⟩:=v5 hr hΦ D
 have h9:MPr (Prod.swap:X0 × X0 -> X0 × X0) ν ν :=
  ⟨measurable_swap,k0 hr hΦ D⟩
 have b6:∀ (A:Set X0) (hA:MSt A),
   let f:X0 -> ℂ:=A.indicator (fun _=>(1:ℂ))
   let hf:Mbl f:=measurable_const.indicator hA
   let hC:∀ x,‖f x‖ <= (1:ℝ):=fun x=>by by_cases hx:x ∈ A <;> simp [f,hx]
   ⟪ξΔ,mulLeftOp ν f hf 1 hC ξΔ⟫_ℂ=(((m0 A).toReal:ℝ):ℂ) := by
  intro A hA f hf hC;rw [L2.inner_def]
  have h1:(∫ p,⟪ξΔ p,(mulLeftOp ν f hf 1 hC ξΔ) p⟫_ℂ ∂ν) =
    ∫ p,(Set.diagonal X0).indicator (fun q=>f q.1) p ∂ν := by
   refine integral_congr_ae ?_
   filter_upwards [j8 hr hΦ,q2 f hf 1 hC ξΔ] with p h1 h2
   rw [h2,h1]
   by_cases hpd:p ∈ Set.diagonal X0 <;> simp [hpd]
  rw [h1,integral_indicator (q8 X0),j2 hr hΦ]
  have h7:Mbl (fun x:X0=>(x,x)):=measurable_id.prodMk measurable_id
  have c3:AEStronglyMeasurable (fun q:X0 × X0=>f q.1) (m0.map (fun x:X0=>(x,x))) :=
   (hf.comp measurable_fst).aestronglyMeasurable
  rw [integral_map h7.aemeasurable c3];simp only [f,integral_indicator_const (1:ℂ) hA,real_def,real_smul,mul_one]
 have hSξΔ:S ξΔ=ξΔ := by
  apply Lp.ext
  filter_upwards [k5 hr hΦ D ξΔ,h9.quasiMeasurePreserving.ae_eq_comp (j8 hr hΦ),j8 hr hΦ] with p h1 h2 h3
  dsimp only [Function.comp_apply] at h2;rw [h1,h2,h3]
  by_cases hpd:p.1=p.2 <;> simp [hpd,eq_comm]
 have c4:∀ (f:X0 -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C),
   ∀ᵐ p ∂ν,f p.1*(T ξΔ) p=f p.2*(T ξΔ) p := by
  intro f hf C hC;let Mf:=mulLeftOp ν f hf C hC;have e4:Mf ∈ L_R:=z1 (Or.inl ⟨f,hf,C,hC,rfl⟩);have e5:S*Mf*S ∈ R_R:=z1 (Or.inl ⟨f,hf,C,hC,rfl⟩)
  have b7:Mf ξΔ=(S*Mf*S) ξΔ := by
   apply Lp.ext
   have h1:=q2 f hf C hC ξΔ;have h2:=k5 hr hΦ D (Mf (S ξΔ));have h3:=h9.quasiMeasurePreserving.ae_eq_comp (q2 f hf C hC ξΔ)
   filter_upwards [h1,h2,h3,j8 hr hΦ,h9.quasiMeasurePreserving.ae_eq_comp (j8 hr hΦ)] with p hp1 hp2 hp3 hp4 hp5
   dsimp only [Function.comp_apply] at hp3 hp5;change (Mf ξΔ) p=(S (Mf (S ξΔ))) p;rw [hp2,hSξΔ,hp1,hp3,hp4,hp5]
   by_cases hpd:p.1=p.2 <;> simp [hpd,eq_comm]
  have f3:Mf (T ξΔ)=(S*Mf*S) (T ξΔ) := by
   have h1:Mf*T=T*Mf:=mem_commutant_iff.mp hTC Mf e4
   have h2:(S*Mf*S)*T=T*(S*Mf*S) := by
    have d5:T ∈ R_R.commutant:=hcomm_eq ▸ hTM;exact mem_commutant_iff.mp d5 _ e5
   calc
     Mf (T ξΔ)=(Mf*T) ξΔ:=rfl
     _=(T*Mf) ξΔ := by rw [h1]
     _=T (Mf ξΔ):=rfl
     _=T ((S*Mf*S) ξΔ) := by rw [b7]
     _=(T*(S*Mf*S)) ξΔ:=rfl
     _=((S*Mf*S)*T) ξΔ := by rw [h2]
     _=(S*Mf*S) (T ξΔ):=rfl
  have c5:((S*Mf*S) (T ξΔ):X0 × X0 -> ℂ) =ᵐ[ν] fun p=>f p.2*(T ξΔ) p := by
   have h1:=k5 hr hΦ D (Mf (S (T ξΔ)));have h2:=h9.quasiMeasurePreserving.ae_eq_comp (q2 f hf C hC (S (T ξΔ)));have h3:=h9.quasiMeasurePreserving.ae_eq_comp (k5 hr hΦ D (T ξΔ))
   filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
   dsimp only [Function.comp_apply] at hp2 hp3;change (S (Mf (S (T ξΔ)))) p=f p.2*(T ξΔ) p;rw [hp1,hp2,hp3];simp
  have d0:=Lp.ext_iff.mp f3
  filter_upwards [d0,q2 f hf C hC (T ξΔ),c5] with p hp1 hp2 hp3
  rw [<- hp2,hp1,hp3]
 have a6:∀ᵐ p ∂ν,p.1 ≠ p.2 -> (T ξΔ) p=0 := by
  obtain ⟨ℱ,hℱct,hℱmeas,hℱsep⟩:=MeasurableSpace.countablySeparated_def.mp (inferInstance:MeasurableSpace.CountablySeparated Ω)
  haveI:Countable ℱ:=hℱct.to_subtype
  have e6:∀ s:ℱ,∀ᵐ p ∂ν,
    ((Subtype.val ⁻¹' s.1:Set X0).indicator (fun _=>(1:ℂ)) p.1)*(T ξΔ) p =
     ((Subtype.val ⁻¹' s.1:Set X0).indicator (fun _=>(1:ℂ)) p.2)*(T ξΔ) p:=fun s =>
   c4 _ (measurable_const.indicator ((hℱmeas s.1 s.2).preimage mSC)) 1
    (fun x=>by by_cases hx:x.1 ∈ s.1 <;> simp [hx])
  filter_upwards [ae_all_iff.mpr e6] with p hp hne
  by_contra hnz
  have d6:p.1.1 ≠ p.2.1:=fun h=>hne (Subtype.ext h)
  have d1:¬ ∀ s ∈ ℱ,p.1.1 ∈ s ↔ p.2.1 ∈ s:=fun h=>d6 (hℱsep p.1.1 trivial p.2.1 trivial h)
  push Not at d1
  obtain ⟨s,hs,hdiff⟩:=d1;have c1:=hp ⟨s,hs⟩;rcases hdiff with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp [h1,h2] at c1;exact hnz c1
  · simp [h1,h2] at c1;exact hnz c1.symm
 let g:X0 × X0 -> ℂ:=(Lp.aestronglyMeasurable (T ξΔ)).mk (T ξΔ);have a3:Mbl g:=(Lp.aestronglyMeasurable (T ξΔ)).stronglyMeasurable_mk.measurable;have c2:(T ξΔ:X0 × X0 -> ℂ) =ᵐ[ν] g:=(Lp.aestronglyMeasurable (T ξΔ)).ae_eq_mk
 let h₀:X0 -> ℂ:=fun x=>g (x,x)
 have h8:Mbl h₀:=a3.comp (measurable_id.prodMk measurable_id)
 have a2:∀ᵐ x ∂m0,‖h₀ x‖ <= ‖T‖ := by
  have d7:∀ k:ℕ,m0 {x:X0 | ‖T‖+1 / ((k:ℝ)+1) <= ‖h₀ x‖}=0 := by
   intro k
   by_contra hpos
   let A:Set X0:={x:X0 | ‖T‖+1 / ((k:ℝ)+1) <= ‖h₀ x‖};have h6:MSt A:=measurableSet_le mCs h8.norm
   let fA:X0 -> ℂ:=A.indicator (fun _=>(1:ℂ))
   have d2:Mbl fA:=measurable_const.indicator h6
   have d3:∀ x,‖fA x‖ <= (1:ℝ):=fun x=>by by_cases hx:x ∈ A <;> simp [fA,hx]
   let e:=mulLeftOp ν fA d2 1 d3;have f4:e ∈ L_R:=z1 (Or.inl ⟨fA,d2,1,d3,rfl⟩)
   have f5:T (e ξΔ)=e (T ξΔ) :=
    (congrArg (fun F:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν=>F ξΔ)
     (mem_commutant_iff.mp hTC e f4)).symm
   have a7:‖e ξΔ‖ ^ 2=(m0 A).toReal := by
    have h1:⟪e ξΔ,e ξΔ⟫_ℂ=(((m0 A).toReal:ℝ):ℂ) := by
     have a4:=w0 ν h6
     have c6:star e*e=e := by rw [a4.isSelfAdjoint.star_eq,a4.isIdempotentElem]
     calc
       ⟪e ξΔ,e ξΔ⟫_ℂ=⟪ξΔ,(star e*e) ξΔ⟫_ℂ := by
         change _=⟪ξΔ,star e (e ξΔ)⟫_ℂ;rw [sEA e,aIR]
       _=⟪ξΔ,e ξΔ⟫_ℂ := by rw [c6]
       _=(((m0 A).toReal:ℝ):ℂ):=b6 A h6
    have h2:⟪e ξΔ,e ξΔ⟫_ℂ=((‖e ξΔ‖ ^ 2:ℝ):ℂ) := by simpa [Complex.ofReal_pow] using @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (e ξΔ)
    rw [h1] at h2;exact (Complex.ofReal_inj.mp h2).symm
   have g5:‖e (T ξΔ)‖ ^ 2 <= ‖T‖ ^ 2*(m0 A).toReal := by
    rw [<- f5,<- a7]
    calc
      ‖T (e ξΔ)‖ ^ 2 <= (‖T‖*‖e ξΔ‖) ^ 2:=pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (e ξΔ)) 2
      _=‖T‖ ^ 2*‖e ξΔ‖ ^ 2 := by ring
   have g0:(‖T‖+1 / ((k:ℝ)+1)) ^ 2*(m0 A).toReal <= ‖e (T ξΔ)‖ ^ 2 := by
    have a9:‖e (T ξΔ)‖ ^ 2=∫ p,‖(e (T ξΔ)) p‖ ^ 2 ∂ν := by
     have h1:=@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (e (T ξΔ));rw [L2.inner_def] at h1;have h2:=congrArg (RCLike.re (K:=ℂ)) h1;rw [<- integral_re (L2.integrable_inner (e (T ξΔ)) (e (T ξΔ)))] at h2
     have c7:(RCLike.re (K:=ℂ)) ((RCLike.ofReal ‖e (T ξΔ)‖:ℂ) ^ 2)=‖e (T ξΔ)‖ ^ 2 := by rw [<- map_pow,RCLike.ofReal_re]
     rw [c7] at h2;rw [<- h2]
     refine integral_congr_ae (Filter.Eventually.of_forall fun p=>?_)
     have d8:(RCLike.re (K:=ℂ)) ⟪(e (T ξΔ)) p,(e (T ξΔ)) p⟫_ℂ=‖(e (T ξΔ)) p‖ ^ 2 := by rw [RCLike.re_to_complex,RCLike.inner_apply,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
     exact d8
    have a0:Integrable (fun p=>‖(e (T ξΔ)) p‖ ^ 2) ν :=
     (Lp.memLp (e (T ξΔ))).norm.integrable_sq
    have b0:Integrable ((Set.diagonal X0).indicator (fun p=>‖(e (T ξΔ)) p‖ ^ 2)) ν :=
     a0.indicator (q8 X0)
    have g3:(∫ p in Set.diagonal X0,‖(e (T ξΔ)) p‖ ^ 2 ∂ν) <= ‖e (T ξΔ)‖ ^ 2 := by
     rw [a9,<- integral_indicator (q8 X0)]
     refine integral_mono b0 a0 fun p=>?_
     by_cases hpd:p ∈ Set.diagonal X0
     · simp [hpd]
     · simp [hpd,sq_nonneg]
    have b3:(fun p:X0 × X0=>‖(e (T ξΔ)) p‖ ^ 2) =ᵐ[ν]
      fun p=>A.indicator (fun x=>‖g (x,p.2)‖ ^ 2) p.1 := by
     filter_upwards [q2 fA d2 1 d3 (T ξΔ),c2] with p h1 h2
     rw [h1,h2]
     by_cases hx:p.1 ∈ A <;> simp [fA,hx]
    have e7:(∫ p in Set.diagonal X0,‖(e (T ξΔ)) p‖ ^ 2 ∂ν) =
      ∫ x in A,‖h₀ x‖ ^ 2 ∂m0 := by
     have c8:(fun p:X0 × X0=>‖(e (T ξΔ)) p‖ ^ 2) =ᵐ[ν.restrict (Set.diagonal X0)]
       fun p=>A.indicator (fun x=>‖g (x,p.2)‖ ^ 2) p.1 :=
      ae_mono restrict_le_self b3
     rw [integral_congr_ae c8,j2 hr hΦ]
     have h7:Mbl (fun x:X0=>(x,x)):=measurable_id.prodMk measurable_id
     have f6:AEStronglyMeasurable (fun p:X0 × X0=>A.indicator (fun x=>‖g (x,p.2)‖ ^ 2) p.1)
       (m0.map (fun x:X0=>(x,x))) := by
      have d9:Mbl (fun p:X0 × X0=>A.indicator (fun x=>‖g (x,p.2)‖ ^ 2) p.1) := by
       have b4:(fun p:X0 × X0=>A.indicator (fun x=>‖g (x,p.2)‖ ^ 2) p.1) =
         (A ×ˢ (Set.univ:Set X0)).indicator (fun p=>‖g p‖ ^ 2) := by
        ext p;by_cases hx:p.1 ∈ A <;> simp [hx]
       rw [b4];exact (a3.norm.pow_const 2).indicator (h6.prod mSU)
      exact d9.aestronglyMeasurable
     rw [integral_map h7.aemeasurable f6]
     have b4:(fun x:X0=>A.indicator (fun y=>‖g (y,x)‖ ^ 2) x) =
       A.indicator (fun x=>‖h₀ x‖ ^ 2) := by
      ext x;by_cases hx:x ∈ A <;> simp [hx,h₀]
     rw [b4,integral_indicator h6]
    have b5:Integrable (fun x:X0=>‖h₀ x‖ ^ 2) (m0.restrict A) := by
     have h1:Integrable (fun p:X0 × X0=>A.indicator (fun x=>‖g (x,p.2)‖ ^ 2) p.1)
       (ν.restrict (Set.diagonal X0)) :=
      (a0.mono_measure restrict_le_self).congr
       (b3.filter_mono (ae_mono restrict_le_self))
     rw [j2 hr hΦ] at h1
     have h7:Mbl (fun x:X0=>(x,x)):=measurable_id.prodMk measurable_id
     have h2:=h1.comp_measurable h7;dsimp only [Function.comp_def] at h2
     have h3:(fun x:X0=>A.indicator (fun y=>‖g (y,x)‖ ^ 2) x) =
       A.indicator (fun x=>‖h₀ x‖ ^ 2) := by
      ext x;by_cases hx:x ∈ A <;> simp [hx,h₀]
     rw [h3] at h2;exact (integrable_indicator_iff h6).mp h2
    have g4:(‖T‖+1 / ((k:ℝ)+1)) ^ 2*(m0 A).toReal <= ∫ x in A,‖h₀ x‖ ^ 2 ∂m0 := by
     have d4:(‖T‖+1 / ((k:ℝ)+1)) ^ 2*(m0 A).toReal =
       ∫ _ in A,(‖T‖+1 / ((k:ℝ)+1)) ^ 2 ∂m0 := by
      rw [setIntegral_const,real_def,smul_eq_mul,mul_comm]
     rw [d4]
     refine setIntegral_mono_on (integrableOn_const (hs:=measure_lt_top m0 A |>.ne)) b5 h6 ?_
     intro x hx
     exact pow_le_pow_left₀ (by positivity) hx 2
    linarith
   have f9:0 < (m0 A).toReal:=ENNReal.toReal_pos hpos (measure_ne_top m0 A)
   have g6:(‖T‖+1 / ((k:ℝ)+1)) ^ 2 <= ‖T‖ ^ 2 := by nlinarith
   have f7:0 < 1 / ((k:ℝ)+1) := by positivity
   have g7:0 <= ‖T‖:=norm_nonneg T;nlinarith
  rw [ae_iff]
  have b8:{x:X0 | ¬ ‖h₀ x‖ <= ‖T‖} ⊆ ⋃ k:ℕ,{x:X0 | ‖T‖+1 / ((k:ℝ)+1) <= ‖h₀ x‖} := by
   intro x hx;simp only [mem_ofPred_eq,not_le] at hx;obtain ⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr hx)
   refine mem_iUnion.mpr ⟨k,?_⟩
   show ‖T‖+1 / ((k:ℝ)+1) <= ‖h₀ x‖
   linarith
  exact measure_mono_null b8 (measure_iUnion_null d7)
 let h:X0 -> ℂ:=fun x=>if ‖h₀ x‖ <= ‖T‖ then h₀ x else 0
 have hh_meas:Mbl h :=
  Measurable.ite (measurableSet_le h8.norm mCs) h8 mCs
 have hh_bdd:∀ x,‖h x‖ <= ‖T‖:=fun x=>by
  dsimp only [h];split_ifs with hx
  · exact hx
  · simp
 have e0:h =ᵐ[m0] h₀ := by
  filter_upwards [a2] with x hx
  simp [h,hx]
 let Mh:=mulLeftOp ν h hh_meas ‖T‖ hh_bdd;have e8:Mh ∈ L_R:=z1 (Or.inl ⟨h,hh_meas,‖T‖,hh_bdd,rfl⟩)
 have b9:T=Mh := by
  have c9:(T - Mh) ξΔ=0 := by
   apply Lp.ext
   have c0:∀ᵐ p ∂ν,p ∈ Set.diagonal X0 -> h p.1=g p := by
    let a1:Set X0:={x:X0 | ¬ h x=h₀ x};have f8:m0 a1=0:=ae_iff.mp e0
    have e3:ν ((a1 ×ˢ Set.univ) ∩ Set.diagonal X0)=0 := by
     have a5:MSt a1 :=
      (hh_meas.prodMk h8) (measurableSet_diagonal (α:=ℂ)).compl
     have e9:Mbl (fun x:X0=>(x,x)):=measurable_id.prodMk measurable_id
     have h1:=congrArg (fun m:Measure (X0 × X0)=>m (a1 ×ˢ Set.univ))
      (j2 (μ:=μ) hr hΦ)
     rw [Measure.restrict_apply (a5.prod mSU),map_apply e9 (a5.prod mSU)] at h1
     have f0:(fun x:X0=>(x,x)) ⁻¹' (a1 ×ˢ Set.univ)=a1 := by ext x;simp
     rw [f0,f8] at h1;exact h1
    rw [ae_iff]
    refine measure_mono_null (fun p hp=>?_) e3
    simp only [mem_ofPred_eq,_root_.not_imp,Set.mem_diagonal_iff] at hp
    refine ⟨⟨?_,trivial⟩,hp.1⟩
    simp only [a1,mem_ofPred_eq,h₀];intro b4
    apply hp.2
    rw [b4];exact congrArg g (Prod.ext rfl hp.1)
   filter_upwards [Lp.coeFn_sub (T ξΔ) (Mh ξΔ),c2,a6,c0,q2 h hh_meas ‖T‖ hh_bdd ξΔ,j8 hr hΦ,Lp.coeFn_zero ℂ 2 ν] with
    p b8 hp_g hp_off hp_on hp_Mh hp_d hp_0
   rw [ContinuousLinearMap.sub_apply,hp_0,b8,Pi.sub_apply,hp_Mh,hp_d]
   by_cases hpd:p.1=p.2
   · have a8:p ∈ Set.diagonal X0:=hpd;rw [iOM a8,mul_one,hp_g,hp_on a8,sub_self];rfl
   · have a8:p ∉ Set.diagonal X0:=hpd;rw [iNM a8,mul_zero,hp_off hpd,sub_self];rfl
  exact sub_eq_zero.mp (hsep (T - Mh) (L_R.sub_mem hTM e8) c9)
 exact ⟨h,hh_meas,hh_bdd,b9⟩
private lemma q81 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):IsFactor (transversalGroupoidVN d μ X0 r hr hΦ) := by
 classical
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ;let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:MeasurableSingletonClass Ω:=MeasurableSpace.measurableSingletonClass_of_countablySeparated
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 let L_R:=transversalGroupoidVN d μ X0 r hr hΦ
 obtain ⟨D⟩:=w2 (d:=d) (μ:=μ) (X0:=X0) hFr hr hΦ
  (q0 hU)
 let ξΔ:=q58 μ hr hΦ;obtain ⟨_,_,hsep⟩:=v5 hr hΦ D
 have e3:Nontrivial (Lp ℂ 2 ν) := by
  refine ⟨⟨ξΔ,0,fun h0=>?_⟩⟩
  have h1:⟪ξΔ,ξΔ⟫_ℂ=0 := by rw [h0,inner_zero_left]
  rw [z17 hr hΦ] at h1
  have d3:0 < (m0 Set.univ).toReal :=
   ENNReal.toReal_pos (w6 hr hΦ hU) (measure_ne_top m0 Set.univ)
  exact d3.ne' (Complex.ofReal_eq_zero.mp h1)
 refine ⟨e3,fun T hTM hTC=>?_⟩
 obtain ⟨h,hh_meas,hh_bdd,hT_eq_Mh⟩:=q46 hFr hr hΦ hU hTM hTC;let Mh:=mulLeftOp ν h hh_meas ‖T‖ hh_bdd;have d4:Mh ∈ L_R:=z1 (Or.inl ⟨h,hh_meas,‖T‖,hh_bdd,rfl⟩)
 have b0:∀ n:ℕ,∀ᵐ x ∂(m0.restrict (D.E n)),h (D.φ n x)=h x := by
  intro n
  let h8:∀ x ∈ D.E n,D.φ n x ∈ D.F n /\ D.ψ n (D.φ n x)=x ∧
    (D.φ n x,x) ∈ transversalRel d X0:=fun x hx=>by
   refine ⟨(D.hEF n x hx).1,(D.hEF n x hx).2.1,-D.τ n x,?_⟩
   rw [<- (D.hEF n x hx).2.2,neg_vadd_vadd]
  let h9:=bisectionShiftOp d μ X0 r hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n)
   (D.ψ n) (D.φ n) (D.hψ_meas n) (D.hφ_meas n) (D.hFE n) h8 (D.hmp_φ n)
  have c2:h9 ∈ L_R :=
   z1 (Or.inr ⟨D.F n,D.E n,D.hF_meas n,D.hE_meas n,D.ψ n,D.φ n,D.hψ_meas n,D.hφ_meas n,D.hFE n,h8,D.hmp_φ n,rfl⟩)
  have c3:Mh (h9 ξΔ)=h9 (Mh ξΔ) := by
   dsimp only [Mh];rw [<- hT_eq_Mh]
   exact (congrArg (fun F:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν=>F ξΔ)
    (mem_commutant_iff.mp hTC h9 c2)).symm
  have b8:=k3 hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n)
   (D.ψ n) (D.φ n) (D.hφ_meas n) h8 (D.hmp_φ n) D
  have c9:(Mh (h9 ξΔ):X0 × X0 -> ℂ) =ᵐ[ν]
    fun p=>if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then h p.1 else 0 := by
   have a7:=b8.quasiMeasurePreserving.ae_eq_comp
    ((j8 hr hΦ).filter_mono (ae_mono restrict_le_self))
   have b6:∀ᵐ p ∂ν,
     (D.E n ×ˢ (Set.univ:Set X0)).indicator (fun q=>ξΔ (D.φ n q.1,q.2)) p =
      (D.E n ×ˢ (Set.univ:Set X0)).indicator
       (fun q=>(Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.φ n q.1,q.2)) p := by
    rw [ae_iff]
    have h7:{p | ¬ (D.E n ×ˢ (Set.univ:Set X0)).indicator (fun q=>ξΔ (D.φ n q.1,q.2)) p =
      (D.E n ×ˢ (Set.univ:Set X0)).indicator
       (fun q=>(Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.φ n q.1,q.2)) p} ⊆
      {p | ¬ ξΔ (D.φ n p.1,p.2) =
       (Set.diagonal X0).indicator (fun _=>(1:ℂ)) (D.φ n p.1,p.2)} ∩ (D.E n ×ˢ Set.univ) := by
     intro p hp
     by_cases hpe:p ∈ D.E n ×ˢ (Set.univ:Set X0)
     · simp only [mem_ofPred_eq,iOM hpe] at hp;exact ⟨hp,hpe⟩
     · simp [iNM hpe] at hp
    have h0:=ae_iff.mp a7;rw [restrict_apply' ((D.hE_meas n).prod mSU)] at h0;exact measure_mono_null h7 h0
   filter_upwards [q2 h hh_meas ‖T‖ hh_bdd (h9 ξΔ),z3 hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n) (D.ψ n) (D.φ n) (D.hψ_meas n) (D.hφ_meas n) (D.hFE n) h8 (D.hmp_φ n) ξΔ,b6] with p h1 h2 h3
   rw [h1,h2,h3]
   by_cases hpe:p.1 ∈ D.E n <;> by_cases hφ:D.φ n p.1=p.2 <;> simp [hpe,hφ]
  have d0:(h9 (Mh ξΔ):X0 × X0 -> ℂ) =ᵐ[ν]
    fun p=>if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then h (D.φ n p.1) else 0 := by
   have d5:(Mh ξΔ:X0 × X0 -> ℂ) =ᵐ[ν] fun p=>if p.1=p.2 then h p.1 else 0 := by
    filter_upwards [q2 h hh_meas ‖T‖ hh_bdd ξΔ,j8 hr hΦ] with p h1 h2
    rw [h1,h2];by_cases hpd:p.1=p.2 <;> simp [hpd]
   have a7:=b8.quasiMeasurePreserving.ae_eq_comp
    (d5.filter_mono (ae_mono restrict_le_self))
   have b6:∀ᵐ p ∂ν,
     (D.E n ×ˢ (Set.univ:Set X0)).indicator (fun q=>(Mh ξΔ) (D.φ n q.1,q.2)) p =
      (D.E n ×ˢ (Set.univ:Set X0)).indicator
       (fun q=>if D.φ n q.1=q.2 then h (D.φ n q.1) else 0) p := by
    rw [ae_iff]
    have h7:{p | ¬ (D.E n ×ˢ (Set.univ:Set X0)).indicator (fun q=>(Mh ξΔ) (D.φ n q.1,q.2)) p =
      (D.E n ×ˢ (Set.univ:Set X0)).indicator
       (fun q=>if D.φ n q.1=q.2 then h (D.φ n q.1) else 0) p} ⊆
      {p | ¬ (Mh ξΔ) (D.φ n p.1,p.2)=if D.φ n p.1=p.2 then h (D.φ n p.1) else 0} ∩
       (D.E n ×ˢ Set.univ) := by
     intro p hp
     by_cases hpe:p ∈ D.E n ×ˢ (Set.univ:Set X0)
     · simp only [mem_ofPred_eq,iOM hpe] at hp;exact ⟨hp,hpe⟩
     · simp [iNM hpe] at hp
    have h0:=ae_iff.mp a7;rw [restrict_apply' ((D.hE_meas n).prod mSU)] at h0;exact measure_mono_null h7 h0
   filter_upwards [z3 hr hΦ (D.F n) (D.E n) (D.hF_meas n) (D.hE_meas n) (D.ψ n) (D.φ n) (D.hψ_meas n) (D.hφ_meas n) (D.hFE n) h8 (D.hmp_φ n) (Mh ξΔ),b6] with p h1 h2
   rw [h1,h2]
   by_cases hpe:p.1 ∈ D.E n <;> by_cases hφ:D.φ n p.1=p.2 <;> simp [hpe,hφ]
  have c4:∀ᵐ p ∂ν,p.1 ∈ D.E n /\ D.φ n p.1=p.2 -> h (D.φ n p.1)=h p.1 := by
   filter_upwards [Lp.ext_iff.mp c3,c9,d0] with p h1 h2 h3 hp
   have e4:(if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then h p.1 else 0) =
     (if p.1 ∈ D.E n /\ D.φ n p.1=p.2 then h (D.φ n p.1) else 0) := by
    rw [<- h2,h1,h3]
   simpa [hp] using e4.symm
  let G_n:Set (X0 × X0):=(D.E n ×ˢ Set.univ) ∩ {p:X0 × X0 | D.φ n p.1=p.2};let Bad:Set (X0 × X0):={p:X0 × X0 | ¬ h p.2=h p.1}
  have a3:MSt Bad :=
   (measurableSet_diagonal (α:=ℂ)).compl.preimage ((hh_meas.comp measurable_snd).prodMk (hh_meas.comp measurable_fst))
  have a4:(ν.restrict G_n) Bad=0 := by
   rw [Measure.restrict_apply a3]
   have h7:Bad ∩ G_n ⊆ {p:X0 × X0 | ¬ (p.1 ∈ D.E n /\ D.φ n p.1=p.2 -> h (D.φ n p.1)=h p.1)} := by
    rintro p ⟨hbad,⟨hxE,_⟩,hφ⟩;simp only [mem_ofPred_eq,_root_.not_imp]
    exact ⟨⟨hxE,hφ⟩,fun heq=>hbad (hφ ▸ heq)⟩
   exact measure_mono_null h7 (ae_iff.mp c4)
  have b3:Mbl (fun x:X0=>(x,D.φ n x)):=measurable_id.prodMk (D.hφ_meas n)
  rw [q61 hr hΦ D n,map_apply b3 a3] at a4;exact ae_iff.mpr a4
 have a0:∀ (u:X0 -> ℝ),Mbl u -> (∀ x,|u x| <= ‖T‖) →
   (∀ n:ℕ,∀ᵐ x ∂(m0.restrict (D.E n)),u (D.φ n x)=u x) →
   ∃ c:ℝ,u =ᵐ[m0] fun _=>c := by
  intro u hu hubdd hu_inv
  have b4:∀ t:ℝ,m0 {x:X0 | u x <= t}=0 \/ m0 {x:X0 | u x <= t}ᶜ=0 := by
   intro t;let B:Set X0:={x:X0 | u x <= t};have b9:MSt B:=measurableSet_le hu mCs;let h6:Set X0:=⋃ n:ℕ,D.E n ∩ (D.φ n) ⁻¹' B
   have a8:MSt h6 :=
    MeasurableSet.iUnion fun n=>(D.hE_meas n).inter (b9.preimage (D.hφ_meas n))
   have d6:∀ x y:X0,x ∈ h6 -> (x,y) ∈ transversalRel d X0 -> y ∈ h6 := by
    intro x y hx hxy;rcases mem_iUnion.mp hx with ⟨n,hxE,hφB⟩;have e5:(x,D.φ n x) ∈ transversalRel d X0:=(D.hcover x (D.φ n x)).mpr ⟨n,hxE,rfl⟩
    have e6:(y,D.φ n x) ∈ transversalRel d X0 := by
     rcases hxy with ⟨t1,ht₁⟩;rcases e5 with ⟨t2,ht₂⟩
     exact ⟨t2 - t1,by rw [sub_eq_add_neg,add_vadd,<- ht₁,neg_vadd_vadd,ht₂]⟩
    obtain ⟨m,hyE,hφm⟩:=(D.hcover y (D.φ n x)).mp e6
    refine mem_iUnion.mpr ⟨m,hyE,?_⟩
    show D.φ m y ∈ B;rw [hφm];exact hφB
   have b5:B ⊆ h6:=fun x hx=>by
    obtain ⟨n,hxE,hφx⟩:=(D.hcover x x).mp ⟨0,zero_vadd _ _⟩
    refine mem_iUnion.mpr ⟨n,hxE,?_⟩
    show D.φ n x ∈ B;rw [hφx];exact hx
   have a1:m0 (h6 \ B)=0 := by
    have h7:h6 \ B ⊆ ⋃ n:ℕ,{x:X0 | x ∈ D.E n /\ ¬ u (D.φ n x)=u x} := by
     rintro x ⟨hxSat,hxnotB⟩;rcases mem_iUnion.mp hxSat with ⟨n,hxE,hφB⟩
     refine mem_iUnion.mpr ⟨n,hxE,fun heq=>hxnotB ?_⟩
     show u x <= t;rw [<- heq];exact hφB
    refine measure_mono_null h7 (measure_iUnion_null fun n=>?_)
    have h0:=ae_iff.mp (hu_inv n);rw [restrict_apply' (D.hE_meas n)] at h0
    exact measure_mono_null (fun x (hx:x ∈ D.E n /\ ¬ u (D.φ n x)=u x) =>
     (⟨hx.2,hx.1⟩:¬ u (D.φ n x)=u x /\ x ∈ D.E n)) h0
   have a9:m0 B=m0 h6 := by
    apply le_antisymm (measure_mono b5)
    calc
      m0 h6 <= m0 (B ∪ (h6 \ B)):=measure_mono fun x hx=>by
        by_cases h:x ∈ B <;> simp [hx,h]
      _ <= m0 B+m0 (h6 \ B):=measure_union_le _ _
      _=m0 B := by rw [a1,add_zero]
   have c5:m0 Bᶜ=m0 h6ᶜ := by
    apply le_antisymm _ (measure_mono (Set.compl_subset_compl.mpr b5))
    calc
      m0 Bᶜ <= m0 (h6ᶜ ∪ (h6 \ B)):=measure_mono fun x hx=>by
        by_cases h:x ∈ h6
        · exact Or.inr ⟨h,hx⟩
        · exact Or.inl h
      _ <= m0 h6ᶜ+m0 (h6 \ B):=measure_union_le _ _
      _=m0 h6ᶜ := by rw [a1,add_zero]
   rw [a9,c5];exact q99 hr hΦ a8 d6
  let S_u:Set ℝ:={t:ℝ | m0 {x:X0 | u x <= t} ≠ 0}
  have c6:S_u.Nonempty := by
   refine ⟨‖T‖,?_⟩
   have d1:{x:X0 | u x <= ‖T‖}=Set.univ := by ext x;simp [(abs_le.mp (hubdd x)).2]
   show m0 {x:X0 | u x <= ‖T‖} ≠ 0
   rw [d1];exact w6 hr hΦ hU
  have a5:BddBelow S_u := by
   refine ⟨-‖T‖ - 1,fun t ht=>?_⟩
   by_contra hlt;push Not at hlt
   have c7:{x:X0 | u x <= t}=∅ := by
    ext x;simp only [mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_le];linarith [(abs_le.mp (hubdd x)).1]
   exact ht (by rw [c7,measure_empty])
  let c:=sInf S_u
  refine ⟨c,?_⟩
  have d7:m0 {x:X0 | u x < c}=0 := by
   have h7:{x:X0 | u x < c} ⊆ ⋃ k:ℕ,{x:X0 | u x <= c - 1 / ((k:ℝ)+1)} := by
    intro x hx;have hpos':(0:ℝ) < c - u x:=sub_pos.mpr hx;obtain ⟨k,hk⟩:=exists_nat_one_div_lt hpos'
    refine mem_iUnion.mpr ⟨k,?_⟩
    show u x <= c - 1 / ((k:ℝ)+1);linarith
   refine measure_mono_null h7 (measure_iUnion_null fun k=>?_)
   by_contra c8
   have d8:c - 1 / ((k:ℝ)+1) ∈ S_u:=c8;have e8:=csInf_le a5 d8
   have:(0:ℝ) < 1 / ((k:ℝ)+1) := by positivity
   linarith
  have d9:m0 {x:X0 | c < u x}=0 := by
   have h7:{x:X0 | c < u x} ⊆ ⋃ k:ℕ,{x:X0 | u x <= c+1 / ((k:ℝ)+1)}ᶜ := by
    intro x hx;have hpos':(0:ℝ) < u x - c:=sub_pos.mpr hx;obtain ⟨k,hk⟩:=exists_nat_one_div_lt hpos'
    exact mem_iUnion.mpr ⟨k,by show ¬ u x <= c+1 / ((k:ℝ)+1);linarith⟩
   refine measure_mono_null h7 (measure_iUnion_null fun k=>?_)
   have d2:c < c+1 / ((k:ℝ)+1) := by
    have h1:(0:ℝ) < 1 / ((k:ℝ)+1) := by positivity
    linarith
   obtain ⟨t,htS,htle⟩:=(csInf_lt_iff a5 c6).mp d2
   have c8:m0 {x:X0 | u x <= c+1 / ((k:ℝ)+1)} ≠ 0:=fun h0 =>
    htS (measure_mono_null (fun x hx=>le_trans hx htle.le) h0)
   rcases b4 (c+1 / ((k:ℝ)+1)) with h0 | hc0
   · exact absurd h0 c8
   · exact hc0
  show ∀ᵐ x ∂m0,u x=c
  rw [ae_iff]
  have h7:{x:X0 | ¬ u x=c} ⊆ {x:X0 | u x < c} ∪ {x:X0 | c < u x}:=fun x hx =>
   lt_or_gt_of_ne hx
  exact measure_mono_null h7 (measure_union_null d7 d9)
 obtain ⟨cr,hcr⟩:=a0 (fun x=>(h x).re) (Complex.continuous_re.measurable.comp hh_meas)
  (fun x=>(Complex.abs_re_le_norm (h x)).trans (hh_bdd x))
  (fun n=>by filter_upwards [b0 n] with x hx;exact congrArg Complex.re hx)
 obtain ⟨ci,hci⟩:=a0 (fun x=>(h x).im) (Complex.continuous_im.measurable.comp hh_meas)
  (fun x=>(Complex.abs_im_le_norm (h x)).trans (hh_bdd x))
  (fun n=>by filter_upwards [b0 n] with x hx;exact congrArg Complex.im hx)
 let c:ℂ:=⟨cr,ci⟩
 have b7:h =ᵐ[m0] fun _=>c := by
  filter_upwards [hcr,hci] with x h1 h2
  exact Complex.ext h1 h2
 refine ⟨c,?_⟩
 rw [hT_eq_Mh]
 have a1:(Mh - c • (1:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)) ξΔ=0 := by
  apply Lp.ext
  have c0:∀ᵐ p ∂ν,p ∈ Set.diagonal X0 -> h p.1=c := by
   let a2:Set X0:={x:X0 | ¬ h x=c};have a6:MSt a2:=(hh_meas (measurableSet_singleton c)).compl;have e7:m0 a2=0:=ae_iff.mp b7
   have a4:ν ((a2 ×ˢ Set.univ) ∩ Set.diagonal X0)=0 := by
    have h1:=congrArg (fun m:Measure (X0 × X0)=>m (a2 ×ˢ Set.univ))
     (j2 (μ:=μ) hr hΦ)
    have c1:Mbl (fun x:X0=>(x,x)):=measurable_id.prodMk measurable_id
    rw [Measure.restrict_apply (a6.prod mSU),map_apply c1 (a6.prod mSU)] at h1
    have e0:(fun x:X0=>(x,x)) ⁻¹' (a2 ×ˢ Set.univ)=a2 := by ext x;simp
    rw [e0,e7] at h1;exact h1
   rw [ae_iff]
   refine measure_mono_null (fun p hp=>?_) a4
   simp only [mem_ofPred_eq,_root_.not_imp] at hp;exact ⟨⟨hp.2,trivial⟩,hp.1⟩
  filter_upwards [Lp.coeFn_sub (Mh ξΔ) (c • ξΔ),q2 h hh_meas ‖T‖ hh_bdd ξΔ,Lp.coeFn_smul c ξΔ,j8 hr hΦ,c0,Lp.coeFn_zero ℂ 2 ν] with
   p h7 hMh hsm hd hc h0
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,h0,h7,Pi.sub_apply,hMh,hsm,Pi.smul_apply,smul_eq_mul,hd]
  by_cases hpd:p ∈ Set.diagonal X0
  · rw [iOM hpd,mul_one,mul_one,hc hpd,sub_self];rfl
  · rw [iNM hpd,mul_zero,mul_zero,sub_self];rfl
 exact sub_eq_zero.mp (hsep (Mh - c • 1) (L_R.sub_mem d4 (L_R.toStarSubalgebra.algebraMap_mem' c)) a1)
lemma transversalGroupoidVN_isTypeIIOneFactor [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hd:0 < d) (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):IsTypeIIOneFactor (transversalGroupoidVN d μ X0 r hr hΦ) := by
 classical
 let ν:=transversalLeftMeasure d μ X0 r hr hΦ;let m0:=transverseMeasure (d:=d) μ X0 r
 haveI:MeasurableSingletonClass Ω:=MeasurableSpace.measurableSingletonClass_of_countablySeparated
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 let L_R:=transversalGroupoidVN d μ X0 r hr hΦ
 obtain ⟨D⟩:=w2 (d:=d) (μ:=μ) (X0:=X0) hFr hr hΦ
  (q0 hU)
 let S:=v2 hr hΦ D
 let J:Lp ℂ 2 ν -> Lp ℂ 2 ν:=fun ξ=>q73 (S ξ)
 let ξΔ:=q58 μ hr hΦ;obtain ⟨_,hT_J,hsep⟩:=v5 hr hΦ D
 have a2:∀ u v:Lp ℂ 2 ν,⟪J u,J v⟫_ℂ=⟪v,u⟫_ℂ:=fun u v=>by
  dsimp only [J];rw [z16];change ⟪S v,S u⟫_ℂ=⟪v,u⟫_ℂ;rw [<- aIR,<- sEA,q55 hr hΦ D]
  have h1:=congrArg (fun A:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν=>A u) (q32 hr hΦ D)
  change S (S u)=u at h1;rw [h1]
 let τ:(Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) -> ℂ:=fun T=>⟪ξΔ,T ξΔ⟫_ℂ
 have a0:∀ A ∈ L_R,∀ B ∈ L_R,τ (A*B)=τ (B*A):=fun A hA B hB=>by
  dsimp only [τ]
  have hA':star A ξΔ=J (A ξΔ) := by
   have:=hT_J (star A) (star_mem hA);rwa [star_star] at this
  calc
    ⟪ξΔ,(A*B) ξΔ⟫_ℂ
       =⟪star A ξΔ,B ξΔ⟫_ℂ := by
          change ⟪ξΔ,A (B ξΔ)⟫_ℂ=_;rw [sEA A,<- aIL]
    _=⟪J (A ξΔ),J (star B ξΔ)⟫_ℂ := by rw [hA',hT_J B hB]
    _=⟪star B ξΔ,A ξΔ⟫_ℂ:=a2 _ _
    _=⟪ξΔ,(B*A) ξΔ⟫_ℂ := by
          change _=⟪ξΔ,B (A ξΔ)⟫_ℂ;rw [sEA B,aIL]
 have h6:∀ p ∈ L_R,IsStarProjection p →
   0 <= (τ p).re /\ ((τ p).re=0 ↔ p=0):=fun p a7 hp=>by
  have b8:τ p=((‖p ξΔ‖ ^ 2:ℝ):ℂ) := by
   dsimp only [τ]
   have b9:star p*p=p := by rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem]
   calc
     ⟪ξΔ,p ξΔ⟫_ℂ=⟪ξΔ,(star p*p) ξΔ⟫_ℂ := by rw [b9]
     _=⟪p ξΔ,p ξΔ⟫_ℂ := by
           change ⟪ξΔ,star p (p ξΔ)⟫_ℂ=_;rw [sEA p,aIR]
     _=((‖p ξΔ‖ ^ 2:ℝ):ℂ) := by simpa [Complex.ofReal_pow] using @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (p ξΔ)
  rw [b8,Complex.ofReal_re]
  refine ⟨sq_nonneg _,?_⟩
  constructor
  · intro h0;exact hsep p a7 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · rintro rfl;simp
 have a3:∀ (A:Set X0) (hA:MSt A),
   let f:X0 -> ℂ:=A.indicator (fun _=>(1:ℂ))
   let hf:Mbl f:=measurable_const.indicator hA
   let hC:∀ x,‖f x‖ <= (1:ℝ):=fun x=>by by_cases hx:x ∈ A <;> simp [f,hx]
   τ (mulLeftOp ν f hf 1 hC)=(((m0 A).toReal:ℝ):ℂ) := by
  intro A hA f hf hC;dsimp only [τ];rw [L2.inner_def]
  have h1:(∫ p,⟪ξΔ p,(mulLeftOp ν f hf 1 hC ξΔ) p⟫_ℂ ∂ν) =
    ∫ p,(Set.diagonal X0).indicator (fun q=>f q.1) p ∂ν := by
   refine integral_congr_ae ?_
   filter_upwards [j8 hr hΦ,q2 f hf 1 hC ξΔ] with p h1 h2
   rw [h2,h1]
   by_cases hpd:p ∈ Set.diagonal X0 <;> simp [hpd]
  rw [h1,integral_indicator (q8 X0),j2 hr hΦ]
  have a1:Mbl (fun x:X0=>(x,x)):=measurable_id.prodMk measurable_id
  have a4:AEStronglyMeasurable (fun q:X0 × X0=>f q.1) (m0.map (fun x:X0=>(x,x))) :=
   (hf.comp measurable_fst).aestronglyMeasurable
  rw [integral_map a1.aemeasurable a4];simp only [f,integral_indicator_const (1:ℂ) hA,real_def,real_smul,mul_one]
 have h8:IsFactor L_R:=q81 hFr hr hΦ hU
 have b3:IsFiniteProjection L_R 1 := by
  refine ⟨L_R.one_mem,⟨one_mul 1,star_one _⟩,fun v hvM hvv _=>?_⟩
  let p:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν:=1 - v*star v;have a7:p ∈ L_R:=L_R.sub_mem L_R.one_mem (L_R.mul_mem hvM (L_R.toStarSubalgebra.star_mem' hvM))
  have h7:IsStarProjection (v*star v) := by
   refine ⟨?_,?_⟩
   · calc
      (v*star v)*(v*star v)=v*(star v*v)*star v := by noncomm_ring
      _=v*1*star v := by rw [hvv]
      _=v*star v := by simp
   · change star (v*star v)=v*star v;simp
  have a5:IsStarProjection p := by
   refine ⟨?_,?_⟩
   · change (1 - v*star v)*(1 - v*star v)=1 - v*star v;rw [mul_sub,sub_mul,sub_mul,one_mul,mul_one,show (v*star v)*(v*star v)=v*star v from h7.isIdempotentElem]
     abel
   · change star (1 - v*star v)=1 - v*star v;rw [star_sub,star_one,h7.isSelfAdjoint.star_eq]
  have a6:τ p=0 := by
   dsimp only [τ,p];change ⟪ξΔ,ξΔ - (v*star v) ξΔ⟫_ℂ=0;rw [inner_sub_right,sub_eq_zero];have:=a0 v hvM (star v) (star_mem hvM);dsimp only [τ] at this;rw [this,hvv];rfl
  have c0:p=0:=(h6 p a7 a5).2.mp (by rw [a6];simp)
  exact (sub_eq_zero.mp c0).symm
 have a8:∀ p:Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,IsAbelianProjection L_R p -> p=0 := by
  refine q66 h8 τ a0
   (fun a b=>by dsimp only [τ];change ⟪ξΔ,a ξΔ - b ξΔ⟫_ℂ=_;rw [inner_sub_right])
   h6 (fun ε hε=>?_)
  obtain ⟨A,hA_meas,hA_pos,hA_lt⟩:=q72 hd hFr hr hΦ hU ε hε
  let fA:X0 -> ℂ:=A.indicator (fun _=>(1:ℂ))
  have b4:Mbl fA:=measurable_const.indicator hA_meas
  have b5:∀ x,‖fA x‖ <= (1:ℝ):=fun x=>by by_cases hx:x ∈ A <;> simp [fA,hx]
  let e:=mulLeftOp ν fA b4 1 b5;have b6:e ∈ L_R:=z1 (Or.inl ⟨fA,b4,1,b5,rfl⟩);have h9:IsStarProjection e:=w0 ν hA_meas
  have a9:(τ e).re=(m0 A).toReal := by rw [a3 A hA_meas,Complex.ofReal_re]
  have c1:0 < (m0 A).toReal:=ENNReal.toReal_pos hA_pos.ne' (measure_ne_top m0 A)
  have b0:e ≠ 0:=fun h0=>by
   have:(τ e).re=0:=(h6 e b6 h9).2.mpr h0;linarith
  have b7:(m0 A).toReal < ε:=ENNReal.toReal_lt_of_lt_ofReal hA_lt;exact ⟨e,b6,h9,b0,a9 ▸ b7⟩
 exact ⟨h8,b3,a8⟩
end GroupoidTypeIIOne
section TransformationCorner
variable {d:ℕ} {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace.CountablySeparated Ω]
 {μ:Measure Ω} [IsFiniteMeasure μ]
 [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
 {X0:Set Ω} {r:ℝ}
private lemma k9 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (t:Fin d -> ℝ) (ξ:Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ)))):(actionShiftOp d μ t ξ:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[μ.prod (volume:Measure (Fin d -> ℝ))] fun p=>ξ (t +ᵥ p.1,p.2 - t) := by
 unfold actionShiftOp;exact Lp.coeFn_compMeasurePreserving ξ _
private lemma w9 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (t:Fin d -> ℝ):MPr (fun p:Ω × (Fin d -> ℝ)=>(t +ᵥ p.1,p.2 - t)) (μ.prod (volume:Measure (Fin d -> ℝ))) (μ.prod (volume:Measure (Fin d -> ℝ))) := by
 have h6:MPr (fun ω:Ω=>t +ᵥ ω) μ μ :=
  ⟨measurable_const_vadd t,Measure.ext fun s hs=>by
   rw [map_apply (measurable_const_vadd t) hs];exact VAddInvariantMeasure.measure_preimage_vadd t hs⟩
 exact h6.prod (measurePreserving_sub_right (volume:Measure (Fin d -> ℝ)) t)
private lemma z18 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (t1 t2:Fin d -> ℝ):actionShiftOp d μ t1*actionShiftOp d μ t2=actionShiftOp d μ (t1+t2) := by
 ext1 ξ
 apply Lp.ext
 have h1:=k9 (μ:=μ) t1 (actionShiftOp d μ t2 ξ)
 have h2:=(w9 (μ:=μ) t1).quasiMeasurePreserving.ae_eq_comp
  (k9 (μ:=μ) t2 ξ)
 have h3:=k9 (μ:=μ) (t1+t2) ξ
 filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
 dsimp only [Function.comp_apply] at hp2;change (actionShiftOp d μ t1 (actionShiftOp d μ t2 ξ)) p=(actionShiftOp d μ (t1+t2) ξ) p;rw [hp1,hp2,hp3,add_comm t1 t2,add_vadd,sub_sub,add_comm t1 t2]
private lemma q64 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (t:Fin d -> ℝ):star (actionShiftOp d μ t)=actionShiftOp d μ (-t) := by
 let nM:=μ.prod (volume:Measure (Fin d -> ℝ));have h7:=w9 (μ:=μ) t;have hmp':=w9 (μ:=μ) (-t)
 refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun v=>?_
 rw [sEA,aIL,L2.inner_def,L2.inner_def]
 have h1:(∫ p,⟪u p,(actionShiftOp d μ t v) p⟫_ℂ ∂nM) =
   ∫ p,⟪u p,v (t +ᵥ p.1,p.2 - t)⟫_ℂ ∂nM := by
  refine integral_congr_ae ?_
  filter_upwards [k9 (μ:=μ) t v] with p hp;rw [hp]
 have h2:(∫ p,⟪(actionShiftOp d μ (-t) u) p,v p⟫_ℂ ∂nM) =
   ∫ p,⟪u ((-t) +ᵥ p.1,p.2 - (-t)),v p⟫_ℂ ∂nM := by
  refine integral_congr_ae ?_
  filter_upwards [k9 (μ:=μ) (-t) u] with p hp;rw [hp]
 rw [h1,h2]
 have h8:AEStronglyMeasurable (fun p:Ω × (Fin d -> ℝ)=>⟪u ((-t) +ᵥ p.1,p.2 - (-t)),v p⟫_ℂ)
   (nM.map (fun p:Ω × (Fin d -> ℝ)=>(t +ᵥ p.1,p.2 - t))) := by
  rw [h7.map_eq];exact ((Lp.aestronglyMeasurable u).comp_measurePreserving hmp').inner (Lp.aestronglyMeasurable v)
 have h6:=integral_map (μ:=nM)
  (φ:=fun p:Ω × (Fin d -> ℝ)=>(t +ᵥ p.1,p.2 - t)) h7.measurable.aemeasurable h8
 rw [h7.map_eq] at h6;rw [h6]
 refine integral_congr_ae (Filter.Eventually.of_forall fun p=>?_)
 simp [neg_vadd_vadd]
private lemma v6 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K:Submodule ℂ H):K.topologicalClosureᗮ=Kᗮ := by
 apply le_antisymm
 · intro x hx;rw [mem_orthogonal] at hx ⊢
   exact fun y hy=>hx y (Submodule.le_topologicalClosure K hy)
 · intro x hx;rw [mem_orthogonal] at hx ⊢;intro y hy
   have h6:IsClosed {z:H | ⟪z,x⟫_ℂ=0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
   have h7:(K:Set H) ⊆ {z:H | ⟪z,x⟫_ℂ=0}:=fun z hz=>hx z hz
   exact closure_minimal h7 h6 hy
private def v7 (d:ℕ) {Ω:Type} [AddAction (Fin d -> ℝ) Ω] (X0:Set Ω) (r:ℝ):Set Ω :=
 ⋃ q:Fin d -> ℚ,(fun ω:Ω=>(fun i=>(q i:ℝ)) +ᵥ ω) ⁻¹' Set.range (flowBoxMap (d:=d) X0 r)
private lemma z12 (hΦ:MEm (flowBoxMap (d:=d) X0 r)) :
  MSt (v7 d X0 r) :=
 MeasurableSet.iUnion fun q=>hΦ.measurableSet_range.preimage (measurable_const_vadd _)
private lemma q82 (hr:0 < r) {t:Fin d -> ℝ} {ω:Ω} (hω:ω ∈ v7 d X0 r):t +ᵥ ω ∈ v7 d X0 r := by
 rcases mem_iUnion.mp hω with ⟨q,⟨⟨x,b⟩,hEq⟩⟩
 have h6:∀ i:Fin d,∃ q':ℚ,(q':ℝ)+(t i+b.1 i - (q i:ℝ)) ∈ Set.Ioo (-r) r:=fun i=>by
  obtain ⟨q',h1,h2⟩:=exists_rat_btwn
   (show -(t i+b.1 i - (q i:ℝ)) - r < -(t i+b.1 i - (q i:ℝ))+r by linarith)
  exact ⟨q',by constructor <;> linarith⟩
 choose q' hq' using h6
 refine mem_iUnion.mpr ⟨q',⟨(x,⟨fun i=>(q' i:ℝ)+(t i+b.1 i - (q i:ℝ)),
  fun i _=>hq' i⟩),?_⟩⟩
 change (fun i=>(q' i:ℝ)+(t i+b.1 i - (q i:ℝ))) +ᵥ (x:Ω)=(fun i=>(q' i:ℝ)) +ᵥ (t +ᵥ ω)
 have hωeq:ω=(b.1 - fun i=>(q i:ℝ)) +ᵥ (x:Ω) := by
  have h1:b.1 +ᵥ (x:Ω)=(fun i=>(q i:ℝ)) +ᵥ ω:=hEq
  rw [sub_eq_add_neg,add_comm,add_vadd,h1,neg_vadd_vadd]
 rw [hωeq,<- add_vadd,<- add_vadd];congr 1;ext i;simp;ring
private lemma q83 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):μ (v7 d X0 r)ᶜ=0 := by
 have h6:0 < r / 3 := by positivity
 have h7:r / 3 <= r := by linarith
 have h0:=q41 hr hΦ hU h6 h7
 refine measure_mono_null (Set.compl_subset_compl.mpr ?_) h0
 refine Set.iUnion_mono fun q=>Set.preimage_mono ?_
 rintro ω ⟨p,_,rfl⟩;exact Set.mem_range_self p
private noncomputable def z4 (d:ℕ) {Ω:Type} [AddAction (Fin d -> ℝ) Ω]
  (X0:Set Ω) (r:ℝ):Ω × (Fin d -> ℝ) -> Ω × (Fin d -> ℝ) :=
 letI:=Classical.propDecidable
 fun p=>if p.1 ∈ v7 d X0 r then (p.2 +ᵥ p.1,-p.2) else p
private lemma q47 (hr:0 < r) (p:Ω × (Fin d -> ℝ)):z4 d X0 r (z4 d X0 r p)=p := by
 classical
 dsimp only [z4]
 by_cases hp:p.1 ∈ v7 d X0 r
 · rw [if_pos hp,if_pos (q82 hr hp),neg_vadd_vadd,neg_neg]
 · rw [if_neg hp,if_neg hp]
private lemma q23 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):Mbl (z4 d X0 r) := by
 classical
 haveI:Nonempty X0:=q0 hU
 let x₀:X0:=Classical.arbitrary X0
 have b3:(0:Fin d -> ℝ) ∈ openCube d r:=fun _ _=>⟨neg_lt_zero.mpr hr,hr⟩
 let U:Set Ω:=Set.range (flowBoxMap (d:=d) X0 r);have a5:MSt U:=hΦ.measurableSet_range
 let iF:Ω -> X0 × openCube d r:=fun ω =>
  if h:ω ∈ U then Classical.choose h else (x₀,⟨0,b3⟩)
 have h8:Mbl iF := by
  intro t ht
  have a8:iF ⁻¹' t =
    (flowBoxMap (d:=d) X0 r '' t) ∪ (if (x₀,⟨0,b3⟩) ∈ t then Uᶜ else ∅) := by
   ext ω
   by_cases hω:ω ∈ U
   · simp only [iF,hω,↓reduceDIte,mPI,mem_union,mem_image]
     have h1:(Classical.choose hω ∈ t) ↔ ∃ p ∈ t,flowBoxMap (d:=d) X0 r p=ω := by
      constructor
      · intro hm;exact ⟨Classical.choose hω,hm,Classical.choose_spec hω⟩
      · rintro ⟨p,hp,rfl⟩;have b9:Classical.choose hω=p:=hΦ.injective (Classical.choose_spec hω)
        rwa [b9]
     split_ifs <;> simpa [hω] using h1
   · simp only [iF,hω,↓reduceDIte,mPI,mem_union,mem_image]
     have b8:¬ ∃ p ∈ t,flowBoxMap (d:=d) X0 r p=ω:=fun ⟨p,_,hp⟩=>hω ⟨p,hp⟩
     split_ifs with hmem <;> simp [b8,hmem,hω]
  rw [a8]
  exact (hΦ.measurableSet_image.mpr ht).union (by split_ifs <;> simp [a5.compl])
 let eQ:ℕ -> (Fin d -> ℝ):=fun n =>
  fun i=>((Classical.choose (exists_surjective_nat (Fin d -> ℚ)) n i:ℚ):ℝ)
 have a9:∀ q:Fin d -> ℚ,∃ n:ℕ,eQ n=fun i=>(q i:ℝ):=fun q=>by
  obtain ⟨n,hn⟩:=Classical.choose_spec (exists_surjective_nat (Fin d -> ℚ)) q
  exact ⟨n,by simp [eQ,hn]⟩
 let Dn:ℕ -> Set Ω:=fun n=>(fun ω:Ω=>eQ n +ᵥ ω) ⁻¹' U
 have a2:∀ n,MSt (Dn n):=fun n=>a5.preimage (measurable_const_vadd _)
 let An:ℕ -> Set Ω:=fun n=>Dn n \ ⋃ j < n,Dn j
 have b0:∀ n,MSt (An n):=fun n =>
  (a2 n).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _=>a2 j)
 have h9:v7 d X0 r=⋃ n:ℕ,An n := by
  ext ω;simp only [v7,mem_iUnion,mPI]
  constructor
  · rintro ⟨q,hq⟩;obtain ⟨n₀,hn₀⟩:=a9 q
    have b6:∃ n,ω ∈ Dn n:=⟨n₀,by show eQ n₀ +ᵥ ω ∈ U;rw [hn₀];exact hq⟩
    refine ⟨Nat.find b6,Nat.find_spec b6,?_⟩
    intro hbad;rcases Set.mem_iUnion₂.mp hbad with ⟨j,hjl,hj⟩;exact Nat.find_min b6 hjl hj
  · rintro ⟨n,hn,_⟩;exact ⟨Classical.choose (exists_surjective_nat (Fin d -> ℚ)) n,hn⟩
 have b4:0 < r / 2 := by positivity
 let un (n:ℕ) (p:Ω × (Fin d -> ℝ)):Fin d -> ℝ :=
  p.2+(iF (eQ n +ᵥ p.1)).2.1 - eQ n
 have a3:∀ n,Mbl (un n):=fun n =>
  (measurable_snd.add (measurable_subtype_coe.comp (measurable_snd.comp (h8.comp ((measurable_const_vadd (eQ n)).comp measurable_fst))))).sub mCs
 let zn (n:ℕ) (p:Ω × (Fin d -> ℝ)):Fin d -> ℤ :=
  fun i=>⌊un n p i / (r / 2)⌋
 have a4:∀ n,Mbl (zn n):=fun n =>
  measurable_pi_lambda _ fun i =>
   Int.measurable_floor.comp (((measurable_pi_apply i).comp (a3 n)).div_const (r / 2))
 let a7 (n:ℕ) (p:Ω × (Fin d -> ℝ)):openCube d r :=
  ⟨fun i=>un n p i - (zn n p i:ℝ)*(r / 2),fun i _=>by
   have h1:=Int.floor_le (un n p i / (r / 2));have h2:=Int.lt_floor_add_one (un n p i / (r / 2));have c2:(zn n p i:ℝ)*(r / 2) <= un n p i:=(le_div_iff₀ b4).mp h1;have c3:un n p i < ((zn n p i:ℝ)+1)*(r / 2):=(div_lt_iff₀ b4).mp h2
   exact ⟨by linarith,by linarith⟩⟩
 have a6:∀ n,Mbl (a7 n):=fun n =>
  (measurable_pi_lambda _ fun i =>
   ((measurable_pi_apply i).comp (a3 n)).sub
    ((measurable_from_top.comp ((measurable_pi_apply i).comp (a4 n))).mul_const (r / 2))).subtype_mk
 let h7 (n:ℕ) (z:Fin d -> ℤ) (p:Ω × (Fin d -> ℝ)):Ω × (Fin d -> ℝ) :=
  ((fun i=>(z i:ℝ)*(r / 2)) +ᵥ flowBoxMap (d:=d) X0 r ((iF (eQ n +ᵥ p.1)).1,a7 n p),-p.2)
 have a0:∀ n z,Mbl (h7 n z):=fun n z =>
  ((measurable_const_vadd _).comp (hΦ.measurable.comp ((measurable_fst.comp (h8.comp ((measurable_const_vadd (eQ n)).comp measurable_fst))).prodMk (a6 n)))).prodMk (measurable_neg.comp measurable_snd)
 have a1:∀ (n:ℕ) (z:Fin d -> ℤ) (p:Ω × (Fin d -> ℝ)),
   p.1 ∈ An n -> zn n p=z -> z4 d X0 r p=h7 n z p := by
  intro n z p hpA hpz;have h6:p.1 ∈ v7 d X0 r:=h9.symm ▸ mem_iUnion.mpr ⟨n,hpA⟩;dsimp only [z4,h7];rw [if_pos h6]
  refine Prod.ext ?_ rfl
  have b5:eQ n +ᵥ p.1 ∈ U:=hpA.1
  have c0:flowBoxMap (d:=d) X0 r (iF (eQ n +ᵥ p.1))=eQ n +ᵥ p.1 := by
   simp only [iF,b5,↓reduceDIte];exact Classical.choose_spec b5
  have b7:p.1=((iF (eQ n +ᵥ p.1)).2.1 - eQ n) +ᵥ ((iF (eQ n +ᵥ p.1)).1:Ω) := by
   rw [sub_eq_add_neg,add_comm,add_vadd];have h1:(iF (eQ n +ᵥ p.1)).2.1 +ᵥ ((iF (eQ n +ᵥ p.1)).1:Ω)=eQ n +ᵥ p.1:=c0;rw [h1,neg_vadd_vadd]
  change p.2 +ᵥ p.1=(fun i=>(z i:ℝ)*(r / 2)) +ᵥ ((a7 n p).1 +ᵥ ((iF (eQ n +ᵥ p.1)).1:Ω))
  conv_lhs=>rw [b7]
  rw [<- add_vadd,<- add_vadd];congr 1;ext i
  have c1:zn n p i=z i:=congrArg (fun f=>f i) hpz
  simp only [Pi.add_apply,Pi.sub_apply,a7,un,c1];ring
 intro E hE
 have a8:z4 d X0 r ⁻¹' E =
   (E ∩ ((v7 d X0 r)ᶜ ×ˢ Set.univ)) ∪
   ⋃ (n:ℕ) (z:Fin d -> ℤ),
    (h7 n z ⁻¹' E) ∩ ((An n ×ˢ Set.univ) ∩ zn n ⁻¹' {z}) := by
  ext p;simp only [mPI,mem_union,mem_inter_iff,mem_prod,mem_univ,and_true,Set.mem_compl_iff,mem_iUnion,Set.mem_singleton_iff]
  by_cases h6:p.1 ∈ v7 d X0 r
  · constructor
    · intro hpE
      right
      have hpsat':=h6;rw [h9] at hpsat';rcases mem_iUnion.mp hpsat' with ⟨n,hn⟩
      refine ⟨n,zn n p,?_,hn,rfl⟩
      rwa [<- a1 n (zn n p) p hn rfl]
    · rintro (⟨_,hcontra⟩ | ⟨n,z,hpm,hn,hz⟩)
      · exact absurd h6 hcontra
      · rwa [a1 n z p hn hz]
  · constructor
    · intro hpE
      left
      dsimp only [z4] at hpE;rw [if_neg h6] at hpE;exact ⟨hpE,h6⟩
    · rintro (⟨hpE,_⟩ | ⟨n,_,_,hn,_⟩)
      · dsimp only [z4];rwa [if_neg h6]
      · exact absurd (h9.symm ▸ mem_iUnion.mpr ⟨n,hn⟩) h6
 rw [a8]
 refine (hE.inter ((z12 hΦ).compl.prod mSU)).union ?_
 refine MeasurableSet.iUnion fun n=>MeasurableSet.iUnion fun z=>?_
 exact (hE.preimage (a0 n z)).inter
  (((b0 n).prod mSU).inter ((measurableSet_singleton z).preimage (a4 n)))
private lemma w3 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):MPr (z4 d X0 r) (μ.prod (volume:Measure (Fin d -> ℝ))) (μ.prod (volume:Measure (Fin d -> ℝ))) := by
 have h6:Mbl (z4 d X0 r):=q23 hr hΦ hU;have h8:μ (v7 d X0 r)ᶜ=0:=q83 hr hΦ hU
 refine ⟨h6,Measure.ext fun s hs=>?_⟩
 rw [map_apply h6 hs,Measure.prod_apply_symm (hs.preimage h6),Measure.prod_apply_symm hs]
 have h1:∀ t:Fin d -> ℝ,
   μ ((fun ω=>(ω,t)) ⁻¹' (z4 d X0 r ⁻¹' s))=μ ((fun ω=>(ω,-t)) ⁻¹' s):=fun t=>by
  have h9:μ ((fun ω=>(ω,t)) ⁻¹' (z4 d X0 r ⁻¹' s)) =
    μ ((fun ω:Ω=>t +ᵥ ω) ⁻¹' ((fun ω=>(ω,-t)) ⁻¹' s)) := by
   refine measure_congr ?_
   have a0:∀ᵐ ω ∂μ,ω ∈ v7 d X0 r:=ae_iff.mpr h8
   filter_upwards [a0] with ω hω
   simp only [mPI,eq_iff_iff];change z4 d X0 r (ω,t) ∈ s ↔ (t +ᵥ ω,-t) ∈ s;dsimp only [z4];rw [if_pos hω]
  rw [h9];exact VAddInvariantMeasure.measure_preimage_vadd t (hs.preimage (measurable_id.prodMk mCs))
 simp_rw [h1]
 have h7:Mbl (fun t:Fin d -> ℝ=>μ ((fun ω=>(ω,t)) ⁻¹' s)) :=
  measurable_measure_prodMk_right hs
 exact (Measure.measurePreserving_neg (volume:Measure (Fin d -> ℝ))).lintegral_comp h7
private noncomputable def q12 (d:ℕ) {Ω:Type} [MeasurableSpace Ω]
  [MeasurableSpace.CountablySeparated Ω]
  (μ:Measure Ω) [IsFiniteMeasure μ]
  [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
  [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (X0:Set Ω) (r:ℝ) (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) :
  Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) →L[ℂ]
   Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) :=
 (Lp.compMeasurePreservingₗᵢ ℂ (z4 d X0 r) (w3 (d:=d) (μ:=μ) hr hΦ hU)).toContinuousLinearMap
private lemma v1 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (ξ:Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ)))):(q12 d μ X0 r hr hΦ hU ξ:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[μ.prod (volume:Measure (Fin d -> ℝ))] fun p=>ξ (z4 d X0 r p) := by
 unfold q12
 exact Lp.coeFn_compMeasurePreserving ξ
  (w3 (d:=d) (μ:=μ) hr hΦ hU)
private lemma q27 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):q12 d μ X0 r hr hΦ hU*q12 d μ X0 r hr hΦ hU=1 := by
 ext1 ξ;apply Lp.ext;have h1:=v1 hr hΦ hU (q12 d μ X0 r hr hΦ hU ξ)
 have h2:=(w3 (d:=d) (μ:=μ) hr hΦ hU).quasiMeasurePreserving.ae_eq_comp
  (v1 hr hΦ hU ξ)
 filter_upwards [h1,h2] with p hp1 hp2
 dsimp only [Function.comp_apply] at hp2;change (q12 d μ X0 r hr hΦ hU (q12 d μ X0 r hr hΦ hU ξ)) p=ξ p;rw [hp1,hp2,q47 hr p]
private lemma q93 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):star (q12 d μ X0 r hr hΦ hU)=q12 d μ X0 r hr hΦ hU := by
 let nM:=μ.prod (volume:Measure (Fin d -> ℝ));have h7:=w3 (d:=d) (μ:=μ) hr hΦ hU
 refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun v=>?_
 rw [sEA,aIL,L2.inner_def,L2.inner_def]
 have h1:(∫ p,⟪u p,(q12 d μ X0 r hr hΦ hU v) p⟫_ℂ ∂nM) =
   ∫ p,⟪u p,v (z4 d X0 r p)⟫_ℂ ∂nM := by
  refine integral_congr_ae ?_
  filter_upwards [v1 hr hΦ hU v] with p hp;rw [hp]
 have h2:(∫ p,⟪(q12 d μ X0 r hr hΦ hU u) p,v p⟫_ℂ ∂nM) =
   ∫ p,⟪u (z4 d X0 r p),v p⟫_ℂ ∂nM := by
  refine integral_congr_ae ?_
  filter_upwards [v1 hr hΦ hU u] with p hp;rw [hp]
 rw [h1,h2]
 have h8:AEStronglyMeasurable (fun p:Ω × (Fin d -> ℝ)=>⟪u (z4 d X0 r p),v p⟫_ℂ)
   (nM.map (z4 d X0 r)) := by
  rw [h7.map_eq];exact ((Lp.aestronglyMeasurable u).comp_measurePreserving h7).inner (Lp.aestronglyMeasurable v)
 have h6:=integral_map (μ:=nM) (φ:=z4 d X0 r) h7.measurable.aemeasurable h8;rw [h7.map_eq] at h6;rw [h6]
 refine integral_congr_ae (Filter.Eventually.of_forall fun p=>?_)
 dsimp only;rw [q47 hr p]
private lemma q19 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) {T:Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) →L[ℂ] Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ)))} (hT:T ∈ transformationGroupVN d μ):q12 d μ X0 r hr hΦ hU*T*q12 d μ X0 r hr hΦ hU ∈ (transformationGroupVN d μ).commutant := by
 let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let F:=q12 d μ X0 r hr hΦ hU;have b0:F*F=1:=q27 hr hΦ hU;have b5:star F=F:=q93 hr hΦ hU;have h6:=w3 (d:=d) (μ:=μ) hr hΦ hU
 have a2:∀ᵐ p ∂nM,p.1 ∈ v7 d X0 r := by
  rw [ae_iff]
  have a4:nM ((v7 d X0 r)ᶜ ×ˢ Set.univ)=0 := by rw [prod_prod,q83 hr hΦ hU,zero_mul]
  exact measure_mono_null (fun p (hp:¬ p.1 ∈ v7 d X0 r) =>
   (⟨hp,trivial⟩:p ∈ (v7 d X0 r)ᶜ ×ˢ Set.univ)) a4
 have h7:∀ (f:Ω -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ ω,‖f ω‖ <= C)
   (ξ:Lp ℂ 2 nM),((F*mulLeftOp nM f hf C hC*F) ξ:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[nM]
    fun p=>f (p.2 +ᵥ p.1)*ξ p:=fun f hf C hC ξ=>by
  have h1:=v1 hr hΦ hU (mulLeftOp nM f hf C hC (F ξ));have h2:=h6.quasiMeasurePreserving.ae_eq_comp (q2 f hf C hC (F ξ));have h3:=h6.quasiMeasurePreserving.ae_eq_comp (v1 hr hΦ hU ξ)
  filter_upwards [h1,h2,h3,a2] with p hp1 hp2 hp3 hps
  dsimp only [Function.comp_apply] at hp2 hp3;change (F (mulLeftOp nM f hf C hC (F ξ))) p=f (p.2 +ᵥ p.1)*ξ p;rw [hp1,hp2,hp3,q47 hr p];dsimp only [z4];rw [if_pos hps]
 have h8:∀ (t:Fin d -> ℝ) (ξ:Lp ℂ 2 nM),
   ((F*actionShiftOp d μ t*F) ξ:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[nM]
    fun p=>ξ (p.1,p.2+t):=fun t ξ=>by
  have h1:=v1 hr hΦ hU (actionShiftOp d μ t (F ξ));have h2:=h6.quasiMeasurePreserving.ae_eq_comp (k9 (μ:=μ) t (F ξ))
  have a6:MPr
    ((fun q:Ω × (Fin d -> ℝ)=>(t +ᵥ q.1,q.2 - t)) ∘ z4 d X0 r) nM nM :=
   (w9 (μ:=μ) t).comp h6
  have h3:=a6.quasiMeasurePreserving.ae_eq_comp (v1 hr hΦ hU ξ)
  filter_upwards [h1,h2,h3,a2] with p hp1 hp2 hp3 hps
  dsimp only [Function.comp_apply] at hp2 hp3;change (F (actionShiftOp d μ t (F ξ))) p=ξ (p.1,p.2+t);rw [hp1,hp2,hp3];have b3:p.2 +ᵥ p.1 ∈ v7 d X0 r:=q82 hr hps;have b4:t +ᵥ (p.2 +ᵥ p.1) ∈ v7 d X0 r:=q82 hr b3;dsimp only [z4];rw [if_pos hps,if_pos b4];dsimp only;congr 1
  refine Prod.ext ?_ (by abel)
  rw [<- add_vadd,<- add_vadd]
  have h0:-p.2 - t+t+p.2=0 := by abel
  rw [h0,zero_vadd]
 let G:=({A | ∃ (f:Ω -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ ω,‖f ω‖ <= C),
       A=mulLeftOp nM f hf C hC} ∪
      {A | ∃ t:Fin d -> ℝ,A=actionShiftOp d μ t})
 have a3:∀ A ∈ G,star A ∈ G := by
  rintro A (⟨f,hf,C,hC,rfl⟩ | ⟨t,rfl⟩)
  · exact Or.inl ⟨fun ω=>star (f ω),continuous_star.measurable.comp hf,C,
     fun ω=>by simpa using hC ω,q45 f hf C hC⟩
  · exact Or.inr ⟨-t,q64 (μ:=μ) t⟩
 have a0:∀ A ∈ G,∀ B ∈ G,A*(F*B*F)=(F*B*F)*A := by
  intro A hA B hB
  rcases hA with ⟨g,hg,Cg,hCg,rfl⟩ | ⟨u,rfl⟩ <;>
   rcases hB with ⟨f,hf,Cf,hCf,rfl⟩ | ⟨t,rfl⟩
  · ext1 ξ;apply Lp.ext
    filter_upwards [q2 g hg Cg hCg ((F*mulLeftOp nM f hf Cf hCf*F) ξ),h7 f hf Cf hCf ξ,h7 f hf Cf hCf (mulLeftOp nM g hg Cg hCg ξ),q2 g hg Cg hCg ξ] with p h1 h2 h3 h4
    change (mulLeftOp nM g hg Cg hCg ((F*mulLeftOp nM f hf Cf hCf*F) ξ)) p=((F*mulLeftOp nM f hf Cf hCf*F) (mulLeftOp nM g hg Cg hCg ξ)) p;rw [h1,h2,h3,h4];ring
  · ext1 ξ;apply Lp.ext
    have h9:MPr (fun p:Ω × (Fin d -> ℝ)=>(p.1,p.2+t)) nM nM :=
     (MeasurePreserving.id μ).prod (measurePreserving_add_right volume t)
    have a5:=h9.quasiMeasurePreserving.ae_eq_comp (q2 g hg Cg hCg ξ)
    filter_upwards [q2 g hg Cg hCg ((F*actionShiftOp d μ t*F) ξ),h8 t ξ,h8 t (mulLeftOp nM g hg Cg hCg ξ),a5] with p h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h4;change (mulLeftOp nM g hg Cg hCg ((F*actionShiftOp d μ t*F) ξ)) p=((F*actionShiftOp d μ t*F) (mulLeftOp nM g hg Cg hCg ξ)) p;rw [h1,h2,h3,h4]
  · ext1 ξ;apply Lp.ext
    have a5:=(w9 (μ:=μ) u).quasiMeasurePreserving.ae_eq_comp
     (h7 f hf Cf hCf ξ)
    filter_upwards [k9 (μ:=μ) u ((F*mulLeftOp nM f hf Cf hCf*F) ξ),a5,h7 f hf Cf hCf (actionShiftOp d μ u ξ),k9 (μ:=μ) u ξ] with p h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2;change (actionShiftOp d μ u ((F*mulLeftOp nM f hf Cf hCf*F) ξ)) p=((F*mulLeftOp nM f hf Cf hCf*F) (actionShiftOp d μ u ξ)) p;rw [h1,h2,h3,h4,<- add_vadd,sub_add_cancel]
  · ext1 ξ;apply Lp.ext
    have h9:MPr (fun p:Ω × (Fin d -> ℝ)=>(p.1,p.2+t)) nM nM :=
     (MeasurePreserving.id μ).prod (measurePreserving_add_right volume t)
    have a8:=(w9 (μ:=μ) u).quasiMeasurePreserving.ae_eq_comp (h8 t ξ);have a9:=h9.quasiMeasurePreserving.ae_eq_comp (k9 (μ:=μ) u ξ)
    filter_upwards [k9 (μ:=μ) u ((F*actionShiftOp d μ t*F) ξ),a8,h8 t (actionShiftOp d μ u ξ),a9] with p h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2 h4;change (actionShiftOp d μ u ((F*actionShiftOp d μ t*F) ξ)) p=((F*actionShiftOp d μ t*F) (actionShiftOp d μ u ξ)) p;rw [h1,h2,h3,h4]
    congr 1;exact Prod.ext rfl (by abel)
 have a7:∀ B ∈ G,F*B*F ∈ (transformationGroupVN d μ).commutant:=fun B hB=>by
  dsimp only [transformationGroupVN];rw [v3];intro A hA;exact ⟨a0 A hA B hB,a0 (star A) (a3 A hA) B hB⟩
 dsimp only [transformationGroupVN];rw [v3];intro A hA
 have a1:∀ B ∈ G,B*(F*T*F)=(F*T*F)*B:=fun B hB=>by
  have h1:T*(F*B*F)=(F*B*F)*T :=
   mem_commutant_iff.mp (a7 B hB) T hT
  calc
    B*(F*T*F)=F*((F*B*F)*T)*F := by
      calc
        B*(F*T*F)=(F*F)*B*(F*T*F) := by rw [b0,one_mul]
        _=F*((F*B*F)*T)*F := by noncomm_ring
    _=F*(T*(F*B*F))*F := by rw [<- h1]
    _=(F*T*F)*B*(F*F) := by noncomm_ring
    _=(F*T*F)*B := by rw [b0,mul_one]
 exact ⟨a1 A hA,a1 (star A) (a3 A hA)⟩
private def z5 (d:ℕ) (L:ℝ) (m:ℕ) (k:Fin d -> Fin (2 ^ m)):Set (Fin d -> ℝ) :=
 Set.pi Set.univ fun i:Fin d =>
  Set.Ico ((k i:ℝ)*(L / (2:ℝ) ^ m)) (((k i:ℝ)+1)*(L / (2:ℝ) ^ m))
private def q3 (d:ℕ) (L:ℝ):Set (Fin d -> ℝ) :=
 Set.pi Set.univ fun _:Fin d=>Set.Ico (0:ℝ) L
private lemma q6 (d:ℕ) (L:ℝ):MSt (q3 d L) :=
 MeasurableSet.univ_pi fun _=>measurableSet_Ico
private lemma j6 (d:ℕ) (L:ℝ) (m:ℕ) (k:Fin d -> Fin (2 ^ m)) :
  MSt (z5 d L m k) :=
 MeasurableSet.univ_pi fun _=>measurableSet_Ico
private lemma j4 {L:ℝ} (hL:0 < L) (m:ℕ) (k:Fin d -> Fin (2 ^ m)):z5 d L m k ⊆ q3 d L := by
 intro b hb i _;have h7:=hb i trivial
 have h8:(0:ℝ) < (2:ℝ) ^ m := by positivity
 have h6:0 < L / (2:ℝ) ^ m:=div_pos hL h8
 refine ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) h6.le) h7.1,lt_of_lt_of_le h7.2 ?_⟩
 have h9:((k i:ℕ)+1:ℝ) <= (2:ℝ) ^ m := by exact_mod_cast Nat.succ_le_of_lt (k i).isLt
 calc
   ((k i:ℝ)+1)*(L / (2:ℝ) ^ m) <= (2:ℝ) ^ m*(L / (2:ℝ) ^ m):=mul_le_mul_of_nonneg_right h9 h6.le
   _=L:=mul_div_cancel₀ L h8.ne'
private lemma q4 {r L:ℝ} (hL0:0 < L) (hLr:L <= r) :
  q3 d L ⊆ openCube d r:=fun b hb i _=>by
 have hbi:=hb i trivial
 exact ⟨by linarith [hbi.1],lt_of_lt_of_le hbi.2 hLr⟩
private lemma j5 {L:ℝ} (hL:0 < L):volume (q3 d L)=ENNReal.ofReal (L ^ d) := by
 rw [q3,MeasureTheory.volume_pi_pi];simp only [Real.volume_Ico,sub_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin];rw [ENNReal.ofReal_pow hL.le]
private lemma q59 (d:ℕ) (L:ℝ) (k:Fin d -> Fin (2 ^ 0)):z5 d L 0 k=q3 d L := by
 ext b;simp [z5,q3,Fin.eq_zero]
private lemma q67 {L:ℝ} (hL:0 < L) :
  let B0:=q3 d L
  let 𝒟:Set (Set B0) :=
   {S | ∃ (m:ℕ) (k:Fin d -> Fin (2 ^ m)),S=Subtype.val ⁻¹' z5 d L m k} ∪ {∅}
  IsPiSystem 𝒟 ∧
  IsCountablySpanning 𝒟 ∧
  (inferInstance:MeasurableSpace B0)=MeasurableSpace.generateFrom 𝒟 := by
 intro B0 𝒟
 have a0:∀ (m₁ m₂:ℕ) (hm:m₁ <= m₂) (k1_:Fin d -> Fin (2 ^ m₁)) (k2_:Fin d -> Fin (2 ^ m₂)),
   (z5 d L m₁ k1_ ∩ z5 d L m₂ k2_=z5 d L m₂ k2_) ∨
   (z5 d L m₁ k1_ ∩ z5 d L m₂ k2_=∅) := by
  intro m₁ m₂ hm k1_ k2_
  by_cases hall:∀ i:Fin d,(k2_ i:ℕ) / 2 ^ (m₂ - m₁)=(k1_ i:ℕ)
  · left
    refine Set.inter_eq_right.mpr fun b hb i _=>?_
    have h7:=hb i trivial
    have a3:(0:ℝ) < (2:ℝ) ^ m₂ := by positivity
    have h6:0 < L / (2:ℝ) ^ m₂:=div_pos hL a3
    have h9:(2:ℝ) ^ (m₂ - m₁)*(L / (2:ℝ) ^ m₂)=L / (2:ℝ) ^ m₁ := by
     have:(2:ℝ) ^ m₂=(2:ℝ) ^ m₁*(2:ℝ) ^ (m₂ - m₁) := by rw [<- pow_add,Nat.add_sub_of_le hm]
     rw [this];field_simp
    have a7:(k1_ i:ℕ)*2 ^ (m₂ - m₁) <= (k2_ i:ℕ) := by rw [<- hall i];exact Nat.div_mul_le_self _ _
    have a8:(k2_ i:ℕ)+1 <= ((k1_ i:ℕ)+1)*2 ^ (m₂ - m₁) := by
     have a1:(k2_ i:ℕ) < ((k1_ i:ℕ)+1)*2 ^ (m₂ - m₁) := by
      rw [<- hall i,add_mul,one_mul];have:=Nat.div_add_mod (k2_ i:ℕ) (2 ^ (m₂ - m₁))
      have b6:=Nat.mod_lt (k2_ i:ℕ) (show 0 < 2 ^ (m₂ - m₁) by positivity)
      linarith
     exact Nat.succ_le_of_lt a1
    have b7:((k1_ i:ℝ)*(2:ℝ) ^ (m₂ - m₁)) <= (k2_ i:ℝ) := by exact_mod_cast a7
    have b8:((k2_ i:ℝ)+1) <= ((k1_ i:ℝ)+1)*(2:ℝ) ^ (m₂ - m₁) := by exact_mod_cast a8
    constructor
    · calc
       (k1_ i:ℝ)*(L / (2:ℝ) ^ m₁)
        =(k1_ i:ℝ)*((2:ℝ) ^ (m₂ - m₁)*(L / (2:ℝ) ^ m₂)) := by rw [h9]
       _=((k1_ i:ℝ)*(2:ℝ) ^ (m₂ - m₁))*(L / (2:ℝ) ^ m₂) := by ring
       _ <= (k2_ i:ℝ)*(L / (2:ℝ) ^ m₂):=mul_le_mul_of_nonneg_right b7 h6.le
       _ <= b i:=h7.1
    · calc
       b i < ((k2_ i:ℝ)+1)*(L / (2:ℝ) ^ m₂):=h7.2
       _ <= (((k1_ i:ℝ)+1)*(2:ℝ) ^ (m₂ - m₁))*(L / (2:ℝ) ^ m₂) :=
          mul_le_mul_of_nonneg_right b8 h6.le
       _=((k1_ i:ℝ)+1)*((2:ℝ) ^ (m₂ - m₁)*(L / (2:ℝ) ^ m₂)) := by ring
       _=((k1_ i:ℝ)+1)*(L / (2:ℝ) ^ m₁) := by rw [h9]
  · right
    push Not at hall
    obtain ⟨i,hi⟩:=hall;ext b;simp only [mem_inter_iff,Set.mem_empty_iff_false,iff_false,not_and];intro hb1 hb2;have h1:=hb1 i trivial;have h2:=hb2 i trivial
    have a3:(0:ℝ) < (2:ℝ) ^ m₂ := by positivity
    have h6:0 < L / (2:ℝ) ^ m₂:=div_pos hL a3
    have h9:(2:ℝ) ^ (m₂ - m₁)*(L / (2:ℝ) ^ m₂)=L / (2:ℝ) ^ m₁ := by
     have:(2:ℝ) ^ m₂=(2:ℝ) ^ m₁*(2:ℝ) ^ (m₂ - m₁) := by rw [<- pow_add,Nat.add_sub_of_le hm]
     rw [this];field_simp
    have a2:=lt_or_gt_of_ne hi;rcases a2 with a1 | hgt
    · have b0:(k2_ i:ℕ)+1 <= (k1_ i:ℕ)*2 ^ (m₂ - m₁) := by
       have:(k2_ i:ℕ) / 2 ^ (m₂ - m₁)+1 <= (k1_ i:ℕ):=Nat.succ_le_of_lt a1
       have b6:=Nat.mod_lt (k2_ i:ℕ) (show 0 < 2 ^ (m₂ - m₁) by positivity)
       have c3:=Nat.div_add_mod (k2_ i:ℕ) (2 ^ (m₂ - m₁));have b9:=Nat.mul_le_mul_right (2 ^ (m₂ - m₁)) this;rw [add_mul,one_mul] at b9;linarith
      have a4:((k2_ i:ℝ)+1) <= (k1_ i:ℝ)*(2:ℝ) ^ (m₂ - m₁) := by exact_mod_cast b0
      have a9:b i < (k1_ i:ℝ)*(L / (2:ℝ) ^ m₁):=calc
       b i < ((k2_ i:ℝ)+1)*(L / (2:ℝ) ^ m₂):=h2.2
       _ <= ((k1_ i:ℝ)*(2:ℝ) ^ (m₂ - m₁))*(L / (2:ℝ) ^ m₂) :=
          mul_le_mul_of_nonneg_right a4 h6.le
       _=(k1_ i:ℝ)*(L / (2:ℝ) ^ m₁) := by rw [mul_assoc,h9]
      linarith [h1.1]
    · have b0:((k1_ i:ℕ)+1)*2 ^ (m₂ - m₁) <= (k2_ i:ℕ) := by
       have:(k1_ i:ℕ)+1 <= (k2_ i:ℕ) / 2 ^ (m₂ - m₁):=Nat.succ_le_of_lt hgt
       calc
         ((k1_ i:ℕ)+1)*2 ^ (m₂ - m₁) <= ((k2_ i:ℕ) / 2 ^ (m₂ - m₁))*2 ^ (m₂ - m₁):=Nat.mul_le_mul_right _ this
         _ <= (k2_ i:ℕ):=Nat.div_mul_le_self _ _
      have a4:((k1_ i:ℝ)+1)*(2:ℝ) ^ (m₂ - m₁) <= (k2_ i:ℝ) := by exact_mod_cast b0
      have a9:((k1_ i:ℝ)+1)*(L / (2:ℝ) ^ m₁) <= b i:=calc
       ((k1_ i:ℝ)+1)*(L / (2:ℝ) ^ m₁)
        =(((k1_ i:ℝ)+1)*(2:ℝ) ^ (m₂ - m₁))*(L / (2:ℝ) ^ m₂) := by rw [mul_assoc,h9]
       _ <= (k2_ i:ℝ)*(L / (2:ℝ) ^ m₂):=mul_le_mul_of_nonneg_right a4 h6.le
       _ <= b i:=h2.1
      linarith [h1.2]
 refine ⟨?_,?_,?_⟩
 ·
  rintro S1 (⟨m₁,k1_,rfl⟩ | rfl) S2 (⟨m₂,k2_,rfl⟩ | rfl) _
  · rw [<- Set.preimage_inter];rcases le_total m₁ m₂ with hm | hm
    · rcases a0 m₁ m₂ hm k1_ k2_ with h | h <;> rw [h]
      · exact Or.inl ⟨m₂,k2_,rfl⟩
      · exact Or.inr rfl
    · rw [Set.inter_comm];rcases a0 m₂ m₁ hm k2_ k1_ with h | h <;> rw [h]
      · exact Or.inl ⟨m₁,k1_,rfl⟩
      · exact Or.inr rfl
  · simp [𝒟]
  · simp [𝒟]
  · simp [𝒟]
 ·
  refine ⟨fun _=>Set.univ,fun _=>Or.inl ⟨0,fun _=>⟨0,by norm_num⟩,?_⟩,Set.iUnion_const _⟩
  ext ⟨b,hb⟩;simp only [mem_univ,mPI,true_iff];rw [q59];exact hb
 ·
  apply le_antisymm
  · have b3:(inferInstance:MeasurableSpace (Fin d -> ℝ)) =
      MeasurableSpace.generateFrom {U:Set (Fin d -> ℝ) | IsOpen U} :=
     BorelSpace.measurable_eq
    change MeasurableSpace.comap (Subtype.val:B0 -> Fin d -> ℝ)
      (inferInstance:MeasurableSpace (Fin d -> ℝ)) <= MeasurableSpace.generateFrom 𝒟
    rw [b3,MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨U,hU,rfl⟩;let I:={p:Σ m:ℕ,(Fin d -> Fin (2 ^ m)) | z5 d L p.1 p.2 ⊆ U}
    haveI:Countable I:=inferInstance
    have c0:(Subtype.val ⁻¹' U:Set B0) =
      ⋃ p:I,(Subtype.val ⁻¹' z5 d L p.1.1 p.1.2:Set B0) := by
     ext ⟨b,hb⟩;simp only [mPI,mem_iUnion]
     constructor
     · intro hbU;obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp (show IsOpen U from hU) b hbU
       obtain ⟨m,hm⟩:=exists_pow_lt_of_lt_one (div_pos hε hL) (show (1 / 2:ℝ) < 1 by norm_num)
       have c1:L / (2:ℝ) ^ m < ε := by
        have h1:(1 / 2:ℝ) ^ m=((2:ℝ) ^ m)⁻¹ := by simp [one_div,inv_pow]
        rw [h1] at hm;have h2:=(lt_div_iff₀ hL).mp hm
        rwa [div_eq_mul_inv,mul_comm]
       have b4:(0:ℝ) < (2:ℝ) ^ m := by positivity
       have h8:0 < L / (2:ℝ) ^ m:=div_pos hL b4
       let k:Fin d -> Fin (2 ^ m):=fun i =>
        ⟨⌊b i / (L / (2:ℝ) ^ m)⌋₊,by
         have h7:=hb i trivial
         have a1:b i / (L / (2:ℝ) ^ m) < (2:ℝ) ^ m := by
          rw [div_lt_iff₀ h8,mul_div_cancel₀ L b4.ne'];exact h7.2
         exact Nat.floor_lt (div_nonneg h7.1 h8.le) |>.mpr (by exact_mod_cast a1)⟩
       have a6:b ∈ z5 d L m k:=fun i _=>by
        have h7:=hb i trivial;have c2:0 <= b i / (L / (2:ℝ) ^ m):=div_nonneg h7.1 h8.le
        constructor
        · exact (le_div_iff₀ h8).mp (Nat.floor_le c2)
        · exact (div_lt_iff₀ h8).mp (Nat.lt_floor_add_one _)
       have a5:z5 d L m k ⊆ U:=fun y hy=>by
        apply hball
        rw [Metric.mem_ball,dist_pi_lt_iff hε];intro i;have b5:=hy i trivial;have h7:=a6 i trivial;rw [Real.dist_eq,abs_lt]
        constructor <;> linarith [b5.1,b5.2,h7.1,h7.2]
       exact ⟨⟨⟨m,k⟩,a5⟩,a6⟩
     · rintro ⟨⟨⟨m,k⟩,a5⟩,a6⟩;exact a5 a6
    rw [c0]
    exact MeasurableSet.iUnion fun p =>
     MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨p.1.1,p.1.2,rfl⟩)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S (⟨m,k,rfl⟩ | rfl)
    · exact (j6 d L m k).preimage mSC
    · exact MeasurableSet.empty
private lemma q94 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  {L:ℝ} (hL0:0 < L) (hLr:L <= r) :
  let B0:=q3 d L
  let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
  ((transverseMeasure (d:=d) μ X0 r).prod ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ))).map
   (fun p:X0 × B0=>p.2.1 +ᵥ (p.1:Ω))=μ.restrict U0 := by
 intro B0 U0;have a2:MSt B0:=q6 d L;have a5:B0 ⊆ openCube d r:=q4 hL0 hLr
 let h8:B0 -> openCube d r:=fun b=>⟨b.1,a5 b.2⟩
 have h6:MEm h8 := by
  refine ⟨fun a b h=>Subtype.ext (congrArg (Subtype.val:openCube d r -> Fin d -> ℝ) h),
   measurable_subtype_coe.subtype_mk,fun s hs=>?_⟩
  have a3:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
   subtype_coe a2
  have a6:h8 '' s=Subtype.val ⁻¹' (Subtype.val '' s) := by ext ⟨y,hy⟩;simp [h8]
  rw [a6];exact (a3.measurableSet_image.mpr hs).preimage mSC
 have a3:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe a2
 have h9:MEm (Subtype.val:openCube d r -> Fin d -> ℝ) :=
  subtype_coe (j1 d r)
 have a1:((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)).map h8 =
   ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:openCube d r -> Fin d -> ℝ)).restrict
    {b:openCube d r | b.1 ∈ B0} := by
  refine Measure.ext fun s hs=>?_
  have h7:MSt ({b:openCube d r | b.1 ∈ B0}:Set (openCube d r)) :=
   a2.preimage mSC
  rw [map_apply h6.measurable hs,Measure.restrict_apply hs,comap_apply Subtype.val Subtype.val_injective
    (fun t ht=>a3.measurableSet_image.mpr ht) _ (hs.preimage h6.measurable),
   comap_apply Subtype.val Subtype.val_injective
    (fun t ht=>h9.measurableSet_image.mpr ht) _ (hs.inter h7)]
  congr 1;ext x;simp only [mem_image,mPI,mem_inter_iff,mem_ofPred_eq,h8]
  constructor
  · rintro ⟨⟨y,hyB⟩,hys,rfl⟩;exact ⟨⟨y,a5 hyB⟩,⟨hys,hyB⟩,rfl⟩
  · rintro ⟨⟨y,hyr⟩,⟨hys,hyB⟩,rfl⟩;exact ⟨⟨y,hyB⟩,hys,rfl⟩
 have a0 :
   ((transverseMeasure (d:=d) μ X0 r).prod ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ))).map
    (Prod.map id h8) =
   ((transverseMeasure (d:=d) μ X0 r).prod ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:openCube d r -> Fin d -> ℝ))).restrict
    (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0}) := by
  haveI:IsFiniteMeasure (transverseMeasure (d:=d) μ X0 r):=q1 hr hΦ
  haveI:IsFiniteMeasure ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)) := by
   refine ⟨?_⟩
   rw [comap_apply Subtype.val Subtype.val_injective
    (fun t ht=>a3.measurableSet_image.mpr ht) _ mSU,
    image_univ,Subtype.range_coe,j5 hL0]
   exact ofReal_lt_top
  haveI:IsFiniteMeasure ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:openCube d r -> Fin d -> ℝ)) := by
   refine ⟨?_⟩
   rw [comap_apply Subtype.val Subtype.val_injective
    (fun t ht=>h9.measurableSet_image.mpr ht) _ mSU,
    image_univ,Subtype.range_coe]
   exact lt_top_iff_ne_top.mpr (q28 d hr)
  rw [<- Measure.map_prod_map _ _ measurable_id h6.measurable,Measure.map_id,a1]
  conv_lhs=>rw [<- restrict_univ (μ:=transverseMeasure (d:=d) μ X0 r)]
  rw [Measure.prod_restrict]
 have a4:(fun p:X0 × B0=>p.2.1 +ᵥ (p.1:Ω)) =
   flowBoxMap (d:=d) X0 r ∘ Prod.map id h8:=rfl
 rw [a4,<- map_map hΦ.measurable (measurable_id.prodMap h6.measurable),a0,<- q92 hr hΦ]
 refine Measure.ext fun s hs=>?_
 have h7:MSt ({b:openCube d r | b.1 ∈ B0}:Set (openCube d r)) :=
  a2.preimage mSC
 rw [map_apply hΦ.measurable hs,Measure.restrict_apply (hs.preimage hΦ.measurable),Measure.restrict_apply hs,
  comap_apply _ hΦ.injective (fun t ht=>hΦ.measurableSet_image.mpr ht) _
   ((hs.preimage hΦ.measurable).inter (MeasurableSet.univ.prod h7))]
 congr 1;ext ω;simp only [mem_image,mem_inter_iff,mPI,U0]
 constructor
 · rintro ⟨p,⟨hps,hpB⟩,rfl⟩;exact ⟨hps,p,hpB,rfl⟩
 · rintro ⟨hωs,p,hpB,rfl⟩;exact ⟨p,⟨hωs,hpB⟩,rfl⟩
private def z7 (d:ℕ) {Ω:Type} [AddAction (Fin d -> ℝ) Ω] (X0:Set Ω) (L:ℝ) :
  (X0 × (Fin d -> ℝ)) × q3 d L -> Ω × (Fin d -> ℝ) :=
 fun p=>(p.2.1 +ᵥ (p.1.1:Ω),p.1.2 - p.2.1)
private lemma j9 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  {L:ℝ} (hL0:0 < L) (hLr:L <= r) :
  let B0:=q3 d L
  let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
  MPr (z7 d X0 L)
   (((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ))).prod ((volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)))
   ((μ.prod (volume:Measure (Fin d -> ℝ))).restrict (U0 ×ˢ Set.univ)) := by
 intro B0 U0;let m0:=transverseMeasure (d:=d) μ X0 r;let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ);have a6:B0 ⊆ openCube d r:=q4 hL0 hLr
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have a7:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe (q6 d L)
 haveI:IsFiniteMeasure vB := by
  refine ⟨?_⟩
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun t ht=>a7.measurableSet_image.mpr ht) _ mSU,
   image_univ,Subtype.range_coe,j5 hL0]
  exact ofReal_lt_top
 have h7:Mbl (fun p:X0 × B0=>p.2.1 +ᵥ (p.1:Ω)) := by
  have a4:(fun p:X0 × B0=>p.2.1 +ᵥ (p.1:Ω)) =
    flowBoxMap (d:=d) X0 r ∘ fun p:X0 × B0=>(p.1,⟨p.2.1,a6 p.2.2⟩):=rfl
  rw [a4];exact hΦ.measurable.comp (measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk))
 have h6:Mbl (z7 d X0 L) :=
  (h7.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
   ((measurable_snd.comp measurable_fst).sub (measurable_subtype_coe.comp measurable_snd))
 refine ⟨h6,Measure.ext fun s hs=>?_⟩
 have h9:(μ.prod (volume:Measure (Fin d -> ℝ))).restrict (U0 ×ˢ Set.univ) =
   (μ.restrict U0).prod (volume:Measure (Fin d -> ℝ)) := by
  conv_rhs=>rw [<- restrict_univ (μ:=(volume:Measure (Fin d -> ℝ)))]
  rw [Measure.prod_restrict]
 rw [map_apply h6 hs,h9,prod_apply hs]
 have a5:(((m0.prod (volume:Measure (Fin d -> ℝ))).prod vB) (z7 d X0 L ⁻¹' s)) =
   ∫⁻ x:X0,∫⁻ b:B0,∫⁻ u:Fin d -> ℝ,
    (z7 d X0 L ⁻¹' s).indicator (fun _=>(1:ℝ≥0∞)) ((x,u),b) ∂volume ∂vB ∂m0 := by
  rw [prod_apply (hs.preimage h6)]
  have a2:∀ p:X0 × (Fin d -> ℝ),
    vB (Prod.mk p ⁻¹' (z7 d X0 L ⁻¹' s)) =
     ∫⁻ b:B0,(z7 d X0 L ⁻¹' s).indicator (fun _=>(1:ℝ≥0∞)) (p,b) ∂vB:=fun p=>by
   have a8:MSt (Prod.mk p ⁻¹' (z7 d X0 L ⁻¹' s)) :=
    (hs.preimage h6).preimage measurable_prodMk_left
   rw [<- lintegral_indicator_one a8]
   refine lintegral_congr fun b=>?_
   by_cases hb:(p,b) ∈ z7 d X0 L ⁻¹' s <;> simp [hb]
  simp_rw [a2]
  rw [lintegral_prod
   (fun p:X0 × (Fin d -> ℝ)=>∫⁻ b:B0,(z7 d X0 L ⁻¹' s).indicator (fun _=>(1:ℝ≥0∞)) (p,b) ∂vB)
   ((measurable_const.indicator (hs.preimage h6)).lintegral_prod_right').aemeasurable]
  refine lintegral_congr fun x=>?_
  exact lintegral_lintegral_swap ((measurable_const.indicator (hs.preimage h6)).comp (((measurable_const.prodMk measurable_fst).prodMk measurable_snd))).aemeasurable
 rw [a5]
 have a3:∀ (x:X0) (b:B0),
   (∫⁻ u:Fin d -> ℝ,(z7 d X0 L ⁻¹' s).indicator (fun _=>(1:ℝ≥0∞)) ((x,u),b) ∂volume) =
    volume (Prod.mk (b.1 +ᵥ (x:Ω)) ⁻¹' s):=fun x b=>by
  have a0:=measurePreserving_sub_right (volume:Measure (Fin d -> ℝ)) b.1
  have a1:Mbl (fun t:Fin d -> ℝ=>(Prod.mk (b.1 +ᵥ (x:Ω)) ⁻¹' s).indicator (fun _=>(1:ℝ≥0∞)) t) :=
   measurable_const.indicator (hs.preimage measurable_prodMk_left)
  have h1:=a0.lintegral_comp a1
  have h2:(∫⁻ t:Fin d -> ℝ,(Prod.mk (b.1 +ᵥ (x:Ω)) ⁻¹' s).indicator (fun _=>(1:ℝ≥0∞)) t ∂volume) =
    volume (Prod.mk (b.1 +ᵥ (x:Ω)) ⁻¹' s) :=
   lintegral_indicator_one (hs.preimage measurable_prodMk_left)
  rw [h2] at h1;rw [<- h1]
  refine lintegral_congr fun u=>?_
  by_cases h:(b.1 +ᵥ (x:Ω),u - b.1) ∈ s <;> simp [z7,h]
 simp_rw [a3]
 have h8:Mbl (fun ω:Ω=>volume (Prod.mk ω ⁻¹' s)) :=
  measurable_measure_prodMk_left hs
 rw [<- lintegral_prod (fun p:X0 × B0=>volume (Prod.mk (p.2.1 +ᵥ (p.1:Ω)) ⁻¹' s))
  (h8.comp h7).aemeasurable]
 rw [<- lintegral_map h8 h7];rw [q94 hr hΦ hL0 hLr]
private noncomputable def z6 (d:ℕ) {Ω:Type} [AddAction (Fin d -> ℝ) Ω]
  (X0:Set Ω) (r:ℝ) (hr:0 < r) (hX0:Nonempty X0) :
  Ω -> X0 × openCube d r :=
 letI:=Classical.propDecidable
 let x₀:X0:=Classical.arbitrary X0
 have h0mem:(0:Fin d -> ℝ) ∈ openCube d r:=fun _ _=>⟨neg_lt_zero.mpr hr,hr⟩
 fun ω=>if h:ω ∈ Set.range (flowBoxMap (d:=d) X0 r) then Classical.choose h else (x₀,⟨0,h0mem⟩)
private lemma z2 {d:ℕ} {Ω:Type} [MeasurableSpace Ω] [AddAction (Fin d -> ℝ) Ω] {X0:Set Ω} {r:ℝ} (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hX0:Nonempty X0) (p:X0 × openCube d r):z6 d X0 r hr hX0 (flowBoxMap (d:=d) X0 r p)=p := by
 classical
 have h6:flowBoxMap (d:=d) X0 r p ∈ Set.range (flowBoxMap (d:=d) X0 r):=Set.mem_range_self p;dsimp only [z6];rw [dif_pos h6];exact hΦ.injective (Classical.choose_spec h6)
private lemma w7 {d:ℕ} {Ω:Type} [MeasurableSpace Ω] [AddAction (Fin d -> ℝ) Ω] {X0:Set Ω} {r:ℝ} (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hX0:Nonempty X0):Mbl (z6 d X0 r hr hX0) := by
 classical
 let x₀:X0:=Classical.arbitrary X0
 have h8:(0:Fin d -> ℝ) ∈ openCube d r:=fun _ _=>⟨neg_lt_zero.mpr hr,hr⟩
 let U:=Set.range (flowBoxMap (d:=d) X0 r);have h6:MSt U:=hΦ.measurableSet_range;intro t ht
 have h9:z6 d X0 r hr hX0 ⁻¹' t =
   (flowBoxMap (d:=d) X0 r '' t) ∪ (if (x₀,⟨0,h8⟩) ∈ t then Uᶜ else ∅) := by
  ext ω
  by_cases hω:ω ∈ U
  · simp only [mPI,mem_union,mem_image];dsimp only [z6];rw [dif_pos hω]
    have h1:(Classical.choose hω ∈ t) ↔ ∃ p ∈ t,flowBoxMap (d:=d) X0 r p=ω := by
     constructor
     · intro hm;exact ⟨Classical.choose hω,hm,Classical.choose_spec hω⟩
     · rintro ⟨p,hp,rfl⟩;have a0:Classical.choose hω=p:=hΦ.injective (Classical.choose_spec hω)
       rwa [a0]
    split_ifs with hmem
    · simp only [Set.mem_compl_iff,hω,not_true_eq_false,or_false];exact h1
    · simp only [Set.mem_empty_iff_false,or_false];exact h1
  · simp only [mPI,mem_union,mem_image];dsimp only [z6];rw [dif_neg hω]
    have h7:¬ ∃ p ∈ t,flowBoxMap (d:=d) X0 r p=ω:=fun ⟨p,_,hp⟩=>hω ⟨p,hp⟩
    split_ifs with hmem
    · simp only [h7,false_or,Set.mem_compl_iff,hω,not_false_eq_true,iff_true];exact hmem
    · simp only [h7,Set.mem_empty_iff_false,or_self,iff_false];exact hmem
 rw [h9]
 exact (hΦ.measurableSet_image.mpr ht).union (by split_ifs <;> simp [h6.compl])
private noncomputable def z9 (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace.CountablySeparated Ω] (μ:Measure Ω) [IsFiniteMeasure μ] [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω] [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (X0:Set Ω) (r:ℝ) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ))) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) := by
 classical
 let L:ℝ:=r / 3
 have b3:0 < L := by positivity
 have c1:L <= r := by dsimp only [L];linarith
 let B0:=q3 d L;have c2:MSt B0:=q6 d L;have c3:B0 ⊆ openCube d r:=q4 b3 c1;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
 have b4:MSt U0 :=
  hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod (c2.preimage mSC))
 have b7:Nonempty X0:=q0 hU;let iF:=z6 d X0 r hr b7;have a3:=z2 hr hΦ b7;have a0:=w7 hr hΦ b7
 let h6:Ω × (Fin d -> ℝ) -> X0 × (Fin d -> ℝ) :=
  fun p=>((iF p.1).1,p.2+(iF p.1).2.1)
 have a1:Mbl h6 :=
  (measurable_fst.comp (a0.comp measurable_fst)).prodMk
   (measurable_snd.add (measurable_subtype_coe.comp (measurable_snd.comp (a0.comp measurable_fst))))
 let m0:=transverseMeasure (d:=d) μ X0 r;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nB:=m0.prod (volume:Measure (Fin d -> ℝ));let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have c6:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe c2
 have c4:vB Set.univ=ENNReal.ofReal (L ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun t ht=>c6.measurableSet_image.mpr ht) _ mSU,
   image_univ,Subtype.range_coe,j5 b3]
 haveI:IsFiniteMeasure vB:=⟨by rw [c4];exact ofReal_lt_top⟩
 have a4:∀ q:(X0 × (Fin d -> ℝ)) × B0,h6 (z7 d X0 L q)=q.1:=fun ⟨⟨x,u⟩,⟨b,hb⟩⟩=>by
  have h1:iF (b +ᵥ (x:Ω))=(x,⟨b,c3 hb⟩):=a3 (x,⟨b,c3 hb⟩);simp only [h6,z7,h1,sub_add_cancel]
 have a6:(nM.restrict (U0 ×ˢ Set.univ)).map h6=ENNReal.ofReal (L ^ d) • nB := by
  have c5:=j9 (μ:=μ) hr hΦ b3 c1;rw [<- c5.map_eq,map_map a1 c5.measurable];have a7:h6 ∘ z7 d X0 L=Prod.fst:=funext a4;rw [a7,Measure.map_fst_prod,c4]
 have b8:0 < L ^ d:=pow_pos b3 d;have h9:0 < Real.sqrt (L ^ d):=Real.sqrt_pos.mpr b8;let c:ℂ:=((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)
 have b9:‖c‖ₑ=ENNReal.ofReal ((Real.sqrt (L ^ d))⁻¹) := by
  rw [enorm_eq_nnnorm];dsimp only [c];rw [<- ofReal_inv,Complex.nnnorm_real,Real.nnnorm_of_nonneg (inv_nonneg.mpr h9.le),ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr h9.le)]
 have h7:MPr h6
   (nM.restrict (U0 ×ˢ Set.univ)) (ENNReal.ofReal (L ^ d) • nB) :=
  ⟨a1,a6⟩
 have a5:∀ ξ:Lp ℂ 2 nB,
   eLpNorm ((U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*ξ (h6 p))) 2 nM =
    eLpNorm ξ 2 nB:=fun ξ=>by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (b4.prod mSU)]
  have c7:AEStronglyMeasurable (fun q=>c*ξ q) (ENNReal.ofReal (L ^ d) • nB) :=
   ((Lp.aestronglyMeasurable ξ).const_mul c).smul_measure (ENNReal.ofReal (L ^ d))
  have h1:=eLpNorm_comp_measurePreserving (p:=2) c7 h7
  change eLpNorm (fun p=>c*ξ (h6 p)) 2 (nM.restrict (U0 ×ˢ Set.univ))=eLpNorm ξ 2 nB
  rw [show (fun p=>c*ξ (h6 p))=(fun q=>c*ξ q) ∘ h6 from rfl,h1]
  rw [eLpNorm_smul_measure_of_ne_zero (ofReal_pos.mpr b8).ne',
   show (fun q=>c*ξ q)=c • ⇑ξ from rfl,eLpNorm_const_smul,b9,
   smul_eq_mul,<- mul_assoc]
  have b5:ENNReal.ofReal (L ^ d) ^ ((1 / 2:ℝ≥0∞).toReal)*ENNReal.ofReal ((Real.sqrt (L ^ d))⁻¹)=1 := by
   have c8:(1 / 2:ℝ≥0∞).toReal=(2:ℝ)⁻¹ := by rw [one_div,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
   rw [c8,ENNReal.ofReal_rpow_of_pos b8,<- one_div,<- Real.sqrt_eq_rpow,<- ENNReal.ofReal_mul h9.le,mul_inv_cancel₀ h9.ne',ENNReal.ofReal_one]
  rw [b5,one_mul]
 have h8:∀ ξ:Lp ℂ 2 nB,
   MemLp ((U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*ξ (h6 p))) 2 nM:=fun ξ=>by
  have a2:AEStronglyMeasurable (fun p=>c*ξ (h6 p)) (nM.restrict (U0 ×ˢ Set.univ)) :=
   (((Lp.aestronglyMeasurable ξ).const_mul c).smul_measure (ENNReal.ofReal (L ^ d))).comp_measurePreserving h7
  refine ⟨(aestronglyMeasurable_indicator_iff (b4.prod mSU)).mpr a2,?_⟩
  rw [a5 ξ];exact Lp.eLpNorm_lt_top ξ
 refine
  { toFun:=fun ξ=>(h8 ξ).toLp ((U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*ξ (h6 p)))
    map_add':=fun ξ η=>by
      apply Lp.ext
      have b6:(fun q=>(ξ+η:Lp ℂ 2 nB) q) =ᵐ[ENNReal.ofReal (L ^ d) • nB]
          (fun q=>ξ q+η q) := by
        change ∀ᵐ q ∂(ENNReal.ofReal (L ^ d) • nB),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul];have h0:nB {q | ¬ (ξ+η:Lp ℂ 2 nB) q=ξ q+η q}=0:=ae_iff.mp (Lp.coeFn_add ξ η);rw [h0,mul_zero]
      have a8:=h7.quasiMeasurePreserving.ae_eq_comp b6
      have a9:∀ᵐ p ∂nM,
          (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*(ξ+η:Lp ℂ 2 nB) (h6 p)) p =
            (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*ξ (h6 p)+c*η (h6 p)) p := by
        rw [ae_iff]
        have b0:{p | ¬ (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*(ξ+η:Lp ℂ 2 nB) (h6 p)) p =
            (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*ξ (h6 p)+c*η (h6 p)) p} ⊆
            {p | ¬ (ξ+η:Lp ℂ 2 nB) (h6 p)=ξ (h6 p)+η (h6 p)} ∩ (U0 ×ˢ Set.univ) := by
          intro p hp
          by_cases hpu:p ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))
          · simp only [mem_ofPred_eq,iOM hpu] at hp
            exact ⟨fun heq=>hp (by rw [heq,mul_add]),hpu⟩
          · simp [iNM hpu] at hp
        have h0:=ae_iff.mp a8;rw [restrict_apply' (b4.prod mSU)] at h0;exact measure_mono_null b0 h0
      filter_upwards [(h8 (ξ+η)).coeFn_toLp,(h8 ξ).coeFn_toLp,(h8 η).coeFn_toLp,Lp.coeFn_add ((h8 ξ).toLp _) ((h8 η).toLp _),a9] with p h1 h2 h3 h4 h5
      rw [h1,h4,Pi.add_apply,h2,h3,h5,Set.indicator_add]
    map_smul':=fun a ξ=>by
      apply Lp.ext
      have c0:(fun q=>(a • ξ:Lp ℂ 2 nB) q) =ᵐ[ENNReal.ofReal (L ^ d) • nB]
          (fun q=>a*ξ q) := by
        change ∀ᵐ q ∂(ENNReal.ofReal (L ^ d) • nB),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul];have h0:nB {q | ¬ (a • ξ:Lp ℂ 2 nB) q=a*ξ q}=0:=ae_iff.mp (Lp.coeFn_smul a ξ);rw [h0,mul_zero]
      have a2:=h7.quasiMeasurePreserving.ae_eq_comp c0
      have c9:∀ᵐ p ∂nM,
          (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*(a • ξ:Lp ℂ 2 nB) (h6 p)) p =
            (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>a • (c*ξ (h6 p))) p := by
        rw [ae_iff]
        have b0:{p | ¬ (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*(a • ξ:Lp ℂ 2 nB) (h6 p)) p =
            (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>a • (c*ξ (h6 p))) p} ⊆
            {p | ¬ (a • ξ:Lp ℂ 2 nB) (h6 p)=a*ξ (h6 p)} ∩ (U0 ×ˢ Set.univ) := by
          intro p hp
          by_cases hpu:p ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))
          · simp only [mem_ofPred_eq,iOM hpu] at hp
            exact ⟨fun heq=>hp (by rw [heq,smul_eq_mul];ring),hpu⟩
          · simp [iNM hpu] at hp
        have h0:=ae_iff.mp a2;rw [restrict_apply' (b4.prod mSU)] at h0;exact measure_mono_null b0 h0
      filter_upwards [(h8 (a • ξ)).coeFn_toLp,(h8 ξ).coeFn_toLp,Lp.coeFn_smul a ((h8 ξ).toLp _),c9] with p h1 h2 h3 h4
      rw [RingHom.id_apply,h1,h3,Pi.smul_apply,h2,h4,Set.indicator_smul]
    norm_map':=fun ξ=>by
      change ‖(h8 ξ).toLp ((U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator (fun p=>c*ξ (h6 p)))‖=‖ξ‖
      rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (h8 ξ).coeFn_toLp,a5 ξ] }
private lemma q10 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (ξ:Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ)))) :
  let L:ℝ:=r / 3
  let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d L})
  let iF:=z6 d X0 r hr (q0 hU)
  (z9 d μ X0 r hr hΦ hU ξ:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[μ.prod (volume:Measure (Fin d -> ℝ))]
   (U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))).indicator
    (fun p=>(((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)*ξ ((iF p.1).1,p.2+(iF p.1).2.1))) := by
 intro L U0 iF;unfold z9;dsimp only [LinearIsometry.coe_mk,LinearMap.coe_mk,AddHom.coe_mk];exact MemLp.coeFn_toLp _
private lemma q40 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (ξ:Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ)))) :
  let L:ℝ:=r / 3
  let B0:=q3 d L
  let nB:=(transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ))
  let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)
  (fun q:(X0 × (Fin d -> ℝ)) × B0 =>
   (z9 d μ X0 r hr hΦ hU ξ) (z7 d X0 L q)) =ᵐ[nB.prod vB]
   fun q=>(((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)*ξ q.1) := by
 intro L B0 nB vB
 have h9:0 < L := by positivity
 have a0:L <= r := by dsimp only [L];linarith
 have h6:B0 ⊆ openCube d r:=q4 h9 a0;have a1:=j9 (μ:=μ) hr hΦ h9 a0
 have h7:=a1.quasiMeasurePreserving.ae_eq_comp
  ((q10 hr hΦ hU ξ).filter_mono (ae_mono restrict_le_self))
 filter_upwards [h7] with ⟨⟨x,u⟩,⟨b,hb⟩⟩ hp
 dsimp only [Function.comp_apply] at hp;rw [hp]
 have a2:z7 d X0 L ((x,u),⟨b,hb⟩) ∈
   (flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {c:openCube d r | c.1 ∈ B0})) ×ˢ (Set.univ:Set (Fin d -> ℝ)) :=
  ⟨⟨(x,⟨b,h6 hb⟩),⟨trivial,hb⟩,rfl⟩,trivial⟩
 rw [iOM a2];have h8:=z2 hr hΦ (q0 hU) (x,⟨b,h6 hb⟩);change (((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)*ξ ((z6 d X0 r hr _ (flowBoxMap (d:=d) X0 r (x,⟨b,h6 hb⟩))).1,(u - b)+(z6 d X0 r hr _ (flowBoxMap (d:=d) X0 r (x,⟨b,h6 hb⟩))).2.1))=_;rw [h8,sub_add_cancel]
private lemma q14 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (ξ:Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ)))) :
  let L:ℝ:=r / 3
  let B0:=q3 d L
  let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
  ∀ᵐ p ∂(μ.prod (volume:Measure (Fin d -> ℝ))),p.1 ∉ U0 -> (z9 d μ X0 r hr hΦ hU ξ) p=0 := by
 intro L B0 U0
 filter_upwards [q10 hr hΦ hU ξ] with p hp hnot
 rw [hp]
 exact iNM (fun h=>hnot h.1) _
noncomputable def cornerProj (d:ℕ) {Ω:Type} [MeasurableSpace Ω]
  [MeasurableSpace.CountablySeparated Ω]
  (μ:Measure Ω) [IsFiniteMeasure μ]
  [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
  [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (X0:Set Ω) (r:ℝ) (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) :
  Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) →L[ℂ]
   Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) :=
 let V:=(z9 d μ X0 r hr hΦ hU).toContinuousLinearMap
 V.comp (adjoint V)
private lemma q74 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) :
  let V:=(z9 d μ X0 r hr hΦ hU).toContinuousLinearMap
  (adjoint V).comp V=1 := by
 intro V
 refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun v=>?_
 rw [cCA,aIL];exact (z9 d μ X0 r hr hΦ hU).inner_map_map u v
private lemma k1 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):IsStarProjection (cornerProj d μ X0 r hr hΦ hU) := by
 let V:=(z9 d μ X0 r hr hΦ hU).toContinuousLinearMap;have h6:(adjoint V).comp V=1:=q74 hr hΦ hU
 refine ⟨?_,?_⟩
 · change (V.comp (adjoint V)).comp (V.comp (adjoint V)) =
    V.comp (adjoint V)
   rw [comp_assoc,<- comp_assoc (adjoint V) V,h6,show (1:_ →L[ℂ] _)=ContinuousLinearMap.id ℂ _ from rfl,ContinuousLinearMap.id_comp]
 · change star (V.comp (adjoint V))=V.comp (adjoint V);rw [sEA,adjoint_comp,adjoint_adjoint]
private lemma q56 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (ξ:Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ)))):cornerProj d μ X0 r hr hΦ hU (z9 d μ X0 r hr hΦ hU ξ)=z9 d μ X0 r hr hΦ hU ξ := by
 change (z9 d μ X0 r hr hΦ hU).toContinuousLinearMap
  (((adjoint (z9 d μ X0 r hr hΦ hU).toContinuousLinearMap).comp (z9 d μ X0 r hr hΦ hU).toContinuousLinearMap) ξ)=_
 rw [q74 hr hΦ hU];rfl
private lemma q24 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (η:Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))))
  (horth:∀ (m:ℕ) (k:Fin d -> Fin (2 ^ m)) (ξ:Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ)))),
   let Umk:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ z5 d (r / 3) m k})
   have hUmk:MSt Umk :=
    hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod ((j6 d (r / 3) m k).preimage mSC))
   ⟪mulLeftOp (μ.prod (volume:Measure (Fin d -> ℝ))) (Umk.indicator (fun _=>(1:ℂ)))
     (measurable_const.indicator hUmk) 1 (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h])
     (z9 d μ X0 r hr hΦ hU ξ),η⟫_ℂ=0) :
  let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})
  ∀ᵐ p ∂(μ.prod (volume:Measure (Fin d -> ℝ))),p.1 ∈ U0 -> η p=0 := by
 intro U0;let L:ℝ:=r / 3
 have a4:0 < L := by positivity
 have d9:L <= r := by dsimp only [L];linarith
 let B0:=q3 d L;have c6:MSt B0:=q6 d L;have e0:B0 ⊆ openCube d r:=q4 a4 d9;let m0:=transverseMeasure (d:=d) μ X0 r;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nB:=m0.prod (volume:Measure (Fin d -> ℝ));let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have e7:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe c6
 have e3:vB Set.univ=ENNReal.ofReal (L ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun t ht=>e7.measurableSet_image.mpr ht) _ mSU,
   image_univ,Subtype.range_coe,j5 a4]
 haveI:IsFiniteMeasure vB:=⟨by rw [e3];exact ofReal_lt_top⟩
 have a1:=j9 (μ:=μ) hr hΦ a4 d9
 let G:(X0 × (Fin d -> ℝ)) × B0 -> ℂ:=fun q=>η (z7 d X0 L q)
 have b4:MemLp G 2 (nB.prod vB) := by
  have h1:MemLp (⇑η) 2 (nM.restrict (U0 ×ˢ Set.univ)) :=
   (Lp.memLp η).mono_measure restrict_le_self
  exact h1.comp_measurePreserving a1
 have a0:∀ (W:Set (X0 × (Fin d -> ℝ))) (hW:MSt W) (hWfin:nB W ≠ ⊤)
   (m:ℕ) (k:Fin d -> Fin (2 ^ m)),
   ∫ q in W ×ˢ (Subtype.val ⁻¹' z5 d L m k:Set B0),G q ∂(nB.prod vB)=0 := by
  intro W hW hWfin m k;let ξ:Lp ℂ 2 nB:=indicatorConstLp 2 hW hWfin (1:ℂ);let Umk:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ z5 d L m k})
  have hUmk:MSt Umk :=
   hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod ((j6 d L m k).preimage mSC))
  have h0:=horth m k ξ;dsimp only at h0;rw [L2.inner_def] at h0
  have b5:Umk ⊆ U0 := by
   rintro ω ⟨⟨x,b⟩,⟨_,hbk⟩,rfl⟩;exact ⟨(x,b),⟨trivial,j4 a4 m k hbk⟩,rfl⟩
  have c7:MSt U0 :=
   hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod (c6.preimage mSC))
  have a2:(∫ p in U0 ×ˢ Set.univ,
    ⟪(mulLeftOp nM (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator hUmk) 1
      (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h]) (z9 d μ X0 r hr hΦ hU ξ)) p,η p⟫_ℂ ∂nM)=0 := by
   refine Eq.trans ?_ h0
   rw [<- integral_indicator (c7.prod mSU)]
   refine integral_congr_ae ?_
   filter_upwards [q2 (Umk.indicator (fun _=>(1:ℂ)))
    (measurable_const.indicator hUmk) 1 (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h])
    (z9 d μ X0 r hr hΦ hU ξ)] with p hp
   by_cases hpu:p ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))
   · rw [iOM hpu]
   · have e5:p.1 ∉ Umk:=fun h=>hpu ⟨b5 h,trivial⟩
     rw [iNM hpu,hp,iNM e5,zero_mul,inner_zero_left]
  have e8:AEStronglyMeasurable (fun p:Ω × (Fin d -> ℝ) =>
    ⟪(mulLeftOp nM (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator hUmk) 1
      (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h]) (z9 d μ X0 r hr hΦ hU ξ)) p,η p⟫_ℂ)
    ((nB.prod vB).map (z7 d X0 L)) := by
   rw [a1.map_eq];exact ((Lp.aestronglyMeasurable _).inner (Lp.aestronglyMeasurable η)).mono_measure restrict_le_self
  rw [<- a1.map_eq,integral_map a1.measurable.aemeasurable e8] at a2;let c:ℂ:=((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)
  have c8:star c ≠ 0 := by
   dsimp only [c];have e6:0 < Real.sqrt (L ^ d):=Real.sqrt_pos.mpr (pow_pos a4 d);simp [e6.ne']
  have a6:=a1.quasiMeasurePreserving.ae_eq_comp
   ((q2 (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator hUmk) 1
    (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h])
    (z9 d μ X0 r hr hΦ hU ξ)).filter_mono (ae_mono restrict_le_self))
  have b6:(fun q:(X0 × (Fin d -> ℝ)) × B0=>ξ q.1) =ᵐ[nB.prod vB]
    fun q=>W.indicator (fun _=>(1:ℂ)) q.1 := by
   have c0:MPr (Prod.fst:(X0 × (Fin d -> ℝ)) × B0 -> X0 × (Fin d -> ℝ))
     (nB.prod vB) (ENNReal.ofReal (L ^ d) • nB) :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,e3]⟩
   have c9:(ξ:X0 × (Fin d -> ℝ) -> ℂ) =ᵐ[ENNReal.ofReal (L ^ d) • nB]
     W.indicator (fun _=>(1:ℂ)) := by
    change ∀ᵐ q ∂(ENNReal.ofReal (L ^ d) • nB),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul,ae_iff.mp indicatorConstLp_coeFn,mul_zero]
   exact c0.quasiMeasurePreserving.ae_eq_comp c9
  have c1:(∫ q,⟪(mulLeftOp nM (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator hUmk) 1
     (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h]) (z9 d μ X0 r hr hΦ hU ξ))
     (z7 d X0 L q),η (z7 d X0 L q)⟫_ℂ ∂(nB.prod vB)) =
    star c*∫ q in W ×ˢ (Subtype.val ⁻¹' z5 d L m k:Set B0),G q ∂(nB.prod vB) := by
   rw [<- integral_indicator (hW.prod ((j6 d L m k).preimage mSC)),<- integral_const_mul]
   refine integral_congr_ae ?_
   filter_upwards [a6,q40 hr hΦ hU ξ,b6] with ⟨⟨x,u⟩,⟨b,hb⟩⟩ h1 h2 h3
   dsimp only [Function.comp_apply] at h1;rw [h1,h2,h3]
   have a3:(b +ᵥ (x:Ω) ∈ Umk) ↔ b ∈ z5 d L m k := by
    constructor
    · rintro ⟨⟨x',b'⟩,⟨_,hb'⟩,hEq⟩;have d3:(x',b')=(x,⟨b,e0 hb⟩):=hΦ.injective hEq
      have:b'.1=b:=congrArg (fun p:X0 × openCube d r=>p.2.1) d3
      rwa [<- this]
    · intro hbk;exact ⟨(x,⟨b,e0 hb⟩),⟨trivial,hbk⟩,rfl⟩
   by_cases hw:(x,u) ∈ W <;> by_cases hbk:b ∈ z5 d L m k
   · have d0:b +ᵥ (x:Ω) ∈ Umk:=a3.mpr hbk;simp [z7,G,d0,hw,hbk,c,RCLike.inner_apply,Complex.star_def];ring
   · have d0:b +ᵥ (x:Ω) ∉ Umk:=fun h=>hbk (a3.mp h)
     simp [z7,G,d0,hw,hbk]
   · simp [z7,G,hw,hbk]
   · simp [z7,G,hw,hbk]
  rw [c1] at a2;exact (mul_eq_zero.mp a2).resolve_left c8
 have c2:G =ᵐ[nB.prod vB] 0 := by
  have c3:∀ R:ℕ,∀ᵐ q ∂(nB.prod vB),
    q.1.2 ∈ Set.pi Set.univ (fun _:Fin d=>Set.Icc (-(R:ℝ)) (R:ℝ)) -> G q=0 := by
   intro R
   let h7:Set (Fin d -> ℝ):=Set.pi Set.univ fun _:Fin d=>Set.Icc (-(R:ℝ)) (R:ℝ)
   have h6:MSt h7:=MeasurableSet.univ_pi fun _=>measurableSet_Icc
   have h8:volume h7 ≠ ⊤ := by
    dsimp only [h7];rw [MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _=>by rw [Real.volume_Icc];exact ofReal_ne_top
   let KR:Set ((X0 × (Fin d -> ℝ)) × B0):=(Set.univ ×ˢ h7) ×ˢ Set.univ;have b7:MSt KR:=(MeasurableSet.univ.prod h6).prod mSU
   have c4:(nB.prod vB) KR ≠ ⊤ := by
    rw [prod_prod,prod_prod]
    exact mul_ne_top (mul_ne_top (measure_ne_top m0 Set.univ) h8)
     (measure_ne_top vB Set.univ)
   haveI:IsFiniteMeasure ((nB.prod vB).restrict KR):=⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr c4⟩
   have h9:Integrable G ((nB.prod vB).restrict KR) :=
    (b4.mono_measure restrict_le_self).integrable one_le_two
   have a7:∀ E:Set ((X0 × (Fin d -> ℝ)) × B0),MSt E →
     ∫ q in E,G q ∂((nB.prod vB).restrict KR)=0 := by
    obtain ⟨hpiD,hspanD,hgenD⟩:=q67 (d:=d) a4;let C1:Set (Set (X0 × (Fin d -> ℝ))):={W | MSt W}
    let 𝒟:Set (Set B0) :=
     {S | ∃ (m:ℕ) (k:Fin d -> Fin (2 ^ m)),S=Subtype.val ⁻¹' z5 d L m k} ∪ {∅}
    have d1:IsPiSystem C1:=fun s₁ hs₁ s₂ hs₂ _ =>
     MeasurableSet.inter (show MSt s₁ from hs₁) (show MSt s₂ from hs₂)
    have b8:IsCountablySpanning C1 :=
     ⟨fun _=>Set.univ,fun _=>Set.mem_setOf.mpr mSU,Set.iUnion_const _⟩
    have c5:(inferInstance:MeasurableSpace (X0 × (Fin d -> ℝ)))=MeasurableSpace.generateFrom C1 :=
     (MeasurableSpace.generateFrom_measurableSet).symm
    have a8:(inferInstance:MeasurableSpace ((X0 × (Fin d -> ℝ)) × B0)) =
      MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) C1 𝒟) := by
     have h1:=generateFrom_prod_eq b8 hspanD;rw [<- c5,<- hgenD] at h1;exact h1
    have b9:IsPiSystem (Set.image2 (· ×ˢ ·) C1 𝒟):=d1.prod hpiD
    have a5:∫ q,G q ∂((nB.prod vB).restrict KR)=0 := by
     have h1:(Set.univ ×ˢ h7) ×ˢ (Subtype.val ⁻¹' z5 d L 0 (fun _=>⟨0,by norm_num⟩):Set B0)=KR := by ext ⟨⟨x,u⟩,⟨b,hb⟩⟩;simp [KR,q59,B0,hb]
     rw [<- h1]
     exact a0 (Set.univ ×ˢ h7) (MeasurableSet.univ.prod h6)
      (by rw [prod_prod];exact mul_ne_top (measure_ne_top m0 Set.univ) h8)
      0 (fun _=>⟨0,by norm_num⟩)
    refine MeasurableSpace.induction_on_inter a8 b9
     (by simp)
     (by
      rintro _ ⟨W,hW,S,hS,rfl⟩;have e4:MSt W:=hW
      rw [restrict_restrict (e4.prod (by
       rcases hS with ⟨m,k,rfl⟩ | rfl
       · exact (j6 d L m k).preimage mSC
       · exact MeasurableSet.empty))]
      rcases hS with ⟨m,k,rfl⟩ | rfl
      · have e9:(W ×ˢ (Subtype.val ⁻¹' z5 d L m k:Set B0)) ∩ KR =
          (W ∩ (Set.univ ×ˢ h7)) ×ˢ (Subtype.val ⁻¹' z5 d L m k:Set B0) := by
         ext ⟨⟨x,u⟩,b⟩;simp only [KR,mem_inter_iff,mem_prod,mem_univ,true_and,and_true]
         tauto
        rw [e9]
        have d4:nB (W ∩ (Set.univ ×ˢ h7)) ≠ ⊤ := by
         refine ne_top_of_le_ne_top ?_ (measure_mono (inter_subset_right (s:=W)))
         rw [prod_prod];exact mul_ne_top (measure_ne_top m0 Set.univ) h8
        exact a0 (W ∩ (Set.univ ×ˢ h7)) (e4.inter (MeasurableSet.univ.prod h6)) d4 m k
      · simp)
     (by
      intro E hE hE0;have d2:=integral_add_compl hE h9;rw [hE0,zero_add,a5] at d2
      exact d2)
     (by
      intro f hdisj hfm hf0;rw [integral_iUnion hfm hdisj h9.integrableOn]
      simp [hf0])
   have a9:∀ᵐ q ∂((nB.prod vB).restrict KR),G q=0 :=
    h9.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _=>a7 E hE
   rw [ae_restrict_iff' b7] at a9
   filter_upwards [a9] with q hq hbox
   exact hq ⟨⟨trivial,hbox⟩,trivial⟩
  filter_upwards [ae_all_iff.mpr c3] with q hq
  let R:ℕ:=⌈‖q.1.2‖⌉₊
  refine hq R fun i _=>?_
  have d5:|q.1.2 i| <= (R:ℝ) :=
   (Real.norm_eq_abs _ ▸ norm_le_pi_norm q.1.2 i).trans (Nat.le_ceil _)
  exact abs_le.mp d5
 have c7:MSt U0 :=
  hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod (c6.preimage mSC))
 have b0:MSt {p:Ω × (Fin d -> ℝ) | ¬ (Lp.aestronglyMeasurable η).mk η p=0} :=
  (((Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable) (measurableSet_singleton 0)).compl
 have hη_mk:(η:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[nM] (Lp.aestronglyMeasurable η).mk η :=
  (Lp.aestronglyMeasurable η).ae_eq_mk
 have d6:(fun q=>(Lp.aestronglyMeasurable η).mk η (z7 d X0 L q)) =ᵐ[nB.prod vB] 0 := by
  have d7:=a1.quasiMeasurePreserving.ae_eq_comp
   (hη_mk.filter_mono (ae_mono restrict_le_self))
  filter_upwards [d7,c2] with q h1 h2
  dsimp only [Function.comp_apply] at h1;rw [<- h1];exact h2
 have d8:(nM.restrict (U0 ×ˢ Set.univ)) {p | ¬ (Lp.aestronglyMeasurable η).mk η p=0}=0 := by
  rw [<- a1.map_eq,map_apply a1.measurable b0];exact ae_iff.mp d6
 have b3:∀ᵐ p ∂(nM.restrict (U0 ×ˢ Set.univ)),(Lp.aestronglyMeasurable η).mk η p=0 :=
  ae_iff.mpr d8
 rw [ae_restrict_iff' (c7.prod mSU)] at b3
 filter_upwards [hη_mk,b3] with p h1 h2 hpU₀
 rw [h1,h2 ⟨hpU₀,trivial⟩]
private lemma q97 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (m₀:ℕ) (k₀:Fin d -> Fin (2 ^ m₀))
  (ξ:Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ)))) :
  let L:ℝ:=r / 3
  let nM:=μ.prod (volume:Measure (Fin d -> ℝ))
  let Umk:Set Ω :=
   flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ z5 d L m₀ k₀})
  have hUmk:MSt Umk :=
   hΦ.measurableSet_image.mpr
    (MeasurableSet.univ.prod ((j6 d L m₀ k₀).preimage mSC))
  cornerProj d μ X0 r hr hΦ hU
   (mulLeftOp nM (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator hUmk) 1
    (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h]) (z9 d μ X0 r hr hΦ hU ξ)) =
   (((2:ℝ) ^ (m₀*d):ℝ)⁻¹:ℂ) • z9 d μ X0 r hr hΦ hU ξ := by
 intro L nM Umk hUmk
 have h6:0 < L := by positivity
 have a6:L <= r := by dsimp only [L];linarith
 let B0:=q3 d L;have a7:MSt B0:=q6 d L;have a8:B0 ⊆ openCube d r:=q4 h6 a6;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
 have b5:MSt U0 :=
  hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod (a7.preimage mSC))
 let m0:=transverseMeasure (d:=d) μ X0 r;let nB:=m0.prod (volume:Measure (Fin d -> ℝ));let V:=z9 d μ X0 r hr hΦ hU
 let Pmk:=mulLeftOp nM (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator hUmk) 1
  (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h])
 let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)
 have a9:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe a7
 have a0:=j9 (μ:=μ) hr hΦ h6 a6
 have h8:vB (Subtype.val ⁻¹' z5 d L m₀ k₀:Set B0) =
   ENNReal.ofReal ((L / (2:ℝ) ^ m₀) ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun t ht=>a9.measurableSet_image.mpr ht) _
   ((j6 d L m₀ k₀).preimage mSC)]
  have b0:Subtype.val '' (Subtype.val ⁻¹' z5 d L m₀ k₀:Set B0)=z5 d L m₀ k₀ := by
   ext b;simp only [mem_image,mPI,Subtype.exists]
   exact ⟨fun ⟨_,_,hb,rfl⟩=>hb,fun hb=>⟨b,j4 h6 m₀ k₀ hb,hb,rfl⟩⟩
  rw [b0,z5,MeasureTheory.volume_pi_pi]
  have a4:∀ i:Fin d,
    volume (Set.Ico ((k₀ i:ℝ)*(L / (2:ℝ) ^ m₀)) (((k₀ i:ℝ)+1)*(L / (2:ℝ) ^ m₀))) =
     ENNReal.ofReal (L / (2:ℝ) ^ m₀):=fun i=>by
   rw [Real.volume_Ico];congr 1;ring
  simp_rw [a4,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [ENNReal.ofReal_pow (div_nonneg h6.le (by positivity))]
 have a1:∀ η:Lp ℂ 2 nB,
   ⟪V η,Pmk (V ξ)⟫_ℂ=⟪V η,(((2:ℝ) ^ (m₀*d):ℝ)⁻¹:ℂ) • V ξ⟫_ℂ := by
  intro η;rw [inner_smul_right,V.inner_map_map,L2.inner_def,L2.inner_def]
  have a2:(∫ p,⟪(V η) p,(Pmk (V ξ)) p⟫_ℂ ∂nM) =
    ∫ p in U0 ×ˢ Set.univ,⟪(V η) p,(Pmk (V ξ)) p⟫_ℂ ∂nM := by
   rw [<- integral_indicator (b5.prod mSU)]
   refine integral_congr_ae ?_
   filter_upwards [q14 hr hΦ hU η] with p hp
   by_cases hpu:p ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))
   · rw [iOM hpu]
   · have b3:p.1 ∉ U0:=fun h=>hpu ⟨h,trivial⟩
     have b6:(V η) p=0:=hp (by simpa [U0,B0,L] using b3)
     rw [iNM hpu,b6,inner_zero_left]
  rw [a2]
  have b7:AEStronglyMeasurable (fun p:Ω × (Fin d -> ℝ)=>⟪(V η) p,(Pmk (V ξ)) p⟫_ℂ)
    ((nB.prod vB).map (z7 d X0 L)) := by
   rw [a0.map_eq];exact ((Lp.aestronglyMeasurable (V η)).inner (Lp.aestronglyMeasurable _)).mono_measure restrict_le_self
  rw [<- a0.map_eq,integral_map a0.measurable.aemeasurable b7]
  have h9:=a0.quasiMeasurePreserving.ae_eq_comp
   ((q2 (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator hUmk) 1
    (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h]) (V ξ)).filter_mono
     (ae_mono restrict_le_self))
  have hI:(∫ q,⟪(V η) (z7 d X0 L q),(Pmk (V ξ)) (z7 d X0 L q)⟫_ℂ ∂(nB.prod vB)) =
    ∫ q,(((L ^ d:ℝ)⁻¹:ℂ)*⟪η q.1,ξ q.1⟫_ℂ) *
     (Subtype.val ⁻¹' z5 d L m₀ k₀:Set B0).indicator (fun _=>(1:ℂ)) q.2 ∂(nB.prod vB) := by
   refine integral_congr_ae ?_
   filter_upwards [h9,q40 hr hΦ hU η,q40 hr hΦ hU ξ] with ⟨⟨x,u⟩,⟨b,hb⟩⟩ h1 h2 h3
   dsimp only [Function.comp_apply] at h1;rw [h1,h2,h3]
   have h7:(b +ᵥ (x:Ω) ∈ Umk) ↔ b ∈ z5 d L m₀ k₀ := by
    constructor
    · rintro ⟨⟨x',b'⟩,⟨_,hb'⟩,hEq⟩;have a5:(x',b')=(x,⟨b,a8 hb⟩):=hΦ.injective hEq
      have:b'.1=b:=congrArg (fun p:X0 × openCube d r=>p.2.1) a5
      rwa [<- this]
    · intro hbk;exact ⟨(x,⟨b,a8 hb⟩),⟨trivial,hbk⟩,rfl⟩
   have b8:((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)*((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)=((L ^ d:ℝ)⁻¹:ℂ) := by
    have b9:0 <= L ^ d:=pow_nonneg h6.le d;rw [<- mul_inv,<- Complex.ofReal_mul,Real.mul_self_sqrt b9]
   by_cases hbk:b ∈ z5 d L m₀ k₀
   · have a3:b +ᵥ (x:Ω) ∈ Umk:=h7.mpr hbk;simp only [z7,a3,iOM,one_mul,mPI,hbk,mul_one];rw [show (r / 3:ℝ)=L from rfl];change ⟪(((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ) • η (x,u)),(((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ) • ξ (x,u))⟫_ℂ=_;rw [inner_smul_left,inner_smul_right];simp only [map_inv₀,conj_ofReal];rw [<- mul_assoc,b8]
   · have a3:b +ᵥ (x:Ω) ∉ Umk:=fun h=>hbk (h7.mp h)
     simp [z7,a3,hbk]
  rw [hI]
  haveI:IsFiniteMeasure m0:=q1 hr hΦ
  haveI:IsFiniteMeasure vB:=⟨by
   rw [comap_apply Subtype.val Subtype.val_injective
    (fun t ht=>a9.measurableSet_image.mpr ht) _ mSU,
    image_univ,Subtype.range_coe,j5 h6]
   exact ofReal_lt_top⟩
  rw [integral_prod_mul (f:=fun z:X0 × (Fin d -> ℝ)=>(((L ^ d:ℝ)⁻¹:ℂ)*⟪η z,ξ z⟫_ℂ))
    (g:=fun b:B0=>(Subtype.val ⁻¹' z5 d L m₀ k₀:Set B0).indicator (fun _=>(1:ℂ)) b),
   integral_const_mul,
   integral_indicator_const (1:ℂ) ((j6 d L m₀ k₀).preimage mSC),
   real_def,h8,toReal_ofReal (pow_nonneg (div_nonneg h6.le (by positivity)) d),
   real_smul,mul_one]
  rw [mul_comm (((L ^ d:ℝ)⁻¹:ℂ)*_),<- mul_assoc];congr 1
  have c0:(L:ℂ) ^ d ≠ 0 := by exact_mod_cast (pow_pos h6 d).ne'
  have c1:((2:ℂ) ^ m₀) ^ d ≠ 0:=pow_ne_zero _ (pow_ne_zero _ two_ne_zero);push_cast;rw [div_pow,<- pow_mul]
  field_simp
 have b4:adjoint V.toContinuousLinearMap (Pmk (V ξ)) =
   (((2:ℝ) ^ (m₀*d):ℝ)⁻¹:ℂ) • ξ := by
  apply ext_inner_left ℂ
  intro η;rw [aIR];change ⟪V η,Pmk (V ξ)⟫_ℂ=⟪η,(((2:ℝ) ^ (m₀*d):ℝ)⁻¹:ℂ) • ξ⟫_ℂ;rw [a1 η,inner_smul_right,inner_smul_right,V.inner_map_map]
 change V.toContinuousLinearMap (adjoint V.toContinuousLinearMap (Pmk (V ξ)))=_;rw [b4,map_smul];rfl
private def w4 (d:ℕ) {Ω:Type} [AddAction (Fin d -> ℝ) Ω]
  (X0:Set Ω) (r:ℝ) (m:ℕ) (k:Fin d -> Fin (2 ^ m)):Set Ω :=
 flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ z5 d (r / 3) m k})
omit [MeasurableSpace.CountablySeparated Ω] [MeasurableVAdd (Fin d -> ℝ) Ω] in
private lemma q20 (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (m:ℕ) (k:Fin d -> Fin (2 ^ m)) :
  MSt (w4 d X0 r m k) :=
 hΦ.measurableSet_image.mpr
  (MeasurableSet.univ.prod ((j6 d (r / 3) m k).preimage mSC))
private noncomputable def k4 (d:ℕ) {Ω:Type} [MeasurableSpace Ω]
  (μ:Measure Ω) [AddAction (Fin d -> ℝ) Ω]
  (X0:Set Ω) (r:ℝ) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (m:ℕ) (k:Fin d -> Fin (2 ^ m)) :
  Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) →L[ℂ]
   Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) :=
 letI:=Classical.propDecidable
 mulLeftOp (μ.prod (volume:Measure (Fin d -> ℝ)))
  ((w4 d X0 r m k).indicator (fun _=>(1:ℂ)))
  (measurable_const.indicator (q20 hΦ m k)) 1
  (fun ω=>by by_cases h:ω ∈ w4 d X0 r m k <;> simp [h])
private lemma k2 (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (m:ℕ) (k:Fin d -> Fin (2 ^ m)) (ξ:Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ)))):(k4 d μ X0 r hΦ m k ξ:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[μ.prod (volume:Measure (Fin d -> ℝ))] fun p=>(w4 d X0 r m k).indicator (fun _=>(1:ℂ)) p.1*ξ p := by
 unfold k4;exact q2 _ _ _ _ ξ
private noncomputable def q11 (d:ℕ) {Ω:Type} [MeasurableSpace Ω]
  (μ:Measure Ω) [IsFiniteMeasure μ]
  [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
  [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (X0:Set Ω) (r:ℝ) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (m:ℕ) :
  Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) →L[ℂ]
   Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) :=
 let cShift (k:Fin d -> Fin (2 ^ m)):Fin d -> ℝ :=
  fun i=>(k i:ℝ)*((r / 3) / (2:ℝ) ^ m)
 (((2:ℝ) ^ (m*d):ℝ)⁻¹:ℂ) •
  ∑ j:Fin d -> Fin (2 ^ m),∑ k:Fin d -> Fin (2 ^ m),k4 d μ X0 r hΦ m j*actionShiftOp d μ (cShift k - cShift j)*k4 d μ X0 r hΦ m k
private lemma q76 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (m:ℕ) {j k:Fin d -> Fin (2 ^ m)} (hne:j ≠ k):Disjoint (w4 d X0 r m j) (w4 d X0 r m k) := by
 have a0:0 < r / 3 := by positivity
 rw [Set.disjoint_left];rintro ω ⟨⟨x1,b1⟩,⟨_,hb₁⟩,rfl⟩ ⟨⟨x2,b2⟩,⟨_,hb₂⟩,hEq⟩
 have h7:b2.1=b1.1:=congrArg (fun p:X0 × openCube d r=>p.2.1) (hΦ.injective hEq)
 apply hne;ext i
 have h1:=hb₁ i trivial;have h2:=hb₂ i trivial;rw [h7] at h2
 have h6:0 < (r / 3) / (2:ℝ) ^ m:=div_pos a0 (by positivity)
 have h8:(j i:ℝ) < (k i:ℝ)+1 :=
  lt_of_mul_lt_mul_right (lt_of_le_of_lt h1.1 h2.2) h6.le
 have h9:(k i:ℝ) < (j i:ℝ)+1 :=
  lt_of_mul_lt_mul_right (lt_of_le_of_lt h2.1 h1.2) h6.le
 have a1:(j i:ℕ) < (k i:ℕ)+1 := by exact_mod_cast h8
 have a2:(k i:ℕ) < (j i:ℕ)+1 := by exact_mod_cast h9
 omega
private lemma q69 (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (m:ℕ) (j k:Fin d -> Fin (2 ^ m)):k4 d μ X0 r hΦ m j*k4 d μ X0 r hΦ m k=if j=k then k4 d μ X0 r hΦ m j else 0 := by
 classical
 let nM:=μ.prod (volume:Measure (Fin d -> ℝ));ext1 ξ;apply Lp.ext
 filter_upwards [k2 hΦ m j (k4 d μ X0 r hΦ m k ξ),k2 hΦ m k ξ,k2 hΦ m j ξ,Lp.coeFn_zero ℂ 2 nM] with p h1 h2 h3 h0
 change (k4 d μ X0 r hΦ m j (k4 d μ X0 r hΦ m k ξ)) p=((if j=k then k4 d μ X0 r hΦ m j else 0) ξ) p
 rw [h1,h2]
 by_cases hjk:j=k
 · subst hjk;rw [if_pos rfl,h3]
   by_cases hp:p.1 ∈ w4 d X0 r m j <;> simp [hp]
 · rw [if_neg hjk];change _=(0:Lp ℂ 2 nM) p;rw [h0,Pi.zero_apply]
   by_cases hpj:p.1 ∈ w4 d X0 r m j
   · have h6:p.1 ∉ w4 d X0 r m k :=
      Set.disjoint_left.mp (q76 hr hΦ m hjk) hpj
     simp [hpj,h6]
   · simp [hpj]
private lemma q85 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (m:ℕ) (j k:Fin d -> Fin (2 ^ m)) :
  let cShift (l:Fin d -> Fin (2 ^ m)):Fin d -> ℝ:=fun i=>(l i:ℝ)*((r / 3) / (2:ℝ) ^ m)
  k4 d μ X0 r hΦ m j*actionShiftOp d μ (cShift k - cShift j) =
   actionShiftOp d μ (cShift k - cShift j)*k4 d μ X0 r hΦ m k := by
 classical
 intro cShift
 have h6:0 < r / 3 := by positivity
 have h9:q3 d (r / 3) ⊆ openCube d r:=q4 h6 (by linarith)
 ext1 ξ;apply Lp.ext
 have h8:=(w9 (μ:=μ) (cShift k - cShift j)).quasiMeasurePreserving.ae_eq_comp
  (k2 hΦ m k ξ)
 filter_upwards [k2 hΦ m j (actionShiftOp d μ (cShift k - cShift j) ξ),k9 (μ:=μ) (cShift k - cShift j) ξ,k9 (μ:=μ) (cShift k - cShift j) (k4 d μ X0 r hΦ m k ξ),h8] with p h1 h2 h3 h4
 dsimp only [Function.comp_apply] at h4;change (k4 d μ X0 r hΦ m j (actionShiftOp d μ (cShift k - cShift j) ξ)) p=(actionShiftOp d μ (cShift k - cShift j) (k4 d μ X0 r hΦ m k ξ)) p;rw [h1,h2,h3,h4]
 have h7:p.1 ∈ w4 d X0 r m j ↔ ((cShift k - cShift j) +ᵥ p.1) ∈ w4 d X0 r m k := by
  constructor
  · rintro ⟨⟨x,b⟩,⟨_,hbj⟩,hEq⟩
    have hb':b.1+(cShift k - cShift j) ∈ z5 d (r / 3) m k:=fun i _=>by
     have hi:=hbj i trivial;simp only [Pi.add_apply,Pi.sub_apply,cShift]
     constructor <;> linarith [hi.1,hi.2]
    refine ⟨(x,⟨b.1+(cShift k - cShift j),h9 (j4 h6 m k hb')⟩),⟨trivial,hb'⟩,?_⟩
    change (b.1+(cShift k - cShift j)) +ᵥ (x:Ω)=(cShift k - cShift j) +ᵥ p.1;have a0:b.1 +ᵥ (x:Ω)=p.1:=hEq;rw [add_comm,add_vadd,a0]
  · rintro ⟨⟨x,b⟩,⟨_,hbk⟩,hEq⟩
    have hb':b.1 - (cShift k - cShift j) ∈ z5 d (r / 3) m j:=fun i _=>by
     have hi:=hbk i trivial;simp only [Pi.sub_apply,cShift]
     constructor <;> linarith [hi.1,hi.2]
    refine ⟨(x,⟨b.1 - (cShift k - cShift j),h9 (j4 h6 m j hb')⟩),⟨trivial,hb'⟩,?_⟩
    change (b.1 - (cShift k - cShift j)) +ᵥ (x:Ω)=p.1;rw [sub_eq_add_neg,add_comm,add_vadd];have h1':b.1 +ᵥ (x:Ω)=(cShift k - cShift j) +ᵥ p.1:=hEq;rw [h1',neg_vadd_vadd]
 by_cases hpj:p.1 ∈ w4 d X0 r m j
 · simp [hpj,h7.mp hpj]
 · simp [hpj,mt h7.mpr hpj]
private lemma q48 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (m:ℕ):q11 d μ X0 r hΦ m ∈ transformationGroupVN d μ ∧ ∀ v,‖q11 d μ X0 r hΦ m v‖ <= ‖v‖ := by
 classical
 let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let M:=transformationGroupVN d μ;let Pmk:=k4 d μ X0 r hΦ m
 let h6 (k:Fin d -> Fin (2 ^ m)):Fin d -> ℝ:=fun i=>(k i:ℝ)*((r / 3) / (2:ℝ) ^ m)
 let h7 (j k:Fin d -> Fin (2 ^ m)):=Pmk j*actionShiftOp d μ (h6 k - h6 j)*Pmk k
 have h8:∀ k,Pmk k ∈ M:=fun k =>
  z1 (Or.inl ⟨_,measurable_const.indicator (q20 hΦ m k),1,_,rfl⟩)
 have a5:q11 d μ X0 r hΦ m ∈ M := by
  refine M.smul_mem ?_ _
  refine M.sum_mem fun j _=>M.sum_mem fun k _ =>
   M.mul_mem (M.mul_mem (h8 j) (z1 (Or.inr ⟨_,rfl⟩))) (h8 k)
 have a1:∀ j k k' l:Fin d -> Fin (2 ^ m),
   h7 j k*h7 k' l=if k=k' then h7 j l else 0:=fun j k k' l=>by
  dsimp only [h7]
  calc
    (Pmk j*actionShiftOp d μ (h6 k - h6 j)*Pmk k)*(Pmk k'*actionShiftOp d μ (h6 l - h6 k')*Pmk l)
       =Pmk j*actionShiftOp d μ (h6 k - h6 j)*(Pmk k*Pmk k') *
            actionShiftOp d μ (h6 l - h6 k')*Pmk l := by noncomm_ring
    _=if k=k' then Pmk j*actionShiftOp d μ (h6 l - h6 j)*Pmk l else 0 := by
        rw [q69 hr hΦ m k k']
        by_cases hkk:k=k'
        · subst hkk;rw [if_pos rfl,if_pos rfl]
          calc
            Pmk j*actionShiftOp d μ (h6 k - h6 j)*Pmk k*actionShiftOp d μ (h6 l - h6 k)*Pmk l
               =Pmk j*(Pmk j*actionShiftOp d μ (h6 k - h6 j)) *
                    actionShiftOp d μ (h6 l - h6 k)*Pmk l := by
                  rw [mul_assoc (Pmk j),<- q85 hr hΦ m j k]
            _=(Pmk j*Pmk j) *
                  (actionShiftOp d μ (h6 k - h6 j)*actionShiftOp d μ (h6 l - h6 k)) *
                  Pmk l := by noncomm_ring
            _=Pmk j*actionShiftOp d μ (h6 l - h6 j)*Pmk l := by
                  have a9:(h6 k - h6 j)+(h6 l - h6 k)=h6 l - h6 j := by ext i;simp
                  rw [q69 hr hΦ m j j,if_pos rfl,z18,a9]
        · rw [if_neg hkk,if_neg hkk];simp
 have a0:∀ j k:Fin d -> Fin (2 ^ m),star (h7 j k)=h7 k j:=fun j k=>by
  dsimp only [h7]
  have a6:∀ l,star (Pmk l)=Pmk l:=fun l =>
   (w0 nM (q20 hΦ m l)).isSelfAdjoint.star_eq
  rw [star_mul,star_mul,a6 k,a6 j,q64,neg_sub]
  noncomm_ring
 have h9:IsStarProjection (q11 d μ X0 r hΦ m) := by
  have a8:(Fintype.card (Fin d -> Fin (2 ^ m)):ℂ)=((2:ℝ) ^ (m*d):ℝ) := by
   rw [Fintype.card_pi];simp only [Fintype.card_fin,Finset.prod_const,Finset.card_univ];push_cast;rw [<- pow_mul]
  have a3:(((2:ℝ) ^ (m*d):ℝ):ℂ) ≠ 0 := by
   exact_mod_cast (pow_pos (show (0:ℝ) < 2 by norm_num) (m*d)).ne'
  have a2:q11 d μ X0 r hΦ m =
    (((2:ℝ) ^ (m*d):ℝ)⁻¹:ℂ) • ∑ j:Fin d -> Fin (2 ^ m),∑ k:Fin d -> Fin (2 ^ m),h7 j k:=rfl
  refine ⟨?_,?_⟩
  · change q11 d μ X0 r hΦ m*q11 d μ X0 r hΦ m=q11 d μ X0 r hΦ m;rw [a2,smul_mul_smul_comm,Finset.sum_mul]
    have a7:∀ j:Fin d -> Fin (2 ^ m),
      (∑ k,h7 j k)*(∑ j',∑ l,h7 j' l)=((2:ℝ) ^ (m*d):ℂ) • ∑ l,h7 j l:=fun j=>by
     rw [Finset.sum_mul]
     calc
       ∑ k,h7 j k*∑ j',∑ l,h7 j' l
          =∑ k,∑ j',∑ l,h7 j k*h7 j' l := by simp_rw [Finset.mul_sum]
       _=∑ k,∑ j',∑ l,(if k=j' then h7 j l else 0) :=
             Finset.sum_congr rfl fun k _=>Finset.sum_congr rfl fun j' _ =>
               Finset.sum_congr rfl fun l _=>a1 j k j' l
       _=∑ _k:Fin d -> Fin (2 ^ m),∑ l,h7 j l := by
             refine Finset.sum_congr rfl fun k _=>?_
             have a4:∀ j',(∑ l,if k=j' then h7 j l else 0) =
                 if k=j' then ∑ l,h7 j l else 0:=fun j'=>by split_ifs <;> simp
             simp only [a4,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
       _=((2:ℝ) ^ (m*d):ℂ) • ∑ l,h7 j l := by
             rw [Finset.sum_const,Finset.card_univ,<- Nat.cast_smul_eq_nsmul ℂ,a8];push_cast;rfl
    simp_rw [a7,<- Finset.smul_sum,smul_smul]
    rw [show ((2:ℝ) ^ (m*d):ℂ)=(((2:ℝ) ^ (m*d):ℝ):ℂ) by push_cast;rfl,
     mul_assoc,inv_mul_cancel₀ a3,mul_one]
  · change star (q11 d μ X0 r hΦ m)=q11 d μ X0 r hΦ m;rw [a2,star_smul,star_sum];simp_rw [star_sum,a0];rw [Finset.sum_comm];congr 1;simp
 refine ⟨a5,fun v=>?_⟩
 let qm:=q11 d μ X0 r hΦ m
 by_cases h0:‖qm v‖=0
 · rw [h0];exact norm_nonneg v
 · have b3:0 < ‖qm v‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
   have b4:‖qm v‖ ^ 2 <= ‖v‖*‖qm v‖ := by
    have h1:⟪qm v,qm v⟫_ℂ=⟪v,qm v⟫_ℂ := by
     have b0:star qm*qm=qm := by rw [h9.isSelfAdjoint.star_eq,h9.isIdempotentElem]
     calc
       ⟪qm v,qm v⟫_ℂ=⟪v,(star qm*qm) v⟫_ℂ := by
         change _=⟪v,star qm (qm v)⟫_ℂ;rw [sEA qm,aIR]
       _=⟪v,qm v⟫_ℂ := by rw [b0]
    have h2:‖qm v‖ ^ 2=‖⟪v,qm v⟫_ℂ‖ := by
     rw [<- h1,inner_self_eq_norm_sq_to_K];simp [norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    rw [h2];exact norm_inner_le_norm v (qm v)
   nlinarith
private lemma q91 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (m₀:ℕ) (k₀:Fin d -> Fin (2 ^ m₀)) (ξ:Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ)))) (m:ℕ) (hm:m₀ <= m):q11 d μ X0 r hΦ m (k4 d μ X0 r hΦ m₀ k₀ (z9 d μ X0 r hr hΦ hU ξ))=(((2:ℝ) ^ (m₀*d):ℝ)⁻¹:ℂ) • z9 d μ X0 r hr hΦ hU ξ := by
 classical
 let L:ℝ:=r / 3
 have a2:0 < L := by positivity
 have e6:L <= r := by dsimp only [L];linarith
 let B0:=q3 d L;have c3:B0 ⊆ openCube d r:=q4 a2 e6;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0});let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let V:=z9 d μ X0 r hr hΦ hU;let Pmk:=k4 d μ X0 r hΦ;let Umk:=w4 d X0 r
 let h8 (k:Fin d -> Fin (2 ^ m)):Fin d -> ℝ:=fun i=>(k i:ℝ)*(L / (2:ℝ) ^ m)
 let h9 (j k:Fin d -> Fin (2 ^ m)):=Pmk m j*actionShiftOp d μ (h8 k - h8 j)*Pmk m k
 have b9:∀ j k:Fin d -> Fin (2 ^ m),h9 j k (V ξ)=Pmk m j (V ξ):=fun j k=>by
  have c4:h9 j k=Pmk m j*actionShiftOp d μ (h8 k - h8 j) := by
   dsimp only [h9];rw [q85 hr hΦ m j k,mul_assoc,q69 hr hΦ m k k,if_pos rfl]
  rw [c4];let t:=h8 k - h8 j;have a7:=q10 hr hΦ hU ξ;have a9:=(w9 (μ:=μ) t).quasiMeasurePreserving.ae_eq_comp a7
  apply Lp.ext
  filter_upwards [k2 hΦ m j (actionShiftOp d μ t (V ξ)),k9 (μ:=μ) t (V ξ),a9,k2 hΦ m j (V ξ),a7] with p h1 h2 h3 h4 h5
  dsimp only [Function.comp_apply] at h3;change (Pmk m j (actionShiftOp d μ t (V ξ))) p=(Pmk m j (V ξ)) p;rw [h1,h2,h3,h4,h5]
  by_cases hpj:p.1 ∈ Umk m j
  · rw [iOM hpj,one_mul,one_mul];rcases hpj with ⟨⟨x,b⟩,⟨_,hbj⟩,hpEq⟩;have d3:p.1=b.1 +ᵥ (x:Ω):=hpEq.symm;have a3:b.1 ∈ B0:=j4 a2 m j hbj
    have b0:b.1+t ∈ z5 d L m k:=fun i _=>by
     have hi:=hbj i trivial;simp only [t,Pi.add_apply,Pi.sub_apply,h8]
     constructor <;> linarith [hi.1,hi.2]
    have h6:b.1+t ∈ B0:=j4 a2 m k b0
    have d0:p ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ)) :=
     ⟨⟨(x,b),⟨trivial,a3⟩,hpEq⟩,trivial⟩
    have d1:(t +ᵥ p.1,p.2 - t) ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ)) := by
     refine ⟨⟨(x,⟨b.1+t,c3 h6⟩),⟨trivial,h6⟩,?_⟩,trivial⟩
     change (b.1+t) +ᵥ (x:Ω)=t +ᵥ p.1;rw [d3,add_comm,add_vadd]
    rw [iOM d1,iOM d0]
    have c5:z6 d X0 r hr (q0 hU) p.1=(x,b) := by rw [<- hpEq];exact z2 hr hΦ (q0 hU) (x,b)
    have c6:z6 d X0 r hr (q0 hU) (t +ᵥ p.1) =
      (x,⟨b.1+t,c3 h6⟩) := by
     have d4:flowBoxMap (d:=d) X0 r (x,⟨b.1+t,c3 h6⟩)=t +ᵥ p.1 := by change (b.1+t) +ᵥ (x:Ω)=t +ᵥ p.1;rw [d3,add_comm,add_vadd]
     rw [<- d4];exact z2 hr hΦ (q0 hU) _
    rw [c5,c6];congr 2;exact Prod.ext rfl (by ext i;simp)
  · simp [Umk,hpj]
 have a4:∑ j:Fin d -> Fin (2 ^ m),Pmk m j (V ξ)=V ξ := by
  have d5:U0=⋃ j:Fin d -> Fin (2 ^ m),Umk m j := by
   ext ω;simp only [mem_iUnion]
   constructor
   · rintro ⟨⟨x,b⟩,⟨_,hbB⟩,rfl⟩
     have b8:(0:ℝ) < (2:ℝ) ^ m := by positivity
     have h7:0 < L / (2:ℝ) ^ m:=div_pos a2 b8
     let j:Fin d -> Fin (2 ^ m):=fun i =>
      ⟨⌊b.1 i / (L / (2:ℝ) ^ m)⌋₊,by
       have a1:=hbB i trivial
       have a8:b.1 i / (L / (2:ℝ) ^ m) < (2:ℝ) ^ m := by rw [div_lt_iff₀ h7,mul_div_cancel₀ L b8.ne'];exact a1.2
       exact Nat.floor_lt (div_nonneg a1.1 h7.le) |>.mpr (by exact_mod_cast a8)⟩
     refine ⟨j,(x,b),⟨trivial,fun i _=>?_⟩,rfl⟩
     have a1:=hbB i trivial;exact ⟨(le_div_iff₀ h7).mp (Nat.floor_le (div_nonneg a1.1 h7.le)),(div_lt_iff₀ h7).mp (Nat.lt_floor_add_one _)⟩
   · rintro ⟨j,⟨x,b⟩,⟨_,hbj⟩,rfl⟩;exact ⟨(x,b),⟨trivial,j4 a2 m j hbj⟩,rfl⟩
  have b3:∀ s:Finset (Fin d -> Fin (2 ^ m)),
    ((∑ j ∈ s,Pmk m j (V ξ):Lp ℂ 2 nM):Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[nM]
     fun p=>∑ j ∈ s,(Umk m j).indicator (fun _=>(1:ℂ)) p.1*(V ξ) p := by
   intro s
   induction s using Finset.induction_on with
   | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 nM] with p hp;simp only [Finset.sum_empty,hp,Pi.zero_apply]
   | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (Pmk m a (V ξ)) (∑ j ∈ s,Pmk m j (V ξ)),k2 hΦ m a (V ξ),ih] with p hadd h1 h2
    rw [Finset.sum_insert ha,hadd,Pi.add_apply,h1,h2,Finset.sum_insert ha]
  apply Lp.ext
  filter_upwards [b3 Finset.univ,q14 hr hΦ hU ξ] with p hp hzero
  rw [hp]
  by_cases hpU:p.1 ∈ U0
  · rw [d5] at hpU;rcases mem_iUnion.mp hpU with ⟨j₀,hj₀⟩
    have a5:∀ j:Fin d -> Fin (2 ^ m),
      (Umk m j).indicator (fun _=>(1:ℂ)) p.1*(V ξ) p=if j=j₀ then (V ξ) p else 0:=fun j=>by
     by_cases hjj:j=j₀
     · subst hjj;simp [hj₀]
     · have d6:p.1 ∉ Umk m j:=Set.disjoint_left.mp (q76 hr hΦ m hjj).symm hj₀;simp [hjj,d6]
    simp only [a5,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  · have h0:(V ξ) p=0:=hzero (by simpa [U0,B0,L] using hpU)
    simp [h0]
 let S:Finset (Fin d -> Fin (2 ^ m)) :=
  Finset.univ.filter fun k=>∀ i:Fin d,(k i:ℕ) / 2 ^ (m - m₀)=(k₀ i:ℕ)
 have b4:∀ k:Fin d -> Fin (2 ^ m),
   Pmk m k*Pmk m₀ k₀=if k ∈ S then Pmk m k else 0:=fun k=>by
  have b8:(0:ℝ) < (2:ℝ) ^ m := by positivity
  have h7:0 < L / (2:ℝ) ^ m:=div_pos a2 b8
  have a0:(2:ℝ) ^ (m - m₀)*(L / (2:ℝ) ^ m)=L / (2:ℝ) ^ m₀ := by
   have:(2:ℝ) ^ m=(2:ℝ) ^ m₀*(2:ℝ) ^ (m - m₀) := by rw [<- pow_add,Nat.add_sub_of_le hm]
   rw [this];field_simp
  ext1 η;apply Lp.ext
  filter_upwards [k2 hΦ m k (Pmk m₀ k₀ η),k2 hΦ m₀ k₀ η,k2 hΦ m k η,Lp.coeFn_zero ℂ 2 nM] with p h1 h2 h3 h0
  change (Pmk m k (Pmk m₀ k₀ η)) p=((if k ∈ S then Pmk m k else 0) η) p
  rw [h1,h2]
  by_cases hkS:k ∈ S
  · rw [if_pos hkS,h3];have a6:∀ i:Fin d,(k i:ℕ) / 2 ^ (m - m₀)=(k₀ i:ℕ):=(Finset.mem_filter.mp hkS).2
    have d2:Umk m k ⊆ Umk m₀ k₀ := by
     rintro ω ⟨⟨x,b⟩,⟨_,hbk⟩,rfl⟩
     refine ⟨(x,b),⟨trivial,fun i _=>?_⟩,rfl⟩
     have a1:=hbk i trivial
     have c0:(k₀ i:ℕ)*2 ^ (m - m₀) <= (k i:ℕ) := by rw [<- a6 i];exact Nat.div_mul_le_self _ _
     have c1:(k i:ℕ)+1 <= ((k₀ i:ℕ)+1)*2 ^ (m - m₀) := by
      have a8:(k i:ℕ) < ((k₀ i:ℕ)+1)*2 ^ (m - m₀) := by
       rw [<- a6 i,add_mul,one_mul];have:=Nat.div_add_mod (k i:ℕ) (2 ^ (m - m₀))
       have d7:=Nat.mod_lt (k i:ℕ) (show 0 < 2 ^ (m - m₀) by positivity)
       linarith
      exact Nat.succ_le_of_lt a8
     have d8:((k₀ i:ℝ)*(2:ℝ) ^ (m - m₀)) <= (k i:ℝ) := by exact_mod_cast c0
     have d9:((k i:ℝ)+1) <= ((k₀ i:ℝ)+1)*(2:ℝ) ^ (m - m₀) := by exact_mod_cast c1
     exact ⟨calc
       (k₀ i:ℝ)*(L / (2:ℝ) ^ m₀)
        =((k₀ i:ℝ)*(2:ℝ) ^ (m - m₀))*(L / (2:ℝ) ^ m) := by rw [mul_assoc,a0]
       _ <= (k i:ℝ)*(L / (2:ℝ) ^ m):=mul_le_mul_of_nonneg_right d8 h7.le
       _ <= b.1 i:=a1.1,
      calc
        b.1 i < ((k i:ℝ)+1)*(L / (2:ℝ) ^ m):=a1.2
        _ <= (((k₀ i:ℝ)+1)*(2:ℝ) ^ (m - m₀))*(L / (2:ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right d9 h7.le
        _=((k₀ i:ℝ)+1)*(L / (2:ℝ) ^ m₀) := by rw [mul_assoc,a0]⟩
    by_cases hpk:p.1 ∈ Umk m k
    · simp [Umk,hpk,d2 hpk]
    · simp [Umk,hpk]
  · rw [if_neg hkS]
    have b5:∃ i:Fin d,(k i:ℕ) / 2 ^ (m - m₀) ≠ (k₀ i:ℕ) := by simpa [S] using hkS
    obtain ⟨i,hi⟩:=b5
    have c7:Disjoint (Umk m k) (Umk m₀ k₀) := by
     rw [Set.disjoint_left];rintro ω ⟨⟨x1,b1⟩,⟨_,hb₁⟩,rfl⟩ ⟨⟨x2,b2⟩,⟨_,hb₂⟩,hEq⟩
     have e0:b2.1=b1.1:=congrArg (fun p:X0 × openCube d r=>p.2.1) (hΦ.injective hEq)
     have h1':=hb₁ i trivial;have h2':=hb₂ i trivial;rw [e0] at h2';rcases lt_or_gt_of_ne hi with a8 | hgt
     · have c8:(k i:ℕ)+1 <= (k₀ i:ℕ)*2 ^ (m - m₀) := by
        have:(k i:ℕ) / 2 ^ (m - m₀)+1 <= (k₀ i:ℕ):=Nat.succ_le_of_lt a8
        have d7:=Nat.mod_lt (k i:ℕ) (show 0 < 2 ^ (m - m₀) by positivity)
        have e8:=Nat.div_add_mod (k i:ℕ) (2 ^ (m - m₀));have e3:=Nat.mul_le_mul_right (2 ^ (m - m₀)) this;rw [add_mul,one_mul] at e3;linarith
       have b6:((k i:ℝ)+1) <= (k₀ i:ℝ)*(2:ℝ) ^ (m - m₀) := by exact_mod_cast c8
       have c2:b1.1 i < (k₀ i:ℝ)*(L / (2:ℝ) ^ m₀):=calc
        b1.1 i < ((k i:ℝ)+1)*(L / (2:ℝ) ^ m):=h1'.2
        _ <= ((k₀ i:ℝ)*(2:ℝ) ^ (m - m₀))*(L / (2:ℝ) ^ m):=mul_le_mul_of_nonneg_right b6 h7.le
        _=(k₀ i:ℝ)*(L / (2:ℝ) ^ m₀) := by rw [mul_assoc,a0]
       linarith [h2'.1]
     · have c8:((k₀ i:ℕ)+1)*2 ^ (m - m₀) <= (k i:ℕ) := by
        have:(k₀ i:ℕ)+1 <= (k i:ℕ) / 2 ^ (m - m₀):=Nat.succ_le_of_lt hgt;exact (Nat.mul_le_mul_right _ this).trans (Nat.div_mul_le_self _ _)
       have b6:((k₀ i:ℝ)+1)*(2:ℝ) ^ (m - m₀) <= (k i:ℝ) := by exact_mod_cast c8
       have c2:((k₀ i:ℝ)+1)*(L / (2:ℝ) ^ m₀) <= b1.1 i:=calc
        ((k₀ i:ℝ)+1)*(L / (2:ℝ) ^ m₀)
         =(((k₀ i:ℝ)+1)*(2:ℝ) ^ (m - m₀))*(L / (2:ℝ) ^ m) := by rw [mul_assoc,a0]
        _ <= (k i:ℝ)*(L / (2:ℝ) ^ m):=mul_le_mul_of_nonneg_right b6 h7.le
        _ <= b1.1 i:=h1'.1
       linarith [h2'.2]
    change ((Umk m k).indicator (fun _=>(1:ℂ)) p.1) *
      ((Umk m₀ k₀).indicator (fun _=>(1:ℂ)) p.1*η p)=(0:Lp ℂ 2 nM) p
    rw [h0,Pi.zero_apply]
    by_cases hpk:p.1 ∈ Umk m k
    · have e7:p.1 ∉ Umk m₀ k₀:=Set.disjoint_left.mp c7 hpk;simp [hpk,e7]
    · simp [hpk]
 have c9:S.card=2 ^ ((m - m₀)*d) := by
  have b7:S.card=Fintype.card (Fin d -> Fin (2 ^ (m - m₀))) := by
   rw [<- Fintype.card_coe]
   refine Fintype.card_congr
    { toFun:=fun k=>fun i=>⟨(k.1 i:ℕ) % 2 ^ (m - m₀),Nat.mod_lt _ (by positivity)⟩
      invFun:=fun r'=>⟨fun i=>⟨(k₀ i:ℕ)*2 ^ (m - m₀)+(r' i:ℕ),by
        have h1:(k₀ i:ℕ)+1 <= 2 ^ m₀:=Nat.succ_le_of_lt (k₀ i).isLt;have h2:(r' i:ℕ) < 2 ^ (m - m₀):=(r' i).isLt
        have h3:2 ^ m₀*2 ^ (m - m₀)=2 ^ m := by rw [<- pow_add,Nat.add_sub_of_le hm]
        have h4:((k₀ i:ℕ)+1)*2 ^ (m - m₀) <= 2 ^ m:=h3 ▸ Nat.mul_le_mul_right _ h1
        rw [add_mul,one_mul] at h4;linarith⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i=>by
          have e4:0 < 2 ^ (m - m₀) := by positivity
          dsimp only;rw [mul_comm,Nat.mul_add_div e4,Nat.div_eq_of_lt (r' i).isLt,add_zero]⟩⟩
      left_inv:=fun k=>by
        ext i;have a6:=(Finset.mem_filter.mp k.2).2 i;dsimp only;rw [<- a6,mul_comm,Nat.div_add_mod]
      right_inv:=fun r'=>by
        ext i
        dsimp only;rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (r' i).isLt] }
  rw [b7,Fintype.card_pi];simp only [Fintype.card_fin,Finset.prod_const,Finset.card_univ,<- pow_mul]
 have a5:∀ j k:Fin d -> Fin (2 ^ m),
   h9 j k (Pmk m₀ k₀ (V ξ))=if k ∈ S then Pmk m j (V ξ) else 0:=fun j k=>by
  have h1:h9 j k*Pmk m₀ k₀=if k ∈ S then h9 j k else 0 := by dsimp only [h9];rw [mul_assoc,b4 k];split_ifs <;> simp
  change (h9 j k*Pmk m₀ k₀) (V ξ)=_;rw [h1];split_ifs
  · exact b9 j k
  · simp
 change ((((2:ℝ) ^ (m*d):ℝ)⁻¹:ℂ) • ∑ j:Fin d -> Fin (2 ^ m),∑ k:Fin d -> Fin (2 ^ m),h9 j k)
   (Pmk m₀ k₀ (V ξ))=_
 rw [ContinuousLinearMap.smul_apply];simp_rw [ContinuousLinearMap.sum_apply,a5,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,<- Finset.smul_sum,a4,<- Nat.cast_smul_eq_nsmul ℂ,c9,smul_smul];congr 1
 have a0:(2:ℂ) ^ (m*d)=(2:ℂ) ^ (m₀*d)*(2:ℂ) ^ ((m - m₀)*d) := by rw [<- pow_add,<- add_mul,Nat.add_sub_of_le hm]
 have e5:(2:ℂ) ^ ((m - m₀)*d) ≠ 0:=pow_ne_zero _ two_ne_zero;push_cast;rw [a0,mul_inv,mul_assoc,inv_mul_cancel₀ e5,mul_one]
private lemma q95 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (m:ℕ) (η:Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ)))) :
  let z0:Fin d -> Fin (2 ^ 0):=fun _=>0
  q11 d μ X0 r hΦ m ((1 - k4 d μ X0 r hΦ 0 z0) η)=0 := by
 classical
 intro z0
 have a2:0 < r / 3 := by positivity
 let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)});let Pmk:=k4 d μ X0 r hΦ;let Umk:=w4 d X0 r
 have h8:Umk 0 z0=U0 := by ext ω;simp [Umk,w4,U0,q59]
 have a0:∀ k:Fin d -> Fin (2 ^ m),Pmk m k*(1 - Pmk 0 z0)=0:=fun k=>by
  rw [mul_sub,mul_one]
  have a1:Pmk m k*Pmk 0 z0=Pmk m k := by
   ext1 u;apply Lp.ext
   filter_upwards [k2 hΦ m k (Pmk 0 z0 u),k2 hΦ 0 z0 u,k2 hΦ m k u] with p h1 h2 h3
   change (Pmk m k (Pmk 0 z0 u)) p=(Pmk m k u) p;rw [h1,h2,h3]
   by_cases hpk:p.1 ∈ Umk m k
   · have a3:p.1 ∈ Umk 0 z0 := by
      rw [h8];rcases hpk with ⟨⟨x,b⟩,⟨_,hbk⟩,hEq⟩;exact ⟨(x,b),⟨trivial,j4 a2 m k hbk⟩,hEq⟩
     simp [Umk,hpk,a3]
   · simp [Umk,hpk]
  rw [a1,sub_self]
 let h6 (k:Fin d -> Fin (2 ^ m)):Fin d -> ℝ:=fun i=>(k i:ℝ)*((r / 3) / (2:ℝ) ^ m)
 let h7 (j k:Fin d -> Fin (2 ^ m)):=Pmk m j*actionShiftOp d μ (h6 k - h6 j)*Pmk m k
 have h9:∀ j k:Fin d -> Fin (2 ^ m),h7 j k ((1 - Pmk 0 z0) η)=0:=fun j k=>by
  have h0:Pmk m k ((1 - Pmk 0 z0) η)=0:=congrArg (fun A:_ →L[ℂ] _=>A η) (a0 k)
  dsimp only [h7];rw [mul_apply,h0,map_zero]
 change ((((2:ℝ) ^ (m*d):ℝ)⁻¹:ℂ) • ∑ j:Fin d -> Fin (2 ^ m),∑ k:Fin d -> Fin (2 ^ m),h7 j k)
   ((1 - Pmk 0 z0) η)=0
 rw [ContinuousLinearMap.smul_apply];simp_rw [ContinuousLinearMap.sum_apply,h9,Finset.sum_const_zero,smul_zero]
private lemma q49 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):cornerProj d μ X0 r hr hΦ hU ∈ transformationGroupVN d μ := by
 classical
 let L:ℝ:=r / 3;let B0:=q3 d L;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0});let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let m0:=transverseMeasure (d:=d) μ X0 r;let nB:=m0.prod (volume:Measure (Fin d -> ℝ));let V:=z9 d μ X0 r hr hΦ hU;let q:=cornerProj d μ X0 r hr hΦ hU;let Pmk:=k4 d μ X0 r hΦ;let Umk:=w4 d X0 r;let qm:=q11 d μ X0 r hΦ
 have a9:∀ m,qm m ∈ transformationGroupVN d μ:=fun m=>(q48 hr hΦ m).1
 have h9:∀ m v,‖qm m v‖ <= ‖v‖:=fun m=>(q48 hr hΦ m).2
 have a0:∀ v,‖q v‖ <= ‖v‖:=fun v=>by
  by_cases h0:‖q v‖=0
  · rw [h0];exact norm_nonneg v
  · have b7:0 < ‖q v‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have b8:‖q v‖ ^ 2 <= ‖v‖*‖q v‖ := by
     have h1:⟪q v,q v⟫_ℂ=⟪v,q v⟫_ℂ := by
      have b6:star q*q=q := by rw [(k1 hr hΦ hU).isSelfAdjoint.star_eq,(k1 hr hΦ hU).isIdempotentElem]
      calc
        ⟪q v,q v⟫_ℂ=⟪v,(star q*q) v⟫_ℂ := by
          change _=⟪v,star q (q v)⟫_ℂ;rw [sEA q,aIR]
        _=⟪v,q v⟫_ℂ := by rw [b6]
     have h2:‖q v‖ ^ 2=‖⟪v,q v⟫_ℂ‖ := by
      rw [<- h1,inner_self_eq_norm_sq_to_K];simp [norm_real,Real.norm_of_nonneg (norm_nonneg _)]
     rw [h2];exact norm_inner_le_norm v (q v)
    nlinarith
 have a1:∀ (m₀:ℕ) (k₀:Fin d -> Fin (2 ^ m₀)) (ξ:Lp ℂ 2 nB) (m:ℕ),m₀ <= m →
   qm m (Pmk m₀ k₀ (V ξ))=(((2:ℝ) ^ (m₀*d):ℝ)⁻¹:ℂ) • V ξ :=
  fun m₀ k₀ ξ m hm=>q91 hr hΦ hU m₀ k₀ ξ m hm
 have a3:∀ (m₀:ℕ) (k₀:Fin d -> Fin (2 ^ m₀)) (ξ:Lp ℂ 2 nB),
   q (Pmk m₀ k₀ (V ξ))=(((2:ℝ) ^ (m₀*d):ℝ)⁻¹:ℂ) • V ξ:=fun m₀ k₀ ξ=>by
  dsimp only [Pmk,k4,w4,q,V];exact q97 hr hΦ hU m₀ k₀ ξ
 let z0:Fin d -> Fin (2 ^ 0):=fun _=>0
 let h6:Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM:=1 - Pmk 0 z0
 have a4:Umk 0 z0=U0 := by ext ω;simp [Umk,w4,U0,q59,B0,L]
 have a5:∀ (m:ℕ) (η:Lp ℂ 2 nM),qm m (h6 η)=0 :=
  fun m η=>q95 hr hΦ m η
 have a6:∀ η:Lp ℂ 2 nM,q (h6 η)=0 := by
  intro η
  have b3:adjoint V.toContinuousLinearMap (h6 η)=0 := by
   apply ext_inner_left ℂ
   intro ξ;rw [aIR,inner_zero_right];change ⟪V ξ,h6 η⟫_ℂ=0;rw [L2.inner_def]
   have h0:∀ᵐ p ∂nM,⟪(V ξ) p,(h6 η) p⟫_ℂ=0 := by
    filter_upwards [q14 hr hΦ hU ξ,Lp.coeFn_sub η (Pmk 0 z0 η),k2 hΦ 0 z0 η] with p hV hsub hP0
    have b5:(h6 η) p=η p - (Umk 0 z0).indicator (fun _=>(1:ℂ)) p.1*η p := by
     change (η - Pmk 0 z0 η) p=_;rw [hsub,Pi.sub_apply,hP0]
    rw [b5]
    by_cases hpU:p.1 ∈ U0
    · have b0:p.1 ∈ Umk 0 z0:=a4.symm ▸ hpU;simp [b0]
    · rw [hV (by simpa [U0,B0,L] using hpU),inner_zero_left]
   rw [integral_congr_ae h0,integral_zero]
  change V.toContinuousLinearMap (adjoint V.toContinuousLinearMap (h6 η))=0;rw [b3,map_zero]
 let 𝒮:Set (Lp ℂ 2 nM) :=
  {v | ∃ (m₀:ℕ) (k₀:Fin d -> Fin (2 ^ m₀)) (ξ:Lp ℂ 2 nB),v=Pmk m₀ k₀ (V ξ)} ∪
  {v | ∃ η:Lp ℂ 2 nM,v=h6 η}
 have a7:(Submodule.span ℂ 𝒮).topologicalClosure=⊤ := by
  rw [<- orthogonal_eq_bot_iff,v6,eq_bot_iff];intro η hη;rw [mem_orthogonal] at hη
  have hη_U₀:∀ᵐ p ∂nM,p.1 ∈ U0 -> η p=0 := by
   refine q24 hr hΦ hU η fun m k ξ=>?_
   exact hη _ (subset_span (Or.inl ⟨m,k,ξ,rfl⟩))
  have hη_compl:h6 η=0 := by
   have h0:⟪h6 η,η⟫_ℂ=0:=hη _ (subset_span (Or.inr ⟨η,rfl⟩))
   have h7:IsStarProjection (Pmk 0 z0) :=
    w0 nM (q20 hΦ 0 z0)
   have h8:IsStarProjection h6 := by
    refine ⟨?_,?_⟩
    · change (1 - Pmk 0 z0)*(1 - Pmk 0 z0)=1 - Pmk 0 z0;rw [mul_sub,sub_mul,sub_mul,one_mul,mul_one,show Pmk 0 z0*Pmk 0 z0=Pmk 0 z0 from h7.isIdempotentElem];abel
    · dsimp only [h6];change star _=_;rw [star_sub,star_one,h7.isSelfAdjoint.star_eq]
   have b4:⟪h6 η,h6 η⟫_ℂ=0 := by
    calc
      ⟪h6 η,h6 η⟫_ℂ=⟪(star h6*h6) η,η⟫_ℂ := by
        change _=⟪star h6 (h6 η),η⟫_ℂ;rw [sEA h6,aIL]
      _=⟪h6 η,η⟫_ℂ := by rw [h8.isSelfAdjoint.star_eq,h8.isIdempotentElem]
      _=0:=h0
   exact inner_self_eq_zero.mp b4
  rw [Submodule.mem_bot]
  apply Lp.ext
  filter_upwards [hη_U₀,Lp.ext_iff.mp hη_compl,Lp.coeFn_zero ℂ 2 nM,Lp.coeFn_sub η (Pmk 0 z0 η),k2 hΦ 0 z0 η] with
   p hU0 hPc h0 hsub hP0
  rw [h0]
  by_cases hpU:p.1 ∈ U0
  · rw [hU0 hpU];rfl
  · have b0:p.1 ∉ Umk 0 z0 := by rwa [a4]
    have h1:(h6 η) p=η p := by
     change (η - Pmk 0 z0 η) p=η p;rw [hsub,Pi.sub_apply,hP0,iNM b0,zero_mul,sub_zero]
    rw [<- h1,hPc,h0]
 have a2:∀ w ∈ Submodule.span ℂ 𝒮,Tendsto (fun m=>qm m w) atTop (𝓝 (q w)) := by
  intro w hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro v (⟨m₀,k₀,ξ,rfl⟩ | ⟨η,rfl⟩)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      rw [a3 m₀ k₀ ξ,a1 m₀ k₀ ξ m hm]
    · simp_rw [a5,a6];exact tendsto_const_nhds
  · simp_rw [map_zero];exact tendsto_const_nhds
  · intro x y _ _ hx hy;simp_rw [map_add];exact hx.add hy
  · intro a x _ hx;simp_rw [map_smul];exact hx.const_smul a
 refine q52 a9 fun v=>?_
 rw [Metric.tendsto_atTop];intro ε hε
 have a8:v ∈ closure (Submodule.span ℂ 𝒮:Set (Lp ℂ 2 nM)) :=
  show v ∈ (Submodule.span ℂ 𝒮).topologicalClosure from a7 ▸ Submodule.mem_top
 rw [Metric.mem_closure_iff] at a8
 obtain ⟨w,hw,hvw⟩:=a8 (ε / 3) (by positivity)
 obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp (a2 w hw) (ε / 3) (by positivity)
 refine ⟨N,fun m hm=>?_⟩
 rw [dist_eq_norm]
 calc
   ‖qm m v - q v‖=‖qm m (v - w)+(qm m w - q w)+q (w - v)‖ := by congr 1;simp [map_sub]
   _ <= ‖qm m (v - w)‖+‖qm m w - q w‖+‖q (w - v)‖ :=
     (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
   _ <= ‖v - w‖+‖qm m w - q w‖+‖w - v‖ :=
     add_le_add (add_le_add (h9 m _) le_rfl) (a0 _)
   _ < ε / 3+ε / 3+ε / 3 := by
     have h1:‖v - w‖ < ε / 3 := by simpa [dist_eq_norm] using hvw
     have h2:‖qm m w - q w‖ < ε / 3 := by simpa [dist_eq_norm] using hN m hm
     have h3:‖w - v‖ < ε / 3 := by rwa [norm_sub_rev]
     linarith
   _=ε := by ring
lemma cornerProj_isFullProjection [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):IsFullProjection (transformationGroupVN d μ) (cornerProj d μ X0 r hr hΦ hU) := by
 classical
 let L:ℝ:=r / 3
 have a5:0 < L := by positivity
 have a6:L <= r := by dsimp only [L];linarith
 let B0:=q3 d L;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0});let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let M:=transformationGroupVN d μ;let V:=z9 d μ X0 r hr hΦ hU;let q:=cornerProj d μ X0 r hr hΦ hU
 refine ⟨q49 hr hΦ hU,k1 hr hΦ hU,?_⟩
 rw [<- orthogonal_eq_bot_iff,v6,eq_bot_iff];intro η hη;rw [mem_orthogonal] at hη
 have h6:∀ t:Fin d -> ℚ,
   ∀ᵐ p ∂nM,((fun i=>(t i:ℝ)) +ᵥ p.1) ∈ U0 -> η p=0 := by
  intro t
  let tR:Fin d -> ℝ:=fun i=>(t i:ℝ)
  have a1:∀ (m:ℕ) (k:Fin d -> Fin (2 ^ m))
    (ξ:Lp ℂ 2 ((transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ)))),
    let Umk:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ z5 d L m k})
    have h7:MSt Umk :=
     hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod ((j6 d L m k).preimage mSC))
    ⟪mulLeftOp nM (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator h7) 1
     (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h]) (V ξ),
     actionShiftOp d μ (-tR) η⟫_ℂ=0 := by
   intro m k ξ Umk h7
   let Pmk:=mulLeftOp nM (Umk.indicator (fun _=>(1:ℂ))) (measurable_const.indicator h7) 1
    (fun ω=>by by_cases h:ω ∈ Umk <;> simp [h])
   have a7:actionShiftOp d μ tR*Pmk ∈ M :=
    M.mul_mem (z1 (Or.inr ⟨tR,rfl⟩))
     (z1 (Or.inl ⟨_,measurable_const.indicator h7,1,_,rfl⟩))
   have h0:⟪(actionShiftOp d μ tR*Pmk) (q (V ξ)),η⟫_ℂ=0 :=
    hη _ (subset_span ⟨actionShiftOp d μ tR*Pmk,a7,V ξ,rfl⟩)
   rw [q56 hr hΦ hU ξ] at h0
   calc
     ⟪Pmk (V ξ),actionShiftOp d μ (-tR) η⟫_ℂ
        =⟪Pmk (V ξ),star (actionShiftOp d μ tR) η⟫_ℂ := by rw [q64]
     _=⟪actionShiftOp d μ tR (Pmk (V ξ)),η⟫_ℂ := by rw [sEA,aIR]
     _=0:=h0
  have h9:=q24 hr hΦ hU (actionShiftOp d μ (-tR) η) a1
  have a2:=(w9 (μ:=μ) tR).quasiMeasurePreserving.ae_eq_comp
   (show (fun p:Ω × (Fin d -> ℝ)=>if p.1 ∈ U0 then (actionShiftOp d μ (-tR) η) p else 0) =ᵐ[nM] 0 by
    filter_upwards [h9] with p hp
    by_cases h:p.1 ∈ U0
    · rw [if_pos h];exact hp (by simpa [U0,B0,L] using h)
    · rw [if_neg h];rfl)
  have a3:=(w9 (μ:=μ) tR).quasiMeasurePreserving.ae_eq_comp
   (k9 (μ:=μ) (-tR) η)
  filter_upwards [a2,a3] with p hp1 hp2 hpU
  dsimp only [Function.comp_apply] at hp1 hp2;rw [if_pos hpU,hp2,neg_vadd_vadd,sub_neg_eq_add,sub_add_cancel] at hp1;exact hp1
 have a0:∀ᵐ p ∂nM,∃ t:Fin d -> ℚ,((fun i=>(t i:ℝ)) +ᵥ p.1) ∈ U0 := by
  have a4:μ ((⋃ t:Fin d -> ℚ,(fun ω:Ω=>(fun i=>(t i:ℝ)) +ᵥ ω) ⁻¹' U0)ᶜ)=0 :=
   q41 hr hΦ hU a5 a6
  have h8:nM (((⋃ t:Fin d -> ℚ,(fun ω:Ω=>(fun i=>(t i:ℝ)) +ᵥ ω) ⁻¹' U0)ᶜ) ×ˢ Set.univ)=0 := by rw [prod_prod,a4,zero_mul]
  rw [ae_iff]
  refine measure_mono_null (fun p (hp:¬ ∃ t:Fin d -> ℚ,((fun i=>(t i:ℝ)) +ᵥ p.1) ∈ U0) =>
   (⟨by simpa only [Set.mem_compl_iff,mem_iUnion,mPI] using hp,trivial⟩ :
    p ∈ ((⋃ t:Fin d -> ℚ,(fun ω:Ω=>(fun i=>(t i:ℝ)) +ᵥ ω) ⁻¹' U0)ᶜ) ×ˢ Set.univ)) h8
 rw [Submodule.mem_bot]
 apply Lp.ext
 filter_upwards [ae_all_iff.mpr h6,a0,Lp.coeFn_zero ℂ 2 nM] with p hall ⟨t,ht⟩ h0
 rw [hall t ht,h0];rfl
private noncomputable def q15 (d:ℕ) {Ω:Type} [MeasurableSpace Ω]
  [MeasurableSpace.CountablySeparated Ω]
  (μ:Measure Ω) [IsFiniteMeasure μ]
  [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
  [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (X0:Set Ω) (r:ℝ) (hr:0 < r)
  (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) :
  Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) →L[ℂ]
   Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) :=
 q12 d μ X0 r hr hΦ hU*cornerProj d μ X0 r hr hΦ hU*q12 d μ X0 r hr hΦ hU
private lemma q37 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):IsFullProjection (transformationGroupVN d μ).commutant (q15 d μ X0 r hr hΦ hU) := by
 let F:=q12 d μ X0 r hr hΦ hU;let q:=cornerProj d μ X0 r hr hΦ hU;let q':=q15 d μ X0 r hr hΦ hU;have h8:F*F=1:=q27 hr hΦ hU;have h9:star F=F:=q93 hr hΦ hU;have h6:=cornerProj_isFullProjection hr hΦ hU;have a2:q' ∈ (transformationGroupVN d μ).commutant:=q19 hr hΦ hU h6.1
 have h7:IsStarProjection q' := by
  refine ⟨?_,?_⟩
  · dsimp only [q',q15]
    calc
      (F*q*F)*(F*q*F)=F*q*(F*F)*q*F := by noncomm_ring
      _=F*(q*q)*F := by rw [h8];noncomm_ring
      _=F*q*F := by rw [show q*q=q from h6.2.1.isIdempotentElem]
  · dsimp only [q',q15];change star (F*q*F)=F*q*F;rw [star_mul,star_mul,h9,h6.2.1.isSelfAdjoint.star_eq,mul_assoc]
 refine ⟨a2,h7,?_⟩
 rw [<- orthogonal_eq_bot_iff,v6,eq_bot_iff];intro η hη;rw [mem_orthogonal] at hη
 have hFη0:F η=0 := by
  have a0:F η ∈ (Submodule.span ℂ {v | ∃ a ∈ transformationGroupVN d μ,∃ ξ,v=a (q ξ)})ᗮ := by
   rw [mem_orthogonal];intro v hv
   refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy=>by rw [inner_add_left,hx,hy,add_zero])
    (fun c x _ hx=>by rw [inner_smul_left,hx,mul_zero]) hv
   rintro _ ⟨a,haM,ξ,rfl⟩
   have a4:F*a*F ∈ (transformationGroupVN d μ).commutant :=
    q19 hr hΦ hU haM
   have h0:=hη _ (subset_span ⟨F*a*F,a4,F ξ,rfl⟩)
   have a1:(F*a*F) (q' (F ξ))=F (a (q ξ)) := by
    change ((F*a*F)*(F*q*F)*F) ξ=(F*a*q) ξ
    have:(F*a*F)*(F*q*F)*F=F*a*q := by
     calc
       (F*a*F)*(F*q*F)*F=F*a*(F*F)*q*(F*F) := by noncomm_ring
       _=F*a*q := by rw [h8];noncomm_ring
    rw [this]
   rw [a1] at h0
   calc
     ⟪a (q ξ),F η⟫_ℂ=⟪a (q ξ),star F η⟫_ℂ := by rw [h9]
     _=⟪F (a (q ξ)),η⟫_ℂ := by rw [sEA,aIR]
     _=0:=h0
  have a3:(Submodule.span ℂ {v | ∃ a ∈ transformationGroupVN d μ,∃ ξ,v=a (q ξ)})ᗮ=⊥ := by rw [<- v6,h6.2.2,Submodule.top_orthogonal_eq_bot]
  rw [a3] at a0;exact (Submodule.mem_bot ℂ).mp a0
 rw [Submodule.mem_bot]
 have h1:F (F η)=η:=congrArg (fun A:_ →L[ℂ] _=>A η) h8
 rw [<- h1,hFη0,map_zero]
end TransformationCorner
section CornerIsomorphism
private lemma q96 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v:H →L[ℂ] H} (hv:IsStarProjection (star v*v)):v*(star v*v)=v := by
 have h0:star (v - v*(star v*v))*(v - v*(star v*v))=0 := by
  have h7:star (star v*v)=star v*v:=hv.isSelfAdjoint.star_eq;have h6:(star v*v)*(star v*v)=star v*v:=hv.isIdempotentElem
  calc
    star (v - v*(star v*v))*(v - v*(star v*v))
       =(star v - (star v*v)*star v)*(v - v*(star v*v)) := by rw [star_sub,star_mul,h7]
    _=(star v*v) - (star v*v)*(star v*v) -
          (star v*v)*(star v*v)+(star v*v)*((star v*v)*(star v*v)) := by
          noncomm_ring
    _=0 := by rw [h6,h6];abel
 exact sub_eq_zero.mp ((v4 _).mp h0) |>.symm
private lemma z21 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {p:H →L[ℂ] H} (hp:IsStarProjection p) (v:H):‖p v‖ <= ‖v‖ := by
 by_cases h0:‖p v‖=0
 · rw [h0];exact norm_nonneg v
 · have h7:0 < ‖p v‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
   have h8:‖p v‖ ^ 2 <= ‖v‖*‖p v‖ := by
    have h1:⟪p v,p v⟫_ℂ=⟪v,p v⟫_ℂ := by
     have h6:star p*p=p := by rw [hp.isSelfAdjoint.star_eq,hp.isIdempotentElem]
     calc
       ⟪p v,p v⟫_ℂ=⟪v,(star p*p) v⟫_ℂ := by
         change _=⟪v,star p (p v)⟫_ℂ;rw [sEA p,aIR]
       _=⟪v,p v⟫_ℂ := by rw [h6]
    have h2:‖p v‖ ^ 2=‖⟪v,p v⟫_ℂ‖ := by
     rw [<- h1,inner_self_eq_norm_sq_to_K];simp [norm_real]
    rw [h2];exact norm_inner_le_norm v (p v)
   nlinarith
private lemma q70 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {N:VNA H} {p:H →L[ℂ] H} (hp:IsFullProjection N p):∃ S:Set (H →L[ℂ] H),(∀ u ∈ S,u ∈ N /\ u*p=u /\ IsStarProjection (star u*u) /\ IsStarProjection (u*star u)) ∧ (∀ u ∈ S,∀ v ∈ S,u ≠ v -> star u*v=0) ∧ (∀ ξ:H,HasSum (fun u:S=>u.1 (star u.1 ξ)) ξ) ∧ (∀ ξ:H,HasSum (fun u:S=>‖star u.1 ξ‖ ^ 2) (‖ξ‖ ^ 2)) := by
  classical
  let ℱ:Set (Set (H →L[ℂ] H)) :=
    {S | (∀ u ∈ S,u ∈ N /\ u*p=u /\ IsStarProjection (star u*u) /\ IsStarProjection (u*star u) /\ u ≠ 0) ∧
         (∀ u ∈ S,∀ v ∈ S,u ≠ v -> star u*v=0)}
  have b5:∀ c ⊆ ℱ,IsChain (· ⊆ ·) c -> ∃ ub ∈ ℱ,∀ s ∈ c,s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun s hs=>Set.subset_sUnion_of_mem hs⟩
    · rintro u ⟨s,hsc,hus⟩;exact (hc hsc).1 u hus
    · rintro u ⟨s₁,hs₁,hu⟩ v ⟨s₂,hs₂,hv⟩ hne;rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2 u (h12 hu) v hv hne
      · exact (hc hs₁).2 u hu v (h21 hv) hne
  obtain ⟨S,hS_mem,hS_max⟩:=zorn_subset ℱ b5;let K:Submodule ℂ H:=(⨆ u:S,LinearMap.range u.1.toLinearMap).topologicalClosure;let P:H →L[ℂ] H:=K.starProjection;have h6:IsStarProjection P:=isStarProjection_starProjection
  have b6:P ∈ N := by
    refine q21 K fun Z hZ v hv=>?_
    have a0:((⨆ u:S,LinearMap.range u.1.toLinearMap:Submodule ℂ H):Set H) ⊆ Z ⁻¹' (K:Set H) := by
      intro w hw;change Z w ∈ K
      have b7:(⨆ u:S,LinearMap.range u.1.toLinearMap) <= K.comap Z.toLinearMap := by
        refine iSup_le fun u=>?_
        rintro _ ⟨ξ,rfl⟩;change Z (u.1 ξ) ∈ K;have c5:u.1*Z=Z*u.1:=mem_commutant_iff.mp hZ u.1 (hS_mem.1 u.1 u.2).1
        have d3:Z (u.1 ξ)=u.1 (Z ξ):=congrArg (fun A:H →L[ℂ] H=>A ξ) c5.symm
        rw [d3];exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem u ⟨Z ξ,rfl⟩)
      exact b7 hw
    exact closure_minimal a0 ((Submodule.isClosed_topologicalClosure _).preimage Z.continuous) hv
  have b8:K=⊤ := by
    by_contra hK_ne
    have b9:1 - P ≠ 0 := by
      intro h0;have d4:P=1:=(sub_eq_zero.mp h0).symm
      apply hK_ne;rw [eq_top_iff];intro u _
      have:P u=u := by rw [d4];rfl
      rw [<- this];exact K.starProjection_apply_mem u
    have d5:∃ a ∈ N,(1 - P)*a*p ≠ 0 := by
      by_contra! hall
      have a0:(Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ N /\ ∃ ξ:H,v=a (p ξ)}:Set H) ⊆
          (LinearMap.ker (1 - P).toLinearMap:Set H) := by
        intro w hw
        refine span_le.mpr ?_ hw
        rintro _ ⟨a,haN,ξ,rfl⟩;change (1 - P) (a (p ξ))=0
        exact congrArg (fun A:H →L[ℂ] H=>A ξ) (hall a haN)
      have d6:=closure_minimal a0 (1 - P).isClosed_ker
      apply b9;ext u
      exact d6 (show u ∈ (Submodule.span ℂ {v:H | ∃ a:H →L[ℂ] H,a ∈ N /\ ∃ ξ:H,v=a (p ξ)}).topologicalClosure from
        hp.2.2 ▸ Submodule.mem_top)
    obtain ⟨a,haN,hx_ne⟩:=d5;let x:H →L[ℂ] H:=(1 - P)*a*p;have d7:x ∈ N:=N.mul_mem (N.mul_mem (N.sub_mem N.one_mem b6) haN) hp.1;obtain ⟨v,hvN,hv_src,hv_ran⟩:=q42 d7
    have a8:v ≠ 0 := by
      intro h0
      have d8:x=0 := by
        have c0:k7 x=0 := by rw [<- hv_ran,h0,zero_mul]
        rw [<- q62 x,c0,zero_mul]
      exact hx_ne d8
    have d9:x*p=x := by
      change (1 - P)*a*p*p=(1 - P)*a*p;rw [mul_assoc,show p*p=p from hp.2.1.isIdempotentElem]
    have c8:(1 - P)*x=x := by
      have h8:IsStarProjection (1 - P) := by
        refine ⟨?_,?_⟩
        · change (1 - P)*(1 - P)=1 - P;rw [mul_sub,sub_mul,sub_mul,one_mul,mul_one,show P*P=P from h6.isIdempotentElem];abel
        · change star (1 - P)=1 - P;rw [star_sub,star_one,h6.isSelfAdjoint.star_eq]
      change (1 - P)*((1 - P)*a*p)=(1 - P)*a*p;rw [<- mul_assoc,<- mul_assoc,show (1 - P)*(1 - P)=1 - P from h8.isIdempotentElem]
    have e0:v*p=v := by
      have e3:w1 x*p=w1 x:=(q34 hp.2.1 d9).1
      have h0:star (v*(1 - p))*(v*(1 - p))=0 := by
        calc
          star (v*(1 - p))*(v*(1 - p))
             =(1 - p)*(star v*v)*(1 - p) := by simp [star_mul,hp.2.1.isSelfAdjoint.star_eq,mul_assoc]
          _=(1 - p)*w1 x*(1 - p) := by rw [hv_src]
          _=(1 - p)*(w1 x*(1 - p)) := by noncomm_ring
          _=0 := by rw [mul_sub,mul_one,e3,sub_self,mul_zero]
      have h1:=(v4 _).mp h0;rw [mul_sub,mul_one,sub_eq_zero] at h1;exact h1.symm
    have c1:P*v=0 := by
      have h8:IsStarProjection (1 - P) := by
        refine ⟨?_,?_⟩
        · change (1 - P)*(1 - P)=1 - P;rw [mul_sub,sub_mul,sub_mul,one_mul,mul_one,show P*P=P from h6.isIdempotentElem];abel
        · change star (1 - P)=1 - P;rw [star_sub,star_one,h6.isSelfAdjoint.star_eq]
      have c0:(1 - P)*k7 x=k7 x:=(q17 h8 c8).1
      have c9:P*k7 x=0 := by
        calc
          P*k7 x=P*((1 - P)*k7 x) := by rw [c0]
          _=(P*(1 - P))*k7 x := by noncomm_ring
          _=0 := by rw [mul_sub,mul_one,show P*P=P from h6.isIdempotentElem,sub_self,zero_mul]
      have h0:star (star (P*v))*star (P*v)=0 := by
        simp only [star_star,star_mul,h6.isSelfAdjoint.star_eq]
        calc
          P*v*(star v*P)=(P*(v*star v))*P := by noncomm_ring
          _=(P*k7 x)*P := by rw [hv_ran]
          _=0 := by rw [c9,zero_mul]
      have h1:=(v4 _).mp h0;simpa using congrArg star h1
    have a3:∀ u ∈ S,star u*v=0 /\ star v*u=0:=fun u hu=>by
      have c2:P*u=u := by
        ext ξ;change K.starProjection (u ξ)=u ξ
        exact Submodule.starProjection_eq_self_iff.mpr
          (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem ⟨u,hu⟩ ⟨ξ,rfl⟩))
      have h1:star u*v=0 := by
        calc
          star u*v=star (P*u)*v := by rw [c2]
          _=star u*(P*v) := by rw [star_mul,h6.isSelfAdjoint.star_eq,mul_assoc]
          _=0 := by rw [c1,mul_zero]
      have h2:star v*u=0 := by
        have:=congrArg star h1;simpa [star_mul] using this
      exact ⟨h1,h2⟩
    have a5:v ∉ S:=fun hvS=>by
      have c2:P*v=v := by
        ext ξ;change K.starProjection (v ξ)=v ξ
        exact Submodule.starProjection_eq_self_iff.mpr
          (Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem ⟨v,hvS⟩ ⟨ξ,rfl⟩))
      exact a8 (c2.symm.trans c1)
    have a7:insert v S ∈ ℱ := by
      refine ⟨?_,?_⟩
      · rintro u (rfl | hu)
        · exact ⟨hvN,e0,hv_src ▸ q25 x,hv_ran ▸ v9 x,a8⟩
        · exact hS_mem.1 u hu
      · rintro u₁ (rfl | hu₁) u₂ (rfl | hu₂) hne
        · exact absurd rfl hne
        · exact (a3 u₂ hu₂).2
        · exact (a3 u₁ hu₁).1
        · exact hS_mem.2 u₁ hu₁ u₂ hu₂ hne
    have a0:insert v S ⊆ S:=hS_max a7 (Set.subset_insert v S);exact a5 (a0 (Set.mem_insert v S))
  have h9:∀ ξ:H,HasSum (fun u:S=>u.1 (star u.1 ξ)) ξ ∧
      HasSum (fun u:S=>‖star u.1 ξ‖ ^ 2) (‖ξ‖ ^ 2):=fun ξ=>by
    have h7:∀ (F:Finset S),
        IsStarProjection (∑ u ∈ F,u.1*star u.1) ∧
        ‖(∑ u ∈ F,u.1*star u.1) ξ‖ ^ 2=∑ u ∈ F,‖star u.1 ξ‖ ^ 2:=fun F=>by
      have d0:∀ u v:S,(u.1*star u.1)*(v.1*star v.1)=if u=v then u.1*star u.1 else 0:=fun u v=>by
        by_cases huv:u=v
        · subst huv;rw [if_pos rfl];exact (hS_mem.1 u.1 u.2).2.2.2.1.isIdempotentElem
        · rw [if_neg huv]
          have h0:star u.1*v.1=0:=hS_mem.2 u.1 u.2 v.1 v.2 (fun h=>huv (Subtype.ext h))
          calc
            (u.1*star u.1)*(v.1*star v.1)=u.1*(star u.1*v.1)*star v.1 := by noncomm_ring
            _=0 := by rw [h0,mul_zero,zero_mul]
      have a6:IsStarProjection (∑ u ∈ F,u.1*star u.1) := by
        refine ⟨?_,?_⟩
        · change (∑ u ∈ F,u.1*star u.1)*(∑ v ∈ F,v.1*star v.1)=∑ u ∈ F,u.1*star u.1;rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u hu=>?_
          rw [Finset.mul_sum];simp only [d0 u,Finset.sum_ite_eq,hu,↓reduceIte]
        · change star (∑ u ∈ F,u.1*star u.1)=∑ u ∈ F,u.1*star u.1;rw [star_sum]
          exact Finset.sum_congr rfl fun u _=>(hS_mem.1 u.1 u.2).2.2.2.1.isSelfAdjoint.star_eq
      have c6:‖(∑ u ∈ F,u.1*star u.1) ξ‖ ^ 2=∑ u ∈ F,‖star u.1 ξ‖ ^ 2 := by
        have h1:⟪(∑ u ∈ F,u.1*star u.1) ξ,(∑ u ∈ F,u.1*star u.1) ξ⟫_ℂ =
            ⟪ξ,(∑ u ∈ F,u.1*star u.1) ξ⟫_ℂ := by
          have e4:star (∑ u ∈ F,u.1*star u.1)*(∑ u ∈ F,u.1*star u.1)=∑ u ∈ F,u.1*star u.1 := by rw [a6.isSelfAdjoint.star_eq,a6.isIdempotentElem]
          calc
            ⟪(∑ u ∈ F,u.1*star u.1) ξ,(∑ u ∈ F,u.1*star u.1) ξ⟫_ℂ
               =⟪ξ,(star (∑ u ∈ F,u.1*star u.1)*(∑ u ∈ F,u.1*star u.1)) ξ⟫_ℂ := by
                  change _=⟪ξ,star (∑ u ∈ F,u.1*star u.1) ((∑ u ∈ F,u.1*star u.1) ξ)⟫_ℂ;rw [sEA,aIR]
            _=⟪ξ,(∑ u ∈ F,u.1*star u.1) ξ⟫_ℂ := by rw [e4]
        have h2:⟪ξ,(∑ u ∈ F,u.1*star u.1) ξ⟫_ℂ=∑ u ∈ F,((‖star u.1 ξ‖ ^ 2:ℝ):ℂ) := by
          rw [ContinuousLinearMap.sum_apply,inner_sum]
          refine Finset.sum_congr rfl fun u _=>?_
          calc
            ⟪ξ,(u.1*star u.1) ξ⟫_ℂ=⟪star u.1 ξ,star u.1 ξ⟫_ℂ := by
              change ⟪ξ,u.1 (star u.1 ξ)⟫_ℂ=_;rw [<- aIL,<- sEA]
            _=((‖star u.1 ξ‖ ^ 2:ℝ):ℂ) := by rw [inner_self_eq_norm_sq_to_K];norm_cast
        have h3:((‖(∑ u ∈ F,u.1*star u.1) ξ‖ ^ 2:ℝ):ℂ)=∑ u ∈ F,((‖star u.1 ξ‖ ^ 2:ℝ):ℂ) := by rw [<- h2,<- h1,inner_self_eq_norm_sq_to_K];norm_cast
        have h4:=congrArg Complex.re h3;simp only [Complex.ofReal_re,re_sum] at h4;exact h4
      exact ⟨a6,c6⟩
    have a9:Summable (fun u:S=>‖star u.1 ξ‖ ^ 2) := by
      refine summable_of_sum_le (c:=‖ξ‖ ^ 2) (fun _=>sq_nonneg _) fun F=>?_
      rw [<- (h7 F).2];exact pow_le_pow_left₀ (norm_nonneg _) (z21 (h7 F).1 ξ) 2
    have a1:Summable (fun u:S=>u.1 (star u.1 ξ)) := by
      rw [summable_iff_vanishing_norm];intro ε hε
      obtain ⟨F₀,hF₀⟩:=(summable_iff_vanishing_norm.mp a9) (ε ^ 2) (by positivity)
      refine ⟨F₀,fun G hG=>?_⟩
      have e6:‖∑ u ∈ G,u.1 (star u.1 ξ)‖ ^ 2 < ε ^ 2 := by
        have h1:(∑ u ∈ G,u.1 (star u.1 ξ))=(∑ u ∈ G,u.1*star u.1) ξ := by rw [ContinuousLinearMap.sum_apply];rfl
        rw [h1,(h7 G).2];have h2:=hF₀ G hG
        rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _)] at h2
      nlinarith [norm_nonneg (∑ u ∈ G,u.1 (star u.1 ξ))]
    have a2:HasSum (fun u:S=>u.1 (star u.1 ξ)) ξ := by
      let η:=∑' u:S,u.1 (star u.1 ξ)
      have hη_eq:η=ξ := by
        have a4:ξ - η ∈ Kᗮ := by
          rw [v6,mem_orthogonal];intro w hw
          have b7:(⨆ v:S,LinearMap.range v.1.toLinearMap) ≤
              (Submodule.span ℂ ({ξ - η}:Set H))ᗮ := by
            refine iSup_le fun v=>?_
            rintro _ ⟨ζ,rfl⟩;rw [mem_orthogonal];intro z hz;rcases Submodule.mem_span_singleton.mp hz with ⟨c,rfl⟩;rw [inner_smul_left,inner_sub_left]
            have hinner_η:⟪v.1 ζ,η⟫_ℂ=⟪v.1 ζ,ξ⟫_ℂ := by
              have d1:=a1.hasSum.map (innerSL ℂ (v.1 ζ)).toAddMonoidHom (innerSL ℂ (v.1 ζ)).continuous
              have c7:∀ u:S,⟪v.1 ζ,u.1 (star u.1 ξ)⟫_ℂ=if u=v then ⟪v.1 ζ,ξ⟫_ℂ else 0:=fun u=>by
                by_cases huv:u=v
                · rcases huv with rfl;rw [if_pos rfl]
                  have e5:u.1*(star u.1*u.1)=u.1 :=
                    q96 (hS_mem.1 u.1 u.2).2.2.1
                  calc
                    ⟪u.1 ζ,u.1 (star u.1 ξ)⟫_ℂ=⟪(star u.1*u.1) ζ,star u.1 ξ⟫_ℂ := by
                      change ⟪u.1 ζ,u.1 (star u.1 ξ)⟫_ℂ=⟪star u.1 (u.1 ζ),star u.1 ξ⟫_ℂ;rw [sEA,aIL]
                    _=⟪u.1 ((star u.1*u.1) ζ),ξ⟫_ℂ := by
                      rw [sEA];exact aIR u.1 ((star u.1*u.1) ζ) ξ
                    _=⟪u.1 ζ,ξ⟫_ℂ := by change ⟪(u.1*(star u.1*u.1)) ζ,ξ⟫_ℂ=_;rw [e5]
                · rw [if_neg huv]
                  have h0:star v.1*u.1=0:=hS_mem.2 v.1 v.2 u.1 u.2 (fun h=>huv (Subtype.ext h.symm))
                  calc
                    ⟪v.1 ζ,u.1 (star u.1 ξ)⟫_ℂ=⟪ζ,(star v.1*u.1) (star u.1 ξ)⟫_ℂ := by
                      change ⟪v.1 ζ,u.1 (star u.1 ξ)⟫_ℂ=⟪ζ,star v.1 (u.1 (star u.1 ξ))⟫_ℂ;exact (aIR v.1 ζ (u.1 (star u.1 ξ))).symm
                    _=0 := by rw [h0];simp
              have b0:HasSum (fun u:S=>⟪v.1 ζ,u.1 (star u.1 ξ)⟫_ℂ) ⟪v.1 ζ,ξ⟫_ℂ := by simp_rw [c7];exact hasSum_ite_eq v ⟪v.1 ζ,ξ⟫_ℂ
              exact d1.unique b0
            have d2:⟪η,v.1 ζ⟫_ℂ=⟪ξ,v.1 ζ⟫_ℂ := by rw [<- inner_conj_symm,hinner_η,inner_conj_symm]
            change (starRingEnd ℂ) c*(⟪ξ,v.1 ζ⟫_ℂ - ⟪η,v.1 ζ⟫_ℂ)=0;rw [d2,sub_self,mul_zero]
          exact inner_eq_zero_symm.mp ((mem_orthogonal _ _).mp (b7 hw) _ (subset_span rfl))
        rw [b8,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at a4;exact (sub_eq_zero.mp a4).symm
      have h:HasSum (fun u:S=>u.1 (star u.1 ξ)) η:=a1.hasSum
      rwa [hη_eq] at h
    have c3:HasSum (fun u:S=>⟪ξ,u.1 (star u.1 ξ)⟫_ℂ) ⟪ξ,ξ⟫_ℂ :=
      a2.map (innerSL ℂ ξ).toAddMonoidHom (innerSL ℂ ξ).continuous
    have c4:HasSum (fun u:S=>(⟪ξ,u.1 (star u.1 ξ)⟫_ℂ).re) (⟪ξ,ξ⟫_ℂ).re :=
      c3.map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    have b3:(fun u:S=>(⟪ξ,u.1 (star u.1 ξ)⟫_ℂ).re)=fun u:S=>‖star u.1 ξ‖ ^ 2 := by
      ext u
      have h1:⟪ξ,u.1 (star u.1 ξ)⟫_ℂ=⟪star u.1 ξ,star u.1 ξ⟫_ℂ := by rw [<- aIL,<- sEA]
      rw [h1,<- RCLike.re_to_complex,inner_self_eq_norm_sq_to_K,<- map_pow,RCLike.ofReal_re]
    have b4:(⟪ξ,ξ⟫_ℂ).re=‖ξ‖ ^ 2 := by rw [<- RCLike.re_to_complex,inner_self_eq_norm_sq_to_K,<- map_pow,RCLike.ofReal_re]
    exact ⟨a2,by rwa [b3,b4] at c4⟩
  exact ⟨S,fun u hu=>⟨(hS_mem.1 u hu).1,(hS_mem.1 u hu).2.1,(hS_mem.1 u hu).2.2.1,(hS_mem.1 u hu).2.2.2.1⟩,
    hS_mem.2,fun ξ=>(h9 ξ).1,fun ξ=>(h9 ξ).2⟩
variable {d:ℕ} {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace.CountablySeparated Ω]
 {μ:Measure Ω} [IsFiniteMeasure μ]
 [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
 {X0:Set Ω} {r:ℝ}
private def q9 (d:ℕ) {Ω:Type} [AddAction (Fin d -> ℝ) Ω]
  (X0:Set Ω) (r:ℝ):Set (Ω × (Fin d -> ℝ)) :=
 let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})
 (U0 ×ˢ Set.univ) ∩ (z4 d X0 r ⁻¹' (U0 ×ˢ Set.univ))
private lemma z8 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):MSt (q9 d X0 r) := by
 have h6:MSt (flowBoxMap (d:=d) X0 r ''
   (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})) :=
  hΦ.measurableSet_image.mpr
   (MeasurableSet.univ.prod ((q6 d (r / 3)).preimage mSC))
 exact (h6.prod mSU).inter
  ((h6.prod mSU).preimage (q23 hr hΦ hU))
private lemma j3 (hr:0 < r) (p:Ω × (Fin d -> ℝ)) :
  let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})
  p ∈ q9 d X0 r ↔ p.1 ∈ U0 /\ (p.2 +ᵥ p.1) ∈ U0 := by
 intro U0
 have h6:∀ ω ∈ U0,ω ∈ v7 d X0 r:=fun ω ⟨q,_,hq⟩=>by
  refine mem_iUnion.mpr ⟨0,?_⟩
  simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ ω ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨q,hq⟩
 simp only [q9,mem_inter_iff,mem_prod,mem_univ,and_true,mPI]
 constructor
 · rintro ⟨h1,h2⟩;dsimp only [z4] at h2;rw [if_pos (h6 p.1 h1)] at h2;exact ⟨h1,h2⟩
 · rintro ⟨h1,h2⟩
   refine ⟨h1,?_⟩
   dsimp only [z4];rw [if_pos (h6 p.1 h1)];exact h2
private noncomputable def q7 (d:ℕ) {Ω:Type} [AddAction (Fin d -> ℝ) Ω]
  (X0:Set Ω) (r:ℝ) (hr:0 < r) (hX0:Nonempty X0) :
  Ω × (Fin d -> ℝ) -> X0 × X0 :=
 fun p=>((z6 d X0 r hr hX0 p.1).1,(z6 d X0 r hr hX0 (z4 d X0 r p).1).1)
private lemma k6 [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (hX0:Nonempty X0) :
  Mbl (q7 d X0 r hr hX0) :=
 (measurable_fst.comp ((w7 hr hΦ hX0).comp measurable_fst)).prodMk
  (measurable_fst.comp ((w7 hr hΦ hX0).comp (measurable_fst.comp (q23 hr hΦ hU))))
private lemma q29 [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0)
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) :
  let L:ℝ:=r / 3
  let nM:=μ.prod (volume:Measure (Fin d -> ℝ))
  let nL:=transversalLeftMeasure d μ X0 r hr hΦ
  (nM.restrict (q9 d X0 r)).map
    (q7 d X0 r hr (q0 hU)) =
   ENNReal.ofReal ((L ^ d) ^ 2) • nL := by
 classical
 intro L nM nL
 have a3:0 < L := by positivity
 have c6:L <= r := by dsimp only [L];linarith
 let B0:=q3 d L;have b4:MSt B0:=q6 d L;have a0:B0 ⊆ openCube d r:=q4 a3 c6;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0});have a1:Nonempty X0:=q0 hU;let iF:=z6 d X0 r hr a1;let h7:=q7 d X0 r hr a1;have h6:Mbl h7:=k6 hr hΦ hU a1;let m0:=transverseMeasure (d:=d) μ X0 r;let nB:=m0.prod (volume:Measure (Fin d -> ℝ));let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have d4:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe b4
 have c7:vB Set.univ=ENNReal.ofReal (L ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun t ht=>d4.measurableSet_image.mpr ht) _ mSU,
   image_univ,Subtype.range_coe,j5 a3]
 haveI:IsFiniteMeasure vB:=⟨by rw [c7];exact ofReal_lt_top⟩
 have b5:=j9 (μ:=μ) hr hΦ a3 c6;obtain ⟨D⟩:=w2 (d:=d) (μ:=μ) (X0:=X0) hFr hr hΦ a1
 refine Measure.ext fun E hE=>?_
 rw [map_apply h6 hE,Measure.restrict_apply (hE.preimage h6),Measure.smul_apply,smul_eq_mul]
 have c0:(h7 ⁻¹' E) ∩ q9 d X0 r ⊆ U0 ×ˢ Set.univ :=
  fun p hp=>((j3 hr p).mp hp.2).1 |> fun h=>⟨h,trivial⟩
 have a7:nM ((h7 ⁻¹' E) ∩ q9 d X0 r) =
   (nM.restrict (U0 ×ˢ Set.univ)) ((h7 ⁻¹' E) ∩ q9 d X0 r) := by
  rw [Measure.restrict_apply ((hE.preimage h6).inter (z8 hr hΦ hU)),Set.inter_eq_left.mpr c0]
 rw [a7,<- b5.map_eq,map_apply b5.measurable ((hE.preimage h6).inter (z8 hr hΦ hU))]
 let h8:Set (X0 × (Fin d -> ℝ)) :=
  {q:X0 × (Fin d -> ℝ) | (q.2 +ᵥ (q.1:Ω)) ∈ U0 /\ (q.1,(iF (q.2 +ᵥ (q.1:Ω))).1) ∈ E}
 have a4:z7 d X0 L ⁻¹' ((h7 ⁻¹' E) ∩ q9 d X0 r)=h8 ×ˢ Set.univ := by
  ext ⟨⟨x,u⟩,⟨b,hb⟩⟩;have d5:b +ᵥ (x:Ω) ∈ U0:=⟨(x,⟨b,a0 hb⟩),⟨trivial,hb⟩,rfl⟩
  have c9:b +ᵥ (x:Ω) ∈ v7 d X0 r := by
   refine mem_iUnion.mpr ⟨0,?_⟩
   simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ (b +ᵥ (x:Ω)) ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(x,⟨b,a0 hb⟩),rfl⟩
  have b6:(u - b) +ᵥ (b +ᵥ (x:Ω))=u +ᵥ (x:Ω) := by rw [<- add_vadd,sub_add_cancel]
  have c1:z6 d X0 r hr a1 (b +ᵥ (x:Ω))=(x,⟨b,a0 hb⟩) :=
   z2 hr hΦ a1 (x,⟨b,a0 hb⟩)
  simp only [mPI,mem_inter_iff,mem_prod,mem_univ,and_true,j3 hr,z7,b6,h8,mem_setOf_eq]
  have d0:h7 (b +ᵥ (x:Ω),u - b)=(x,(iF (u +ᵥ (x:Ω))).1) := by
   dsimp only [h7,q7,z4];rw [if_pos c9];dsimp only;rw [c1,b6]
  have hmemU₀':b +ᵥ (x:Ω) ∈ flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {c:openCube d r | c.1 ∈ q3 d (r / 3)}) :=
   d5
  rw [d0,and_iff_right hmemU₀',and_comm]
 have a8:MSt h8 := by
  have hm:=((hE.preimage h6).inter (z8 hr hΦ hU)).preimage b5.measurable;rw [a4] at hm
  have c8:(0:Fin d -> ℝ) ∈ B0:=fun _ _=>⟨le_rfl,a3⟩
  have b7:(fun q:X0 × (Fin d -> ℝ)=>(q,(⟨0,c8⟩:B0))) ⁻¹' (h8 ×ˢ Set.univ)=h8 := by ext q;simp
  rw [<- b7];exact hm.preimage (measurable_id.prodMk (mCs (a:=(⟨0,c8⟩:B0))))
 rw [a4,prod_prod,c7,prod_apply a8]
 have b8:∀ x:X0,volume (Prod.mk x ⁻¹' h8) =
   ∑' n:ℕ,{z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ E}.indicator (fun _=>ENNReal.ofReal (L ^ d)) x := by
  intro x
  let T_n (n:ℕ):Set (Fin d -> ℝ) :=
   if x ∈ D.E n /\ (x,D.φ n x) ∈ E then (fun u=>u - D.τ n x) ⁻¹' B0 else ∅
  have a9:∀ n,MSt (T_n n):=fun n=>by
   dsimp only [T_n];split_ifs
   · exact b4.preimage (measurable_id.sub mCs)
   · exact MeasurableSet.empty
  have b0:Pairwise (Function.onFun Disjoint T_n) := by
   intro n1 n2 hne;rw [Function.onFun,Set.disjoint_left];intro u hu₁ hu₂;dsimp only [T_n] at hu₁ hu₂
   split_ifs at hu₁ with h1_
   · split_ifs at hu₂ with h2_
     · have h1:(u - D.τ n1 x) +ᵥ (D.φ n1 x:Ω)=u +ᵥ (x:Ω) := by
        rw [<- (D.hEF n1 x h1_.1).2.2,<- add_vadd,sub_add_cancel]
       have h2:(u - D.τ n2 x) +ᵥ (D.φ n2 x:Ω)=u +ᵥ (x:Ω) := by rw [<- (D.hEF n2 x h2_.1).2.2,<- add_vadd,sub_add_cancel]
       have d6:flowBoxMap (d:=d) X0 r (D.φ n1 x,⟨u - D.τ n1 x,a0 hu₁⟩) =
         flowBoxMap (d:=d) X0 r (D.φ n2 x,⟨u - D.τ n2 x,a0 hu₂⟩):=h1.trans h2.symm
       have c2:D.φ n1 x=D.φ n2 x:=congrArg Prod.fst (hΦ.injective d6);exact hne (D.huniq n1 n2 x h1_.1 h2_.1 c2)
     · exact hu₂
   · exact hu₁
  have b9:Prod.mk x ⁻¹' h8=⋃ n:ℕ,T_n n := by
   ext u;simp only [mPI,h8,mem_setOf_eq,mem_iUnion]
   constructor
   · rintro ⟨⟨⟨y,b'⟩,⟨_,hb'⟩,hyb⟩,hxyE⟩
     have a2:iF (u +ᵥ (x:Ω))=(y,b') := by rw [<- hyb];exact z2 hr hΦ a1 (y,b')
     rw [a2] at hxyE
     have d1:(x,y) ∈ transversalRel d X0 := by
      refine ⟨u - b'.1,?_⟩
      rw [sub_eq_add_neg,add_comm,add_vadd];have h1:b'.1 +ᵥ (y:Ω)=u +ᵥ (x:Ω):=hyb;rw [<- h1,neg_vadd_vadd]
     obtain ⟨n,hxE,hφy⟩:=(D.hcover x y).mp d1
     refine ⟨n,?_⟩
     dsimp only [T_n];rw [if_pos ⟨hxE,hφy.symm ▸ hxyE⟩];have d2:D.τ n x +ᵥ (x:Ω)=(y:Ω):=hφy ▸ (D.hEF n x hxE).2.2
     have c3:(u - D.τ n x) +ᵥ (y:Ω)=b'.1 +ᵥ (y:Ω) := by
      conv_lhs=>rw [<- d2,<- add_vadd,sub_add_cancel]
      exact hyb.symm
     have c4:((u - D.τ n x) - b'.1) +ᵥ (y:Ω)=(y:Ω) := by rw [sub_eq_add_neg,add_comm,add_vadd,c3,neg_vadd_vadd]
     have d7:u - D.τ n x=b'.1:=sub_eq_zero.mp (hFr _ _ c4);simpa [d7] using hb'
   · rintro ⟨n,hu⟩;dsimp only [T_n] at hu
     split_ifs at hu with hn
     · have a6:flowBoxMap (d:=d) X0 r (D.φ n x,⟨u - D.τ n x,a0 hu⟩)=u +ᵥ (x:Ω) := by
        change (u - D.τ n x) +ᵥ (D.φ n x:Ω)=u +ᵥ (x:Ω);rw [<- (D.hEF n x hn.1).2.2,<- add_vadd,sub_add_cancel]
       have a2:iF (u +ᵥ (x:Ω))=(D.φ n x,⟨u - D.τ n x,a0 hu⟩) := by rw [<- a6];exact z2 hr hΦ a1 _
       exact ⟨⟨(D.φ n x,⟨u - D.τ n x,a0 hu⟩),⟨trivial,hu⟩,a6⟩,by rw [a2];exact hn.2⟩
     · exact False.elim hu
  rw [b9,measure_iUnion b0 a9]
  refine tsum_congr fun n=>?_
  dsimp only [T_n]
  by_cases hn:x ∈ D.E n /\ (x,D.φ n x) ∈ E
  · rw [if_pos hn,iOM (show x ∈ {z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ E} from hn)];have b3:=measurePreserving_sub_right (volume:Measure (Fin d -> ℝ)) (D.τ n x);rw [b3.measure_preimage b4.nullMeasurableSet,j5 a3]
  · rw [if_neg hn,iNM (show x ∉ {z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ E} from hn),measure_empty]
 simp_rw [b8]
 have a5:∀ n:ℕ,Mbl
   ({z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ E}.indicator (fun _=>ENNReal.ofReal (L ^ d))):=fun n =>
  measurable_const.indicator ((D.hE_meas n).inter (hE.preimage (measurable_id.prodMk (D.hφ_meas n))))
 rw [lintegral_tsum fun n=>(a5 n).aemeasurable]
 have c5:∀ n:ℕ,
   (∫⁻ x:X0,{z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ E}.indicator (fun _=>ENNReal.ofReal (L ^ d)) x ∂m0) =
    ENNReal.ofReal (L ^ d)*(m0.restrict (D.E n)).map (fun z=>(z,D.φ n z)) E:=fun n=>by
  have h9:Mbl (fun z:X0=>(z,D.φ n z)):=measurable_id.prodMk (D.hφ_meas n)
  have d3:{z:X0 | z ∈ D.E n /\ (z,D.φ n z) ∈ E}=D.E n ∩ (fun z=>(z,D.φ n z)) ⁻¹' E:=rfl
  rw [d3,lintegral_indicator_const ((D.hE_meas n).inter (hE.preimage h9)),map_apply h9 hE,Measure.restrict_apply (hE.preimage h9)];congr 2;exact Set.inter_comm _ _
 rw [tsum_congr c5,ENNReal.tsum_mul_left]
 rw [show nL E=∑' n:ℕ,(m0.restrict (D.E n)).map (fun z=>(z,D.φ n z)) E by
  dsimp only [nL]
  rw [j7 hr hΦ D,Measure.sum_apply _ hE]]
 rw [mul_comm (ENNReal.ofReal (L ^ d)*_),<- mul_assoc,<- ENNReal.ofReal_mul (pow_nonneg a3.le d),sq]
private noncomputable def q5 (d:ℕ) {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace.CountablySeparated Ω] (μ:Measure Ω) [IsFiniteMeasure μ] [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω] [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (X0:Set Ω) (r:ℝ) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ) →ₗᵢ[ℂ] Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) := by
 classical
 let L:ℝ:=r / 3
 have b4:0 < L := by positivity
 have a1:0 < L ^ d:=pow_pos b4 d;have b3:Nonempty X0:=q0 hU;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nL:=transversalLeftMeasure d μ X0 r hr hΦ;let U0D:=q9 d X0 r;have h9:MSt U0D:=z8 hr hΦ hU;let h6:=q7 d X0 r hr b3;have a2:Mbl h6:=k6 hr hΦ hU b3
 have h7:MPr h6 (nM.restrict U0D) (ENNReal.ofReal ((L ^ d) ^ 2) • nL) :=
  ⟨a2,q29 hFr hr hΦ hU⟩
 let c:ℂ:=((L ^ d:ℝ)⁻¹:ℂ)
 have a9:‖c‖ₑ=ENNReal.ofReal ((L ^ d)⁻¹) := by
  rw [enorm_eq_nnnorm];dsimp only [c];rw [<- ofReal_inv,Complex.nnnorm_real,Real.nnnorm_of_nonneg (inv_nonneg.mpr a1.le),ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr a1.le)]
 have a3:∀ ξ:Lp ℂ 2 nL,
   eLpNorm (U0D.indicator (fun p=>c*ξ (h6 p))) 2 nM=eLpNorm ξ 2 nL:=fun ξ=>by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict h9]
  have b5:AEStronglyMeasurable (fun q=>c*ξ q) (ENNReal.ofReal ((L ^ d) ^ 2) • nL) :=
   ((Lp.aestronglyMeasurable ξ).const_mul c).smul_measure _
  have h1:=eLpNorm_comp_measurePreserving (p:=2) b5 h7
  change eLpNorm (fun p=>c*ξ (h6 p)) 2 (nM.restrict U0D)=eLpNorm ξ 2 nL
  rw [show (fun p=>c*ξ (h6 p))=(fun q=>c*ξ q) ∘ h6 from rfl,h1]
  rw [eLpNorm_smul_measure_of_ne_zero (ofReal_pos.mpr (sq_pos_of_pos a1)).ne',
   show (fun q=>c*ξ q)=c • ⇑ξ from rfl,eLpNorm_const_smul,a9,smul_eq_mul,<- mul_assoc]
  have a7:ENNReal.ofReal ((L ^ d) ^ 2) ^ ((1 / 2:ℝ≥0∞).toReal)*ENNReal.ofReal ((L ^ d)⁻¹)=1 := by
   have b6:(1 / 2:ℝ≥0∞).toReal=(2:ℝ)⁻¹ := by rw [one_div,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
   rw [b6,ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos a1),<- one_div,<- Real.sqrt_eq_rpow,Real.sqrt_sq a1.le,<- ENNReal.ofReal_mul a1.le,mul_inv_cancel₀ a1.ne',ENNReal.ofReal_one]
  rw [a7,one_mul]
 have h8:∀ ξ:Lp ℂ 2 nL,MemLp (U0D.indicator (fun p=>c*ξ (h6 p))) 2 nM:=fun ξ=>by
  have a0:AEStronglyMeasurable (fun p=>c*ξ (h6 p)) (nM.restrict U0D) :=
   (((Lp.aestronglyMeasurable ξ).const_mul c).smul_measure _).comp_measurePreserving h7
  refine ⟨(aestronglyMeasurable_indicator_iff h9).mpr a0,?_⟩
  rw [a3 ξ];exact Lp.eLpNorm_lt_top ξ
 refine
  { toFun:=fun ξ=>(h8 ξ).toLp (U0D.indicator (fun p=>c*ξ (h6 p)))
    map_add':=fun ξ η=>by
      apply Lp.ext
      have a8:(fun q=>(ξ+η:Lp ℂ 2 nL) q) =ᵐ[ENNReal.ofReal ((L ^ d) ^ 2) • nL]
          (fun q=>ξ q+η q) := by
        change ∀ᵐ q ∂(ENNReal.ofReal ((L ^ d) ^ 2) • nL),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul];have h0:nL {q | ¬ (ξ+η:Lp ℂ 2 nL) q=ξ q+η q}=0:=ae_iff.mp (Lp.coeFn_add ξ η);rw [h0,mul_zero]
      have a4:=h7.quasiMeasurePreserving.ae_eq_comp a8
      have a5:∀ᵐ p ∂nM,
          U0D.indicator (fun p=>c*(ξ+η:Lp ℂ 2 nL) (h6 p)) p =
            U0D.indicator (fun p=>c*ξ (h6 p)+c*η (h6 p)) p := by
        rw [ae_iff]
        have a6:{p | ¬ U0D.indicator (fun p=>c*(ξ+η:Lp ℂ 2 nL) (h6 p)) p =
            U0D.indicator (fun p=>c*ξ (h6 p)+c*η (h6 p)) p} ⊆
            {p | ¬ (ξ+η:Lp ℂ 2 nL) (h6 p)=ξ (h6 p)+η (h6 p)} ∩ U0D := by
          intro p hp
          by_cases hpu:p ∈ U0D
          · simp only [mem_ofPred_eq,iOM hpu] at hp
            exact ⟨fun heq=>hp (by rw [heq,mul_add]),hpu⟩
          · simp [iNM hpu] at hp
        have h0:=ae_iff.mp a4;rw [restrict_apply' h9] at h0;exact measure_mono_null a6 h0
      filter_upwards [(h8 (ξ+η)).coeFn_toLp,(h8 ξ).coeFn_toLp,(h8 η).coeFn_toLp,Lp.coeFn_add ((h8 ξ).toLp _) ((h8 η).toLp _),a5] with p h1 h2 h3 h4 h5
      rw [h1,h4,Pi.add_apply,h2,h3,h5,Set.indicator_add]
    map_smul':=fun a ξ=>by
      apply Lp.ext
      have b0:(fun q=>(a • ξ:Lp ℂ 2 nL) q) =ᵐ[ENNReal.ofReal ((L ^ d) ^ 2) • nL]
          (fun q=>a*ξ q) := by
        change ∀ᵐ q ∂(ENNReal.ofReal ((L ^ d) ^ 2) • nL),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul];have h0:nL {q | ¬ (a • ξ:Lp ℂ 2 nL) q=a*ξ q}=0:=ae_iff.mp (Lp.coeFn_smul a ξ);rw [h0,mul_zero]
      have a0:=h7.quasiMeasurePreserving.ae_eq_comp b0
      have b7:∀ᵐ p ∂nM,
          U0D.indicator (fun p=>c*(a • ξ:Lp ℂ 2 nL) (h6 p)) p =
            U0D.indicator (fun p=>a • (c*ξ (h6 p))) p := by
        rw [ae_iff]
        have a6:{p | ¬ U0D.indicator (fun p=>c*(a • ξ:Lp ℂ 2 nL) (h6 p)) p =
            U0D.indicator (fun p=>a • (c*ξ (h6 p))) p} ⊆
            {p | ¬ (a • ξ:Lp ℂ 2 nL) (h6 p)=a*ξ (h6 p)} ∩ U0D := by
          intro p hp
          by_cases hpu:p ∈ U0D
          · simp only [mem_ofPred_eq,iOM hpu] at hp
            exact ⟨fun heq=>hp (by rw [heq,smul_eq_mul];ring),hpu⟩
          · simp [iNM hpu] at hp
        have h0:=ae_iff.mp a0;rw [restrict_apply' h9] at h0;exact measure_mono_null a6 h0
      filter_upwards [(h8 (a • ξ)).coeFn_toLp,(h8 ξ).coeFn_toLp,Lp.coeFn_smul a ((h8 ξ).toLp _),b7] with p h1 h2 h3 h4
      rw [RingHom.id_apply,h1,h3,Pi.smul_apply,h2,h4,Set.indicator_smul]
    norm_map':=fun ξ=>by
      change ‖(h8 ξ).toLp (U0D.indicator (fun p=>c*ξ (h6 p)))‖=‖ξ‖
      rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (h8 ξ).coeFn_toLp,a3 ξ] }
private lemma w8 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (ξ:Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ)):(q5 d μ hFr X0 r hr hΦ hU ξ:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[μ.prod (volume:Measure (Fin d -> ℝ))] (q9 d X0 r).indicator (fun p=>(((r / 3) ^ d:ℝ)⁻¹:ℂ)*ξ (q7 d X0 r hr (q0 hU) p)) := by
 unfold q5;dsimp only [LinearIsometry.coe_mk,LinearMap.coe_mk,AddHom.coe_mk];exact MemLp.coeFn_toLp _
private lemma q50 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (D:k8 d μ X0 r hr hΦ):(q12 d μ X0 r hr hΦ hU).comp (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap.comp (v2 hr hΦ D) := by
 let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nL:=transversalLeftMeasure d μ X0 r hr hΦ;let hX0:=q0 hU;let W0:=q5 d μ hFr X0 r hr hΦ hU;let F:=q12 d μ X0 r hr hΦ hU;let S:=v2 hr hΦ D;let U0D:=q9 d X0 r;let h6:=q7 d X0 r hr hX0;have h9:=w3 (d:=d) (μ:=μ) hr hΦ hU
 have a3:0 < r / 3 := by positivity
 have h8:MPr h6 (nM.restrict U0D) (ENNReal.ofReal (((r / 3) ^ d) ^ 2) • nL) :=
  ⟨k6 hr hΦ hU hX0,q29 hFr hr hΦ hU⟩
 ext1 ξ;apply Lp.ext;have h1:=v1 hr hΦ hU (W0 ξ);have h2:=h9.quasiMeasurePreserving.ae_eq_comp (w8 hFr hr hΦ hU ξ);have h3:=w8 hFr hr hΦ hU (S ξ)
 have a2:(fun q=>(S ξ:X0 × X0 -> ℂ) q) =ᵐ[ENNReal.ofReal (((r / 3) ^ d) ^ 2) • nL]
   fun q=>ξ q.swap := by
  change ∀ᵐ q ∂(ENNReal.ofReal (((r / 3) ^ d) ^ 2) • nL),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul];have h0:nL {q | ¬ (S ξ:X0 × X0 -> ℂ) q=ξ q.swap}=0:=ae_iff.mp (k5 hr hΦ D ξ);rw [h0,mul_zero]
 have a0:=h8.quasiMeasurePreserving.ae_eq_comp a2
 have a1:∀ᵐ p ∂nM,p ∈ U0D -> (S ξ) (h6 p)=ξ (h6 p).swap := by
  rw [ae_iff];have h0:=ae_iff.mp a0;rw [restrict_apply' (z8 hr hΦ hU)] at h0
  refine measure_mono_null (fun p hp=>?_) h0
  simp only [mem_ofPred_eq,Classical.not_imp] at hp;exact ⟨hp.2,hp.1⟩
 filter_upwards [h1,h2,h3,a1] with p hp1 hp2 hp3 hpS
 dsimp only [Function.comp_apply] at hp2;change (F (W0 ξ)) p=(W0 (S ξ)) p;rw [hp1,hp2,hp3]
 have h7:z4 d X0 r p ∈ U0D ↔ p ∈ U0D := by simp only [U0D,q9,mem_inter_iff,mPI,q47 hr p,and_comm]
 by_cases hp:p ∈ U0D
 · rw [iOM (h7.mpr hp),iOM hp,hpS hp];congr 2;dsimp only [h6,q7];rw [q47 hr p];rfl
 · rw [iNM (mt h7.mp hp),iNM hp]
private lemma v8 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):(cornerProj d μ X0 r hr hΦ hU).comp (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap := by
 classical
 let L:ℝ:=r / 3
 have c4:0 < L := by positivity
 have d6:L <= r := by dsimp only [L];linarith
 have b8:0 < L ^ d:=pow_pos c4 d;have d7:0 < Real.sqrt (L ^ d):=Real.sqrt_pos.mpr b8;let B0:=q3 d L;have d8:MSt B0:=q6 d L;have b3:B0 ⊆ openCube d r:=q4 c4 d6;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
 have d9:MSt U0 :=
  hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod (d8.preimage mSC))
 have a1:Nonempty X0:=q0 hU;let iF:=z6 d X0 r hr a1;let m0:=transverseMeasure (d:=d) μ X0 r;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nB:=m0.prod (volume:Measure (Fin d -> ℝ));let nL:=transversalLeftMeasure d μ X0 r hr hΦ;let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have e5:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe d8
 have d1:vB Set.univ=ENNReal.ofReal (L ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun t ht=>e5.measurableSet_image.mpr ht) _ mSU,
   image_univ,Subtype.range_coe,j5 c4]
 haveI:IsFiniteMeasure vB:=⟨by rw [d1];exact ofReal_lt_top⟩
 have c5:=j9 (μ:=μ) hr hΦ c4 d6
 let h9:X0 × (Fin d -> ℝ) -> Ω × (Fin d -> ℝ):=fun q=>((q.1:Ω),q.2)
 have a6:Mbl h9:=(measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd;let h8:Set (X0 × (Fin d -> ℝ)):=h9 ⁻¹' (z4 d X0 r ⁻¹' (U0 ×ˢ Set.univ))
 have a3:MSt h8 :=
  ((d9.prod mSU).preimage (q23 hr hΦ hU)).preimage a6
 let h6:X0 × (Fin d -> ℝ) -> X0 × X0:=fun q=>(q.1,(iF (z4 d X0 r (h9 q)).1).1)
 have a2:Mbl h6 :=
  measurable_fst.prodMk (measurable_fst.comp ((w7 hr hΦ a1).comp (measurable_fst.comp ((q23 hr hΦ hU).comp a6))))
 have a7:∀ x:X0,(x:Ω) ∈ v7 d X0 r:=fun x=>by
  refine mem_iUnion.mpr ⟨0,?_⟩
  simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ (x:Ω) ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd]
  exact ⟨(x,⟨0,fun _ _=>⟨neg_lt_zero.mpr hr,hr⟩⟩),by change (0:Fin d -> ℝ) +ᵥ (x:Ω)=_;rw [zero_vadd]⟩
 have a9:(nB.restrict h8).map h6=ENNReal.ofReal (L ^ d) • nL := by
  have hD:=q29 hFr hr hΦ hU
  refine Measure.ext fun E hE=>?_
  have a8:=congrArg (fun m:Measure (X0 × X0)=>m E) hD
  rw [map_apply (k6 hr hΦ hU a1) hE,Measure.restrict_apply (hE.preimage (k6 hr hΦ hU a1)),Measure.smul_apply,smul_eq_mul] at a8
  have d2:(q7 d X0 r hr a1 ⁻¹' E) ∩ q9 d X0 r ⊆ U0 ×ˢ Set.univ :=
   fun p hp=>⟨((j3 hr p).mp hp.2).1,trivial⟩
  have c7:nM ((q7 d X0 r hr a1 ⁻¹' E) ∩ q9 d X0 r) =
    (nM.restrict (U0 ×ˢ Set.univ)) ((q7 d X0 r hr a1 ⁻¹' E) ∩ q9 d X0 r) := by
   rw [Measure.restrict_apply ((hE.preimage (k6 hr hΦ hU a1)).inter (z8 hr hΦ hU)),Set.inter_eq_left.mpr d2]
  rw [c7,<- c5.map_eq,map_apply c5.measurable ((hE.preimage (k6 hr hΦ hU a1)).inter (z8 hr hΦ hU))] at a8
  have c8:z7 d X0 L ⁻¹' ((q7 d X0 r hr a1 ⁻¹' E) ∩ q9 d X0 r) =
    ((h6 ⁻¹' E) ∩ h8) ×ˢ Set.univ := by
   ext ⟨⟨x,u⟩,⟨b,hb⟩⟩;have e6:b +ᵥ (x:Ω) ∈ U0:=⟨(x,⟨b,b3 hb⟩),⟨trivial,hb⟩,rfl⟩
   have c9:b +ᵥ (x:Ω) ∈ v7 d X0 r := by
    refine mem_iUnion.mpr ⟨0,?_⟩
    simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ (b +ᵥ (x:Ω)) ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(x,⟨b,b3 hb⟩),rfl⟩
   have b6:(u - b) +ᵥ (b +ᵥ (x:Ω))=u +ᵥ (x:Ω) := by rw [<- add_vadd,sub_add_cancel]
   have d3:z6 d X0 r hr a1 (b +ᵥ (x:Ω))=(x,⟨b,b3 hb⟩) :=
    z2 hr hΦ a1 (x,⟨b,b3 hb⟩)
   have e3:(z4 d X0 r (b +ᵥ (x:Ω),u - b)).1=u +ᵥ (x:Ω) := by dsimp only [z4];rw [if_pos c9];exact b6
   have e4:(z4 d X0 r (h9 (x,u))).1=u +ᵥ (x:Ω) := by dsimp only [h9,z4];rw [if_pos (a7 x)]
   have hmemU₀':b +ᵥ (x:Ω) ∈ flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {c:openCube d r | c.1 ∈ q3 d (r / 3)}) :=
    e6
   simp only [mPI,mem_inter_iff,mem_prod,mem_univ,and_true,j3 hr,z7,b6,h8,h6,q7,e3,e4,d3,hmemU₀',true_and];rfl
  rw [c8,prod_prod,d1] at a8;rw [map_apply a2 hE,Measure.restrict_apply (hE.preimage a2),Measure.smul_apply,smul_eq_mul];rw [sq,ENNReal.ofReal_mul b8.le,mul_assoc] at a8;rw [mul_comm _ (ENNReal.ofReal (L ^ d))] at a8;exact (ENNReal.mul_right_inj (ofReal_pos.mpr b8).ne' ofReal_ne_top).mp a8
 have b4:MPr h6 (nB.restrict h8) (ENNReal.ofReal (L ^ d) • nL) :=
  ⟨a2,a9⟩
 ext1 ξ;let a0:ℂ:=((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)
 have hmem_η:MemLp (h8.indicator (fun q=>a0*ξ (h6 q))) 2 nB := by
  have e7:AEStronglyMeasurable (fun q=>a0*ξ (h6 q)) (nB.restrict h8) :=
   (((Lp.aestronglyMeasurable ξ).const_mul a0).smul_measure _).comp_measurePreserving b4
  refine ⟨(aestronglyMeasurable_indicator_iff a3).mpr e7,?_⟩
  rw [eLpNorm_indicator_eq_eLpNorm_restrict a3]
  have h1:=eLpNorm_comp_measurePreserving (p:=2)
   (((Lp.aestronglyMeasurable ξ).const_mul a0).smul_measure _) b4
  change eLpNorm (fun q=>a0*ξ (h6 q)) 2 (nB.restrict h8) < ⊤
  rw [show (fun q=>a0*ξ (h6 q))=(fun z=>a0*ξ z) ∘ h6 from rfl,h1,
   eLpNorm_smul_measure_of_ne_zero (ofReal_pos.mpr b8).ne',
   show (fun z=>a0*ξ z)=a0 • ⇑ξ from rfl,eLpNorm_const_smul]
  exact mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ofReal_ne_top)
   (mul_lt_top (by simp) (Lp.eLpNorm_lt_top ξ))
 let η:Lp ℂ 2 nB:=hmem_η.toLp _
 have hVη_eq:z9 d μ X0 r hr hΦ hU η=q5 d μ hFr X0 r hr hΦ hU ξ := by
  apply Lp.ext
  have a4:=w7 hr hΦ a1
  let h7:Ω × (Fin d -> ℝ) -> X0 × (Fin d -> ℝ) :=
   fun p=>((iF p.1).1,p.2+(iF p.1).2.1)
  have a5:Mbl h7 :=
   (measurable_fst.comp (a4.comp measurable_fst)).prodMk
    (measurable_snd.add (measurable_subtype_coe.comp (measurable_snd.comp (a4.comp measurable_fst))))
  have b7:(nM.restrict (U0 ×ˢ Set.univ)).map h7=ENNReal.ofReal (L ^ d) • nB := by
   rw [<- c5.map_eq,map_map a5 c5.measurable]
   have b9:h7 ∘ z7 d X0 L=Prod.fst:=funext fun ⟨⟨x,u⟩,⟨b,hb⟩⟩=>by
    have h1:z6 d X0 r hr a1 (b +ᵥ (x:Ω))=(x,⟨b,b3 hb⟩) :=
     z2 hr hΦ a1 (x,⟨b,b3 hb⟩)
    dsimp only [Function.comp_apply,h7,z7,iF];rw [h1,sub_add_cancel]
   rw [b9,Measure.map_fst_prod,d1]
  have d4:MPr h7 (nM.restrict (U0 ×ˢ Set.univ)) (ENNReal.ofReal (L ^ d) • nB) :=
   ⟨a5,b7⟩
  have hη_sc:(η:X0 × (Fin d -> ℝ) -> ℂ) =ᵐ[ENNReal.ofReal (L ^ d) • nB]
    h8.indicator (fun q=>a0*ξ (h6 q)) := by
   change ∀ᵐ q ∂(ENNReal.ofReal (L ^ d) • nB),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul,ae_iff.mp hmem_η.coeFn_toLp,mul_zero]
  have hη_pull:=d4.quasiMeasurePreserving.ae_eq_comp hη_sc
  have hη_ae:∀ᵐ p ∂nM,p.1 ∈ U0 →
    η (h7 p)=h8.indicator (fun q=>a0*ξ (h6 q)) (h7 p) := by
   rw [ae_iff];have h0:=ae_iff.mp hη_pull;rw [restrict_apply' (d9.prod mSU)] at h0
   refine measure_mono_null (fun p hp=>?_) h0
   simp only [mem_ofPred_eq,Classical.not_imp] at hp;exact ⟨hp.2,⟨hp.1,trivial⟩⟩
  filter_upwards [q10 hr hΦ hU η,w8 hFr hr hΦ hU ξ,hη_ae] with p h1 h2 h3
  rw [h1,h2]
  by_cases c0:p.1 ∈ U0
  · have hp1':p ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ)):=⟨c0,trivial⟩;rw [iOM hp1'];change a0*η (h7 p)=_;rw [h3 c0];rcases c0 with ⟨⟨x,b⟩,⟨_,hbB⟩,hpEq⟩
    have c1:iF p.1=(x,b) := by rw [<- hpEq];exact z2 hr hΦ a1 (x,b)
    have c2:h7 p=(x,p.2+b.1) := by simp [h7,c1]
    have b6:(p.2+b.1) +ᵥ (x:Ω)=p.2 +ᵥ p.1 := by
     rw [add_vadd];exact congrArg (p.2 +ᵥ ·) hpEq
    have d0:p.1 ∈ v7 d X0 r := by
     refine mem_iUnion.mpr ⟨0,?_⟩
     simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ p.1 ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(x,b),hpEq⟩
    have c6:(z4 d X0 r (h9 (h7 p))).1=p.2 +ᵥ p.1 := by rw [c2];dsimp only [h9,z4];rw [if_pos (a7 x)];exact b6
    have d5:(z4 d X0 r p).1=p.2 +ᵥ p.1 := by dsimp only [z4];rw [if_pos d0]
    have b0:h7 p ∈ h8 ↔ p ∈ q9 d X0 r := by
     have e0:=j3 (X0:=X0) hr p;dsimp only at e0;rw [e0]
     simp only [h8,mPI,mem_prod,mem_univ,and_true,c6,
      show p.1 ∈ flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {c:openCube d r | c.1 ∈ q3 d (r / 3)}) from
       ⟨(x,b),⟨trivial,hbB⟩,hpEq⟩,true_and]
     rfl
    by_cases b5:p ∈ q9 d X0 r
    · rw [iOM (b0.mpr b5),iOM b5]
      have c3:h6 (h7 p)=q7 d X0 r hr a1 p := by
       dsimp only [h6,q7];rw [c6,c2,d5];change ((x,p.2+↑b).1,(iF (p.2 +ᵥ p.1)).1)=((iF p.1).1,(iF (p.2 +ᵥ p.1)).1);rw [c1]
      rw [c3,<- mul_assoc];congr 1;dsimp only [a0];rw [<- mul_inv,<- Complex.ofReal_mul,Real.mul_self_sqrt b8.le]
    · rw [iNM (mt b0.mp b5),iNM b5,mul_zero]
  · have hp1':p ∉ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ)):=fun h=>c0 h.1
    have b5:p ∉ q9 d X0 r:=fun h=>c0 ((j3 hr p).mp h).1
    rw [iNM hp1',iNM b5]
 change cornerProj d μ X0 r hr hΦ hU (q5 d μ hFr X0 r hr hΦ hU ξ)=q5 d μ hFr X0 r hr hΦ hU ξ;rw [<- hVη_eq];exact q56 hr hΦ hU η
private lemma q30 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):(q15 d μ X0 r hr hΦ hU).comp (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap := by
 obtain ⟨D⟩:=w2 (d:=d) (μ:=μ) (X0:=X0) hFr hr hΦ
  (q0 hU)
 let F:=q12 d μ X0 r hr hΦ hU;let q:=cornerProj d μ X0 r hr hΦ hU;let W0:=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap;let S:=v2 hr hΦ D;have h6:F.comp W0=W0.comp S:=q50 hFr hr hΦ hU D;have h7:q.comp W0=W0:=v8 hFr hr hΦ hU;have h8:S*S=1:=q32 hr hΦ D;ext1 ξ;change F (q (F (W0 ξ)))=W0 ξ
 have h1:F (W0 ξ)=W0 (S ξ):=congrArg (fun A:_ →L[ℂ] _=>A ξ) h6
 have h2:q (W0 (S ξ))=W0 (S ξ):=congrArg (fun A:_ →L[ℂ] _=>A (S ξ)) h7
 have h3:F (W0 (S ξ))=W0 (S (S ξ)):=congrArg (fun A:_ →L[ℂ] _=>A (S ξ)) h6
 have h4:S (S ξ)=ξ:=congrArg (fun A:_ →L[ℂ] _=>A ξ) h8
 rw [h1,h2,h3,h4]
private lemma q18 [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0)
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (D:k8 d μ X0 r hr hΦ) (n:ℕ)
  {An:Set X0} (hAn_meas:MSt An) (hAn_sub:An ⊆ D.E n) :
  let L:ℝ:=r / 3
  let B0:=q3 d L
  let m0:=transverseMeasure (d:=d) μ X0 r
  let nM:=μ.prod (volume:Measure (Fin d -> ℝ))
  let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)
  let hX0:=q0 hU
  let GAn:Set (X0 × X0):=(fun x:X0=>(x,D.φ n x)) '' An
  let mapN:X0 × (B0 × B0) -> Ω × (Fin d -> ℝ) :=
   fun q=>(q.2.1.1 +ᵥ (q.1:Ω),D.τ n q.1+q.2.2.1 - q.2.1.1)
  MPr mapN
   ((m0.restrict An).prod (vB.prod vB))
   (nM.restrict (q9 d X0 r ∩ q7 d X0 r hr hX0 ⁻¹' GAn)) := by
 classical
 intro L B0 m0 nM vB hX0 GAn mapN
 have b8:0 < L := by positivity
 have c6:L <= r := by dsimp only [L];linarith
 have b9:MSt B0:=q6 d L;have h9:B0 ⊆ openCube d r:=q4 b8 c6;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have c7:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe b9
 have d6:vB Set.univ=ENNReal.ofReal (L ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun t ht=>c7.measurableSet_image.mpr ht) _ mSU,
   image_univ,Subtype.range_coe,j5 b8]
 haveI:IsFiniteMeasure vB:=⟨by rw [d6];exact ofReal_lt_top⟩
 have b0:Mbl (fun p:X0 × B0=>p.2.1 +ᵥ (p.1:Ω)) := by
  have:(fun p:X0 × B0=>p.2.1 +ᵥ (p.1:Ω)) =
    flowBoxMap (d:=d) X0 r ∘ fun p:X0 × B0=>(p.1,⟨p.2.1,h9 p.2.2⟩):=rfl
  rw [this];exact hΦ.measurable.comp (measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk))
 have h6:Mbl mapN :=
  (b0.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
   (((D.hτ_meas n).comp measurable_fst |>.add (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))).sub (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)))
 have a5:MSt GAn := by
  have d7:GAn=(An ×ˢ Set.univ) ∩ ((fun p:X0 × X0=>(D.φ n p.1,p.2)) ⁻¹' Set.diagonal X0) := by
   ext ⟨x,y⟩;simp only [GAn,mem_image,mem_inter_iff,mem_prod,mem_univ,and_true,mPI,Set.mem_diagonal_iff]
   exact ⟨fun ⟨z,hz,hEq⟩=>by cases hEq;exact ⟨hz,rfl⟩,
    fun ⟨hx,hy⟩=>⟨x,hx,Prod.ext rfl hy⟩⟩
  rw [d7]
  exact (hAn_meas.prod mSU).inter
   ((q8 X0).preimage (((D.hφ_meas n).comp measurable_fst).prodMk measurable_snd))
 have c0:=j9 (μ:=μ) hr hΦ b8 c6
 refine ⟨h6,Measure.ext fun s hs=>?_⟩
 rw [map_apply h6 hs,Measure.restrict_apply hs]
 have c3:s ∩ (q9 d X0 r ∩ q7 d X0 r hr hX0 ⁻¹' GAn) ⊆ U0 ×ˢ Set.univ :=
  fun p hp=>⟨((j3 hr p).mp hp.2.1).1,trivial⟩
 let a0:=s ∩ (q9 d X0 r ∩ q7 d X0 r hr hX0 ⁻¹' GAn)
 have h7:MSt a0 :=
  hs.inter ((z8 hr hΦ hU).inter (a5.preimage (k6 hr hΦ hU hX0)))
 have c9:nM a0=(nM.restrict (U0 ×ˢ Set.univ)) a0 := by rw [Measure.restrict_apply h7,Set.inter_eq_left.mpr c3]
 rw [c9,<- c0.map_eq,map_apply c0.measurable h7];let T:=z7 d X0 L ⁻¹' a0;have a1:MSt T:=h7.preimage c0.measurable
 have d0:((m0.restrict An).prod (vB.prod vB)) (mapN ⁻¹' s) =
   ∫⁻ x:X0,An.indicator (fun x=>∫⁻ b':B0,
    vB (fun b:B0=>(x,b,b') ∈ mapN ⁻¹' s) ∂vB) x ∂m0 := by
  rw [prod_apply (hs.preimage h6),lintegral_indicator hAn_meas]
  refine lintegral_congr fun x=>?_
  rw [Measure.prod_apply_symm ((hs.preimage h6).preimage measurable_prodMk_left)];rfl
 have d1:((m0.prod (volume:Measure (Fin d -> ℝ))).prod vB) T =
   ∫⁻ x:X0,∫⁻ u:Fin d -> ℝ,vB (Prod.mk (x,u) ⁻¹' T) ∂volume ∂m0 := by
  rw [prod_apply a1,lintegral_prod _ (measurable_measure_prodMk_left a1).aemeasurable]
 rw [d0,d1]
 refine lintegral_congr fun x=>?_
 by_cases hx:x ∈ An
 · rw [iOM hx];have c8:x ∈ D.E n:=hAn_sub hx
   have a3:∀ (u:Fin d -> ℝ) (b:B0),
     ((x,u),b) ∈ T ↔ ∃ b':B0,u=D.τ n x+b'.1 /\ mapN (x,b,b') ∈ s:=fun u b=>by
    have d8:b.1 +ᵥ (x:Ω) ∈ U0:=⟨(x,⟨b.1,h9 b.2⟩),⟨trivial,b.2⟩,rfl⟩
    have d2:b.1 +ᵥ (x:Ω) ∈ v7 d X0 r := by
     refine mem_iUnion.mpr ⟨0,?_⟩
     simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ (b.1 +ᵥ (x:Ω)) ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(x,⟨b.1,h9 b.2⟩),rfl⟩
    have c1:(u - b.1) +ᵥ (b.1 +ᵥ (x:Ω))=u +ᵥ (x:Ω) := by rw [<- add_vadd,sub_add_cancel]
    have a4:z6 d X0 r hr hX0 (b.1 +ᵥ (x:Ω))=(x,⟨b.1,h9 b.2⟩) :=
     z2 hr hΦ hX0 (x,⟨b.1,h9 b.2⟩)
    have d3:q7 d X0 r hr hX0 (b.1 +ᵥ (x:Ω),u - b.1) =
      (x,(z6 d X0 r hr hX0 (u +ᵥ (x:Ω))).1) := by
     dsimp only [q7,z4];rw [if_pos d2];dsimp only;rw [a4,c1]
    have hmemU₀':b.1 +ᵥ (x:Ω) ∈ flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {c:openCube d r | c.1 ∈ q3 d (r / 3)}) :=
     d8
    simp only [T,a0,mPI,mem_inter_iff,j3 hr,z7,hmemU₀',true_and,c1,d3]
    constructor
    · rintro ⟨hs_in,⟨⟨y,b'⟩,⟨_,hb'B⟩,hyb⟩,⟨z,hzA,hEqG⟩⟩
      have a2:z6 d X0 r hr hX0 (u +ᵥ (x:Ω))=(y,b') := by rw [<- hyb];exact z2 hr hΦ hX0 (y,b')
      rw [a2] at hEqG;have c2:z=x:=congrArg Prod.fst hEqG;subst c2;have d4:D.φ n z=y:=congrArg Prod.snd hEqG;have d5:D.τ n z +ᵥ (z:Ω)=(y:Ω):=d4 ▸ (D.hEF n z c8).2.2
      have c4:(u - D.τ n z) +ᵥ (y:Ω)=b'.1 +ᵥ (y:Ω) := by
       conv_lhs=>rw [<- d5,<- add_vadd,sub_add_cancel]
       exact hyb.symm
      have c5:((u - D.τ n z) - b'.1) +ᵥ (y:Ω)=(y:Ω) := by rw [sub_eq_add_neg,add_comm,add_vadd,c4,neg_vadd_vadd]
      have a8:u=D.τ n z+b'.1 := by
       have h1:=sub_eq_zero.mp (hFr _ _ c5);ext i
       have hi:=congrArg (fun f:Fin d -> ℝ=>f i) h1
       simp only [Pi.sub_apply,Pi.zero_apply] at hi;simp only [Pi.add_apply];linarith
      refine ⟨⟨b'.1,hb'B⟩,a8,?_⟩
      dsimp only [mapN];rwa [<- a8]
    · rintro ⟨b',rfl,hms⟩
      have a9:flowBoxMap (d:=d) X0 r (D.φ n x,⟨b'.1,h9 b'.2⟩)=(D.τ n x+b'.1) +ᵥ (x:Ω) := by
       change b'.1 +ᵥ (D.φ n x:Ω)=(D.τ n x+b'.1) +ᵥ (x:Ω);rw [<- (D.hEF n x c8).2.2,<- add_vadd,add_comm]
      have a2:z6 d X0 r hr hX0 ((D.τ n x+b'.1) +ᵥ (x:Ω))=(D.φ n x,⟨b'.1,h9 b'.2⟩) := by rw [<- a9];exact z2 hr hΦ hX0 _
      refine ⟨hms,⟨(D.φ n x,⟨b'.1,h9 b'.2⟩),⟨trivial,b'.2⟩,a9⟩,?_⟩
      rw [a2];exact ⟨x,hx,rfl⟩
   have h8:Mbl (fun b':B0=>D.τ n x+b'.1) :=
    (measurable_const_add (D.τ n x)).comp mSC
   have a6:vB.map (fun b':B0=>D.τ n x+b'.1) =
     (volume:Measure (Fin d -> ℝ)).restrict ((fun u=>u - D.τ n x) ⁻¹' B0) := by
    refine Measure.ext fun t ht=>?_
    rw [map_apply h8 ht,Measure.restrict_apply ht,comap_apply Subtype.val Subtype.val_injective
      (fun w hw=>c7.measurableSet_image.mpr hw) _ (ht.preimage h8)]
    have b3:=measurePreserving_add_left (volume:Measure (Fin d -> ℝ)) (D.τ n x);have h1:=b3.measure_preimage (ht.inter (b9.preimage (measurable_sub_const (D.τ n x)))).nullMeasurableSet;rw [<- h1];congr 1;ext b;simp only [mem_image,mPI,mem_inter_iff,Subtype.exists]
    exact ⟨fun ⟨b',hb',ht',hEq⟩=>by subst hEq;exact ⟨ht',by simpa using hb'⟩,
     fun ⟨ht',hb'⟩=>⟨b,by simpa using hb',ht',rfl⟩⟩
   have b4:Mbl (fun u:Fin d -> ℝ=>vB (Prod.mk (x,u) ⁻¹' T)) :=
    (measurable_measure_prodMk_left a1).comp measurable_prodMk_left
   have b5:∀ u:Fin d -> ℝ,u - D.τ n x ∉ B0 -> vB (Prod.mk (x,u) ⁻¹' T)=0:=fun u hu=>by
    have a7:Prod.mk (x,u) ⁻¹' T=∅ := by
     ext b;simp only [mPI,Set.mem_empty_iff_false,iff_false];intro hmem;rcases (a3 u b).mp hmem with ⟨b',rfl,_⟩
     exact hu (by simpa using b'.2)
    rw [a7,measure_empty]
   have b6:(∫⁻ b':B0,vB {b:B0 | mapN (x,b,b') ∈ s} ∂vB) =
     ∫⁻ b':B0,vB (Prod.mk (x,D.τ n x+b'.1) ⁻¹' T) ∂vB := by
    refine lintegral_congr fun b'=>?_
    congr 1;ext b;simp only [mem_setOf_eq,mPI,a3]
    exact ⟨fun h=>⟨b',rfl,h⟩,fun ⟨b'',hEq,h⟩=>by
     have:b''=b':=Subtype.ext (add_left_cancel hEq).symm
     rwa [<- this]⟩
   calc
     ∫⁻ b':B0,vB {b:B0 | mapN (x,b,b') ∈ s} ∂vB
        =∫⁻ b':B0,vB (Prod.mk (x,D.τ n x+b'.1) ⁻¹' T) ∂vB:=b6
     _=∫⁻ u:Fin d -> ℝ,vB (Prod.mk (x,u) ⁻¹' T) ∂(vB.map (fun b':B0=>D.τ n x+b'.1)) :=
           (lintegral_map b4 h8).symm
     _=∫⁻ u in (fun u=>u - D.τ n x) ⁻¹' B0,vB (Prod.mk (x,u) ⁻¹' T) ∂volume := by rw [a6]
     _=∫⁻ u:Fin d -> ℝ,vB (Prod.mk (x,u) ⁻¹' T) ∂volume := by
           rw [<- lintegral_indicator (b9.preimage (measurable_sub_const (D.τ n x)))]
           refine lintegral_congr fun u=>?_
           by_cases hu:u ∈ (fun u=>u - D.τ n x) ⁻¹' B0
           · exact iOM hu _
           · rw [iNM hu,b5 u hu]
 · rw [iNM hx]
   have b7:∀ u:Fin d -> ℝ,vB (Prod.mk (x,u) ⁻¹' T)=0:=fun u=>by
    have a7:Prod.mk (x,u) ⁻¹' T=∅ := by
     ext b;simp only [mPI,Set.mem_empty_iff_false,iff_false];rintro ⟨_,_,⟨z,hzA,hEqG⟩⟩
     have a4:z6 d X0 r hr hX0 (b.1 +ᵥ (x:Ω))=(x,⟨b.1,h9 b.2⟩) :=
      z2 hr hΦ hX0 (x,⟨b.1,h9 b.2⟩)
     have h1:(q7 d X0 r hr hX0 (z7 d X0 L ((x,u),b))).1=x := by dsimp only [q7,z7];rw [a4]
     have c2:z=x:=(congrArg Prod.fst hEqG).trans h1;exact hx (c2 ▸ hzA)
    rw [a7,measure_empty]
   simp_rw [b7,lintegral_zero]
private lemma q88 [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0)
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) :
  let W0:=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap
  W0.comp (adjoint W0) =
   cornerProj d μ X0 r hr hΦ hU*q15 d μ X0 r hr hΦ hU := by
 classical
 intro W0;let L:ℝ:=r / 3
 have e3:0 < L := by positivity
 have l9:L <= r := by dsimp only [L];linarith
 have b5:0 < L ^ d:=pow_pos e3 d;have b9:0 < Real.sqrt (L ^ d):=Real.sqrt_pos.mpr b5;let B0:=q3 d L;have m1:MSt B0:=q6 d L;have a9:B0 ⊆ openCube d r:=q4 e3 l9;let U0:Set Ω:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0});have h8:Nonempty X0:=q0 hU;let m0:=transverseMeasure (d:=d) μ X0 r;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nB:=m0.prod (volume:Measure (Fin d -> ℝ));let nL:=transversalLeftMeasure d μ X0 r hr hΦ;let vB:=(volume:Measure (Fin d -> ℝ)).comap (Subtype.val:B0 -> Fin d -> ℝ)
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have m2:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe m1
 have e4:vB Set.univ=ENNReal.ofReal (L ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective
   (fun t ht=>m2.measurableSet_image.mpr ht) _ mSU,
   image_univ,Subtype.range_coe,j5 e3]
 haveI:IsFiniteMeasure vB:=⟨by rw [e4];exact ofReal_lt_top⟩
 let q:=cornerProj d μ X0 r hr hΦ hU;let q':=q15 d μ X0 r hr hΦ hU;let F:=q12 d μ X0 r hr hΦ hU;let V:=z9 d μ X0 r hr hΦ hU;have l0:q ∈ transformationGroupVN d μ:=q49 hr hΦ hU;have l3:q' ∈ (transformationGroupVN d μ).commutant:=q19 hr hΦ hU l0;have a1:q*q'=q'*q:=mem_commutant_iff.mp l3 q l0;have a6:IsStarProjection q:=k1 hr hΦ hU;have a5:IsStarProjection q':=(q37 hr hΦ hU).2.1
 have c0:IsStarProjection (q*q') := by
  refine ⟨?_,?_⟩
  · change (q*q')*(q*q')=q*q'
    calc
      (q*q')*(q*q')=q*(q'*q)*q' := by noncomm_ring
      _=(q*q)*(q'*q') := by rw [<- a1];noncomm_ring
      _=q*q' := by rw [show q*q=q from a6.isIdempotentElem,
          show q'*q'=q' from a5.isIdempotentElem]
  · change star (q*q')=q*q';rw [star_mul,a5.isSelfAdjoint.star_eq,a6.isSelfAdjoint.star_eq,<- a1]
 let Wa:=adjoint W0
 have m3:Wa.comp W0=1 := by
  refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun v=>?_
  change ⟪Wa (W0 u),v⟫_ℂ=⟪u,v⟫_ℂ;rw [aIL];exact (q5 d μ hFr X0 r hr hΦ hU).inner_map_map u v
 have l1:q.comp W0=W0:=v8 hFr hr hΦ hU;have e5:q'.comp W0=W0:=q30 hFr hr hΦ hU;let a0:=q*q' - W0.comp Wa
 suffices hD0:a0=0 by exact (sub_eq_zero.mp hD0).symm
 ext1 u;let η:Lp ℂ 2 nM:=a0 u;change η=0
 have hqη:q η=η := by
  have h1:q*a0=a0 := by
   ext1 v;change q (q (q' v) - W0 (Wa v))=q (q' v) - W0 (Wa v)
   rw [map_sub,show q (q (q' v))=q (q' v) from congrArg (fun A:_ →L[ℂ] _=>A (q' v)) a6.isIdempotentElem,
    show q (W0 (Wa v))=W0 (Wa v) from congrArg (fun A:_ →L[ℂ] _=>A (Wa v)) l1]
  exact congrArg (fun A:_ →L[ℂ] _=>A u) h1
 have m4η:q' η=η := by
  have h1:q'*a0=a0 := by
   ext1 v;change q' (q (q' v) - W0 (Wa v))=q (q' v) - W0 (Wa v)
   have h1':q' (q (q' v))=q (q' v) := by
    have:q'*(q*q')=q*q' := by rw [<- mul_assoc,<- a1,mul_assoc,show q'*q'=q' from a5.isIdempotentElem]
    exact congrArg (fun A:_ →L[ℂ] _=>A v) this
   rw [map_sub,h1',show q' (W0 (Wa v))=W0 (Wa v) from congrArg (fun A:_ →L[ℂ] _=>A (Wa v)) e5]
  exact congrArg (fun A:_ →L[ℂ] _=>A u) h1
 have hWstarη:Wa η=0 := by
  apply ext_inner_left ℂ
  intro v;rw [aIR,inner_zero_right];change ⟪W0 v,q (q' u) - W0 (Wa u)⟫_ℂ=0;rw [inner_sub_right]
  have h1:⟪W0 v,q (q' u)⟫_ℂ=⟪W0 v,u⟫_ℂ := by
   have f7:(q*q') (W0 v)=W0 v := by
    change q (q' (W0 v))=W0 v
    have h1':q' (W0 v)=W0 v:=congrArg (fun A:_ →L[ℂ] _=>A v) e5
    have h2':q (W0 v)=W0 v:=congrArg (fun A:_ →L[ℂ] _=>A v) l1
    rw [h1',h2']
   calc
     ⟪W0 v,(q*q') u⟫_ℂ=⟪star (q*q') (W0 v),u⟫_ℂ := by rw [sEA,aIL]
     _=⟪(q*q') (W0 v),u⟫_ℂ := by rw [c0.isSelfAdjoint.star_eq]
     _=⟪W0 v,u⟫_ℂ := by rw [f7]
  have h2:⟪W0 v,W0 (Wa u)⟫_ℂ=⟪W0 v,u⟫_ℂ := by
   calc
     ⟪W0 v,W0 (Wa u)⟫_ℂ=⟪v,Wa u⟫_ℂ:=(q5 d μ hFr X0 r hr hΦ hU).inner_map_map v (Wa u)
     _=⟪W0 v,u⟫_ℂ:=aIR W0 v u
  rw [h1,h2,sub_self]
 let ξ:Lp ℂ 2 nB:=adjoint V.toContinuousLinearMap η;have hη_V:V ξ=η:=hqη;let ξ':Lp ℂ 2 nB:=adjoint V.toContinuousLinearMap (F η)
 have hFη_V:V ξ'=F η := by
  have m5:F*F=1:=q27 hr hΦ hU;change q (F η)=F η
  have h1:q*F=F*q' := by
   dsimp only [q',q15]
   calc
     q*F=(F*F)*q*F := by rw [m5,one_mul]
     _=F*(F*q*F) := by noncomm_ring
  calc
    q (F η)=(q*F) η:=rfl
    _=F (q' η):=congrArg (fun A:_ →L[ℂ] _=>A η) h1
    _=F η := by rw [m4η]
 have hη_out:∀ᵐ p ∂nM,p ∉ q9 d X0 r -> η p=0 := by
  have h1:=q14 hr hΦ hU ξ;have h2:=q14 hr hΦ hU ξ';have c7:=w3 (d:=d) (μ:=μ) hr hΦ hU
  have d6:=c7.quasiMeasurePreserving.ae_eq_comp
   (show (fun p:Ω × (Fin d -> ℝ)=>if p.1 ∉ U0 then (V ξ') p else 0) =ᵐ[nM] 0 by
    filter_upwards [h2] with p hp;by_cases h:p.1 ∉ U0
    · rw [if_pos h];exact hp (by simpa [U0,B0,L] using h)
    · rw [if_neg h];rfl)
  have hFF_η:F (F η)=η:=congrArg (fun A:_ →L[ℂ] _=>A η) (q27 hr hΦ hU)
  have a2:=v1 hr hΦ hU (F η);rw [hFF_η,<- hFη_V] at a2;rw [hη_V] at h1
  filter_upwards [h1,d6,a2] with p hp1 hp2 hp3 hnot
  dsimp only [Function.comp_apply] at hp2
  by_cases hpu:p.1 ∈ U0
  · have d7:(z4 d X0 r p).1 ∉ U0:=fun h=>hnot ⟨⟨hpu,trivial⟩,⟨h,trivial⟩⟩
    rw [if_pos d7] at hp2;rw [hp3];exact hp2
  · exact hp1 (by simpa [U0,B0,L] using hpu)
 obtain ⟨D⟩:=w2 (d:=d) (μ:=μ) (X0:=X0) hFr hr hΦ h8
 have b3:∀ n:ℕ,
   let Gn:Set (X0 × X0):=(fun x:X0=>(x,D.φ n x)) '' D.E n
   ∀ᵐ p ∂(nM.restrict (q9 d X0 r ∩ q7 d X0 r hr h8 ⁻¹' Gn)),η p=0 := by
  intro n Gn;let ρ:=(m0.restrict (D.E n)).prod (vB.prod vB)
  let h6:X0 × (B0 × B0) -> Ω × (Fin d -> ℝ) :=
   fun q=>(q.2.1.1 +ᵥ (q.1:Ω),D.τ n q.1+q.2.2.1 - q.2.1.1)
  have a7:=q18 hFr hr hΦ hU D n (D.hE_meas n) Set.Subset.rfl
  have a4:Measure.QuasiMeasurePreserving h6 ρ nM :=
   ⟨a7.measurable,a7.map_eq ▸ restrict_le_self.absolutelyContinuous⟩
  have hη_mem_ρ:MemLp (fun q=>η (h6 q)) 2 ρ := by
   have h1:MemLp η 2 (ρ.map h6) :=
    (Lp.memLp η).mono_measure (a7.map_eq ▸ restrict_le_self)
   exact h1.comp_of_map a7.measurable.aemeasurable
  have hη_int_ρ:Integrable (fun q=>η (h6 q)) ρ:=hη_mem_ρ.integrable one_le_two
  let h7:ℂ:=((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)
  have l4:h7 ≠ 0 := by dsimp only [h7];simp [b9.ne']
  have f8:∀ᵐ q ∂ρ,q.1 ∈ D.E n := by
   rw [ae_iff]
   have h0:ρ ((D.E n)ᶜ ×ˢ Set.univ)=0 := by rw [prod_prod,Measure.restrict_apply (D.hE_meas n).compl,Set.compl_inter_self,measure_empty,zero_mul]
   exact measure_mono_null (fun q (hq:¬ q.1 ∈ D.E n)=>(⟨hq,trivial⟩:q ∈ (D.E n)ᶜ ×ˢ Set.univ)) h0
  have hη_left:(fun q=>η (h6 q)) =ᵐ[ρ] fun q=>h7*ξ (q.1,D.τ n q.1+q.2.2.1) := by
   have h1:=a4.ae_eq_comp (q10 hr hΦ hU ξ);rw [hη_V] at h1
   filter_upwards [h1] with ⟨x,⟨b,hb⟩,⟨b',hb'⟩⟩ hp
   dsimp only [Function.comp_apply,h6] at hp ⊢
   have e6:(b +ᵥ (x:Ω),D.τ n x+b' - b) ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ)) :=
    ⟨⟨(x,⟨b,a9 hb⟩),⟨trivial,hb⟩,rfl⟩,trivial⟩
   rw [hp,iOM e6]
   have f9:z6 d X0 r hr h8 (b +ᵥ (x:Ω))=(x,⟨b,a9 hb⟩) :=
    z2 hr hΦ h8 (x,⟨b,a9 hb⟩)
   rw [f9];congr 2;exact Prod.ext rfl (by ext i;simp)
  have hη_right:(fun q=>η (h6 q)) =ᵐ[ρ] fun q=>h7*ξ' (D.φ n q.1,-D.τ n q.1+q.2.1.1) := by
   have hFF_η:F (F η)=η:=congrArg (fun A:_ →L[ℂ] _=>A η) (q27 hr hΦ hU)
   have a2:=v1 hr hΦ hU (F η);rw [hFF_η,<- hFη_V] at a2;have h1:=a4.ae_eq_comp a2
   have h2:=((w3 (d:=d) (μ:=μ) hr hΦ hU).quasiMeasurePreserving.comp a4).ae_eq_comp
    (q10 hr hΦ hU ξ')
   filter_upwards [h1,h2,f8] with ⟨x,⟨b,hb⟩,⟨b',hb'⟩⟩ hp1 hp2 hxE
   dsimp only [Function.comp_apply,h6] at hp1 hp2 ⊢
   have d8:b +ᵥ (x:Ω) ∈ v7 d X0 r := by
    refine mem_iUnion.mpr ⟨0,?_⟩
    simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ (b +ᵥ (x:Ω)) ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(x,⟨b,a9 hb⟩),rfl⟩
   have e7:z4 d X0 r (b +ᵥ (x:Ω),D.τ n x+b' - b) =
     (b' +ᵥ (D.φ n x:Ω),-(D.τ n x+b' - b)) := by
    dsimp only [z4];rw [if_pos d8]
    refine Prod.ext ?_ rfl
    rw [<- (D.hEF n x hxE).2.2,<- add_vadd,<- add_vadd];congr 1;abel
   rw [hp1,hp2,e7]
   have e6:(b' +ᵥ (D.φ n x:Ω),-(D.τ n x+b' - b)) ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ)) :=
    ⟨⟨(D.φ n x,⟨b',a9 hb'⟩),⟨trivial,hb'⟩,rfl⟩,trivial⟩
   rw [iOM e6]
   have g0:z6 d X0 r hr h8 (b' +ᵥ (D.φ n x:Ω))=(D.φ n x,⟨b',a9 hb'⟩) :=
    z2 hr hΦ h8 (D.φ n x,⟨b',a9 hb'⟩)
   rw [g0];congr 2;exact Prod.ext rfl (by ext i;simp;ring)
  have hη_int_prod:Integrable (fun x:X0=>∫ p:B0 × B0,η (h6 (x,p)) ∂(vB.prod vB))
    (m0.restrict (D.E n)):=hη_int_ρ.integral_prod_left
  have c1:∀ᵐ x ∂(m0.restrict (D.E n)),
    ∫ p:B0 × B0,η (h6 (x,p)) ∂(vB.prod vB)=0 := by
   refine hη_int_prod.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _=>?_
   let An:=A ∩ D.E n;have b0:MSt An:=hA.inter (D.hE_meas n)
   let GAn:Set (X0 × X0):=(fun x:X0=>(x,D.φ n x)) '' An
   have h9:MSt GAn := by
    have e8:GAn=(An ×ˢ Set.univ) ∩ ((fun p:X0 × X0=>(D.φ n p.1,p.2)) ⁻¹' Set.diagonal X0) := by
     ext ⟨x,y⟩;simp only [GAn,mem_image,mem_inter_iff,mem_prod,mem_univ,and_true,mPI,Set.mem_diagonal_iff]
     exact ⟨fun ⟨z,hz,hEq⟩=>by cases hEq;exact ⟨hz,rfl⟩,
      fun ⟨hx,hy⟩=>⟨x,hx,Prod.ext rfl hy⟩⟩
    rw [e8]
    exact (b0.prod mSU).inter
     ((q8 X0).preimage (((D.hφ_meas n).comp measurable_fst).prodMk measurable_snd))
   have c8:nL GAn ≠ ⊤ := by
    dsimp only [nL];rw [j7 hr hΦ D,Measure.sum_apply _ h9]
    have g3:∀ k:ℕ,(m0.restrict (D.E k)).map (fun x=>(x,D.φ k x)) GAn =
      if k=n then m0 An else 0:=fun k=>by
     have l2:Mbl (fun x:X0=>(x,D.φ k x)):=measurable_id.prodMk (D.hφ_meas k)
     rw [map_apply l2 h9,Measure.restrict_apply (h9.preimage l2)]
     by_cases hkn:k=n
     · subst hkn;rw [if_pos rfl];congr 1;ext x;simp only [mem_inter_iff,mPI,GAn,mem_image]
       exact ⟨fun ⟨⟨z,hz,hEq⟩,_⟩=>by cases hEq;exact hz,fun hx=>⟨⟨x,hx,rfl⟩,hx.2⟩⟩
     · rw [if_neg hkn]
       have l5:((fun x=>(x,D.φ k x)) ⁻¹' GAn) ∩ D.E k=∅ := by
        ext x;simp only [mem_inter_iff,mPI,GAn,mem_image,Set.mem_empty_iff_false,iff_false,not_and];rintro ⟨z,hz,hEq⟩ hxE;have m6:z=x:=congrArg Prod.fst hEq;subst m6;exact hkn (D.huniq n k z hz.2 hxE (congrArg Prod.snd hEq)).symm
       rw [l5,measure_empty]
    rw [tsum_congr g3,tsum_ite_eq];exact measure_ne_top m0 An
   let ζ:Lp ℂ 2 nL:=indicatorConstLp 2 h9 c8 (1:ℂ)
   have h0:⟪W0 ζ,η⟫_ℂ=0 := by
    calc
      ⟪W0 ζ,η⟫_ℂ=⟪ζ,Wa η⟫_ℂ:=(aIR W0 ζ η).symm
      _=0 := by rw [hWstarη,inner_zero_right]
   rw [L2.inner_def] at h0;have b6:=q18 hFr hr hΦ hU D n b0 inter_subset_right;have c9:=w8 hFr hr hΦ hU ζ
   have e9:MPr (q7 d X0 r hr h8) (nM.restrict (q9 d X0 r))
     (ENNReal.ofReal ((L ^ d) ^ 2) • nL) :=
    ⟨k6 hr hΦ hU h8,q29 hFr hr hΦ hU⟩
   have f0:(ζ:X0 × X0 -> ℂ) =ᵐ[ENNReal.ofReal ((L ^ d) ^ 2) • nL] GAn.indicator (fun _=>(1:ℂ)) := by
    change ∀ᵐ q ∂(ENNReal.ofReal ((L ^ d) ^ 2) • nL),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul,ae_iff.mp indicatorConstLp_coeFn,mul_zero]
   have d9:=e9.quasiMeasurePreserving.ae_eq_comp f0
   have d0:∀ᵐ p ∂nM,p ∈ q9 d X0 r →
     ζ (q7 d X0 r hr h8 p)=GAn.indicator (fun _=>(1:ℂ)) (q7 d X0 r hr h8 p) := by
    rw [ae_iff];have h1:=ae_iff.mp d9;rw [restrict_apply' (z8 hr hΦ hU)] at h1
    refine measure_mono_null (fun p hp=>?_) h1
    simp only [mem_ofPred_eq,Classical.not_imp] at hp;exact ⟨hp.2,hp.1⟩
   have c2:(∫ p in q9 d X0 r ∩ q7 d X0 r hr h8 ⁻¹' GAn,
     (((L ^ d:ℝ)⁻¹:ℂ)*η p) ∂nM)=0 := by
    rw [<- h0,<- integral_indicator ((z8 hr hΦ hU).inter (h9.preimage (k6 hr hΦ hU h8)))]
    refine integral_congr_ae ?_
    filter_upwards [c9,d0] with p hp1 hp2
    change (q9 d X0 r ∩ q7 d X0 r hr h8 ⁻¹' GAn).indicator (fun p=>(((L ^ d:ℝ)⁻¹:ℂ)*η p)) p =
     ⟪(q5 d μ hFr X0 r hr hΦ hU ζ) p,η p⟫_ℂ
    rw [hp1]
    by_cases hp:p ∈ q9 d X0 r ∩ q7 d X0 r hr h8 ⁻¹' GAn
    · rw [iOM hp,iOM hp.1,hp2 hp.1,
       iOM (mem_preimage.mp hp.2),mul_one]
      simp [RCLike.inner_apply,mul_comm,L,map_ofNat]
    · rw [iNM hp]
      by_cases hpD:p ∈ q9 d X0 r
      · have g4:q7 d X0 r hr h8 p ∉ GAn:=fun h=>hp ⟨hpD,h⟩
        rw [iOM hpD,hp2 hpD,iNM g4,mul_zero,inner_zero_left]
      · rw [iNM hpD,inner_zero_left]
   have hsm_η:AEStronglyMeasurable (fun p:Ω × (Fin d -> ℝ)=>(((L ^ d:ℝ)⁻¹:ℂ)*η p))
     (((m0.restrict An).prod (vB.prod vB)).map h6) := by
    rw [b6.map_eq];exact ((Lp.aestronglyMeasurable η).const_mul _).mono_measure restrict_le_self
   rw [<- b6.map_eq,integral_map b6.measurable.aemeasurable hsm_η,integral_const_mul] at c2
   have b7:(((L ^ d:ℝ)⁻¹:ℂ)) ≠ 0:=inv_ne_zero (by exact_mod_cast b5.ne')
   have g5:=(mul_eq_zero.mp c2).resolve_left b7;rw [restrict_restrict hA];have f3:A ∩ D.E n=An:=rfl
   rw [f3,<- integral_prod (fun q=>η (h6 q)) (hη_int_ρ.mono_measure (Measure.prod_mono (Measure.restrict_mono inter_subset_right le_rfl) le_rfl))]
   exact g5
  have hη_zero_ρ:∀ᵐ q ∂ρ,η (h6 q)=0 := by
   have a8:Integrable (fun q=>‖η (h6 q)‖) ρ:=hη_int_ρ.norm
   have b8:∫ q,‖η (h6 q)‖ ∂ρ=0 := by
    rw [integral_prod _ a8]
    have g6:∀ᵐ x ∂(m0.restrict (D.E n)),
      (∫ p:B0 × B0,‖η (h6 (x,p))‖ ∂(vB.prod vB))=0 := by
     have f4:∀ᵐ x ∂(m0.restrict (D.E n)),
       ∀ᵐ p ∂(vB.prod vB),η (h6 (x,p))=h7*ξ (x,D.τ n x+p.2.1) ∧
        η (h6 (x,p))=h7*ξ' (D.φ n x,-D.τ n x+p.1.1) := by
      have g7:∀ᵐ q ∂ρ,
        η (h6 q)=h7*ξ (q.1,D.τ n q.1+q.2.2.1) ∧
        η (h6 q)=h7*ξ' (D.φ n q.1,-D.τ n q.1+q.2.1.1) := by
       filter_upwards [hη_left,hη_right] with q h1 h2;exact ⟨h1,h2⟩
      exact Measure.ae_ae_of_ae_prod g7
     have c3:∀ᵐ x ∂(m0.restrict (D.E n)),
       Integrable (fun p:B0 × B0=>η (h6 (x,p))) (vB.prod vB) :=
      hη_int_ρ.prod_right_ae
     filter_upwards [f4,c1,c3] with x hx_lr hx_avg hx_int
     have f5:∀ᵐ b ∂vB,∀ᵐ b' ∂vB,
       h7*ξ (x,D.τ n x+b'.1)=h7*ξ' (D.φ n x,-D.τ n x+b.1) := by
      have d1:∀ᵐ p ∂(vB.prod vB),
        h7*ξ (x,D.τ n x+p.2.1)=h7*ξ' (D.φ n x,-D.τ n x+p.1.1) := by
       filter_upwards [hx_lr] with p ⟨h1,h2⟩;exact h1.symm.trans h2
      exact Measure.ae_ae_of_ae_prod d1
     have c4:Integrable (fun p:B0 × B0=>h7*ξ (x,D.τ n x+p.2.1)) (vB.prod vB) :=
      hx_int.congr (hx_lr.mono fun p hp=>hp.1)
     have a3:(∫ p:B0 × B0,h7*ξ (x,D.τ n x+p.2.1) ∂(vB.prod vB))=0 := by
      rw [<- hx_avg];exact integral_congr_ae (hx_lr.mono fun p hp=>hp.1.symm)
     rw [integral_prod _ c4] at a3;simp only [integral_const,real_def,e4,toReal_ofReal b5.le,real_smul] at a3
     have d2:∫ b':B0,h7*ξ (x,D.τ n x+b'.1) ∂vB=0 :=
      (mul_eq_zero.mp a3).resolve_left (by exact_mod_cast b5.ne')
     have b4:∀ᵐ b ∂vB,h7*ξ' (D.φ n x,-D.τ n x+b.1)=0 := by
      filter_upwards [f5] with b hb
      have f6:=integral_congr_ae hb;rw [d2,integral_const,real_def,e4,toReal_ofReal b5.le,real_smul] at f6
      exact (mul_eq_zero.mp f6.symm).resolve_left (by exact_mod_cast b5.ne')
     have d3:(∫ p:B0 × B0,‖η (h6 (x,p))‖ ∂(vB.prod vB)) =
       ∫ p:B0 × B0,‖h7*ξ' (D.φ n x,-D.τ n x+p.1.1)‖ ∂(vB.prod vB) :=
      integral_congr_ae (hx_lr.mono fun p hp=>congrArg norm hp.2)
     rw [d3,integral_prod _ (hx_int.norm.congr (hx_lr.mono fun p hp=>congrArg norm hp.2))]
     have e0:∀ᵐ b ∂vB,(∫ _b':B0,‖h7*ξ' (D.φ n x,-D.τ n x+b.1)‖ ∂vB)=0 := by filter_upwards [b4] with b hb;simp [hb]
     rw [integral_congr_ae e0,integral_zero]
    rw [integral_congr_ae g6,integral_zero]
   have g8:=(integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _=>norm_nonneg _)
    a8).mp b8
   filter_upwards [g8] with q hq
   exact norm_eq_zero.mp hq
  have hη_mk:=(Lp.aestronglyMeasurable η).ae_eq_mk
  have d4:Mbl ((Lp.aestronglyMeasurable η).mk η) :=
   (Lp.aestronglyMeasurable η).stronglyMeasurable_mk.measurable
  have hmk_zero_ρ:∀ᵐ q ∂ρ,(Lp.aestronglyMeasurable η).mk η (h6 q)=0 := by
   filter_upwards [hη_zero_ρ,a4.ae_eq_comp hη_mk] with q h1 h2
   dsimp only [Function.comp_apply] at h2;rw [<- h2];exact h1
  have c5:MSt {p:Ω × (Fin d -> ℝ) | ¬ (Lp.aestronglyMeasurable η).mk η p=0} :=
   (d4 (measurableSet_singleton 0)).compl
  have g9:(nM.restrict (q9 d X0 r ∩ q7 d X0 r hr h8 ⁻¹' Gn))
    {p | ¬ (Lp.aestronglyMeasurable η).mk η p=0}=0 := by
   rw [<- a7.map_eq,map_apply a7.measurable c5];exact ae_iff.mp hmk_zero_ρ
  filter_upwards [ae_mono restrict_le_self hη_mk,ae_iff.mpr g9] with p h1 h2
  rw [h1];exact h2
 have c6:∀ n:ℕ,∀ᵐ p ∂nM,
   p ∈ q9 d X0 r /\ q7 d X0 r hr h8 p ∈ (fun x:X0=>(x,D.φ n x)) '' D.E n -> η p=0 := by
  intro n
  let Gn:Set (X0 × X0):=(fun x:X0=>(x,D.φ n x)) '' D.E n
  have d5:MSt Gn := by
   have e8:Gn=(D.E n ×ˢ Set.univ) ∩ ((fun p:X0 × X0=>(D.φ n p.1,p.2)) ⁻¹' Set.diagonal X0) := by
    ext ⟨x,y⟩;simp only [Gn,mem_image,mem_inter_iff,mem_prod,mem_univ,and_true,mPI,Set.mem_diagonal_iff]
    exact ⟨fun ⟨z,hz,hEq⟩=>by cases hEq;exact ⟨hz,rfl⟩,
     fun ⟨hx,hy⟩=>⟨x,hx,Prod.ext rfl hy⟩⟩
   rw [e8]
   exact ((D.hE_meas n).prod mSU).inter
    ((q8 X0).preimage (((D.hφ_meas n).comp measurable_fst).prodMk measurable_snd))
  have h1:=b3 n;rw [ae_restrict_iff' ((z8 hr hΦ hU).inter (d5.preimage (k6 hr hΦ hU h8)))] at h1;exact h1
 apply Lp.ext
 filter_upwards [hη_out,ae_all_iff.mpr c6,Lp.coeFn_zero ℂ 2 nM] with p hout hall h0
 rw [h0,Pi.zero_apply]
 by_cases hpD:p ∈ q9 d X0 r
 · rcases (j3 hr p).mp hpD with ⟨⟨⟨x,b⟩,⟨_,_⟩,hxb⟩,⟨⟨y,b'⟩,⟨_,_⟩,hyb⟩⟩
   have l6:p.1 ∈ v7 d X0 r := by
    refine mem_iUnion.mpr ⟨0,?_⟩
    simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ p.1 ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(x,b),hxb⟩
   have l7:q7 d X0 r hr h8 p=(x,y) := by
    dsimp only [q7,z4];rw [if_pos l6]
    have h1:z6 d X0 r hr h8 p.1=(x,b) := by rw [<- hxb];exact z2 hr hΦ h8 _
    have h2:z6 d X0 r hr h8 (p.2 +ᵥ p.1)=(y,b') := by rw [<- hyb];exact z2 hr hΦ h8 _
    rw [h1,h2]
   have l8:(x,y) ∈ transversalRel d X0 := by
    refine ⟨p.2+b.1 - b'.1,?_⟩
    rw [sub_eq_add_neg,add_comm,add_vadd,add_vadd];have h1:b.1 +ᵥ (x:Ω)=p.1:=hxb;have h2:b'.1 +ᵥ (y:Ω)=p.2 +ᵥ p.1:=hyb;rw [h1,<- h2,neg_vadd_vadd]
   obtain ⟨n,hxE,hφy⟩:=(D.hcover x y).mp l8
   exact hall n ⟨hpD,by rw [l7];exact ⟨x,hxE,Prod.ext rfl hφy⟩⟩
 · exact hout hpD
private lemma q16 {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {p:H →L[ℂ] H} (hp:IsStarProjection p):‖p‖ <= 1 := by
 refine opNorm_le_bound _ zero_le_one fun x=>?_
 rw [one_mul]
 have h7:‖p x‖ ^ 2 <= ‖x‖*‖p x‖ := by
  have h1:(‖p x‖ ^ 2:ℝ)=(⟪x,p x⟫_ℂ).re := by
   have h6:(⟪p x,p x⟫_ℂ).re=‖p x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K];norm_cast
   rw [<- h6,<- aIR p x (p x),<- sEA,hp.isSelfAdjoint.star_eq]
   exact congrArg Complex.re (congrArg (inner ℂ x) (congrArg (fun f:H →L[ℂ] H=>f x) hp.isIdempotentElem))
  rw [h1];exact (Complex.re_le_norm _).trans (norm_inner_le_norm x (p x))
 by_cases hx:‖p x‖=0
 · rw [hx];exact norm_nonneg x
 · nlinarith [norm_nonneg (p x),lt_of_le_of_ne (norm_nonneg (p x)) (Ne.symm hx)]
private noncomputable def j0 (d:ℕ) {Ω:Type} [MeasurableSpace Ω]
  (μ:Measure Ω) [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
  (X0:Set Ω) (r:ℝ) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (E:Set X0) (hE:MSt E) :
  Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) →L[ℂ]
   Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ))) :=
 let UE:=flowBoxMap (d:=d) X0 r '' (E ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})
 have hUE:MSt UE:=hΦ.measurableSet_image.mpr
  (hE.prod ((q6 d (r / 3)).preimage mSC))
 mulLeftOp (μ.prod (volume:Measure (Fin d -> ℝ))) (UE.indicator (fun _=>(1:ℂ)))
  (measurable_const.indicator hUE) 1 (fun ω=>by by_cases h:ω ∈ UE <;> simp [h])
private lemma q38 (hΦ:MEm (flowBoxMap (d:=d) X0 r)) {E:Set X0} (hE:MSt E) (ξ:Lp ℂ 2 (μ.prod (volume:Measure (Fin d -> ℝ)))):(j0 d μ X0 r hΦ E hE ξ:Ω × (Fin d -> ℝ) -> ℂ) =ᵐ[μ.prod (volume:Measure (Fin d -> ℝ))] fun p=>(flowBoxMap (d:=d) X0 r '' (E ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})).indicator (fun _=>(1:ℂ)) p.1*ξ p := by
 unfold j0;dsimp only;exact q2 _ _ _ _ ξ
private lemma z20 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hΦ:MEm (flowBoxMap (d:=d) X0 r)) {E:Set X0} (hE:MSt E):j0 d μ X0 r hΦ E hE ∈ transformationGroupVN d μ := by
 unfold j0 transformationGroupVN;exact z1 (Or.inl ⟨_,_,1,_,rfl⟩)
private lemma w5 (hΦ:MEm (flowBoxMap (d:=d) X0 r)) {E:Set X0} (hE:MSt E):IsStarProjection (j0 d μ X0 r hΦ E hE) := by
 unfold j0;dsimp only
 exact w0 _
  (hΦ.measurableSet_image.mpr (hE.prod ((q6 d (r / 3)).preimage mSC)))
private lemma q33 (hΦ:MEm (flowBoxMap (d:=d) X0 r)) {E₁ E₂:Set X0} (hE₁:MSt E₁) (hE₂:MSt E₂) (hdisj:Disjoint E₁ E₂):j0 d μ X0 r hΦ E₁ hE₁*j0 d μ X0 r hΦ E₂ hE₂=0 := by
 let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let U1:=flowBoxMap (d:=d) X0 r '' (E₁ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)});let U2:=flowBoxMap (d:=d) X0 r '' (E₂ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})
 have h6:Disjoint U1 U2:=Set.disjoint_left.mpr fun ω h1 h2=>by
  rcases h1 with ⟨⟨x1,b1⟩,⟨hx₁,_⟩,hEq₁⟩;rcases h2 with ⟨⟨x2,b2⟩,⟨hx₂,_⟩,hEq₂⟩;have hx:x1=x2:=congrArg Prod.fst (hΦ.injective (hEq₁.trans hEq₂.symm));exact Set.disjoint_left.mp hdisj hx₁ (hx ▸ hx₂)
 ext1 ξ;apply Lp.ext
 filter_upwards [q38 hΦ hE₁ (j0 d μ X0 r hΦ E₂ hE₂ ξ),q38 hΦ hE₂ ξ,Lp.coeFn_zero ℂ 2 nM] with p h1 h2 h0
 change (j0 d μ X0 r hΦ E₁ hE₁ (j0 d μ X0 r hΦ E₂ hE₂ ξ)) p=(0:Lp ℂ 2 nM) p;rw [h1,h2,h0,Pi.zero_apply]
 by_cases hp1:p.1 ∈ U1
 · have h7:p.1 ∉ U2:=Set.disjoint_left.mp h6 hp1;simp [U1,U2,hp1,h7]
 · simp [U1,hp1]
private lemma q57 [VAddInvariantMeasure (Fin d -> ℝ) Ω μ] (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) {E:Set X0} (hE:MSt E):cornerProj d μ X0 r hr hΦ hU*j0 d μ X0 r hΦ E hE=j0 d μ X0 r hΦ E hE*cornerProj d μ X0 r hr hΦ hU := by
 let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nB:=(transverseMeasure (d:=d) μ X0 r).prod (volume:Measure (Fin d -> ℝ));let V:=(z9 d μ X0 r hr hΦ hU).toContinuousLinearMap
 let P_E:=mulLeftOp nB (E.indicator (fun _=>(1:ℂ))) (measurable_const.indicator hE) 1
  (fun x=>by by_cases hx:x ∈ E <;> simp [hx])
 have h8:Nonempty X0:=q0 hU
 have b0:(j0 d μ X0 r hΦ E hE).comp V=V.comp P_E := by
  ext1 η;apply Lp.ext;have hL:=q38 hΦ hE (z9 d μ X0 r hr hΦ hU η);have b7:=q10 hr hΦ hU η;have b8:=q10 hr hΦ hU (P_E η)
  have b9:MSt (flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})) :=
   hΦ.measurableSet_image.mpr (MeasurableSet.univ.prod ((q6 d (r / 3)).preimage mSC))
  have a1:0 < r / 3 := by positivity
  have a2:r / 3 <= r := by linarith
  have h9:=w7 hr hΦ h8
  let h6:Ω × (Fin d -> ℝ) -> X0 × (Fin d -> ℝ):=fun p =>
   ((z6 d X0 r hr h8 p.1).1,p.2+(z6 d X0 r hr h8 p.1).2.1)
  have h7:Mbl h6 :=
   (measurable_fst.comp (h9.comp measurable_fst)).prodMk
    (measurable_snd.add (measurable_subtype_coe.comp (measurable_snd.comp (h9.comp measurable_fst))))
  have b3:=j9 (d:=d) (μ:=μ) hr hΦ a1 a2;let vB:Measure (q3 d (r / 3)):=Measure.comap Subtype.val volume
  have b4:vB Set.univ=ENNReal.ofReal ((r / 3) ^ d) := by
   have b5:MEm (Subtype.val:q3 d (r / 3) -> Fin d -> ℝ) :=
    subtype_coe (q6 d (r / 3))
   rw [comap_apply Subtype.val Subtype.val_injective (fun s hs=>b5.measurableSet_image.mpr hs) _ mSU,
    image_univ,Subtype.range_coe_subtype,setOf_mem_eq,j5 a1]
  have a6:Measure.map h6 (nM.restrict ((flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})) ×ˢ Set.univ)) =
    ENNReal.ofReal ((r / 3) ^ d) • nB := by
   have a9:h6 ∘ z7 d X0 (r / 3)=Prod.fst := by
    ext ⟨⟨x,u⟩,⟨b,hb⟩⟩
    · dsimp only [Function.comp_apply,h6,z7]
      have a0:z6 d X0 r hr h8 (b +ᵥ (x:Ω))=(x,⟨b,q4 a1 a2 hb⟩) :=
       z2 hr hΦ h8 (x,⟨b,q4 a1 a2 hb⟩)
      rw [a0]
    · dsimp only [Function.comp_apply,h6,z7]
      have a0:z6 d X0 r hr h8 (b +ᵥ (x:Ω))=(x,⟨b,q4 a1 a2 hb⟩) :=
       z2 hr hΦ h8 (x,⟨b,q4 a1 a2 hb⟩)
      rw [a0];simp
   haveI:IsFiniteMeasure (transverseMeasure (d:=d) μ X0 r):=q1 hr hΦ
   haveI:IsFiniteMeasure vB:=⟨by rw [b4];exact ofReal_lt_top⟩
   rw [<- b3.map_eq,map_map h7 b3.measurable,a9,Measure.map_fst_prod,b4]
  have a7:(P_E η:X0 × (Fin d -> ℝ) -> ℂ) =ᵐ[ENNReal.ofReal ((r / 3) ^ d) • nB]
    fun q=>E.indicator (fun _=>(1:ℂ)) q.1*η q := by
   change ∀ᵐ q ∂(ENNReal.ofReal ((r / 3) ^ d) • nB),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul,ae_iff.mp (q2 _ _ 1 _ η),mul_zero]
  have a3:=(MeasurePreserving.mk h7 a6).quasiMeasurePreserving.ae_eq_comp a7
  have a8:∀ᵐ p ∂nM,p ∈ (flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})) ×ˢ (Set.univ:Set (Fin d -> ℝ)) →
    (P_E η) (h6 p)=E.indicator (fun _=>(1:ℂ)) (h6 p).1*η (h6 p) := by
   rw [ae_iff];have h0:=ae_iff.mp a3;rw [restrict_apply' (b9.prod mSU)] at h0
   refine measure_mono_null (fun p hp=>?_) h0
   simp only [mem_ofPred_eq,Classical.not_imp] at hp;exact ⟨hp.2,hp.1⟩
  filter_upwards [hL,b7,b8,a8] with p hpL hpV1 hpV2 hpPE
  change (j0 d μ X0 r hΦ E hE (z9 d μ X0 r hr hΦ hU η)) p=(z9 d μ X0 r hr hΦ hU (P_E η)) p;rw [hpL,hpV1,hpV2]
  by_cases hpU:p ∈ (flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})) ×ˢ (Set.univ:Set (Fin d -> ℝ))
  · rw [iOM hpU,iOM hpU,hpPE hpU];rcases hpU.1 with ⟨⟨x,b⟩,⟨_,hb⟩,hEq⟩
    have a0:z6 d X0 r hr h8 p.1=(x,b) := by rw [<- hEq];exact z2 hr hΦ h8 _
    have a4:p.1 ∈ flowBoxMap (d:=d) X0 r '' (E ×ˢ {c:openCube d r | c.1 ∈ q3 d (r / 3)}) ↔ x ∈ E := by
     constructor
     · rintro ⟨⟨x',b'⟩,⟨hx',_⟩,hEq'⟩;have b6:x'=x:=congrArg Prod.fst (hΦ.injective (hEq'.trans hEq.symm));exact b6 ▸ hx'
     · intro hx;exact ⟨(x,b),⟨hx,hb⟩,hEq⟩
    dsimp only [h6] at hpPE ⊢;rw [a0]
    by_cases hx:x ∈ E
    · rw [iOM (a4.mpr hx),iOM hx];ring
    · rw [iNM (mt a4.mp hx),iNM hx];ring
  · rw [iNM hpU,iNM hpU,mul_zero]
 have a5:(adjoint V).comp (j0 d μ X0 r hΦ E hE) =
   P_E.comp (adjoint V) := by
  have h1:=congrArg adjoint b0;rw [adjoint_comp,adjoint_comp,<- sEA,<- sEA,(w5 hΦ hE).isSelfAdjoint.star_eq,(w0 nB hE).isSelfAdjoint.star_eq] at h1;exact h1
 change V.comp (adjoint V)*j0 d μ X0 r hΦ E hE=j0 d μ X0 r hΦ E hE*V.comp (adjoint V);change V.comp ((adjoint V).comp (j0 d μ X0 r hΦ E hE))=((j0 d μ X0 r hΦ E hE).comp V).comp (adjoint V);rw [a5,b0,comp_assoc]
private lemma z10 [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0)
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (f:X0 -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C) :
  let W0:=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap
  let q:=cornerProj d μ X0 r hr hΦ hU
  ∃ T ∈ transformationGroupVN d μ,q*T=T /\ T*q=T ∧ (adjoint W0).comp (T.comp W0) =
    mulLeftOp (transversalLeftMeasure d μ X0 r hr hΦ) f hf C hC := by
 intro W0 q;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nL:=transversalLeftMeasure d μ X0 r hr hΦ;let hX0:Nonempty X0:=q0 hU;let U0:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})
 have a8:MSt U0:=hΦ.measurableSet_image.mpr
  (MeasurableSet.univ.prod ((q6 d (r / 3)).preimage mSC))
 let ft:Ω -> ℂ:=U0.indicator (fun ω=>f (z6 d X0 r hr hX0 ω).1)
 have a2:Mbl ft :=
  (hf.comp (measurable_fst.comp (w7 hr hΦ hX0))).indicator a8
 have h7:∀ ω,‖ft ω‖ <= max C 0:=fun ω=>by
  dsimp only [ft]
  by_cases hω:ω ∈ U0
  · rw [iOM hω];exact (hC _).trans (le_max_left C 0)
  · rw [iNM hω,norm_zero];exact le_max_right C 0
 let Mft:=mulLeftOp nM ft a2 (max C 0) h7
 have h8:Mft ∈ transformationGroupVN d μ :=
  z1 (Or.inl ⟨ft,a2,max C 0,h7,rfl⟩)
 have a6:q ∈ transformationGroupVN d μ:=q49 hr hΦ hU;have h9:q*q=q:=(k1 hr hΦ hU).isIdempotentElem
 refine ⟨q*Mft*q,mul_mem (mul_mem a6 h8) a6,
  by simp only [<- mul_assoc,h9],by simp only [mul_assoc,h9],?_⟩
 have a3:Mft.comp W0=W0.comp (mulLeftOp nL f hf C hC) := by
  ext1 ξ;apply Lp.ext
  have a9:0 < r / 3 := by positivity
  have b3:0 < (r / 3) ^ d:=pow_pos a9 d
  have a4:MPr (q7 d X0 r hr hX0) (nM.restrict (q9 d X0 r))
    (ENNReal.ofReal (((r / 3) ^ d) ^ 2) • nL) :=
   ⟨k6 hr hΦ hU hX0,q29 hFr hr hΦ hU⟩
  have a0:(mulLeftOp nL f hf C hC ξ:X0 × X0 -> ℂ) =ᵐ[ENNReal.ofReal (((r / 3) ^ d) ^ 2) • nL]
    fun p=>f p.1*ξ p := by
   change ∀ᵐ p ∂(ENNReal.ofReal (((r / 3) ^ d) ^ 2) • nL),_;rw [ae_iff,Measure.smul_apply,smul_eq_mul,ae_iff.mp (q2 f hf C hC ξ),mul_zero]
  have h6:=a4.quasiMeasurePreserving.ae_eq_comp a0
  have a1:∀ᵐ p ∂nM,p ∈ q9 d X0 r →
    (mulLeftOp nL f hf C hC ξ) (q7 d X0 r hr hX0 p) =
     f (q7 d X0 r hr hX0 p).1*ξ (q7 d X0 r hr hX0 p) := by
   rw [ae_iff];have h0:=ae_iff.mp h6;rw [restrict_apply' (z8 hr hΦ hU)] at h0
   refine measure_mono_null (fun p hp=>?_) h0
   simp only [mem_ofPred_eq,Classical.not_imp] at hp;exact ⟨hp.2,hp.1⟩
  filter_upwards [q2 ft a2 (max C 0) h7 (W0 ξ),w8 hFr hr hΦ hU ξ,w8 hFr hr hΦ hU (mulLeftOp nL f hf C hC ξ),a1] with p h1 h2 h3 h4
  change (Mft (W0 ξ)) p=(W0 (mulLeftOp nL f hf C hC ξ)) p;rw [h1];change ft p.1*(q5 d μ hFr X0 r hr hΦ hU ξ) p=(q5 d μ hFr X0 r hr hΦ hU (mulLeftOp nL f hf C hC ξ)) p;rw [h2,h3]
  by_cases hpD:p ∈ q9 d X0 r
  · rw [iOM hpD,iOM hpD,h4 hpD];have b0:p.1 ∈ U0:=((j3 (X0:=X0) hr p).mp hpD).1;dsimp only [ft,q7];rw [iOM b0];ring
  · rw [iNM hpD,iNM hpD,mul_zero]
 have a7:q.comp W0=W0:=v8 hFr hr hΦ hU
 have a5:(adjoint W0).comp W0=1 := by
  ext1 ξ;exact ext_inner_left ℂ fun ζ=>by
   rw [cCA,aIR,ContinuousLinearMap.one_apply];exact (q5 d μ hFr X0 r hr hΦ hU).inner_map_map ζ ξ
 ext1 ξ;change (adjoint W0) (q (Mft (q (W0 ξ))))=mulLeftOp nL f hf C hC ξ
 have h1:q (W0 ξ)=W0 ξ:=congrArg (fun A:_ →L[ℂ] _=>A ξ) a7
 have h2:Mft (W0 ξ)=W0 (mulLeftOp nL f hf C hC ξ):=congrArg (fun A:_ →L[ℂ] _=>A ξ) a3
 have h3:q (W0 (mulLeftOp nL f hf C hC ξ))=W0 (mulLeftOp nL f hf C hC ξ) :=
  congrArg (fun A:_ →L[ℂ] _=>A (mulLeftOp nL f hf C hC ξ)) a7
 rw [h1,h2,h3]
 exact congrArg (fun A:_ →L[ℂ] _=>A (mulLeftOp nL f hf C hC ξ)) a5
private lemma z13 {L:ℝ} (hL:0 < L) (v:Fin d -> ℝ)
  (hv:∀ i:Fin d,|v i| < L / 2) :
  let B0:=q3 d L
  let vB:Measure B0:=Measure.comap Subtype.val (volume:Measure (Fin d -> ℝ))
  vB {b:B0 | b.1+v ∈ B0}=ENNReal.ofReal (L ^ d*∏ i:Fin d,(1 - |v i| / L)) := by
 intro B0 vB
 have h8:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe (q6 d L)
 have h6:MSt {b:B0 | b.1+v ∈ B0} :=
  (q6 d L).preimage (measurable_subtype_coe.add mCs)
 rw [comap_apply Subtype.val Subtype.val_injective
  (fun s hs=>h8.measurableSet_image.mpr hs) _ h6]
 have h9:Subtype.val '' {b:B0 | b.1+v ∈ B0} =
   Set.univ.pi (fun i:Fin d=>Set.Ico (max 0 (-v i)) (min L (L - v i))) := by
  ext x;simp only [mem_image,mem_ofPred_eq,Subtype.exists,Set.mem_univ_pi,Set.mem_Ico,max_le_iff,lt_min_iff]
  constructor
  · rintro ⟨b,hbB,hbv,rfl⟩ i;have h1:=hbB i trivial;have h2:=hbv i trivial;simp only [Set.mem_Ico,Pi.add_apply] at h1 h2
    exact ⟨⟨h1.1,by linarith⟩,⟨h1.2,by linarith⟩⟩
  · intro hx
    refine ⟨x,fun i _=>⟨(hx i).1.1,(hx i).2.1⟩,fun i _=>?_,rfl⟩
    simp only [Set.mem_Ico,Pi.add_apply]
    exact ⟨by linarith [(hx i).1.2],by linarith [(hx i).2.2]⟩
 rw [h9,MeasureTheory.volume_pi_pi]
 have h7:∀ i:Fin d,volume (Set.Ico (max 0 (-v i)) (min L (L - v i))) =
   ENNReal.ofReal (L*(1 - |v i| / L)):=fun i=>by
  rw [Real.volume_Ico];congr 1;have a0:=abs_lt.mp (hv i)
  by_cases h0:0 <= v i
  · rw [abs_of_nonneg h0,max_eq_left (by linarith),min_eq_right (by linarith)]
    field_simp [hL.ne'];ring
  · push_neg at h0
    rw [abs_of_neg h0,max_eq_right (by linarith),min_eq_left (by linarith)]
    field_simp [hL.ne']
 simp_rw [h7]
 rw [<- ENNReal.ofReal_prod_of_nonneg fun i _=>by
  have a0:=hv i
  have h1:0 <= 1 - |v i| / L := by rw [sub_nonneg,div_le_one hL];linarith
  exact mul_nonneg hL.le h1]
 congr 1;rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
private lemma q86
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (D:k8 d μ X0 r hr hΦ) (n:ℕ)
  {A':Set X0} (hA':MSt A') (hsub:A' ⊆ D.E n) :
  let m0:=transverseMeasure (d:=d) μ X0 r
  let nL:=transversalLeftMeasure d μ X0 r hr hΦ
  let Gn:Set (X0 × X0):=(fun x:X0=>(x,D.φ n x)) '' A'
  MPr (fun x:X0=>(x,D.φ n x)) (m0.restrict A') (nL.restrict Gn) := by
 intro m0 nL Gn
 have h7:Mbl (fun x:X0=>(x,D.φ n x)):=measurable_id.prodMk (D.hφ_meas n)
 have h6:MSt Gn := by
  have a1:Gn=(A' ×ˢ Set.univ) ∩ ((fun p:X0 × X0=>(D.φ n p.1,p.2)) ⁻¹' Set.diagonal X0) := by
   ext ⟨x,y⟩;simp only [Gn,mem_image,mem_inter_iff,mem_prod,mem_univ,and_true,mPI,Set.mem_diagonal_iff]
   exact ⟨fun ⟨z,hz,hEq⟩=>by cases hEq;exact ⟨hz,rfl⟩,
    fun ⟨hx,hy⟩=>⟨x,hx,Prod.ext rfl hy⟩⟩
  rw [a1]
  exact (hA'.prod mSU).inter
   ((q8 X0).preimage (((D.hφ_meas n).comp measurable_fst).prodMk measurable_snd))
 refine ⟨h7,Measure.ext fun s hs=>?_⟩
 rw [map_apply h7 hs,Measure.restrict_apply (hs.preimage h7),Measure.restrict_apply hs];dsimp only [nL];rw [j7 hr hΦ D,Measure.sum_apply _ (hs.inter h6)]
 have h8:∀ k:ℕ,((transverseMeasure (d:=d) μ X0 r).restrict (D.E k)).map
   (fun x=>(x,D.φ k x)) (s ∩ Gn)=if k=n then m0 ((fun x=>(x,D.φ n x)) ⁻¹' s ∩ A') else 0:=fun k=>by
  have h9:Mbl (fun x:X0=>(x,D.φ k x)):=measurable_id.prodMk (D.hφ_meas k)
  rw [map_apply h9 (hs.inter h6),Measure.restrict_apply ((hs.inter h6).preimage h9)]
  by_cases hkn:k=n
  · subst hkn;rw [if_pos rfl];congr 1;ext x;simp only [mem_inter_iff,mPI,Gn,mem_image]
    exact ⟨fun ⟨⟨hsx,⟨z,hzA,hEq⟩⟩,_⟩=>by cases hEq;exact ⟨hsx,hzA⟩,
     fun ⟨hsx,hxA⟩=>⟨⟨hsx,x,hxA,rfl⟩,hsub hxA⟩⟩
  · rw [if_neg hkn]
    have a0:((fun x=>(x,D.φ k x)) ⁻¹' (s ∩ Gn)) ∩ D.E k=∅ := by
     ext x;simp only [mem_inter_iff,mPI,Gn,mem_image,Set.mem_empty_iff_false,iff_false,not_and];rintro ⟨_,z,hzA,hEq⟩ hxE;have a2:z=x:=congrArg Prod.fst hEq;subst a2;exact hkn (D.huniq n k z (hsub hzA) hxE (congrArg Prod.snd hEq)).symm
    rw [a0,measure_empty]
 rw [tsum_congr h8,tsum_ite_eq]
private lemma z15 {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν:Measure (X × Y)) (f:X -> ℂ) (hf:Mbl f) (C:ℝ) (hC:∀ x,‖f x‖ <= C):‖mulLeftOp ν f hf C hC‖ <= max C 0 := by
 have h6:0 <= max C 0:=le_max_right C 0
 refine opNorm_le_bound _ h6 fun ξ=>?_
 rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (q2 f hf C hC ξ)]
 have h1:eLpNorm (fun p:X × Y=>f p.1*ξ p) 2 ν <= ENNReal.ofReal (max C 0)*eLpNorm ξ 2 ν := by
  calc eLpNorm (fun p:X × Y=>f p.1*ξ p) 2 ν
      <= eLpNorm (fun p:X × Y=>((max C 0:ℝ):ℂ)*ξ p) 2 ν :=
        eLpNorm_mono fun p=>by
          rw [norm_mul,norm_mul,norm_real,Real.norm_of_nonneg h6];exact mul_le_mul_of_nonneg_right ((hC p.1).trans (le_max_left C 0)) (norm_nonneg _)
    _ <= ‖((max C 0:ℝ):ℂ)‖ₑ*eLpNorm ξ 2 ν :=
        eLpNorm_const_smul_le (c:=((max C 0:ℝ):ℂ)) (f:=fun p=>ξ p)
    _=ENNReal.ofReal (max C 0)*eLpNorm ξ 2 ν := by rw [enorm_eq_nnnorm,Complex.nnnorm_real,Real.nnnorm_of_nonneg h6,ENNReal.ofReal_eq_coe_nnreal h6]
 calc (eLpNorm (fun p=>f p.1*ξ p) 2 ν).toReal
     <= (ENNReal.ofReal (max C 0)*eLpNorm ξ 2 ν).toReal:=ENNReal.toReal_mono (mul_ne_top ofReal_ne_top (Lp.eLpNorm_ne_top ξ)) h1
   _=max C 0*(eLpNorm ξ 2 ν).toReal := by rw [toReal_mul,toReal_ofReal h6]
set_option maxHeartbeats 400000 in
private lemma z14 [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0)
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (A' B':Set X0) (hA':MSt A') (hB':MSt B')
  (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
  (hAB':∀ x ∈ A',φ x ∈ B' /\ ψ (φ x)=x)
  (hBA':∀ y ∈ B',ψ y ∈ A' /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
  (hmp':MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B') ((transverseMeasure (d:=d) μ X0 r).restrict A'))
  (t:Fin d -> ℝ) (τ:X0 -> Fin d -> ℝ) (hτ:Mbl τ)
  (hτ_vadd:∀ y ∈ B',τ y +ᵥ (ψ y:Ω)=(y:Ω))
  (hτ_close:∀ y ∈ B',∀ i:Fin d,|τ y i - t i| < (r / 3) / 2) :
  let W0:=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap
  let q:=cornerProj d μ X0 r hr hΦ hU
  ∃ S ∈ transformationGroupVN d μ,q*S=S /\ S*q=S ∧ j0 d μ X0 r hΦ B' hB'*S=S ∧ S*j0 d μ X0 r hΦ A' hA'=S ∧ ‖S‖ <= (2:ℝ) ^ d ∧ (adjoint W0).comp (S.comp W0) =
    bisectionShiftOp d μ X0 r hr hΦ A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp' := by
 classical
 intro W0 q;let L:ℝ:=r / 3
 have b4:0 < L := by positivity
 have f0:L <= r := by dsimp only [L];linarith
 have d0:0 < L ^ d:=pow_pos b4 d;let B0:=q3 d L;have c5:MSt B0:=q6 d L;have a4:B0 ⊆ openCube d r:=q4 b4 f0;let U0:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0});let UB':=flowBoxMap (d:=d) X0 r '' (B' ×ˢ {b:openCube d r | b.1 ∈ B0});let UA':=flowBoxMap (d:=d) X0 r '' (A' ×ˢ {b:openCube d r | b.1 ∈ B0})
 have f8:MSt UB':=hΦ.measurableSet_image.mpr
  (hB'.prod (c5.preimage mSC))
 have h6:Nonempty X0:=q0 hU;let iF:=z6 d X0 r hr h6;let m0:=transverseMeasure (d:=d) μ X0 r;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nL:=transversalLeftMeasure d μ X0 r hr hΦ;let vB:Measure B0:=Measure.comap Subtype.val volume
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 have l5:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe c5
 have f3:vB Set.univ=ENNReal.ofReal (L ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective (fun s hs=>l5.measurableSet_image.mpr hs) _ mSU,
   image_univ,Subtype.range_coe_subtype,setOf_mem_eq,j5 b4]
 haveI:IsFiniteMeasure vB:=⟨by rw [f3];exact ofReal_lt_top⟩
 let cF:X0 -> ℝ:=fun y=>∏ i:Fin d,(1 - |τ y i - t i| / L)
 have f9:Mbl cF:=Finset.measurable_prod Finset.univ fun i _ =>
  measurable_const.sub (((((measurable_pi_apply i).comp hτ).sub mCs).abs).div_const L)
 have d1:∀ y ∈ B',(1 / 2:ℝ) ^ d <= cF y:=fun y hy=>by
  rw [<- Fintype.card_fin d,<- Finset.card_univ,<- Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _=>by norm_num) fun i _=>?_
  have hi:|τ y i - t i| / L < 1 / 2:=(div_lt_iff₀ b4).mpr (by dsimp only [L];linarith [hτ_close y hy i])
  linarith
 have c2:∀ y ∈ B',0 < cF y:=fun y hy=>lt_of_lt_of_le (by positivity) (d1 y hy)
 let g:Ω -> ℂ:=UB'.indicator (fun ω=>((cF (iF ω).1)⁻¹:ℂ))
 have h7:Mbl g :=
  (Complex.continuous_ofReal.measurable.comp (f9.comp (measurable_fst.comp (w7 hr hΦ h6)))).inv.indicator f8
 have b5:∀ ω,‖g ω‖ <= (2:ℝ) ^ d:=fun ω=>by
  dsimp only [g]
  by_cases hω:ω ∈ UB'
  · rw [iOM hω];rcases hω with ⟨⟨y,b⟩,⟨hyB,_⟩,rfl⟩;have g0:iF (flowBoxMap (d:=d) X0 r (y,b))=(y,b):=z2 hr hΦ h6 (y,b);rw [g0,norm_inv,norm_real,Real.norm_of_nonneg (c2 y hyB).le]
    have h2:((1 / 2:ℝ) ^ d)⁻¹=(2:ℝ) ^ d := by rw [one_div,inv_pow,inv_inv]
    rw [<- h2];exact inv_anti₀ (by positivity) (d1 y hyB)
  · rw [iNM hω,norm_zero];positivity
 let Mg:=mulLeftOp nM g h7 ((2:ℝ) ^ d) b5;let Ut:=actionShiftOp d μ (-t);let PA:=j0 d μ X0 r hΦ A' hA';let PB:=j0 d μ X0 r hΦ B' hB';let S:=q*Mg*Ut*PA*q;have f4:q ∈ transformationGroupVN d μ:=q49 hr hΦ hU;have g3:Mg ∈ transformationGroupVN d μ:=z1 (Or.inl ⟨g,h7,(2:ℝ) ^ d,b5,rfl⟩);have g4:Ut ∈ transformationGroupVN d μ:=z1 (Or.inr ⟨-t,rfl⟩);have g5:PA ∈ transformationGroupVN d μ:=z20 hΦ hA';have l6:S ∈ transformationGroupVN d μ:=mul_mem (mul_mem (mul_mem (mul_mem f4 g3) g4) g5) f4;have c6:q*q=q:=(k1 hr hΦ hU).isIdempotentElem
 have l7:q*S=S := by dsimp only [S];simp only [<- mul_assoc,c6]
 have l8:S*q=S := by dsimp only [S];simp only [mul_assoc,c6]
 have d2:PB*Mg=Mg := by
  ext1 ξ;apply Lp.ext
  filter_upwards [q38 hΦ hB' (Mg ξ),q2 g h7 ((2:ℝ) ^ d) b5 ξ] with p h1 h2
  change (PB (Mg ξ)) p=(Mg ξ) p;dsimp only [PB] at h1 ⊢;rw [h1,h2]
  by_cases hp:p.1 ∈ UB' <;> simp [g,UB',L,B0,hp]
 have e0:PB*S=S := by
  calc PB*S=PB*q*Mg*Ut*PA*q := by dsimp only [S];simp only [mul_assoc]
    _=q*PB*Mg*Ut*PA*q := by rw [<- q57 hr hΦ hU hB']
    _=q*(PB*Mg)*Ut*PA*q := by simp only [mul_assoc]
    _=S := by rw [d2]
 have e3:S*PA=S := by
  have d3:PA*PA=PA:=(w5 hΦ hA').isIdempotentElem;have g6:q*PA=PA*q:=q57 hr hΦ hU hA'
  calc S*PA=q*Mg*Ut*PA*(q*PA) := by dsimp only [S];simp only [mul_assoc]
    _=q*Mg*Ut*(PA*PA)*q := by rw [g6];simp only [mul_assoc]
    _=S := by rw [d3]
 have c7:‖S‖ <= (2:ℝ) ^ d := by
  have m9:‖q‖ <= 1:=q16 (k1 hr hΦ hU);have m6:‖PA‖ <= 1:=q16 (w5 hΦ hA')
  have m7:‖Ut‖ <= 1 := by
   refine opNorm_le_bound _ zero_le_one fun ξ=>?_
   rw [one_mul];exact (Lp.compMeasurePreservingₗᵢ ℂ _ (w9 (μ:=μ) (-t))).norm_map ξ |>.le
  have m8:‖Mg‖ <= (2:ℝ) ^ d :=
   (z15 nM g h7 ((2:ℝ) ^ d) b5).trans_eq (max_eq_left (by positivity))
  calc ‖S‖ <= ‖q‖*‖Mg‖*‖Ut‖*‖PA‖*‖q‖ := by
        dsimp only [S]
        exact (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
    _ <= 1*(2:ℝ) ^ d*1*1*1 := by gcongr
    _=(2:ℝ) ^ d := by ring
 refine ⟨S,l6,l7,l8,e0,e3,c7,?_⟩
 refine ContinuousLinearMap.ext fun ξ=>ext_inner_left ℂ fun ζ=>?_
 have f5:q.comp W0=W0:=v8 hFr hr hΦ hU
 have e4:q (W0 ζ)=W0 ζ:=congrArg (fun A:_ →L[ℂ] _=>A ζ) f5
 have e5:q (W0 ξ)=W0 ξ:=congrArg (fun A:_ →L[ℂ] _=>A ξ) f5
 have b7:⟪ζ,(adjoint W0) (S (W0 ξ))⟫_ℂ =
   ⟪W0 ζ,Mg (Ut (PA (W0 ξ)))⟫_ℂ := by
  rw [aIR];change ⟪W0 ζ,q (Mg (Ut (PA (q (W0 ξ)))))⟫_ℂ=_;rw [e5,<- aIL q,<- sEA,(k1 hr hΦ hU).isSelfAdjoint.star_eq,e4]
 change ⟪ζ,(adjoint W0) (S (W0 ξ))⟫_ℂ=_;rw [b7,L2.inner_def,L2.inner_def];obtain ⟨D⟩:=w2 (d:=d) (μ:=μ) hFr hr hΦ h6
 let Gn:ℕ -> Set (X0 × X0):=fun n=>(fun y:X0=>(y,D.φ n y)) '' (B' ∩ D.E n)
 have a0:∀ n,MSt (Gn n):=fun n=>by
  have d4:Gn n=((B' ∩ D.E n) ×ˢ Set.univ) ∩ ((fun p:X0 × X0=>(D.φ n p.1,p.2)) ⁻¹' Set.diagonal X0) := by
   ext ⟨x,y⟩;simp only [Gn,mem_image,mem_inter_iff,mem_prod,mem_univ,and_true,mPI,Set.mem_diagonal_iff]
   exact ⟨fun ⟨z,hz,hEq⟩=>by cases hEq;exact ⟨hz,rfl⟩,
    fun ⟨hx,hy⟩=>⟨x,hx,Prod.ext rfl hy⟩⟩
  rw [d4]
  exact ((hB'.inter (D.hE_meas n)).prod mSU).inter
   ((q8 X0).preimage (((D.hφ_meas n).comp measurable_fst).prodMk measurable_snd))
 have a8:Pairwise (Function.onFun Disjoint Gn):=fun m n hmn=>Set.disjoint_left.mpr fun p h1 h2=>by
  rcases h1 with ⟨x1,⟨_,hx₁⟩,rfl⟩;rcases h2 with ⟨x2,⟨_,hx₂⟩,hEq⟩;have hx:x2=x1:=congrArg Prod.fst hEq;subst hx;exact hmn (D.huniq m n x2 hx₁ hx₂ (congrArg Prod.snd hEq).symm)
 let Dn:ℕ -> Set (Ω × (Fin d -> ℝ)):=fun n =>
  q9 d X0 r ∩ q7 d X0 r hr h6 ⁻¹' Gn n
 have a9:∀ n,MSt (Dn n):=fun n =>
  (z8 hr hΦ hU).inter ((a0 n).preimage (k6 hr hΦ hU h6))
 have c3:Pairwise (Function.onFun Disjoint Dn):=fun m n hmn =>
  (a8 hmn).preimage _ |>.mono inter_subset_right inter_subset_right
 have b9:(∫ p,⟪(W0 ζ) p,(Mg (Ut (PA (W0 ξ)))) p⟫_ℂ ∂nM) =
   ∫ p in ⋃ n,Dn n,⟪(W0 ζ) p,(Mg (Ut (PA (W0 ξ)))) p⟫_ℂ ∂nM := by
  rw [<- integral_indicator (MeasurableSet.iUnion a9)]
  refine integral_congr_ae ?_
  filter_upwards [w8 hFr hr hΦ hU ζ,q2 g h7 ((2:ℝ) ^ d) b5 (Ut (PA (W0 ξ)))] with p hWζ hMg
  by_cases hp:p ∈ ⋃ n,Dn n
  · rw [iOM hp]
  · rw [iNM hp]
    by_cases hpD:p ∈ q9 d X0 r
    · by_cases hpUB:p.1 ∈ UB'
      · exfalso
        rcases (j3 (X0:=X0) hr p).mp hpD with ⟨⟨⟨x,b⟩,⟨_,hb⟩,hxb⟩,⟨⟨y,b'⟩,⟨_,_⟩,hyb⟩⟩;rcases hpUB with ⟨⟨x',b''⟩,⟨hx'B,_⟩,hx'b⟩;have g7:x'=x:=congrArg Prod.fst (hΦ.injective (hx'b.trans hxb.symm))
        have g8:(x,y) ∈ transversalRel d X0:=⟨p.2+b.1 - b'.1,by
         rw [sub_eq_add_neg,add_comm,add_vadd,add_vadd,show b.1 +ᵥ (x:Ω)=p.1 from hxb,<- show b'.1 +ᵥ (y:Ω)=p.2 +ᵥ p.1 from hyb,neg_vadd_vadd]⟩
        obtain ⟨n,hxE,hφy⟩:=(D.hcover x y).mp g8
        have g9:p.1 ∈ v7 d X0 r:=mem_iUnion.mpr ⟨0,by
         simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ p.1 ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(x,b),hxb⟩⟩
        have l0:q7 d X0 r hr h6 p=(x,y) := by
         dsimp only [q7,z4];rw [if_pos g9]
         rw [show z6 d X0 r hr h6 p.1=(x,b) by rw [<- hxb];exact z2 hr hΦ h6 _]
         rw [show z6 d X0 r hr h6 (p.2 +ᵥ p.1)=(y,b') by rw [<- hyb];exact z2 hr hΦ h6 _]
        exact hp (mem_iUnion.mpr ⟨n,hpD,by rw [mPI,l0];exact ⟨x,⟨g7 ▸ hx'B,hxE⟩,Prod.ext rfl hφy⟩⟩)
      · rw [hMg,show g p.1=0 from iNM hpUB _,zero_mul,inner_zero_right]
    · rw [show (W0 ζ) p=0 by change (q5 d μ hFr X0 r hr hΦ hU ζ) p=0;rw [hWζ,iNM hpD],inner_zero_left]
 have c0:(∫ q,⟪ζ q,(bisectionShiftOp d μ X0 r hr hΦ A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp' ξ) q⟫_ℂ ∂nL) =
   ∫ q in ⋃ n,Gn n,⟪ζ q,(bisectionShiftOp d μ X0 r hr hΦ A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp' ξ) q⟫_ℂ ∂nL := by
  rw [<- integral_indicator (MeasurableSet.iUnion a0)]
  have a5:MSt (transversalRel d X0) := by
   have d4:transversalRel d X0=⋃ n:ℕ,(fun x:X0=>(x,D.φ n x)) '' D.E n := by
    ext ⟨x,y⟩;simp only [mem_iUnion,mem_image,D.hcover]
    exact ⟨fun ⟨n,hxE,hφ⟩=>⟨n,x,hxE,Prod.ext rfl hφ⟩,
     fun ⟨n,z,hzE,hEq⟩=>by cases hEq;exact ⟨n,hzE,rfl⟩⟩
   rw [d4];refine MeasurableSet.iUnion fun n=>?_
   have l1:(fun x:X0=>(x,D.φ n x)) '' D.E n =
     (D.E n ×ˢ Set.univ) ∩ ((fun p:X0 × X0=>(D.φ n p.1,p.2)) ⁻¹' Set.diagonal X0) := by
    ext ⟨x,y⟩;simp only [mem_image,mem_inter_iff,mem_prod,mem_univ,and_true,mPI,Set.mem_diagonal_iff]
    exact ⟨fun ⟨z,hz,hEq⟩=>by cases hEq;exact ⟨hz,rfl⟩,fun ⟨hx,hy⟩=>⟨x,hx,Prod.ext rfl hy⟩⟩
   rw [l1]
   exact ((D.hE_meas n).prod mSU).inter
    ((q8 X0).preimage (((D.hφ_meas n).comp measurable_fst).prodMk measurable_snd))
  have e6:∀ᵐ q ∂nL,q ∈ transversalRel d X0 := by
   rw [ae_iff];dsimp only [nL]
   rw [show {a:X0 × X0 | ¬ a ∈ transversalRel d X0}=(transversalRel d X0)ᶜ from rfl,
    j7 hr hΦ D,Measure.sum_apply _ a5.compl]
   refine tsum_eq_zero.mpr fun n=>?_
   have f6:Mbl (fun x:X0=>(x,D.φ n x)):=measurable_id.prodMk (D.hφ_meas n)
   rw [map_apply f6 a5.compl,Measure.restrict_apply (a5.compl.preimage f6)]
   have l2:((fun x:X0=>(x,D.φ n x)) ⁻¹' (transversalRel d X0)ᶜ) ∩ D.E n=∅ := by
    ext x;simp only [mem_inter_iff,mPI,Set.mem_compl_iff,Set.mem_empty_iff_false,iff_false,not_and];intro hnot hxE;exact hnot ((D.hcover x (D.φ n x)).mpr ⟨n,hxE,rfl⟩)
   rw [l2,measure_empty]
  refine integral_congr_ae ?_
  filter_upwards [z3 hr hΦ A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp' ξ,e6] with q hBop hqR
  by_cases hq:q ∈ ⋃ n,Gn n
  · rw [iOM hq]
  · rw [iNM hq]
    have l9:q ∉ B' ×ˢ (Set.univ:Set X0):=fun hmem=>by
     obtain ⟨n,hxE,hφq⟩:=(D.hcover q.1 q.2).mp hqR;exact hq (mem_iUnion.mpr ⟨n,q.1,⟨hmem.1,hxE⟩,Prod.ext rfl hφq⟩)
    rw [hBop,iNM l9,inner_zero_right]
 have a1:Integrable (fun p=>⟪(W0 ζ) p,(Mg (Ut (PA (W0 ξ)))) p⟫_ℂ) nM :=
  L2.integrable_inner (W0 ζ) (Mg (Ut (PA (W0 ξ))))
 have b0:Integrable (fun q=>⟪ζ q,(bisectionShiftOp d μ X0 r hr hΦ A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp' ξ) q⟫_ℂ) nL :=
  L2.integrable_inner ζ _
 rw [b9,c0,integral_iUnion a9 c3 a1.integrableOn,integral_iUnion a0 a8 b0.integrableOn]
 refine tsum_congr fun n=>?_
 let ρ:=(m0.restrict (B' ∩ D.E n)).prod (vB.prod vB)
 let a3:X0 × (B0 × B0) -> Ω × (Fin d -> ℝ) :=
  fun q=>(q.2.1.1 +ᵥ (q.1:Ω),D.τ n q.1+q.2.2.1 - q.2.1.1)
 have a2:=q18 hFr hr hΦ hU D n (hB'.inter (D.hE_meas n)) inter_subset_right
 have h9:Measure.QuasiMeasurePreserving a3 ρ nM :=
  ⟨a2.measurable,a2.map_eq ▸ restrict_le_self.absolutelyContinuous⟩
 have b3:=q86 hr hΦ D n (hB'.inter (D.hE_meas n)) inter_subset_right
 have c8:Measure.QuasiMeasurePreserving (fun y:X0=>(y,D.φ n y)) (m0.restrict (B' ∩ D.E n)) nL :=
  ⟨b3.measurable,b3.map_eq ▸ restrict_le_self.absolutelyContinuous⟩
 rw [<- a2.map_eq,integral_map a2.measurable.aemeasurable (a1.aestronglyMeasurable.mono_measure (a2.map_eq ▸ restrict_le_self))];rw [<- b3.map_eq,integral_map b3.measurable.aemeasurable (b0.aestronglyMeasurable.mono_measure (b3.map_eq ▸ restrict_le_self))]
 have d5:∀ᵐ y ∂(m0.restrict (B' ∩ D.E n)),y ∈ B' ∩ D.E n :=
  ae_restrict_mem (hB'.inter (D.hE_meas n))
 have d6:(∫ y,⟪ζ (y,D.φ n y),(bisectionShiftOp d μ X0 r hr hΦ A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp' ξ) (y,D.φ n y)⟫_ℂ ∂(m0.restrict (B' ∩ D.E n))) =
   ∫ y,⟪ζ (y,D.φ n y),ξ (ψ y,D.φ n y)⟫_ℂ ∂(m0.restrict (B' ∩ D.E n)) := by
  refine integral_congr_ae ?_
  filter_upwards [c8.ae_eq_comp (z3 hr hΦ A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp' ξ),d5] with y hyBop hyBE
  dsimp only [Function.comp_apply] at hyBop;rw [hyBop,iOM (show (y,D.φ n y) ∈ B' ×ˢ (Set.univ:Set X0) from ⟨hyBE.1,trivial⟩)]
 rw [d6]
 have c1:MPr (fun p:Ω × (Fin d -> ℝ)=>((-t) +ᵥ p.1,p.2 - (-t))) nM nM :=
  w9 (μ:=μ) (-t)
 have a6:=c1.quasiMeasurePreserving.comp h9
 have hBE_ae_ρ:∀ᵐ q ∂ρ,q.1 ∈ B' ∩ D.E n := by
  rw [ae_iff]
  have h0:ρ ((B' ∩ D.E n)ᶜ ×ˢ Set.univ)=0 := by rw [prod_prod,Measure.restrict_apply (hB'.inter (D.hE_meas n)).compl,Set.compl_inter_self,measure_empty,zero_mul]
  exact measure_mono_null (fun q (hq:¬ q.1 ∈ B' ∩ D.E n)=>(⟨hq,trivial⟩:q ∈ (B' ∩ D.E n)ᶜ ×ˢ Set.univ)) h0
 have b6:(fun q=>⟪(W0 ζ) (a3 q),(Mg (Ut (PA (W0 ξ)))) (a3 q)⟫_ℂ) =ᵐ[ρ]
   fun q=>(((L ^ d:ℝ) ^ 2*cF q.1)⁻¹:ℂ) *
    (if q.2.1.1+(τ q.1 - t) ∈ B0 then (1:ℂ) else 0)*⟪ζ (q.1,D.φ n q.1),ξ (ψ q.1,D.φ n q.1)⟫_ℂ := by
  filter_upwards [h9.ae_eq_comp (w8 hFr hr hΦ hU ζ),h9.ae_eq_comp (q2 g h7 ((2:ℝ) ^ d) b5 (Ut (PA (W0 ξ)))),h9.ae_eq_comp (k9 (μ:=μ) (-t) (PA (W0 ξ))),a6.ae_eq_comp (q38 hΦ hA' (W0 ξ)),a6.ae_eq_comp (w8 hFr hr hΦ hU ξ),hBE_ae_ρ] with
    ⟨y,⟨b,hb⟩,⟨b',hb'⟩⟩ hWζ hMg hUt hPA hWξ hyBE
  dsimp only [Function.comp_apply,a3] at hWζ hMg hUt hPA hWξ ⊢
  have c9:b +ᵥ (y:Ω) ∈ v7 d X0 r:=mem_iUnion.mpr ⟨0,by
   simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ (b +ᵥ (y:Ω)) ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(y,⟨b,a4 hb⟩),rfl⟩⟩
  have b8:iF (b +ᵥ (y:Ω))=(y,⟨b,a4 hb⟩):=z2 hr hΦ h6 (y,⟨b,a4 hb⟩)
  have c4:(D.τ n y+b' - b) +ᵥ (b +ᵥ (y:Ω))=b' +ᵥ (D.φ n y:Ω) := by rw [<- add_vadd,<- (D.hEF n y hyBE.2).2.2,<- add_vadd];congr 1;abel
  have a7:iF (b' +ᵥ (D.φ n y:Ω))=(D.φ n y,⟨b',a4 hb'⟩):=z2 hr hΦ h6 (D.φ n y,⟨b',a4 hb'⟩)
  have e7:(b +ᵥ (y:Ω),D.τ n y+b' - b) ∈ q9 d X0 r :=
   (j3 (X0:=X0) hr _).mpr ⟨⟨(y,⟨b,a4 hb⟩),⟨trivial,hb⟩,rfl⟩,
    by rw [c4];exact ⟨(D.φ n y,⟨b',a4 hb'⟩),⟨trivial,hb'⟩,rfl⟩⟩
  have e8:q7 d X0 r hr h6 (b +ᵥ (y:Ω),D.τ n y+b' - b)=(y,D.φ n y) := by
   dsimp only [q7,z4];rw [if_pos c9,c4];dsimp only;dsimp only [iF] at b8 a7;rw [b8,a7]
  have d7:g (b +ᵥ (y:Ω))=((cF y)⁻¹:ℂ) := by
   dsimp only [g];rw [iOM (show b +ᵥ (y:Ω) ∈ UB' from ⟨(y,⟨b,a4 hb⟩),⟨hyBE.1,hb⟩,rfl⟩),b8]
  have h8:b+(τ y - t) ∈ openCube d r:=fun i _=>by
   have f7:=hb i trivial;simp only [Set.mem_Ico] at f7;have n0:=abs_lt.mp (hτ_close y hyBE.1 i);simp only [Set.mem_Ioo,Pi.add_apply,Pi.sub_apply];dsimp only [L] at f7 b4 f0
   constructor <;> linarith
  have hp1':(-t) +ᵥ (b +ᵥ (y:Ω))=(b+(τ y - t)) +ᵥ (ψ y:Ω) := by rw [<- hτ_vadd y hyBE.1,<- add_vadd,<- add_vadd];congr 1;abel
  have hinv1':iF ((-t) +ᵥ (b +ᵥ (y:Ω)))=(ψ y,⟨b+(τ y - t),h8⟩) := by rw [hp1'];exact z2 hr hΦ h6 (ψ y,⟨b+(τ y - t),h8⟩)
  have hpt2':(D.τ n y+b' - b - (-t)) +ᵥ ((-t) +ᵥ (b +ᵥ (y:Ω)))=b' +ᵥ (D.φ n y:Ω) := by rw [<- add_vadd,<- c4];congr 1;abel
  have hmemUA':(-t) +ᵥ (b +ᵥ (y:Ω)) ∈ UA' ↔ b+(τ y - t) ∈ B0 := by
   constructor
   · rintro ⟨⟨x',c'⟩,⟨_,hc'⟩,hEq⟩
     have l3:(x',c')=(ψ y,⟨b+(τ y - t),h8⟩) :=
      hΦ.injective (hEq.trans hp1')
     have e9:c'.1=b+(τ y - t):=congrArg (fun z:X0 × openCube d r=>z.2.1) l3
     exact e9 ▸ hc'
   · intro hbv;exact ⟨(ψ y,⟨b+(τ y - t),h8⟩),⟨(hBA' y hyBE.1).1,hbv⟩,hp1'.symm⟩
  change ⟪(q5 d μ hFr X0 r hr hΦ hU ζ) (b +ᵥ (y:Ω),D.τ n y+b' - b),(Mg (Ut (PA (W0 ξ)))) (b +ᵥ (y:Ω),D.τ n y+b' - b)⟫_ℂ=_;rw [hWζ,iOM e7,e8,hMg,d7,hUt,hPA]
  change ⟪(((r / 3) ^ d:ℝ)⁻¹:ℂ)*ζ (y,D.φ n y),
   ((cF y)⁻¹:ℂ)*((flowBoxMap (d:=d) X0 r '' (A' ×ˢ {b:openCube d r | b.1 ∈ q3 d (r / 3)})).indicator (fun _=>(1:ℂ)) ((-t) +ᵥ (b +ᵥ (y:Ω))) *
   (q5 d μ hFr X0 r hr hΦ hU ξ) ((-t) +ᵥ (b +ᵥ (y:Ω)),D.τ n y+b' - b - (-t)))⟫_ℂ=_
  rw [hWξ]
  by_cases hbv:b+(τ y - t) ∈ B0
  · rw [if_pos hbv,iOM (hmemUA'.mpr hbv),one_mul]
    have hmemD':((-t) +ᵥ (b +ᵥ (y:Ω)),D.τ n y+b' - b - (-t)) ∈ q9 d X0 r :=
     (j3 (X0:=X0) hr _).mpr
      ⟨⟨(ψ y,⟨b+(τ y - t),h8⟩),⟨trivial,hbv⟩,hp1'.symm⟩,
       by rw [hpt2'];exact ⟨(D.φ n y,⟨b',a4 hb'⟩),⟨trivial,hb'⟩,rfl⟩⟩
    have hsat':(-t) +ᵥ (b +ᵥ (y:Ω)) ∈ v7 d X0 r:=mem_iUnion.mpr ⟨0,by
     simp only [mPI,Pi.zero_apply,Rat.cast_zero];change (0:Fin d -> ℝ) +ᵥ ((-t) +ᵥ (b +ᵥ (y:Ω))) ∈ Set.range (flowBoxMap (d:=d) X0 r);rw [zero_vadd];exact ⟨(ψ y,⟨b+(τ y - t),h8⟩),hp1'.symm⟩⟩
    have hunb':q7 d X0 r hr h6 ((-t) +ᵥ (b +ᵥ (y:Ω)),D.τ n y+b' - b - (-t))=(ψ y,D.φ n y) := by
     dsimp only [q7,z4];rw [if_pos hsat',hpt2'];dsimp only;dsimp only [iF] at hinv1' a7;rw [hinv1',a7]
    rw [iOM hmemD',hunb'];simp only [RCLike.inner_apply,map_mul,map_inv₀,conj_ofReal,L];push_cast;ring
  · rw [if_neg hbv,iNM (mt hmemUA'.mp hbv),zero_mul,mul_zero,
     inner_zero_right,mul_zero,zero_mul]
 have hint_ρ:Integrable (fun q=>⟪(W0 ζ) (a3 q),(Mg (Ut (PA (W0 ξ)))) (a3 q)⟫_ℂ) ρ := by
  have h1:Integrable (fun p=>⟪(W0 ζ) p,(Mg (Ut (PA (W0 ξ)))) p⟫_ℂ) (ρ.map a3) := by rw [a2.map_eq];exact a1.integrableOn
  exact (integrable_map_measure h1.1 a2.measurable.aemeasurable).mp h1
 rw [integral_congr_ae b6,integral_prod _ (hint_ρ.congr b6)]
 refine integral_congr_ae ?_
 filter_upwards [d5] with y hyBE
 simp_rw [integral_mul_const,integral_const_mul]
 have m1:(∫ p:B0 × B0,(if p.1.1+(τ y - t) ∈ B0 then (1:ℂ) else 0) ∂(vB.prod vB)) =
   (((L ^ d:ℝ) ^ 2*cF y:ℝ):ℂ) := by
  have m2:Integrable (fun p:B0 × B0=>if p.1.1+(τ y - t) ∈ B0 then (1:ℂ) else 0) (vB.prod vB) := by
   have l4:MSt {p:B0 × B0 | p.1.1+(τ y - t) ∈ B0} :=
    c5.preimage ((measurable_subtype_coe.comp measurable_fst).add mCs)
   exact (integrable_const (1:ℂ)).indicator l4 |>.congr (Filter.Eventually.of_forall fun p=>by
    by_cases hp:p.1.1+(τ y - t) ∈ B0 <;> simp [hp])
  rw [integral_prod (fun p:B0 × B0=>if p.1.1+(τ y - t) ∈ B0 then (1:ℂ) else 0) m2]
  have d8:∀ x:B0,(∫ _:B0,(if x.1+(τ y - t) ∈ B0 then (1:ℂ) else 0) ∂vB) =
    ((L ^ d:ℝ):ℂ)*(if x.1+(τ y - t) ∈ B0 then (1:ℂ) else 0):=fun x=>by
   rw [integral_const,real_def,f3,toReal_ofReal d0.le,real_smul]
  simp_rw [d8];rw [integral_const_mul]
  have d9:MSt {b:B0 | b.1+(τ y - t) ∈ B0} :=
   c5.preimage (measurable_subtype_coe.add mCs)
  have h1:(∫ b:B0,(if b.1+(τ y - t) ∈ B0 then (1:ℂ) else 0) ∂vB) =
    (((L ^ d*cF y:ℝ):ℂ)) := by
   rw [show (fun b:B0=>if b.1+(τ y - t) ∈ B0 then (1:ℂ) else 0) =
     {b:B0 | b.1+(τ y - t) ∈ B0}.indicator (fun _=>(1:ℂ)) from
    funext fun b=>by by_cases hb:b.1+(τ y - t) ∈ B0 <;> simp [hb]]
   rw [integral_indicator_const _ d9,real_def,
    z13 b4 (τ y - t) (fun i=>hτ_close y hyBE.1 i)]
   change (ENNReal.ofReal (L ^ d*cF y)).toReal • (1:ℂ)=(((L ^ d*cF y:ℝ):ℂ));rw [toReal_ofReal (mul_nonneg d0.le (c2 y hyBE.1).le),real_smul,mul_one]
  rw [h1];push_cast;ring
 rw [m1]
 have m3:(((L ^ d:ℝ) ^ 2*cF y:ℝ):ℂ) ≠ 0 := by exact_mod_cast (mul_pos (sq_pos_of_pos d0) (c2 y hyBE.1)).ne'
 have m4:((((L ^ d:ℝ) ^ 2*cF y:ℝ):ℂ))⁻¹*(((L ^ d:ℝ) ^ 2*cF y:ℝ):ℂ)=1 :=
  inv_mul_cancel₀ m3
 have m5:(((L ^ d:ℝ) ^ 2*cF y)⁻¹:ℂ)*(((L ^ d:ℝ) ^ 2*cF y:ℝ):ℂ)=1 := by simpa [ofReal_inv] using m4
 rw [m5,one_mul]
private lemma q77 [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0)
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0)
  (A B:Set X0) (hA:MSt A) (hB:MSt B)
  (φ ψ:X0 -> X0) (hφ:Mbl φ) (hψ:Mbl ψ)
  (hAB:∀ x ∈ A,φ x ∈ B /\ ψ (φ x)=x)
  (hBA:∀ y ∈ B,ψ y ∈ A /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0)
  (hmp:MPr ψ ((transverseMeasure (d:=d) μ X0 r).restrict B) ((transverseMeasure (d:=d) μ X0 r).restrict A)) :
  let W0:=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap
  let q:=cornerProj d μ X0 r hr hΦ hU
  ∃ T ∈ transformationGroupVN d μ,q*T=T /\ T*q=T ∧ (adjoint W0).comp (T.comp W0) =
    bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmp := by
 classical
 intro W0 q;let L:ℝ:=r / 3
 have d9:0 < L := by positivity
 let m0:=transverseMeasure (d:=d) μ X0 r;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let nL:=transversalLeftMeasure d μ X0 r hr hΦ;obtain ⟨D⟩:=w2 (d:=d) (μ:=μ) hFr hr hΦ (q0 hU);obtain ⟨eQ₀,heQ₀⟩:=exists_surjective_nat (Fin d -> ℚ)
 let eQ:ℕ -> (Fin d -> ℝ):=fun k i=>(eQ₀ k i:ℝ)
 let Cm:ℕ -> Set X0:=fun m =>
  let n:=(Nat.unpair m).1;let k:=(Nat.unpair m).2
  B ∩ (ψ ⁻¹' D.E n) ∩ ((fun y=>(D.φ n (ψ y),y)) ⁻¹' Set.diagonal X0) ∩
   ⋂ i:Fin d,{y:X0 | |D.τ n (ψ y) i - eQ k i| < L / 2}
 have a7:∀ m,MSt (Cm m):=fun m=>by
  let n:=(Nat.unpair m).1;let k:=(Nat.unpair m).2
  refine ((hB.inter ((D.hE_meas n).preimage hψ)).inter ((q8 X0).preimage (((D.hφ_meas n).comp hψ).prodMk measurable_id))).inter ?_
  refine MeasurableSet.iInter fun i=>?_
  exact isOpen_Iio.measurableSet.preimage
   ((((measurable_pi_apply i).comp ((D.hτ_meas n).comp hψ)).sub mCs).abs)
 let Bm:ℕ -> Set X0:=fun m=>Cm m \ ⋃ j < m,Cm j
 have h7:∀ m,MSt (Bm m):=fun m =>
  (a7 m).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _=>a7 j)
 have a0:∀ m,Bm m ⊆ B:=fun m _ hy=>hy.1.1.1.1
 have a1:Pairwise (Function.onFun Disjoint Bm):=fun m₁ m₂ hne=>Set.disjoint_left.mpr fun y h1 h2=>by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.2 (Set.mem_iUnion₂.mpr ⟨m₁,hlt,h1.1⟩)
  · exact h1.2 (Set.mem_iUnion₂.mpr ⟨m₂,hgt,h2.1⟩)
 have a9:⋃ m,Bm m=B := by
  ext y;simp only [mem_iUnion];constructor
  · rintro ⟨m,hm⟩;exact a0 m hm
  · intro hyB
    have b9:∃ m:ℕ,y ∈ Cm m := by
     obtain ⟨n,hψE,hφy⟩:=(D.hcover (ψ y) y).mp (hBA y hyB).2.2
     have d0:∀ i:Fin d,∃ q:ℚ,|D.τ n (ψ y) i - (q:ℝ)| < L / 2:=fun i=>by
      obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show D.τ n (ψ y) i - L / 2 < D.τ n (ψ y) i+L / 2 by linarith)
      exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
     choose qf hqf using d0
     obtain ⟨k,hk⟩:=heQ₀ qf
     refine ⟨Nat.pair n k,?_⟩
     refine ⟨⟨⟨hyB,by simpa [Nat.unpair_pair] using hψE⟩,?_⟩,?_⟩
     · simp only [Nat.unpair_pair,mPI,Set.mem_diagonal_iff];exact hφy
     · refine Set.mem_iInter.mpr fun i=>?_
       simp only [Nat.unpair_pair,mem_ofPred_eq,eQ,hk];exact hqf i
    let m:=Nat.find b9
    refine ⟨m,Nat.find_spec b9,?_⟩
    intro hprev;rcases Set.mem_iUnion₂.mp hprev with ⟨j,hjm,hj⟩;exact Nat.find_min b9 hjm hj
 let Am:ℕ -> Set X0:=fun m=>A ∩ φ ⁻¹' Bm m
 have h6:∀ m,MSt (Am m):=fun m=>hA.inter ((h7 m).preimage hφ)
 have b3:Pairwise (Function.onFun Disjoint Am):=fun m₁ m₂ hne=>Set.disjoint_left.mpr fun x h1 h2 =>
  Set.disjoint_left.mp (a1 hne) h1.2 h2.2
 have a4:∀ m x,x ∈ Am m -> φ x ∈ Bm m /\ ψ (φ x)=x:=fun m x hx=>⟨hx.2,(hAB x hx.1).2⟩
 have a2:∀ m y,y ∈ Bm m -> ψ y ∈ Am m /\ φ (ψ y)=y /\ (ψ y,y) ∈ transversalRel d X0:=fun m y hy =>
  have h1:=hBA y (a0 m hy)
  ⟨⟨h1.1,by simp only [mPI,h1.2.1];exact hy⟩,h1.2⟩
 have a5:∀ m,MPr ψ (m0.restrict (Bm m)) (m0.restrict (Am m)):=fun m =>
  ⟨hψ,Measure.ext fun s hs=>by
   rw [map_apply hψ hs,Measure.restrict_apply (hs.preimage hψ),Measure.restrict_apply hs]
   have d1:ψ ⁻¹' s ∩ Bm m=ψ ⁻¹' (s ∩ Am m) ∩ B := by
    ext y;simp only [mem_inter_iff,mPI]
    exact ⟨fun ⟨hys,hyBm⟩=>⟨⟨hys,(a2 m y hyBm).1⟩,a0 m hyBm⟩,
     fun ⟨⟨hys,hyAm⟩,hyB⟩=>⟨hys,by have:=hyAm.2;simpa [(hBA y hyB).2.1] using this⟩⟩
   rw [d1,<- Measure.restrict_apply ((hs.inter (h6 m)).preimage hψ),<- map_apply hψ (hs.inter (h6 m)),hmp.map_eq,Measure.restrict_apply (hs.inter (h6 m)),Set.inter_assoc,Set.inter_eq_left.mpr inter_subset_left]⟩
 have c0:∀ m:ℕ,∃ S ∈ transformationGroupVN d μ,q*S=S /\ S*q=S ∧
   j0 d μ X0 r hΦ (Bm m) (h7 m)*S=S ∧
   S*j0 d μ X0 r hΦ (Am m) (h6 m)=S ∧
   ‖S‖ <= (2:ℝ) ^ d ∧
   (adjoint W0).comp (S.comp W0)=bisectionShiftOp d μ X0 r hr hΦ (Am m) (Bm m) (h6 m) (h7 m) φ ψ hφ hψ
     (a4 m) (a2 m) (a5 m):=fun m=>by
  let n:=(Nat.unpair m).1;let k:=(Nat.unpair m).2
  refine z14 hFr hr hΦ hU (Am m) (Bm m) (h6 m) (h7 m)
   φ ψ hφ hψ (a4 m) (a2 m) (a5 m) (eQ k) (fun y=>D.τ n (ψ y)) ((D.hτ_meas n).comp hψ)
   (fun y hy=>?_) (fun y hy i=>?_)
  · have h1:=hy.1.1.1.2;have h2:D.φ n (ψ y)=y:=hy.1.1.2;have h3:=(D.hEF n (ψ y) h1).2.2
    rwa [h2] at h3
  · exact Set.mem_iInter.mp hy.1.2 i
 choose Sm hSmM hqSm hSmq hPBSm hSmPA hSm_norm hSm_lift using c0
 let PA:ℕ -> (Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM):=fun m=>j0 d μ X0 r hΦ (Am m) (h6 m)
 let PB:ℕ -> (Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM):=fun m=>j0 d μ X0 r hΦ (Bm m) (h7 m)
 have b4:∀ {m₁ m₂},m₁ ≠ m₂ -> ∀ u v,⟪Sm m₁ u,Sm m₂ v⟫_ℂ=0:=fun {m₁ m₂} hne u v=>by
  have h1:Sm m₁ u=PB m₁ (Sm m₁ u):=(congrArg (fun A:_ →L[ℂ] _=>A u) (hPBSm m₁)).symm
  have h2:Sm m₂ v=PB m₂ (Sm m₂ v):=(congrArg (fun A:_ →L[ℂ] _=>A v) (hPBSm m₂)).symm
  rw [h1,h2,<- aIR (PB m₁),<- sEA,(w5 hΦ (h7 m₁)).isSelfAdjoint.star_eq];change ⟪Sm m₁ u,(PB m₁*PB m₂) (Sm m₂ v)⟫_ℂ=0;rw [q33 hΦ (h7 m₁) (h7 m₂) (a1 hne),ContinuousLinearMap.zero_apply,inner_zero_right]
 have b5:∀ {m₁ m₂},m₁ ≠ m₂ -> ∀ v,⟪PA m₁ v,PA m₂ v⟫_ℂ=0:=fun {m₁ m₂} hne v=>by
  rw [<- aIR (PA m₁),<- sEA,(w5 hΦ (h6 m₁)).isSelfAdjoint.star_eq];change ⟪v,(PA m₁*PA m₂) v⟫_ℂ=0;rw [q33 hΦ (h6 m₁) (h6 m₂) (b3 hne),ContinuousLinearMap.zero_apply,inner_zero_right]
 have a3:∀ (F:Finset ℕ) (v:Lp ℂ 2 nM),∑ m ∈ F,‖PA m v‖ ^ 2 <= ‖v‖ ^ 2:=fun F v=>by
  have a6:‖∑ m ∈ F,PA m v‖ ^ 2=∑ m ∈ F,‖PA m v‖ ^ 2 := by
   have h1:(‖∑ m ∈ F,PA m v‖ ^ 2:ℝ)=(⟪∑ m ∈ F,PA m v,∑ m ∈ F,PA m v⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K];norm_cast
   rw [h1,sum_inner,re_sum]
   refine Finset.sum_congr rfl fun m hm=>?_
   rw [inner_sum,Finset.sum_eq_single m (fun j _ hj=>b5 (Ne.symm hj) v) (fun h=>absurd hm h),
    inner_self_eq_norm_sq_to_K];norm_cast
  rw [<- a6]
  have c1:(‖∑ m ∈ F,PA m v‖ ^ 2:ℝ)=(⟪v,∑ m ∈ F,PA m v⟫_ℂ).re := by
   rw [a6,inner_sum,re_sum]
   refine Finset.sum_congr rfl fun m _=>?_
   have d3:(‖PA m v‖ ^ 2:ℝ)=(⟪PA m v,PA m v⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K];norm_cast
   rw [d3,<- aIR (PA m),<- sEA,(w5 hΦ (h6 m)).isSelfAdjoint.star_eq]
   exact congrArg Complex.re (congrArg (inner ℂ v)
    (congrArg (fun f:_ →L[ℂ] _=>f v) (w5 hΦ (h6 m)).isIdempotentElem))
  have e0:‖∑ m ∈ F,PA m v‖ ^ 2 <= ‖v‖*‖∑ m ∈ F,PA m v‖ := by rw [c1];exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have d2:‖∑ m ∈ F,PA m v‖ <= ‖v‖ := by
   by_cases hz:‖∑ m ∈ F,PA m v‖=0
   · rw [hz];exact norm_nonneg v
   · nlinarith [norm_nonneg (∑ m ∈ F,PA m v),lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)]
  nlinarith [norm_nonneg (∑ m ∈ F,PA m v),norm_nonneg v]
 have a8:∀ (F:Finset ℕ) (v:Lp ℂ 2 nM),
   ‖∑ m ∈ F,Sm m v‖ ^ 2 <= ((2:ℝ) ^ d) ^ 2*∑ m ∈ F,‖PA m v‖ ^ 2:=fun F v=>by
  have a6:‖∑ m ∈ F,Sm m v‖ ^ 2=∑ m ∈ F,‖Sm m v‖ ^ 2 := by
   have h1:(‖∑ m ∈ F,Sm m v‖ ^ 2:ℝ)=(⟪∑ m ∈ F,Sm m v,∑ m ∈ F,Sm m v⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K];norm_cast
   rw [h1,sum_inner,re_sum]
   refine Finset.sum_congr rfl fun m hm=>?_
   rw [inner_sum,Finset.sum_eq_single m (fun j _ hj=>b4 (Ne.symm hj) v v) (fun h=>absurd hm h),
    inner_self_eq_norm_sq_to_K];norm_cast
  rw [a6,Finset.mul_sum]
  refine Finset.sum_le_sum fun m _=>?_
  have h1:‖Sm m v‖ <= (2:ℝ) ^ d*‖PA m v‖ := by
   rw [<- congrArg (fun A:_ →L[ℂ] _=>A v) (hSmPA m)]
   exact (le_opNorm (Sm m) (PA m v)).trans
    (mul_le_mul_of_nonneg_right (hSm_norm m) (norm_nonneg _))
  nlinarith [norm_nonneg (Sm m v),norm_nonneg (PA m v)]
 have h9:∀ v:Lp ℂ 2 nM,Summable (fun m=>Sm m v):=fun v=>by
  have b6:Summable (fun m=>‖PA m v‖ ^ 2) :=
   summable_of_sum_le (c:=‖v‖ ^ 2) (fun _=>sq_nonneg _) (fun F=>a3 F v)
  rw [summable_iff_vanishing_norm];intro ε hε
  have hε2:0 < ε ^ 2 / (((2:ℝ) ^ d) ^ 2) := by positivity
  obtain ⟨s,hs⟩:=(summable_iff_vanishing_norm.mp b6) _ hε2
  refine ⟨s,fun t ht=>?_⟩
  have c2:∑ m ∈ t,‖PA m v‖ ^ 2 < ε ^ 2 / (((2:ℝ) ^ d) ^ 2) := by
   have h1:=hs t ht
   rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _)] at h1
  have d4:‖∑ m ∈ t,Sm m v‖ ^ 2 < ε ^ 2 :=
   (a8 t v).trans_lt (by
    have c3:(0:ℝ) < ((2:ℝ) ^ d) ^ 2 := by positivity
    exact (mul_lt_mul_of_pos_left c2 c3).trans_eq (mul_div_cancel₀ _ c3.ne'))
  nlinarith [norm_nonneg (∑ m ∈ t,Sm m v)]
 let T:Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM :=
  LinearMap.mkContinuous
   { toFun:=fun v=>∑' m,Sm m v
     map_add':=fun u v=>by
       simp_rw [map_add];exact (h9 u).tsum_add (h9 v)
     map_smul':=fun c v=>by
       simp_rw [map_smul,RingHom.id_apply];exact ((h9 v).hasSum.const_smul c).tsum_eq }
   ((2:ℝ) ^ d)
   (fun v=>by
    change ‖∑' m,Sm m v‖ <= (2:ℝ) ^ d*‖v‖
    have c8:Filter.Tendsto (fun N=>‖∑ m ∈ Finset.range N,Sm m v‖) Filter.atTop (nhds ‖∑' m,Sm m v‖) :=
     ((h9 v).hasSum.tendsto_sum_nat).norm
    refine le_of_tendsto c8 (Filter.Eventually.of_forall fun N=>?_)
    have d4:‖∑ m ∈ Finset.range N,Sm m v‖ ^ 2 <= ((2:ℝ) ^ d*‖v‖) ^ 2 := by
     calc ‖∑ m ∈ Finset.range N,Sm m v‖ ^ 2 <= ((2:ℝ) ^ d) ^ 2*∑ m ∈ Finset.range N,‖PA m v‖ ^ 2 :=
           a8 (Finset.range N) v
       _ <= ((2:ℝ) ^ d) ^ 2*‖v‖ ^ 2 :=
           mul_le_mul_of_nonneg_left (a3 (Finset.range N) v) (by positivity)
       _=((2:ℝ) ^ d*‖v‖) ^ 2 := by ring
    have d5:0 <= (2:ℝ) ^ d*‖v‖:=mul_nonneg (by positivity) (norm_nonneg v)
    nlinarith [norm_nonneg (∑ m ∈ Finset.range N,Sm m v),d5])
 have h8:∀ v:Lp ℂ 2 nM,
   Filter.Tendsto (fun N=>(∑ m ∈ Finset.range N,Sm m) v) Filter.atTop (nhds (T v)):=fun v=>by
  have b0:(fun N=>(∑ m ∈ Finset.range N,Sm m) v)=fun N=>∑ m ∈ Finset.range N,Sm m v := by funext N;simp [ContinuousLinearMap.sum_apply]
  rw [b0];exact (h9 v).hasSum.tendsto_sum_nat
 have d6:T ∈ transformationGroupVN d μ :=
  q52 (fun N=>sum_mem fun m _=>hSmM m) h8
 have d7:q*T=T:=ContinuousLinearMap.ext fun v =>
  tendsto_nhds_unique ((q.continuous.tendsto (T v)).comp (h8 v))
   (by
    have b0:(fun N=>q ((∑ m ∈ Finset.range N,Sm m) v))=fun N=>(∑ m ∈ Finset.range N,Sm m) v := by
     funext N;simp only [ContinuousLinearMap.sum_apply,map_sum]
     refine Finset.sum_congr rfl fun m _=>congrArg (fun A:_ →L[ℂ] _=>A v) (hqSm m)
    exact (h8 v).congr fun N=>(congrFun b0 N).symm)
 have d8:T*q=T:=ContinuousLinearMap.ext fun v =>
  tendsto_nhds_unique (h8 (q v))
   (by
    have b0:(fun N=>(∑ m ∈ Finset.range N,Sm m) (q v))=fun N=>(∑ m ∈ Finset.range N,Sm m) v := by
     funext N;simp only [ContinuousLinearMap.sum_apply]
     refine Finset.sum_congr rfl fun m _=>congrArg (fun A:_ →L[ℂ] _=>A v) (hSmq m)
    exact (h8 v).congr fun N=>(congrFun b0 N).symm)
 refine ⟨T,d6,d7,d8,ContinuousLinearMap.ext fun ξ=>ext_inner_left ℂ fun ζ=>?_⟩
 have c4:Filter.Tendsto (fun N=>∑ m ∈ Finset.range N,
   ⟪ζ,bisectionShiftOp d μ X0 r hr hΦ (Am m) (Bm m) (h6 m) (h7 m) φ ψ hφ hψ (a4 m) (a2 m) (a5 m) ξ⟫_ℂ)
   Filter.atTop (nhds ⟪ζ,(adjoint W0) (T (W0 ξ))⟫_ℂ) := by
  have h1:=(((innerSL ℂ ζ).continuous.comp (adjoint W0).continuous).tendsto (T (W0 ξ))).comp
   (h8 (W0 ξ))
  refine h1.congr fun N=>?_
  simp only [Function.comp_apply,ContinuousLinearMap.sum_apply,map_sum,inner_sum]
  refine Finset.sum_congr rfl fun m _=>congrArg (inner ℂ ζ) (congrArg (fun A:_ →L[ℂ] _=>A ξ) (hSm_lift m))
 have c5:Filter.Tendsto (fun N=>∑ m ∈ Finset.range N,
   ⟪ζ,bisectionShiftOp d μ X0 r hr hΦ (Am m) (Bm m) (h6 m) (h7 m) φ ψ hφ hψ (a4 m) (a2 m) (a5 m) ξ⟫_ℂ)
   Filter.atTop (nhds ⟪ζ,bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmp ξ⟫_ℂ) := by
  let Bop:=bisectionShiftOp d μ X0 r hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmp
  have b7:∀ m,⟪ζ,bisectionShiftOp d μ X0 r hr hΦ (Am m) (Bm m) (h6 m) (h7 m)
    φ ψ hφ hψ (a4 m) (a2 m) (a5 m) ξ⟫_ℂ =
    ∫ p in Bm m ×ˢ (Set.univ:Set X0),⟪ζ p,(Bop ξ) p⟫_ℂ ∂nL:=fun m=>by
   rw [L2.inner_def,<- integral_indicator ((h7 m).prod mSU)]
   refine integral_congr_ae ?_
   filter_upwards [z3 hr hΦ (Am m) (Bm m) (h6 m) (h7 m) φ ψ hφ hψ (a4 m) (a2 m) (a5 m) ξ,z3 hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmp ξ] with p h1 h2
   by_cases hp:p ∈ Bm m ×ˢ (Set.univ:Set X0)
   · rw [iOM hp,h1,iOM hp];dsimp only [Bop];rw [h2,iOM (show p ∈ B ×ˢ (Set.univ:Set X0) from ⟨a0 m hp.1,trivial⟩)]
   · rw [iNM hp,h1,iNM hp,inner_zero_right]
  simp_rw [b7]
  have c9:Pairwise (Function.onFun Disjoint fun m=>Bm m ×ˢ (Set.univ:Set X0)):=fun m₁ m₂ hne =>
   Set.disjoint_left.mpr fun p h1 h2=>Set.disjoint_left.mp (a1 hne) h1.1 h2.1
  have c6:(⋃ m,Bm m ×ˢ (Set.univ:Set X0))=B ×ˢ (Set.univ:Set X0) := by ext p;simp only [mem_iUnion,mem_prod,mem_univ,and_true,<- a9]
  have b8:=hasSum_integral_iUnion (f:=fun p=>⟪ζ p,(Bop ξ) p⟫_ℂ)
   (fun m=>(h7 m).prod mSU) c9
   (L2.integrable_inner ζ (Bop ξ)).integrableOn
  rw [c6] at b8
  have c7:(∫ p in B ×ˢ (Set.univ:Set X0),⟪ζ p,(Bop ξ) p⟫_ℂ ∂nL)=⟪ζ,Bop ξ⟫_ℂ := by
   rw [L2.inner_def,<- integral_indicator (hB.prod mSU)]
   refine integral_congr_ae ?_
   filter_upwards [z3 hr hΦ A B hA hB φ ψ hφ hψ hAB hBA hmp ξ] with p hp
   by_cases hpb:p ∈ B ×ˢ (Set.univ:Set X0)
   · rw [iOM hpb]
   · rw [iNM hpb,hp,iNM hpb,inner_zero_right]
  rw [c7] at b8;exact b8.tendsto_sum_nat
 exact tendsto_nhds_unique c4 c5
end CornerIsomorphism
private lemma q90 {H_M H_R:Type} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M] [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R] (M:VNA H_M) (L_R:VNA H_R) (q q':H_M →L[ℂ] H_M) (hq:IsFullProjection M q) (hq':IsFullProjection M.commutant q') (W0:H_R →L[ℂ] H_M) (hW_inner:∀ ξ ζ:H_R,⟪W0 ξ,W0 ζ⟫_ℂ=⟪ξ,ζ⟫_ℂ) (hWran:W0.comp (adjoint W0)=q*q') (hqW:q.comp W0=W0) (hq'W:q'.comp W0=W0) (F:H_M →L[ℂ] H_M) (hFF:F*F=1) (hFst:star F=F) (hFqF:q'=F*q*F) (hFM:∀ T ∈ M,F*T*F ∈ M.commutant) (S:H_R →L[ℂ] H_R) (hSst:star S=S) (hFW:F.comp W0=W0.comp S) (hLR_mem_of_comm:∀ A:H_R →L[ℂ] H_R,(∀ T ∈ M,q*T=T -> T*q=T → (S*((adjoint W0).comp (T.comp W0))*S)*A=A*(S*((adjoint W0).comp (T.comp W0))*S)) → A ∈ L_R):∃ Θ:(cornerVN M hq.1 hq.2.1).toStarSubalgebra →⋆ₐ[ℂ] L_R.toStarSubalgebra,Function.Injective Θ ∧ ∀ (A:(cornerVN M hq.1 hq.2.1).toStarSubalgebra) (T:H_M →L[ℂ] H_M),(∀ x:(LinearMap.ker q.toLinearMap)ᗮ,(A.1 x:H_M)=q (T x.1)) → (Θ A:H_R →L[ℂ] H_R)=(adjoint W0).comp ((q*T*q).comp W0) := by
 classical
 let Wa:H_M →L[ℂ] H_R:=adjoint W0
 have b3:Wa.comp W0=1 := by
  ext1 ξ;exact ext_inner_left ℂ fun ζ=>by
   rw [cCA,aIR];exact hW_inner ζ ξ
 have b4:Wa.comp F=S.comp Wa := by
  have h1:=congrArg adjoint hFW;rw [adjoint_comp,adjoint_comp,<- sEA,<- sEA,hFst,hSst] at h1;exact h1
 let K:Submodule ℂ H_M:=(LinearMap.ker q.toLinearMap)ᗮ
 have a4:∀ u:H_M,q u ∈ K:=fun u=>by
  rw [mem_orthogonal];intro y hy
  calc ⟪y,q u⟫_ℂ=⟪(star q) y,u⟫_ℂ := by
        rw [sEA,aIL]
    _=⟪q y,u⟫_ℂ := by rw [hq.2.1.isSelfAdjoint.star_eq]
    _=0 := by simp [show q y=0 from hy]
 have h6:∀ x:K,q x.1=x.1:=fun x=>by
  have a3:x.1 - q x.1 ∈ LinearMap.ker q.toLinearMap := by
   change q (x.1 - q x.1)=0;rw [map_sub]
   have:q (q x.1)=q x.1:=congrArg (fun A:H_M →L[ℂ] H_M=>A x.1) hq.2.1.isIdempotentElem
   rw [this,sub_self]
  have h1:⟪x.1 - q x.1,x.1⟫_ℂ=0:=(mem_orthogonal _ _).mp x.2 _ a3;have h2:⟪x.1 - q x.1,q x.1⟫_ℂ=0:=(mem_orthogonal _ _).mp (a4 x.1) _ a3
  have h3:⟪x.1 - q x.1,x.1 - q x.1⟫_ℂ=0 := by rw [inner_sub_right,h1,h2,sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp h3)).symm
 let ιK:K →L[ℂ] H_M:=subtypeL K;let πK:H_M →L[ℂ] K:=q.codRestrict K a4
 let eO:(K →L[ℂ] K) -> (H_M →L[ℂ] H_M):=fun A=>ιK.comp (A.comp πK)
 have a1:∀ A,q*eO A=eO A:=fun A=>ContinuousLinearMap.ext fun u=>h6 (A (πK u))
 have h8:∀ A,eO A*q=eO A:=fun A=>ContinuousLinearMap.ext fun u=>by
  change (A (πK (q u)):H_M)=(A (πK u):H_M)
  congr 2;ext;exact congrArg (fun f:H_M →L[ℂ] H_M=>f u) hq.2.1.isIdempotentElem
 have h7:∀ A,A ∈ cornerVN M hq.1 hq.2.1 -> eO A ∈ M := by
  rintro A ⟨T,hTM,hA⟩
  have b9:eO A=q*T*q:=ContinuousLinearMap.ext fun u=>hA (πK u)
  rw [b9];exact mul_mem (mul_mem hq.1 hTM) hq.1
 have a7:eO 1=q:=ContinuousLinearMap.ext fun _=>rfl
 have a8:∀ A B,eO (A*B)=eO A*eO B:=fun A B=>ContinuousLinearMap.ext fun u=>by
  change (A (B (πK u)):H_M)=(A (πK (B (πK u):H_M)):H_M);congr 2;ext;exact (h6 (B (πK u))).symm
 have a5:∀ A,eO (star A)=star (eO A):=fun A=>by
  refine ContinuousLinearMap.ext fun u=>ext_inner_right ℂ fun v=>?_
  rw [sEA (eO A),aIL]
  have h1:⟪(star A (πK u):H_M),v⟫_ℂ=⟪(star A (πK u):H_M),q v⟫_ℂ := by
   have a3:v - q v ∈ LinearMap.ker q.toLinearMap := by
    change q (v - q v)=0;rw [map_sub,show q (q v)=q v from congrArg (fun f:_ →L[ℂ] _=>f v) hq.2.1.isIdempotentElem,sub_self]
   exact sub_eq_zero.mp (by rw [<- inner_sub_right];exact inner_eq_zero_symm.mp ((mem_orthogonal _ _).mp (star A (πK u)).2 _ a3))
  change ⟪(star A (πK u):H_M),v⟫_ℂ=⟪u,(A (πK v):H_M)⟫_ℂ;rw [h1];change ⟪star A (πK u),πK v⟫_ℂ=⟪u,(A (πK v):H_M)⟫_ℂ;rw [sEA,aIL];change ⟪q u,(A (πK v):H_M)⟫_ℂ=⟪u,(A (πK v):H_M)⟫_ℂ;rw [<- aIR q,<- sEA,hq.2.1.isSelfAdjoint.star_eq,h6 (A (πK v))]
 have a6:∀ (X Y:H_M →L[ℂ] H_M),
   X*q=X -> q'*Y=Y →
   (Wa.comp (X.comp W0))*(Wa.comp (Y.comp W0))=Wa.comp ((X*Y).comp W0):=fun X Y hXq hq'Y=>by
  ext1 ξ;simp only [mul_apply,cCA]
  have h1:W0 (Wa (Y (W0 ξ)))=(q*q') (Y (W0 ξ)):=congrArg (fun f:_ →L[ℂ] _=>f (Y (W0 ξ))) hWran
  rw [h1]
  have d2:X*(q*q')*Y=X*Y := by
   calc X*(q*q')*Y=(X*q)*(q'*Y) := by simp only [mul_assoc]
     _=X*Y := by rw [hXq,hq'Y]
  exact congrArg Wa (congrArg (fun f:_ →L[ℂ] _=>f (W0 ξ)) d2)
 have h9:∀ (X Y:H_M →L[ℂ] H_M),
   X*q=X -> Y ∈ M →
   (Wa.comp (X.comp W0))*(Wa.comp (Y.comp W0))=Wa.comp ((X*Y).comp W0):=fun X Y hXq hYM=>by
  ext1 ξ;simp only [mul_apply,cCA]
  have h1:W0 (Wa (Y (W0 ξ)))=(q*q') (Y (W0 ξ)):=congrArg (fun f:_ →L[ℂ] _=>f (Y (W0 ξ))) hWran
  rw [h1];have hYq':q'*Y=Y*q':=(mem_commutant_iff.mp hq'.1 Y hYM).symm
  have c0:q' (W0 ξ)=W0 ξ:=congrArg (fun f:H_R →L[ℂ] H_M=>f ξ) hq'W
  have h2:X ((q*q') (Y (W0 ξ)))=(X*Y) (W0 ξ) := by
   calc X ((q*q') (Y (W0 ξ)))=(X*(q*q')*Y) (W0 ξ):=rfl
     _=((X*q)*(q'*Y)) (W0 ξ) := by simp only [mul_assoc]
     _=(X*Y) (q' (W0 ξ)) := by rw [hXq,hYq'];rfl
     _=(X*Y) (W0 ξ) := by rw [c0]
  exact congrArg Wa h2
 let To:(K →L[ℂ] K) -> (H_R →L[ℂ] H_R):=fun A=>Wa.comp ((eO A).comp W0)
 have b5:∀ A ∈ cornerVN M hq.1 hq.2.1,To A ∈ L_R:=fun A hA =>
  hLR_mem_of_comm (To A) fun T hTM hqT hTq=>by
   let T':=F*T*F;have d1:T' ∈ M.commutant:=hFM T hTM
   have hq'T':q'*T'=T' := by
    rw [hFqF];dsimp only [T']
    calc (F*q*F)*(F*T*F)=F*q*(F*F)*T*F := by simp only [mul_assoc]
      _=F*(q*T)*F := by rw [hFF,mul_one];simp only [mul_assoc]
      _=T' := by rw [hqT]
   have hT'q':T'*q'=T' := by
    rw [hFqF];dsimp only [T']
    calc (F*T*F)*(F*q*F)=F*T*(F*F)*q*F := by simp only [mul_assoc]
      _=F*(T*q)*F := by rw [hFF,mul_one];simp only [mul_assoc]
      _=T' := by rw [hTq]
   have c5:S*(Wa.comp (T.comp W0))*S=Wa.comp (T'.comp W0) := by
    ext1 ξ;simp only [mul_apply,cCA,T']
    have h1:W0 (S ξ)=F (W0 ξ):=(congrArg (fun f:_ →L[ℂ] _=>f ξ) hFW).symm
    have h2:S (Wa (T (F (W0 ξ))))=Wa (F (T (F (W0 ξ)))) :=
     (congrArg (fun f:_ →L[ℂ] _=>f (T (F (W0 ξ)))) b4).symm
    rw [h1,h2]
   rw [c5];have c6:eO A ∈ M:=h7 A hA
   have a0:T'*eO A=eO A*T' :=
    (mem_commutant_iff.mp d1 (eO A) c6).symm
   have hL:(Wa.comp (T'.comp W0))*To A=Wa.comp ((T'*eO A).comp W0) := by
    ext1 ξ;simp only [To,mul_apply,cCA]
    have h1:W0 (Wa (eO A (W0 ξ)))=(q*q') (eO A (W0 ξ)) :=
     congrArg (fun f:_ →L[ℂ] _=>f (eO A (W0 ξ))) hWran
    rw [h1];have a9:q*q'=q'*q:=mem_commutant_iff.mp hq'.1 q hq.1
    have c1:T'*(q*q')*eO A=T'*eO A := by
     rw [a9]
     calc T'*(q'*q)*eO A=(T'*q')*(q*eO A) := by simp only [mul_assoc]
       _=T'*eO A := by rw [hT'q',a1 A]
    exact congrArg Wa (congrArg (fun f:_ →L[ℂ] _=>f (W0 ξ)) c1)
   have hR:To A*(Wa.comp (T'.comp W0))=Wa.comp ((eO A*T').comp W0) :=
    a6 (eO A) T' (h8 A) hq'T'
   rw [hL,hR,a0]
 let Θ:(cornerVN M hq.1 hq.2.1).toStarSubalgebra →⋆ₐ[ℂ] L_R.toStarSubalgebra :=
  { toFun:=fun A=>⟨To A.1,b5 A.1 A.2⟩
    map_one':=Subtype.ext (by
      change Wa.comp ((eO 1).comp W0)=1
      rw [a7,hqW,b3])
    map_mul':=fun A B=>Subtype.ext (by
      change Wa.comp ((eO (A.1*B.1)).comp W0)=(Wa.comp ((eO A.1).comp W0))*(Wa.comp ((eO B.1).comp W0))
      rw [a8,h9 (eO A.1) (eO B.1) (h8 A.1) (h7 B.1 B.2)])
    map_zero':=Subtype.ext (by ext1 ξ;simp [To,eO])
    map_add':=fun A B=>Subtype.ext (by ext1 ξ;simp [To,eO])
    commutes':=fun c=>Subtype.ext (by
      change Wa.comp ((eO (c • 1)).comp W0)=c • 1;ext1 ξ
      have h1:eO (c • 1)=c • q:=ContinuousLinearMap.ext fun u=>by
        change c • (q u)=c • (q u);rfl
      rw [h1]
      have c7:q (W0 ξ)=W0 ξ:=congrArg (fun f:H_R →L[ℂ] H_M=>f ξ) hqW
      have b6:Wa (W0 ξ)=ξ:=congrArg (fun f:H_R →L[ℂ] H_R=>f ξ) b3
      change Wa (c • q (W0 ξ))=c • ξ
      rw [map_smul,c7,b6])
    map_star':=fun A=>Subtype.ext (by
      change Wa.comp ((eO (star A.1)).comp W0)=star (Wa.comp ((eO A.1).comp W0))
      rw [a5,sEA (Wa.comp ((eO A.1).comp W0)),adjoint_comp,adjoint_comp,adjoint_adjoint,<- sEA,comp_assoc]) }
 have b7:Function.Injective Θ:=fun A1 A2 c1=>by
  have c2:To (A1.1 - A2.1)=0 := by
   have h1:To A1.1=To A2.1:=congrArg Subtype.val c1;ext1 ξ;simp only [To,eO,cCA,ContinuousLinearMap.sub_apply,map_sub,ContinuousLinearMap.zero_apply]
   exact sub_eq_zero.mpr (congrArg (fun f:H_R →L[ℂ] H_R=>f ξ) h1)
  let A:=A1.1 - A2.1;have c3:A ∈ cornerVN M hq.1 hq.2.1:=(cornerVN M hq.1 hq.2.1).sub_mem A1.2 A2.2;have a2:eO A ∈ M:=h7 A c3
  have c8:eO A*q'=0 := by
   have h0:W0.comp ((Wa.comp ((eO A).comp W0)).comp Wa)=0 := by rw [show Wa.comp ((eO A).comp W0)=0 from c2];ext1;simp
   have h1:W0.comp ((Wa.comp ((eO A).comp W0)).comp Wa)=(q*q')*eO A*(q*q') := by rw [<- hWran];ext1 x;rfl
   rw [h1] at h0;have c9:q'*eO A=eO A*q':=(mem_commutant_iff.mp hq'.1 _ a2).symm;have a9:q'*q=q*q':=(mem_commutant_iff.mp hq'.1 q hq.1).symm
   have d0:(q*q')*eO A*(q*q')=eO A*q' := by
    calc (q*q')*eO A*(q*q')=q*(q'*eO A)*(q*q') := by simp only [mul_assoc]
      _=q*eO A*(q'*q)*q' := by rw [c9];simp only [mul_assoc]
      _=(q*eO A*q)*(q'*q') := by rw [a9];simp only [mul_assoc]
      _=eO A*q' := by rw [a1 A,h8 A,hq'.2.1.isIdempotentElem]
   rwa [d0] at h0
  have c4:eO A=0 := by
   have d3:Submodule.span ℂ {v:H_M | ∃ b ∈ M.commutant,∃ ξ:H_M,v=b (q' ξ)} ≤
     LinearMap.ker (eO A).toLinearMap := by
    refine span_le.mpr ?_
    rintro _ ⟨b,hbC,ξ,rfl⟩;change eO A (b (q' ξ))=0;have b8:eO A*b=b*eO A:=mem_commutant_iff.mp hbC _ a2
    calc eO A (b (q' ξ))=b (eO A (q' ξ)):=congrArg (fun f:H_M →L[ℂ] H_M=>f (q' ξ)) b8
      _=b ((eO A*q') ξ):=rfl
      _=0 := by rw [c8,ContinuousLinearMap.zero_apply,map_zero]
   have b0:LinearMap.ker (eO A).toLinearMap=⊤ := by
    rw [<- top_le_iff,<- hq'.2.2];exact Submodule.topologicalClosure_minimal _ d3 (eO A).isClosed_ker
   ext1 u
   have hu:u ∈ LinearMap.ker (eO A).toLinearMap := by rw [b0];trivial
   exact hu
  exact Subtype.ext (sub_eq_zero.mp (ContinuousLinearMap.ext fun x=>Subtype.ext (by
   have:=congrArg (fun f:H_M →L[ℂ] H_M=>f x.1) c4
   change (A (πK x.1):H_M)=0 at this;have hπx:πK x.1=x:=Subtype.ext (h6 x)
   rwa [hπx] at this)))
 refine ⟨Θ,b7,fun A T hAT=>?_⟩
 change Wa.comp ((eO A.1).comp W0)=Wa.comp ((q*T*q).comp W0)
 have b9:eO A.1=q*T*q:=ContinuousLinearMap.ext fun u=>hAT (πK u)
 rw [b9]
set_option maxHeartbeats 600000 in
private lemma q87 {H_M H_R:Type} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M] [NormedAddCommGroup H_R] [InnerProductSpace ℂ H_R] [CompleteSpace H_R] (M:VNA H_M) (L_R:VNA H_R) (q q':H_M →L[ℂ] H_M) (hq:IsFullProjection M q) (hq':IsFullProjection M.commutant q') (W0:H_R →L[ℂ] H_M) (hW_inner:∀ ξ ζ:H_R,⟪W0 ξ,W0 ζ⟫_ℂ=⟪ξ,ζ⟫_ℂ) (hW_norm:∀ ξ:H_R,‖W0 ξ‖=‖ξ‖) (hWran:W0.comp (adjoint W0)=q*q') (hqW:q.comp W0=W0) (hq'W:q'.comp W0=W0) (F:H_M →L[ℂ] H_M) (hFF:F*F=1) (hFst:star F=F) (hFqF:q'=F*q*F) (hFM:∀ T ∈ M,F*T*F ∈ M.commutant) (S:H_R →L[ℂ] H_R) (hSst:star S=S) (hFW:F.comp W0=W0.comp S) (hLR_mem_of_comm:∀ A:H_R →L[ℂ] H_R,(∀ T ∈ M,q*T=T -> T*q=T → (S*((adjoint W0).comp (T.comp W0))*S)*A=A*(S*((adjoint W0).comp (T.comp W0))*S)) → A ∈ L_R) (hLR_comm_of_comm:∀ B:H_R →L[ℂ] H_R,(∀ T ∈ M,q*T=T -> T*q=T → ((adjoint W0).comp (T.comp W0))*B=B*((adjoint W0).comp (T.comp W0))) → B ∈ L_R.commutant):Nonempty ((cornerVN M hq.1 hq.2.1).toStarSubalgebra ≃⋆ₐ[ℂ] L_R.toStarSubalgebra) := by
 classical
 let Wa:H_M →L[ℂ] H_R:=adjoint W0
 obtain ⟨Θ,hΘ_inj,hΘ_eq⟩:=q90 M L_R q q' hq hq' W0 hW_inner
  hWran hqW hq'W F hFF hFst hFqF hFM S hSst hFW hLR_mem_of_comm
 let K:Submodule ℂ H_M:=(LinearMap.ker q.toLinearMap)ᗮ
 have b8:∀ u:H_M,q u ∈ K:=fun u=>by
  rw [mem_orthogonal];intro y hy
  calc ⟪y,q u⟫_ℂ=⟪(star q) y,u⟫_ℂ := by
        rw [sEA,aIL]
    _=⟪q y,u⟫_ℂ := by rw [hq.2.1.isSelfAdjoint.star_eq]
    _=0 := by simp [show q y=0 from hy]
 let ιK:K →L[ℂ] H_M:=subtypeL K;let πK:H_M →L[ℂ] K:=q.codRestrict K b8
 have a2:∀ (X Y:H_M →L[ℂ] H_M),
   X*q=X -> q'*Y=Y →
   (Wa.comp (X.comp W0))*(Wa.comp (Y.comp W0))=Wa.comp ((X*Y).comp W0):=fun X Y hXq h8=>by
  ext1 ξ;simp only [mul_apply,cCA]
  have h1:W0 (Wa (Y (W0 ξ)))=(q*q') (Y (W0 ξ)):=congrArg (fun f:_ →L[ℂ] _=>f (Y (W0 ξ))) hWran
  rw [h1]
  have d8:X*(q*q')*Y=X*Y := by
   calc X*(q*q')*Y=(X*q)*(q'*Y) := by simp only [mul_assoc]
     _=X*Y := by rw [hXq,h8]
  exact congrArg Wa (congrArg (fun f:_ →L[ℂ] _=>f (W0 ξ)) d8)
 have a5:Function.Surjective Θ:=fun ⟨B,hBL⟩=>by
  obtain ⟨Sf,hSm,hSo,hSv,hSfam_sq⟩:=q70 hq'
  have b9:∀ (u:Sf) (ξ:H_M),W0 (Wa (star u.1 (q ξ)))=star u.1 (q ξ):=fun u ξ=>by
   have d9:u.1 ∈ M.commutant:=(hSm u.1 u.2).1;have d4:star u.1 ∈ M.commutant:=M.commutant.toStarSubalgebra.star_mem' d9
   have a0:q'*star u.1=star u.1 := by
    have:=congrArg star (hSm u.1 u.2).2.1;simpa [hq'.2.1.isSelfAdjoint.star_eq] using this
   have c4:q*star u.1=star u.1*q:=mem_commutant_iff.mp d4 q hq.1;change (W0.comp Wa) (star u.1 (q ξ))=star u.1 (q ξ);rw [hWran]
   have e0:(q*q')*(star u.1*q)=star u.1*q := by
    calc (q*q')*(star u.1*q)=q*(q'*star u.1)*q := by simp only [mul_assoc]
      _=(q*star u.1)*q := by rw [a0]
      _=star u.1*(q*q) := by rw [c4];simp only [mul_assoc]
      _=star u.1*q := by rw [hq.2.1.isIdempotentElem]
   exact congrArg (fun f:H_M →L[ℂ] H_M=>f ξ) e0
  have c8:∀ (u:Sf) (ξ:H_M),‖Wa (star u.1 (q ξ))‖=‖star u.1 (q ξ)‖:=fun u ξ=>by
   rw [<- hW_norm];exact congrArg norm (b9 u ξ)
  have a3:∀ ξ:H_M,Memℓp (fun u:Sf=>Wa (star u.1 (q ξ))) 2:=fun ξ=>by
   refine memℓp_gen ?_
   simp only [ENNReal.toReal_ofNat,Real.rpow_two,c8 _ ξ];exact (hSfam_sq (q ξ)).summable
  let ι:H_M →L[ℂ] lp (fun _:Sf=>H_R) 2 :=
   LinearMap.mkContinuous
    { toFun:=fun ξ=>⟨fun u=>Wa (star u.1 (q ξ)),a3 ξ⟩
      map_add':=fun u1 u2=>by
        ext u;change Wa (star u.1 (q (u1+u2)))=Wa (star u.1 (q u1))+Wa (star u.1 (q u2));simp only [map_add]
      map_smul':=fun c ξ=>by
        ext u;change Wa (star u.1 (q (c • ξ)))=c • Wa (star u.1 (q ξ))
        simp only [map_smul] }
    1
    (fun ξ=>by
     rw [one_mul]
     change ‖(⟨fun u:Sf=>Wa (star u.1 (q ξ)),a3 ξ⟩:lp (fun _:Sf=>H_R) 2)‖ <= ‖ξ‖
     have h2:(0:ℝ) < (2:ℝ≥0∞).toReal := by norm_num
     have d5:‖(⟨fun u:Sf=>Wa (star u.1 (q ξ)),a3 ξ⟩:lp (fun _:Sf=>H_R) 2)‖ ^ 2 =
       ‖q ξ‖ ^ 2 := by
      have h1:=lp.norm_rpow_eq_tsum h2 (⟨fun u:Sf=>Wa (star u.1 (q ξ)),a3 ξ⟩:lp (fun _:Sf=>H_R) 2)
      simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h1;rw [h1];change ∑' u:Sf,‖Wa (star u.1 (q ξ))‖ ^ 2=‖q ξ‖ ^ 2;simp_rw [c8 _ ξ];exact (hSfam_sq (q ξ)).tsum_eq
     have e7:‖q ξ‖ <= ‖ξ‖ := by
      simpa using (le_opNorm q ξ).trans
       (mul_le_mul_of_nonneg_right (q16 hq.2.1) (norm_nonneg ξ))
     nlinarith [norm_nonneg (⟨fun u:Sf=>Wa (star u.1 (q ξ)),a3 ξ⟩:lp (fun _:Sf=>H_R) 2),
      norm_nonneg (q ξ),norm_nonneg ξ])
  let ia:lp (fun _:Sf=>H_R) 2 →L[ℂ] H_M:=adjoint ι
  have a9:ι.comp q=ι:=ContinuousLinearMap.ext fun ξ=>by
   ext u;change Wa (star u.1 (q (q ξ)))=Wa (star u.1 (q ξ))
   have c0:q (q ξ)=q ξ:=congrArg (fun f:H_M →L[ℂ] H_M=>f ξ) hq.2.1.isIdempotentElem
   rw [c0]
  have a6:q.comp ia=ia := by
   have h1:=congrArg adjoint a9;rw [adjoint_comp,<- sEA,hq.2.1.isSelfAdjoint.star_eq] at h1;exact h1
  have a4:∀ ξ ζ:H_M,⟪ι ξ,ι ζ⟫_ℂ=⟪ξ,q ζ⟫_ℂ:=fun ξ ζ=>by
   have h1:=lp.hasSum_inner (𝕜:=ℂ) (ι ξ) (ι ζ)
   have a1:∀ u:Sf,⟪(ι ξ) u,(ι ζ) u⟫_ℂ=⟪q ξ,u.1 (star u.1 (q ζ))⟫_ℂ:=fun u=>by
    change ⟪Wa (star u.1 (q ξ)),Wa (star u.1 (q ζ))⟫_ℂ=⟪q ξ,u.1 (star u.1 (q ζ))⟫_ℂ;rw [aIL,b9 u ζ,<- aIR (star u.1),<- sEA,star_star]
   have h2:HasSum (fun u:Sf=>⟪q ξ,u.1 (star u.1 (q ζ))⟫_ℂ) ⟪q ξ,q ζ⟫_ℂ :=
    (hSv (q ζ)).map (innerSL ℂ (q ξ)).toAddMonoidHom (innerSL ℂ (q ξ)).continuous
   have h3:⟪ι ξ,ι ζ⟫_ℂ=⟪q ξ,q ζ⟫_ℂ := by simp_rw [a1] at h1;exact h1.unique h2
   have c0:q (q ζ)=q ζ:=congrArg (fun f:H_M →L[ℂ] H_M=>f ζ) hq.2.1.isIdempotentElem
   rw [h3,<- aIR q,<- sEA,hq.2.1.isSelfAdjoint.star_eq,c0]
  have c9:ia.comp ι=q:=ContinuousLinearMap.ext fun ζ=>ext_inner_left ℂ fun ξ=>by
   rw [cCA,aIR,a4]
  have d0:∀ (u:Sf) (η:H_R),ia (lp.single 2 u η)=u.1 (W0 η):=fun u η =>
   ext_inner_left ℂ fun ξ=>by
    rw [aIR,lp.inner_single_right];change ⟪Wa (star u.1 (q ξ)),η⟫_ℂ=⟪ξ,u.1 (W0 η)⟫_ℂ;rw [aIL,<- aIR (star u.1),<- sEA,star_star,<- aIR q,<- sEA,hq.2.1.isSelfAdjoint.star_eq];have b6:q*u.1=u.1*q:=mem_commutant_iff.mp (hSm u.1 u.2).1 q hq.1
    have hqWη:q (W0 η)=W0 η:=congrArg (fun f:H_R →L[ℂ] H_M=>f η) hqW
    change ⟪ξ,(q*u.1) (W0 η)⟫_ℂ=⟪ξ,u.1 (W0 η)⟫_ℂ;rw [b6];change ⟪ξ,u.1 (q (W0 η))⟫_ℂ=_;rw [hqWη]
  have h7:∀ x:lp (fun _:Sf=>H_R) 2,Memℓp (fun u:Sf=>B (x u)) 2:=fun x=>by
   refine memℓp_gen ?_
   have h2:(0:ℝ) < (2:ℝ≥0∞).toReal := by norm_num
   have hx:=(memℓp_gen_iff h2).mp x.2;simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hx ⊢
   refine Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun u=>?_) (hx.mul_left (‖B‖ ^ 2))
   have h1:=le_opNorm B (x u);nlinarith [norm_nonneg (B (x u)),norm_nonneg B,norm_nonneg (x u)]
  let dB:lp (fun _:Sf=>H_R) 2 →L[ℂ] lp (fun _:Sf=>H_R) 2 :=
   LinearMap.mkContinuous
    { toFun:=fun x=>⟨fun u=>B (x u),h7 x⟩
      map_add':=fun x y=>by
        ext u;change B (x u+y u)=B (x u)+B (y u);exact map_add B (x u) (y u)
      map_smul':=fun c x=>by
        ext u;change B (c • x u)=c • B (x u);exact map_smul B c (x u) }
    ‖B‖
    (fun x=>by
     dsimp only [LinearMap.coe_mk,AddHom.coe_mk]
     have h2:(0:ℝ) < (2:ℝ≥0∞).toReal := by norm_num
     have h1:=lp.norm_rpow_eq_tsum h2 (⟨fun u:Sf=>B (x u),h7 x⟩:lp (fun _:Sf=>H_R) 2)
     have d1:=lp.norm_rpow_eq_tsum h2 x;simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h1 d1
     have a7:(∑' u:Sf,‖B (x u)‖ ^ 2) <= ‖B‖ ^ 2*∑' u:Sf,‖x u‖ ^ 2 := by
      rw [<- tsum_mul_left];have hx:=(memℓp_gen_iff h2).mp x.2;simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hx
      have e3:Summable (fun u:Sf=>‖B (x u)‖ ^ 2) :=
       Summable.of_nonneg_of_le (fun _=>sq_nonneg _)
        (fun u=>by have:=le_opNorm B (x u);nlinarith [norm_nonneg (B (x u)),norm_nonneg B,norm_nonneg (x u)])
        (hx.mul_left (‖B‖ ^ 2))
      exact e3.tsum_le_tsum (fun u=>by have:=le_opNorm B (x u);nlinarith [norm_nonneg (B (x u)),norm_nonneg B,norm_nonneg (x u)])
       (hx.mul_left (‖B‖ ^ 2))
     have e4:‖(⟨fun u:Sf=>B (x u),h7 x⟩:lp (fun _:Sf=>H_R) 2)‖ ^ 2 <= (‖B‖*‖x‖) ^ 2 := by rw [h1,mul_pow,d1];exact a7
     exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg x))).mp e4)
  have e5:∀ (u:Sf) (η:H_R),dB (lp.single (E:=fun _:Sf=>H_R) 2 u η)=lp.single (E:=fun _:Sf=>H_R) 2 u (B η):=fun u η=>by
   ext v
   change B ((lp.single (E:=fun _:Sf=>H_R) 2 u η) v)=(lp.single (E:=fun _:Sf=>H_R) 2 u (B η)) v
   by_cases hv:v=u
   · subst hv;rw [lp.single_apply_self,lp.single_apply_self]
   · rw [lp.single_apply_ne _ _ _ hv,lp.single_apply_ne _ _ _ hv,map_zero]
  have h6:∀ (Y:H_M →L[ℂ] H_M),Y ∈ M.commutant -> q'*Y=Y →
    Wa.comp (Y.comp W0) ∈ L_R.commutant:=fun Y c3 h8 =>
   hLR_comm_of_comm (Wa.comp (Y.comp W0)) fun T b4 b3 b0=>by
    rw [a2 T Y b0 h8]
    have hR:(Wa.comp (Y.comp W0))*(Wa.comp (T.comp W0))=Wa.comp ((Y*T).comp W0) := by
     ext1 ξ;simp only [mul_apply,cCA]
     have h1:W0 (Wa (T (W0 ξ)))=(q*q') (T (W0 ξ)):=congrArg (fun f:_ →L[ℂ] _=>f (T (W0 ξ))) hWran
     rw [h1];have hTq':q'*T=T*q':=(mem_commutant_iff.mp hq'.1 T b4).symm
     have c1:q' (W0 ξ)=W0 ξ:=congrArg (fun f:H_R →L[ℂ] H_M=>f ξ) hq'W
     have h2:Y ((q*q') (T (W0 ξ)))=(Y*T) (W0 ξ) := by
      calc Y ((q*q') (T (W0 ξ)))=(Y*q*(q'*T)) (W0 ξ) := by simp only [mul_assoc];rfl
        _=(Y*(q*T)*q') (W0 ξ) := by rw [hTq'];simp only [mul_assoc]
        _=(Y*T) (q' (W0 ξ)) := by rw [b3];rfl
        _=(Y*T) (W0 ξ) := by rw [c1]
     exact congrArg Wa h2
    rw [hR,mem_commutant_iff.mp c3 T b4]
  let T:H_M →L[ℂ] H_M:=ia.comp (dB.comp ι)
  have b3:q*T=T := by rw [mul_def,<- comp_assoc,a6]
  have b0:T*q=T := by rw [mul_def,comp_assoc,comp_assoc,a9]
  have b4:T ∈ M := by
   rw [<- SetLike.mem_coe,<- M.centralizer_centralizer];intro Z hZ
   have c2:Z ∈ M.commutant:=mem_commutant_iff.mpr fun a ha=>hZ a ha
   let MZ:=ι.comp (Z.comp ia)
   have a8:dB.comp MZ=MZ.comp dB := by
    have b7:∀ (u:Sf) (η:H_R),(dB.comp MZ) (lp.single 2 u η)=(MZ.comp dB) (lp.single 2 u η):=fun u η=>by
     ext v;change B (Wa (star v.1 (q (Z (ia (lp.single 2 u η))))))=Wa (star v.1 (q (Z (ia (dB (lp.single 2 u η))))));rw [e5,d0,d0];let Y:=star v.1*Z*u.1
     have c3:Y ∈ M.commutant :=
      M.commutant.mul_mem (M.commutant.mul_mem (M.commutant.toStarSubalgebra.star_mem' (hSm v.1 v.2).1) c2)
       (hSm u.1 u.2).1
     have h8:q'*Y=Y := by
      have c5:q'*star v.1=star v.1 := by
       have:=congrArg star (hSm v.1 v.2).2.1;simpa [hq'.2.1.isSelfAdjoint.star_eq] using this
      dsimp only [Y];calc q'*(star v.1*Z*u.1)=(q'*star v.1)*Z*u.1 := by simp only [mul_assoc]
       _=Y := by rw [c5]
     have h9:B*(Wa.comp (Y.comp W0))=(Wa.comp (Y.comp W0))*B :=
      mem_commutant_iff.mp (h6 Y c3 h8) B hBL
     have b5:∀ ζ:H_R,q (Z (u.1 (W0 ζ)))=Z (u.1 (W0 ζ)):=fun ζ=>by
      have h1:q*(Z*u.1)=(Z*u.1)*q :=
       mem_commutant_iff.mp (M.commutant.mul_mem c2 (hSm u.1 u.2).1) q hq.1
      have c6:q (W0 ζ)=W0 ζ:=congrArg (fun f:H_R →L[ℂ] H_M=>f ζ) hqW
      change (q*(Z*u.1)) (W0 ζ)=(Z*u.1) (W0 ζ);rw [h1];change (Z*u.1) (q (W0 ζ))=_;rw [c6]
     rw [b5 η,b5 (B η)]
     exact congrArg (fun f:H_R →L[ℂ] H_R=>f η) h9
    ext1 x;have hx:=lp.hasSum_single (p:=2) ofNat_ne_top x
    have h1:HasSum (fun u:Sf=>(dB.comp MZ) (lp.single 2 u (x u))) ((dB.comp MZ) x) :=
     hx.map (dB.comp MZ).toAddMonoidHom (dB.comp MZ).continuous
    have h2:HasSum (fun u:Sf=>(MZ.comp dB) (lp.single 2 u (x u))) ((MZ.comp dB) x) :=
     hx.map (MZ.comp dB).toAddMonoidHom (MZ.comp dB).continuous
    have e6:(fun u:Sf=>(dB.comp MZ) (lp.single 2 u (x u))) =
      fun u:Sf=>(MZ.comp dB) (lp.single 2 u (x u)):=funext fun u=>b7 u (x u)
    rw [e6] at h1;exact h1.unique h2
   have d2:q*Z=Z*q:=mem_commutant_iff.mp c2 q hq.1;change Z*T=T*Z
   calc Z*T=Z*(q*T) := by rw [b3]
     _=(q*Z)*T := by rw [<- mul_assoc,<- d2,mul_assoc]
     _=ia.comp ((MZ.comp dB).comp ι) := by rw [<- c9];simp only [T,MZ,mul_def,comp_assoc]
     _=ia.comp ((dB.comp MZ).comp ι) := by rw [a8]
     _=T*(Z*q) := by rw [<- c9];simp only [T,MZ,mul_def,comp_assoc]
     _=T*Z := by rw [<- d2,<- mul_assoc,b0]
  let A:K →L[ℂ] K:=πK.comp (T.comp ιK)
  have d3:A ∈ cornerVN M hq.1 hq.2.1:=⟨T,b4,fun _=>rfl⟩
  refine ⟨⟨A,d3⟩,Subtype.ext ?_⟩
  rw [hΘ_eq ⟨A,d3⟩ T (fun _=>rfl),show q*T*q=T by rw [b3,b0]]
  refine ContinuousLinearMap.ext fun η=>ext_inner_left ℂ fun ξ=>?_
  rw [cCA,cCA,aIR];change ⟪W0 ξ,ia (dB (ι (W0 η)))⟫_ℂ=⟪ξ,B η⟫_ℂ;rw [aIR];have h1:=lp.hasSum_inner (𝕜:=ℂ) (ι (W0 ξ)) (dB (ι (W0 η)))
  have a1:∀ u:Sf,⟪(ι (W0 ξ)) u,(dB (ι (W0 η))) u⟫_ℂ =
    ⟪W0 ξ,u.1 (star u.1 (W0 (B η)))⟫_ℂ:=fun u=>by
   change ⟪Wa (star u.1 (q (W0 ξ))),B (Wa (star u.1 (q (W0 η))))⟫_ℂ=_
   have c7:q (W0 ξ)=W0 ξ:=congrArg (fun f:H_R →L[ℂ] H_M=>f ξ) hqW
   have hqWη:q (W0 η)=W0 η:=congrArg (fun f:H_R →L[ℂ] H_M=>f η) hqW
   rw [c7,hqWη]
   have a0:q'*star u.1=star u.1 := by
    have:=congrArg star (hSm u.1 u.2).2.1;simpa [hq'.2.1.isSelfAdjoint.star_eq] using this
   have h9:B*(Wa.comp ((star u.1).comp W0))=(Wa.comp ((star u.1).comp W0))*B :=
    mem_commutant_iff.mp
     (h6 (star u.1) (M.commutant.toStarSubalgebra.star_mem' (hSm u.1 u.2).1) a0) B hBL
   have d6:B (Wa (star u.1 (W0 η)))=Wa (star u.1 (W0 (B η))) :=
    congrArg (fun f:H_R →L[ℂ] H_R=>f η) h9
   rw [d6,aIL]
   have d7:W0 (Wa (star u.1 (W0 (B η))))=star u.1 (W0 (B η)) := by
    have:=b9 u (W0 (B η))
    have hqW_Bη:q (W0 (B η))=W0 (B η):=congrArg (fun f:H_R →L[ℂ] H_M=>f (B η)) hqW
    rwa [hqW_Bη] at this
   rw [d7,<- aIR (star u.1),<- sEA,star_star]
  simp_rw [a1] at h1
  have h2:HasSum (fun u:Sf=>⟪W0 ξ,u.1 (star u.1 (W0 (B η)))⟫_ℂ) ⟪W0 ξ,W0 (B η)⟫_ℂ :=
   (hSv (W0 (B η))).map (innerSL ℂ (W0 ξ)).toAddMonoidHom (innerSL ℂ (W0 ξ)).continuous
  rw [h1.unique h2];exact hW_inner ξ (B η)
 exact ⟨StarAlgEquiv.ofBijective Θ ⟨hΘ_inj,a5⟩⟩
section TypeIIInfty
variable {d:ℕ} {Ω:Type} [MeasurableSpace Ω] [MeasurableSpace.CountablySeparated Ω]
 {μ:Measure Ω} [IsFiniteMeasure μ]
 [AddAction (Fin d -> ℝ) Ω] [MeasurableVAdd (Fin d -> ℝ) Ω]
 {X0:Set Ω} {r:ℝ}
private lemma q54 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (D:k8 d μ X0 r hr hΦ) (A:Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ) →L[ℂ] Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ)) (hA:∀ T ∈ transformationGroupVN d μ,cornerProj d μ X0 r hr hΦ hU*T=T -> T*cornerProj d μ X0 r hr hΦ hU=T → (v2 hr hΦ D*((adjoint (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap).comp (T.comp (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap))*v2 hr hΦ D)*A=A*(v2 hr hΦ D*((adjoint (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap).comp (T.comp (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap))*v2 hr hΦ D)):A ∈ transversalGroupoidVN d μ X0 r hr hΦ := by
 rw [(v5 hr hΦ D).1];unfold q13;rw [v3];let W0:=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap;let Wa:=adjoint W0;let q:=cornerProj d μ X0 r hr hΦ hU;let S:=v2 hr hΦ D;intro X hX
 have h9:∃ T ∈ transformationGroupVN d μ,q*T=T /\ T*q=T /\ X=S*(Wa.comp (T.comp W0))*S := by
  rcases hX with ⟨f,hf,C,hC,rfl⟩ | ⟨A',B',hA',hB',φ,ψ,hφ,hψ,hAB',hBA',hmp',rfl⟩
  · obtain ⟨T,hTM,hqT,hTq,hW⟩:=z10 hFr hr hΦ hU f hf C hC
    exact ⟨T,hTM,hqT,hTq,by rw [hW]⟩
  · obtain ⟨T,hTM,hqT,hTq,hW⟩:=q77 hFr hr hΦ hU A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp'
    exact ⟨T,hTM,hqT,hTq,by rw [hW]⟩
 obtain ⟨T,hTM,hqT,hTq,rfl⟩:=h9;have a0:star T ∈ transformationGroupVN d μ:=(transformationGroupVN d μ).toStarSubalgebra.star_mem' hTM;have h6:star q=q:=(k1 hr hΦ hU).isSelfAdjoint.star_eq;have h8:star S=S:=q55 hr hΦ D
 have a1:q*star T=star T := by
  have:=congrArg star hTq;simpa [h6] using this
 have a2:star T*q=star T := by
  have:=congrArg star hqT;simpa [h6] using this
 have h7:star (S*(Wa.comp (T.comp W0))*S)=S*(Wa.comp ((star T).comp W0))*S := by
  simp only [star_mul,h8,mul_assoc];congr 2;rw [sEA (Wa.comp (T.comp W0)),adjoint_comp,adjoint_comp,adjoint_adjoint,<- sEA,comp_assoc]
 exact ⟨hA T hTM hqT hTq,by rw [h7];exact hA (star T) a0 a1 a2⟩
private lemma q36 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (B:Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ) →L[ℂ] Lp ℂ 2 (transversalLeftMeasure d μ X0 r hr hΦ)) (hB:∀ T ∈ transformationGroupVN d μ,cornerProj d μ X0 r hr hΦ hU*T=T -> T*cornerProj d μ X0 r hr hΦ hU=T → ((adjoint (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap).comp (T.comp (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap))*B=B*((adjoint (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap).comp (T.comp (q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap))):B ∈ (transversalGroupoidVN d μ X0 r hr hΦ).commutant := by
 unfold transversalGroupoidVN;rw [v3];let W0:=(q5 d μ hFr X0 r hr hΦ hU).toContinuousLinearMap;let Wa:=adjoint W0;let q:=cornerProj d μ X0 r hr hΦ hU;intro g hg
 have h8:∃ T ∈ transformationGroupVN d μ,q*T=T /\ T*q=T /\ Wa.comp (T.comp W0)=g := by
  rcases hg with ⟨f,hf,C,hC,rfl⟩ | ⟨A',B',hA',hB',φ,ψ,hφ,hψ,hAB',hBA',hmp',rfl⟩
  · exact z10 hFr hr hΦ hU f hf C hC
  · exact q77 hFr hr hΦ hU A' B' hA' hB' φ ψ hφ hψ hAB' hBA' hmp'
 obtain ⟨T,hTM,hqT,hTq,rfl⟩:=h8;have h9:star T ∈ transformationGroupVN d μ:=(transformationGroupVN d μ).toStarSubalgebra.star_mem' hTM;have h6:star q=q:=(k1 hr hΦ hU).isSelfAdjoint.star_eq
 have a0:q*star T=star T := by
  have:=congrArg star hTq;simpa [h6] using this
 have a1:star T*q=star T := by
  have:=congrArg star hqT;simpa [h6] using this
 have h7:star (Wa.comp (T.comp W0))=Wa.comp ((star T).comp W0) := by rw [sEA (Wa.comp (T.comp W0)),adjoint_comp,adjoint_comp,adjoint_adjoint,<- sEA,comp_assoc]
 exact ⟨hB T hTM hqT hTq,by rw [h7];exact hB (star T) h9 a0 a1⟩
lemma corner_starAlgEquiv [ErgodicVAdd (Fin d -> ℝ) Ω μ]
  (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0)
  (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r))
  (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) :
  let M:=transformationGroupVN d μ
  let q:=cornerProj d μ X0 r hr hΦ hU
  let hq:=cornerProj_isFullProjection (d:=d) (μ:=μ) hr hΦ hU
  Nonempty ((cornerVN M hq.1 hq.2.1).toStarSubalgebra ≃⋆ₐ[ℂ] (transversalGroupoidVN d μ X0 r hr hΦ).toStarSubalgebra) :=
 (w2 (d:=d) (μ:=μ) hFr hr hΦ
  (q0 hU)).elim fun D =>
  let W:=q5 d μ hFr X0 r hr hΦ hU
  q87 (transformationGroupVN d μ)
   (transversalGroupoidVN d μ X0 r hr hΦ)
   (cornerProj d μ X0 r hr hΦ hU)
   (q15 d μ X0 r hr hΦ hU)
   (cornerProj_isFullProjection (d:=d) (μ:=μ) hr hΦ hU)
   (q37 hr hΦ hU)
   W.toContinuousLinearMap
   (fun ξ ζ=>by rw [LinearIsometry.coe_toContinuousLinearMap];exact W.inner_map_map ξ ζ)
   (fun ξ=>by rw [LinearIsometry.coe_toContinuousLinearMap];exact W.norm_map ξ)
   (q88 hFr hr hΦ hU)
   (v8 hFr hr hΦ hU)
   (q30 hFr hr hΦ hU)
   (q12 d μ X0 r hr hΦ hU) (q27 hr hΦ hU) (q93 hr hΦ hU)
   rfl (fun T hT=>q19 hr hΦ hU hT)
   (v2 hr hΦ D) (q55 hr hΦ D)
   (q50 hFr hr hΦ hU D)
   (q54 hFr hr hΦ hU D)
   (q36 hFr hr hΦ hU)
set_option maxHeartbeats 400000 in
private lemma q65 [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hd:0 < d) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0) (hq_ne:cornerProj d μ X0 r hr hΦ hU ≠ 0):¬ IsFiniteProjection (transformationGroupVN d μ) 1 := by
 classical
 let M:=transformationGroupVN d μ;let nM:=μ.prod (volume:Measure (Fin d -> ℝ));let m0:=transverseMeasure (d:=d) μ X0 r;let nB:=m0.prod (volume:Measure (Fin d -> ℝ));let q:=cornerProj d μ X0 r hr hΦ hU;have g7:q ∈ M:=q49 hr hΦ hU;have h9:IsStarProjection q:=k1 hr hΦ hU;let V:=(z9 d μ X0 r hr hΦ hU).toContinuousLinearMap;let L:ℝ:=r / 3
 have a0:0 < L := by positivity
 have c1:L <= r := by dsimp only [L];linarith
 have d2:0 < L ^ d:=pow_pos a0 d;let B0:=q3 d L;have d3:MSt B0:=q6 d L;let U0:=flowBoxMap (d:=d) X0 r '' (Set.univ ×ˢ {b:openCube d r | b.1 ∈ B0})
 have f3:MSt U0:=hΦ.measurableSet_image.mpr
  (MeasurableSet.univ.prod (d3.preimage mSC))
 have d4:Nonempty X0:=q0 hU;let iF:=z6 d X0 r hr d4;let vB:Measure B0:=Measure.comap Subtype.val volume
 have f4:MEm (Subtype.val:B0 -> Fin d -> ℝ) :=
  subtype_coe d3
 have f5:vB Set.univ=ENNReal.ofReal (L ^ d) := by
  rw [comap_apply Subtype.val Subtype.val_injective (fun s hs=>f4.measurableSet_image.mpr hs) _ mSU,
   image_univ,Subtype.range_coe_subtype,setOf_mem_eq,j5 a0]
 haveI:IsFiniteMeasure m0:=q1 hr hΦ
 haveI:IsFiniteMeasure vB:=⟨by rw [f5];exact ofReal_lt_top⟩
 let i0:Fin d:=⟨0,hd⟩
 let ek:ℕ -> ℝ -> ℂ:=fun k x=>Complex.exp (((2*Real.pi*(k:ℝ)*x / L:ℝ):ℂ)*Complex.I)
 have f6:∀ k x,‖ek k x‖=1:=fun k x=>Complex.norm_exp_ofReal_mul_I _
 have d5:∀ k,Mbl (ek k):=fun k =>
  Complex.continuous_exp.measurable.comp
   ((Complex.continuous_ofReal.measurable.comp (((measurable_const.mul measurable_id).div_const L))).mul mCs)
 let fk:ℕ -> Ω -> ℂ:=fun k=>U0.indicator (fun ω=>ek k ((iF ω).2.1 i0))
 have h6:∀ k,Mbl (fk k):=fun k =>
  ((d5 k).comp ((measurable_pi_apply i0).comp (measurable_subtype_coe.comp (measurable_snd.comp (w7 hr hΦ d4))))).indicator f3
 have a8:∀ k ω,‖fk k ω‖ <= 1:=fun k ω=>by
  dsimp only [fk]
  by_cases hω:ω ∈ U0
  · rw [iOM hω,f6]
  · rw [iNM hω,norm_zero];norm_num
 let Mk:ℕ -> (Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM):=fun k=>mulLeftOp nM (fk k) (h6 k) 1 (a8 k)
 let wk:ℕ -> (Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM):=fun k=>Mk k*q
 let qk:ℕ -> (Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM):=fun k=>wk k*star (wk k)
 have c2:∀ k,wk k ∈ M:=fun k=>mul_mem (z1 (Or.inl ⟨fk k,h6 k,1,a8 k,rfl⟩)) g7
 have g3:∀ k,qk k ∈ M:=fun k=>mul_mem (c2 k) (M.toStarSubalgebra.star_mem' (c2 k))
 have d6:∀ k,wk k*q=wk k:=fun k=>by dsimp only [wk];rw [mul_assoc,h9.isIdempotentElem]
 have a9:∀ k j:ℕ,star (wk k)*wk j=if k=j then q else 0:=fun k j=>by
  have d7:(∫ b:B0,(star (ek k (b.1 i0))*ek j (b.1 i0)) ∂vB) =
    if k=j then ((L ^ d:ℝ):ℂ) else 0 := by
   by_cases hkj:k=j
   · subst hkj;rw [if_pos rfl]
     have h1:∀ b:B0,star (ek k (b.1 i0))*ek k (b.1 i0)=1:=fun b=>by
      rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,f6,one_pow,Complex.ofReal_one]
     simp_rw [h1,integral_const,real_def,f5,toReal_ofReal d2.le,real_smul,mul_one]
   · rw [if_neg hkj]
     have c6:(∫ b:B0,(star (ek k (b.1 i0))*ek j (b.1 i0)) ∂vB) =
       ∫ x:Fin d -> ℝ,B0.indicator (fun x=>star (ek k (x i0))*ek j (x i0)) x ∂volume := by
      have d8:MPr (Subtype.val:B0 -> Fin d -> ℝ) vB (volume.restrict B0) :=
       ⟨mSC,Measure.ext fun s hs=>by
        rw [map_apply mSC hs,Measure.restrict_apply hs,
         comap_apply Subtype.val Subtype.val_injective (fun t ht=>f4.measurableSet_image.mpr ht) _ (hs.preimage mSC)]
        congr 1;ext x;simp [and_comm]⟩
      rw [integral_indicator d3,<- d8.map_eq,
       integral_map (f:=fun x:Fin d -> ℝ=>star (ek k (x i0))*ek j (x i0)) d8.measurable.aemeasurable
        (((continuous_star.measurable.comp ((d5 k).comp (measurable_pi_apply i0))).mul ((d5 j).comp (measurable_pi_apply i0))).aestronglyMeasurable.mono_measure (d8.map_eq ▸ restrict_le_self))]
     rw [c6]
     have b7:B0.indicator (fun x:Fin d -> ℝ=>star (ek k (x i0))*ek j (x i0)) =
       fun x:Fin d -> ℝ=>∏ i:Fin d,
        if i=i0 then (Set.Ico 0 L).indicator (fun t=>star (ek k t)*ek j t) (x i)
        else (Set.Ico 0 L).indicator (fun _=>(1:ℂ)) (x i) := by
      ext x
      by_cases hx:x ∈ B0
      · rw [iOM hx]
        have f7:∀ i:Fin d,x i ∈ Set.Ico 0 L:=fun i=>hx i trivial
        have g4:∀ i:Fin d,(if i=i0 then (Set.Ico 0 L).indicator (fun t=>star (ek k t)*ek j t) (x i)
          else (Set.Ico 0 L).indicator (fun _=>(1:ℂ)) (x i)) =
          if i=i0 then star (ek k (x i0))*ek j (x i0) else 1:=fun i=>by
         by_cases hi:i=i0
         · subst hi;rw [if_pos rfl,if_pos rfl,iOM (f7 i0)]
         · rw [if_neg hi,if_neg hi,iOM (f7 i)]
        simp_rw [g4];simp [Finset.prod_ite_eq']
      · rw [iNM hx]
        have g8:∃ i:Fin d,x i ∉ Set.Ico 0 L := by
         by_contra hall;push_neg at hall;exact hx (fun i _=>hall i)
        obtain ⟨i,hi⟩:=g8
        symm;refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        by_cases hi0:i=i0
        · rw [if_pos hi0,iNM hi]
        · rw [if_neg hi0,iNM hi]
     rw [b7]
     let c0:Fin d -> ℝ -> ℂ:=fun i t =>
      if i=i0 then (Set.Ico 0 L).indicator (fun s=>star (ek k s)*ek j s) t
      else (Set.Ico 0 L).indicator (fun _=>(1:ℂ)) t
     change (∫ x:Fin d -> ℝ,∏ i:Fin d,c0 i (x i) ∂Measure.pi (fun _:Fin d=>(volume:Measure ℝ)))=0
     rw [MeasureTheory.integral_fintype_prod_eq_prod (f:=c0)]
     refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
     dsimp only [c0];simp only [↓reduceIte,integral_indicator measurableSet_Ico];let c:ℂ:=((2*Real.pi*((j:ℝ) - (k:ℝ)) / L:ℝ):ℂ)*Complex.I
     have e6:c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      have e7:((j:ℝ) - (k:ℝ)) ≠ 0:=sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hkj));exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) e7) a0.ne')
     have c7:(fun t:ℝ=>star (ek k t)*ek j t)=fun t:ℝ=>Complex.exp (c*(t:ℂ)) := by
      ext t;dsimp only [ek,c];rw [Complex.star_def,<- Complex.exp_conj,<- Complex.exp_add];congr 1;simp only [map_mul,conj_ofReal,Complex.conj_I];push_cast;field_simp [a0.ne'];ring
     rw [c7,integral_Ico_eq_integral_Ioc,<- intervalIntegral.integral_of_le a0.le,integral_exp_mul_complex e6]
     have g9:c*(L:ℂ)=(((j:ℤ) - (k:ℤ):ℤ):ℂ)*(2*Real.pi*Complex.I) := by
      dsimp only [c];rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast];push_cast;field_simp [a0.ne']
     rw [g9,Complex.exp_int_mul_two_pi_mul_I ((j:ℤ) - (k:ℤ)),Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self,zero_div]
  have b8:∀ η ξ:Lp ℂ 2 nB,
    ⟪V η,(star (Mk k)*Mk j) (V ξ)⟫_ℂ=(if k=j then (1:ℂ) else 0)*⟪η,ξ⟫_ℂ:=fun η ξ=>by
   have h1:⟪V η,(star (Mk k)*Mk j) (V ξ)⟫_ℂ=⟪Mk k (V η),Mk j (V ξ)⟫_ℂ := by
    change ⟪V η,star (Mk k) (Mk j (V ξ))⟫_ℂ=_;rw [sEA,aIR]
   rw [h1,L2.inner_def];have b0:=j9 (d:=d) (μ:=μ) hr hΦ a0 c1
   have e8:(∫ p,⟪(Mk k (V η)) p,(Mk j (V ξ)) p⟫_ℂ ∂nM) =
     ∫ p in U0 ×ˢ (Set.univ:Set (Fin d -> ℝ)),⟪(Mk k (V η)) p,(Mk j (V ξ)) p⟫_ℂ ∂nM := by
    rw [<- integral_indicator (f3.prod mSU)]
    refine integral_congr_ae ?_
    filter_upwards [q2 (fk k) (h6 k) 1 (a8 k) (V η),q10 hr hΦ hU η] with p hpM hpV
    by_cases hp:p ∈ U0 ×ˢ (Set.univ:Set (Fin d -> ℝ))
    · rw [iOM hp]
    · rw [iNM hp,hpM];change ⟪fk k p.1*(z9 d μ X0 r hr hΦ hU η) p,(Mk j (V ξ)) p⟫_ℂ=0;rw [hpV,iNM hp,mul_zero,inner_zero_left]
   rw [e8,<- b0.map_eq,integral_map b0.measurable.aemeasurable ((L2.integrable_inner (Mk k (V η)) (Mk j (V ξ))).aestronglyMeasurable.mono_measure (b0.map_eq ▸ restrict_le_self))]
   have a7:Measure.QuasiMeasurePreserving (z7 d X0 L) (nB.prod vB) nM :=
    ⟨b0.measurable,b0.map_eq ▸ restrict_le_self.absolutelyContinuous⟩
   have l0:(fun q:(X0 × (Fin d -> ℝ)) × B0=>⟪(Mk k (V η)) (z7 d X0 L q),(Mk j (V ξ)) (z7 d X0 L q)⟫_ℂ)
     =ᵐ[nB.prod vB] fun q=>(((L ^ d:ℝ)⁻¹:ℂ)*⟪η q.1,ξ q.1⟫_ℂ)*(star (ek k (q.2.1 i0))*ek j (q.2.1 i0)) := by
    filter_upwards [a7.ae_eq_comp (q2 (fk k) (h6 k) 1 (a8 k) (V η)),a7.ae_eq_comp (q2 (fk j) (h6 j) 1 (a8 j) (V ξ)),a7.ae_eq_comp (q10 hr hΦ hU η),a7.ae_eq_comp (q10 hr hΦ hU ξ)] with ⟨⟨x,u⟩,⟨b,hb⟩⟩ hMk hMj hVη hVξ
    dsimp only [Function.comp_apply,z7,mem_ofPred_eq] at hMk hMj hVη hVξ ⊢;have c3:b +ᵥ (x:Ω) ∈ U0:=⟨(x,⟨b,q4 a0 c1 hb⟩),⟨trivial,hb⟩,rfl⟩
    have d9:iF (b +ᵥ (x:Ω))=(x,⟨b,q4 a0 c1 hb⟩) :=
     z2 hr hΦ d4 (x,⟨b,q4 a0 c1 hb⟩)
    rw [hMk,hMj];change ⟪fk k (b +ᵥ (x:Ω))*(z9 d μ X0 r hr hΦ hU η) (b +ᵥ (x:Ω),u - b),fk j (b +ᵥ (x:Ω))*(z9 d μ X0 r hr hΦ hU ξ) (b +ᵥ (x:Ω),u - b)⟫_ℂ=_;rw [hVη,hVξ];dsimp only [fk,iF] at d9 ⊢;rw [iOM c3,iOM c3,iOM (show (b +ᵥ (x:Ω),u - b) ∈ U0 ×ˢ Set.univ from ⟨c3,trivial⟩),iOM (show (b +ᵥ (x:Ω),u - b) ∈ U0 ×ˢ Set.univ from ⟨c3,trivial⟩),d9,sub_add_cancel]
    have b3:((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)*((Real.sqrt (L ^ d):ℝ)⁻¹:ℂ)=((L ^ d:ℝ)⁻¹:ℂ) := by rw [<- mul_inv,<- Complex.ofReal_mul,Real.mul_self_sqrt d2.le]
    simp only [RCLike.inner_apply,Complex.star_def,map_mul,map_inv₀,conj_ofReal,L];have hsq':((Real.sqrt ((r / 3) ^ d):ℝ)⁻¹:ℂ)*((Real.sqrt ((r / 3) ^ d):ℝ)⁻¹:ℂ)=(((r / 3) ^ d:ℝ)⁻¹:ℂ):=b3
    calc ek j (b i0)*((↑√((r / 3) ^ d))⁻¹*ξ (x,u)) *
          ((starRingEnd ℂ) (ek k (b i0))*((↑√((r / 3) ^ d))⁻¹*(starRingEnd ℂ) (η (x,u))))
       =(((Real.sqrt ((r / 3) ^ d):ℝ)⁻¹:ℂ)*((Real.sqrt ((r / 3) ^ d):ℝ)⁻¹:ℂ)) *
            (ξ (x,u)*(starRingEnd ℂ) (η (x,u)))*((starRingEnd ℂ) (ek k (b i0))*ek j (b i0)) := by ring
      _=(((r / 3) ^ d:ℝ)⁻¹:ℂ)*(ξ (x,u)*(starRingEnd ℂ) (η (x,u))) *
            ((starRingEnd ℂ) (ek k (b i0))*ek j (b i0)) := by rw [hsq']
   rw [integral_congr_ae l0,
    integral_prod_mul (f:=fun z:X0 × (Fin d -> ℝ)=>(((L ^ d:ℝ)⁻¹:ℂ)*⟪η z,ξ z⟫_ℂ))
     (g:=fun b:B0=>star (ek k (b.1 i0))*ek j (b.1 i0)),
    integral_const_mul,<- L2.inner_def,d7]
   by_cases hkj:k=j
   · rw [if_pos hkj,if_pos hkj,one_mul,mul_comm (((L ^ d:ℝ)⁻¹:ℂ)*_),<- mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast d2.ne'),one_mul]
   · rw [if_neg hkj,if_neg hkj,mul_zero,zero_mul]
  have e0:(adjoint V).comp ((star (Mk k)*Mk j).comp V) =
    if k=j then 1 else 0:=ContinuousLinearMap.ext fun ξ=>ext_inner_left ℂ fun η=>by
   rw [cCA,cCA,aIR,b8 η ξ]
   by_cases hkj:k=j <;> simp [hkj]
  calc star (wk k)*wk j=q*(star (Mk k)*Mk j)*q := by
        dsimp only [wk];rw [star_mul,h9.isSelfAdjoint.star_eq];simp only [mul_assoc]
    _=V.comp (((adjoint V).comp ((star (Mk k)*Mk j).comp V)).comp (adjoint V)) := by
        change (V.comp (adjoint V))*(star (Mk k)*Mk j)*(V.comp (adjoint V))=_
        ext1;simp only [cCA,mul_apply]
    _=if k=j then q else 0 := by
        rw [e0];by_cases hkj:k=j
        · rw [if_pos hkj,if_pos hkj];rfl
        · rw [if_neg hkj,if_neg hkj];ext1;simp
 have b4:∀ k j:ℕ,qk k*qk j=if k=j then qk k else 0:=fun k j=>by
  dsimp only [qk]
  calc (wk k*star (wk k))*(wk j*star (wk j))=wk k*(star (wk k)*wk j)*star (wk j) := by simp only [mul_assoc]
    _=wk k*(if k=j then q else 0)*star (wk j) := by rw [a9]
    _=if k=j then wk k*star (wk k) else 0 := by
        by_cases hkj:k=j
        · subst hkj;rw [if_pos rfl,if_pos rfl,d6]
        · rw [if_neg hkj,if_neg hkj,mul_zero,zero_mul]
 have h7:∀ k:ℕ,IsStarProjection (qk k):=fun k =>
  ⟨show qk k*qk k=qk k by simpa using b4 k k,by dsimp only [qk];simp⟩
 have b5:∀ {k j:ℕ},k ≠ j -> ∀ u v,⟪qk k u,qk j v⟫_ℂ=0:=fun {k j} hkj u v=>by
  rw [<- aIR (qk k),<- sEA,(h7 k).isSelfAdjoint.star_eq];change ⟪u,(qk k*qk j) v⟫_ℂ=0;rw [b4 k j,if_neg hkj,ContinuousLinearMap.zero_apply,inner_zero_right]
 have c4:∀ (F:Finset ℕ) (v:Lp ℂ 2 nM),∑ k ∈ F,‖qk k v‖ ^ 2 <= ‖v‖ ^ 2:=fun F v=>by
  have a2:‖∑ k ∈ F,qk k v‖ ^ 2=∑ k ∈ F,‖qk k v‖ ^ 2 := by
   have h1:(‖∑ k ∈ F,qk k v‖ ^ 2:ℝ)=(⟪∑ k ∈ F,qk k v,∑ k ∈ F,qk k v⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K];norm_cast
   rw [h1,sum_inner,re_sum]
   refine Finset.sum_congr rfl fun k hk=>?_
   rw [inner_sum,Finset.sum_eq_single k (fun j _ hj=>b5 (Ne.symm hj) v v) (fun h=>absurd hk h),
    inner_self_eq_norm_sq_to_K];norm_cast
  rw [<- a2]
  have hP:IsStarProjection (∑ k ∈ F,qk k):=⟨by
   change (∑ k ∈ F,qk k)*(∑ j ∈ F,qk j)=∑ k ∈ F,qk k
   rw [Finset.sum_mul];refine Finset.sum_congr rfl fun k hk=>?_
   rw [Finset.mul_sum];simp [b4 k,hk],by
   change star (∑ k ∈ F,qk k)=∑ k ∈ F,qk k
   rw [star_sum];exact Finset.sum_congr rfl fun k _=>(h7 k).isSelfAdjoint.star_eq⟩
  have f8:‖(∑ k ∈ F,qk k) v‖ <= ‖v‖ := by
   simpa using (le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (q16 hP) (norm_nonneg v))
  have b6:(∑ k ∈ F,qk k) v=∑ k ∈ F,qk k v := by simp
  rw [<- b6];nlinarith [norm_nonneg ((∑ k ∈ F,qk k) v),norm_nonneg v]
 let sh:ℕ -> (Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM):=fun k=>wk (k+1)*star (wk k)
 have a4:∀ k j:ℕ,∀ u v,⟪sh k u,sh j v⟫_ℂ=if k=j then ⟪qk k u,qk k v⟫_ℂ else 0:=fun k j u v=>by
  dsimp only [sh];change ⟪wk (k+1) (star (wk k) u),wk (j+1) (star (wk j) v)⟫_ℂ=_;rw [<- aIR (wk (k+1)),<- sEA];change ⟪star (wk k) u,(star (wk (k+1))*wk (j+1)) (star (wk j) v)⟫_ℂ=_;rw [a9 (k+1) (j+1)]
  by_cases hkj:k=j
  · subst hkj;rw [if_pos rfl,if_pos rfl]
    have g5:q*star (wk k)=star (wk k) := by
     have:=congrArg star (d6 k);simpa [h9.isSelfAdjoint.star_eq] using this
    rw [show q (star (wk k) v)=star (wk k) v from congrArg (fun f:_ →L[ℂ] _=>f v) g5,
     <- aIR (star (wk k)),<- sEA,star_star]
    change ⟪u,qk k v⟫_ℂ=⟪qk k u,qk k v⟫_ℂ;rw [<- aIR (qk k),<- sEA,(h7 k).isSelfAdjoint.star_eq]
    exact congrArg (inner ℂ u) (congrArg (fun f:_ →L[ℂ] _=>f v) (h7 k).isIdempotentElem).symm
  · have l1:k+1 ≠ j+1:=fun h=>hkj (Nat.succ.inj h)
    rw [if_neg l1,if_neg hkj,ContinuousLinearMap.zero_apply,inner_zero_right]
 have m2:∀ k v,‖sh k v‖=‖qk k v‖:=fun k v=>by
  have h1:=congrArg Complex.re (a4 k k v v);simp only [↓reduceIte,inner_self_eq_norm_sq_to_K] at h1
  have h2:‖sh k v‖ ^ 2=‖qk k v‖ ^ 2 := by exact_mod_cast h1
  nlinarith [norm_nonneg (sh k v),norm_nonneg (qk k v)]
 have a1:∀ v,Summable (fun k=>qk k v):=fun v=>by
  have b3:Summable (fun k=>‖qk k v‖ ^ 2):=summable_of_sum_le (c:=‖v‖ ^ 2) (fun _=>sq_nonneg _) (fun F=>c4 F v)
  rw [summable_iff_vanishing_norm];intro ε hε
  obtain ⟨s,hs⟩:=(summable_iff_vanishing_norm.mp b3) (ε ^ 2) (by positivity)
  refine ⟨s,fun t ht=>?_⟩
  have a2:‖∑ k ∈ t,qk k v‖ ^ 2=∑ k ∈ t,‖qk k v‖ ^ 2 := by
   have h1:(‖∑ k ∈ t,qk k v‖ ^ 2:ℝ)=(⟪∑ k ∈ t,qk k v,∑ k ∈ t,qk k v⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K];norm_cast
   rw [h1,sum_inner,re_sum];refine Finset.sum_congr rfl fun k hk=>?_
   rw [inner_sum,Finset.sum_eq_single k (fun j _ hj=>b5 (Ne.symm hj) v v) (fun h=>absurd hk h),
    inner_self_eq_norm_sq_to_K];norm_cast
  have e3:=hs t ht;rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _)] at e3
  nlinarith [norm_nonneg (∑ k ∈ t,qk k v)]
 have a3:∀ v,Summable (fun k=>sh k v):=fun v=>by
  have b3:Summable (fun k=>‖qk k v‖ ^ 2):=summable_of_sum_le (c:=‖v‖ ^ 2) (fun _=>sq_nonneg _) (fun F=>c4 F v)
  rw [summable_iff_vanishing_norm];intro ε hε
  obtain ⟨s,hs⟩:=(summable_iff_vanishing_norm.mp b3) (ε ^ 2) (by positivity)
  refine ⟨s,fun t ht=>?_⟩
  have a2:‖∑ k ∈ t,sh k v‖ ^ 2=∑ k ∈ t,‖qk k v‖ ^ 2 := by
   have h1:(‖∑ k ∈ t,sh k v‖ ^ 2:ℝ)=(⟪∑ k ∈ t,sh k v,∑ k ∈ t,sh k v⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K];norm_cast
   rw [h1,sum_inner,re_sum];refine Finset.sum_congr rfl fun k hk=>?_
   rw [inner_sum,Finset.sum_eq_single k (fun j _ hj=>by rw [a4 k j v v,if_neg (Ne.symm hj)]) (fun h=>absurd hk h),
    a4 k k v v,if_pos rfl,inner_self_eq_norm_sq_to_K];norm_cast
  have e3:=hs t ht;rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _)] at e3
  nlinarith [norm_nonneg (∑ k ∈ t,sh k v)]
 let Vh:Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM :=
  LinearMap.mkContinuous
   { toFun:=fun v=>v - (∑' k,qk k v)+(∑' k,sh k v)
     map_add':=fun u v=>by
       simp_rw [map_add];rw [(a1 u).tsum_add (a1 v),(a3 u).tsum_add (a3 v)];abel
     map_smul':=fun c v=>by
       simp_rw [map_smul,RingHom.id_apply]
       rw [((a1 v).hasSum.const_smul c).tsum_eq,((a3 v).hasSum.const_smul c).tsum_eq,smul_add,smul_sub] }
   3
   (fun v=>by
    have l9:‖∑' k,qk k v‖ <= ‖v‖ := by
     refine le_of_tendsto ((a1 v).hasSum.tendsto_sum_nat).norm (Filter.Eventually.of_forall fun N=>?_)
     have a2:‖∑ k ∈ Finset.range N,qk k v‖ ^ 2=∑ k ∈ Finset.range N,‖qk k v‖ ^ 2 := by
      have h1:(‖∑ k ∈ Finset.range N,qk k v‖ ^ 2:ℝ)=(⟪∑ k ∈ Finset.range N,qk k v,∑ k ∈ Finset.range N,qk k v⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K];norm_cast
      rw [h1,sum_inner,re_sum];refine Finset.sum_congr rfl fun k hk=>?_
      rw [inner_sum,Finset.sum_eq_single k (fun j _ hj=>b5 (Ne.symm hj) v v) (fun h=>absurd hk h),
       inner_self_eq_norm_sq_to_K];norm_cast
     have f8:=c4 (Finset.range N) v;nlinarith [norm_nonneg (∑ k ∈ Finset.range N,qk k v),norm_nonneg v]
    have m1:‖∑' k,sh k v‖ <= ‖v‖ := by
     refine le_of_tendsto ((a3 v).hasSum.tendsto_sum_nat).norm (Filter.Eventually.of_forall fun N=>?_)
     have a2:‖∑ k ∈ Finset.range N,sh k v‖ ^ 2=∑ k ∈ Finset.range N,‖qk k v‖ ^ 2 := by
      have h1:(‖∑ k ∈ Finset.range N,sh k v‖ ^ 2:ℝ)=(⟪∑ k ∈ Finset.range N,sh k v,∑ k ∈ Finset.range N,sh k v⟫_ℂ).re := by rw [inner_self_eq_norm_sq_to_K];norm_cast
      rw [h1,sum_inner,re_sum];refine Finset.sum_congr rfl fun k hk=>?_
      rw [inner_sum,Finset.sum_eq_single k (fun j _ hj=>by rw [a4 k j v v,if_neg (Ne.symm hj)]) (fun h=>absurd hk h),
       a4 k k v v,if_pos rfl,inner_self_eq_norm_sq_to_K];norm_cast
     have f8:=c4 (Finset.range N) v;nlinarith [norm_nonneg (∑ k ∈ Finset.range N,sh k v),norm_nonneg v]
    change ‖v - (∑' k,qk k v)+(∑' k,sh k v)‖ <= 3*‖v‖
    calc ‖v - (∑' k,qk k v)+(∑' k,sh k v)‖
        <= ‖v - (∑' k,qk k v)‖+‖∑' k,sh k v‖:=norm_add_le _ _
      _ <= (‖v‖+‖∑' k,qk k v‖)+‖∑' k,sh k v‖ := by gcongr;exact norm_sub_le _ _
      _ <= (‖v‖+‖v‖)+‖v‖ := by linarith
      _=3*‖v‖ := by ring)
 let VN:ℕ -> (Lp ℂ 2 nM →L[ℂ] Lp ℂ 2 nM):=fun N =>
  (1 - ∑ k ∈ Finset.range N,qk k)+∑ k ∈ Finset.range N,sh k
 have l2:∀ N,VN N ∈ M:=fun N =>
  add_mem (sub_mem M.one_mem (sum_mem fun k _=>g3 k))
   (sum_mem fun k _=>mul_mem (c2 (k+1)) (M.toStarSubalgebra.star_mem' (c2 k)))
 have f9:∀ v,Filter.Tendsto (fun N=>VN N v) Filter.atTop (nhds (Vh v)):=fun v=>by
  have b6:(fun N=>VN N v)=fun N=>v - (∑ k ∈ Finset.range N,qk k v)+∑ k ∈ Finset.range N,sh k v := by funext N;simp [VN]
  rw [b6];exact (tendsto_const_nhds.sub (a1 v).hasSum.tendsto_sum_nat).add (a3 v).hasSum.tendsto_sum_nat
 have g6:Vh ∈ M:=q52 l2 f9
 have e4:star Vh*Vh=1 := by
  refine ContinuousLinearMap.ext fun v=>ext_inner_left ℂ fun u=>?_
  change ⟪u,star Vh (Vh v)⟫_ℂ=⟪u,v⟫_ℂ;rw [sEA,aIR];change ⟪u - (∑' k,qk k u)+(∑' k,sh k u),v - (∑' k,qk k v)+(∑' k,sh k v)⟫_ℂ=⟪u,v⟫_ℂ
  have g0:∀ x y,⟪x - (∑' k,qk k x),∑' j,sh j y⟫_ℂ=0:=fun x y=>by
   have h8:∀ j:ℕ,⟪x - (∑' k,qk k x),sh j y⟫_ℂ=0:=fun j=>by
    have a5:Filter.Tendsto (fun N=>⟪x - ∑ k ∈ Finset.range N,qk k x,sh j y⟫_ℂ) Filter.atTop
      (nhds ⟪x - ∑' k,qk k x,sh j y⟫_ℂ) :=
     ((continuous_id.inner (𝕜:=ℂ) continuous_const).tendsto _).comp (tendsto_const_nhds.sub (a1 x).hasSum.tendsto_sum_nat)
    have e5:∀ᶠ N in Filter.atTop,⟪x - ∑ k ∈ Finset.range N,qk k x,sh j y⟫_ℂ=0 := by
     filter_upwards [Filter.eventually_gt_atTop (j+1)] with N hN
     have a6:qk (j+1) (sh j y)=sh j y := by
      have h1:qk (j+1)*sh j=sh j := by
       dsimp only [qk,sh]
       calc (wk (j+1)*star (wk (j+1)))*(wk (j+1)*star (wk j))
          =wk (j+1)*(star (wk (j+1))*wk (j+1))*star (wk j) := by simp only [mul_assoc]
         _=(wk (j+1)*q)*star (wk j) := by rw [a9,if_pos rfl]
         _=wk (j+1)*star (wk j) := by rw [d6]
      exact congrArg (fun f:_ →L[ℂ] _=>f y) h1
     rw [inner_sub_left,sum_inner]
     have c8:∑ k ∈ Finset.range N,⟪qk k x,sh j y⟫_ℂ=⟪qk (j+1) x,sh j y⟫_ℂ :=
      Finset.sum_eq_single (j+1)
       (fun k _ hk=>by rw [<- a6,b5 hk])
       (fun h=>absurd (Finset.mem_range.mpr hN) h)
     rw [c8,<- aIR (qk (j+1)),<- sEA,(h7 (j+1)).isSelfAdjoint.star_eq,a6,sub_self]
    exact tendsto_nhds_unique a5 (tendsto_const_nhds.congr' (e5.mono fun _ h=>h.symm))
   have c5:HasSum (fun j:ℕ=>⟪x - ∑' k,qk k x,sh j y⟫_ℂ) ⟪x - ∑' k,qk k x,∑' j,sh j y⟫_ℂ :=
    ((a3 y).hasSum.map (innerSL ℂ (x - ∑' k,qk k x)).toAddMonoidHom (innerSL ℂ (x - ∑' k,qk k x)).continuous)
   simp_rw [h8] at c5;exact (hasSum_zero.unique c5).symm
  have l3:⟪∑' k,sh k u,v - ∑' j,qk j v⟫_ℂ=0 := by rw [<- inner_conj_symm,g0 v u,map_zero]
  have l4:⟪u - ∑' k,qk k u,v - ∑' j,qk j v⟫_ℂ=⟪u,v⟫_ℂ - ∑' k,⟪qk k u,qk k v⟫_ℂ := by
   have h1:HasSum (fun k:ℕ=>⟪u,qk k v⟫_ℂ) ⟪u,∑' k,qk k v⟫_ℂ :=
    ((a1 v).hasSum.map (innerSL ℂ u).toAddMonoidHom (innerSL ℂ u).continuous)
   have h3:⟪∑' k,qk k u,v - ∑' j,qk j v⟫_ℂ=0 := by
    have h8:∀ k:ℕ,⟪qk k u,v - ∑' j,qk j v⟫_ℂ=0:=fun k=>by
     have ht:HasSum (fun j:ℕ=>⟪qk k u,qk j v⟫_ℂ) ⟪qk k u,∑' j,qk j v⟫_ℂ :=
      ((a1 v).hasSum.map (innerSL ℂ (qk k u)).toAddMonoidHom (innerSL ℂ (qk k u)).continuous)
     have c9:∀ j:ℕ,⟪qk k u,qk j v⟫_ℂ=if j=k then ⟪qk k u,v⟫_ℂ else 0:=fun j=>by
      by_cases hjk:j=k
      · subst hjk;rw [if_pos rfl,<- aIR (qk j),
         <- sEA,(h7 j).isSelfAdjoint.star_eq]
        change ⟪u,(qk j*qk j) v⟫_ℂ=⟪qk j u,v⟫_ℂ;rw [(h7 j).isIdempotentElem,<- (h7 j).isSelfAdjoint.star_eq,sEA,aIR,<- sEA,(h7 j).isSelfAdjoint.star_eq]
      · rw [if_neg hjk,b5 (Ne.symm hjk)]
     simp_rw [c9] at ht;rw [inner_sub_right,ht.unique (hasSum_ite_eq k ⟪qk k u,v⟫_ℂ),sub_self]
    have c5:=((a1 u).hasSum.tendsto_sum_nat);have l5:=((continuous_id.inner (𝕜:=ℂ) (continuous_const (y:=v - ∑' j,qk j v))).tendsto (∑' k,qk k u)).comp c5
    have hz:∀ N,⟪∑ k ∈ Finset.range N,qk k u,v - ∑' j,qk j v⟫_ℂ=0:=fun N=>by
     rw [sum_inner];exact Finset.sum_eq_zero fun k _=>h8 k
    have h0:(fun n:ℕ=>⟪∑ i ∈ Finset.range n,qk i u,v - ∑' j,qk j v⟫_ℂ)=fun _=>(0:ℂ):=funext hz
    exact tendsto_nhds_unique l5 (by
     change Filter.Tendsto (fun n:ℕ=>⟪∑ i ∈ Finset.range n,qk i u,v - ∑' j,qk j v⟫_ℂ) Filter.atTop (nhds 0)
     rw [h0];exact tendsto_const_nhds)
   rw [inner_sub_left,h3,sub_zero,inner_sub_right];congr 1
   have h8:∀ k:ℕ,⟪u,qk k v⟫_ℂ=⟪qk k u,qk k v⟫_ℂ:=fun k=>by
    rw [<- aIR (qk k),<- sEA,(h7 k).isSelfAdjoint.star_eq]
    exact congrArg (inner ℂ u) (congrArg (fun f:_ →L[ℂ] _=>f v) (h7 k).isIdempotentElem).symm
   simp_rw [h8] at h1;exact h1.tsum_eq.symm
  have l6:⟪∑' k,sh k u,∑' j,sh j v⟫_ℂ=∑' k,⟪qk k u,qk k v⟫_ℂ := by
   have h8:∀ k:ℕ,⟪sh k u,∑' j,sh j v⟫_ℂ=⟪qk k u,qk k v⟫_ℂ:=fun k=>by
    have ht:HasSum (fun j:ℕ=>⟪sh k u,sh j v⟫_ℂ) ⟪sh k u,∑' j,sh j v⟫_ℂ :=
     ((a3 v).hasSum.map (innerSL ℂ (sh k u)).toAddMonoidHom (innerSL ℂ (sh k u)).continuous)
    have hs:∀ j:ℕ,⟪sh k u,sh j v⟫_ℂ=if j=k then ⟪qk k u,qk k v⟫_ℂ else 0:=fun j=>by
     rw [a4 k j u v]
     by_cases hjk:j=k
     · subst hjk;rw [if_pos rfl]
     · rw [if_neg (Ne.symm hjk),if_neg hjk]
    simp_rw [hs] at ht;exact ht.unique (hasSum_ite_eq k ⟪qk k u,qk k v⟫_ℂ)
   have a5:Filter.Tendsto (fun N=>⟪∑ k ∈ Finset.range N,sh k u,∑' j,sh j v⟫_ℂ)
     Filter.atTop (nhds ⟪∑' k,sh k u,∑' j,sh j v⟫_ℂ) :=
    ((continuous_id.inner (𝕜:=ℂ) (continuous_const (y:=∑' j,sh j v))).tendsto (∑' k,sh k u)).comp
     (a3 u).hasSum.tendsto_sum_nat
   have b6:(fun N=>⟪∑ k ∈ Finset.range N,sh k u,∑' j,sh j v⟫_ℂ) =
     fun N=>∑ k ∈ Finset.range N,⟪qk k u,qk k v⟫_ℂ := by
    funext N;rw [sum_inner];exact Finset.sum_congr rfl fun k _=>h8 k
   rw [b6] at a5
   have d0:Summable (fun k=>⟪qk k u,qk k v⟫_ℂ) := by
    have h1:Summable (fun k:ℕ=>⟪u,qk k v⟫_ℂ) :=
     ((a1 v).hasSum.map (innerSL ℂ u).toAddMonoidHom (innerSL ℂ u).continuous).summable
    refine h1.congr fun k=>?_
    rw [<- aIR (qk k),<- sEA,(h7 k).isSelfAdjoint.star_eq]
    exact congrArg (inner ℂ u) (congrArg (fun f:_ →L[ℂ] _=>f v) (h7 k).isIdempotentElem).symm
   exact tendsto_nhds_unique a5 d0.hasSum.tendsto_sum_nat
  rw [inner_add_left,inner_add_right,inner_add_right,g0 u v,l3,l4,l6];ring
 have e9:qk 0*Vh=0:=ContinuousLinearMap.ext fun v=>by
  have a5:=((qk 0).continuous.tendsto (Vh v)).comp (f9 v)
  have e5:∀ᶠ N in Filter.atTop,qk 0 (VN N v)=0 := by
   filter_upwards [Filter.eventually_ge_atTop 1] with N hN
   have h1:qk 0*VN N=0 := by
    dsimp only [VN];rw [mul_add,mul_sub,mul_one,Finset.mul_sum,Finset.mul_sum]
    have l7:∑ k ∈ Finset.range N,qk 0*qk k=qk 0 :=
     Finset.sum_eq_single 0 (fun k _ hk=>by rw [b4 0 k,if_neg (Ne.symm hk)])
      (fun h=>absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero (by omega))) h) |>.trans (by rw [b4,if_pos rfl])
    have l8:∑ k ∈ Finset.range N,qk 0*sh k=0:=Finset.sum_eq_zero fun k _=>by
     dsimp only [qk,sh]
     calc (wk 0*star (wk 0))*(wk (k+1)*star (wk k))
        =wk 0*(star (wk 0)*wk (k+1))*star (wk k) := by simp only [mul_assoc]
       _=0 := by rw [a9 0 (k+1),if_neg (Nat.succ_ne_zero k).symm,mul_zero,zero_mul]
    rw [l7,sub_self,l8,add_zero]
   exact congrArg (fun f:_ →L[ℂ] _=>f v) h1
  exact tendsto_nhds_unique a5 (tendsto_const_nhds.congr' (e5.mono fun _ h=>h.symm))
 intro hfin
 have f0:=hfin.2.2 Vh g6 e4 (by simp)
 have b9:qk 0=0 := by
  calc qk 0=qk 0*1:=(mul_one _).symm
    _=qk 0*(Vh*star Vh) := by rw [f0]
    _=(qk 0*Vh)*star Vh := by simp only [mul_assoc]
    _=0 := by rw [e9,zero_mul]
 have d1:q=0 := by
  have h1:star (wk 0)*wk 0=q := by rw [a9,if_pos rfl]
  calc q=q*q:=h9.isIdempotentElem.symm
    _=(star (wk 0)*wk 0)*(star (wk 0)*wk 0) := by rw [h1]
    _=star (wk 0)*qk 0*wk 0 := by dsimp only [qk];simp only [mul_assoc]
    _=0 := by rw [b9,mul_zero,zero_mul]
 exact hq_ne d1
lemma transformationGroupVN_isTypeIIInftyFactor [ErgodicVAdd (Fin d -> ℝ) Ω μ] (hd:0 < d) (hFr:∀ (t:Fin d -> ℝ) (ω:Ω),t +ᵥ ω=ω -> t=0) (hr:0 < r) (hΦ:MEm (flowBoxMap (d:=d) X0 r)) (hU:μ (Set.range (flowBoxMap (d:=d) X0 r)) ≠ 0):IsTypeIIInftyFactor (transformationGroupVN d μ) := by
 let M:=transformationGroupVN d μ;let q:=cornerProj d μ X0 r hr hΦ hU;have hq:IsFullProjection M q:=cornerProj_isFullProjection hr hΦ hU
 have a0:IsTypeIIOneFactor (transversalGroupoidVN d μ X0 r hr hΦ) :=
  transversalGroupoidVN_isTypeIIOneFactor hd hFr hr hΦ hU
 obtain ⟨e⟩:=corner_starAlgEquiv hFr hr hΦ hU
 have h6:IsTypeIIOneFactor (cornerVN M hq.1 hq.2.1) :=
  q71 e a0
 have h8:IsFactor M:=q79 hq h6.1;have a1:IsFiniteProjection M q:=q60 hq.1 hq.2.1 h6.2.1
 have h7:q ≠ 0 := by
  intro h0;obtain ⟨x,y,hxy⟩:=h6.1.1
  have a2:∀ z:(LinearMap.ker q.toLinearMap)ᗮ,z.1=0:=fun z=>by
   have hz:z.1 ∈ LinearMap.ker q.toLinearMap := by
    change q z.1=0;exact congrArg (fun A:_ →L[ℂ] _=>A z.1) h0
   exact inner_self_eq_zero.mp ((mem_orthogonal _ _).mp z.2 _ hz)
  exact hxy (Subtype.ext ((a2 x).trans (a2 y).symm))
 have h9:∀ p,IsAbelianProjection M p -> p=0 :=
  q80 h8 hq.1 hq.2.1 h7 h6.2.2
 have a3:¬ IsFiniteProjection M 1 :=
  q65 hd hr hΦ hU h7
 exact ⟨h8,a3,⟨q,h7,a1⟩,h9⟩
end TypeIIInfty
end OMA.P_mo_144456
theorem OMA.solution : type_of% @OMA.S_mo_144456.main := by
  intro d hd Ω _ _ μ _ _ _ _ hfree Ω₀ r hr hΦ hU
  refine ⟨OMA.P_mo_144456.transformationGroupVN_isTypeIIInftyFactor hd hfree hr hΦ hU,
    OMA.P_mo_144456.transversalGroupoidVN_isTypeIIOneFactor hd hfree hr hΦ hU,
    OMA.P_mo_144456.cornerProj d μ Ω₀ r hr hΦ hU,
    OMA.P_mo_144456.cornerProj_isFullProjection hr hΦ hU,
    OMA.P_mo_144456.corner_starAlgEquiv hfree hr hΦ hU⟩
