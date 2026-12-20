import OMAReductions.R_mo_458525_R2_H1_R1

-- Step mo-458525.R2.H1.R1.H2: hypothesis H2 of reduction mo-458525.R2.H1.R1
-- Credit: @chenyangsu

open scoped BigOperators

namespace Mo458525H2

/-! ### Section 1: Run-length encoding, list splitting, and stars-and-bars -/

def runLengths : List Bool → List ℕ
  | [] => [0]
  | false :: rest => 0 :: runLengths rest
  | true :: rest =>
      match runLengths rest with
      | [] => [1]
      | c :: cs => (c + 1) :: cs

def fromRuns : List ℕ → List Bool
  | [] => []
  | [c] => List.replicate c true
  | c :: rest => List.replicate c true ++ false :: fromRuns rest

lemma runLengths_ne_nil (bs : List Bool) : runLengths bs ≠ [] := by
  induction bs with
  | nil => simp [runLengths]
  | cons b rest ih =>
    cases b
    · simp [runLengths]
    · simp only [runLengths]
      cases h : runLengths rest with
      | nil => simp
      | cons c cs => simp

lemma runLengths_length (bs : List Bool) :
    (runLengths bs).length = bs.count false + 1 := by
  induction bs with
  | nil => simp [runLengths]
  | cons b rest ih =>
    cases b
    · simp [runLengths, ih]
    · simp only [runLengths]
      cases h : runLengths rest with
      | nil => exact absurd h (runLengths_ne_nil rest)
      | cons c cs =>
        rw [h] at ih
        simpa [List.count_cons] using ih

lemma runLengths_sum (bs : List Bool) :
    (runLengths bs).sum = bs.count true := by
  induction bs with
  | nil => simp [runLengths]
  | cons b rest ih =>
    cases b
    · simp [runLengths, ih]
    · simp only [runLengths]
      cases h : runLengths rest with
      | nil => exact absurd h (runLengths_ne_nil rest)
      | cons c cs =>
        rw [h] at ih
        simp only [List.sum_cons, List.count_cons, beq_self_eq_true, ↓reduceIte] at ih ⊢
        omega

lemma fromRuns_runLengths (bs : List Bool) : fromRuns (runLengths bs) = bs := by
  induction bs with
  | nil => simp [runLengths, fromRuns]
  | cons b rest ih =>
    cases b
    · simp only [runLengths]
      cases h : runLengths rest with
      | nil => exact absurd h (runLengths_ne_nil rest)
      | cons c cs =>
        rw [h] at ih
        simp [fromRuns, ih]
    · simp only [runLengths]
      cases h : runLengths rest with
      | nil => exact absurd h (runLengths_ne_nil rest)
      | cons c cs =>
        rw [h] at ih
        cases cs with
        | nil =>
          simp only [fromRuns, List.replicate_succ] at ih ⊢
          rw [ih]
        | cons d ds =>
          simp only [fromRuns, List.replicate_succ, List.cons_append] at ih ⊢
          rw [ih]

lemma runLengths_injective : Function.Injective runLengths := by
  intro a b h
  have := congrArg fromRuns h
  rwa [fromRuns_runLengths, fromRuns_runLengths] at this

lemma runLengths_replicate_true (c : ℕ) : runLengths (List.replicate c true) = [c] := by
  induction c with
  | zero => rfl
  | succ c ih => simp [List.replicate_succ, runLengths, ih]

lemma runLengths_replicate_true_append_false (c : ℕ) (bs : List Bool) :
    runLengths (List.replicate c true ++ false :: bs) = c :: runLengths bs := by
  induction c with
  | zero => rfl
  | succ c ih => simp [List.replicate_succ, runLengths, ih]

lemma runLengths_fromRuns (us : List ℕ) (hu : us ≠ []) :
    runLengths (fromRuns us) = us := by
  match us with
  | [] => exact absurd rfl hu
  | [c] => exact runLengths_replicate_true c
  | c :: d :: ds =>
    simp only [fromRuns]
    rw [runLengths_replicate_true_append_false, runLengths_fromRuns (d :: ds) (by simp)]

lemma list_bool_count_true_add_false (bs : List Bool) :
    bs.count true + bs.count false = bs.length := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    cases b <;> simp <;> omega

lemma list_ofFn_count_true {m : ℕ} (f : Fin m → Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun i : Fin m => f i = true)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.count_cons, ih]
    rw [Fin.univ_succ, Finset.cons_eq_insert, Finset.filter_insert, Finset.filter_map]
    have hdisj : (0 : Fin (m + 1)) ∉ (Finset.univ.filter (fun i : Fin m => f i.succ = true)).map
        ⟨Fin.succ, Fin.succ_injective m⟩ := by
      simp [Fin.succ_ne_zero]
    cases h0 : f 0
    · simp
    · simp only [↓reduceIte, beq_self_eq_true, Function.comp_def, Function.Embedding.coeFn_mk]
      rw [Finset.card_insert_of_notMem hdisj, Finset.card_map, Nat.add_comm]

def splitBy {α : Type*} : List ℕ → List α → List (List α)
  | [], _ => []
  | d :: ds, xs => xs.take d :: splitBy ds (xs.drop d)

lemma splitBy_length {α : Type*} (ds : List ℕ) (xs : List α) :
    (splitBy ds xs).length = ds.length := by
  induction ds generalizing xs with
  | nil => simp [splitBy]
  | cons d ds ih => simp [splitBy, ih]

lemma splitBy_flatten {α : Type*} (ds : List ℕ) (xs : List α) (h : ds.sum = xs.length) :
    (splitBy ds xs).flatten = xs := by
  induction ds generalizing xs with
  | nil =>
    simp only [List.sum_nil] at h
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero h.symm
    simp [splitBy, hxs]
  | cons d ds ih =>
    simp only [List.sum_cons] at h
    simp only [splitBy, List.flatten_cons]
    have hdrop : ds.sum = (xs.drop d).length := by
      simp only [List.length_drop]
      omega
    rw [ih (xs.drop d) hdrop, List.take_append_drop]

lemma splitBy_getElem_length {α : Type*} (ds : List ℕ) (xs : List α)
    (h : ds.sum = xs.length) (k : ℕ) (hk : k < ds.length) :
    ((splitBy ds xs)[k]'(by rw [splitBy_length]; exact hk)).length = ds[k] := by
  induction ds generalizing xs k with
  | nil => simp at hk
  | cons d ds ih =>
    simp only [List.sum_cons] at h
    cases k with
    | zero =>
      simp only [splitBy, List.getElem_cons_zero, List.length_take]
      omega
    | succ k =>
      simp only [splitBy, List.getElem_cons_succ]
      exact ih (xs.drop d) (by simp only [List.length_drop]; omega) k (Nat.lt_of_succ_lt_succ hk)

lemma sum_fin_eq_list_sum {r : ℕ} (f : Fin r → ℕ) :
    (∑ j : Fin r, f j) = (List.ofFn f).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.sum_cons, ih]

/-! ### Section 2: Encoding the summands of F(n, r) into degree-constrained sequences -/

def Fnum (n r : ℕ) : ℕ :=
  ∑ b ∈ Finset.Icc 1 (min r (n + 1 - r)), r.choose b * (n - r).choose (b - 1) *
    (∑ i ∈ Finset.range (r - b + 1), (r - b).choose i * (n - 1 + 2 * b + i).choose (b - 1))

def Fval (n r : ℕ) : ℕ := Fnum n r / r

abbrev SeqSet (n r : ℕ) :=
  { w : Fin r → List Bool //
    (∀ j, 1 ≤ (w j).count false ∧ 2 ≤ (w j).length) ∧
    (∑ j : Fin r, (w j).count true) = r - 1 ∧
    (∑ j : Fin r, (w j).count false) = n + 1 }

lemma finite_list_bool_len_le (M : ℕ) : Finite { L : List Bool // L.length ≤ M } := by
  let g : { L : List Bool // L.length ≤ M } → Fin (M + 1) × (Fin M → Bool) :=
    fun L => (⟨L.val.length, Nat.lt_succ_of_le L.property⟩, fun i => L.val.getD i.val false)
  refine Finite.of_injective g ?_
  intro a b h
  apply Subtype.ext
  have hlen : a.val.length = b.val.length := congrArg (fun p => p.1.val) h
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hkM : k < M := lt_of_lt_of_le hk1 a.property
  have hget := congrFun (congrArg Prod.snd h) ⟨k, hkM⟩
  simp only [g, List.getD_eq_getElem?_getD] at hget
  rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hget
  simpa using hget

lemma seqSet_word_len_le {n r : ℕ} (w : SeqSet n r) (j : Fin r) :
    (w.val j).length ≤ n + r := by
  have h1 : (w.val j).count true ≤ r - 1 := by
    calc (w.val j).count true
        ≤ ∑ k : Fin r, (w.val k).count true :=
          Finset.single_le_sum (f := fun k : Fin r => (w.val k).count true)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = r - 1 := w.property.2.1
  have h2 : (w.val j).count false ≤ n + 1 := by
    calc (w.val j).count false
        ≤ ∑ k : Fin r, (w.val k).count false :=
          Finset.single_le_sum (f := fun k : Fin r => (w.val k).count false)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ = n + 1 := w.property.2.2
  have h3 := list_bool_count_true_add_false (w.val j)
  have h4 := j.isLt
  omega

instance instFiniteSeqSet (n r : ℕ) : Finite (SeqSet n r) := by
  have : Finite { L : List Bool // L.length ≤ n + r } := finite_list_bool_len_le (n + r)
  let g : SeqSet n r → (Fin r → { L : List Bool // L.length ≤ n + r }) :=
    fun w j => ⟨w.val j, seqSet_word_len_le w j⟩
  refine Finite.of_injective g ?_
  intro a b h
  apply Subtype.ext
  funext j
  exact congrArg Subtype.val (congrFun h j)

/-- Rank of an element inside a finset of Fin r. -/
def rankIn {r : ℕ} (B : Finset (Fin r)) (j : Fin r) : ℕ :=
  (B.filter (· < j)).card

lemma rankIn_lt {r : ℕ} {B : Finset (Fin r)} {j : Fin r} (hj : j ∈ B) :
    rankIn B j < B.card := by
  unfold rankIn
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have : j ∈ B.filter (· < j) := heq.symm ▸ hj
  simp at this

lemma rankIn_injOn {r : ℕ} (B : Finset (Fin r)) :
    Set.InjOn (rankIn B) (B : Set (Fin r)) := by
  intro a ha b hb hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hss : B.filter (· < a) ⊂ B.filter (· < b) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hlt⟩
      · intro heq
        have : a ∈ B.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hlt⟩
        rw [← heq] at this
        simp at this
    exact ne_of_lt (Finset.card_lt_card hss) hab
  · have hss : B.filter (· < b) ⊂ B.filter (· < a) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hgt⟩
      · intro heq
        have : b ∈ B.filter (· < a) := Finset.mem_filter.mpr ⟨hb, hgt⟩
        rw [← heq] at this
        simp at this
    exact ne_of_gt (Finset.card_lt_card hss) hab

lemma rankIn_equiv {r b : ℕ} (B : Finset (Fin r)) (hB : B.card = b) :
    ∃ e : { j : Fin r // j ∈ B } ≃ Fin b, ∀ j, (e j).val = rankIn B j.val := by
  let f : { j : Fin r // j ∈ B } → Fin b :=
    fun j => ⟨rankIn B j.val, hB ▸ rankIn_lt j.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact rankIn_injOn B x.property y.property (congrArg Fin.val hxy)
  have hcard : Fintype.card { j : Fin r // j ∈ B } = Fintype.card (Fin b) := by
    rw [Fintype.card_coe, hB, Fintype.card_fin]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩),
    fun _ => rfl⟩

/-- Explicit combinatorial index type whose cardinality equals Fnum n r. -/
abbrev Data (n r : ℕ) :=
  Σ (b : { b : ℕ // b ∈ Finset.Icc 1 (min r (n + 1 - r)) })
    (B : { B : Finset (Fin r) // B ∈ (Finset.univ : Finset (Fin r)).powersetCard b.val })
    (_Sl : { S : Finset (Fin (n - r)) // S ∈ (Finset.univ : Finset (Fin (n - r))).powersetCard (b.val - 1) })
    (i : Fin (r - b.val + 1))
    (_I : { I : Finset (Fin r) // I ∈ (Finset.univ \ B.val).powersetCard i.val }),
    { S : Finset (Fin (n - 1 + 2 * b.val + i.val)) //
      S ∈ (Finset.univ : Finset (Fin (n - 1 + 2 * b.val + i.val))).powersetCard (b.val - 1) }

abbrev Data.b {n r : ℕ} (d : Data n r) : ℕ := d.1.val
abbrev Data.B {n r : ℕ} (d : Data n r) : Finset (Fin r) := d.2.1.val
abbrev Data.Sl {n r : ℕ} (d : Data n r) : Finset (Fin (n - r)) := d.2.2.1.val
abbrev Data.i {n r : ℕ} (d : Data n r) : ℕ := d.2.2.2.1.val
abbrev Data.I {n r : ℕ} (d : Data n r) : Finset (Fin r) := d.2.2.2.2.1.val
abbrev Data.Sc {n r : ℕ} (d : Data n r) : Finset (Fin (n - 1 + 2 * d.b + d.i)) := d.2.2.2.2.2.val

lemma card_data (n r : ℕ) : Fintype.card (Data n r) = Fnum n r := by
  unfold Data Fnum
  simp only [Fintype.card_sigma, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
  trans ∑ b : { b : ℕ // b ∈ Finset.Icc 1 (min r (n + 1 - r)) },
      r.choose b.val * (n - r).choose (b.val - 1) *
        ∑ i ∈ Finset.range (r - b.val + 1),
          (r - b.val).choose i * (n - 1 + 2 * b.val + i).choose (b.val - 1)
  · refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∀ B : { B : Finset (Fin r) // B ∈ (Finset.univ : Finset (Fin r)).powersetCard b.val },
        (∑ i : Fin (r - b.val + 1),
          (Finset.univ \ B.val).card.choose i.val *
            (n - 1 + 2 * b.val + i.val).choose (b.val - 1)) =
        ∑ i ∈ Finset.range (r - b.val + 1),
          (r - b.val).choose i * (n - 1 + 2 * b.val + i).choose (b.val - 1) := by
      intro B
      have hBcard : (Finset.univ \ B.val).card = r - b.val := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B.val), Finset.card_univ,
          Fintype.card_fin, (Finset.mem_powersetCard.mp B.property).2]
      rw [hBcard]
      exact Fin.sum_univ_eq_sum_range
        (fun i => (r - b.val).choose i * (n - 1 + 2 * b.val + i).choose (b.val - 1))
        (r - b.val + 1)
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Fintype.card_fin, smul_eq_mul, mul_assoc]
  · exact Finset.sum_coe_sort (Finset.Icc 1 (min r (n + 1 - r))) (fun b =>
      r.choose b * (n - r).choose (b - 1) *
        ∑ i ∈ Finset.range (r - b + 1), (r - b).choose i * (n - 1 + 2 * b + i).choose (b - 1))

def decodeBins : List ℕ → List ℕ
  | [0, q] => [q - 1]
  | [p, q] => [p - 1, q]
  | rs => rs

def encodeNodeWord (inB inI : Bool) (chunk : List ℕ) : List Bool :=
  if inB then
    fromRuns chunk
  else if inI then
    match chunk with
    | [u0, u1] => fromRuns [u0 + 1, u1]
    | _ => []
  else
    match chunk with
    | [u0] => fromRuns [0, u0 + 1]
    | _ => []

def dataXs {n r : ℕ} (d : Data n r) : List ℕ :=
  runLengths (List.ofFn (fun j : Fin (n - r) => decide (j ∉ d.Sl)))

def dataL {n r : ℕ} (d : Data n r) (j : Fin r) : ℕ :=
  if j ∈ d.B then (dataXs d).getD (rankIn d.B j) 0 + 2 else 1

def dataNumBins {n r : ℕ} (d : Data n r) (j : Fin r) : ℕ :=
  if j ∈ d.B then dataL d j + 1 else if j ∈ d.I then 2 else 1

def dataBins {n r : ℕ} (d : Data n r) : List ℕ :=
  runLengths (List.ofFn (fun j : Fin (n - 1 + 2 * d.b + d.i) => decide (j ∈ d.Sc)))

def dataChunks {n r : ℕ} (d : Data n r) : List (List ℕ) :=
  splitBy (List.ofFn (dataNumBins d)) (dataBins d)

def dataWord {n r : ℕ} (d : Data n r) (j : Fin r) : List Bool :=
  encodeNodeWord (decide (j ∈ d.B)) (decide (j ∈ d.I)) ((dataChunks d).getD j.val [])

lemma dataXs_props {n r : ℕ} (hrn : r ≤ n) (d : Data n r) :
    (dataXs d).length = d.b ∧ (dataXs d).sum = n + 1 - r - d.b := by
  have hb1 : 1 ≤ d.b := (Finset.mem_Icc.mp d.1.property).1
  have hbn : d.b ≤ n + 1 - r := le_trans (Finset.mem_Icc.mp d.1.property).2 (min_le_right _ _)
  have hSlcard : d.Sl.card = d.b - 1 := (Finset.mem_powersetCard.mp d.2.2.1.property).2
  let bs := List.ofFn (fun j : Fin (n - r) => decide (j ∉ d.Sl))
  have hlen : bs.length = n - r := List.length_ofFn
  have htrue : bs.count true = n - r - (d.b - 1) := by
    rw [list_ofFn_count_true]
    have hfilt : Finset.univ.filter (fun j : Fin (n - r) => decide (j ∉ d.Sl) = true) =
        Finset.univ \ d.Sl := by
      ext j; simp
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ d.Sl), Finset.card_univ,
      Fintype.card_fin, hSlcard]
  have hfalse : bs.count false = d.b - 1 := by
    have hsum := list_bool_count_true_add_false bs
    omega
  refine ⟨?_, ?_⟩
  · change (runLengths bs).length = d.b
    rw [runLengths_length, hfalse]
    omega
  · change (runLengths bs).sum = n + 1 - r - d.b
    rw [runLengths_sum, htrue]
    omega

lemma dataL_sums {n r : ℕ} (hrn : r ≤ n) (d : Data n r) :
    (∑ j ∈ d.B, dataL d j) = n + 1 - r + d.b ∧ (∑ j : Fin r, dataL d j) = n + 1 := by
  have hb1 : 1 ≤ d.b := (Finset.mem_Icc.mp d.1.property).1
  have hbr : d.b ≤ r := le_trans (Finset.mem_Icc.mp d.1.property).2 (min_le_left _ _)
  have hbn : d.b ≤ n + 1 - r := le_trans (Finset.mem_Icc.mp d.1.property).2 (min_le_right _ _)
  have hBcard : d.B.card = d.b := (Finset.mem_powersetCard.mp d.2.1.property).2
  have ⟨hxlen, hxsum⟩ := dataXs_props hrn d
  obtain ⟨e, he⟩ := rankIn_equiv d.B hBcard
  have hsumB : (∑ j ∈ d.B, dataL d j) = n + 1 - r + d.b := by
    have h1 : (∑ j ∈ d.B, dataL d j) =
        ∑ j : { j : Fin r // j ∈ d.B }, ((dataXs d).getD (e j).val 0 + 2) := by
      rw [← Finset.sum_attach d.B]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [dataL, j.property, ↓reduceIte, he]
    rw [h1, Equiv.sum_comp e (fun k : Fin d.b => (dataXs d).getD k.val 0 + 2)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hgetsum : (∑ k : Fin d.b, (dataXs d).getD k.val 0) = (dataXs d).sum := by
      rw [sum_fin_eq_list_sum]
      congr 1
      apply List.ext_getElem
      · simp [hxlen]
      · intro k _ hk2
        simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk2, Option.getD_some]
    rw [hgetsum, hxsum]
    omega
  refine ⟨hsumB, ?_⟩
  rw [← Finset.sum_add_sum_compl d.B]
  have hcompl : (∑ j ∈ d.Bᶜ, dataL d j) = r - d.b := by
    have : ∀ j ∈ d.Bᶜ, dataL d j = 1 := by
      intro j hj
      have hnot : j ∉ d.B := Finset.mem_compl.mp hj
      simp [dataL, hnot]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_compl, Fintype.card_fin, hBcard]
  rw [hsumB, hcompl]
  omega

lemma dataBins_props {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) :
    (dataBins d).length = n + 1 + d.b + d.i ∧ (dataBins d).sum = d.b - 1 := by
  have hb1 : 1 ≤ d.b := (Finset.mem_Icc.mp d.1.property).1
  have hSccard : d.Sc.card = d.b - 1 := (Finset.mem_powersetCard.mp d.2.2.2.2.2.property).2
  let bs := List.ofFn (fun j : Fin (n - 1 + 2 * d.b + d.i) => decide (j ∈ d.Sc))
  have hlen : bs.length = n - 1 + 2 * d.b + d.i := List.length_ofFn
  have htrue : bs.count true = d.b - 1 := by
    rw [list_ofFn_count_true]
    have hfilt : Finset.univ.filter (fun j : Fin (n - 1 + 2 * d.b + d.i) =>
        decide (j ∈ d.Sc) = true) = d.Sc := by
      ext j; simp
    rw [hfilt, hSccard]
  have hfalse : bs.count false = n + d.b + d.i := by
    have hsum := list_bool_count_true_add_false bs
    omega
  refine ⟨?_, ?_⟩
  · change (runLengths bs).length = n + 1 + d.b + d.i
    rw [runLengths_length, hfalse]
    omega
  · change (runLengths bs).sum = d.b - 1
    rw [runLengths_sum, htrue]

lemma dataNumBins_sum {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) :
    (List.ofFn (dataNumBins d)).sum = (dataBins d).length := by
  rw [← sum_fin_eq_list_sum, (dataBins_props hr2 hrn d).1]
  have hb1 : 1 ≤ d.b := (Finset.mem_Icc.mp d.1.property).1
  have hbr : d.b ≤ r := le_trans (Finset.mem_Icc.mp d.1.property).2 (min_le_left _ _)
  have hBcard : d.B.card = d.b := (Finset.mem_powersetCard.mp d.2.1.property).2
  have hIsub : d.I ⊆ Finset.univ \ d.B := (Finset.mem_powersetCard.mp d.2.2.2.2.1.property).1
  have hIcard : d.I.card = d.i := (Finset.mem_powersetCard.mp d.2.2.2.2.1.property).2
  have hi_le : d.i ≤ r - d.b := Nat.lt_succ_iff.mp d.2.2.2.1.isLt
  have hdisjBI : Disjoint d.B d.I := by
    rw [Finset.disjoint_left]
    intro x hxB hxI
    have := hIsub hxI
    simp [hxB] at this
  have hsumB := (dataL_sums hrn d).1
  rw [← Finset.sum_add_sum_compl d.B]
  have hpartB : (∑ j ∈ d.B, dataNumBins d j) = n + 1 - r + 2 * d.b := by
    have : ∀ j ∈ d.B, dataNumBins d j = dataL d j + 1 := fun j hj => by simp [dataNumBins, hj]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, hsumB, Finset.sum_const,
      smul_eq_mul, mul_one, hBcard]
    omega
  have hpartC : (∑ j ∈ d.Bᶜ, dataNumBins d j) = r - d.b + d.i := by
    have hIsubC : d.I ⊆ d.Bᶜ := fun x hx => by have := hIsub hx; simpa using this
    rw [← Finset.sum_sdiff hIsubC]
    have h1 : (∑ j ∈ d.Bᶜ \ d.I, dataNumBins d j) = (d.Bᶜ \ d.I).card := by
      have : ∀ j ∈ d.Bᶜ \ d.I, dataNumBins d j = 1 := by
        intro j hj
        simp only [Finset.mem_sdiff, Finset.mem_compl] at hj
        simp [dataNumBins, hj.1, hj.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : (∑ j ∈ d.I, dataNumBins d j) = 2 * d.i := by
      have : ∀ j ∈ d.I, dataNumBins d j = 2 := by
        intro j hj
        have hnotB : j ∉ d.B := Finset.disjoint_right.mp hdisjBI hj
        simp [dataNumBins, hnotB, hj]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hIcard, mul_comm]
    rw [h1, h2, Finset.card_sdiff_of_subset hIsubC, Finset.card_compl, Fintype.card_fin,
      hBcard, hIcard]
    omega
  rw [hpartB, hpartC]
  omega

lemma dataChunk_len {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) (j : Fin r) :
    ((dataChunks d).getD j.val []).length = dataNumBins d j := by
  have hclen : (dataChunks d).length = r := by simp [dataChunks, splitBy_length]
  have hj : j.val < (dataChunks d).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have h := splitBy_getElem_length (List.ofFn (dataNumBins d)) (dataBins d)
    (dataNumBins_sum hr2 hrn d) j.val (by simp)
  simpa [dataChunks] using h

lemma dataWord_runs {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) (j : Fin r) :
    let ch := (dataChunks d).getD j.val []
    if j ∈ d.B then
      runLengths (dataWord d j) = ch ∧ 3 ≤ ch.length
    else if j ∈ d.I then
      ∃ u0 u1, ch = [u0, u1] ∧ runLengths (dataWord d j) = [u0 + 1, u1]
    else
      ∃ u0, ch = [u0] ∧ runLengths (dataWord d j) = [0, u0 + 1] := by
  dsimp only
  set ch := (dataChunks d).getD j.val [] with hch_def
  have hlen : ch.length = dataNumBins d j := dataChunk_len hr2 hrn d j
  by_cases hjB : j ∈ d.B
  · rw [if_pos hjB]
    have hl2 : 2 ≤ dataL d j := by simp [dataL, hjB]
    have hch3 : 3 ≤ ch.length := by
      rw [hlen]; simp only [dataNumBins, hjB, ↓reduceIte]; omega
    refine ⟨?_, hch3⟩
    simp only [dataWord, encodeNodeWord, hjB, decide_true, ↓reduceIte, ← hch_def]
    exact runLengths_fromRuns ch (by intro he; rw [he] at hch3; simp at hch3)
  · rw [if_neg hjB]
    by_cases hjI : j ∈ d.I
    · rw [if_pos hjI]
      have hch2 : ch.length = 2 := by
        rw [hlen]; simp only [dataNumBins, hjB, hjI, ↓reduceIte]
      cases hc : ch with
      | nil => rw [hc] at hch2; simp at hch2
      | cons u0 rest =>
        cases rest with
        | nil => rw [hc] at hch2; simp at hch2
        | cons u1 rest2 =>
          cases rest2 with
          | nil =>
            refine ⟨u0, u1, rfl, ?_⟩
            simp only [dataWord, encodeNodeWord, hjB, hjI, decide_false, decide_true,
              Bool.false_eq_true, ↓reduceIte, ← hch_def, hc]
            exact runLengths_fromRuns [u0 + 1, u1] (by simp)
          | cons _ _ => rw [hc] at hch2; simp at hch2
    · rw [if_neg hjI]
      have hch1 : ch.length = 1 := by
        rw [hlen]; simp only [dataNumBins, hjB, hjI, ↓reduceIte]
      cases hc : ch with
      | nil => rw [hc] at hch1; simp at hch1
      | cons u0 rest =>
        cases rest with
        | nil =>
          refine ⟨u0, rfl, ?_⟩
          simp only [dataWord, encodeNodeWord, hjB, hjI, decide_false,
            Bool.false_eq_true, ↓reduceIte, ← hch_def, hc]
          exact runLengths_fromRuns [0, u0 + 1] (by simp)
        | cons _ _ => rw [hc] at hch1; simp at hch1

lemma dataWord_counts {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) (j : Fin r) :
    (dataWord d j).count false = dataL d j ∧
    (dataWord d j).count true = ((dataChunks d).getD j.val []).sum +
      (if j ∈ d.B then 0 else 1) ∧
    1 ≤ (dataWord d j).count false ∧ 2 ≤ (dataWord d j).length := by
  set ch := (dataChunks d).getD j.val [] with hch_def
  have hrun := dataWord_runs hr2 hrn d j
  dsimp only [← hch_def] at hrun
  have hlen_c : ch.length = dataNumBins d j := dataChunk_len hr2 hrn d j
  have hrl := runLengths_length (dataWord d j)
  have hrs := runLengths_sum (dataWord d j)
  have htot := list_bool_count_true_add_false (dataWord d j)
  by_cases hjB : j ∈ d.B
  · rw [if_pos hjB] at hrun
    rcases hrun with ⟨hr, hch3⟩
    rw [hr] at hrl hrs
    have hnb : dataNumBins d j = dataL d j + 1 := by simp [dataNumBins, hjB]
    have hl2 : 2 ≤ dataL d j := by simp [dataL, hjB]
    rw [hlen_c, hnb] at hrl
    refine ⟨by omega, ?_, by omega, by omega⟩
    rw [if_pos hjB, add_zero, ← hrs]
  · rw [if_neg hjB] at hrun
    have hl1 : dataL d j = 1 := by simp [dataL, hjB]
    by_cases hjI : j ∈ d.I
    · rw [if_pos hjI] at hrun
      rcases hrun with ⟨u0, u1, hch, hr⟩
      rw [hr] at hrl hrs
      simp only [List.length_cons, List.length_nil] at hrl
      simp only [List.sum_cons, List.sum_nil] at hrs
      rw [hch_def, hch]
      simp only [List.sum_cons, List.sum_nil, hjB, ↓reduceIte]
      omega
    · rw [if_neg hjI] at hrun
      rcases hrun with ⟨u0, hch, hr⟩
      rw [hr] at hrl hrs
      simp only [List.length_cons, List.length_nil] at hrl
      simp only [List.sum_cons, List.sum_nil] at hrs
      rw [hch_def, hch]
      simp only [List.sum_cons, List.sum_nil, hjB, ↓reduceIte]
      omega

lemma dataWord_valid {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) :
    (∀ j, 1 ≤ (dataWord d j).count false ∧ 2 ≤ (dataWord d j).length) ∧
    (∑ j : Fin r, (dataWord d j).count true) = r - 1 ∧
    (∑ j : Fin r, (dataWord d j).count false) = n + 1 := by
  refine ⟨fun j => ⟨(dataWord_counts hr2 hrn d j).2.2.1, (dataWord_counts hr2 hrn d j).2.2.2⟩,
    ?_, ?_⟩
  · have h1 : (∑ j : Fin r, (dataWord d j).count true) =
        (∑ j : Fin r, ((dataChunks d).getD j.val []).sum) +
        (∑ j : Fin r, if j ∈ d.B then 0 else 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (dataWord_counts hr2 hrn d j).2.1
    rw [h1]
    have hch_sum : (∑ j : Fin r, ((dataChunks d).getD j.val []).sum) = (dataBins d).sum := by
      rw [sum_fin_eq_list_sum]
      have hlist : List.ofFn (fun j : Fin r => ((dataChunks d).getD j.val []).sum) =
          (dataChunks d).map List.sum := by
        have hclen : (dataChunks d).length = r := by simp [dataChunks, splitBy_length]
        apply List.ext_getElem
        · simp [hclen]
        · intro k _ hk2
          simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD]
          have hk3 : k < (dataChunks d).length := by simpa using hk2
          rw [List.getElem?_eq_getElem hk3, Option.getD_some]
      rw [hlist, ← List.sum_flatten, dataChunks, splitBy_flatten _ _ (dataNumBins_sum hr2 hrn d)]
    have hind : (∑ j : Fin r, if j ∈ d.B then 0 else 1) = r - d.b := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
        mul_one]
      have hfilt : Finset.univ.filter (fun j : Fin r => j ∉ d.B) = d.Bᶜ := by
        ext j; simp
      rw [hfilt, Finset.card_compl, Fintype.card_fin,
        (Finset.mem_powersetCard.mp d.2.1.property).2]
    rw [hch_sum, (dataBins_props hr2 hrn d).2, hind]
    have hb1 : 1 ≤ d.b := (Finset.mem_Icc.mp d.1.property).1
    have hbr : d.b ≤ r := le_trans (Finset.mem_Icc.mp d.1.property).2 (min_le_left _ _)
    omega
  · have h1 : (∑ j : Fin r, (dataWord d j).count false) = ∑ j : Fin r, dataL d j :=
      Finset.sum_congr rfl fun j _ => (dataWord_counts hr2 hrn d j).1
    rw [h1]
    exact (dataL_sums hrn d).2

lemma dataWord_decode {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) (j : Fin r) :
    decodeBins (runLengths (dataWord d j)) = (dataChunks d).getD j.val [] := by
  set ch := (dataChunks d).getD j.val [] with hch_def
  have hr := dataWord_runs hr2 hrn d j
  dsimp only at hr
  rw [← hch_def] at hr
  by_cases hjB : j ∈ d.B
  · rw [if_pos hjB] at hr
    rcases hr with ⟨hre, hlen3⟩
    rw [hre]
    cases hch : ch with
    | nil => rw [hch] at hlen3; simp at hlen3
    | cons a l1 =>
      cases l1 with
      | nil => rw [hch] at hlen3; simp at hlen3
      | cons b l2 =>
        cases l2 with
        | nil => rw [hch] at hlen3; simp at hlen3
        | cons c l3 => simp [decodeBins]
  · rw [if_neg hjB] at hr
    by_cases hjI : j ∈ d.I
    · rw [if_pos hjI] at hr
      rcases hr with ⟨u0, u1, hch, hre⟩
      rw [hre, hch]
      simp [decodeBins]
    · rw [if_neg hjI] at hr
      rcases hr with ⟨u0, hch, hre⟩
      rw [hre, hch]
      simp [decodeBins]

lemma dataWord_memB_iff {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) (j : Fin r) :
    j ∈ d.B ↔ 3 ≤ (runLengths (dataWord d j)).length := by
  set ch := (dataChunks d).getD j.val [] with hch_def
  have hr := dataWord_runs hr2 hrn d j
  dsimp only [← hch_def] at hr
  by_cases hjB : j ∈ d.B
  · rw [if_pos hjB] at hr
    exact iff_of_true hjB (hr.1.symm ▸ hr.2)
  · rw [if_neg hjB] at hr
    by_cases hjI : j ∈ d.I
    · rw [if_pos hjI] at hr
      rcases hr with ⟨u0, u1, _, hre⟩
      simp [hjB, hre]
    · rw [if_neg hjI] at hr
      rcases hr with ⟨u0, _, hre⟩
      simp [hjB, hre]

lemma dataWord_memI_iff {n r : ℕ} (hr2 : 2 ≤ r) (hrn : r ≤ n) (d : Data n r) (j : Fin r) :
    j ∈ d.I ↔ j ∉ d.B ∧ (runLengths (dataWord d j)).head? ≠ some 0 := by
  have hr := dataWord_runs hr2 hrn d j
  by_cases hjB : j ∈ d.B
  · have hnotI : j ∉ d.I := by
      intro hI
      have := (Finset.mem_powersetCard.mp d.2.2.2.2.1.property).1 hI
      simp [hjB] at this
    simp [hjB, hnotI]
  · rw [if_neg hjB] at hr
    by_cases hjI : j ∈ d.I
    · rw [if_pos hjI] at hr
      rcases hr with ⟨u0, u1, _, hre⟩
      simp [hjB, hjI, hre]
    · rw [if_neg hjI] at hr
      rcases hr with ⟨u0, _, hre⟩
      simp [hjB, hjI, hre]

lemma encodeData_exists_inj (n r : ℕ) (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    ∃ f : Data n r → SeqSet n r, Function.Injective f := by
  refine ⟨fun d => ⟨dataWord d, dataWord_valid hr2 hrn d⟩, ?_⟩
  intro d1 d2 heq
  have hw : ∀ j : Fin r, dataWord d1 j = dataWord d2 j :=
    fun j => congrFun (congrArg Subtype.val heq) j
  have hrun_eq : ∀ j : Fin r, runLengths (dataWord d1 j) = runLengths (dataWord d2 j) :=
    fun j => congrArg runLengths (hw j)
  have hB_eq : d1.B = d2.B := by
    ext j
    rw [dataWord_memB_iff hr2 hrn d1 j, dataWord_memB_iff hr2 hrn d2 j, hrun_eq j]
  have hb_eq : d1.b = d2.b := by
    have h1 : d1.B.card = d1.b := (Finset.mem_powersetCard.mp d1.2.1.property).2
    have h2 : d2.B.card = d2.b := (Finset.mem_powersetCard.mp d2.2.1.property).2
    rw [hB_eq] at h1
    omega
  have hxs_eq : dataXs d1 = dataXs d2 := by
    have hlen1 : (dataXs d1).length = d1.b := (dataXs_props hrn d1).1
    have hlen2 : (dataXs d2).length = d2.b := (dataXs_props hrn d2).1
    have hB1card : d1.B.card = d1.b := (Finset.mem_powersetCard.mp d1.2.1.property).2
    obtain ⟨e, he⟩ := rankIn_equiv d1.B hB1card
    apply List.ext_getElem (by omega)
    intro k hk1 hk2
    let j := e.symm ⟨k, by omega⟩
    have hj1 : j.val ∈ d1.B := j.property
    have hj2 : j.val ∈ d2.B := hB_eq ▸ hj1
    have hrank : rankIn d1.B j.val = k := by
      have := he j
      simpa [j] using this.symm
    have hcf1 := (dataWord_counts hr2 hrn d1 j.val).1
    have hcf2 := (dataWord_counts hr2 hrn d2 j.val).1
    rw [hw j.val] at hcf1
    have hl_eq : dataL d1 j.val = dataL d2 j.val := by omega
    simp only [dataL, hj1, ↓reduceIte, ← hB_eq, hrank] at hl_eq
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at hl_eq
    simp only [Option.getD_some] at hl_eq
    omega
  have hSl_eq : d1.Sl = d2.Sl := by
    have hofFn := runLengths_injective hxs_eq
    ext j
    have hget := congrArg (fun L : List Bool => L[j.val]?) hofFn
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at hget
    by_cases h1 : j ∈ d1.Sl <;> by_cases h2 : j ∈ d2.Sl <;> simp [h1, h2] at hget ⊢
  have hI_eq : d1.I = d2.I := by
    ext j
    rw [dataWord_memI_iff hr2 hrn d1 j, dataWord_memI_iff hr2 hrn d2 j, hB_eq, hrun_eq j]
  have hi_eq : d1.i = d2.i := by
    have h1 : d1.I.card = d1.i := (Finset.mem_powersetCard.mp d1.2.2.2.2.1.property).2
    have h2 : d2.I.card = d2.i := (Finset.mem_powersetCard.mp d2.2.2.2.2.1.property).2
    rw [hI_eq] at h1
    omega
  have hbins_eq : dataBins d1 = dataBins d2 := by
    have hch_eq : dataChunks d1 = dataChunks d2 := by
      apply List.ext_getElem
      · simp [dataChunks, splitBy_length]
      · intro k hk1 hk2
        have hkr : k < r := by simpa [dataChunks, splitBy_length] using hk1
        have h1 := dataWord_decode hr2 hrn d1 ⟨k, hkr⟩
        have h2 := dataWord_decode hr2 hrn d2 ⟨k, hkr⟩
        rw [hrun_eq ⟨k, hkr⟩] at h1
        have heq_d : (dataChunks d1).getD k [] = (dataChunks d2).getD k [] := h1.symm.trans h2
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2] at heq_d
        simpa using heq_d
    rw [← splitBy_flatten _ _ (dataNumBins_sum hr2 hrn d1),
      ← splitBy_flatten _ _ (dataNumBins_sum hr2 hrn d2)]
    exact congrArg List.flatten hch_eq
  rcases d1 with ⟨⟨b1, hb1⟩, ⟨B1, hB1⟩, ⟨Sl1, hSl1⟩, ⟨i1, hi1⟩, ⟨I1, hI1⟩, ⟨Sc1, hSc1⟩⟩
  rcases d2 with ⟨⟨b2, hb2⟩, ⟨B2, hB2⟩, ⟨Sl2, hSl2⟩, ⟨i2, hi2⟩, ⟨I2, hI2⟩, ⟨Sc2, hSc2⟩⟩
  dsimp only [Data.b, Data.B, Data.Sl, Data.i, Data.I, Data.Sc] at hb_eq hB_eq hSl_eq hi_eq hI_eq
  subst hb_eq
  subst hB_eq
  subst hSl_eq
  have hi_fin : (⟨i1, hi1⟩ : Fin (r - b1 + 1)) = ⟨i2, hi2⟩ := Fin.ext hi_eq
  cases hi_fin
  subst hI_eq
  have hSc_eq : Sc1 = Sc2 := by
    have hofFn := runLengths_injective hbins_eq
    ext j
    have hget := congrArg (fun L : List Bool => L[j.val]?) hofFn
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at hget
    by_cases h1 : j ∈ Sc1 <;> by_cases h2 : j ∈ Sc2 <;> simp [h1, h2] at hget ⊢
  subst hSc_eq
  rfl

/-! ### Section 3: Raney Cycle Lemma (SeqSet n r ↪ ValidLuk n r × Fin r) -/

abbrev ValidLuk (n r : ℕ) :=
  { w : SeqSet n r //
    ∀ k : ℕ, k < r →
      (0 : ℤ) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k),
        (((w.val j).count true : ℤ) - 1) }

instance instFiniteValidLuk (n r : ℕ) : Finite (ValidLuk n r) :=
  Subtype.finite

def cshift {r : ℕ} (s : Fin r) (w : Fin r → List Bool) : Fin r → List Bool :=
  fun t => w (s + t)

lemma seqSet_to_validLuk_prod (n r : ℕ) (hr : 1 ≤ r) :
    ∃ g : SeqSet n r → ValidLuk n r × Fin r, Function.Injective g := by
  have : NeZero r := ⟨by omega⟩
  have hrpos : 0 < r := by omega
  have hex : ∀ w : SeqSet n r, ∃ s : Fin r,
      ∃ hw' : SeqSet n r, hw'.val = cshift s w.val ∧
        ∀ k : ℕ, k < r →
          (0 : ℤ) ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < k),
            (((hw'.val t).count true : ℤ) - 1) := by
    intro w
    let d : Fin r → ℤ := fun j => ((w.val j).count true : ℤ) - 1
    have hd_sum : ∑ j : Fin r, d j = -1 := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hct : (∑ j : Fin r, ((w.val j).count true : ℤ)) = ((r - 1 : ℕ) : ℤ) := by
        rw [← Nat.cast_sum, w.property.2.1]
      rw [hct]
      omega
    let P : Fin r → ℤ := fun k =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k.val), d j
    have hP0 : P ⟨0, hrpos⟩ = 0 := by simp [P]
    let img := Finset.univ.image P
    have himg : img.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
    let M : ℤ := img.min' himg
    let Smin : Finset (Fin r) := Finset.univ.filter (fun k => P k = M)
    have hSmin : Smin.Nonempty := by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem img himg)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let s : Fin r := Smin.min' hSmin
    have hs_mem : s ∈ Smin := Finset.min'_mem Smin hSmin
    have hPs : P s = M := (Finset.mem_filter.mp hs_mem).2
    have hPs_le : ∀ k : Fin r, P s ≤ P k := by
      intro k
      rw [hPs]
      exact Finset.min'_le img (P k) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    have hPs_lt : ∀ k : Fin r, k < s → P s < P k := by
      intro k hks
      rcases lt_or_eq_of_le (hPs_le k) with hlt | heq
      · exact hlt
      · have hkS : k ∈ Smin := Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.symm.trans hPs⟩
        have hslk : s ≤ k := Finset.min'_le Smin k hkS
        exact absurd (lt_of_lt_of_le hks hslk) (lt_irrefl k)
    have hw'_prop :
        (∀ j, 1 ≤ (cshift s w.val j).count false ∧ 2 ≤ (cshift s w.val j).length) ∧
        (∑ j : Fin r, (cshift s w.val j).count true) = r - 1 ∧
        (∑ j : Fin r, (cshift s w.val j).count false) = n + 1 := by
      refine ⟨fun j => w.property.1 (s + j), ?_, ?_⟩
      · simpa [cshift] using
          (Equiv.sum_comp (Equiv.addLeft s) (fun j => (w.val j).count true)).trans w.property.2.1
      · simpa [cshift] using
          (Equiv.sum_comp (Equiv.addLeft s) (fun j => (w.val j).count false)).trans w.property.2.2
    refine ⟨s, ⟨cshift s w.val, hw'_prop⟩, rfl, ?_⟩
    intro k hk
    change (0 : ℤ) ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < k), d (s + t)
    have himg_sum : (∑ t ∈ Finset.univ.filter (fun t : Fin r => t.val < k), d (s + t)) =
        ∑ j ∈ (Finset.univ.filter (fun t : Fin r => t.val < k)).image (fun t => s + t), d j := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact add_left_cancel hab
    rw [himg_sum]
    have hge_s : (∑ j ∈ Finset.univ.filter (fun j : Fin r => s.val ≤ j.val), d j) = -1 - P s := by
      have hpart : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < s.val), d j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.val < s.val), d j) =
          ∑ j : Fin r, d j := Finset.sum_filter_add_sum_filter_not _ _ _
      have hfilt : Finset.univ.filter (fun j : Fin r => ¬ j.val < s.val) =
          Finset.univ.filter (fun j : Fin r => s.val ≤ j.val) := by
        ext j; simp [not_lt]
      rw [hfilt, hd_sum] at hpart
      change P s + _ = -1 at hpart
      omega
    by_cases hsk : s.val + k < r
    · let u : Fin r := ⟨s.val + k, hsk⟩
      have himg_eq : (Finset.univ.filter (fun t : Fin r => t.val < k)).image (fun t => s + t) =
          Finset.univ.filter (fun j : Fin r => s.val ≤ j.val ∧ j.val < u.val) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, u]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have hval : (s + t).val = s.val + t.val := by
            rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
          omega
        · rintro ⟨h1, h2⟩
          refine ⟨⟨j.val - s.val, by omega⟩, by dsimp only; omega, ?_⟩
          apply Fin.ext
          rw [Fin.val_add]
          dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      rw [himg_eq]
      have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < s.val), d j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin r => s.val ≤ j.val ∧ j.val < u.val), d j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < u.val), d j := by
        rw [← Finset.sum_union]
        · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, u]; omega
        · rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter] at h1 h2
          omega
      have hle := hPs_le u
      change P s + _ = P u at hsplit
      omega
    · by_cases hsk_eq : s.val + k = r
      · have himg_eq : (Finset.univ.filter (fun t : Fin r => t.val < k)).image (fun t => s + t) =
            Finset.univ.filter (fun j : Fin r => s.val ≤ j.val) := by
          ext j
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have hval : (s + t).val = s.val + t.val := by
              rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
            omega
          · intro h1
            refine ⟨⟨j.val - s.val, by omega⟩, by dsimp only; omega, ?_⟩
            apply Fin.ext
            rw [Fin.val_add]
            dsimp only
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
        rw [himg_eq, hge_s]
        have hs0 : (⟨0, hrpos⟩ : Fin r) < s := by
          change 0 < s.val
          omega
        have hlt := hPs_lt ⟨0, hrpos⟩ hs0
        rw [hP0] at hlt
        omega
      · have hsk_gt : r < s.val + k := by omega
        let v : Fin r := ⟨s.val + k - r, by omega⟩
        have hvs : v < s := by
          change s.val + k - r < s.val
          omega
        have himg_eq : (Finset.univ.filter (fun t : Fin r => t.val < k)).image (fun t => s + t) =
            Finset.univ.filter (fun j : Fin r => s.val ≤ j.val) ∪
            Finset.univ.filter (fun j : Fin r => j.val < v.val) := by
          ext j
          simp only [Finset.mem_image, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, v]
          constructor
          · rintro ⟨t, ht, rfl⟩
            by_cases hst : s.val + t.val < r
            · left
              have hval : (s + t).val = s.val + t.val := by
                rw [Fin.val_add, Nat.mod_eq_of_lt hst]
              omega
            · right
              have hval : (s + t).val = s.val + t.val - r := by
                rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
          · rintro (h1 | h2)
            · refine ⟨⟨j.val - s.val, by omega⟩, by dsimp only; omega, ?_⟩
              apply Fin.ext
              rw [Fin.val_add]
              dsimp only
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            · refine ⟨⟨j.val + r - s.val, by omega⟩, by dsimp only; omega, ?_⟩
              apply Fin.ext
              rw [Fin.val_add]
              dsimp only
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin r => s.val ≤ j.val))
            (Finset.univ.filter (fun j : Fin r => j.val < v.val)) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter] at h1 h2
          have : v.val < s.val := hvs
          omega
        rw [himg_eq, Finset.sum_union hdisj, hge_s]
        have hlt := hPs_lt v hvs
        change (0 : ℤ) ≤ -1 - P s + P v
        omega
  choose s hw' hshift hvalid using hex
  refine ⟨fun w => (⟨hw' w, hvalid w⟩, s w), ?_⟩
  intro w1 w2 heq
  have hs : s w1 = s w2 := congrArg Prod.snd heq
  have hval : (hw' w1).val = (hw' w2).val :=
    congrArg (fun p => p.1.val.val) heq
  rw [hshift w1, hshift w2, hs] at hval
  apply Subtype.ext
  funext j
  have h1 := congrFun hval (j - s w2)
  simpa [cshift, add_sub_cancel] using h1

lemma fval_le_card_validLuk (n r : ℕ) (hr2 : 2 ≤ r) (hrn : r ≤ n) :
    Fval n r ≤ Nat.card (ValidLuk n r) := by
  classical
  let _ : Fintype (SeqSet n r) := Fintype.ofFinite _
  let _ : Fintype (ValidLuk n r) := Fintype.ofFinite _
  obtain ⟨f, hf⟩ := encodeData_exists_inj n r hr2 hrn
  obtain ⟨g, hg⟩ := seqSet_to_validLuk_prod n r (by omega)
  have h1 : Fintype.card (Data n r) ≤ Fintype.card (ValidLuk n r × Fin r) :=
    Fintype.card_le_of_injective (g ∘ f) (hg.comp hf)
  rw [card_data, Fintype.card_prod, Fintype.card_fin] at h1
  rw [Nat.card_eq_fintype_card, Fval]
  exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact h1)

/-! ### Section 4: Planted plane trees and Lukasiewicz stack parser -/

inductive PTree
  | leaf : PTree
  | node : List PTree → PTree

def PTree.isNode : PTree → Bool
  | .leaf => false
  | .node _ => true

inductive ValidTree : PTree → Prop
  | leaf : ValidTree .leaf
  | node {cs : List PTree} :
      2 ≤ cs.length → PTree.leaf ∈ cs → (∀ c ∈ cs, ValidTree c) → ValidTree (.node cs)

mutual
  def PTree.internalCount : PTree → ℕ
    | .leaf => 0
    | .node cs => 1 + PTree.internalCountList cs

  def PTree.internalCountList : List PTree → ℕ
    | [] => 0
    | c :: cs => c.internalCount + PTree.internalCountList cs
end

mutual
  def PTree.leafCount : PTree → ℕ
    | .leaf => 1
    | .node cs => PTree.leafCountList cs

  def PTree.leafCountList : List PTree → ℕ
    | [] => 0
    | c :: cs => c.leafCount + PTree.leafCountList cs
end

mutual
  def PTree.preorder : PTree → List (List Bool)
    | .leaf => []
    | .node cs => cs.map PTree.isNode :: PTree.preorderList cs

  def PTree.preorderList : List PTree → List (List Bool)
    | [] => []
    | c :: cs => c.preorder ++ PTree.preorderList cs
end

def fillChildren : List Bool → List PTree → Option (List PTree × List PTree)
  | [], st => some ([], st)
  | false :: us, st =>
      match fillChildren us st with
      | some (cs, rest) => some (.leaf :: cs, rest)
      | none => none
  | true :: _, [] => none
  | true :: us, t :: st =>
      match fillChildren us st with
      | some (cs, rest) => some (t :: cs, rest)
      | none => none

lemma fillChildren_spec (u : List Bool) (st : List PTree)
    (hlen : u.count true ≤ st.length)
    (hst : ∀ t ∈ st, ValidTree t ∧ t.isNode = true) :
    ∃ cs rest, fillChildren u st = some (cs, rest) ∧
      cs.length = u.length ∧
      (false ∈ u → PTree.leaf ∈ cs) ∧
      cs.map PTree.isNode = u ∧
      rest.length + u.count true = st.length ∧
      PTree.preorderList cs ++ PTree.preorderList rest = PTree.preorderList st ∧
      PTree.internalCountList cs + PTree.internalCountList rest = PTree.internalCountList st ∧
      PTree.leafCountList cs + PTree.leafCountList rest =
        u.count false + PTree.leafCountList st ∧
      (∀ c ∈ cs, ValidTree c) ∧
      (∀ t ∈ rest, ValidTree t ∧ t.isNode = true) := by
  induction u generalizing st with
  | nil =>
    exact ⟨[], st, rfl, rfl, by simp, rfl, by simp, by simp [PTree.preorderList],
      by simp [PTree.internalCountList], by simp [PTree.leafCountList], by simp, hst⟩
  | cons b us ih =>
    cases b
    · simp only [List.count_cons, Bool.false_beq, Bool.not_true] at hlen
      obtain ⟨cs, rest, hfill, hclen, hleaf, hmap, hrlen, hpre, hint, hlc, hvc, hvr⟩ :=
        ih st (by simpa using hlen) hst
      refine ⟨.leaf :: cs, rest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hvr⟩
      · simp [fillChildren, hfill]
      · simp [hclen]
      · intro _; simp
      · simp [PTree.isNode, hmap]
      · simpa [List.count_cons] using hrlen
      · simp [PTree.preorderList, PTree.preorder, hpre]
      · simp [PTree.internalCountList, PTree.internalCount, hint]
      · simp only [PTree.leafCountList, PTree.leafCount, List.count_cons, beq_self_eq_true,
          ↓reduceIte]
        omega
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ValidTree.leaf
        · exact hvc c hc'
    · cases st with
      | nil =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_nil] at hlen
        omega
      | cons t st' =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hlen
        have ht : ValidTree t ∧ t.isNode = true := hst t List.mem_cons_self
        have hst' : ∀ x ∈ st', ValidTree x ∧ x.isNode = true :=
          fun x hx => hst x (List.mem_cons_of_mem t hx)
        obtain ⟨cs, rest, hfill, hclen, hleaf, hmap, hrlen, hpre, hint, hlc, hvc, hvr⟩ :=
          ih st' (by omega) hst'
        refine ⟨t :: cs, rest, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hvr⟩
        · simp [fillChildren, hfill]
        · simp [hclen]
        · intro hf
          have hf' : false ∈ us := by simpa using hf
          exact List.mem_cons_of_mem t (hleaf hf')
        · simp [ht.2, hmap]
        · simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
          omega
        · simp [PTree.preorderList, List.append_assoc, hpre]
        · simp only [PTree.internalCountList]
          omega
        · simp only [PTree.leafCountList, List.count_cons, Bool.true_beq,
            Bool.false_eq_true, ↓reduceIte, add_zero]
          omega
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact ht.1
          · exact hvc c hc'

def parseList : List (List Bool) → Option (List PTree)
  | [] => some []
  | u :: ws =>
      match parseList ws with
      | none => none
      | some st =>
          match fillChildren u st with
          | none => none
          | some (cs, rest) => some (.node cs :: rest)

def netGain : List (List Bool) → ℤ
  | [] => 0
  | u :: ws => (1 - (u.count true : ℤ)) + netGain ws

lemma parseList_spec (ws : List (List Bool))
    (hwords : ∀ u ∈ ws, 1 ≤ u.count false ∧ 2 ≤ u.length)
    (hsuf : ∀ j : ℕ, j < ws.length → (1 : ℤ) ≤ netGain (ws.drop j)) :
    ∃ st, parseList ws = some st ∧
      (st.length : ℤ) = netGain ws ∧
      PTree.preorderList st = ws ∧
      PTree.internalCountList st = ws.length ∧
      PTree.leafCountList st = (ws.map (·.count false)).sum ∧
      (∀ t ∈ st, ValidTree t ∧ t.isNode = true) := by
  induction ws with
  | nil =>
    exact ⟨[], rfl, rfl, rfl, rfl, rfl, by simp⟩
  | cons u ws ih =>
    have hwords' : ∀ v ∈ ws, 1 ≤ v.count false ∧ 2 ≤ v.length :=
      fun v hv => hwords v (List.mem_cons_of_mem u hv)
    have hsuf' : ∀ j : ℕ, j < ws.length → (1 : ℤ) ≤ netGain (ws.drop j) := by
      intro j hj
      have h := hsuf (j + 1) (by simp; omega)
      simpa [List.drop_succ_cons] using h
    obtain ⟨st', hparse', hlen', hpre', hint', hlc', hvt'⟩ := ih hwords' hsuf'
    have h0 : (1 : ℤ) ≤ netGain (u :: ws) := hsuf 0 (by simp)
    simp only [netGain] at h0
    have hct_le : u.count true ≤ st'.length := by omega
    obtain ⟨cs, rest, hfill, hclen, hleaf, hmap, hrlen, hpre_c, hint_c, hlc_c, hvc, hvr⟩ :=
      fillChildren_spec u st' hct_le hvt'
    have hu : 1 ≤ u.count false ∧ 2 ≤ u.length := hwords u List.mem_cons_self
    have hfalse_mem : false ∈ u := by
      by_contra hnf
      have : u.count false = 0 := List.count_eq_zero.mpr hnf
      omega
    have hvnode : ValidTree (.node cs) :=
      ValidTree.node (by omega) (hleaf hfalse_mem) hvc
    refine ⟨.node cs :: rest, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [parseList, hparse', hfill]
    · simp only [List.length_cons, netGain]
      omega
    · simp only [PTree.preorderList, PTree.preorder, List.cons_append, hmap, hpre_c, hpre']
    · simp only [PTree.internalCountList, PTree.internalCount, List.length_cons]
      omega
    · simp only [PTree.leafCountList, PTree.leafCount, List.map_cons, List.sum_cons]
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨hvnode, rfl⟩
      · exact hvr t ht'

lemma netGain_append (a b : List (List Bool)) :
    netGain (a ++ b) = netGain a + netGain b := by
  induction a with
  | nil => simp [netGain]
  | cons u a ih => simp [netGain, ih, add_assoc]

lemma netGain_ofFn {r : ℕ} (f : Fin r → List Bool) :
    netGain (List.ofFn f) = ∑ j : Fin r, (1 - ((f j).count true : ℤ)) := by
  induction r with
  | zero => simp [netGain]
  | succ r ih =>
    rw [List.ofFn_succ, netGain, Fin.sum_univ_succ, ih]

lemma netGain_take_ofFn {r : ℕ} (f : Fin r → List Bool) (k : ℕ) (hk : k ≤ r) :
    netGain ((List.ofFn f).take k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), (1 - ((f j).count true : ℤ)) := by
  induction k with
  | zero => simp [netGain]
  | succ k ih =>
    have hkr : k < r := by omega
    have htake : (List.ofFn f).take (k + 1) =
        (List.ofFn f).take k ++ [f ⟨k, hkr⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn]
      simp [hkr]
    rw [htake, netGain_append, ih (by omega)]
    simp only [netGain, add_zero]
    have hfilt : Finset.univ.filter (fun j : Fin r => j.val < k + 1) =
        insert ⟨k, hkr⟩ (Finset.univ.filter (fun j : Fin r => j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hkr⟩ : Fin r) ∉ Finset.univ.filter (fun j : Fin r => j.val < k) := by
      simp
    rw [hfilt, Finset.sum_insert hnot, add_comm]

abbrev ValidPTree (n r : ℕ) :=
  { t : PTree // ValidTree t ∧ t.isNode = true ∧ t.internalCount = r ∧ t.leafCount = n + 1 }

lemma validLuk_to_validPTree (n r : ℕ) (hr : 1 ≤ r) :
    ∃ p : ValidLuk n r → ValidPTree n r, Function.Injective p := by
  have hex : ∀ w : ValidLuk n r, ∃ t : ValidPTree n r, t.val.preorder = List.ofFn w.val.val := by
    intro w
    let ws := List.ofFn w.val.val
    have hwords : ∀ u ∈ ws, 1 ≤ u.count false ∧ 2 ≤ u.length := by
      intro u hu
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      exact w.val.property.1 j
    have hnet_tot : netGain ws = 1 := by
      rw [netGain_ofFn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hct : (∑ j : Fin r, ((w.val.val j).count true : ℤ)) = ((r - 1 : ℕ) : ℤ) := by
        rw [← Nat.cast_sum, w.val.property.2.1]
      rw [hct]
      omega
    have hsuf : ∀ j : ℕ, j < ws.length → (1 : ℤ) ≤ netGain (ws.drop j) := by
      intro j hj
      have hjr : j < r := by simpa [ws] using hj
      have hsplit : netGain (ws.take j) + netGain (ws.drop j) = netGain ws := by
        rw [← netGain_append, List.take_append_drop]
      rw [hnet_tot, netGain_take_ofFn _ _ (le_of_lt hjr)] at hsplit
      have hluk := w.property j hjr
      have hneg : (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j),
          (1 - ((w.val.val i).count true : ℤ))) =
          - ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.val < j),
            (((w.val.val i).count true : ℤ) - 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      omega
    obtain ⟨st, _, hlen, hpre, hint, hlc, hvt⟩ := parseList_spec ws hwords hsuf
    rw [hnet_tot] at hlen
    have hst1 : st.length = 1 := by omega
    cases st with
    | nil => simp at hst1
    | cons t rest =>
      cases rest with
      | cons _ _ => simp at hst1
      | nil =>
        have htl : (ws.map (·.count false)).sum = n + 1 := by
          have : ws.map (·.count false) = List.ofFn (fun j => (w.val.val j).count false) := by
            simp [ws, List.map_ofFn, Function.comp_def]
          rw [this, ← sum_fin_eq_list_sum, w.val.property.2.2]
        simp only [PTree.preorderList, List.append_nil] at hpre
        simp only [PTree.internalCountList, add_zero, ws, List.length_ofFn] at hint
        simp only [PTree.leafCountList, add_zero, htl] at hlc
        have ht : ValidTree t ∧ t.isNode = true := hvt t List.mem_cons_self
        exact ⟨⟨t, ht.1, ht.2, hint, hlc⟩, hpre⟩
  choose p hp using hex
  refine ⟨p, ?_⟩
  intro w1 w2 heq
  have hpre : List.ofFn w1.val.val = List.ofFn w2.val.val := by
    rw [← hp w1, ← hp w2, heq]
  apply Subtype.ext
  apply Subtype.ext
  exact List.ofFn_injective hpre

/-! ### Section 5: Chords of a planted plane tree, vertex bound, and graph construction -/

mutual
  def chords (a : ℕ) : PTree → Finset (ℕ × ℕ)
    | .leaf => ∅
    | .node cs => chordsList a cs

  def chordsList (a : ℕ) : List PTree → Finset (ℕ × ℕ)
    | [] => ∅
    | .leaf :: rest => chordsList (a + 1) rest
    | (c@(.node _)) :: rest =>
        insert (a, a + c.leafCount) (chords a c ∪ chordsList (a + c.leafCount) rest)
end

lemma leafCount_pos {t : PTree} (ht : ValidTree t) : 1 ≤ t.leafCount := by
  induction ht with
  | leaf => simp [PTree.leafCount]
  | @node cs hlen _ _ ih =>
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      have hc := ih c List.mem_cons_self
      simp only [PTree.leafCount, PTree.leafCountList]
      omega

lemma leafCountList_ge_length {cs : List PTree} (hcs : ∀ c ∈ cs, ValidTree c) :
    cs.length ≤ PTree.leafCountList cs := by
  induction cs with
  | nil => simp [PTree.leafCountList]
  | cons c rest ih =>
    have hc := leafCount_pos (hcs c List.mem_cons_self)
    have hr := ih (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    simp only [List.length_cons, PTree.leafCountList]
    omega

lemma leafCount_ge_two {t : PTree} (ht : ValidTree t) (hn : t.isNode = true) :
    2 ≤ t.leafCount := by
  cases ht with
  | leaf => simp [PTree.isNode] at hn
  | @node cs hlen _ hvc =>
    have := leafCountList_ge_length hvc
    simp only [PTree.leafCount]
    omega

lemma chordsList_bounds {cs : List PTree} (hcs : ∀ c ∈ cs, ValidTree c)
    (ih : ∀ c ∈ cs, ∀ a u v, (u, v) ∈ chords a c →
      a ≤ u ∧ u + 2 ≤ v ∧ v ≤ a + c.leafCount ∧ (u, v) ≠ (a, a + c.leafCount))
    (a u v : ℕ) (hmem : (u, v) ∈ chordsList a cs) :
    a ≤ u ∧ u + 2 ≤ v ∧ v ≤ a + PTree.leafCountList cs ∧
      (2 ≤ cs.length → (u, v) ≠ (a, a + PTree.leafCountList cs)) := by
  induction cs generalizing a with
  | nil => simp [chordsList] at hmem
  | cons c rest ihList =>
    have hvc : ValidTree c := hcs c List.mem_cons_self
    have hvr : ∀ x ∈ rest, ValidTree x := fun x hx => hcs x (List.mem_cons_of_mem c hx)
    have ihr : ∀ x ∈ rest, ∀ a' u' v', (u', v') ∈ chords a' x →
        a' ≤ u' ∧ u' + 2 ≤ v' ∧ v' ≤ a' + x.leafCount ∧ (u', v') ≠ (a', a' + x.leafCount) :=
      fun x hx => ih x (List.mem_cons_of_mem c hx)
    cases hc : c with
    | leaf =>
      subst hc
      simp only [chordsList] at hmem
      obtain ⟨h1, h2, h3, _⟩ := ihList hvr ihr (a + 1) hmem
      simp only [PTree.leafCountList, PTree.leafCount]
      refine ⟨by omega, h2, by omega, ?_⟩
      intro _ heq
      have : u = a := congrArg Prod.fst heq
      omega
    | node cs' =>
      subst hc
      simp only [chordsList, Finset.mem_insert, Finset.mem_union] at hmem
      have hl2 : 2 ≤ (PTree.node cs').leafCount := leafCount_ge_two hvc rfl
      have hrest_ge : rest.length ≤ PTree.leafCountList rest := leafCountList_ge_length hvr
      simp only [PTree.leafCountList, List.length_cons]
      rcases hmem with htop | hsub | hrest
      · have hu : u = a := congrArg Prod.fst htop
        have hv : v = a + (PTree.node cs').leafCount := congrArg Prod.snd htop
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro hlen heq
        have hv2 : v = a + ((PTree.node cs').leafCount + PTree.leafCountList rest) :=
          congrArg Prod.snd heq
        omega
      · obtain ⟨h1, h2, h3, h4⟩ := ih (PTree.node cs') List.mem_cons_self a u v hsub
        refine ⟨h1, h2, by omega, ?_⟩
        intro hlen heq
        have hv2 : v = a + ((PTree.node cs').leafCount + PTree.leafCountList rest) :=
          congrArg Prod.snd heq
        omega
      · obtain ⟨h1, h2, h3, _⟩ := ihList hvr ihr (a + (PTree.node cs').leafCount) hrest
        refine ⟨by omega, h2, by omega, ?_⟩
        intro _ heq
        have hu : u = a := congrArg Prod.fst heq
        omega

lemma chords_bounds {t : PTree} (ht : ValidTree t) (a u v : ℕ) (hmem : (u, v) ∈ chords a t) :
    a ≤ u ∧ u + 2 ≤ v ∧ v ≤ a + t.leafCount ∧ (u, v) ≠ (a, a + t.leafCount) := by
  induction ht generalizing a u v with
  | leaf => simp [chords] at hmem
  | @node cs hlen _ hvc ih =>
    simp only [chords] at hmem
    obtain ⟨h1, h2, h3, h4⟩ := chordsList_bounds hvc ih a u v hmem
    exact ⟨h1, h2, h3, h4 hlen⟩

lemma chordsList_card {cs : List PTree} (hcs : ∀ c ∈ cs, ValidTree c)
    (ih : ∀ c ∈ cs, ∀ a, c.isNode = true → (chords a c).card = c.internalCount - 1)
    (a : ℕ) :
    (chordsList a cs).card = PTree.internalCountList cs := by
  induction cs generalizing a with
  | nil => simp [chordsList, PTree.internalCountList]
  | cons c rest ihList =>
    have hvc : ValidTree c := hcs c List.mem_cons_self
    have hvr : ∀ x ∈ rest, ValidTree x := fun x hx => hcs x (List.mem_cons_of_mem c hx)
    have ihr : ∀ x ∈ rest, ∀ a', x.isNode = true → (chords a' x).card = x.internalCount - 1 :=
      fun x hx => ih x (List.mem_cons_of_mem c hx)
    cases hc : c with
    | leaf =>
      subst hc
      simp only [chordsList, PTree.internalCountList, PTree.internalCount, zero_add]
      exact ihList hvr ihr (a + 1)
    | node cs' =>
      subst hc
      simp only [chordsList, PTree.internalCountList]
      have hl2 : 2 ≤ (PTree.node cs').leafCount := leafCount_ge_two hvc rfl
      have hdisj : Disjoint (chords a (.node cs'))
          (chordsList (a + (PTree.node cs').leafCount) rest) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have hb1 := chords_bounds hvc a p.1 p.2 hp1
        have hb2 := chordsList_bounds hvr
          (fun x hx a' u' v' hm => chords_bounds (hvr x hx) a' u' v' hm)
          (a + (PTree.node cs').leafCount) p.1 p.2 hp2
        omega
      have hnotmem : (a, a + (PTree.node cs').leafCount) ∉
          chords a (.node cs') ∪ chordsList (a + (PTree.node cs').leafCount) rest := by
        rw [Finset.mem_union, not_or]
        refine ⟨?_, ?_⟩
        · intro hm
          exact (chords_bounds hvc a _ _ hm).2.2.2 rfl
        · intro hm
          have hb2 := chordsList_bounds hvr
            (fun x hx a' u' v' hm' => chords_bounds (hvr x hx) a' u' v' hm')
            (a + (PTree.node cs').leafCount) _ _ hm
          omega
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
        ih (.node cs') List.mem_cons_self a rfl, ihList hvr ihr (a + (PTree.node cs').leafCount)]
      simp only [PTree.internalCount]
      omega

lemma chords_card {t : PTree} (ht : ValidTree t) (hn : t.isNode = true) (a : ℕ) :
    (chords a t).card = t.internalCount - 1 := by
  induction ht generalizing a with
  | leaf => simp [PTree.isNode] at hn
  | @node cs _ _ hvc ih =>
    simp only [chords, PTree.internalCount]
    rw [chordsList_card hvc (fun c hc a' hcn => ih c hc hcn a') a]
    omega

lemma chordsList_noncrossing {cs : List PTree} (hcs : ∀ c ∈ cs, ValidTree c)
    (ih : ∀ c ∈ cs, ∀ a u1 v1 u2 v2, (u1, v1) ∈ chords a c → (u2, v2) ∈ chords a c →
      ¬ (u1 < u2 ∧ u2 < v1 ∧ v1 < v2))
    (a u1 v1 u2 v2 : ℕ)
    (h1 : (u1, v1) ∈ chordsList a cs) (h2 : (u2, v2) ∈ chordsList a cs) :
    ¬ (u1 < u2 ∧ u2 < v1 ∧ v1 < v2) := by
  induction cs generalizing a with
  | nil => simp [chordsList] at h1
  | cons c rest ihList =>
    have hvc : ValidTree c := hcs c List.mem_cons_self
    have hvr : ∀ x ∈ rest, ValidTree x := fun x hx => hcs x (List.mem_cons_of_mem c hx)
    have ihr : ∀ x ∈ rest, ∀ a' u1' v1' u2' v2', (u1', v1') ∈ chords a' x →
        (u2', v2') ∈ chords a' x → ¬ (u1' < u2' ∧ u2' < v1' ∧ v1' < v2') :=
      fun x hx => ih x (List.mem_cons_of_mem c hx)
    cases hc : c with
    | leaf =>
      subst hc
      simp only [chordsList] at h1 h2
      exact ihList hvr ihr (a + 1) h1 h2
    | node cs' =>
      subst hc
      simp only [chordsList, Finset.mem_insert, Finset.mem_union] at h1 h2
      have hb_sub : ∀ u v, (u, v) ∈ chords a (.node cs') →
          a ≤ u ∧ v ≤ a + (PTree.node cs').leafCount := by
        intro u v hm
        have := chords_bounds hvc a u v hm
        exact ⟨this.1, this.2.2.1⟩
      have hb_rest : ∀ u v, (u, v) ∈ chordsList (a + (PTree.node cs').leafCount) rest →
          a + (PTree.node cs').leafCount ≤ u := by
        intro u v hm
        exact (chordsList_bounds hvr
          (fun x hx a' u' v' hm' => chords_bounds (hvr x hx) a' u' v' hm')
          (a + (PTree.node cs').leafCount) u v hm).1
      rcases h1 with h1t | h1s | h1r <;> rcases h2 with h2t | h2s | h2r
      · have := Prod.mk.inj h1t; have := Prod.mk.inj h2t; omega
      · have := Prod.mk.inj h1t; have := hb_sub u2 v2 h2s; omega
      · have := Prod.mk.inj h1t; have := hb_rest u2 v2 h2r; omega
      · have := hb_sub u1 v1 h1s; have := Prod.mk.inj h2t; omega
      · exact ih (.node cs') List.mem_cons_self a u1 v1 u2 v2 h1s h2s
      · have := hb_sub u1 v1 h1s; have := hb_rest u2 v2 h2r; omega
      · have := hb_rest u1 v1 h1r; have := Prod.mk.inj h2t; omega
      · have := hb_rest u1 v1 h1r; have := hb_sub u2 v2 h2s; omega
      · exact ihList hvr ihr (a + (PTree.node cs').leafCount) h1r h2r

lemma chords_noncrossing {t : PTree} (ht : ValidTree t) (a u1 v1 u2 v2 : ℕ)
    (h1 : (u1, v1) ∈ chords a t) (h2 : (u2, v2) ∈ chords a t) :
    ¬ (u1 < u2 ∧ u2 < v1 ∧ v1 < v2) := by
  induction ht generalizing a u1 v1 u2 v2 with
  | leaf => simp [chords] at h1
  | @node cs _ _ hvc ih =>
    simp only [chords] at h1 h2
    exact chordsList_noncrossing hvc ih a u1 v1 u2 v2 h1 h2

lemma chordsList_inj {cs1 : List PTree} (hcs1 : ∀ c ∈ cs1, ValidTree c)
    (ih : ∀ c ∈ cs1, ∀ a t2, ValidTree t2 → c.isNode = true → t2.isNode = true →
      chords a c = chords a t2 → c.leafCount = t2.leafCount → c = t2)
    (a : ℕ) (cs2 : List PTree) (hcs2 : ∀ c ∈ cs2, ValidTree c)
    (hch : chordsList a cs1 = chordsList a cs2)
    (hl : PTree.leafCountList cs1 = PTree.leafCountList cs2) :
    cs1 = cs2 := by
  induction cs1 generalizing a cs2 with
  | nil =>
    cases cs2 with
    | nil => rfl
    | cons c2 r2 =>
      have hc2 := leafCount_pos (hcs2 c2 List.mem_cons_self)
      simp only [PTree.leafCountList] at hl
      omega
  | cons c1 r1 ihList =>
    have hvc1 : ValidTree c1 := hcs1 c1 List.mem_cons_self
    have hvr1 : ∀ x ∈ r1, ValidTree x := fun x hx => hcs1 x (List.mem_cons_of_mem c1 hx)
    have ihr1 : ∀ x ∈ r1, ∀ a' t2, ValidTree t2 → x.isNode = true → t2.isNode = true →
        chords a' x = chords a' t2 → x.leafCount = t2.leafCount → x = t2 :=
      fun x hx => ih x (List.mem_cons_of_mem c1 hx)
    cases cs2 with
    | nil =>
      have hc1 := leafCount_pos hvc1
      simp only [PTree.leafCountList] at hl
      omega
    | cons c2 r2 =>
      have hvc2 : ValidTree c2 := hcs2 c2 List.mem_cons_self
      have hvr2 : ∀ x ∈ r2, ValidTree x := fun x hx => hcs2 x (List.mem_cons_of_mem c2 hx)
      cases hc1 : c1 with
      | leaf =>
        subst hc1
        cases hc2 : c2 with
        | leaf =>
          subst hc2
          simp only [chordsList] at hch
          simp only [PTree.leafCountList, PTree.leafCount] at hl
          congr 1
          exact ihList hvr1 ihr1 (a + 1) r2 hvr2 hch (by omega)
        | node cs2' =>
          subst hc2
          have hmem : (a, a + (PTree.node cs2').leafCount) ∈ chordsList a (.node cs2' :: r2) := by
            simp [chordsList]
          rw [← hch] at hmem
          simp only [chordsList] at hmem
          have hb := chordsList_bounds hvr1
            (fun x hx a' u' v' hm => chords_bounds (hvr1 x hx) a' u' v' hm)
            (a + 1) _ _ hmem
          omega
      | node cs1' =>
        subst hc1
        cases hc2 : c2 with
        | leaf =>
          subst hc2
          have hmem : (a, a + (PTree.node cs1').leafCount) ∈ chordsList a (.node cs1' :: r1) := by
            simp [chordsList]
          rw [hch] at hmem
          simp only [chordsList] at hmem
          have hb := chordsList_bounds hvr2
            (fun x hx a' u' v' hm => chords_bounds (hvr2 x hx) a' u' v' hm)
            (a + 1) _ _ hmem
          omega
        | node cs2' =>
          subst hc2
          have hle12 : (PTree.node cs1').leafCount ≤ (PTree.node cs2').leafCount := by
            have hmem : (a, a + (PTree.node cs1').leafCount) ∈ chordsList a (.node cs1' :: r1) := by
              simp [chordsList]
            rw [hch] at hmem
            simp only [chordsList, Finset.mem_insert, Finset.mem_union] at hmem
            rcases hmem with htop | hsub | hrest
            · have := Prod.mk.inj htop; omega
            · have := chords_bounds hvc2 a _ _ hsub; omega
            · have hl2 := leafCount_ge_two hvc2 rfl
              have := chordsList_bounds hvr2
                (fun x hx a' u' v' hm => chords_bounds (hvr2 x hx) a' u' v' hm)
                (a + (PTree.node cs2').leafCount) _ _ hrest
              omega
          have hle21 : (PTree.node cs2').leafCount ≤ (PTree.node cs1').leafCount := by
            have hmem : (a, a + (PTree.node cs2').leafCount) ∈ chordsList a (.node cs2' :: r2) := by
              simp [chordsList]
            rw [← hch] at hmem
            simp only [chordsList, Finset.mem_insert, Finset.mem_union] at hmem
            rcases hmem with htop | hsub | hrest
            · have := Prod.mk.inj htop; omega
            · have := chords_bounds hvc1 a _ _ hsub; omega
            · have hl1 := leafCount_ge_two hvc1 rfl
              have := chordsList_bounds hvr1
                (fun x hx a' u' v' hm => chords_bounds (hvr1 x hx) a' u' v' hm)
                (a + (PTree.node cs1').leafCount) _ _ hrest
              omega
          have hlc_eq : (PTree.node cs1').leafCount = (PTree.node cs2').leafCount :=
            le_antisymm hle12 hle21
          set L := (PTree.node cs1').leafCount with hLdef
          have hch' : insert (a, a + L) (chords a (.node cs1') ∪ chordsList (a + L) r1) =
              insert (a, a + L) (chords a (.node cs2') ∪ chordsList (a + L) r2) := by
            simp only [chordsList] at hch
            rw [← hlc_eq] at hch
            exact hch
          have hsub_eq : chords a (.node cs1') = chords a (.node cs2') := by
            ext p
            have hp_iff : ∀ (t : PTree) (r : List PTree) (ht : ValidTree t)
                (hr : ∀ x ∈ r, ValidTree x) (htL : t.leafCount = L),
                p ∈ chords a t ↔
                  p ∈ insert (a, a + L) (chords a t ∪ chordsList (a + L) r) ∧
                  p.2 ≤ a + L ∧ p ≠ (a, a + L) := by
              intro t r ht hr htL
              constructor
              · intro hm
                have hb := chords_bounds ht a p.1 p.2 hm
                refine ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hm), by omega, ?_⟩
                intro heq
                exact hb.2.2.2 (by rw [htL]; exact heq)
              · rintro ⟨hm, hvle, hne⟩
                simp only [Finset.mem_insert, Finset.mem_union] at hm
                rcases hm with rfl | h1 | h2
                · exact absurd rfl hne
                · exact h1
                · have hb := chordsList_bounds hr
                    (fun x hx a' u' v' hm' => chords_bounds (hr x hx) a' u' v' hm')
                    (a + L) p.1 p.2 h2
                  omega
            rw [hp_iff (.node cs1') r1 hvc1 hvr1 rfl,
              hp_iff (.node cs2') r2 hvc2 hvr2 hlc_eq.symm, hch']
          have hrest_eq : chordsList (a + L) r1 = chordsList (a + L) r2 := by
            ext p
            have hp_iff : ∀ (t : PTree) (r : List PTree) (ht : ValidTree t)
                (hr : ∀ x ∈ r, ValidTree x) (htL : t.leafCount = L) (ht2 : 2 ≤ L),
                p ∈ chordsList (a + L) r ↔
                  p ∈ insert (a, a + L) (chords a t ∪ chordsList (a + L) r) ∧
                  a + L ≤ p.1 := by
              intro t r ht hr htL ht2
              constructor
              · intro hm
                have hb := chordsList_bounds hr
                  (fun x hx a' u' v' hm' => chords_bounds (hr x hx) a' u' v' hm')
                  (a + L) p.1 p.2 hm
                exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hm), hb.1⟩
              · rintro ⟨hm, hule⟩
                simp only [Finset.mem_insert, Finset.mem_union] at hm
                rcases hm with rfl | h1 | h2
                · simp at hule; omega
                · have hb := chords_bounds ht a p.1 p.2 h1
                  omega
                · exact h2
            have hL2 : 2 ≤ L := leafCount_ge_two hvc1 rfl
            rw [hp_iff (.node cs1') r1 hvc1 hvr1 rfl hL2,
              hp_iff (.node cs2') r2 hvc2 hvr2 hlc_eq.symm hL2, hch']
          have hc_eq : PTree.node cs1' = PTree.node cs2' :=
            ih (.node cs1') List.mem_cons_self a (.node cs2') hvc2 rfl rfl hsub_eq hlc_eq
          have hr_eq : r1 = r2 := by
            simp only [PTree.leafCountList] at hl
            exact ihList hvr1 ihr1 (a + L) r2 hvr2 hrest_eq (by omega)
          rw [hc_eq, hr_eq]

lemma chords_inj {t1 t2 : PTree} (ht1 : ValidTree t1) (ht2 : ValidTree t2)
    (hn1 : t1.isNode = true) (hn2 : t2.isNode = true) (a : ℕ)
    (hch : chords a t1 = chords a t2) (hl : t1.leafCount = t2.leafCount) :
    t1 = t2 := by
  induction ht1 generalizing a t2 with
  | leaf => simp [PTree.isNode] at hn1
  | @node cs1 _ _ hvc1 ih =>
    cases ht2 with
    | leaf => simp [PTree.isNode] at hn2
    | @node cs2 _ _ hvc2 =>
      simp only [chords] at hch
      simp only [PTree.leafCount] at hl
      congr 1
      exact chordsList_inj hvc1
        (fun c hc a' t' ht' hn1' hn2' hch' hl' => ih c hc ht' hn1' hn2' a' hch' hl')
        a cs2 hvc2 hch hl

/-- Vertices incident to at least one chord in a set of chords. -/
def chordVerts (S : Finset (ℕ × ℕ)) : Finset ℕ :=
  S.biUnion (fun p => {p.1, p.2})

lemma chordVerts_union (A B : Finset (ℕ × ℕ)) :
    chordVerts (A ∪ B) = chordVerts A ∪ chordVerts B :=
  Finset.union_biUnion

lemma chordVerts_insert (p : ℕ × ℕ) (A : Finset (ℕ × ℕ)) :
    chordVerts (insert p A) = {p.1, p.2} ∪ chordVerts A := by
  simp [chordVerts]

lemma card_union_of_inter_sub_singleton {A B : Finset ℕ} {x : ℕ}
    (h : A ∩ B ⊆ {x}) : A.card + B.card ≤ (A ∪ B).card + 1 := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 : (A ∩ B).card ≤ 1 := by
    calc (A ∩ B).card ≤ ({x} : Finset ℕ).card := Finset.card_le_card h
      _ = 1 := Finset.card_singleton x
  omega

lemma chordVerts_chordsList_subset {cs : List PTree} (hcs : ∀ c ∈ cs, ValidTree c) (a : ℕ) :
    chordVerts (chordsList a cs) ⊆ Finset.Icc a (a + PTree.leafCountList cs) := by
  intro x hx
  simp only [chordVerts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ⟨p, hm, hxp | hxp⟩
  · have hb := chordsList_bounds hcs
      (fun c hc a' u' v' hm' => chords_bounds (hcs c hc) a' u' v' hm') a p.1 p.2 hm
    simp only [Finset.mem_Icc]; omega
  · have hb := chordsList_bounds hcs
      (fun c hc a' u' v' hm' => chords_bounds (hcs c hc) a' u' v' hm') a p.1 p.2 hm
    simp only [Finset.mem_Icc]; omega

lemma internalCountList_eq_zero_of_no_node {cs : List PTree}
    (h : ¬ ∃ c ∈ cs, c.isNode = true) : PTree.internalCountList cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    cases c with
    | leaf =>
      simp only [PTree.internalCountList, PTree.internalCount, zero_add]
      exact ih (fun ⟨x, hx, hn⟩ => h ⟨x, List.mem_cons_of_mem _ hx, hn⟩)
    | node _ => exact absurd ⟨_, List.mem_cons_self, rfl⟩ h

lemma chordVerts_chordsList_bounds {cs : List PTree} (hcs : ∀ c ∈ cs, ValidTree c)
    (ih : ∀ c ∈ cs, ∀ a, c.isNode = true →
      c.internalCount + 1 ≤ (chordVerts (chords a c) ∪ {a, a + c.leafCount}).card)
    (a : ℕ) :
    ((∃ c ∈ cs, c.isNode = true) →
      PTree.internalCountList cs + 1 ≤ (chordVerts (chordsList a cs)).card) ∧
    (PTree.leaf ∈ cs →
      PTree.internalCountList cs + 2 ≤
        (chordVerts (chordsList a cs) ∪ {a, a + PTree.leafCountList cs}).card) := by
  induction cs generalizing a with
  | nil => simp
  | cons c rest ihList =>
    have hvc : ValidTree c := hcs c List.mem_cons_self
    have hvr : ∀ x ∈ rest, ValidTree x := fun x hx => hcs x (List.mem_cons_of_mem c hx)
    have ihr : ∀ x ∈ rest, ∀ a', x.isNode = true →
        x.internalCount + 1 ≤ (chordVerts (chords a' x) ∪ {a', a' + x.leafCount}).card :=
      fun x hx => ih x (List.mem_cons_of_mem c hx)
    cases hc : c with
    | leaf =>
      subst hc
      obtain ⟨hrest_node, hrest_leaf⟩ := ihList hvr ihr (a + 1)
      have hsub_rest : chordVerts (chordsList (a + 1) rest) ⊆
          Finset.Icc (a + 1) (a + 1 + PTree.leafCountList rest) :=
        chordVerts_chordsList_subset hvr (a + 1)
      have ha_not : a ∉ chordVerts (chordsList (a + 1) rest) := by
        intro hm
        have := Finset.mem_Icc.mp (hsub_rest hm)
        omega
      refine ⟨?_, ?_⟩
      · intro hex
        have hex' : ∃ x ∈ rest, x.isNode = true := by
          rcases hex with ⟨x, hx, hxn⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [PTree.isNode] at hxn
          · exact ⟨x, hx', hxn⟩
        simp only [chordsList, PTree.internalCountList, PTree.internalCount, zero_add]
        exact hrest_node hex'
      · intro _
        simp only [chordsList, PTree.internalCountList, PTree.internalCount, zero_add,
          PTree.leafCountList, PTree.leafCount]
        by_cases hex : ∃ x ∈ rest, x.isNode = true
        · have h1 := hrest_node hex
          have hsub : insert a (chordVerts (chordsList (a + 1) rest)) ⊆
              chordVerts (chordsList (a + 1) rest) ∪ {a, a + (1 + PTree.leafCountList rest)} := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | hz
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hz
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem ha_not] at hcard
          omega
        · have hz : PTree.internalCountList rest = 0 := internalCountList_eq_zero_of_no_node hex
          rw [hz]
          have hpair : ({a, a + (1 + PTree.leafCountList rest)} : Finset ℕ) ⊆
              chordVerts (chordsList (a + 1) rest) ∪ {a, a + (1 + PTree.leafCountList rest)} :=
            Finset.subset_union_right
          have hcard := Finset.card_le_card hpair
          rw [Finset.card_pair (by omega)] at hcard
          omega
    | node cs' =>
      subst hc
      set Lc := (PTree.node cs').leafCount
      set Vc := chordVerts (chords a (.node cs')) ∪ {a, a + Lc}
      have hVc_card : (PTree.node cs').internalCount + 1 ≤ Vc.card :=
        ih (.node cs') List.mem_cons_self a rfl
      have hVc_sub : Vc ⊆ Finset.Icc a (a + Lc) := by
        intro z hz
        simp only [Vc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hm | rfl | rfl
        · simp only [chordVerts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with ⟨p, hch, hzp | hzp⟩
          · have := chords_bounds hvc a p.1 p.2 hch; simp only [Finset.mem_Icc]; omega
          · have := chords_bounds hvc a p.1 p.2 hch; simp only [Finset.mem_Icc]; omega
        · simp only [Finset.mem_Icc]; omega
        · simp only [Finset.mem_Icc]; omega
      have hU_eq : chordVerts (chordsList a (.node cs' :: rest)) =
          Vc ∪ chordVerts (chordsList (a + Lc) rest) := by
        simp only [chordsList, chordVerts_insert, chordVerts_union, Vc]
        ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨hrest_node, hrest_leaf⟩ := ihList hvr ihr (a + Lc)
      have hsub_rest : chordVerts (chordsList (a + Lc) rest) ⊆
          Finset.Icc (a + Lc) (a + Lc + PTree.leafCountList rest) :=
        chordVerts_chordsList_subset hvr (a + Lc)
      refine ⟨?_, ?_⟩
      · intro _
        rw [hU_eq]
        simp only [PTree.internalCountList]
        by_cases hex : ∃ x ∈ rest, x.isNode = true
        · have h1 := hrest_node hex
          have hinter : Vc ∩ chordVerts (chordsList (a + Lc) rest) ⊆ {a + Lc} := by
            intro z hz
            rw [Finset.mem_inter] at hz
            have h1' := Finset.mem_Icc.mp (hVc_sub hz.1)
            have h2' := Finset.mem_Icc.mp (hsub_rest hz.2)
            simp only [Finset.mem_singleton]
            omega
          have hu := card_union_of_inter_sub_singleton hinter
          omega
        · have hz : PTree.internalCountList rest = 0 := internalCountList_eq_zero_of_no_node hex
          rw [hz]
          have hle : Vc.card ≤ (Vc ∪ chordVerts (chordsList (a + Lc) rest)).card :=
            Finset.card_le_card Finset.subset_union_left
          omega
      · intro hleaf
        have hleaf_rest : PTree.leaf ∈ rest := by
          rcases List.mem_cons.mp hleaf with h | h
          · cases h
          · exact h
        have h1 := hrest_leaf hleaf_rest
        set W := chordVerts (chordsList (a + Lc) rest) ∪ {a + Lc, a + Lc + PTree.leafCountList rest}
        have hW_sub : W ⊆ Finset.Icc (a + Lc) (a + Lc + PTree.leafCountList rest) := by
          intro z hz
          simp only [W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hm | rfl | rfl
          · exact hsub_rest hm
          · simp only [Finset.mem_Icc]; omega
          · simp only [Finset.mem_Icc]; omega
        have hinter : Vc ∩ W ⊆ {a + Lc} := by
          intro z hz
          rw [Finset.mem_inter] at hz
          have h1' := Finset.mem_Icc.mp (hVc_sub hz.1)
          have h2' := Finset.mem_Icc.mp (hW_sub hz.2)
          simp only [Finset.mem_singleton]
          omega
        have hu := card_union_of_inter_sub_singleton hinter
        have hset_eq : chordVerts (chordsList a (.node cs' :: rest)) ∪
            {a, a + PTree.leafCountList (.node cs' :: rest)} = Vc ∪ W := by
          rw [hU_eq]
          simp only [PTree.leafCountList, Vc, W, Lc]
          ext z
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          have hadd : a + ((PTree.node cs').leafCount + PTree.leafCountList rest) =
              a + (PTree.node cs').leafCount + PTree.leafCountList rest := by omega
          rw [hadd]
          tauto
        rw [hset_eq]
        simp only [PTree.internalCountList]
        omega

lemma chordVerts_node_plus_ends {t : PTree} (ht : ValidTree t) (hn : t.isNode = true) (a : ℕ) :
    t.internalCount + 1 ≤ (chordVerts (chords a t) ∪ {a, a + t.leafCount}).card := by
  induction ht generalizing a with
  | leaf => simp [PTree.isNode] at hn
  | @node cs _ hleaf hvc ih =>
    have h := (chordVerts_chordsList_bounds hvc
      (fun c hc a' hcn => ih c hc hcn a') a).2 hleaf
    simp only [chords, PTree.internalCount, PTree.leafCount]
    omega

lemma chordVerts_card_ge {t : PTree} (ht : ValidTree t) (hn : t.isNode = true)
    (hr : 2 ≤ t.internalCount) (a : ℕ) :
    t.internalCount ≤ (chordVerts (chords a t)).card := by
  cases ht with
  | leaf => simp [PTree.isNode] at hn
  | @node cs _ _ hvc =>
    have hex : ∃ c ∈ cs, c.isNode = true := by
      by_contra hno
      have hz := internalCountList_eq_zero_of_no_node hno
      simp only [PTree.internalCount, hz] at hr
      omega
    have h := (chordVerts_chordsList_bounds hvc
      (fun c hc a' hcn => chordVerts_node_plus_ends (hvc c hc) hcn a') a).1 hex
    simp only [chords, PTree.internalCount] at h ⊢
    omega

/-! ### Graph construction from a ValidPTree and a subset K of kept spokes -/

def chordVertsFin (n : ℕ) (C : Finset (ℕ × ℕ)) : Finset (Fin (n + 3)) :=
  Finset.univ.filter (fun a : Fin (n + 3) => a.val ∈ chordVerts C)

lemma chordVertsFin_card {n r : ℕ} (T : ValidPTree n r) :
    (chordVertsFin n (chords 1 T.val)).card = (chordVerts (chords 1 T.val)).card := by
  have hsub : chordVerts (chords 1 T.val) ⊆ Finset.Icc 1 (n + 2) := by
    intro x hx
    simp only [chordVerts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨p, hm, hxp | hxp⟩
    · have hb := chords_bounds T.property.1 1 p.1 p.2 hm
      rw [T.property.2.2.2] at hb
      simp only [Finset.mem_Icc]; omega
    · have hb := chords_bounds T.property.1 1 p.1 p.2 hm
      rw [T.property.2.2.2] at hb
      simp only [Finset.mem_Icc]; omega
  symm
  refine Finset.card_bij (fun x hx => ⟨x, by have := Finset.mem_Icc.mp (hsub hx); omega⟩)
    ?_ ?_ ?_
  · intro x hx
    simp [chordVertsFin, hx]
  · intro x _ y _ hxy
    exact congrArg Fin.val hxy
  · intro a ha
    simp only [chordVertsFin, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨a.val, ha, rfl⟩

lemma zero_not_mem_chordVertsFin {n r : ℕ} (T : ValidPTree n r) :
    (0 : Fin (n + 3)) ∉ chordVertsFin n (chords 1 T.val) := by
  simp only [chordVertsFin, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
    chordVerts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, not_exists, not_and]
  intro p hp
  have hb := chords_bounds T.property.1 1 p.1 p.2 hp
  omega

def buildGraph {n : ℕ} (hn : 2 ≤ n) (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 2 ∧ p ≠ (1, n + 2))
    (O : Finset (Fin (n + 3))) : SimpleGraph (Fin (n + 3)) where
  Adj a b :=
    ((a = 0 ∧ b ≠ 0 ∧ b ∉ O) ∨ (b = 0 ∧ a ≠ 0 ∧ a ∉ O)) ∨
    ((0 < a.val ∧ b.val = a.val + 1) ∨ (0 < b.val ∧ a.val = b.val + 1)) ∨
    ((a = 1 ∧ b = Fin.last (n + 2)) ∨ (b = 1 ∧ a = Fin.last (n + 2))) ∨
    ((a.val, b.val) ∈ C ∨ (b.val, a.val) ∈ C)
  symm := ⟨fun a b h => by
    rcases h with (h | h) | (h | h) | (h | h) | (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  loopless := ⟨fun a h => by
    have h1last : (1 : Fin (n + 3)) ≠ Fin.last (n + 2) := by
      intro heq
      have hv := congrArg Fin.val heq
      have h1v : (1 : Fin (n + 3)).val = 1 := by
        change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
      simp only [h1v, Fin.val_last] at hv
      omega
    rcases h with (h | h) | (h | h) | (h | h) | (h | h)
    · exact h.2.1 h.1
    · exact h.2.1 h.1
    · omega
    · omega
    · exact h1last (h.1.symm.trans h.2)
    · exact h1last (h.1.symm.trans h.2)
    · have := hC _ h; omega
    · have := hC _ h; omega⟩

lemma buildGraph_chords_recover {n : ℕ} (hn : 2 ≤ n) (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 2 ∧ p ≠ (1, n + 2))
    (O : Finset (Fin (n + 3))) (a b : Fin (n + 3))
    (ha : 1 ≤ a.val) (hab : a.val + 2 ≤ b.val) (hnotlast : ¬ (a.val = 1 ∧ b.val = n + 2)) :
    (buildGraph hn C hC O).Adj a b ↔ (a.val, b.val) ∈ C := by
  have h1v : (1 : Fin (n + 3)).val = 1 := by
    change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    rcases h with (h | h) | (h | h) | (h | h) | (h | h)
    · have ha0 : a.val = 0 := by rw [h.1, Fin.val_zero]
      omega
    · have hb0 : b.val = 0 := by rw [h.1, Fin.val_zero]
      omega
    · omega
    · omega
    · exfalso
      apply hnotlast
      exact ⟨by rw [h.1, h1v], by rw [h.2, Fin.val_last]⟩
    · have ha' : a.val = n + 2 := by rw [h.2, Fin.val_last]
      have hb' : b.val = 1 := by rw [h.1, h1v]
      omega
    · exact h
    · have := hC _ h; omega
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inl h)))

lemma buildGraph_adj_zero {n : ℕ} (hn : 2 ≤ n) (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 2 ∧ p ≠ (1, n + 2))
    (O : Finset (Fin (n + 3))) (a : Fin (n + 3)) :
    (buildGraph hn C hC O).Adj 0 a ↔ a ≠ 0 ∧ a ∉ O := by
  constructor
  · intro h
    rcases h with (h | h) | (h | h) | (h | h) | (h | h)
    · exact h.2
    · exact absurd rfl h.2.1
    · simp at h
    · simp at h
    · have := congrArg Fin.val h.1; simp at this
    · have := congrArg Fin.val h.2; simp [Fin.val_last] at this
    · have := hC _ h; simp at this
    · have := hC _ h; simp only [Fin.val_zero] at this; omega
  · intro h
    exact Or.inl (Or.inl ⟨rfl, h.1, h.2⟩)

lemma buildGraph_deg_zero {n : ℕ} (hn : 2 ≤ n) (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 2 ∧ p ≠ (1, n + 2))
    (O : Finset (Fin (n + 3))) (h0O : (0 : Fin (n + 3)) ∉ O) :
    ((buildGraph hn C hC O).neighborSet 0).ncard = n + 2 - O.card := by
  classical
  let G := buildGraph hn C hC O
  rw [← G.coe_neighborFinset 0, Set.ncard_coe_finset]
  have heq : G.neighborFinset 0 = (Finset.univ \ insert 0 O) := by
    ext a
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, not_or]
    exact buildGraph_adj_zero hn C hC O a
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem h0O]
  omega

lemma buildGraph_edge_card {n : ℕ} (hn : 2 ≤ n) (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 2 ∧ p ≠ (1, n + 2))
    (O : Finset (Fin (n + 3))) (h0O : (0 : Fin (n + 3)) ∉ O) :
    (buildGraph hn C hC O).edgeSet.ncard = (n + 2 - O.card) + (n + 1) + 1 + C.card := by
  classical
  let G := buildGraph hn C hC O
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have h1v : (1 : Fin (n + 3)).val = 1 := by
    change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
  let E_spoke : Finset (Sym2 (Fin (n + 3))) :=
    (Finset.univ \ insert (0 : Fin (n + 3)) O).image (fun a => s(0, a))
  let E_rim1 : Finset (Sym2 (Fin (n + 3))) :=
    (Finset.Icc 1 (n + 1)).attach.image (fun k =>
      s(⟨k.val, by have := Finset.mem_Icc.mp k.property; omega⟩,
        ⟨k.val + 1, by have := Finset.mem_Icc.mp k.property; omega⟩))
  let E_rim2 : Finset (Sym2 (Fin (n + 3))) := {s(1, Fin.last (n + 2))}
  let E_chord : Finset (Sym2 (Fin (n + 3))) :=
    C.attach.image (fun p =>
      s(⟨p.val.1, by have := hC p.val p.property; omega⟩,
        ⟨p.val.2, by have := hC p.val p.property; omega⟩))
  have hE_eq : G.edgeFinset = E_spoke ∪ E_rim1 ∪ E_rim2 ∪ E_chord := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union]
      constructor
      · intro hadj
        rcases hadj with (h | h) | (h | h) | (h | h) | (h | h)
        · left; left; left
          simp only [E_spoke, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, not_or]
          exact ⟨b, ⟨h.2.1, h.2.2⟩, by rw [h.1]⟩
        · left; left; left
          simp only [E_spoke, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, not_or]
          exact ⟨a, ⟨h.2.1, h.2.2⟩, by rw [h.1, Sym2.eq_swap]⟩
        · left; left; right
          simp only [E_rim1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_Icc]
          refine ⟨a.val, ⟨by omega, by omega⟩, ?_⟩
          have hae : (⟨a.val, by omega⟩ : Fin (n + 3)) = a := Fin.ext rfl
          have hbe : (⟨a.val + 1, by omega⟩ : Fin (n + 3)) = b := Fin.ext h.2.symm
          rw [hae, hbe]
        · left; left; right
          simp only [E_rim1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_Icc]
          refine ⟨b.val, ⟨by omega, by omega⟩, ?_⟩
          have hbe : (⟨b.val, by omega⟩ : Fin (n + 3)) = b := Fin.ext rfl
          have hae : (⟨b.val + 1, by omega⟩ : Fin (n + 3)) = a := Fin.ext h.2.symm
          rw [hbe, hae, Sym2.eq_swap]
        · left; right
          simp only [E_rim2, Finset.mem_singleton]
          rw [h.1, h.2]
        · left; right
          simp only [E_rim2, Finset.mem_singleton]
          rw [h.1, h.2, Sym2.eq_swap]
        · right
          simp only [E_chord, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨(a.val, b.val), h, by simp⟩
        · right
          simp only [E_chord, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨(b.val, a.val), h, by simp [Sym2.eq_swap]⟩
      · rintro (((h | h) | h) | h)
        · simp only [E_spoke, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, not_or] at h
          rcases h with ⟨x, ⟨hx0, hxO⟩, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl ⟨rfl, hx0, hxO⟩)
          · exact Or.inl (Or.inr ⟨rfl, hx0, hxO⟩)
        · simp only [E_rim1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_Icc] at h
          rcases h with ⟨k, ⟨hk1, hk2⟩, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl (Or.inl ⟨by dsimp only; omega, by simp⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨by dsimp only; omega, by simp⟩))
        · simp only [E_rim2, Finset.mem_singleton] at h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
        · simp only [E_chord, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h
          rcases h with ⟨⟨u, v⟩, hp, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hp)))

  have hmem_zero : ∀ e ∈ E_spoke, (0 : Fin (n + 3)) ∈ e := by
    intro e he
    simp only [E_spoke, Finset.mem_image] at he
    rcases he with ⟨x, _, rfl⟩
    simp
  have hnot_zero_rim1 : ∀ e ∈ E_rim1, (0 : Fin (n + 3)) ∉ e := by
    intro e he
    simp only [E_rim1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_Icc] at he
    rcases he with ⟨k, ⟨hk1, _⟩, rfl⟩
    simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_zero]; omega
  have hnot_zero_rim2 : ∀ e ∈ E_rim2, (0 : Fin (n + 3)) ∉ e := by
    intro e he
    simp only [E_rim2, Finset.mem_singleton] at he
    subst he
    simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_zero, h1v, Fin.val_last]; omega
  have hnot_zero_chord : ∀ e ∈ E_chord, (0 : Fin (n + 3)) ∉ e := by
    intro e he
    simp only [E_chord, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨⟨u, v⟩, hp, rfl⟩
    have := hC _ hp
    simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_zero]; omega

  have hd1 : Disjoint E_spoke E_rim1 := Finset.disjoint_left.mpr fun e h1 h2 =>
    hnot_zero_rim1 e h2 (hmem_zero e h1)
  have hd2 : Disjoint (E_spoke ∪ E_rim1) E_rim2 := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_left.mpr fun e h1 h2 => hnot_zero_rim2 e h2 (hmem_zero e h1), ?_⟩
    rw [Finset.disjoint_right]
    intro e he2 he1
    simp only [E_rim2, Finset.mem_singleton] at he2
    subst he2
    simp only [E_rim1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_Icc] at he1
    rcases he1 with ⟨k, ⟨hk1, hk2⟩, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2
      simp only [h1v, Fin.val_last] at *; omega
    · have := congrArg Fin.val h1; have := congrArg Fin.val h2
      simp only [h1v, Fin.val_last] at *; omega
  have hd3 : Disjoint (E_spoke ∪ E_rim1 ∪ E_rim2) E_chord := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨Finset.disjoint_left.mpr fun e h1 h2 => hnot_zero_chord e h2 (hmem_zero e h1), ?_⟩, ?_⟩
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [E_rim1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_Icc] at h1
      simp only [E_chord, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h2
      rcases h1 with ⟨k, _, rfl⟩
      rcases h2 with ⟨⟨u, v⟩, hp, heq⟩
      have := hC _ hp
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; dsimp only at *; omega
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; dsimp only at *; omega
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [E_rim2, Finset.mem_singleton] at h1
      subst h1
      simp only [E_chord, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at h2
      rcases h2 with ⟨⟨u, v⟩, hp, heq⟩
      have hb := hC _ hp
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hbv⟩ | ⟨ha, hbv⟩
      · have h1' := congrArg Fin.val ha; have h2' := congrArg Fin.val hbv
        simp only [h1v, Fin.val_last] at h1' h2'
        exact hb.2.2.2 (Prod.ext h1' h2')
      · have h1' := congrArg Fin.val ha; have h2' := congrArg Fin.val hbv
        simp only [h1v, Fin.val_last] at h1' h2'
        omega

  rw [hE_eq, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]
  have hc_spoke : E_spoke.card = n + 2 - O.card := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem h0O]
      omega
    · intro a _ b _ hab
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨_, rfl⟩ | ⟨h0, h1⟩
      · rfl
      · exact h1.trans h0
  have hc_rim1 : E_rim1.card = n + 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_attach, Nat.card_Icc]; omega
    · intro k1 _ k2 _ heq
      rw [Sym2.eq_iff] at heq
      apply Subtype.ext
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Fin.val h1
      · have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp only at *; omega
  have hc_rim2 : E_rim2.card = 1 := Finset.card_singleton _
  have hc_chord : E_chord.card = C.card := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_attach
    · intro p1 _ p2 _ heq
      have h1 := hC p1.val p1.property
      have h2 := hC p2.val p2.property
      rw [Sym2.eq_iff] at heq
      apply Subtype.ext
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; dsimp only at *; omega
  rw [hc_spoke, hc_rim1, hc_rim2, hc_chord]

lemma buildGraph_deg_rim_le {n : ℕ} (hn : 2 ≤ n) (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 2 ∧ p ≠ (1, n + 2))
    (O : Finset (Fin (n + 3))) (a : Fin (n + 3)) (ha : a ≠ 0) :
    ((buildGraph hn C hC O).neighborSet a).ncard ≤ 3 + C.card := by
  classical
  let G := buildGraph hn C hC O
  rw [← G.coe_neighborFinset a, Set.ncard_coe_finset]
  have ha1 : 1 ≤ a.val := Nat.pos_of_ne_zero (fun h => ha (Fin.ext h))
  have h1v : (1 : Fin (n + 3)).val = 1 := by
    change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
  let N_rim : Finset (Fin (n + 3)) :=
    if h1 : a.val = 1 then
      {0, ⟨2, by omega⟩, Fin.last (n + 2)}
    else if h2 : a.val = n + 2 then
      {0, ⟨n + 1, by omega⟩, 1}
    else
      {0, ⟨a.val - 1, by omega⟩, ⟨a.val + 1, by omega⟩}
  let N_chord : Finset (Fin (n + 3)) :=
    Finset.univ.filter (fun b : Fin (n + 3) => (a.val, b.val) ∈ C ∨ (b.val, a.val) ∈ C)
  have hsub : G.neighborFinset a ⊆ N_rim ∪ N_chord := by
    intro b hb
    rw [SimpleGraph.mem_neighborFinset] at hb
    rw [Finset.mem_union]
    rcases hb with (h | h) | (h | h) | (h | h) | h
    · exact absurd h.1 ha
    · left
      rcases h with ⟨rfl, _, _⟩
      by_cases h1 : a.val = 1
      · simp only [N_rim]; rw [dif_pos h1]; simp
      · by_cases h2 : a.val = n + 2
        · simp only [N_rim]; rw [dif_neg h1, dif_pos h2]; simp
        · simp only [N_rim]; rw [dif_neg h1, dif_neg h2]; simp
    · left
      by_cases h1 : a.val = 1
      · simp only [N_rim]; rw [dif_pos h1]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        right; left; apply Fin.ext; dsimp only; omega
      · by_cases h2 : a.val = n + 2
        · omega
        · simp only [N_rim]; rw [dif_neg h1, dif_neg h2]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; right; apply Fin.ext; dsimp only; omega
    · left
      by_cases h1 : a.val = 1
      · omega
      · by_cases h2 : a.val = n + 2
        · simp only [N_rim]; rw [dif_neg h1, dif_pos h2]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; left; apply Fin.ext; dsimp only; omega
        · simp only [N_rim]; rw [dif_neg h1, dif_neg h2]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          right; left; apply Fin.ext; dsimp only; omega
    · left
      have ha1' : a.val = 1 := by rw [h.1, h1v]
      simp only [N_rim]; rw [dif_pos ha1']
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right; exact h.2
    · left
      have ha2' : a.val = n + 2 := by rw [h.2, Fin.val_last]
      have ha1' : a.val ≠ 1 := by omega
      simp only [N_rim]; rw [dif_neg ha1', dif_pos ha2']
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right; exact h.1
    · right
      simp only [N_chord, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
  have hrim_card : N_rim.card ≤ 3 := by
    by_cases h1 : a.val = 1
    · simp only [N_rim]; rw [dif_pos h1]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    · by_cases h2 : a.val = n + 2
      · simp only [N_rim]; rw [dif_neg h1, dif_pos h2]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      · simp only [N_rim]; rw [dif_neg h1, dif_neg h2]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
  have hchord_card : N_chord.card ≤ C.card := by
    let phi : Fin (n + 3) → ℕ × ℕ :=
      fun b => if a.val < b.val then (a.val, b.val) else (b.val, a.val)
    have hphi_maps : ∀ b ∈ N_chord, phi b ∈ C := by
      intro b hb
      simp only [N_chord, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with h | h
      · have hlt : a.val < b.val := by have := hC _ h; omega
        change (if a.val < b.val then (a.val, b.val) else (b.val, a.val)) ∈ C
        rw [if_pos hlt]; exact h
      · have hlt : ¬ a.val < b.val := by have := hC _ h; omega
        change (if a.val < b.val then (a.val, b.val) else (b.val, a.val)) ∈ C
        rw [if_neg hlt]; exact h
    have hphi_inj : Set.InjOn phi (N_chord : Set (Fin (n + 3))) := by
      intro b1 hb1 b2 hb2 heq
      simp only [Finset.mem_coe, N_chord, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
      have hne1 : b1.val ≠ a.val := by
        rcases hb1 with h | h <;> (have := hC _ h; omega)
      have hne2 : b2.val ≠ a.val := by
        rcases hb2 with h | h <;> (have := hC _ h; omega)
      simp only [phi] at heq
      split_ifs at heq with h1 h2
      · exact Fin.ext (congrArg Prod.snd heq)
      · have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; omega
      · have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; omega
      · exact Fin.ext (congrArg Prod.fst heq)
    exact Finset.card_le_card_of_injOn phi hphi_maps hphi_inj
  calc (G.neighborFinset a).card
      ≤ (N_rim ∪ N_chord).card := Finset.card_le_card hsub
    _ ≤ N_rim.card + N_chord.card := Finset.card_union_le _ _
    _ ≤ 3 + C.card := Nat.add_le_add hrim_card hchord_card

lemma buildGraph_noncrossing {n : ℕ} (hn : 2 ≤ n) (C : Finset (ℕ × ℕ))
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 2 ∧ p ≠ (1, n + 2))
    (hnc : ∀ u1 v1 u2 v2, (u1, v1) ∈ C → (u2, v2) ∈ C → ¬ (u1 < u2 ∧ u2 < v1 ∧ v1 < v2))
    (O : Finset (Fin (n + 3))) :
    ∀ a b c d : Fin (n + 3), 0 < a.val → a < b → b < c → c < d →
      (buildGraph hn C hC O).Adj a c → ¬ (buildGraph hn C hC O).Adj b d := by
  intro a b c d ha hab hbc hcd hac hbd
  have hac_c : (a.val, c.val) ∈ C :=
    (buildGraph_chords_recover hn C hC O a c (by omega) (by omega) (by omega)).mp hac
  have hbd_c : (b.val, d.val) ∈ C :=
    (buildGraph_chords_recover hn C hC O b d (by omega) (by omega) (by omega)).mp hbd
  exact hnc a.val c.val b.val d.val hac_c hbd_c ⟨hab, hbc, hcd⟩

lemma validPTree_chords_prop {n r : ℕ} (T : ValidPTree n r) :
    ∀ p ∈ chords 1 T.val, 1 ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 ≤ n + 2 ∧ p ≠ (1, n + 2) := by
  intro p hp
  have hb := chords_bounds T.property.1 1 p.1 p.2 hp
  rw [T.property.2.2.2] at hb
  refine ⟨hb.1, hb.2.1, by omega, ?_⟩
  intro heq
  exact hb.2.2.2 (by rw [heq]; ext <;> (simp; try omega))

lemma buildGraph_satisfies_H2 {n m r : ℕ} (hm : 1 ≤ m) (hn2 : 2 ≤ n)
    (hr_low : m + 1 ≤ r) (hr_high : r ≤ n) (t : Bool) (htr : t = false ∨ 2 * r < n + m)
    (T : ValidPTree n r) (S0 K : Finset (Fin (n + 3)))
    (hS0_sub : S0 ⊆ chordVertsFin n (chords 1 T.val)) (hS0_card : S0.card = r)
    (hK_sub : K ⊆ S0) (hK_card : K.card = m) :
    let G := buildGraph hn2 (chords 1 T.val) (validPTree_chords_prop T) (S0 \ K)
    G.edgeSet.ncard = 2 * n + 3 + m ∧
    (∀ a b, 0 < a.val → b.val = a.val + 1 → G.Adj a b) ∧
    G.Adj 1 (Fin.last (n + 2)) ∧
    (∀ a b c d, 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d) ∧
    (G.neighborSet 0).ncard ≥ 3 ∧
    (∃ a, a ≠ 0 ∧ ¬ G.Adj 0 a) ∧
    (∀ a : Fin (n + 3), a ≠ 0 → ¬ G.Adj 0 a →
      ∃ b : Fin (n + 3), b ≠ 0 ∧ G.Adj a b ∧
        (a.val + 1 < b.val ∨ b.val + 1 < a.val) ∧
        ¬ ((a = 1 ∧ b = Fin.last (n + 2)) ∨ (b = 1 ∧ a = Fin.last (n + 2)))) ∧
    (t = true → ∀ a, a ≠ 0 → (G.neighborSet a).ncard < (G.neighborSet 0).ncard) := by
  dsimp only
  set O := S0 \ K
  have hO_card : O.card = r - m := by
    rw [Finset.card_sdiff_of_subset hK_sub, hS0_card, hK_card]
  have h0O : (0 : Fin (n + 3)) ∉ O := fun h =>
    zero_not_mem_chordVertsFin T (hS0_sub (Finset.mem_sdiff.mp h).1)
  have hC_card : (chords 1 T.val).card = r - 1 := by
    rw [chords_card T.property.1 T.property.2.1 1, T.property.2.2.1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [buildGraph_edge_card hn2 _ (validPTree_chords_prop T) O h0O, hO_card, hC_card]
    omega
  · intro a b ha hab
    exact Or.inr (Or.inl (Or.inl ⟨ha, hab⟩))
  · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
  · exact buildGraph_noncrossing hn2 _ (validPTree_chords_prop T)
      (fun u1 v1 u2 v2 h1 h2 => chords_noncrossing T.property.1 1 u1 v1 u2 v2 h1 h2) O
  · rw [buildGraph_deg_zero hn2 _ (validPTree_chords_prop T) O h0O, hO_card]
    omega
  · have hO_ne : O.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haO⟩ := hO_ne
    refine ⟨a, ?_, ?_⟩
    · intro ha0; exact h0O (ha0 ▸ haO)
    · rw [buildGraph_adj_zero hn2 _ (validPTree_chords_prop T) O a]
      exact fun h => h.2 haO
  · intro a ha0 hna
    have haO : a ∈ O := by
      by_contra hnot
      exact hna ((buildGraph_adj_zero hn2 _ (validPTree_chords_prop T) O a).mpr ⟨ha0, hnot⟩)
    have haV : a ∈ chordVertsFin n (chords 1 T.val) :=
      hS0_sub (Finset.mem_sdiff.mp haO).1
    simp only [chordVertsFin, Finset.mem_filter, Finset.mem_univ, true_and,
      chordVerts, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at haV
    rcases haV with ⟨p, hch, hu | hv⟩
    · have hb := validPTree_chords_prop T p hch
      let b : Fin (n + 3) := ⟨p.2, by omega⟩
      have h1v : (1 : Fin (n + 3)).val = 1 := by
        change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨b, ?_, ?_, ?_, ?_⟩
      · intro hb0; have := congrArg Fin.val hb0; simp [b] at this; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [b, hu] using hch))))
      · left; simp only [b]; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have ha1 := congrArg Fin.val h1; have hb2 := congrArg Fin.val h2
          simp only [h1v, Fin.val_last, b] at ha1 hb2
          exact hb.2.2.2 (Prod.ext (by omega) hb2)
        · have hb1 := congrArg Fin.val h1; have ha2 := congrArg Fin.val h2
          simp only [h1v, Fin.val_last, b] at hb1 ha2
          omega
    · have hb := validPTree_chords_prop T p hch
      let b : Fin (n + 3) := ⟨p.1, by omega⟩
      have h1v : (1 : Fin (n + 3)).val = 1 := by
        change 1 % (n + 3) = 1; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨b, ?_, ?_, ?_, ?_⟩
      · intro hb0; have := congrArg Fin.val hb0; simp [b] at this; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa [b, hv] using hch))))
      · right; simp only [b]; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have ha1 := congrArg Fin.val h1; have hb2 := congrArg Fin.val h2
          simp only [h1v, Fin.val_last, b] at ha1 hb2
          omega
        · have hb1 := congrArg Fin.val h1; have ha2 := congrArg Fin.val h2
          simp only [h1v, Fin.val_last, b] at hb1 ha2
          exact hb.2.2.2 (Prod.ext hb1 (by omega))
  · intro ht a ha0
    have h2r : 2 * r < n + m := by
      rcases htr with hf | hlt
      · rw [ht] at hf; cases hf
      · exact hlt
    have hdeg0 := buildGraph_deg_zero hn2 _ (validPTree_chords_prop T) O h0O
    have hdega := buildGraph_deg_rim_le hn2 _ (validPTree_chords_prop T) O a ha0
    rw [hdeg0, hO_card]
    rw [hC_card] at hdega
    omega

end Mo458525H2

theorem OMA.solution : OMA.R_mo_458525_R2_H1_R1.H2 := by
  classical
  intro n m hm hmn t
  let R : Finset ℕ :=
    (Finset.Icc (m + 1) n).filter (fun r => t = false ∨ 2 * r < n + m)
  by_cases hR : R.Nonempty
  · have hn2 : 2 ≤ n := by
      obtain ⟨r, hr⟩ := hR
      simp only [R, Finset.mem_filter, Finset.mem_Icc] at hr
      omega
    have h_per_r : ∀ r : { r // r ∈ R },
        ∃ (eT : Fin (Mo458525H2.Fval n r.val) ↪ Mo458525H2.ValidPTree n r.val)
          (S0 : Mo458525H2.ValidPTree n r.val → Finset (Fin (n + 3))),
          ∀ T, S0 T ⊆ Mo458525H2.chordVertsFin n (Mo458525H2.chords 1 T.val) ∧
            (S0 T).card = r.val := by
      intro r
      have hr_mem := r.property
      simp only [R, Finset.mem_filter, Finset.mem_Icc] at hr_mem
      have hr2 : 2 ≤ r.val := by omega
      have hrn : r.val ≤ n := hr_mem.1.2
      have hle := Mo458525H2.fval_le_card_validLuk n r.val hr2 hrn
      let _ : Fintype (Mo458525H2.ValidLuk n r.val) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hle
      obtain ⟨p, hp⟩ := Mo458525H2.validLuk_to_validPTree n r.val (by omega)
      let eL : Fin (Mo458525H2.Fval n r.val) ↪ Mo458525H2.ValidLuk n r.val :=
        (Fin.castLEEmb hle).trans (Fintype.equivFin (Mo458525H2.ValidLuk n r.val)).symm.toEmbedding
      let eT : Fin (Mo458525H2.Fval n r.val) ↪ Mo458525H2.ValidPTree n r.val :=
        eL.trans ⟨p, hp⟩
      have hS0 : ∀ T : Mo458525H2.ValidPTree n r.val,
          ∃ S ⊆ Mo458525H2.chordVertsFin n (Mo458525H2.chords 1 T.val), S.card = r.val := by
        intro T
        apply Finset.exists_subset_card_eq
        rw [Mo458525H2.chordVertsFin_card T]
        have := Mo458525H2.chordVerts_card_ge T.property.1 T.property.2.1
          (by rw [T.property.2.2.1]; exact hr2) 1
        rwa [T.property.2.2.1] at this
      choose S0 hS0_sub hS0_card using hS0
      exact ⟨eT, S0, fun T => ⟨hS0_sub T, hS0_card T⟩⟩
    choose eT S0 hS0 using h_per_r
    have hex_eK : ∀ (r : { r // r ∈ R }) (T : Mo458525H2.ValidPTree n r.val),
        ∃ _ : Fin (r.val.choose m) ≃
          { K : Finset (Fin (n + 3)) // K ∈ (S0 r T).powersetCard m }, True :=
      fun r T => ⟨(Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, Finset.card_powersetCard, (hS0 r T).2])).symm, trivial⟩
    choose eK _ using hex_eK
    let Idx := Σ r : { r // r ∈ R }, Fin (Mo458525H2.Fval n r.val) × Fin (r.val.choose m)
    have hcard_Idx : Fintype.card Idx =
        ∑ r ∈ R, Mo458525H2.Fval n r * r.choose m := by
      simp only [Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
      exact Finset.sum_coe_sort R (fun r => Mo458525H2.Fval n r * r.choose m)
    have hex_eIdx : Nonempty (Fin (∑ r ∈ R, Mo458525H2.Fval n r * r.choose m) ≃ Idx) :=
      ⟨(Fintype.equivFinOfCardEq hcard_Idx).symm⟩
    obtain ⟨eIdx⟩ := hex_eIdx
    let mkG : Idx → SimpleGraph (Fin (n + 3)) := fun x =>
      let T := eT x.1 x.2.1
      Mo458525H2.buildGraph hn2 (Mo458525H2.chords 1 T.val)
        (Mo458525H2.validPTree_chords_prop T) (S0 x.1 T \ (eK x.1 T x.2.2).val)
    have hmkG_inj : Function.Injective mkG := by
      intro x1 x2 heq
      rcases x1 with ⟨r1, i1, k1⟩
      rcases x2 with ⟨r2, i2, k2⟩
      have hC_eq : Mo458525H2.chords 1 (eT r1 i1).val = Mo458525H2.chords 1 (eT r2 i2).val := by
        ext ⟨u, v⟩
        constructor
        · intro hm_c
          have hb := Mo458525H2.validPTree_chords_prop (eT r1 i1) (u, v) hm_c
          let a : Fin (n + 3) := ⟨u, by omega⟩
          let b : Fin (n + 3) := ⟨v, by omega⟩
          have hnotlast : ¬ (a.val = 1 ∧ b.val = n + 2) := by
            rintro ⟨h1, h2⟩; exact hb.2.2.2 (Prod.ext h1 h2)
          have hadj1 : (mkG ⟨r1, i1, k1⟩).Adj a b :=
            (Mo458525H2.buildGraph_chords_recover hn2 _
              (Mo458525H2.validPTree_chords_prop (eT r1 i1)) _ a b hb.1 hb.2.1 hnotlast).mpr hm_c
          rw [heq] at hadj1
          exact (Mo458525H2.buildGraph_chords_recover hn2 _
            (Mo458525H2.validPTree_chords_prop (eT r2 i2)) _ a b hb.1 hb.2.1 hnotlast).mp hadj1
        · intro hm_c
          have hb := Mo458525H2.validPTree_chords_prop (eT r2 i2) (u, v) hm_c
          let a : Fin (n + 3) := ⟨u, by omega⟩
          let b : Fin (n + 3) := ⟨v, by omega⟩
          have hnotlast : ¬ (a.val = 1 ∧ b.val = n + 2) := by
            rintro ⟨h1, h2⟩; exact hb.2.2.2 (Prod.ext h1 h2)
          have hadj2 : (mkG ⟨r2, i2, k2⟩).Adj a b :=
            (Mo458525H2.buildGraph_chords_recover hn2 _
              (Mo458525H2.validPTree_chords_prop (eT r2 i2)) _ a b hb.1 hb.2.1 hnotlast).mpr hm_c
          rw [← heq] at hadj2
          exact (Mo458525H2.buildGraph_chords_recover hn2 _
            (Mo458525H2.validPTree_chords_prop (eT r1 i1)) _ a b hb.1 hb.2.1 hnotlast).mp hadj2
      have hcard1 : (Mo458525H2.chords 1 (eT r1 i1).val).card = r1.val - 1 := by
        rw [Mo458525H2.chords_card (eT r1 i1).property.1 (eT r1 i1).property.2.1 1,
          (eT r1 i1).property.2.2.1]
      have hcard2 : (Mo458525H2.chords 1 (eT r2 i2).val).card = r2.val - 1 := by
        rw [Mo458525H2.chords_card (eT r2 i2).property.1 (eT r2 i2).property.2.1 1,
          (eT r2 i2).property.2.2.1]
      have hr1_ge : 2 ≤ r1.val := by
        have := r1.property; simp only [R, Finset.mem_filter, Finset.mem_Icc] at this; omega
      have hr2_ge : 2 ≤ r2.val := by
        have := r2.property; simp only [R, Finset.mem_filter, Finset.mem_Icc] at this; omega
      have hr_eq : r1 = r2 := by
        apply Subtype.ext
        have : (Mo458525H2.chords 1 (eT r1 i1).val).card =
            (Mo458525H2.chords 1 (eT r2 i2).val).card := congrArg Finset.card hC_eq
        omega
      subst hr_eq
      have hT_eq : eT r1 i1 = eT r1 i2 := by
        apply Subtype.ext
        exact Mo458525H2.chords_inj (eT r1 i1).property.1 (eT r1 i2).property.1
          (eT r1 i1).property.2.1 (eT r1 i2).property.2.1 1 hC_eq
          ((eT r1 i1).property.2.2.2.trans (eT r1 i2).property.2.2.2.symm)
      have hi_eq : i1 = i2 := (eT r1).injective hT_eq
      subst hi_eq
      set T := eT r1 i1
      have hO_eq : S0 r1 T \ (eK r1 T k1).val = S0 r1 T \ (eK r1 T k2).val := by
        ext a
        by_cases ha0 : a = 0
        · subst ha0
          have h0not : (0 : Fin (n + 3)) ∉ S0 r1 T :=
            fun h => Mo458525H2.zero_not_mem_chordVertsFin T ((hS0 r1 T).1 h)
          simp [h0not]
        · have h1 := Mo458525H2.buildGraph_adj_zero hn2 _ (Mo458525H2.validPTree_chords_prop T)
            (S0 r1 T \ (eK r1 T k1).val) a
          have h2 := Mo458525H2.buildGraph_adj_zero hn2 _ (Mo458525H2.validPTree_chords_prop T)
            (S0 r1 T \ (eK r1 T k2).val) a
          have hadj : (mkG ⟨r1, i1, k1⟩).Adj 0 a ↔ (mkG ⟨r1, i1, k2⟩).Adj 0 a := by rw [heq]
          change _ ↔ _ at hadj
          rw [h1, h2] at hadj
          tauto
      have hK1_sub : (eK r1 T k1).val ⊆ S0 r1 T :=
        (Finset.mem_powersetCard.mp (eK r1 T k1).property).1
      have hK2_sub : (eK r1 T k2).val ⊆ S0 r1 T :=
        (Finset.mem_powersetCard.mp (eK r1 T k2).property).1
      have hK_eq : (eK r1 T k1).val = (eK r1 T k2).val := by
        ext a
        by_cases haS : a ∈ S0 r1 T
        · have : a ∈ S0 r1 T \ (eK r1 T k1).val ↔ a ∈ S0 r1 T \ (eK r1 T k2).val := by rw [hO_eq]
          simp only [Finset.mem_sdiff, haS, true_and] at this
          tauto
        · exact ⟨fun h => absurd (hK1_sub h) haS, fun h => absurd (hK2_sub h) haS⟩
      have hk_eq : k1 = k2 := (eK r1 T).injective (Subtype.ext hK_eq)
      subst hk_eq
      rfl
    let f : Fin (∑ r ∈ R, Mo458525H2.Fval n r * r.choose m) ↪ SimpleGraph (Fin (n + 3)) :=
      eIdx.toEmbedding.trans ⟨mkG, hmkG_inj⟩
    refine ⟨f, ?_⟩
    intro idx
    have hgood : ∀ x : Idx,
        let G := mkG x
        G.edgeSet.ncard = 2 * n + 3 + m ∧
        (∀ a b, 0 < a.val → b.val = a.val + 1 → G.Adj a b) ∧
        G.Adj 1 (Fin.last (n + 2)) ∧
        (∀ a b c d, 0 < a.val → a < b → b < c → c < d → G.Adj a c → ¬ G.Adj b d) ∧
        (G.neighborSet 0).ncard ≥ 3 ∧
        (∃ a, a ≠ 0 ∧ ¬ G.Adj 0 a) ∧
        (∀ a : Fin (n + 3), a ≠ 0 → ¬ G.Adj 0 a →
          ∃ b : Fin (n + 3), b ≠ 0 ∧ G.Adj a b ∧
            (a.val + 1 < b.val ∨ b.val + 1 < a.val) ∧
            ¬ ((a = 1 ∧ b = Fin.last (n + 2)) ∨ (b = 1 ∧ a = Fin.last (n + 2)))) ∧
        (t = true → ∀ a, a ≠ 0 → (G.neighborSet a).ncard < (G.neighborSet 0).ncard) := by
      rintro ⟨r, iT, iK⟩
      have hr_mem := r.property
      simp only [R, Finset.mem_filter, Finset.mem_Icc] at hr_mem
      have hK_mem := Finset.mem_powersetCard.mp (eK r (eT r iT) iK).property
      exact Mo458525H2.buildGraph_satisfies_H2 hm hn2 hr_mem.1.1 hr_mem.1.2 t hr_mem.2
        (eT r iT) (S0 r (eT r iT)) (eK r (eT r iT) iK).val
        (hS0 r (eT r iT)).1 (hS0 r (eT r iT)).2 hK_mem.1 hK_mem.2
    exact hgood (eIdx idx)
  · have hR_empty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    have hsum0 : (∑ r ∈ R, Mo458525H2.Fval n r * r.choose m) = 0 := by simp [hR_empty]
    refine ⟨⟨fun i => Fin.elim0 (Fin.cast hsum0 i), fun i => Fin.elim0 (Fin.cast hsum0 i)⟩, ?_⟩
    intro i
    exact Fin.elim0 (Fin.cast hsum0 i)
