import MidfallSecurity.Opening.Code.Base
import Midfall.Proofs.Lists

/-!
# Opening.Code.BuildQ: code lemma 2, what `buildQ` returns

* What this file is: chapter E §5, code lemma 2. From a run of `MultiPrepare.buildQ`
  (`Reference/Exec/Kzg/MultiOpen.lean:145`) that succeeds, at a general prime: the output has one
  entry per point set, in the order `setOrder`; entry `i` of the batched commitments is a
  well-formed MSM whose value is `Π_j (c1_j · value of the j-th commitment of the set)`, and
  entry `i` of the batched evaluations is `Σ_j c1_j · (evaluations of the j-th commitment)`,
  `c1_j = weight F fc x1 j`. The main package's `Stages/OpeningRef/Batch.lean` and `BuildQ.lean`
  prove the completeness direction at the fixed prime `r`; the lemmas of the namespace
  `BuildQAux` below are their soundness-direction counterparts at `p` (from `= .ok …` to the
  shape of the output), with `LabelsCover` in place of the main package's `refValue`.
* Main definitions (all in `BuildQAux`): `termLabels`, `msmOf` (the MSM `buildQ` makes from one
  commitment), `step` (the loop body of `buildQ`, named).
* Main statements: `buildQ_sound` (code lemma 2). Helpers: `msmOf_sound` (the MSM of one
  commitment is well formed and has the commitment's value), `fold_sound` (after the loop, the
  slot of each set holds its commitments and evaluations in order), `evalsInnerProduct_sound`
  (`evals_inner_product` is a weighted sum, point by point), `perm_spec` (the reordering by
  `setOrder`), `weights_list` (the powers of `x1` are `weight`).
* Proof strategy: unfold `buildQ` and take the run apart at its three binds (the loop, the size
  test, the `mapM` of `evalsInnerProduct`); induction on the commitments for the loop; induction
  on the vectors for `evalsInnerProduct.go`; `msmInnerProduct_eval` (Base) for the MSMs; the sort
  is a permutation of `range ps.size` (`Proofs.sortById_perm`), so the reordering reads entry
  `(setOrder ps)[i]`.
* Assumptions: none beyond the hypotheses of `buildQ_sound`.
* Where it sits: imports `Opening/Code/Base` and the main package's `Proofs/Lists` (`bind_ok`,
  `sortById_perm`, `le_foldl_max`); used by `Opening/Guard`.
* Status (2026-12-27, wave 2): proved, no `sorry`.
* What it does not do: say which sets and commitments the grouping made (code lemma 1).
* References: chapter E §5; Rust `proofs/src/poly/kzg/mod.rs:373-424`,
  `proofs/src/utils/arithmetic.rs:275-317`.
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

namespace BuildQAux

/-! ## Arrays and lists -/

/-- Writing a position does not change the size. Used by `fold_sound`. -/
theorem size_arraySetD {A : Type} (a : Array A) (i : ℕ) (v : A) :
    (arraySetD a i v).size = a.size := by
  unfold arraySetD
  split <;> simp

/-- Reading a slot after writing an in-range slot. Used by `fold_sound`. -/
theorem getD_arraySetD {A : Type} (a : Array (Array A)) (i j : ℕ) (v : Array A)
    (h : i < a.size) : (arraySetD a i v).getD j #[] = if i = j then v else a.getD j #[] := by
  unfold arraySetD
  rw [dite_eq_left h]
  by_cases hij : i = j
  · subst hij; simp [h]
  · simp [Array.getD_eq_getD_getElem?, hij]

/-- Every slot of the initial state of the loop is empty. Used by `buildQ_sound`. -/
theorem getD_replicate {A : Type} (n i : ℕ) :
    (arrayReplicate n (#[] : Array A)).getD i #[] = #[] := by
  rw [Array.getD_eq_getD_getElem?]
  unfold arrayReplicate
  rw [List.getElem?_toArray, List.getElem?_replicate]
  split <;> rfl

/-- **A list zipped with enough values of positions** is the list with its positions: entry `j`
    meets `w j`. Used by `buildQ_sound` for both sums. -/
theorem zip_range_map {A A' B C : Type} (l : List A) (f : A → A') (w : ℕ → B) {n : ℕ}
    (hn : l.length ≤ n) (g : A' → B → C) :
    ((l.map f).zip ((List.range n).map w)).map (fun e => g e.1 e.2) =
      l.mapIdx fun j a => g (f a) (w j) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp

/-- **A `mapM` that succeeds** succeeded on each entry, with the entries of its result. Used by
    `buildQ_sound` for the `evalsInnerProduct` of each set. -/
theorem mapM_sound {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {E : List β}, l.mapM f = .ok E → List.Forall₂ (fun a b => f a = .ok b) l E
  | [], E, h => by
    rw [List.mapM_nil] at h
    cases h
    exact .nil
  | a :: l, E, h => by
    -- Induction on `l`: the head's step, then the tail's `mapM`, then the `pure` of the cons.
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Proofs.bind_ok h
    obtain ⟨E', hE', h⟩ := Proofs.bind_ok h
    cases h
    exact .cons hb (mapM_sound hE')

/-- Reading the positions of an in-range list of indices drops none. Used by `perm_spec`. -/
theorem filterMap_eq_map {A : Type} (xs : Array A) (d : A) :
    ∀ l : List ℕ, (∀ i ∈ l, i < xs.size) →
      l.filterMap (fun i => xs[i]?) = l.map fun i => xs.getD i d
  | [], _ => rfl
  | a :: l, h => by
    have ha : a < xs.size := h a (by simp)
    have hfa : xs[a]? = some (xs.getD a d) := by simp [ha, Array.getD_eq_getD_getElem?]
    rw [List.filterMap_cons_some hfa, List.map_cons,
      filterMap_eq_map xs d l fun i hi => h i (by simp [hi])]

/-- An in-range entry of a mapped array is the map of the entry. Used by `buildQ_sound`. -/
theorem getD_map_of_lt {A B : Type} (xs : Array A) (f : A → B) (a : A) (b : B) {s : ℕ}
    (hs : s < xs.size) : (xs.map f).getD s b = f (xs.getD s a) := by
  simp [Array.getD_eq_getD_getElem?, hs]

/-- An in-range entry is a member. Used by `buildQ_sound` (the count of powers of `x1`). -/
theorem getD_mem_toList {A : Type} (xs : Array A) {s : ℕ} (hs : s < xs.size) (d : A) :
    xs.getD s d ∈ xs.toList := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some]
  exact Array.getElem_mem_toList hs

omit [Fact (Nat.Prime p)] in
/-- **The order of the sets is a permutation of their numbers** (`Proofs.sortById_perm`). -/
theorem setOrder_perm (ps : Array (Array (Fr p))) : (setOrder ps).Perm (List.range ps.size) :=
  Proofs.sortById_perm _ _

omit [Fact (Nat.Prime p)] in
/-- The order has one entry per set. Used by `perm_spec`. -/
theorem setOrder_length (ps : Array (Array (Fr p))) : (setOrder ps).length = ps.size := by
  rw [(setOrder_perm ps).length_eq, List.length_range]

omit [Fact (Nat.Prime p)] in
/-- The order lists set numbers only. Used by `perm_spec`. -/
theorem setOrder_lt (ps : Array (Array (Fr p))) {i : ℕ} (hi : i ∈ setOrder ps) : i < ps.size := by
  simpa using (setOrder_perm ps).mem_iff.mp hi

omit [Fact (Nat.Prime p)] in
/-- Position `i < ps.size` of the order holds a set number. Used by `buildQ_sound`. -/
theorem setOrder_getD_lt (ps : Array (Array (Fr p))) {i : ℕ} (hi : i < ps.size) :
    (setOrder ps).getD i 0 < ps.size := by
  refine setOrder_lt ps ?_
  rw [List.getD_eq_getElem _ _ (by rw [setOrder_length]; exact hi)]
  exact List.getElem_mem _

omit [Fact (Nat.Prime p)] in
/-- **The reordering of `buildQ`** (`perm`, `MultiOpen.lean:194-198`) of an array with one entry
    per set has one entry per set, and its entry `i` is entry `(setOrder ps)[i]` of the array.
    Used by `buildQ_sound` for the three outputs. -/
theorem perm_spec {A : Type} (ps : Array (Array (Fr p))) (xs : Array A) (hxs : xs.size = ps.size)
    (d : A) :
    ((setOrder ps).filterMap fun i => xs[i]?).toArray.size = ps.size ∧
    ∀ i < ps.size, ((setOrder ps).filterMap fun i => xs[i]?).toArray.getD i d =
      xs.getD ((setOrder ps).getD i 0) d := by
  -- Every index of the order is in range, so the `filterMap` is a `map`; read it entry by entry.
  rw [filterMap_eq_map xs d _ fun i hi => hxs ▸ setOrder_lt ps hi]
  refine ⟨by simp [setOrder_length], fun i hi => ?_⟩
  have hi' : i < (setOrder ps).length := by rw [setOrder_length]; exact hi
  simp [Array.getD_eq_getD_getElem?, hi']

/-! ## The powers of `x1` -/

/-- **The powers of `x1` that `buildQ` computes** (`MultiOpen.lean:186-187`), cut or not, are
    the weights `weight F fc x 0, …, weight F fc x (n-1)`. Used by `buildQ_sound`. -/
theorem weights_list (F : Features) (fc : FieldConsts (Fr p)) (x : Fr p) (n : ℕ) :
    (if F.truncatedChallenges then truncatedPowers fc.numBits x n else powers x n) =
      (List.range n).map (weight F fc x) := by
  -- `powers x n` is `(range n).map (x ^ ·)` (`powers_go_eq`); `truncatedPowers` maps `truncate`.
  have hpow : powers x n = (List.range n).map fun i => x ^ i := by
    rw [powers, powers_go_eq]
    simp
  unfold weight truncatedPowers
  cases F.truncatedChallenges <;> simp [hpow]

/-! ## The terms of one commitment -/

/-- The labels that `buildQ` gives the terms of a commitment (`MultiOpen.lean:164-166`): a
    `Linear` commitment's own labels, otherwise the query label once per term. -/
def termLabels (cd : CD (Fr p) G₁) (n : ℕ) : Array CommitmentLabel :=
  match cd.commitment with
  | .linear _ _ labels => labels
  | _ => arrayReplicate n cd.commitmentLabel

/-- The MSM that `buildQ` makes from the terms of a commitment (`MultiOpen.lean:167-168`): the
    terms zipped with `termLabels`, appended one by one. -/
def msmOf (cd : CD (Fr p) G₁) (terms : Array (Fr p × G₁)) : MSMKZG (Fr p) G₁ :=
  (List.zip terms.toList (termLabels cd terms.size).toList).foldl
    (init := MSMKZG.init) fun m (t, l) => MSMKZG.appendTerm m t.1 t.2 l

/-- Appending labelled terms one after the other extends the three vectors. Used by
    `foldl_wf_eval`. -/
theorem foldl_append (l : List ((Fr p × G₁) × CommitmentLabel)) : ∀ m : MSMKZG (Fr p) G₁,
    l.foldl (fun m (t, l) => MSMKZG.appendTerm m t.1 t.2 l) m =
      { scalars := m.scalars ++ (l.map (·.1.1)).toArray
        bases := m.bases ++ (l.map (·.1.2)).toArray
        labels := m.labels ++ (l.map (·.2)).toArray } := by
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    rw [List.foldl_cons, ih]
    simp [MSMKZG.appendTerm]

/-- **The MSM of a list of labelled terms** is well formed and its value is the product of the
    terms. Used by `msmOf_sound`. -/
theorem foldl_wf_eval (l : List ((Fr p × G₁) × CommitmentLabel)) :
    (l.foldl (fun m (t, l) => MSMKZG.appendTerm m t.1 t.2 l) MSMKZG.init).Wf ∧
    (l.foldl (fun m (t, l) => MSMKZG.appendTerm m t.1 t.2 l) MSMKZG.init).eval =
      (l.map fun q => gsmul q.1.1 q.1.2).prod := by
  -- The three vectors are maps of `l` (`foldl_append`), so of one length; `msm_eval_wf`.
  rw [foldl_append]
  refine ⟨⟨by simp [MSMKZG.init], by simp [MSMKZG.init]⟩, ?_⟩
  rw [msm_eval_wf ⟨by simp [MSMKZG.init], by simp [MSMKZG.init]⟩]
  simp [MSMKZG.init, List.zip_map']
  rfl

/-- **The MSM of one commitment** (soundness direction of the main package's `msmOf_ok`): when
    `asTerms` succeeds and the labels cover the points, the MSM `buildQ` makes is well formed and
    has the commitment's value `refVal`. Without `hlab` the zip with the labels drops the trailing
    terms of a `Linear` commitment (proposal C10). Used by `fold_sound`. -/
theorem msmOf_sound {cd : CD (Fr p) G₁} {terms : Array (Fr p × G₁)}
    (ht : cd.commitment.asTerms = .ok terms) (hlab : LabelsCover cd.commitment) :
    (msmOf cd terms).Wf ∧ (msmOf cd terms).eval = refVal cd.commitment := by
  -- 1. `foldl_wf_eval`: well formed, value the product over the zip of terms and labels.
  -- 2. One piece: one term `(1, com)`, value `com`.
  -- 3. Linear: `asTerms` checked `points.size = scalars.size`; with `hlab` the zip with the
  --    labels keeps every term, so the product is `msmSpecific_eq_prod`'s, entry by entry.
  obtain ⟨lab, com, si, pi, ev⟩ := cd
  -- Step 1.
  obtain ⟨h1, h2⟩ := foldl_wf_eval
    (List.zip terms.toList (termLabels ⟨lab, com, si, pi, ev⟩ terms.size).toList)
  refine ⟨h1, h2.trans ?_⟩
  cases com with
  | onePiece s c =>
    -- Step 2.
    have e : terms = #[(1, c)] := (Except.ok.inj ht).symm
    subst e
    show ([((1 : Fr p), c)].zip (arrayReplicate 1 lab).toList |>.map _).prod = c
    simp [arrayReplicate, gsmul_one]
  | linear pts scs lbs =>
    -- Step 3.
    simp only [CommitmentReference.asTerms] at ht
    split at ht
    · cases ht
    · rename_i hne
      have hsz : pts.size = scs.size := by simpa using hne
      have e := (Except.ok.inj ht).symm
      subst e
      have hl : pts.size ≤ lbs.size := hlab
      show ((List.zip _ lbs.toList).map _).prod = msmSpecific scs pts
      rw [msmSpecific_eq_prod]
      refine congrArg List.prod (List.ext_getElem (by simp; omega) fun i h1 h2 => ?_)
      simp

/-! ## The loop over the commitments -/

/-- **One step of the loop of `buildQ`** (`MultiOpen.lean:154-177`, Rust `kzg/mod.rs:375-388`),
    named: the MSM of the commitment and its evaluations are pushed into the slot of its set; an
    out-of-range set number panics. Definitionally the Reference's local `step`. -/
def step (st : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))))
    (cd : CD (Fr p) G₁) :
    Except Fault (Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p)))) := do
  let terms ← cd.commitment.asTerms
  unless cd.setIndex < st.1.size do
    throw (Fault.panic "proofs/src/poly/kzg/mod.rs:386")
  pure (arraySetD st.1 cd.setIndex ((st.1.getD cd.setIndex #[]).push (msmOf cd terms)),
    arraySetD st.2 cd.setIndex ((st.2.getD cd.setIndex #[]).push cd.evals))

/-- **A step that succeeds**: `asTerms` succeeded, the set number is in range, and the new state
    is the old one with the two pushes. Used by `fold_sound`. -/
theorem step_sound {st st' : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p)))}
    {cd : CD (Fr p) G₁} (h : step st cd = .ok st') :
    ∃ terms, cd.commitment.asTerms = .ok terms ∧ cd.setIndex < st.1.size ∧
      st' = (arraySetD st.1 cd.setIndex ((st.1.getD cd.setIndex #[]).push (msmOf cd terms)),
        arraySetD st.2 cd.setIndex ((st.2.getD cd.setIndex #[]).push cd.evals)) := by
  -- The first bind gives `terms`; the range test either throws (no `.ok`) or passes.
  unfold step at h
  obtain ⟨terms, ht, h⟩ := Proofs.bind_ok h
  refine ⟨terms, ht, ?_⟩
  by_cases hi : cd.setIndex < st.1.size
  · simp only [hi] at h
    exact ⟨hi, (Except.ok.inj h).symm⟩
  · simp [hi] at h

/-- **After the loop, the slot of each set holds the commitments of the set in order**, as
    well-formed MSMs with the commitments' values, and their evaluations (soundness direction of
    the main package's `addCom_fold`). The slot of `i` grows by the entries of `l` with set
    number `i`. Used by `buildQ_sound`, from the empty slots. -/
theorem fold_sound : ∀ (l : List (CD (Fr p) G₁))
    (st st' : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p)))),
    (∀ cd ∈ l, LabelsCover cd.commitment) → st.2.size = st.1.size →
    l.foldlM step st = .ok st' →
    st'.1.size = st.1.size ∧ st'.2.size = st.1.size ∧
    ∀ i, (∃ ms : List (MSMKZG (Fr p) G₁),
        (st'.1.getD i #[]).toList = (st.1.getD i #[]).toList ++ ms ∧ (∀ m ∈ ms, m.Wf) ∧
        ms.map MSMKZG.eval = (l.filter (·.setIndex == i)).map fun cd => refVal cd.commitment) ∧
      (st'.2.getD i #[]).toList = (st.2.getD i #[]).toList ++
        (l.filter (·.setIndex == i)).map (·.evals)
  | [], st, st', _, h2, h => by
    cases h
    exact ⟨rfl, h2, fun i => ⟨⟨[], by simp, by simp, by simp⟩, by simp⟩⟩
  | cd :: l, st, st', hl, h2, h => by
    -- Induction on `l`, generalised over the start state `st`:
    -- 1. the first step succeeded (`step_sound`), its MSM is right (`msmOf_sound`);
    -- 2. the induction hypothesis from the state after the first step;
    -- 3. slot `i`: if `cd` goes to `i`, its MSM and evaluations come first, else nothing changes.
    -- Step 1.
    rw [List.foldlM_cons] at h
    obtain ⟨st1, hs, h⟩ := Proofs.bind_ok h
    obtain ⟨terms, ht, hi, rfl⟩ := step_sound hs
    obtain ⟨w, e⟩ := msmOf_sound ht (hl cd (by simp))
    -- Step 2.
    obtain ⟨g1, g2, g3⟩ := fold_sound l _ st' (fun c hc => hl c (by simp [hc]))
      (by rw [size_arraySetD, size_arraySetD, h2]) h
    refine ⟨by rw [g1, size_arraySetD], by rw [g2, size_arraySetD], fun i => ?_⟩
    -- Step 3.
    obtain ⟨⟨ms, e1, e2, e3⟩, e4⟩ := g3 i
    rw [getD_arraySetD _ _ _ _ hi] at e1
    rw [getD_arraySetD _ _ _ _ (by rw [h2]; exact hi)] at e4
    by_cases hij : cd.setIndex = i
    · refine ⟨⟨msmOf cd terms :: ms, ?_, ?_, ?_⟩, ?_⟩
      · rw [e1, ite_eq_left hij, hij]; simp
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact w
        · exact e2 m hm
      · rw [List.filter_cons_of_pos (by simpa using hij), List.map_cons, List.map_cons, e3, e]
      · rw [e4, ite_eq_left hij, List.filter_cons_of_pos (by simpa using hij), hij]; simp
    · refine ⟨⟨ms, ?_, e2, ?_⟩, ?_⟩
      · rw [e1, ite_eq_right hij]
      · rw [List.filter_cons_of_neg (by simpa using hij), e3]
      · rw [e4, ite_eq_right hij, List.filter_cons_of_neg (by simpa using hij)]

/-! ## The batched evaluations -/

/-- **The loop of `evals_inner_product`** (`Arith.lean:387-395`) that succeeds keeps the size of
    its accumulator, and adds to entry `ℓ` the weighted entries `ℓ` of the vectors (none is
    shorter than the accumulator, or the loop panics). Used by `evalsInnerProduct_sound`. -/
theorem go_sound : ∀ (l : List (Array (Fr p) × Fr p)) (acc res : Array (Fr p)),
    evalsInnerProduct.go acc l = .ok res →
    res.size = acc.size ∧ ∀ ℓ < acc.size,
      res.getD ℓ 0 = acc.getD ℓ 0 + (l.map fun e => e.2 * e.1.getD ℓ 0).sum
  | [], acc, res, h => by
    rw [evalsInnerProduct.go] at h
    cases h
    exact ⟨rfl, fun ℓ _ => by simp⟩
  | (pe, s) :: l, acc, res, h => by
    -- Induction on `l`, generalised over the accumulator: the head is not shorter (else a
    -- panic), so `zipWith` keeps the size and adds `pe[ℓ] * s` at `ℓ`; then the hypothesis.
    rw [evalsInnerProduct.go] at h
    split at h
    · cases h
    · rename_i hlt
      obtain ⟨g1, g2⟩ := go_sound l _ res h
      have hsz : (List.zipWith (fun a b => a + b * s) acc.toList pe.toList).toArray.size =
          acc.size := by
        simp; omega
      refine ⟨g1.trans hsz, fun ℓ hℓ => ?_⟩
      rw [g2 ℓ (by rw [hsz]; exact hℓ)]
      have hpe : ℓ < pe.size := by omega
      simp [Array.getD_eq_getD_getElem?, hℓ, hpe, List.sum_cons]
      ring

/-- **`evals_inner_product` that succeeds is a weighted sum, point by point**: entry `ℓ` of the
    result is `Σ s · v[ℓ]` over the pairs `(v, s)` of the vectors zipped with the scalars
    (soundness direction of the main package's `evalsInnerProduct_sum`). Used by
    `buildQ_sound`. -/
theorem evalsInnerProduct_sound {evs : Array (Array (Fr p))} {pw : List (Fr p)}
    {res : Array (Fr p)} (h : evalsInnerProduct evs pw = .ok res) :
    ∀ ℓ < res.size, res.getD ℓ 0 =
      ((evs.toList.zip pw).map fun e => e.2 * e.1.getD ℓ 0).sum := by
  -- A first vector exists (else a panic); `go_sound` from the zero accumulator of its size.
  unfold evalsInnerProduct at h
  split at h
  · cases h
  · obtain ⟨g1, g2⟩ := go_sound _ _ res h
    intro ℓ hℓ
    rw [g2 ℓ (by rw [← g1]; exact hℓ)]
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_replicate]
    split <;> simp

end BuildQAux

open BuildQAux in
/-- **Code lemma 2 (`buildQ`).**

    * In words: if `buildQ` succeeds on the grouping `(cm, ps)` and every commitment of `cm` has
      labels for all its terms, then the three outputs have `ps.size` entries; entry `i` holds
      set `s = (setOrder ps).getD i 0`: its points are `ps[s]`, its batched commitment is a
      well-formed MSM of value `Π_j (weight x1 j) · refVal (members cm s)[j]`, and its batched
      evaluation at position `ℓ` (for `ℓ` below its size) is
      `Σ_j weight x1 j · (members cm s)[j].evals[ℓ]`.
    * Hypotheses: `h`; `hlab` (proposal C10: without it `buildQ` drops unlabelled terms).
    * Does not say: that the evaluation vectors have the size of the point sets (`fEval`'s
      interpolation checks it, code lemma 4).
    * Proof: the loop by induction on `cm` (each entry pushed into the slot of its set), the
      MSM of one commitment (`asTerms` then the zip with the labels, kept whole by `hlab`),
      `msmInnerProduct_eval`, `evalsInnerProduct` as a sum, the sort as a permutation.
    * Used by: `phases_spec` (`Opening/Guard`), for the batched commitments and evaluations. -/
theorem buildQ_sound (F : Features) (fc : FieldConsts (Fr p)) (x1 : Fr p)
    (cm : Array (CD (Fr p) G₁)) (ps : Array (Array (Fr p)))
    (qc : Array (MSMKZG (Fr p) G₁)) (qe ps' : Array (Array (Fr p)))
    (h : MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc x1 cm ps = .ok (qc, qe, ps'))
    (hlab : ∀ cd ∈ cm.toList, LabelsCover cd.commitment) :
    qc.size = ps.size ∧ qe.size = ps.size ∧ ps'.size = ps.size ∧
    ∀ i < ps.size,
      ps'.getD i #[] = ps.getD ((setOrder ps).getD i 0) #[] ∧
      (qc.getD i MSMKZG.init).Wf ∧
      (qc.getD i MSMKZG.init).eval =
        ((members cm ((setOrder ps).getD i 0)).mapIdx fun j cd =>
          gsmul (weight F fc x1 j) (refVal cd.commitment)).prod ∧
      ∀ ℓ < (qe.getD i #[]).size, (qe.getD i #[]).getD ℓ 0 =
        ((members cm ((setOrder ps).getD i 0)).mapIdx fun j cd =>
          weight F fc x1 j * cd.evals.getD ℓ 0).sum := by
  -- 1. Unfold `buildQ`; its loop body is `BuildQAux.step` and its reordering `perm` reads the
  --    positions of `setOrder ps` (both definitionally).
  -- 2. Take the run apart: the loop gives `(qComs, qEvalSets)`, the size test passed, the `mapM`
  --    of `evalsInnerProduct` gives `E`, and the outputs are the three reorderings.
  -- 3. The loop from empty slots (`fold_sound`): slot `s` holds the MSMs and evaluations of
  --    `members cm s`, so it has at most `n` entries, `n` the number of powers of `x1`.
  -- 4. Entry `i` of each output is slot `s = (setOrder ps)[i]` (`perm_spec`); the MSM by
  --    `msmInnerProduct_eval`, the evaluations by `evalsInnerProduct_sound`, both sums read by
  --    position with `zip_range_map` (`n` is large enough).
  -- Step 1.
  unfold MultiPrepare.buildQ at h
  extract_lets stp order perm at h
  have hstep : stp = step := by
    funext st cd
    obtain ⟨lab, com, si, pi, ev⟩ := cd
    cases com <;> rfl
  have hperm : ∀ {α : Type} (xs : Array α),
      perm xs = ((setOrder ps).filterMap fun i => xs[i]?).toArray := fun _ => rfl
  rw [hstep] at h
  -- Step 2.
  obtain ⟨⟨qComs, qEvalSets⟩, hfold, h⟩ := Proofs.bind_ok h
  dsimp only at h
  split at h
  swap
  · cases h
  obtain ⟨E, hE, h⟩ := Proofs.bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rw [weights_list] at hE ⊢
  set n := List.foldl max 0 (List.map (fun v => v.size) qComs.toList)
  set w := weight F fc x1
  simp only [hperm]
  -- Step 3.
  obtain ⟨s1, s2, hsl⟩ := fold_sound cm.toList _ _ hlab (by simp [arrayReplicate]) hfold
  have hq1 : qComs.size = ps.size := by simpa [arrayReplicate] using s1
  have hq2 : qEvalSets.size = ps.size := by simpa [arrayReplicate] using s2
  simp only [getD_replicate, Array.toList_empty, List.nil_append] at hsl
  have hF := mapM_sound hE
  have hEl : E.length = ps.size := by rw [← hF.length_eq, Array.length_toList, hq2]
  have hcount : ∀ s < ps.size, (members cm s).length ≤ n := by
    intro s hs
    obtain ⟨⟨ms, e1, -, e3⟩, -⟩ := hsl s
    have hl : ms.length = (members cm s).length := by
      simpa [members] using congrArg List.length e3
    have hsz : (qComs.getD s #[]).size = ms.length := by rw [← Array.length_toList, e1]
    rw [← hl, ← hsz]
    exact (Proofs.le_foldl_max _ 0).2 _
      (List.mem_map.mpr ⟨_, getD_mem_toList qComs (by rw [hq1]; exact hs) #[], rfl⟩)
  -- Step 4.
  refine ⟨(perm_spec ps _ (by simp [hq1]) MSMKZG.init).1,
    (perm_spec ps E.toArray (by simp [hEl]) #[]).1, (perm_spec ps ps rfl #[]).1, fun i hi => ?_⟩
  have hs : (setOrder ps).getD i 0 < ps.size := setOrder_getD_lt ps hi
  rw [(perm_spec ps _ (by simp [hq1]) MSMKZG.init).2 i hi,
    (perm_spec ps E.toArray (by simp [hEl]) #[]).2 i hi, (perm_spec ps ps rfl #[]).2 i hi]
  set s := (setOrder ps).getD i 0
  rw [getD_map_of_lt _ _ #[] _ (by rw [hq1]; exact hs)]
  obtain ⟨⟨ms, e1, e2, e3⟩, e4⟩ := hsl s
  have hw : ∀ m ∈ (qComs.getD s #[]).toList, m.Wf := by rw [e1]; exact e2
  obtain ⟨hW, hV⟩ := msmInnerProduct_eval (qComs.getD s #[]) ((List.range n).map w).toArray hw
  refine ⟨rfl, hW, ?_, ?_⟩
  · rw [hV, e1, List.toList_toArray]
    have hz : (ms.zip ((List.range n).map w)).map (fun x => gsmul x.2 x.1.eval) =
        ((ms.map MSMKZG.eval).zip ((List.range n).map w)).map (fun x => gsmul x.2 x.1) := by
      rw [List.zip_map_left, List.map_map]; rfl
    rw [hz, e3]
    exact congrArg List.prod (zip_range_map _ _ w (hcount s hs) fun v c => gsmul c v)
  · have hEs : evalsInnerProduct (qEvalSets.getD s #[]) ((List.range n).map w) =
        .ok (E.toArray.getD s #[]) := by
      have h1 : s < qEvalSets.toList.length := by simp [hq2, hs]
      have h2 : s < E.length := by rw [hEl]; exact hs
      have := (List.forall₂_iff_get.mp hF).2 s h1 h2
      simpa [Array.getD_eq_getD_getElem?, h2, Array.getElem?_eq_getElem (by simpa using h1)]
        using this
    intro ℓ hℓ
    rw [evalsInnerProduct_sound hEs ℓ hℓ, e4]
    exact congrArg List.sum (zip_range_map (members cm s) (·.evals) w (hcount s hs)
      fun (a : Array (Fr p)) c => c * a.getD ℓ 0)

end Midfall.Security.Opening
