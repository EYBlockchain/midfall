import MidfallSecurity.Code.FirstHalf

/-!
# Code.Queries: the query collection never panics on a key with the planner's checks

## What this file is
Row 3d of chapter `docs/security/J-code.md` §5: `Verifier.collectQueries`
(`plonk/verifier.rs:576-647`) raises no panic when every advice query is of an advice column,
every fixed query is of a column with a commitment, and the evaluations have the sizes of
`AlgRows`; and every query it returns is well formed (`QueryWf`) if the linearization query is.

## What it is for
Stage 3 (`linearize_safe`, `Code/NoPanic.lean`). It is also where findings F1 and F3 bite: the
two bounds `hadv` and `hfix` are exactly the planner's "advice queries" and "fixed queries"
checks that `KeyOf` lacks, and without them `:605` and `:640` fire (`Code/Refute.lean`).

## Where it sits
Imports `Code/FirstHalf.lean` (`PermEvalOk`). Imported by `Code/NoPanic.lean`.

## The main declarations
* `QueryWf`: a linear commitment has one scalar per point.
* `atIndex_ok`: an index in range.
* `permQueries_safe`: the permutation's queries (`permutation/verifier.rs:161`-`:178`).
* `collectQueries_safe`: **`collectQueries` never panics**.
* `groupedAdd_keys`, `linCom_safe`: **the linearization query never panics** and is well formed.

## How to read it
Every index of `collectQueries` is a position in a list whose length the hypotheses fix: the
advice commitments of a row (`numAdviceColumns`), the evaluations of a row (one per query), the
committed instances of a row (at least `nbCommitted = 1`), the fixed commitments and
evaluations, the product commitments and sets of a permutation argument (`PermEvalOk`).

## What it does not do
Nothing about the values of the queries (`linearize_ok` of the main package says which they are,
under the plan).

## Trust
No axiom.
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-- **An opening query that `multi_prepare` can take apart**: a linear commitment has one scalar
    per point (`poly/query.rs:154`). Every query `linearize` builds is one: the one-piece queries
    trivially, the linearization query by `newLinear`'s check. -/
def QueryWf {F C : Type} (q : VerifierQuery F C) : Prop :=
  match q.commitment with
  | .onePiece _ _ => True
  | .linear pts scs _ => pts.size = scs.size

/-- A one-piece query is well formed. -/
theorem queryWf_new {F C : Type} (x : F) (l : CommitmentLabel) (s : CommitSlot) (c : C) (e : F) :
    QueryWf (VerifierQuery.new x l s c e) := trivial

/-- An index in range does not panic. -/
theorem atIndex_ok {α : Type} {xs : Array α} {i : Nat} (h : i < xs.size) (s : String) :
    Permutation.atIndex xs i s = .ok xs[i] := by
  simp [Permutation.atIndex, h]

/-- An index in range: the safe form. -/
theorem atIndex_safe {α : Type} {xs : Array α} {i : Nat} (h : i < xs.size) (s : String)
    (S : String → Prop) : SafeE S (fun _ => True) (Permutation.atIndex xs i s) := by
  rw [atIndex_ok h]; trivial

/-- The indices of the third-evaluation queries: all sets but the last, in descending order. -/
theorem mem_range_reverse_drop {i n : Nat} (h : i ∈ ((List.range n).reverse.drop 1)) :
    i + 1 < n := by
  cases n with
  | zero => simp at h
  | succ m =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.drop_one, List.tail_cons, List.mem_reverse, List.mem_range] at h
      omega

/-- **The permutation's queries do not panic** on evaluations of the shape `PermEvalOk`, and
    they are well formed. -/
theorem permQueries_safe (ev : Permutation.Evaluated (Fr p) G) (hev : PermEvalOk ev)
    (d : EvaluationDomain (Fr p)) (bf : Nat) (x : Fr p) (proof : Nat) :
    SafeE (fun _ => False) (fun qs => ∀ q ∈ qs.toList, QueryWf q)
      (ev.queries d bf x proof) := by
  -- The head indexes the commitments at positions of the sets (`hev.size`); the tail at
  -- positions below the last set, which have their third evaluation (`hev.last`).
  unfold Permutation.Evaluated.queries
  refine SafeE.bind (Q₁ := fun l : List (List (VerifierQuery (Fr p) G)) =>
      ∀ r ∈ l, ∀ q ∈ r, QueryWf q)
    ((SafeE.mapM (R := fun _ r => ∀ q ∈ r, QueryWf q) _ fun e he => ?_).imp (fun _ h => h)
      fun l hl => forall₂_right hl fun _ _ h => h) fun head hhead => ?_
  · obtain ⟨i, set⟩ := e
    have hi : i < ev.coms.permutationProductCommitments.size := by
      have := (List.of_mem_zip he).1
      rw [List.mem_range] at this
      rw [← hev.size]; exact this
    dsimp only
    rw [atIndex_ok hi, atIndex_ok hi]
    exact SafeE.ok (by simp [queryWf_new])
  refine SafeE.bind (Q₁ := fun l : List (List (VerifierQuery (Fr p) G)) =>
      ∀ r ∈ l, ∀ q ∈ r, QueryWf q)
    ((SafeE.mapM (R := fun _ r => ∀ q ∈ r, QueryWf q) _ fun i hi => ?_).imp (fun _ h => h)
      fun l hl => forall₂_right hl fun _ _ h => h) fun tail htail => ?_
  · have h1 := mem_range_reverse_drop hi
    have hs : i < ev.sets.size := by omega
    have hc : i < ev.coms.permutationProductCommitments.size := by rw [← hev.size]; exact hs
    rw [atIndex_ok hs]
    refine SafeE.bind (SafeE.ok (Q := fun s => s = ev.sets[i]) rfl) fun s hs' => ?_
    subst hs'
    rw [atIndex_ok hc]
    refine SafeE.bind (SafeE.ok (Q := fun _ => True) trivial) fun _ _ => ?_
    have hsome := hev.last i ev.sets[i] (by simp [hs]) h1
    cases hl : ev.sets[i].permutationProductLastEval with
    | none => rw [hl] at hsome; cases hsome
    | some e => exact SafeE.ok (by simp [queryWf_new])
  refine SafeE.ok fun q hq => ?_
  simp only [Array.toList_append, List.mem_append, List.mem_flatten] at hq
  rcases hq with ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩
  · exact hhead r hr q hq
  · exact htail r hr q hq

/-- The lookup argument's queries are well formed. -/
theorem logupQueries_wf (ev : Logup.Evaluated (Fr p) G) (d : EvaluationDomain (Fr p)) (x : Fr p)
    (proof l : Nat) : ∀ q ∈ (ev.queries d x proof l).toList, QueryWf q := by
  intro q hq
  simp only [Logup.Evaluated.queries, List.toList_toArray, List.mem_append, List.mem_cons,
    List.mem_map, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | ⟨_, _, rfl⟩) | rfl | rfl <;> exact queryWf_new _ _ _ _ _

/-- **`collectQueries` never panics** on a key whose advice and fixed queries are of existing
    columns, with evaluations of the sizes of `AlgRows`, and every query it returns is well
    formed if the linearization query is.

    In words: in the Solidity shape (`nbCommitted = 1`, every committed row has at least one
    commitment), if every advice query names an advice column (`hadv`, F1), every fixed query a
    column with a commitment (`hfix`, F3), every row of advice commitments has one per column,
    every row of evaluations one per query, the fixed evaluations one per fixed query, every
    permutation argument `PermEvalOk`, and the blinding factors are defined, then
    `collectQueries` succeeds or fails with an ordinary error, never a panic; its queries are
    well formed.

    Proof strategy: each `atIndex` is `atIndex_ok` at a position bounded by a hypothesis; the
    position of an evaluation is the query's place in `List.range`; the permutation's queries are
    `permQueries_safe`; the lookup, trash and sigma queries are pure. -/
theorem collectQueries_safe (vk : VerifyingKey (Fr p) G) (x : Fr p)
    (ci ac : Array (Array G)) (ie ae : Array (Array (Fr p)))
    (pe : Array (Permutation.Evaluated (Fr p) G)) (le : Array (Array (Logup.Evaluated (Fr p) G)))
    (te : Array (Array (Trash.Evaluated (Fr p) G))) (fe : Array (Fr p))
    (pcm : Permutation.CommonEvaluated (Fr p)) (linCom : VerifierQuery (Fr p) G)
    (hci : ∀ r ∈ ci.toList, 1 ≤ r.size)
    (hac : ∀ r ∈ ac.toList, r.size = vk.cs.numAdviceColumns)
    (hie : ∀ r ∈ ie.toList, r.size = vk.cs.instanceQueries.size)
    (hae : ∀ r ∈ ae.toList, r.size = vk.cs.adviceQueries.size)
    (hpe : ∀ e ∈ pe.toList, PermEvalOk e) (hfe : fe.size = vk.cs.fixedQueries.size)
    (hbf : ∃ b, vk.cs.blindingFactors = .ok b)
    (hadv : ∀ q ∈ vk.cs.adviceQueries.toList, q.1.index < vk.cs.numAdviceColumns)
    (hfix : ∀ q ∈ vk.cs.fixedQueries.toList, q.1.index < vk.fixedCommitments.size)
    (hlin : QueryWf linCom) :
    SafeE (fun _ => False) (fun qs => ∀ q ∈ qs.toList, QueryWf q)
      (Verifier.collectQueries 1 vk x ci ac ie ae pe le te fe pcm linCom) := by
  obtain ⟨bf, hbf⟩ := hbf
  unfold Verifier.collectQueries
  -- the per-proof block
  refine SafeE.bind (Q₁ := fun l : List (List (VerifierQuery (Fr p) G)) =>
      ∀ r ∈ l, ∀ q ∈ r, QueryWf q)
    ((SafeE.mapM (R := fun _ r => ∀ q ∈ r, QueryWf q) _ fun e he => ?_).imp (fun _ h => h)
      fun l hl => forall₂_right hl fun _ _ h => h) fun perProof hper => ?_
  · obtain ⟨proof, e⟩ := e
    have he2 := (List.of_mem_zip he).2
    obtain ⟨⟨⟨⟨⟨⟨ci_r, ie_r⟩, ac_r⟩, ae_r⟩, pe_r⟩, le_r⟩, te_r⟩ := e
    have m6 := List.of_mem_zip he2
    have m5 := List.of_mem_zip m6.1
    have m4 := List.of_mem_zip m5.1
    have m3 := List.of_mem_zip m4.1
    have m2 := List.of_mem_zip m3.1
    have m1 := List.of_mem_zip m2.1
    have hac_r := hac ac_r m2.2
    have hae_r := hae ae_r m3.2
    have hci_r := hci ci_r m1.1
    have hie_r := hie ie_r m1.2
    have hpe_r := hpe pe_r m4.2
    dsimp only
    -- the advice queries
    refine SafeE.bind (Q₁ := fun l : List (List (VerifierQuery (Fr p) G)) =>
        ∀ r ∈ l, ∀ q ∈ r, QueryWf q)
      ((SafeE.mapM (R := fun _ r => ∀ q ∈ r, QueryWf q) _ fun q hq => ?_).imp (fun _ h => h)
        fun l hl => forall₂_right hl fun _ _ h => h) fun adv hadv' => ?_
    · have hq1 := List.mem_range.mp (List.of_mem_zip hq).1
      have hq2 := hadv q.2 (List.of_mem_zip hq).2
      rw [atIndex_ok (by rw [hac_r]; exact hq2), atIndex_ok (by rw [hae_r]; exact hq1)]
      exact SafeE.ok (by simp [queryWf_new])
    -- the committed instance queries
    refine SafeE.bind (Q₁ := fun l : List (List (VerifierQuery (Fr p) G)) =>
        ∀ r ∈ l, ∀ q ∈ r, QueryWf q)
      ((SafeE.mapM (R := fun _ r => ∀ q ∈ r, QueryWf q) _ fun q hq => ?_).imp (fun _ h => h)
        fun l hl => forall₂_right hl fun _ _ h => h) fun inst hinst' => ?_
    · have hq1 := List.mem_range.mp (List.of_mem_zip hq).1
      split
      · rename_i hlt
        rw [atIndex_ok (by omega), atIndex_ok (by rw [hie_r]; exact hq1)]
        exact SafeE.ok (by simp [queryWf_new])
      · exact SafeE.ok (by simp)
    -- the blinding factors, then the permutation's queries
    rw [hbf]
    refine SafeE.bind (Q₁ := fun _ => True) (SafeE.ok trivial) fun _ _ => ?_
    refine SafeE.bind (permQueries_safe pe_r hpe_r _ _ _ _) fun perm hperm => ?_
    refine SafeE.ok fun q hq => ?_
    simp only [List.mem_append, List.mem_flatten, List.mem_flatMap, Array.mem_toList_iff] at hq
    rcases hq with ((((⟨r, hr, hq⟩ | ⟨r, hr, hq⟩) | hq) | ⟨⟨l, lq⟩, _, hq⟩) | ⟨⟨i, tq⟩, _, hq⟩)
    · exact hadv' r hr q hq
    · exact hinst' r hr q hq
    · exact hperm q (by simpa using hq)
    · exact logupQueries_wf _ _ _ _ _ q (by simpa using hq)
    · simp only [Trash.Evaluated.queries, Array.mem_singleton] at hq
      subst hq; exact queryWf_new _ _ _ _ _
  -- the fixed queries
  refine SafeE.bind (Q₁ := fun l : List (VerifierQuery (Fr p) G) => ∀ q ∈ l, QueryWf q)
    ((SafeE.mapM (R := fun _ q => QueryWf q) _ fun q hq => ?_).imp (fun _ h => h)
      fun l hl => forall₂_right hl fun _ _ h => h) fun fixed hfixed => ?_
  · have hq' := (List.mem_filter.mp hq).1
    have hq1 := List.mem_range.mp (List.of_mem_zip hq').1
    have hq2 := hfix q.2 (List.of_mem_zip hq').2
    rw [atIndex_ok hq2, atIndex_ok (by rw [hfe]; exact hq1)]
    exact SafeE.ok (queryWf_new _ _ _ _ _)
  -- the sigma queries and the linearization query
  refine SafeE.ok fun q hq => ?_
  simp only [List.mem_append, List.mem_flatten, List.mem_singleton] at hq
  rcases hq with (((⟨r, hr, hq⟩ | hq) | hq) | rfl)
  · exact hper r hr q hq
  · exact hfixed q hq
  · simp only [Permutation.CommonEvaluated.queries, List.toList_toArray, List.mem_map] at hq
    obtain ⟨_, _, rfl⟩ := hq
    exact queryWf_new _ _ _ _ _
  · exact hlin

/-! ### The linearization query -/

/-- **Grouping keeps the keys in a set**: if the keys of the list and the new key satisfy `P`,
    so do the keys of `groupedAdd`'s result. -/
theorem groupedAdd_keys {F : Type} [Ring F] (P : Option Nat → Prop) (key : Option Nat) (v : F)
    (hk : P key) : ∀ acc : List (Option Nat × F), (∀ e ∈ acc, P e.1) →
      ∀ e ∈ groupedAdd.go key v acc, P e.1
  | [], _ => by simp [groupedAdd.go, hk]
  | (k, e) :: rest, h => by
    -- The three branches: add into an existing key, insert the new key, or recurse.
    have hk' : P k := h (k, e) List.mem_cons_self
    have hr : ∀ e ∈ rest, P e.1 := fun e he => h e (List.mem_cons_of_mem _ he)
    unfold groupedAdd.go
    split
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hk'
      · exact hr e' he'
    · split
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hk
        · exact h e' he'
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact hk'
        · exact groupedAdd_keys P key v hk rest hr e' he'

/-- The limb scalars: one per limb. -/
theorem limbScalars_length {F : Type} [Mul F] (s : F) :
    ∀ (m : Nat) (l : List F) (z : F),
      ((List.range m).foldl (fun (acc : List F × F) _ => (acc.1 ++ [acc.2], acc.2 * s))
        (l, z)).1.length = l.length + m := by
  intro m
  induction m with
  | zero => intro l z; rfl
  | succ m ih =>
      intro l z
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hq : List.foldl (fun (acc : List F × F) _ => (acc.1 ++ [acc.2], acc.2 * s))
        (l, z) (List.range m) = q
      have := ih l z
      rw [hq] at this
      simp [this]; omega

/-- **The linearization query never panics, and is well formed**, when every selector tag of the
    partially evaluated identities names a column with a fixed commitment.

    In words: `computeLinearizationCommitment` panics at `linearization/verifier.rs:84` only for
    a tag past the fixed commitments, and at `poly/query.rs:217`, `:222` only for lists of
    different lengths, which it never builds: the limbs, their scalars and their labels start
    with one entry per limb, and each grouped selector adds one to each.

    Proof strategy: the guard is false by `hex`; the grouping keeps the tags (`groupedAdd_keys`);
    the fold keeps the three lengths equal; `newLinear`'s checks pass. -/
theorem linCom_safe {F : Type} [Field F] [BEq F] (exprs : Array (Option Nat × F))
    (vk : VerifyingKey F G) (x y xn sf : F) (limbs : Array G)
    (hex : ∀ e ∈ exprs.toList, ∀ c, e.1 = some c → c < vk.fixedCommitments.size) :
    SafeE (fun _ => False) QueryWf
      (computeLinearizationCommitment exprs vk x y xn sf limbs) := by
  unfold computeLinearizationCommitment
  dsimp only
  split
  · -- the guard: no tag is past the fixed commitments
    rename_i h
    exfalso
    obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
    split at h
    · rename_i c hc
      have := hex e he c hc
      simp at h; omega
    · simp at h
  -- the grouped tags are still tags of fixed commitments
  have hgrp : ∀ e ∈ (exprs.toList.reverse.foldl (init := (([] : List (Option Nat × F)), (1 : F)))
      (fun st e => ((groupedAdd st.1 e.1 (st.2 * e.2)), st.2 * y))).1,
        ∀ c, e.1 = some c → c < vk.fixedCommitments.size := by
    let P : Option Nat → Prop := fun k => ∀ c, k = some c → c < vk.fixedCommitments.size
    suffices H : ∀ (l : List (Option Nat × F)) (st : List (Option Nat × F) × F),
        (∀ e ∈ l, P e.1) → (∀ e ∈ st.1, P e.1) →
        ∀ e ∈ (l.foldl (fun st e => ((groupedAdd st.1 e.1 (st.2 * e.2)), st.2 * y)) st).1, P e.1 by
      exact H _ _ (fun e he => hex e (List.mem_reverse.mp he)) (by simp)
    intro l
    induction l with
    | nil => intro st _ h; exact h
    | cons a l ih =>
        intro st hl hst
        rw [List.foldl_cons]
        exact ih _ (fun e he => hl e (List.mem_cons_of_mem _ he))
          (groupedAdd_keys P a.1 _ (hl a List.mem_cons_self) st.1 hst)
  generalize (exprs.toList.reverse.foldl (init := (([] : List (Option Nat × F)), (1 : F)))
      (fun st e => ((groupedAdd st.1 e.1 (st.2 * e.2)), st.2 * y))) = gp at hgrp
  have hls := limbScalars_length sf limbs.size [] (1 - xn)
  generalize ((List.range limbs.size).foldl (fun (acc : List F × F) _ =>
      (acc.1 ++ [acc.2], acc.2 * sf)) (([] : List F), 1 - xn)) = lp at hls
  -- the fold keeps the three lists of one length
  refine SafeE.bind (Q₁ := fun st : List G × List F × List CommitmentLabel × F =>
      st.1.length = st.2.1.length ∧ st.1.length = st.2.2.1.length)
    ((SafeE.foldlM (I := fun _ (st : List G × List F × List CommitmentLabel × F) =>
      st.1.length = st.2.1.length ∧ st.1.length = st.2.2.1.length) gp.1
      (by simp [hls]) fun pre e st he hst => ?_).imp (fun _ h => h) fun _ h => h)
      fun st hst => ?_
  · obtain ⟨k, v⟩ := e
    cases k with
    | none => exact SafeE.ok hst
    | some c =>
        have hc := hgrp (some c, v) he c rfl
        dsimp only
        rw [Array.getElem?_eq_getElem hc]
        exact SafeE.ok (by simp only [List.length_append, List.length_singleton]; omega)
  · obtain ⟨pts, scs, labs, ev⟩ := st
    obtain ⟨h1, h2⟩ := hst
    unfold VerifierQuery.newLinear
    simp only [List.size_toArray, h1, beq_self_eq_true, ← h2]
    exact SafeE.ok (by simp [QueryWf, h1])

end Midfall.Security.Code
