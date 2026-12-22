import Midfall.Proofs.Algebra.Schedule.Reads

/-!
# Midfall.Proofs.Algebra.Schedule.Walk: the walk through the first half of the verifier

## Purpose
The verifier's first half (`prepareUpToAlgebra`: parse the trace, then read the evaluations) takes
from the proof exactly the messages of `commitReads` and `evalReads`, in that order. This is the
one walk through the reading code; the second half (the multi-open) is in `Opening.lean`. Algebra
layer (docs/SPEC.md §3).

## Main definitions
* `TraceShape`: the sizes of the parsed trace that decide what is read later.
* `AlgebraShape`: the sizes of the evaluations that decide which queries are made.

## Main statements
* `reads_parseTrace`: the points before the quotient limbs, and `TraceShape`.
* `reads_readAlgebra`: the quotient limbs and the evaluations, and `AlgebraShape`.
* `reads_firstHalf`: the two together.

## Proof strategy
The do-blocks are followed statement by statement, in the order of `presSized_parseTrace` and
`PresSized.readAlgebra` (`Reference/Exec/TranscriptLogSized.lean`), with the rules of `Reads.lean`.
Two things are new compared with those walks.
* The kinds are computed. Each loop over proofs has one round, because there is one proof; each
  loop over columns, lookups or trash arguments reads one block per element.
* Sizes are remembered. The verifier takes the number of helper evaluations from the helper points
  it read, and the number of permutation evaluations from the product points. The loop invariants
  say that these sizes are the ones the key gives; the postconditions carry them to the reads that
  use them and to the queries (`Queries.lean`).

## Assumptions
None. One proof (`inst.size = 1`) is a hypothesis; it is the contract's shape.

## References
docs/SPEC.md §2.3; Rust: `proofs/src/plonk/verifier.rs:32-236` (`parse_trace`), `:283-439`.
-/

set_option autoImplicit false

namespace Midfall.Reference.Schedule

open Midfall Midfall.Halo2 Midfall.Lowering

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-! ### Small lemmas on lists of kinds -/

/-- One kind per element of a list is as many copies of it as the list is long. -/
theorem flatMap_const {α β : Type} (l : List α) (b : β) :
    l.flatMap (fun _ => [b]) = List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl

/-! ### The trace -/

/-- **What the parsed trace of one proof looks like**: one row of advice commitments, one
    permutation argument with the key's number of product commitments, one row of lookups each with
    the key's number of helpers, one row of trash commitments, one per argument. These sizes decide
    how many evaluations are read later. -/
structure TraceShape (vk : VerifyingKey (Fr p) G) (tr : VerifierTrace (Fr p) G) : Prop where
  /-- One row of advice commitments. -/
  advice : tr.adviceCommitments.size = 1
  /-- One permutation argument, with `permSets vk` product commitments. -/
  perm : tr.permutations.toList.map (fun c => c.permutationProductCommitments.size) = [permSets vk]
  /-- One row of lookups; lookup `l` has `helperCount l` helper commitments. -/
  lookups : tr.lookups.toList.map (fun row => row.toList.map fun c => c.helperPolys.size) =
    [helperCounts vk]
  /-- One row of trash commitments, one for each argument. -/
  trash : tr.trashcans.toList.map (fun row => row.size) = [vk.cs.trashcans.size]

/-- **The trace** (`plonk/verifier.rs:32-236`): on success the verifier has read the advice
    commitments, the multiplicities, the permutation products, the lookups' helpers and
    accumulators and the trash commitments; and the trace has the sizes of `TraceShape`. -/
theorem reads_parseTrace [One G] (c : G1Codec G) (F : Features) (vk : VerifyingKey (Fr p) G)
    (committed : Array (Array G)) (inst : Array (Array (Array (Fr p)))) (h1 : inst.size = 1) :
    Reads (parseTrace c F vk committed inst)
      ((advicePhaseCounts vk.cs).flatMap points ++ points vk.cs.lookups.size ++
        points (permSets vk) ++ (helperCounts vk).flatMap (fun n => points n ++ [.g1]) ++
        points vk.cs.trashcans.size) (TraceShape vk) := by
  unfold parseTrace
  -- (1) the three shape checks
  refine Reads.guardWhen fun _ => Reads.guardWhen fun _ => Reads.guardWhen fun _ => ?_
  -- (2) absorb the key, the committed instance and the public inputs: nothing is read
  refine Reads.bind₀ (Q₁ := fun _ => True) (by unfold VerifyingKey.hashInto; exact .common _ _)
    fun _ _ => ?_
  refine Reads.bind₀ (Q₁ := fun _ => True) (Reads.loop₀ _ _ fun row _ =>
    (Reads.arrayLoop₀ row _ fun com _ => (Reads.common _ com).bind₀ fun _ _ =>
      Reads.pure trivial).bind₀ fun _ _ => Reads.pure trivial) fun _ _ => ?_
  refine Reads.bind₀ (Q₁ := fun _ => True) (Reads.loop₀ _ _ fun row _ =>
    (Reads.arrayLoop₀ row _ fun col _ => (Reads.common _ _).bind₀ fun _ _ =>
      (Reads.arrayLoop₀ col _ fun v _ => (Reads.common _ v).bind₀ fun _ _ =>
        Reads.pure trivial).bind₀ fun _ _ => Reads.pure trivial).bind₀ fun _ _ =>
      Reads.pure trivial) fun _ _ => ?_
  -- (3) the advice commitments, phase by phase
  simp only [List.append_assoc]
  refine Reads.bind (Q₁ := fun st => st.1.length = 1) ((Reads.foldlM
    (I := fun _ (st : List (List (Nat × G)) × List (Nat × Fr p)) => st.1.length = 1)
      vk.cs.phases (k := fun ph => points (phaseColumns vk.cs ph).length)
      (by simp [h1]) fun _ ph st _ hst => ?_).kinds
        (by unfold advicePhaseCounts; rw [List.flatMap_map]))
        fun st hst => ?_
  · refine Reads.bindEnd (Q₁ := fun adv => adv.length = 1) ?_ fun adv hadv =>
      Reads.bind₀ (Q₁ := fun _ => True) ?_ fun _ _ => Reads.pure hadv
    · rw [h1]
      refine (Reads.foldlM (I := fun _ (acc : List (List (Nat × G))) => acc.length = 1)
        (List.range 1) (k := fun _ => points (phaseColumns vk.cs ph).length) hst
        fun _ k acc hk hacc => (Reads.g1N c _).bindEnd fun _ _ => Reads.pure ?_).kinds
          (by simp [List.range_succ])
      have : k = 0 := by simpa using hk
      subst this
      simp [hacc]
    · refine (Reads.foldlM (I := fun _ _ => True) _ (k := fun _ => []) trivial
        fun _ e acc _ _ => ?_).kinds (by simp)
      split
      · exact Reads.squeeze.bind₀ fun _ _ => Reads.pure trivial
      · exact Reads.pure trivial
  obtain ⟨advPairs, chalPairs⟩ := st
  replace hst : advPairs.length = 1 := hst
  -- (4) the advice rows: one per proof
  refine Reads.bind₀ (Q₁ := fun adv => adv.size = 1) ?_ fun adv hadv => ?_
  · refine ((Reads.foldlM (I := fun pre acc => acc.size = pre.length) advPairs
      (k := fun _ => []) rfl fun pre x acc _ h => Reads.pure ?_).kinds (by simp)).imp rfl
      fun acc h => h.trans hst
    simp [h]
  refine Reads.squeeze.bind₀ fun theta _ => ?_
  -- (5) one multiplicity per lookup; the chunking is kept with it
  refine Reads.bind (Q₁ := fun rows : Array (Array (Logup.CommittedMultiplicities G ×
      LogupChunkedArgument (Fr p))) => rows.toList.map (fun row => row.toList.map fun e =>
        e.2.numChunks) = [helperCounts vk]) ?_ fun rows hrows => ?_
  · rw [h1]
    refine (Reads.foldlM (I := fun pre (acc : Array (Array (Logup.CommittedMultiplicities G ×
        LogupChunkedArgument (Fr p)))) => acc.toList.map (fun row => row.toList.map fun e =>
        e.2.numChunks) = pre.map fun _ => helperCounts vk) (List.range 1)
      (k := fun _ => points vk.cs.lookups.size) rfl fun pre _ acc _ hacc => ?_).imp
        (by simp [List.range_succ]) (by simp [List.range_succ])
    refine Reads.bindEnd (Q₁ := fun row : Array (Logup.CommittedMultiplicities G ×
      LogupChunkedArgument (Fr p)) => row.toList.map (fun e => e.2.numChunks) = helperCounts vk) ?_
        fun row hrow => Reads.pure (by simp [hacc, hrow])
    refine (Reads.foldlM (I := fun pre (row : Array (Logup.CommittedMultiplicities G ×
        LogupChunkedArgument (Fr p))) => row.toList.map (fun e => e.2.numChunks) =
        pre.map (helperCount vk.csDegree)) vk.cs.lookups.toList (k := fun _ => [.g1]) rfl
      fun pre l row _ hrow => ?_).kinds (by rw [flatMap_const, Array.length_toList])
    refine Reads.bind₀ (Q₁ := fun ch => ch.numChunks = helperCount vk.csDegree l)
      (Reads.lift fun ch hch => by simp [helperCount, hch]) fun ch hch => ?_
    refine Reads.bindEnd (Q₁ := fun _ => True) ?_ fun m _ => Reads.pure (by simp [hrow, hch])
    unfold Logup.readMultiplicities
    exact (Reads.g1 c).bindEnd fun _ _ => Reads.pure trivial
  refine Reads.squeeze.bind₀ fun beta _ => Reads.squeeze.bind₀ fun gamma _ => ?_
  -- (6) the permutation products
  refine Reads.bind (Q₁ := fun ps : Array (Permutation.Committed G) =>
    ps.toList.map (fun c => c.permutationProductCommitments.size) = [permSets vk]) ?_
      fun perms hperms => ?_
  · rw [h1]
    refine (Reads.foldlM (I := fun pre acc => acc.toList.map (fun c : Permutation.Committed G =>
        c.permutationProductCommitments.size) = pre.map fun _ => permSets vk) (List.range 1)
      (k := fun _ => points (permSets vk)) rfl fun pre _ acc _ hacc => ?_).imp
        (by simp [List.range_succ]) (by simp [List.range_succ])
    refine Reads.bindEnd (Q₁ := fun c : Permutation.Committed G =>
      c.permutationProductCommitments.size = permSets vk) ?_ fun c hc =>
        Reads.pure (by simp [hacc, hc])
    unfold Permutation.readProductCommitments
    exact Reads.guard' fun _ => (Reads.g1N c _).bindEnd fun _ hs => Reads.pure hs
  -- (7) each lookup's helpers and accumulator
  refine Reads.bind (Q₁ := fun ls : Array (Array (Logup.Committed G)) =>
    ls.toList.map (fun row => row.toList.map fun c => c.helperPolys.size) = [helperCounts vk]) ?_
      fun lookups hlookups => ?_
  · refine (Reads.foldlM (I := fun pre acc => acc.toList.map (fun row => row.toList.map
        fun c : Logup.Committed G => c.helperPolys.size) = pre.map fun row => row.toList.map
          fun e => e.2.numChunks) rows.toList
      (k := fun row => (row.toList.map fun e => e.2.numChunks).flatMap
        fun n => points n ++ [.g1]) rfl fun pre row acc _ hacc => ?_).imp ?_
          (fun acc h => h.trans hrows)
    · refine Reads.bindEnd (Q₁ := fun out => out.toList.map
        (fun c : Logup.Committed G => c.helperPolys.size) = row.toList.map fun e => e.2.numChunks)
          ?_ fun out hout => Reads.pure (by simp [hacc, hout])
      refine Reads.kinds (Reads.foldlM (I := fun pre (out : Array (Logup.Committed G)) =>
          out.toList.map (fun c : Logup.Committed G => c.helperPolys.size) =
            pre.map fun e => e.2.numChunks)
        row.toList (k := fun e => points e.2.numChunks ++ [.g1]) rfl
        fun pre e out _ hout => ?_)
          (by simp only [List.flatMap_map])
      obtain ⟨m, ch⟩ := e
      refine Reads.bindEnd (Q₁ := fun c : Logup.Committed G => c.helperPolys.size = ch.numChunks)
        ?_ fun c hc => Reads.pure (by simp [hout, hc])
      unfold Logup.CommittedMultiplicities.readCommitment
      exact (Reads.g1N c _).bind fun _ hs => (Reads.g1 c).bindEnd fun _ _ => Reads.pure hs
    · have := congrArg (List.flatMap fun ns : List Nat => ns.flatMap
        fun n => points n ++ [WireSlot.g1]) hrows
      rw [List.flatMap_map] at this
      simpa using this
  refine Reads.squeeze.bind₀ fun trash _ => ?_
  -- (8) the trash commitments
  refine Reads.bindEnd (Q₁ := fun ts : Array (Array (Trash.Committed G)) =>
    ts.toList.map (fun row => row.size) = [vk.cs.trashcans.size]) ?_ fun trashcans htrash => ?_
  · rw [h1]
    refine (Reads.foldlM (I := fun pre acc => acc.toList.map
        (fun row : Array (Trash.Committed G) => row.size) = pre.map fun _ => vk.cs.trashcans.size)
      (List.range 1) (k := fun _ => points vk.cs.trashcans.size) rfl fun pre _ acc _ hacc => ?_).imp
        (by simp [List.range_succ]) (by simp [List.range_succ])
    refine Reads.bindEnd (Q₁ := fun row : Array (Trash.Committed G) =>
      row.size = vk.cs.trashcans.size) ?_ fun row hrow => Reads.pure (by simp [hacc, hrow])
    refine (Reads.foldlM (I := fun pre row => row.size = pre.length) vk.cs.trashcans.toList
      (k := fun _ => [.g1]) rfl fun pre t row _ hrow => ?_).imp
        (by rw [flatMap_const, Array.length_toList]) (fun row h => by simpa using h)
    refine Reads.bindEnd (Q₁ := fun _ => True) ?_ fun m _ => Reads.pure (by simp [hrow])
    unfold Trash.readCommitted
    exact (Reads.g1 c).bindEnd fun _ _ => Reads.pure trivial
  -- (9) the last challenge
  exact Reads.squeeze.bind₀ fun y _ => Reads.pure ⟨hadv, hperms, hlookups, htrash⟩

/-! ### The evaluations -/

/-- **What the evaluations of one proof look like**: the sizes the query collection depends on. -/
structure AlgebraShape (vk : VerifyingKey (Fr p) G) (nbCommitted : Nat)
    (alg : Verifier.AlgebraRead (Fr p) G) : Prop where
  /-- The number of committed instance columns is the one given. -/
  committed : alg.nbCommitted = nbCommitted
  /-- One row of instance evaluations. -/
  inst : alg.instanceEvals.size = 1
  /-- One row of advice evaluations. -/
  advice : alg.adviceEvals.size = 1
  /-- One evaluation per permutation commitment of the key. -/
  common : alg.permutationsCommon.permutationEvals.size = vk.permutation.commitments.size
  /-- One permutation argument, with `permSets vk` sets of evaluations. -/
  perm : alg.permutationsEvaluated.toList.map (fun e => e.sets.size) = [permSets vk]
  /-- One row of lookups, each with as many helper commitments and helper evaluations as the key
      gives it. -/
  lookups : alg.lookupsEvaluated.toList.map (fun row => row.toList.map fun e =>
    (e.committed.helperPolys.size, e.evaluated.helperEvals.size)) =
      [(helperCounts vk).map fun n => (n, n)]
  /-- One row of trash evaluations, one per argument. -/
  trash : alg.trashcansEvaluated.toList.map (fun row => row.size) = [vk.cs.trashcans.size]

/-- Reading a kind for the elements that satisfy a condition reads one kind per such element. -/
theorem flatMap_ite {α β : Type} (l : List α) (c : α → Prop) [DecidablePred c] (b : β) :
    l.flatMap (fun a => if c a then [b] else []) =
      List.replicate (l.filter fun a => decide (c a)).length b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.flatMap_cons, ih]
      by_cases h : c a <;> simp [h, List.replicate_succ]

/-- The kinds the permutation products' evaluations have: three scalars for every set but the
    last, two for the last. -/
theorem permEvals_kinds (k : Nat) :
    (List.range k).flatMap (fun i => if i < k - 1 then scalars 3 else scalars 2) =
      scalars (permEvals k) := by
  -- The first `m ≤ k - 1` sets have `3 m` evaluations, by induction on `m`; then add the last.
  have H : ∀ m, m ≤ k - 1 → (List.range m).flatMap
      (fun i => if i < k - 1 then scalars 3 else scalars 2) = scalars (3 * m) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.flatMap_append, ih (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [ite_eq_left (by omega), List.replicate_append_replicate]
        congr 1
  cases k with
  | zero => rfl
  | succ k =>
      rw [List.range_succ, List.flatMap_append, H k (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [ite_eq_right (by omega), List.replicate_append_replicate]
      congr 1

/-- The evaluations of the permutation products (`plonk/permutation/verifier.rs:93-141`). -/
theorem reads_permEvaluate (coms : Permutation.Committed G) :
    Reads (Permutation.Committed.evaluate (p := p) coms)
      (scalars (permEvals coms.permutationProductCommitments.size))
      fun e => e.sets.size = coms.permutationProductCommitments.size := by
  unfold Permutation.Committed.evaluate
  refine Reads.bindEnd (Q₁ := fun sets : Array (Permutation.SetEvaluated (Fr p)) =>
    sets.size = coms.permutationProductCommitments.size) ?_ fun sets hs => Reads.pure hs
  rw [← permEvals_kinds]
  refine Reads.imp (Reads.loop (I := fun pre (sets : Array (Permutation.SetEvaluated (Fr p))) =>
    sets.size = pre.length) _ rfl fun pre i sets _ hs => ?_) rfl fun sets h => by simpa using h
  split
  · refine Reads.fr.bind (K₂ := scalars 2) fun _ _ => Reads.fr.bind (K₂ := scalars 1) fun _ _ => ?_
    rename_i h
    exact Reads.fr.bindEnd fun _ _ => Reads.pure ⟨_, rfl, by simp [hs]⟩
  · refine Reads.fr.bind (K₂ := scalars 1) fun _ _ => Reads.fr.bindEnd fun _ _ => ?_
    exact Reads.pure ⟨_, rfl, by simp [hs]⟩

/-- The evaluations of a lookup (`plonk/logup/verifier.rs:113-168`). -/
theorem reads_logupEvaluate (coms : Logup.Committed G) :
    Reads (Logup.Committed.evaluate (p := p) coms) (scalars (coms.helperPolys.size + 3))
      fun e => e.committed.helperPolys.size = coms.helperPolys.size ∧
        e.evaluated.helperEvals.size = coms.helperPolys.size := by
  unfold Logup.Committed.evaluate
  refine Reads.kinds (Reads.fr.bind fun _ _ => (Reads.frN _).bind fun _ hs =>
    Reads.fr.bind fun _ _ => Reads.fr.bindEnd fun _ _ => Reads.pure ⟨rfl, hs⟩) ?_
  show scalars 1 ++ (scalars _ ++ (scalars 1 ++ scalars 1)) = _
  simp only [List.replicate_append_replicate]
  congr 1; omega

/-- The evaluation of a trash argument (`plonk/trash/verifier.rs:41-62`). -/
theorem reads_trashEvaluate (coms : Trash.Committed G) :
    Reads (Trash.Committed.evaluate (p := p) coms) [.fr] fun _ => True := by
  unfold Trash.Committed.evaluate
  exact Reads.fr.bindEnd fun _ _ => Reads.pure trivial

/-- The fixed evaluations (`plonk/verifier.rs:395-412`): `fixedEvals` scalars; the ones filled in
    for simple selectors are not read. -/
theorem reads_fixedEvals (vk : VerifyingKey (Fr p) G) :
    Reads (Verifier.readFixedEvals vk.cs) (scalars (fixedEvals vk)) fun _ => True := by
  unfold Verifier.readFixedEvals
  refine Reads.guardWhen fun _ => (Reads.frN _).bindEnd fun _ _ => ?_
  refine Reads.bind₀ (Q₁ := fun _ => True) ?_ fun _ _ => Reads.pure trivial
  refine Reads.kinds (Reads.foldlM (I := fun _ _ => True) _ (k := fun _ => []) trivial
    fun _ q acc _ _ => ?_) (by simp)
  split
  · exact Reads.lift fun _ _ => trivial
  · exact Reads.pure trivial

/-- `List.Forall₂` through functions on both sides is an equality of the mapped lists. -/
theorem forall₂_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} {l : List α} {l' : List β}
    (h : List.Forall₂ (fun a b => g b = f a) l l') : l'.map g = l.map f := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, h, ih]

/-- **The evaluations** (`plonk/verifier.rs:283-439`): on success the verifier has read the
    quotient limbs, then the evaluations of `evalReads`; and the result has the sizes of
    `AlgebraShape`. The hypotheses on the arguments are those `reads_parseTrace` gives. -/
theorem reads_readAlgebra (c : G1Codec G) (F : Features) (vk : VerifyingKey (Fr p) G)
    (tr : VerifierTrace (Fr p) G) (htr : TraceShape vk tr) (inst : Array (Array (Array (Fr p))))
    (h1 : inst.size = 1) :
    Reads (Verifier.readAlgebra c F vk tr.permutations tr.lookups tr.trashcans
        (committedColumns F) inst.size inst)
      (points (quotientLimbs vk F) ++ evalReads vk F)
      (AlgebraShape vk (committedColumns F)) := by
  have hinst : inst.toList.length = 1 := by simpa using h1
  unfold Verifier.readAlgebra evalReads
  simp only [List.append_assoc]
  -- (1) the quotient limbs, the challenge, the window of rotations
  refine (Reads.g1N c _).bind fun _ _ => Reads.squeeze.bind₀ fun x _ => ?_
  refine Reads.bind₀ (Q₁ := fun _ => True) (Reads.lift fun _ _ => trivial) fun absMin _ => ?_
  -- (2) the instance evaluations: those of a committed column are read
  refine Reads.bind (Q₁ := fun l : List (List (Fr p)) => l.length = 1) ?_ fun ie hie => ?_
  · refine Reads.imp (Reads.mapM (R := fun _ _ => True) inst.toList
      (k := fun _ => scalars (committedInstanceEvals vk F)) fun row _ => ?_) ?_
        fun l h => h.length_eq.symm.trans hinst
    · refine Reads.imp (Reads.mapM (R := fun _ _ => True) vk.cs.instanceQueries.toList
        (k := fun q => if q.1.index < committedColumns F then [.fr] else []) fun q _ => ?_)
          (flatMap_ite _ _ _) fun _ _ => trivial
      split
      · exact Reads.fr
      · split
        · exact Reads.throw
        · exact Reads.guard' fun _ => Reads.lift fun _ _ => trivial
    · obtain ⟨row, hrow⟩ := List.length_eq_one_iff.mp hinst
      simp [hrow]
  -- (3) the advice evaluations
  refine Reads.bind (Q₁ := fun l : List (Array (Fr p)) => l.length = 1) ?_ fun ae hae => ?_
  · rw [h1]
    exact Reads.imp (Reads.mapM (R := fun _ _ => True) (List.range 1)
      (k := fun _ => scalars vk.cs.adviceQueries.size) fun _ _ =>
        (Reads.frN _).imp rfl fun _ _ => trivial) (by simp [List.range_succ])
          fun l h => by simpa using h.length_eq.symm
  -- (4) the fixed columns and the permutation polynomials
  refine (reads_fixedEvals vk).bind fun fe _ => ?_
  refine Reads.bind (Q₁ := fun e : Permutation.CommonEvaluated (Fr p) =>
    e.permutationEvals.size = vk.permutation.commitments.size) ?_ fun pc hpc => ?_
  · unfold Permutation.VerifyingKey.evaluate
    exact (Reads.frN _).bindEnd fun _ hs => Reads.pure hs
  -- (5) the permutation products, as many as the trace has
  refine Reads.bind (Q₁ := fun l : List (Permutation.Evaluated (Fr p) G) =>
    l.map (fun e => e.sets.size) = [permSets vk]) ?_ fun pe hpe => ?_
  · refine Reads.imp (Reads.mapM tr.permutations.toList fun pc _ => reads_permEvaluate pc) ?_
      fun l h => (forall₂_map_eq h).trans htr.perm
    have := congrArg (List.flatMap fun k => scalars (permEvals k)) htr.perm
    rw [List.flatMap_map] at this
    simpa using this
  -- (6) the lookups, each with as many helpers as the trace has
  refine Reads.bind (Q₁ := fun l : List (List (Logup.Evaluated (Fr p) G)) =>
    l.map (fun row => row.map fun e => (e.committed.helperPolys.size,
      e.evaluated.helperEvals.size)) = [(helperCounts vk).map fun n => (n, n)]) ?_
        fun le hle => ?_
  · refine Reads.imp (Reads.mapM (R := fun (row : Array (Logup.Committed G))
      (out : List (Logup.Evaluated (Fr p) G)) => out.map (fun e => (e.committed.helperPolys.size,
        e.evaluated.helperEvals.size)) = (row.toList.map fun c => c.helperPolys.size).map
          fun n => (n, n)) tr.lookups.toList
      (k := fun row => (row.toList.map fun c => c.helperPolys.size).flatMap
        fun n => scalars (n + 3)) fun row _ => ?_) ?_ fun l h => ?_
    · refine Reads.imp (Reads.mapM row.toList fun l _ => reads_logupEvaluate l)
        (by simp only [List.flatMap_map]) fun out h => ?_
      rw [List.map_map]
      exact forall₂_map_eq (h.imp fun a b hab => Prod.ext hab.1 hab.2)
    · have := congrArg (List.flatMap fun ns : List Nat => ns.flatMap
        fun n => scalars (n + 3)) htr.lookups
      rw [List.flatMap_map] at this
      simpa using this
    · have := congrArg (List.map fun ns : List Nat => ns.map fun n => (n, n)) htr.lookups
      rw [List.map_map] at this
      exact (forall₂_map_eq h).trans this
  -- (7) the trash arguments
  refine Reads.bindEnd (Q₁ := fun l : List (List (Trash.Evaluated (Fr p) G)) =>
    l.map List.length = [vk.cs.trashcans.size]) ?_ fun te hte => Reads.pure ?_
  · refine Reads.imp (Reads.mapM (R := fun (row : Array (Trash.Committed G))
      (out : List (Trash.Evaluated (Fr p) G)) => out.length = row.size) tr.trashcans.toList
        (k := fun row => scalars row.size) fun row _ => ?_) ?_
          fun l h => (forall₂_map_eq h).trans htr.trash
    · exact Reads.imp (Reads.mapM (R := fun _ _ => True) row.toList
        fun t _ => reads_trashEvaluate t) (by rw [flatMap_const, Array.length_toList])
          fun out h => by simpa using h.length_eq.symm
    · have := congrArg (List.flatMap scalars) htr.trash
      rw [List.flatMap_map] at this
      simpa using this
  -- (8) the record
  exact ⟨rfl, by simp [hie], by simp [hae], hpc, by simpa using hpe,
    by simpa [Function.comp_def] using hle, by simpa [Function.comp_def] using hte⟩

/-! ### The first half -/

variable {G₁ : Type} [Group G₁]

/-- **The first half of the verifier** (`prepareUpToAlgebra`), in the contract's shape: on success
    it has read exactly the points and evaluations of the schedule, up to the cut. -/
theorem reads_firstHalf [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] (c : G1Codec G₁)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) :
    Reads (prepareUpToAlgebra c F vk solCommitted (solInstances inst))
      (commitReads vk F ++ evalReads vk F)
      fun r => TraceShape vk r.1 ∧ AlgebraShape vk (committedColumns F) r.2 := by
  unfold prepareUpToAlgebra commitReads
  rw [List.append_assoc]
  refine (reads_parseTrace c F vk _ _ rfl).bind fun tr htr => Reads.guardWhen fun _ => ?_
  have hnb : (((if F.committedInstances = true then solCommitted
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)))[0]?.map
        (fun r => r.size)).getD 0 = committedColumns F := by
    unfold committedColumns
    split <;> rfl
  dsimp only
  rw [hnb]
  exact (reads_readAlgebra c F vk tr htr _ rfl).bindEnd fun alg halg => Reads.pure ⟨htr, halg⟩

end Midfall.Reference.Schedule
