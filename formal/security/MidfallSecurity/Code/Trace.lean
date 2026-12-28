import MidfallSecurity.Code.Safe
import Midfall.Proofs.Algebra.Stages.TranscriptStep

/-!
# Code.Trace: `parseTrace` never panics on a well-shaped key

## What this file is
Stage 1 of T10 (chapter `docs/security/J-code.md` §4): the first part of the Reference verifier,
`Verifier.parseTrace` (`plonk/verifier.rs:24-231`), raises no panic for any proof bytes, on a key
with `TraceKey`'s degree and chunk conditions. Its result has one row of advice commitments of
the key's width and the key's number of challenges, which the later stages use.

## What it is for
`Code/FirstHalf.lean` (stage 1 and 2 together), and through it `Code/NoPanic.lean`.

## Where it sits
Imports `Code/Safe.lean` and `TraceKey` (`Proofs/Algebra/Stages/TranscriptStep.lean`).

## The main declarations
* `scatterIndexed_size`: the advice and challenge vectors have the width they are built with.
* `TraceRows`: the two sizes the later stages need.
* `parseTrace_safe`: **`parseTrace` never panics**, and its trace has `TraceRows`.

## How to read it
The three panic sites `parseTrace` can reach are `plonk/logup.rs:237` and `:329` (a lookup that
cannot be cut into chunks, inside `chunkByDegree`) and `plonk/permutation/verifier.rs:45` (chunks
of zero columns, `csDegree - 2 = 0`). `TraceKey.chunks` and `TraceKey.degree` exclude them. Every
other step is a transcript operation (`Safe.read`, `Safe.readN`, `Safe.common`, `Safe.squeeze`),
a shape check that throws an ordinary error, or a pure computation.

## What it does not do
Nothing about which proofs parse. The sizes of the permutation, lookup and trash rows are the
main package's `TraceShape` (`reads_parseTrace`), not repeated here.

## Trust
No axiom.
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-- **`scatterIndexed n` has `n` entries**, whatever the pairs: a pair out of range is dropped and
    `List.set` keeps the length. -/
theorem scatterIndexed_size {α : Type} (n : Nat) (d : α) (pairs : List (Nat × α)) :
    (scatterIndexed n d pairs).size = n := by
  -- The fold keeps the length `n` of the list it starts from.
  unfold scatterIndexed
  suffices H : ∀ (l : List (Nat × α)) (acc : List α), acc.length = n →
      (l.foldl (fun acc e => if e.1 < n then acc.set e.1 e.2 else acc) acc).length = n by
    simpa using H pairs _ (List.length_replicate)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons e l ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      split <;> simp [h]

/-- **The two sizes of a parsed trace that the later stages need**: every row of advice
    commitments has one entry per advice column, and there is one challenge per declared
    challenge. -/
structure TraceRows (vk : VerifyingKey (Fr p) G) (tr : VerifierTrace (Fr p) G) : Prop where
  /-- One advice commitment per advice column, in every row. -/
  advice : ∀ row ∈ tr.adviceCommitments.toList, row.size = vk.cs.numAdviceColumns
  /-- One challenge per declared challenge. -/
  challenges : tr.challenges.size = vk.cs.numChallenges

/-- **`parseTrace` never panics on a key with `TraceKey`'s degree and chunk conditions.**

    In words: for every transcript state, every committed-instance and instance argument, the
    port of `parse_trace` either succeeds with a trace whose advice rows and challenges have the
    key's sizes (`TraceRows`), or fails with an ordinary error (a short or malformed proof, or a
    shape check on the instances).

    Hypotheses: `hdeg : 3 ≤ vk.csDegree` and `hchunks` (every lookup can be cut into chunks),
    the fields `degree` and `chunks` of `TraceKey`.

    Proof strategy: follow the do-block statement by statement, as `reads_parseTrace` does:
    three shape checks (ordinary errors), the absorbs, the phase loop (reads and squeezes), the
    advice rows (`scatterIndexed_size`), the multiplicities (`chunkByDegree` succeeds by
    `hchunks`), the products (`readProductCommitments`'s check passes by `hdeg`), the lookups'
    helpers, the trash commitments, the squeezes. -/
theorem parseTrace_safe [One G] (c : G1Codec G) (F : Features) (vk : VerifyingKey (Fr p) G)
    (hdeg : 3 ≤ vk.csDegree)
    (hchunks : ∀ l ∈ vk.cs.lookups.toList, ∃ ch, l.chunkByDegree vk.csDegree = .ok ch)
    (committed : Array (Array G)) (inst : Array (Array (Array (Fr p)))) :
    Safe (fun _ => False) (parseTrace c F vk committed inst) (TraceRows vk) := by
  unfold parseTrace
  refine Safe.guardWhen fun _ => Safe.guardWhen fun _ => Safe.guardWhen fun _ => ?_
  -- (1) absorb the key, the committed instance and the public inputs
  refine Safe.bind (Q₁ := fun _ => True)
    (by unfold VerifyingKey.hashInto; exact Safe.common _ _) fun _ _ => ?_
  refine Safe.bind (Q₁ := fun _ => True) (Safe.forIn (I := fun _ => True) _ trivial
    fun row _ _ _ => (Safe.forInArray (I := fun _ => True) row trivial fun com _ _ _ =>
      (Safe.common _ com).bind fun _ _ => Safe.pure' trivial).bind fun _ _ =>
        Safe.pure' trivial) fun _ _ => ?_
  refine Safe.bind (Q₁ := fun _ => True) (Safe.forIn (I := fun _ => True) _ trivial
    fun row _ _ _ => (Safe.forInArray (I := fun _ => True) row trivial fun col _ _ _ =>
      (Safe.common _ _).bind fun _ _ => (Safe.forInArray (I := fun _ => True) col trivial
        fun v _ _ _ => (Safe.common _ v).bind fun _ _ => Safe.pure' trivial).bind fun _ _ =>
          Safe.pure' trivial).bind fun _ _ => Safe.pure' trivial) fun _ _ => ?_
  -- (2) the phase loop: reads and squeezes only
  refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
    fun ph st _ _ => ?_) fun st _ => ?_
  · refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
      fun k acc _ _ => (Safe.readN _ _).bind fun _ _ => Safe.pure' trivial) fun adv _ => ?_
    refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
      fun e acc _ _ => ?_) fun chals _ => Safe.pure' trivial
    split
    · exact Safe.squeeze.bind fun _ _ => Safe.pure' trivial
    · exact Safe.pure' trivial
  obtain ⟨advPairs, chalPairs⟩ := st
  -- (3) the advice rows have the key's width
  refine Safe.bind (Q₁ := fun adv : Array (Array G) =>
      ∀ row ∈ adv.toList, row.size = vk.cs.numAdviceColumns)
    (Safe.foldlM' (I := fun acc : Array (Array G) =>
      ∀ row ∈ acc.toList, row.size = vk.cs.numAdviceColumns) _ (by simp)
      fun pairs acc _ hacc => Safe.pure' ?_) fun adv hadv => ?_
  · intro row hrow
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hrow
    rcases hrow with hrow | rfl
    · exact hacc row hrow
    · exact scatterIndexed_size _ _ _
  refine Safe.squeeze.bind fun theta _ => ?_
  -- (4) the multiplicities: every lookup can be cut into chunks
  refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
    fun _ acc _ _ => ?_) fun rows _ => ?_
  · refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
      fun l acc' hl _ => ?_) fun row _ => Safe.pure' trivial
    obtain ⟨ch, hch⟩ := hchunks l hl
    refine Safe.bind (Q₁ := fun _ => True) (Safe.lift (by rw [hch]; trivial)) fun chunked _ => ?_
    refine Safe.bind (Q₁ := fun _ => True) ?_ fun m _ => Safe.pure' trivial
    unfold Logup.readMultiplicities
    exact (Safe.read _).bind fun _ _ => Safe.pure' trivial
  refine Safe.squeeze.bind fun beta _ => Safe.squeeze.bind fun gamma _ => ?_
  -- (5) the permutation products: the chunks have at least one column
  refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
    fun _ acc _ _ => ?_) fun perms _ => ?_
  · refine Safe.bind (Q₁ := fun _ => True) ?_ fun pc _ => Safe.pure' trivial
    unfold Permutation.readProductCommitments
    dsimp only
    split
    · exact (Safe.readN _ _).bind fun _ _ => Safe.pure' trivial
    · rename_i h; exact absurd (by omega) h
  -- (6) the lookups' helpers and accumulators
  refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
    fun row acc _ _ => ?_) fun lookups _ => ?_
  · refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
      fun e acc' _ _ => ?_) fun out _ => Safe.pure' trivial
    refine Safe.bind (Q₁ := fun _ => True) ?_ fun c _ => Safe.pure' trivial
    unfold Logup.CommittedMultiplicities.readCommitment
    exact (Safe.readN _ _).bind fun _ _ => (Safe.read _).bind fun _ _ => Safe.pure' trivial
  refine Safe.squeeze.bind fun trash _ => ?_
  -- (7) the trash commitments
  refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
    fun _ acc _ _ => ?_) fun trashcans _ => ?_
  · refine Safe.bind (Q₁ := fun _ => True) (Safe.foldlM' (I := fun _ => True) _ trivial
      fun t acc' _ _ => ?_) fun row _ => Safe.pure' trivial
    refine Safe.bind (Q₁ := fun _ => True) ?_ fun c _ => Safe.pure' trivial
    unfold Trash.readCommitted
    exact (Safe.read _).bind fun _ _ => Safe.pure' trivial
  -- (8) the last challenge, and the trace
  exact Safe.squeeze.bind fun y _ => Safe.pure' ⟨hadv, scatterIndexed_size _ _ _⟩

end Midfall.Security.Code
