import Midfall.Proofs.Algebra.Stages.Quotient.LookupChunk
import Midfall.Proofs.Algebra.Stages.Quotient.LookupEnds

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Lookup: one lookup

## Purpose
The block of one lookup argument adds the identities of this lookup, in the Reference's order. With
`lkRels` and `lk_sizes` it gives the whole lookup body (`lookupBody_folds`, `Families.lean`). Layer:
algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `lkChunks_adds`: the blocks of the chunks add the chunks' identities.
* `lookup_adds`: **the block of one lookup adds its identities.**

## Proof strategy
The chunks by induction, together with their plans, their helpers' words and their helpers'
evaluations; then the three parts in a row (`Adds.then`). Every part keeps the variables of
the body, so the braces around them forget nothing.

## Assumptions
None.

## Not covered
The parts themselves: `LookupChunk.lean`, `LookupEnds.lean`.

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`lookupPC`); Rust `src/lowering/quotient.rs:1577-1751` of
`proofs/solidity-verifier`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

section Lookup
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {F : Folding}
  {vk : VerifyingKey (Fr r) G} {pp : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- What the emitters are given: the addresses, and the way to fold. -/
local notation "natP" => famPlan p F

/-- The definition of `q_pow5` that belongs to the way to fold. -/
local notation "q5" => F.pow5PF p.quotientMap.toMainMap

/-- **The chunks of a lookup add their identities**, in order, for both ways to fold.

    In words: `cas` are chunks of the key and `cs` their plans; `ws` are the words of the helpers
    and `hs` their evaluations. Then the blocks of the pairs `(cs, ws)`, numbered from `k` on, add
    the identities of the pairs `(cas, hs)`, as identities `i + k`, `i + k + 1`, …. Both sides pair
    with `zip`; the lists of helpers have the same length, so both stop at the same place. -/
theorem lkChunks_adds (S : QCommon p vk pp ls ts) {V0 : Vars} (hr : look V0 "r" = some rW)
    (hy : FoldScope F rd.y V0) {M i : Nat} {cas : List (Array (Array (Expression (Fr r))))}
    {cs : List (List (List NExpr))} (hc : List.Forall₂ (fun ca c =>
      ca.toList.mapM (lowerAll vk.cs p.qWords) = .ok c) cas cs) :
    ∀ (k : Nat) (ws : List EvalWord) (hs : List (Fr r)), ws.length = hs.length →
    (∀ σ, inputs σ → ws.map (wordOf p σ) = hs.map wd) →
    (∀ c ∈ cs, c ≠ []) → (∀ c ∈ cs, c.length ≤ M) → Fits F (i + k + (cs.zip ws).length) →
    HelpersIn C q5 (((cs.zip ws).zipIdx k).map fun c => lkChunkPC natP M c.1.1 c.1.2 (i + c.2)) →
    Folds F rd.y (fun k => stackPW (3 * M) k ∨ numerW k) inputs (fun _ => True) (i + k)
      ((cas.zip hs).map fun c => c.2 * (densT vals c.1).prod - othersSum (densT vals c.1))
      (· = lkHead natP M vals ++ V0) (· = lkHead natP M vals ++ V0)
      (semL C env ω (toACodeL (((cs.zip ws).zipIdx k).map fun c =>
        lkChunkPC natP M c.1.1 c.1.2 (i + c.2)))) := by
  -- Strategy: induction on the chunks; one chunk is `lkChunk_adds`, and the next one has the next
  -- number.
  induction hc with
  | nil => intro k ws hs _ _ _ _ _ _; exact Adds.nil C env ω
  | @cons ca c cas cs h1 h2 ih =>
    rintro k (_ | ⟨w, ws⟩) (_ | ⟨h, hs⟩) hl hw hne hM hn hh
    · exact Adds.nil C env ω
    · simp at hl
    · simp at hl
    · obtain ⟨n1, n2⟩ := List.forall_mem_cons.1 hne
      obtain ⟨m1, m2⟩ := List.forall_mem_cons.1 hM
      rw [List.zip_cons_cons, List.length_cons] at hn
      simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons] at hh ⊢
      have a1 := lkChunk_adds (env := env) (ω := ω) S hr hy h1 n1 m1
        (fun σ hi => (List.cons.inj (hw σ hi)).1) (hn.le (by omega))
        (hh.single (List.mem_cons_self ..))
      have a2 := ih (k + 1) ws hs (by simpa using hl) (fun σ hi => (List.cons.inj (hw σ hi)).2) n2
        m2 (hn.le (by omega)) (HelpersIn.right (a := [_]) hh)
      have a3 := a1.then a2 (quotIn_scratch _)
      rw [← semL_seqM] at a3
      exact a3

/-- **The block of one lookup adds its identities**, in the Reference's order, for both ways to
    fold.

    In words: for a planned lookup `l` that is the lookup `la` of the key with the evaluations `ev`,
    the block adds the identities `lookupVals`: the boundary, one for each chunk, the step of the
    running sum; the first has the number `l.first`. It ends with the variables it started with, and
    changes only the three tables and the main accumulator.

    Hypotheses: `hr`, `hy`: `r` is the modulus, and the fold finds the challenge; `hs`: the tables
    have room for every chunk; `hl`: the relation of `lkRels`; `hn`: there is room for the
    identities; `hh`: the helpers that the lines call are declared.

    What it does not say: that these values are the Reference's. They are when no factor is 0
    (`lookup_ok`, `Stages/QuotientV/Lookup.lean`).

    Used by `lookupBody_folds` (`Families.lean`). -/
theorem lookup_adds (S : QCommon p vk pp ls ts) {V0 : Vars} (hr : look V0 "r" = some rW)
    (hy : FoldScope F rd.y V0) {M : Nat} {l : LookupPlan} {la : LogupChunkedArgument (Fr r)}
    {ev : Logup.Evals (Fr r)} (hl : ∀ σ, inputs σ → LkRel p vk.cs l la ev σ)
    (hs : ∀ c ∈ l.chunks, c.length ≤ M) (hn : Fits F (l.first + (lookupVals vals ev la).length))
    (hh : HelpersIn C q5 [lookupPC natP M l]) :
    Folds F rd.y (fun k => stackPW (3 * M) k ∨ numerW k) inputs (fun _ => True) l.first
      (lookupVals vals ev la)
      (· = lkHead natP M vals ++ V0) (· = lkHead natP M vals ++ V0)
      (semL C env ω (toACodeL [lookupPC natP M l])) := by
  -- Strategy: the three parts in a row, then the braces. The plan's relation holds in every store
  -- with the inputs; its part about the plan alone is taken from the store at hand.
  intro x V σ hV hi ha
  have L := hl σ hi
  have hh := HelpersIn.block hh
  -- the plan has as many pairs of a chunk and a helper as the key
  have hp : ((la.inputExpressionChunks.toList.zip ev.helperEvals.toList).map fun c =>
      c.2 * (densT vals c.1).prod - othersSum (densT vals c.1)).length =
        (l.chunks.zip l.hs).length := by
    simp only [List.length_map, List.length_zip]
    rw [(mapM_ok L.chunks).length_eq, show ev.helperEvals.toList.length = l.hs.length by
      simpa using (congrArg List.length L.hs).symm]
  have hlen : (lookupVals vals ev la).length = 1 + (l.chunks.zip l.hs).length + 1 := by
    rw [← hp]; simp [lookupVals]; omega
  rw [hlen] at hn
  obtain ⟨b1, b3⟩ := lkEnds_adds (env := env) (ω := ω) S hr hy (M := M) hl (hn.le (by omega))
    (hh.single (by simp))
  have b2 := lkChunks_adds (env := env) (ω := ω) S hr hy (i := l.first + 1) (mapM_ok L.chunks) 0
    l.hs ev.helperEvals.toList (by simpa using congrArg List.length L.hs) (fun τ h => (hl τ h).hs)
    L.nonempty hs (hn.le (by omega)) (HelpersIn.right (a := [_]) (HelpersIn.left (b := [_]) hh))
  have hst := quotIn_scratch (p := p) (rd := rd) (lg := lg) (3 * M)
  have w1 : ∀ k, numerW k → stackPW (3 * M) k ∨ numerW k := fun _ => .inr
  have b := ((b1.mono w1 (fun _ h => h) (fun _ h => h) fun _ h => h).then
    (b2.then (Folds.at (b3.mono w1 (fun _ h => h) (fun _ h => h) fun _ h => h)
      (.of_eq (by rw [hp]))) hst) hst) x V σ hV hi ha
  obtain ⟨V', σ', e, ⟨h1, -, h2⟩, h3⟩ := b
  refine ⟨V', σ', ?_, ⟨h1, trivial, ?_⟩, h3⟩
  · have e1 : toACodeL [lookupPC natP M l] = [.block (toACodeL [lkBoundaryPC natP l] ++
        (toACodeL ((l.chunks.zip l.hs).zipIdx.map fun c =>
          lkChunkPC natP M c.1.1 c.1.2 (l.first + 1 + c.2)) ++ toACodeL [lkAccPC natP l]))] := by
      rw [← toACodeL_append, ← toACodeL_append]; rfl
    rw [e1, semL_single, ACode.sem, semL_seqM, semL_seqM, e, h1, hV]
    simp [blockRes, restoreV]
  · rw [lookupVals, List.append_assoc]
    exact h2

end Lookup

end Midfall.Proofs.Algebra.Stages
