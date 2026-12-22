import Corpus
import ToyPairing
import Conformance.Bundle
import Midfall.Proofs.Algebra.Schedule.Codec

/-!
# ScheduleMain: the read schedule against recorded circuits and recorded proofs

## Purpose
Tests `Midfall/Gen/Plan/Schedule.lean`, and by evaluation the three facts proved about it in
`Midfall/Proofs/Algebra/Schedule/`.

    lake build midfall-schedule
    .lake/build/bin/midfall-schedule corpus/pin-outputs corpus/conformance/poseidon \
      corpus/conformance/poseidon-testsrs

## Main definitions
* `countChecks`: for each recorded circuit, the counts of the schedule against
  `proof_evaluation_counts.json`, and its length in the contract's byte form against the proof
  length the recorded verifier requires.
* `runChecks`: for each recorded circuit, the whole verifier run over `ToyPairing` on pseudo-random
  messages of the scheduled kinds: facts 1, 2 and 3 as computations, and the rejection of a list
  that is one scalar too long or too short.
* `rotationChecks`: the condition `PointSetsFixed` taken apart into conditions on rotations and `ω`.
* `disagreeChecks`: the one recorded circuit whose key violates `CountsAgree`; the verifier panics
  on every proof of it.
* `zeroCheck`: a key that violates `PointSetsFixed`, on which the verifier really reads another
  list of kinds when the evaluation challenge is 0.
* `mergeChecks`: the counterexample of `not_schedWire_mergeCodec` on a recorded key: a list with a
  point that the codec of `Midfall/Proofs/Algebra/Schedule/Codec.lean` loses.
* `bundleChecks`: a proof made by the Rust prover: the kinds the Rust verifier recorded, and the
  Lean parser over the real point codec.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Corpus` and `ToyPairing`.

## References
docs/SPEC.md §13.5; `corpus/pin-outputs/MANIFEST.md`; `corpus/conformance/README.md`.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Lowering Midfall.Reference
open Midfall.Conformance (parseInstances)

/-- A named check. -/
abbrev Check := String × Bool

/-- The bytes a slot occupies in the contract's calldata. -/
def contractWidth : WireSlot → Nat
  | .g1 => g1EipWidth
  | .fr => 32

/-- The hexadecimal number between `pre` and `post` in a text. -/
def hexBetween (s pre post : String) : Option Nat :=
  ((s.splitOn post).head?.bind fun a => (a.splitOn pre).getLast?).bind fun h =>
    h.toList.foldl (fun acc c => acc.bind fun n =>
      if c.isDigit then some (n * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c ∧ c ≤ 'f' then some (n * 16 + (c.toNat - 'a'.toNat + 10)) else none) (some 0)

/-- The counts of the schedule against the recorded ones. -/
def countChecks (c : Case) (counts : JValue) : Except String (List Check) := do
  let vk := c.input.vk
  let F := Features.of c.input.render
  let n (k : String) := jNat counts k
  let s := schedule vk F
  let plan := schedulePlan vk F
  return [
    ("committed instance", Schedule.committedInstanceEvals vk F == (← n "committed_instance")),
    ("advice", vk.cs.adviceQueries.size == (← n "advice")),
    ("fixed", Schedule.openedFixedQueries vk == (← n "fixed")),
    ("permutation common", vk.permutation.commitments.size == (← n "permutation_common")),
    ("permutation sets", Schedule.permSets vk == (← n "permutation_sets")),
    ("permutation product",
      Schedule.permEvals (Schedule.permSets vk) == (← n "permutation_product")),
    ("lookup", ((Schedule.helperCounts vk).map (· + 3)).sum ==
      (← n "lookup_multiplicity") + (← n "lookup_helper") + (← n "lookup_accumulator")),
    ("trash", vk.cs.trashcans.size == (← n "trash")),
    ("no dummy queries", (← n "dummy") == 0),
    ("evaluations", plan.numEvals == (← n "committed_instance") + (← n "advice") +
      (← n "fixed") + (← n "permutation_common") + (← n "permutation_product") +
      (← n "lookup_multiplicity") + (← n "lookup_helper") + (← n "lookup_accumulator") +
      (← n "trash")),
    ("printed proof length", hexBetween c.verifier "eq(0x" ", calldataload(PROOF_LEN_CPTR)" ==
      some plan.repackedLen),
    ("printed point sets",
      let q := (c.verifier.splitOn "mstore(Q_EVAL_CPTR_MPTR, proof_cptr)").getD 1 ""
      hexBetween q "let end := add(proof_cptr, 0x" ") }" == some (32 * plan.numPointSets)),
    ("the plan's length", plan.repackedLen == (plan.slots.map contractWidth).sum),
    ("CountsAgree is exact", decide (CountsAgree vk F) == (plan.slots == s)),
    ("cut", scheduleCut vk F == Schedule.prefixCount vk F + Schedule.evalCount vk F),
    ("PointSetsFixed", decide (PointSetsFixed vk F))]

/-- Pseudo-random messages of the given kinds. -/
def randomMsgs (seed : Nat) (K : List WireSlot) : List (Msg (Fr r) Toy) :=
  K.zipIdx.map fun (k, i) =>
    let z : Fr r := frOfDigest (keccak256 (natToBytesBE (seed * 1000000 + i) 32))
    match k with
    | .g1 => .g1 (.ofAdd z)
    | .fr => .fr z

/-- Two message lists have the same kinds and the same wire bytes. -/
def sameMsgs (a b : List (Msg (Fr r) Toy)) : Bool :=
  a.map Msg.slot == b.map Msg.slot && msgsWire toyEnv a == msgsWire toyEnv b

/-- Whether the message-level run succeeds. -/
def runs (H : Hash) (F : Features) (vk : VerifyingKey (Fr r) Toy) (inst : Array (Fr r))
    (ms : List (Msg (Fr r) Toy)) : Bool :=
  match prepareMsgs (Gₜ := Toy) toyEnv H F vk inst ms with
  | .ok _ => true
  | .error _ => false

/-- A key over the toy group: a commitment is the hash of its encoding. -/
def toyKey (vk : VerifyingKey (Fr r) Bytes) : VerifyingKey (Fr r) Toy :=
  vk.mapG fun b => .ofAdd (frOfDigest (keccak256 b))

/-- `n` public inputs. -/
def publicInputs (n : Nat) : Array (Fr r) := (Array.range n).map fun i => (i * i + 7 : Nat)

/-- The rotations at which the slot `c` is opened, without repetition. -/
def rotationsOf (q : List Schedule.QueryShape) (c : Option CommitSlot) : List Int :=
  ((q.filter (·.1 == c)).map (·.2.int)).eraseDups

/-- `PointSetsFixed` in other words, each part checked by itself: all queries have one rotation, or
    some commitment is opened at two; `ω` has order `n = 2^k`; different rotations stay different
    modulo `n`. `PointSetsFixed` is a consequence of the first two and the last; the proof does not
    use them, because it takes the number of sets from the verifier's own grouping. -/
def rotationChecks (I : GenInput) : List Check × String :=
  let vk := I.vk
  let q := Schedule.queryShape vk (Features.of I.render)
  let all := (q.map (·.2.int)).eraseDups
  let one := all.length == 1
  let twice := q.any fun s => (rotationsOf q s.1).length ≥ 2
  let n := vk.domain.n
  ([("one rotation, or a commitment opened at two", one || twice),
    ("the order of ω", n == 2 ^ vk.domain.k && n != 0 && powVartime vk.domain.omega n == 1 &&
      (n == 1 || powVartime vk.domain.omega (n / 2) != 1)),
    ("the rotations are distinct modulo n",
      all.all fun i => all.all fun j => i == j || (i - j) % (n : Int) != 0)],
   s!"rotations {all}{if one then "" else if twice then ", one commitment at two or more"
     else ", no commitment at two"}")

/-- A key outside `CountsAgree` (`ethereum-signature`: six fixed columns are opened at two rows).
    The verifier reads fewer evaluations than the prover writes and than the contract reads, and
    panics on both kinds of proof. -/
def disagreeChecks (I : GenInput) : List Check :=
  let vk := toyKey I.vk
  let F := Features.of I.render
  let plan := schedulePlan vk F
  let panics (K : List WireSlot) :=
    match prepareMsgs (Gₜ := Toy) toyEnv keccak256 F vk (publicInputs I.ni) (randomMsgs 1 K) with
    | .error (.panic site) => site == "proofs/src/plonk/verifier.rs:410"
    | _ => false
  [("fewer evaluations than the contract", Schedule.evalCount vk F < plan.numEvals),
   ("the verifier panics on its own schedule", panics (schedule vk F)),
   ("the verifier panics on the contract's schedule", panics plan.slots)]

/-- The three facts on one key, by running the verifier. -/
def runChecks (I : GenInput) : List Check :=
  let vk := toyKey I.vk
  let F := Features.of I.render
  let inst := publicInputs I.ni
  let K := schedule vk F
  let ms := randomMsgs 1 K
  let π := msgsWire toyEnv ms
  let read := readMsgs (Gₜ := Toy) toyEnv keccak256 F vk inst π
  let runWith (ms : List (Msg (Fr r) Toy)) := runs keccak256 F vk inst ms
  let first := match runUpToAlgebra toyEnv keccak256 F vk inst π with
    | .ok (_, t) => t.log.toList.mapM (logDispatch toyEnv)
    | .error _ => none
  [("same schedule for the encoded key", schedule I.vk F == K),
   ("the run succeeds", runWith ms),
   ("SchedRead", (read.map fun a => a.map Msg.slot) == some K),
   ("SchedWire", (read.map (sameMsgs ms)) == some true),
   ("SchedPrefix", (first.map (sameMsgs (ms.take (scheduleCut vk F)))) == some true),
   ("one scalar more is refused", !runWith (ms ++ [.fr 5])),
   ("one evaluation less is refused", !runWith (ms.eraseIdx (scheduleCut vk F - 1)))]

/-- `shape-1` has no permutation argument, no lookup and no rotation. With one advice query moved
    to the next row its key violates `PointSetsFixed`: there are two point sets at every challenge
    but 0, and one at 0. For a hash that gives 0 when `x` is squeezed, the verifier reads a proof
    with one point-set scalar to its end. -/
def zeroCheck (I : GenInput) : List Check :=
  let qs := I.vk.cs.adviceQueries
  let key := { I.vk with cs := { I.vk.cs with
    adviceQueries := qs.modify 0 fun q => (q.1, .next) } }
  let vk := toyKey key
  let F := Features.of I.render
  let inst := publicInputs I.ni
  -- the state hashed for `x`: the previous digest and the quotient limbs
  let size := 32 + g1EipWidth * Schedule.quotientLimbs vk F
  let H : Hash := fun b => if b.size == size then 0 else keccak256 b
  let short := Schedule.commitReads vk F ++ Schedule.evalReads vk F ++ Schedule.openReads 1
  let π := msgsWire toyEnv (randomMsgs 1 short)
  let read := readMsgs (Gₜ := Toy) toyEnv H F vk inst π
  [("two point sets", Schedule.pointSetCount vk F == 2),
   ("the condition fails", !decide (PointSetsFixed vk F)),
   ("with x = 0 other kinds are read",
      (read.map fun a => a.map Msg.slot) == some short && short != schedule vk F),
   ("with x ≠ 0 the scheduled kinds are read",
      runs keccak256 F vk inst (randomMsgs 1 (schedule vk F)))]

/-- The second schedule fact fails for a codec that satisfies all codec laws but one and loses a point:
    the hypotheses of `not_schedWire_mergeCodec` hold for this list, so that theorem is not empty.
    The first message is the lost point; the bytes carry the identity in its place. -/
def mergeChecks (I : GenInput) : List Check :=
  let vk := toyKey I.vk
  let F := Features.of I.render
  let inst := publicInputs I.ni
  let lost : Toy := .ofAdd 12345
  let E : VerifierEnv r Toy Toy Toy :=
    { toyEnv with g1 := Reference.Schedule.mergeCodec toyCodec 1 lost }
  let ms := .g1 lost :: (randomMsgs 1 (schedule vk F)).drop 1
  let read := readMsgs (Gₜ := Toy) E keccak256 F vk inst (msgsWire E ms)
  [("the list has the scheduled kinds", ms.map Msg.slot == schedule vk F),
   ("the run succeeds", match prepareMsgs (Gₜ := Toy) E keccak256 F vk inst ms with
     | .ok _ => true | .error _ => false),
   ("the verifier reads the identity instead",
     (read.map (sameMsgs (.g1 1 :: ms.drop 1))) == some true),
   ("so it does not read the list", (read.map (sameMsgs ms)) == some false)]

/-- A proof of the Rust prover (`corpus/conformance/<bundle>`). -/
def bundleChecks (vk cs inst trace : JValue) (proof : Bytes) : Except String (List Check) := do
  let raw ← readKey vk cs
  let c := Instances.g1AffineCodec
  let some fixed := raw.fixedCommitments.toList.mapM c.ofEip? | .error "fixed commitments"
  let some perm := raw.permutation.commitments.toList.mapM c.ofEip? | .error "permutation"
  let key : VerifyingKey (Fr r) Instances.G1Affine :=
    { domain := raw.domain, fixedCommitments := fixed.toArray, permutation := ⟨perm.toArray⟩
      cs := raw.cs, csDegree := raw.csDegree, transcriptRepr := raw.transcriptRepr }
  let F := Features.solidity
  let K := schedule key F
  let (committed, cols) ← parseInstances inst
  let some committed := committed.mapM fun row => row.mapM c.ofCompressed?
    | .error "committed instances"
  let cols := cols.map fun col => col.map fun b => ((bytesToNatBE b : ℕ) : Fr r)
  let events ← (← jArray trace "transcript_log").filterMapM fun e => do
    match ← jString e "kind" with
    | "read" => return some ((← jString e "wire_hex").length / 2)
    | _ => return none
  let width : WireSlot → Nat | .g1 => 48 | .fr => 32
  let first : TranscriptM (VerifierTrace (Fr r) Instances.G1Affine × _) := do
    let tr ← @parseTrace r _ _ ⟨⟨true, 0, 0⟩⟩ c F key committed #[cols]
    let alg ← Verifier.readAlgebra c F key tr.permutations tr.lookups tr.trashcans
      1 1 #[cols]
    return (tr, alg)
  let runOk : Option (List Nat × Nat × Nat) := match first.run (Transcript.initFromBytes proof) with
    | .error _ => none
    | .ok ((tr, alg), t) =>
        match Verifier.linearize frDelta key tr.adviceCommitments committed tr.y tr.beta tr.gamma
          tr.theta tr.trashChallenge tr.challenges alg with
        | .error _ => none
        | .ok qs =>
            match constructIntermediateSets (@CommitmentReference.beq _ _ _
              ⟨fun a b => c.toEip a == c.toEip b⟩) qs with
            | .error _ => none
            | .ok (_, sets) => some (t.log.toList.map (·.1), t.pos, sets.size)
  return [
    ("the kinds the Rust verifier read", events.toList == K.map width),
    ("the proof's length", proof.size == (K.map width).sum),
    ("the Lean parser reads the first part",
      (runOk.map (·.1)) == some ((K.take (scheduleCut key F)).map width)),
    ("and leaves the opening proof", (runOk.map fun o => proof.size - o.2.1) ==
      some ((K.drop (scheduleCut key F)).map width).sum),
    ("the point sets of the real queries",
      (runOk.map (·.2.2)) == some (Schedule.pointSetCount key F))]

/-- Print the failures of a list of checks; how many there are. -/
def report (name : String) (cs : List Check) : IO Nat := do
  let wrong := cs.filter (!·.2)
  IO.println s!"{name}: {cs.length} checks{
    if wrong.isEmpty then " hold" else s!": FAIL {wrong.map (·.1)}"}"
  return wrong.length

end Midfall.Corpus

open Midfall Midfall.Corpus in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  let root :: bundles := args
    | IO.eprintln "usage: midfall-schedule <corpus/pin-outputs> <bundle> …"; return 2
  let mut bad := 0
  let mut read := 0
  let mut disagree : Array String := #[]
  for d in (← System.FilePath.readDir root).qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "vk.json").pathExists do continue
    match ← Case.read d.path with
    | .error e =>
        IO.println s!"{d.fileName}: {if e.startsWith "outside" then "skipped" else "FAIL"}, {e}"
        unless e.startsWith "outside" do bad := bad + 1
    | .ok c =>
        read := read + 1
        let counts := jParse (← IO.FS.readFile (d.path / "proof_evaluation_counts.json"))
        match counts.bind (countChecks c) with
        | .error e => IO.println s!"{c.name}: FAIL {e}"; bad := bad + 1
        | .ok cs =>
            let F := Halo2.Features.of c.input.render
            let vk := c.input.vk
            let (rot, text) := rotationChecks c.input
            bad := bad + (← report s!"{c.name}: {Reference.Schedule.prefixCount vk F} points, {
              Reference.Schedule.evalCount vk F} evaluations, {
              Reference.Schedule.pointSetCount vk F} point sets, {text}" (cs ++ rot ++
                if Reference.CountsAgree vk F then runChecks c.input
                else disagreeChecks c.input))
            unless Reference.CountsAgree vk F do disagree := disagree.push c.name
        if c.name == "shape-1-simple-selector-current-row-fixed-scale" then
          bad := bad + (← report "a key outside the condition" (zeroCheck c.input))
          bad := bad + (← report "a codec that loses a point" (mergeChecks c.input))
  IO.println s!"keys outside CountsAgree: {disagree}"
  unless disagree == #["ethereum-signature"] do bad := bad + 1
  for b in bundles do
    let js (n : String) := do return jParse (← IO.FS.readFile (System.FilePath.mk b / n))
    let vk ← js "vk.json"
    let cs ← js "cs.json"
    let inst ← js "instances.json"
    let trace ← js "trace.json"
    let proof ← IO.FS.readBinFile (System.FilePath.mk b / "proof.bin")
    match (do bundleChecks (← vk) (← cs) (← inst) (← trace) proof) with
    | .error e => IO.println s!"{b}: FAIL {e}"; bad := bad + 1
    | .ok l => bad := bad + (← report s!"{b}: proof of {proof.size} bytes" l)
  IO.println s!"{read} circuits and {bundles.length} proofs read, {bad} failures"
  return if bad == 0 && read > 0 then 0 else 1
