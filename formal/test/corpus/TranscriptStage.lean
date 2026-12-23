import Corpus
import ToyPairing
import Conformance.Bundle
import Midfall.Proofs.Algebra.Stages.Transcript

/-!
# TranscriptStage: the typed transcript against the Reference verifier and a recorded proof

## Purpose
Tests `Midfall/Proofs/Algebra/Stages/Transcript.lean`: `transcriptT`, and the relation `FirstHalf`
as a computation.

    .lake/build/bin/midfall-stages transcript corpus/pin-outputs \
      corpus/conformance/poseidon-testsrs

## Main definitions
* `toyChecks`: for each recorded circuit with a plan, on pseudo-random messages of the scheduled
  kinds, over the toy group (`ToyPairing`): every field of the trace and of `AlgebraRead` from the
  Reference's first half is that of `traceOf` and `algebraOf`; the state after it is the typed
  sponge's; `x1` … `x4`, `f_com`, the `q` evaluations and `pi` of the Reference's opening argument
  are the reads'. Then lists of wrong kinds.
* `bundleChecks`: the proof made by the Rust prover: every challenge and every value read, against
  the names in `trace.json` (values recorded from the contract).

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Corpus` and `ToyPairing`. The point sets of the plan are those of the recorded key; no value of
the quotient's planner is used (its four sizes are 0 here, and the transcript does not depend on
them).

## References
`docs/STAGES.md` §3; `corpus/conformance/README.md`.
-/

set_option autoImplicit false

namespace Midfall.Corpus.TranscriptStage

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Lowering Midfall.Reference
open Midfall.Conformance Midfall.Proofs.Algebra.Stages
open Midfall.Gen (Plan ProtocolPlan)

deriving instance BEq for Permutation.Committed
deriving instance BEq for Permutation.CommonEvaluated
deriving instance BEq for Permutation.SetEvaluated
deriving instance BEq for Permutation.Evaluated
deriving instance BEq for Logup.Committed
deriving instance BEq for Logup.Evals
deriving instance BEq for Logup.Evaluated
deriving instance BEq for Trash.Committed
deriving instance BEq for Trash.Eval
deriving instance BEq for Trash.Evaluated
deriving instance BEq for OpenReads

/-- A named check. -/
abbrev Check := String × Bool

/-- Pseudo-random messages of the given kinds. -/
def randomMsgs (seed : Nat) (K : List WireSlot) : List (Msg (Fr r) Toy) :=
  K.zipIdx.map fun (k, i) =>
    let z : Fr r := frOfDigest (keccak256 (natToBytesBE (seed * 1000000 + i) 32))
    match k with
    | .g1 => .g1 (.ofAdd z)
    | .fr => .fr z

/-- A key over the toy group: a commitment is the hash of its encoding. -/
def toyKey (vk : VerifyingKey (Fr r) Bytes) : VerifyingKey (Fr r) Toy :=
  vk.mapG fun b => .ofAdd (frOfDigest (keccak256 b))

/-- `n` public inputs. -/
def publicInputs (n : Nat) : Array (Fr r) := (Array.range n).map fun i => (i * i + 7 : Nat)

/-- The fields of two traces. -/
def traceChecks (a b : VerifierTrace (Fr r) Toy) : List Check :=
  [("trace.advice", a.adviceCommitments == b.adviceCommitments),
   ("trace.lookups", a.lookups == b.lookups),
   ("trace.trashcans", a.trashcans == b.trashcans),
   ("trace.permutations", a.permutations == b.permutations),
   ("trace.challenges", a.challenges == b.challenges),
   ("trace.beta", a.beta == b.beta), ("trace.gamma", a.gamma == b.gamma),
   ("trace.theta", a.theta == b.theta), ("trace.trash", a.trashChallenge == b.trashChallenge),
   ("trace.y", a.y == b.y)]

/-- The fields of two `AlgebraRead`s. -/
def algebraChecks (a b : Verifier.AlgebraRead (Fr r) Toy) : List Check :=
  [("alg.nbCommitted", a.nbCommitted == b.nbCommitted),
   ("alg.limbs", a.quotientLimbComs == b.quotientLimbComs), ("alg.x", a.x == b.x),
   ("alg.splitting", a.splittingFactor == b.splittingFactor), ("alg.xn", a.xn == b.xn),
   ("alg.minRot", a.minRot == b.minRot), ("alg.maxRot", a.maxRot == b.maxRot),
   ("alg.maxInstanceLen", a.maxInstanceLen == b.maxInstanceLen),
   ("alg.rotations", a.rotations == b.rotations), ("alg.lIS", a.lIS == b.lIS),
   ("alg.instanceEvals", a.instanceEvals == b.instanceEvals),
   ("alg.adviceEvals", a.adviceEvals == b.adviceEvals),
   ("alg.fixedEvals", a.fixedEvals == b.fixedEvals),
   ("alg.sigma", a.permutationsCommon == b.permutationsCommon),
   ("alg.products", a.permutationsEvaluated == b.permutationsEvaluated),
   ("alg.lookups", a.lookupsEvaluated == b.lookupsEvaluated),
   ("alg.trashcans", a.trashcansEvaluated == b.trashcansEvaluated)]

/-- What the Reference's opening argument reads, from the transcript `t`. -/
def openingOf (F : Features) (qs : Array (VerifierQuery (Fr r) Toy)) (t : Transcript) :
    Option (OpenReads (Fr r) Toy) :=
  let m : TranscriptM (OpenReads (Fr r) Toy) := do
    let a ← phaseA (G₂ := Toy) (Gₜ := Toy) toyCodec frFc F false qs
    let b ← phaseB toyCodec frFc F a
    let c ← phaseC (G₂ := Toy) (Gₜ := Toy) toyCodec frFc F a b
    return { x1 := a.x1, x2 := a.x2, fCom := b.fCom, x3 := b.x3, qEvals := b.qEvalsOnX3,
             x4 := c.x4, pi := c.pi }
  (m.run t).toOption.map (·.1)

/-- `FirstHalf` and the opening argument, computed on random messages of the scheduled kinds. -/
def toyChecks (I : GenInput) (p : Plan) : List Check :=
  let vk := toyKey I.vk
  let F := Features.of I.render
  let P := p.protocol
  let inst := publicInputs I.ni
  let ms := randomMsgs 1 (schedule vk F)
  let run := fun ms => transcriptT toyCodec keccak256 p vk.transcriptRepr inst ms
  let kinds : List Check :=
    [("one message less gives none", (run ms.dropLast).isNone),
     ("one message more gives none", (run (ms ++ [.fr 5])).isNone),
     ("no message gives none", (run []).isNone),
     ("a scalar for the first point gives none", (run (.fr 5 :: ms.drop 1)).isNone),
     ("a point for the last evaluation gives none",
       P.evals.isEmpty || (run (ms.set (scheduleCut vk F - 1) (.g1 1))).isNone),
     ("the identity as every point is read", (run (ms.map fun
       | .g1 _ => .g1 1
       | m => m)).isSome)]
  match run ms, runUpToAlgebra toyEnv keccak256 F vk inst (msgsWire toyEnv ms) with
  | some rd, .ok ((tr, alg), t) =>
      let s := (firstT toyCodec keccak256 P vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩
      traceChecks tr (traceOf P vk rd) ++ algebraChecks alg (algebraOf P vk inst rd) ++
      [("number of points", rd.pts.length == P.points.length),
       ("number of evaluations", rd.evals.length == P.evals.length),
       ("number of user challenges", rd.user.length == P.challengePhases.flatten.length),
       ("number of q evaluations", rd.qEvals.length == p.sets.length),
       ("the state after the first half", (s.map fun e => e.2.state == t.state) == some true),
       ("the bytes not yet read", (s.map fun e =>
         msgsWire toyEnv e.2.rest == t.buffer.extract t.pos t.buffer.size) == some true),
       ("x1, x2, f_com, x3, q evaluations, x4, pi",
         match linearizeAt toyEnv F vk inst tr alg with
         | .error _ => false
         | .ok qs => openingOf F qs t == some (rd.opening P))] ++ kinds
  | none, .ok _ => [("transcriptT is some", false)]
  | _, .error _ => [("the Reference's first half succeeds", false)]

/-- The recorded values with a name, in order. -/
def named (trace : JValue) (names : List String) : Except String (List Bytes) := do
  let es ← jArray trace "solidity_trace"
  let vs ← es.toList.mapM fun e => do return (← jString e "name", ← jString e "data_hex")
  (vs.filter fun v => names.contains v.1).mapM fun v => jHexBytes v.2 (v.2.length / 2)

/-- The messages of proof bytes with the given kinds, over the real curve. -/
def messagesOf : List WireSlot → Bytes → Nat → Option (List (Msg (Fr r) Instances.G1Affine))
  | [], b, i => if i = b.size then some [] else none
  | .g1 :: K, b, i => do
      let P ← Instances.g1AffineCodec.ofCompressed? (← bytesTake b i 48)
      return .g1 P :: (← messagesOf K b (i + 48))
  | .fr :: K, b, i => do
      let a ← frOfRepr? (← bytesTake b i 32)
      return .fr a :: (← messagesOf K b (i + 32))

/-- The recorded proof of the Rust prover: every challenge and every value read. `p` is the plan of
    the same circuit. -/
def bundleChecks (p : Plan) (inst trace : JValue) (proof : Bytes) :
    Except String (List Check) := do
  let c := Instances.g1AffineCodec
  let I := p.input
  let F := Features.of I.render
  let (_, cols) ← parseInstances inst
  let some col := cols[0]? | .error "no public column"
  let pub : Array (Fr r) := col.map fun b => ((bytesToNatBE b : ℕ) : Fr r)
  let some ms := messagesOf (schedule I.vk F) proof 0 | .error "the proof's messages"
  let some rd := @transcriptT r _ _ ⟨⟨true, 0, 0⟩⟩ c keccak256 p I.vk.transcriptRepr pub ms
    | .error "transcriptT is none"
  let fr (name : String) (v : Fr r) : Except String Check := do
    let rec' ← named trace [name]
    return (name, rec' == [frToInputBE v])
  let frs (what : String) (names : List String) (vs : List (Fr r)) : Except String Check := do
    let rec' ← named trace names
    return (what ++ s!" ({rec'.length})", rec'.length > 0 && rec' == vs.map frToInputBE)
  let pts ← named trace ["proof_advice_commitment", "proof_lookup_multiplicity_commitment",
    "proof_permutation_product_commitment", "proof_lookup_helper_commitment",
    "proof_lookup_accumulator_commitment", "proof_trash_commitment", "proof_quotient_commitment",
    "proof_f_com", "proof_pi"]
  -- the Reference's own challenges on the same bytes
  let ref : TranscriptM (VerifierTrace (Fr r) Instances.G1Affine) :=
    @parseTrace r _ _ ⟨⟨true, 0, 0⟩⟩ c F
      { domain := I.vk.domain, fixedCommitments := #[], permutation := ⟨#[]⟩, cs := I.vk.cs
        csDegree := I.vk.csDegree, transcriptRepr := I.vk.transcriptRepr }
      #[#[⟨true, 0, 0⟩]] #[#[pub]]
  let tr := (ref.run (Transcript.initFromBytes proof)).toOption.map (·.1)
  return [
    ← fr "theta" rd.theta, ← fr "beta" rd.beta, ← fr "gamma" rd.gamma,
    ← fr "trash_challenge" rd.trash, ← fr "y" rd.y, ← fr "x" rd.x, ← fr "x1" rd.x1,
    ← fr "x2" rd.x2, ← fr "x3" rd.x3, ← fr "x4" rd.x4,
    ← frs "evaluations" (((← jArray trace "solidity_trace").toList.filterMap fun e =>
        (jString e "name").toOption.filter fun n =>
          n.startsWith "proof_" && n.endsWith "_eval" && n != "proof_q_eval").eraseDups) rd.evals,
    ← frs "q evaluations" ["proof_q_eval"] rd.qEvals,
    (s!"points ({pts.length})", pts == rd.pts.map c.toEip),
    ("f_com by name", (← named trace ["f_com"]) == (rd.pts[p.protocol.points.idxOf .fCom]?.map
      c.toEip).toList),
    ("pi by name", (← named trace ["pi"]) == (rd.pts[p.protocol.points.idxOf .pi]?.map
      c.toEip).toList),
    ("the Reference's parseTrace", (tr.map fun t =>
      [t.theta, t.beta, t.gamma, t.trashChallenge, t.y]) ==
        some [rd.theta, rd.beta, rd.gamma, rd.trash, rd.y])]

/-- The fields of `TraceKey` (`Stages/TranscriptStep.lean`), each decided, on the key with mapped
    commitments. `plan` is compared on the lists that the walk uses. -/
def keyFacts {G : Type} (vk : VerifyingKey (Fr r) G) (F : Features) (P : ProtocolPlan) :
    List Check :=
  let Q := ProtocolPlan.ofKey vk F
  let cs := vk.cs
  [("plan", (P.advicePhases, P.challengePhases, P.helpers, P.permSets, P.trash, P.limbs) ==
      (Q.advicePhases, Q.challengePhases, Q.helpers, Q.permSets, Q.trash, Q.limbs) &&
      P.points == Q.points && P.evals == Q.evals),
   ("committed", F.committedInstances),
   ("columns", cs.numInstanceColumns == 2),
   ("rotations", cs.instanceQueries.all (·.2.int == 0)),
   ("instances", cs.instanceQueries.all (·.1.index < 2)),
   ("rows", vk.n == 2 ^ vk.domain.k),
   ("adviceSize", cs.adviceColumnPhase.size == cs.numAdviceColumns),
   ("challengeSize", cs.challengePhase.size == cs.numChallenges),
   ("challenges", cs.challengePhase.all (·.val < cs.phases.length)),
   ("degree", 3 ≤ vk.csDegree),
   ("chunks", cs.lookups.all fun l => (l.chunkByDegree vk.csDegree).toOption.isSome),
   ("selectors", cs.numSimpleSelectors == (Midfall.Gen.Quotient.selectorCols cs).length),
   ("counts", decide (CountsAgree vk F)),
   ("evals", decide P.evals.Nodup)]

/-- **Each field of `TraceKey` is refused by the check that its comment names**: for each field a
    change of the key that breaks it, and the refusal of the planner. A check holds if the planner
    gives that refusal, and the changed key really breaks the field. -/
def refusals (I : GenInput) : List Check :=
  let cs := I.vk.cs
  let with' (cs : ConstraintSystem (Fr r)) : GenInput := { I with vk := { I.vk with cs := cs } }
  let col : Array (Column × Rotation) := cs.instanceQueries
  let cases : List (String × GenInput × Midfall.Gen.PlanError) :=
    [("columns", with' { cs with numInstanceColumns := 3 }, .instanceColumns),
     ("rotations", with' { cs with instanceQueries := col.map fun q => (q.1, .next) },
       .rotatedInstance),
     ("instances", with' { cs with instanceQueries := col.map fun q => ({ q.1 with index := 2 },
       q.2) }, .keyShape "instance queries"),
     ("rows", { I with vk := { I.vk with domain := { I.vk.domain with n := I.vk.domain.n + 1 } } },
       .keyShape "number of rows"),
     ("adviceSize", with' { cs with adviceColumnPhase := cs.adviceColumnPhase.push ⟨0⟩ },
       .keyShape "advice phases"),
     ("challengeSize", with' { cs with challengePhase := cs.challengePhase.push ⟨0⟩ },
       .keyShape "challenge phases"),
     ("challenges", with' { cs with
         challengePhase := cs.challengePhase.push ⟨9⟩
         numChallenges := cs.numChallenges + 1 }, .challengePhase),
     ("degree", { I with vk := { I.vk with csDegree := 2 } }, .degree),
     ("selectors", with' { cs with selectorFlags := cs.selectorFlags.push ⟨true, none⟩ },
       .keyShape "simple selectors"),
     ("counts", with' { cs with fixedQueries := cs.fixedQueries.pop }, .countsAgree),
     ("evals", with' { cs with adviceQueries := cs.adviceQueries ++ cs.adviceQueries.take 1 },
       .duplicateQuery)]
  cases.flatMap fun (n, J, e) =>
    let F := Features.of J.render
    let got := match Midfall.Gen.Plan.of J ⟨0, 0, 0, 0, 0⟩ with
      | .ok _ => "a plan"
      | .error e' => reprStr e'
    [(s!"without {n}: refused by {reprStr e}, got {got}", got == reprStr e),
     (s!"without {n}: the field is false",
       (keyFacts J.vk F (ProtocolPlan.ofKey J.vk F)).any fun c => c.1 == n && !c.2)]

/-- **Other keys that the planner may accept**: a recorded key with a part changed, and the degree
    computed again. They need not be keys of a circuit that proves something: the first half reads
    the shape of the key only. A query is taken away only together with the gates that read it: else
    `linearizeAt` panics (and the compiler of the quotient refuses the key, `QError.queryIndex`). -/
def variants (I : GenInput) : List (String × GenInput) :=
  let cs := I.vk.cs
  let key (cs : ConstraintSystem (Fr r)) (f : VerifyingKey (Fr r) Bytes → VerifyingKey (Fr r) Bytes
      := id) : GenInput :=
    let d := cs.degree.toOption.getD 0
    { I with vk := f { I.vk with
        cs := cs
        csDegree := d
        domain := { I.vk.domain with quotientPolyDegree := d - 1 } } }
  let noPerm (vk : VerifyingKey (Fr r) Bytes) : VerifyingKey (Fr r) Bytes :=
    { vk with permutation := { vk.permutation with commitments := #[] } }
  let simple := cs.hasSimpleSelectorCol
  let advice (i : Nat) : Column := { index := i, columnType := .advice { phase := { val := 0 } } }
  -- the opened fixed queries; the second one is replaced by the first column in another row
  let opened := cs.fixedQueries.toList.zipIdx.filter fun q => !simple q.1.1.index
  let twice := match opened with
    | (a, _) :: (_, j) :: _ => cs.fixedQueries.set! j (a.1, .value 5)
    | _ => cs.fixedQueries
  [("no lookups", key { cs with lookups := #[] }),
   ("no trash", key { cs with trashcans := #[] }),
   ("no lookups, no trash, no gates", key { cs with
      lookups := #[]
      trashcans := #[]
      gates := #[] }),
   ("no permutation columns", key { cs with
      permutation := { cs.permutation with columns := #[] } } noPerm),
   ("no advice queries", key { cs with adviceQueries := #[] }),
   ("a challenge in the first phase, a second phase", key { cs with
      adviceColumnPhase := cs.adviceColumnPhase.modify 1 fun _ => ⟨1⟩
      challengePhase := cs.challengePhase ++ #[⟨1⟩, ⟨0⟩, ⟨0⟩]
      numChallenges := cs.numChallenges + 3 }),
   ("an empty phase, then one without challenges", key { cs with
      adviceColumnPhase := cs.adviceColumnPhase.modify 1 fun _ => ⟨2⟩
      challengePhase := cs.challengePhase ++ #[⟨0⟩]
      numChallenges := cs.numChallenges + 1 }),
   ("a fixed column opened twice, another never", key { cs with fixedQueries := twice }),
   ("no instance queries, nothing that reads one", key { cs with
      instanceQueries := #[]
      gates := #[]
      permutation := { cs.permutation with columns := #[] } } noPerm),
   ("one evaluation for each advice column, and nothing else but the selectors", key { cs with
      instanceQueries := #[]
      gates := #[]
      lookups := #[]
      trashcans := #[]
      permutation := { cs.permutation with columns := #[] }
      adviceQueries := (Array.range cs.numAdviceColumns).map fun i => (advice i, .cur) }
      noPerm),
   ("no public inputs", { I with config := { I.config with numInstances := 0 } })]

/-- Print the failures of a list of checks; how many there are. -/
def report (name : String) (cs : List Check) : IO Nat := do
  let wrong := cs.filter (!·.2)
  IO.println s!"{name}: {cs.length} checks{
    if wrong.isEmpty then " hold" else s!": FAIL {wrong.map (·.1)}"}"
  return wrong.length

end Midfall.Corpus.TranscriptStage

open Midfall Midfall.Corpus Midfall.Corpus.TranscriptStage in
/-- See the module docstring. -/
def Midfall.Corpus.TranscriptStage.main (args : List String) : IO UInt32 := do
  let root :: bundles := args
    | IO.eprintln "usage: TranscriptStage <corpus/pin-outputs> <bundle of poseidon> …"; return 2
  let mut bad := 0
  let mut done : List String := []
  let mut poseidon : Option Midfall.Gen.Plan := none
  for d in (← System.FilePath.readDir root).qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "Halo2Verifier.sol").pathExists do continue
    match ← Case.read d.path with
    | .error e => bad := bad + (← notRead d.fileName e)
    | .ok c =>
        match Midfall.Gen.Plan.of c.input ⟨0, 0, 0, 0, 0⟩ with
        | .error e => IO.println s!"{c.name}: no plan, {repr e}"
        | .ok p =>
            done := c.name :: done
            if c.name == "poseidon" then poseidon := some p
            let P := p.protocol
            bad := bad + (← report s!"{c.name}: phases {P.advicePhases.map List.length} {
              P.challengePhases.map List.length}, helpers {P.helpers}, products {P.permSets}, trash {
              P.trash}, limbs {P.limbs}, evals {P.evals.length}, sets {p.sets.length}, ni {p.ni}, {
              if c.input.render.truncatedChallenges then "cut" else "uncut"}" (toyChecks c.input p ++
                keyFacts (toyKey c.input.vk) (Halo2.Features.of c.input.render) P))
            if c.name == "poseidon" then
              bad := bad + (← report "  the refusals" (refusals c.input))
              for (n, J) in variants c.input do
                match Midfall.Gen.Plan.of J ⟨0, 0, 0, 0, 0⟩ with
                | .error e => IO.println s!"  {n}: no plan, {repr e}"
                | .ok p => bad := bad + (← report s!"  {n}: phases {
                    p.protocol.advicePhases.map List.length} {
                    p.protocol.challengePhases.map List.length}, evals {p.protocol.evals.length}"
                    (toyChecks J p ++ keyFacts (toyKey J.vk) (Halo2.Features.of J.render)
                      p.protocol))
  for b in bundles do
    let js (n : String) := do return jParse (← IO.FS.readFile (System.FilePath.mk b / n))
    let inst ← js "instances.json"
    let trace ← js "trace.json"
    let proof ← IO.FS.readBinFile (System.FilePath.mk b / "proof.bin")
    match poseidon with
    | none => IO.println s!"{b}: FAIL no plan"; bad := bad + 1
    | some p =>
        match (do TranscriptStage.bundleChecks p (← inst) (← trace) proof) with
        | .error e => IO.println s!"{b}: FAIL {e}"; bad := bad + 1
        | .ok l =>
            for x in l do IO.println s!"  {x.1}: {if x.2 then "equal" else "DIFFERENT"}"
            bad := bad + (← report b l)
  bad := bad + (← missing root [] done (·.planned))
  IO.println s!"{done.length} circuits and {bundles.length} proofs, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1
