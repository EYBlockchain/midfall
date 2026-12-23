import Corpus
import Curves
import Midfall.Gen.Generator
import Midfall.Gen.Plan.Schedule
import Midfall.Reference.Common.Json
import Midfall.Spec.Verdict

/-!
# ProofsMain: recorded calls, through the port and through the two contracts

## Purpose
The theorems say: the generated contract accepts a call exactly when the *port* of the Rust verifier
accepts it. That the port does what Rust does is not a theorem. This program tests it on calls whose
public inputs carry an accumulator, as Nightfall's do. For each recorded call it computes

1. what the port says of the proof, and of the accumulator;
2. what the meaning of the generated contract says, for both ways to compute the quotient, with
   precompiles that compute the real pairing;

and compares them with what was recorded from Rust: the pinned verifier's answer, that of
`Accumulator::check`, and that of the compiled contract in an EVM (`helper/src/calls.rs`).

    lake build midfall-accumulator-proofs
    .lake/build/bin/midfall-accumulator-proofs <directory of a key> <calls.json>
    .lake/build/bin/midfall-accumulator-proofs --refused <directory of a key> <calls.json>
    .lake/build/bin/midfall-accumulator-proofs --pairing          the known answers of the pairing

There are two contracts, one for each `RenderOptions.quotientLowering`: with the interpreter and with
the direct quotient. Each call runs on both. The option does not change what a contract accepts, so one
recorded answer serves for both.

`--refused` is for a key that the generator refuses because of its accumulator (scalars of fixed bases,
which version 1 leaves out): then the port is compared with Rust, and there is no contract of ours. The
flag is an error for a key that the generator accepts in both ways. A key that it refuses in one way
only (in `corpus/generated`, an interpreter program with an instruction that version 1 leaves out)
has the contract of the other way, which is run.

## Main definitions
* `port`: what the port answers, in the words of `calls.rs`.
* `contractAccepts`: whether the meaning of the generated contract accepts it.
* `Recorded`, `readCalls`: the file of the calls.
* `judge`: one call, on both contracts. `main`: all, on all processors. Exit code 0 when everything agrees.

## Main statements
* `port_sound`: when `port` says yes, `Setting.RustAccepts` holds, the proposition in
  the theorems. For a no there is no such statement: the program looks at the one proof whose
  conversion the calldata can be, and that there is no other rests on the format of the points.

## Proof strategy
`port` checks the four parts of `Reference.Accepts` for the proof and the public inputs that it
read from the calldata; these are the witnesses.

## Assumptions
See `Curves`: that the setting is the one of the real curves is a fact about the compiled program.

## References
`corpus/accumulator-proofs/README.md`; PLAN §3 decision 104; docs/SPEC.md §2.3 and §2.5.
-/

set_option autoImplicit false

namespace Midfall.Accumulator

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Corpus Midfall.Lowering
open Midfall.Reference Midfall.Gen Midfall.Yul
open Midfall.Generator (abiVerifyProofProofCptr)
open YulSemantics.EVM (U256 ExecEnv)

/-- The selector's bytes are compared; the definition is a statement about 4 bytes. -/
instance (cd : Bytes) : Decidable (Shell.Selects cd) := by unfold Shell.Selects; infer_instance

/-! ### The port -/

/-- A native proof and the public inputs. -/
abbrev Carried := Bytes × Array (Fr r)

/-- **The native proof and the public inputs that the calldata carries**, by the schedule of the key's
    messages. The errors are those of `calls.rs`, in its words. -/
def carried (S : Setting) (I : GenInput) (cd : Bytes) : Except String Carried := do
  let plan := schedulePlan I.vk (Features.of I.render)
  let stop := abiVerifyProofProofCptr + plan.repackedLen
  let word (i : Nat) := (cdWord cd i).toNat
  unless cd.size = stop + 32 * (I.ni + 1) ∧ Shell.Selects cd ∧ word 4 = 0x40 ∧
      word 0x24 = stop - 4 ∧ word 0x44 = plan.repackedLen ∧ word stop = I.ni do
    throw "not the form of a call"
  let inst := (List.range I.ni).map fun i => word (stop + 32 * (i + 1))
  unless inst.all (· < r) do throw "a public input is not reduced"
  match decodeSlots (p := r) S.E.g1 cd plan.slots abiVerifyProofProofCptr with
  | none => throw "a point or scalar"
  | some (ms, _) => return (msgsWire S.E ms, (inst.map fun n => (n : Fr r)).toArray)

/-- The end of a run of the verifier, in the words of `calls.rs`. -/
def outcome : Except Fault Unit → String
  | .ok _ => "accept"
  | .error (.panic _) => "reject: panic"
  | .error (.error .opening) => "reject: pairing"
  | .error (.error _) => "reject: prepare"

/-- **What the port says of the accumulator**: `none` when the public inputs are not one. -/
def accumulatorSays (S : Setting) (I : GenInput) (inst : Array (Fr r)) : String :=
  match I.config.accumulator with
  | none => "accept"
  | some enc => match readAcc (G₂ := S.G₂) (Gₜ := S.Gₜ) S.E.g1 S.vk enc inst with
    | none => "none"
    | some a => match KzgAcc.check a S.params (selfVkFixedBases (P := S.pairing) S.vk) with
      | .ok true => "accept"
      | _ => "reject"

/-- What the port says of a call. -/
structure Answer where
  /-- Of the proof, as `outcome`. -/
  proof : String
  /-- Of the accumulator, as `accumulatorSays`. -/
  accumulator : String
  /-- Whether it accepts the call: the proof, the accumulator, the number of public inputs, and the
      calldata is the conversion of the proof. -/
  accepts : Bool

/-- **The port on a call**, given what the call carries. -/
def port (S : Setting) (I : GenInput) (cd : Bytes) (c : Carried) : Answer :=
  let F := Features.of I.render
  let v := verify (Gₜ := S.Gₜ) S.E keccak256 F S.params S.vk c.2 c.1
  let a := accumulatorSays S I c.2
  { proof := outcome v
    accumulator := a
    accepts := (match v with | .ok _ => true | .error _ => false) && a == "accept" &&
      decide (c.2.size = I.ni) &&
      decide (repack (Gₜ := S.Gₜ) S.E keccak256 F S.vk c.2 c.1 = some cd) }

/-- **A yes of the program is the proposition of the theorems.**
    In words: if `port` answers that it accepts the call `cd`, then the Rust verifier, as ported,
    accepts `cd` in the setting `S`.
    Hypothesis: the program's answer. It does not say that a no is right (see the module's text). -/
theorem port_sound {S : Setting} {I : GenInput} {cd : Bytes} {c : Carried}
    (h : (port S I cd c).accepts = true) : S.RustAccepts keccak256 I cd := by
  -- Strategy: the four conjuncts of `accepts` are those of `Reference.Accepts` for `c`.
  simp only [port, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, ha⟩, hn⟩, hr⟩ := h
  refine ⟨c.1, c.2, hn, ?_, hr, ?_⟩
  · split at hv
    · next u hu => exact hu
    · exact absurd hv (by simp)
  · unfold accumulatorSays at ha
    unfold accumulatorOk
    split at ha
    · next he => rw [he]; trivial
    · next enc he =>
      rw [he]
      split at ha
      · exact absurd ha (by decide)
      · next a hr' =>
        split at ha
        · next hc => exact ⟨a, hr', hc⟩
        · exact absurd ha (by decide)

/-! ### The contract -/

/-- **The sum of multiples of the byte model** (`g1MsmRelation`), with `fastSmul` for its `affineSmul`.
    The contract's meaning calls it with about a hundred points, and the model tests the order of each
    point more than once: with the model itself one call takes half a minute. `msmKats` compares. -/
def fastMsm : ExternalCallRelation :=
  let output (input : Bytes) : Option Bytes := do
    let ps ← g1MsmPairs? input
    guard (ps.all fun pr => affineOnCurve fpOps pr.1 && fastSmul blsR pr.1 == (0, 0))
    return g1PointBytes (ps.foldl (fun acc pr => affineAdd fpOps acc (fastSmul pr.2 pr.1)) (0, 0))
  { g1MsmRelation with
    validInput := fun input => (output input).isSome
    outputLen := fun input => (output input).map fun _ => Yul.g1Bytes
    output := output }

/-- `fastMsm` and the model on sums of points: good ones, infinity, scalars over `r`, a point outside
    the subgroup, a point off the curve, and inputs of a wrong length. -/
def msmKats : List (String × Bool) :=
  let m (n : Nat) : P1 := affineSmul fpOps n gen1
  let pair (P : P1) (n : Nat) : Bytes := g1PointBytes P ++ natToBytesBE n 32
  let same (input : Bytes) : Bool :=
    let run (rel : ExternalCallRelation) := (rel.validInput input, rel.outputLen input, rel.output input)
    run fastMsm == run g1MsmRelation
  let good := pair (m 3) 5 ++ pair (m 4) (blsR - 1) ++ pair (0, 0) 7 ++ pair (m 3) (2 ^ 256 - 1)
  [("fastMsm is the model on a sum", same good && (fastMsm.output good).isSome),
   ("fastMsm is the model on a sum that is infinity", same (pair (m 3) 1 ++ pair (m 3) (blsR - 1))),
   ("fastMsm is the model on a point of order 3", same (good ++ pair (0, 2) 0) &&
     (fastMsm.output (good ++ pair (0, 2) 0)).isNone),
   ("fastMsm is the model off the curve", same (pair (1, 1) 1)),
   ("fastMsm is the model on wrong lengths", same .empty && same (good.extract 0 159))]

/-- The precompiles of the byte model, with the pairing check of `Curves` and `fastMsm`. -/
def precompiles : Ir.Precompiles := fun a input =>
  (((honestRelations product).map fun rel => if rel.address == g1MsmAddress then fastMsm else rel).find?
    (·.address == a)).bind fun rel =>
    (rel.respond ⟨.staticcall, 0, rel.address, 0, ⟨input.toArray⟩⟩).map (·.returndata.data.toList)

/-- An address for the key contract. -/
def keyAddress : U256 := 0x5000

/-- A chain on which the two contracts are deployed and linked. -/
def chain (A : Artifacts) : ExecEnv :=
  { ({} : ExecEnv) with
    extCodeOf := fun a => if a == keyAddress then 0xfe :: A.payload else []
    immutable := fun _ => keyAddress }

/-- **Whether the meaning of the generated contract accepts the calldata** (`Meaning.Accepts`): the
    selector is right, and the run returns the bytes of `true`. -/
def contractAccepts (A : Artifacts) (cd : Bytes) : Bool :=
  if h : cd.size < 2 ^ 256 then
    decide (Shell.Selects cd) &&
      match Meaning.run A 0x80 (chain A) precompiles keccak256 ⟨cd, 0, h⟩ with
      | .returned w _ => w == 1
      | _ => false
  else false

/-! ### The recorded calls -/

/-- A recorded call with the three answers from Rust. -/
structure Recorded where
  name : String
  calldata : Bytes
  /-- The pinned verifier on the proof. -/
  proof : String
  /-- `Accumulator::check`; `none`: the public inputs are not an accumulator, or the circuit has
      none. -/
  accumulator : String
  /-- The compiled contract in an EVM. -/
  contract : String

/-- The file of the calls. A call that changes another one gives the words that differ, by their
    offset. -/
def readCalls (js : JValue) : Except String (Array Recorded) := do
  let mut out : Array Recorded := #[]
  for c in ← jArray js "calls" do
    let cd ← match jString c "of" with
      | .error _ => jHexBytes' (← jString c "calldata")
      | .ok base =>
        let some b := out.find? (·.name == base) | throw s!"no call {base}"
        let mut cd := b.calldata
        for (at_, v) in (← (← jObject c "set").getObj?).toList do
          let some i := at_.toNat? | throw s!"not an offset: {at_}"
          let w ← jHexBytes' (← v.getStr?)
          cd := cd.extract 0 i ++ w ++ cd.extract (i + w.size) cd.size
        pure cd
    let rust ← jObject c "rust"
    out := out.push ⟨← jString c "name", cd, ← jString rust "proof",
      ← jString rust "accumulator", ← jString rust "contract"⟩
  return out

/-- **One call**: the disagreements, if there are any, and whether it is accepted. `As` are the
    contracts to run, with their names; there is none for a key that the generator refuses.

    For a circuit without an accumulator Rust checked none and recorded `none`. The port calls that
    accepted, so the recorded word is read that way. -/
def judge (S : Setting) (I : GenInput) (As : List (String × Artifacts)) (c : Recorded) :
    List String × Bool :=
  let c := if I.config.accumulator.isNone then { c with accumulator := "accept" } else c
  -- a call that carries no proof has no accumulator to compare: the recorded word stands for it
  let ans : Answer := match carried S I c.calldata with
    | .ok k => port S I c.calldata k
    | .error e => ⟨s!"reject: {e}", c.accumulator, false⟩
  let rust := c.proof == "accept" && c.accumulator == "accept"
  let differ (what lean rust : String) :=
    if lean == rust then [] else [s!"{what}: Lean says '{lean}', Rust '{rust}'"]
  (differ "proof" ans.proof c.proof ++ differ "accumulator" ans.accumulator c.accumulator ++
    differ "call" (toString ans.accepts) (toString rust) ++
    As.flatMap (fun (name, A) =>
      let yes := contractAccepts A c.calldata
      differ s!"contract, {name}" (if yes then "accept" else "reject") c.contract ++
        (if yes == ans.accepts then [] else [s!"the meaning of the contract, {name}, and the port differ"])),
    ans.accepts)

end Midfall.Accumulator

open Midfall Midfall.Accumulator Midfall.Corpus Midfall.Gen in
def main (args : List String) : IO UInt32 := do
  if args == ["--pairing"] then
    let kats := ateKats ++ msmKats
    let bad := kats.filter (!·.2)
    for (n, b) in kats do IO.println s!"{if b then "ok" else "FAIL"}: {n}"
    return if bad.isEmpty then 0 else 1
  let (refused, args) := match args with
    | "--refused" :: rest => (true, rest)
    | _ => (false, args)
  let [keyDir, file] := args
    | IO.println "usage: [--refused] <directory of a key> <calls.json> | --pairing"; return 2
  let I ← match ← Case.read keyDir with
    | .ok c => pure c.input
    | .error e => IO.println s!"FAIL: key: {e}"; return 1
  let calls ← match (jParse (← IO.FS.readFile file)).bind readCalls with
    | .ok c => pure c
    | .error e => IO.println s!"FAIL: calls: {e}"; return 1
  let mut As := []
  for (name, lowering) in [("interpreter", Spec.QuotientLowering.vm), ("direct quotient", .direct)] do
    match gen keccak256 { I with render := { I.render with quotientLowering := lowering } }, refused with
    | .ok A, _ => As := As ++ [(name, A)]
    | .error e, true => IO.println s!"the generator refuses the key, {name}: {e.reason.take 200}"
    | .error e, false => IO.println s!"FAIL: the generator refuses the key, {name}: {e.reason}"; return 1
  if refused && As.length == 2 then
    IO.println "FAIL: the generator accepts this key, in both ways"; return 1
  unless undecoded I = 0 do IO.println "FAIL: the key has encodings that are not points"; return 1
  let S := curves I
  let tasks := calls.map fun c => (c, Task.spawn fun _ => judge S I As c)
  let mut bad := 0
  let mut yes := 0
  for (c, t) in tasks do
    let (diffs, accepted) := t.get
    if accepted then yes := yes + 1
    unless diffs.isEmpty do
      bad := bad + 1
      IO.println s!"FAIL: {c.name}: {"; ".intercalate diffs}"
  let who := match As with
    | [] => "the port and Rust"
    | [(name, _)] => s!"the port, the contract with the {name} and Rust"
    | _ => "the port, both contracts and Rust"
  -- a file without an accepted call would test little; a refused key may have none (finding A5)
  let fine := bad == 0 && calls.size > 0 && (yes > 0 || refused)
  IO.println s!"{if fine then "ok" else "FAIL"}: {calls.size} calls: {who} differ on {bad}; \
    {yes} are accepted"
  return if fine then 0 else 1
