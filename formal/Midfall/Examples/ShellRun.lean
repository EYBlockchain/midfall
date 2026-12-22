import YulSemantics
import Midfall.Proofs.Lowering.Assemble

/-!
# Midfall.Examples.ShellRun: a small contract, from its parts to its runs

## Purpose
The lowering theorems speak of a whole contract: solc's shell, the head guard, the key check, the
argument checks. This file puts such a contract together with the generator's builders and its last
stage, shows that it satisfies the facts the theorems ask for (so these facts can hold), and runs
it: on a list of calls, the contract executed by the interpreter returns `true` exactly when the
theorems say. It also gives the last stage parts it must refuse. Layer: examples (SPEC §3).

The contract takes a proof of 64 bytes that it does not read, and two public inputs; it returns
`true` if the first public input is 0, `false` if not.

## Main definitions
* `runPlan`, `runMain`, `runParts`: the plan of the key section, and the contract's parts for each
  layout.
* `runArtifacts`: the contract, or `none` if the last stage refused it.
* `refusal`, `refuses`: why the last stage refuses some parts.
* `callBytes`, `callOf`: a call from its words.
* `contractSays`, `meaningSays`: whether the contract, and the meaning, accept a call; `verdicts`
  compares the two for both layouts.

## Main statements
* `run_facts`: the contract satisfies `GenFacts`, for both layouts.
* `run_lowering`: so `shell_lowering` applies to it.

## Proof strategy
The last stage is evaluated (`decide +kernel`); `genFacts_of_assembleParts` does the rest. The
runs are `#guard`s.

## Assumptions
None. The hash is a toy: the length of its input. The theorems hold for every hash.

## Not covered
Precompile calls: the contract makes none. The deployed contract: `test/nightfall/StageMain.lean`.

## References
SPEC §12; `Midfall.Gen.Assemble`, `Midfall.Proofs.Lowering.Main`.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Proofs.Lowering
open Midfall.Spec

/-! ### The contract -/

/-- The plan of the key section: a key of 12 words at `0x2000`, a proof of 64 bytes, two public
    inputs. The other header values are arbitrary. -/
def runPlan : VkLoadPlan where
  vkA := 0x2000
  words := 12
  codehash := 385
  numInstances := 2
  k := 5
  hasAcc := 1
  accOffset := 3
  accLimbs := 4
  accBits := 6
  certHash := 7
  proofLen := 64
  proofLenC := 0x44
  numInstanceC := 0xa4
  instanceC := 0xc4

/-- The key's payload: the 12 header words of `runPlan`. -/
def runPayload : List UInt8 :=
  ([9, 2, 5, 0, 0, 0, 0, 1, 3, 4, 6, 7].map fun n => Bytes.wordBytes (BitVec.ofNat 256 n)).flatten

/-- The layout guard for `raised`, nothing for `pin`; then `r` and `success`. -/
def runStart (mode : LayoutMode) : List PCode :=
  guardPC mode ++
  rAndSuccessPC

/-- After the key section: return 1 if the first public input is 0, else 0. -/
def runEnd (mode : LayoutMode) : List PCode :=
  [.store (ph (lowBase mode)) "out" 0 (.op1 .iszero (.cd (ph 0xc4))),
   .ret (ph (lowBase mode)) "out" 0]

/-- The main block, as one part: the guard, the key section and the return, for the layouts
    `start` and `stop`. -/
def runMain (start stop : LayoutMode) : List MainPart :=
  [.code (runStart start ++ vkLoadPC runPlan :: runEnd stop)]

/-- The contract's parts. The texts are left empty: no theorem here reads them. -/
def runParts (mode : LayoutMode) : Parts where
  verifierSol := ""
  vkSol := ""
  headCode := toACodeL (abiGuardPC runPlan.numInstanceC)
  main := runMain mode mode
  table := [("fmp", ⟨0x40, 1⟩), ("out", ⟨lowBase mode, 1⟩), ("vk", ⟨0x2000, 12⟩)]
  payload := runPayload.toArray

/-- The contract, if the last stage accepts the parts. -/
def runArtifacts (mode : LayoutMode) : Option Artifacts :=
  (assembleParts mode (runParts mode)).toOption

/-- The last stage accepts the parts, for both layouts. -/
theorem run_accepted (mode : LayoutMode) : (runArtifacts mode).isSome = true := by
  cases mode <;> decide +kernel

/-- **The contract satisfies the facts of the lowering theorems**, for every input with that layout
    mode. -/
theorem run_facts {I : GenInput} {A : Artifacts}
    (h : assembleParts I.render.layout (runParts I.render.layout) = .ok A) : GenFacts I A :=
  genFacts_of_assembleParts h runPlan (by decide) rfl
    (pre := toACodeL (runStart I.render.layout)) (rest := toACodeL (runEnd I.render.layout))
    (by cases I.render.layout <;> rfl) (by cases I.render.layout <;> rfl)

/-- So its runs are what its meaning says. -/
theorem run_lowering {I : GenInput} {A : Artifacts}
    (h : assembleParts I.render.layout (runParts I.render.layout) = .ok A) (fmp : U256)
    (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash) (call : Call) (hl : Linked A W) :
    Contract.Accepts A fmp W P H call ↔ call.value = 0 ∧ Meaning.Accepts A fmp W P H call :=
  shell_lowering (run_facts h) fmp W P H call hl

/-! ### Refusals of the last stage -/

/-- The first words of the reason the last stage gives for refusing `p`, or `none`. -/
def refusal (mode : LayoutMode) (p : Parts) : Option String :=
  match assembleParts mode p with
  | .ok _ => none
  | .error e => some e.reason

/-- The stage refuses `p` with a reason that starts with `why`. -/
def refuses (mode : LayoutMode) (p : Parts) (why : String) : Bool :=
  match refusal mode p with
  | none => false
  | some r => why.isPrefixOf r

#guard refusal .pin (runParts .pin) = none
#guard refusal .raised (runParts .raised) = none
-- the code of `pin` in the layout `raised`: its region `out` is in solc's window; at the right
-- address, the guard is missing
#guard refuses .raised (runParts .pin) "a region meets the bytes below the layout's base"
#guard refuses .raised { runParts .raised with
  main := runMain .pin .raised }
  "the main code does not start with the layout guard"
-- a region too far
#guard refuses .pin { runParts .pin with table := [("vk", ⟨2 ^ 32, 12⟩)] }
  "a region ends above 2^32"
-- the first block is empty, has two guards, writes memory, or reads a variable not in scope
#guard refuses .pin { runParts .pin with headCode := [] } "the first block is not one guard"
#guard refuses .pin { runParts .pin with
  headCode := toACodeL (abiGuardPC 0xa4 ++ abiGuardPC 0xa4) } "the first block is not one guard"
#guard refuses .pin { runParts .pin with headCode := [.store (.lit 0x40) "fmp" 0 (.lit 0)] }
  "the first block is not one guard"
#guard refuses .pin { runParts .pin with headCode := [.ifNZ (.var "vk") [.revert0]] }
  "the first block: "
-- a precompile call that is not number 0
#guard refuses .pin { runParts .pin with
  main := runMain .pin .pin ++ [.code [.callRevert 1
    { addr := 5, inE := ph 0x80, inR := "out", inI := 0, inW := 1
      outE := ph 0x80, outR := "out", outI := 0, outW := 1 }]] }
  "the precompile calls are not numbered in program order"
-- the main code reads the key before loading it, or the key is shorter than its region
#guard refuses .pin { runParts .pin with
  main := .code [.letE "w" (.rom .word (ph 0x2000) 9)] :: runMain .pin .pin }
  "the main block: "
#guard refuses .pin { runParts .pin with payload := (runPayload.take 320).toArray }
  "the main block: "

/-! ### Runs -/

/-- The four bytes of a selector, then words. -/
def callBytes (selector : Nat) (ws : List Nat) : List UInt8 :=
  (Bytes.wordBytes (BitVec.ofNat 256 selector)).drop 28 ++
    (ws.map fun n => Bytes.wordBytes (BitVec.ofNat 256 n)).flatten

/-- The call with these bytes and this value (bytes beyond `2^256` cannot be written down). -/
def callOf (bs : List UInt8) (value : Nat := 0) : Option Call :=
  if h : (ByteArray.mk bs.toArray).data.toList.length < 2 ^ 256 then
    some ⟨⟨bs.toArray⟩, BitVec.ofNat 256 value, h⟩ else none

/-- The words of an accepted call: the two head words, the proof's length, its two words, the
    number of public inputs, the two public inputs. -/
def goodWords : List Nat := [0x40, 0xa0, 64, 11, 12, 2, 0, 5]

/-- A chain state where every address holds the code `code`. -/
def worldWith (code : List UInt8) : ExecEnv := { EvmState.init.env with extCodeOf := fun _ => code }

/-- The toy hash: the length of its input. -/
def toyHash : Halo2.Hash := fun b => BitVec.ofNat 256 b.data.toList.length

/-- No precompile answers; the contract calls none. -/
def noPrecompiles : Precompiles := fun _ _ => none

/-- **Whether the contract returns `true`**: the interpreter on the shell with the two blocks. -/
def contractSays (A : Artifacts) (fmp : Nat) (code : List UInt8) (call : Call) : Bool :=
  match Interp.run EVM.exec 400 (Shell.code A (BitVec.ofNat 256 fmp))
      (Shell.callState (worldWith code) toyHash call) with
  | .ok (_, st, _) => decide (st.halted = some (.ret, abiTrue))
  | _ => false

/-- **Whether the meaning accepts**, for a call without value. -/
def meaningSays (A : Artifacts) (fmp : Nat) (code : List UInt8) (call : Call) : Bool :=
  decide (call.value = 0) && decide (4 ≤ call.calldata.data.toList.length ∧
    wordFrom call.calldata.data.toList 0 >>> 224 = BitVec.ofNat 256 selectorVerifyProof) &&
  match Meaning.run A (BitVec.ofNat 256 fmp) (worldWith code) noPrecompiles toyHash call with
  | .returned w _ => decide (Bytes.wordBytes w = abiTrue)
  | _ => false

/-- The verdicts of the contract and of the meaning on one call: `some b` if both are `b`. -/
def verdict (mode : LayoutMode) (bs : List UInt8) (value : Nat := 0) (fmp : Nat := 0x80)
    (code : List UInt8 := 0xfe :: runPayload) : Option Bool := do
  let A ← runArtifacts mode
  let call ← callOf bs value
  let b := contractSays A fmp code call
  if b = meaningSays A fmp code call then some b else none

/-- The same verdict for both layouts. -/
def verdicts (bs : List UInt8) (value : Nat := 0) (fmp : Nat := 0x80)
    (code : List UInt8 := 0xfe :: runPayload) : List (Option Bool) :=
  [LayoutMode.pin, .raised].map fun m => verdict m bs value fmp code

/-- Calldata of `verifyProof` with these words. -/
def vp (ws : List Nat) : List UInt8 := callBytes selectorVerifyProof ws

-- accepted
#guard verdicts (vp goodWords) = [some true, some true]
-- the first public input is 1: the contract returns `false`
#guard verdicts (vp [0x40, 0xa0, 64, 11, 12, 2, 1, 5]) = [some false, some false]
-- the call carries a value
#guard verdicts (vp goodWords) (value := 1) = [some false, some false]
-- another selector; the getter's selector; calldata shorter than a selector
#guard verdicts (callBytes 0x12345678 goodWords) = [some false, some false]
#guard verdicts (callBytes selectorAuthorizedVk goodWords) = [some false, some false]
#guard verdicts [0x1e, 0x8e, 0x1e] = [some false, some false]
-- a head word, the proof's length, the number of public inputs is not the expected one
#guard verdicts (vp [0x60, 0xa0, 64, 11, 12, 2, 0, 5]) = [some false, some false]
#guard verdicts (vp [0x40, 0xc0, 64, 11, 12, 2, 0, 5]) = [some false, some false]
#guard verdicts (vp [0x40, 0xa0, 32, 11, 12, 2, 0, 5]) = [some false, some false]
#guard verdicts (vp [0x40, 0xa0, 64, 11, 12, 1, 0, 5]) = [some false, some false]
-- a word too many, a word too few
#guard verdicts (vp (goodWords ++ [0])) = [some false, some false]
#guard verdicts (vp [0x40, 0xa0, 64, 11, 12, 2, 0]) = [some false, some false]
-- the key contract is empty
#guard verdicts (vp goodWords) (code := []) = [some false, some false]
-- the key contract holds other words with the same hash (the hash is a toy): the contract rejects,
-- and the meaning, which reads the payload, accepts. `Linked` excludes this chain state.
#guard [LayoutMode.pin, .raised].all fun m =>
  ((runArtifacts m).bind fun A => (callOf (vp goodWords)).map fun call =>
    (contractSays A 0x80 (0xfe :: runPayload.reverse) call,
      meaningSays A 0x80 (0xfe :: runPayload.reverse) call)) = some (false, true)
-- the free-memory pointer at the base of `raised`, just above it, and very large
#guard verdicts (vp goodWords) (fmp := 0x1000) = [some true, some true]
#guard verdicts (vp goodWords) (fmp := 0x1001) = [some true, some false]
#guard verdicts (vp goodWords) (fmp := 2 ^ 256 - 1) = [some true, some false]

end Midfall.Examples
