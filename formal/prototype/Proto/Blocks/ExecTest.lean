import Proto.Blocks.ReadEvals
import Proto.Ir.Examples
import YulSemantics.Interp

/-!
# Proto.Blocks.ExecTest: running the evaluation loop with the vendored interpreter

## Purpose
SPEC §13.5 execution test, for one block (the §5.6 evaluation loop, `readEvalsCode`). The
emitted code is run by the vendored executable interpreter `Interp.execStmts` on a concrete
layout, calldata and store, and the slot values it leaves in memory are compared with the
block's meaning `readEvalsSpec.sem`. Both are computed by the kernel (`decide`), no
`native_decide`.

## Main definitions
* `toyO`: toy oracles (every external call fails, gas is constant 0).
* `runObs`: what the interpreter run leaves, observed in the block's slots.
* `semObs`: the same observation computed from the block's meaning.

## Main statements
* `readEvals_exec_pass`: two canonical evaluations; the run ends normally and the two words in
  memory equal the meaning's slot values.
* `readEvals_exec_reject`: the second evaluation is not below `r`; the run halts with revert
  and empty data, and the meaning rejects.

## Proof strategy
`decide`: the kernel evaluates the interpreter (fuel 64) and the meaning, then compares two
`Option (List U256)` values.

## Assumptions
None. The interpreter is linked to the big-step relation by the vendored `Interp.adequacy`
(under `ExecDialect.Lawful`, which `execOf_lawful` gives); this file does not use that theorem,
it only tests that the code and the meaning agree on concrete inputs.

## References
SPEC §13.5; vendored `YulSemantics/Interp.lean`, `YulSemantics/Adequacy.lean`.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.WpBridge

/-- Toy oracles: every external call has no response, and `gas()` is 0. The loop uses neither. -/
def toyO : Oracles := ⟨fun _ _ => none, fun _ => 0⟩

/-- The executable dialect at `toyO` (the interpreter's view of `YD toyO`). -/
abbrev toyE : ExecDialect := execOf toyO.calls (ExternalGas.ofFun toyO.gas) toyO.call toyO.gas

/-- The 32-byte big-endian encoding of `v`. -/
def word32 (v : Nat) : List UInt8 :=
  (List.range 32).reverse.map fun k => UInt8.ofNat (v / 256 ^ k)

/-- Calldata: a 4-byte selector, then two evaluations `a` and `b` starting at offset 4. -/
def exCd (a b : Nat) : List UInt8 := [0, 0, 0, 0] ++ word32 a ++ word32 b

/-- The start state: calldata set, everything else initial. -/
def exState (a b : Nat) : EvmState :=
  { EvmState.init with env := { calldata := exCd a b } }

/-- The start store: `r = 7`, `proof_cptr = 4`, every other slot 0. -/
def exStore : Store := fun x =>
  if x = .var "r" then 7 else if x = .var "proof_cptr" then 4 else 0

/-- **Observation of the interpreter run.** `some` of the two words at `evals[0]`, `evals[1]` if
    the run ends normally; `some []` if it halts with revert and empty data (the exact rejection
    ending of SPEC §5.3); `none` otherwise (stuck, out of fuel, any other ending). -/
def runObs (a b : Nat) : Option (List U256) :=
  match Interp.execStmts toyE 64 [] (envOf exStore) (exState a b) (readEvalsCode exLayout "evals" 2) with
  | .ok (_, st', .normal) =>
      some [loadWord st'.memory (exLayout.addr "evals" 0), loadWord st'.memory (exLayout.addr "evals" 1)]
  | .ok (_, st', .halt) => if st'.halted = some (.revert, []) then some [] else none
  | _ => none

/-- **Observation of the meaning**, in the same shape as `runObs`. -/
def semObs (a b : Nat) : Option (List U256) :=
  match (readEvalsSpec "evals" 2 4).sem (exState a b).env exStore with
  | .next σ' => some [σ' (.mem "evals" 0), σ' (.mem "evals" 1)]
  | .reject => some []

/-- **Execution test, accepting run.** Evaluations 3 and 5 (both below `r = 7`): the code ends
    normally and leaves exactly the meaning's values in the two slots, which are `[3, 5]`.
    *Does not say:* anything for other inputs; it is a test and a non-vacuity witness for
    `readEvals_holds` (its hypotheses are satisfiable and its conclusion is not vacuous). -/
theorem readEvals_exec_pass : runObs 3 5 = semObs 3 5 ∧ semObs 3 5 = some [3, 5] := by decide +kernel

/-- **Execution test, rejecting run.** The second evaluation is 9 ≥ `r = 7`: the code halts with
    revert and empty return data, and the meaning rejects. -/
theorem readEvals_exec_reject : runObs 3 9 = semObs 3 9 ∧ semObs 3 9 = some [] := by decide +kernel

end Proto
