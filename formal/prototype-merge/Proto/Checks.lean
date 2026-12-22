import Proto.Gen.Gen
import Proto.Gen.Cst
import Proto.Engine.Det
import Proto.Blocks.ExecTest
import Proto.Kernel.Instances
import Proto.Code.Opaque
import Proto.Code.Excerpt
import Proto.Code.ExcC

/-!
# Proto.Checks: end-to-end witnesses and the axiom report

## Purpose
Shows that the headline theorems are not vacuous on concrete inputs, and prints the axioms of
every headline theorem (SPEC §13.1 rule: only `propext`, `Classical.choice`, `Quot.sound`).

## Main definitions
* `exInput`: a supported generator input (4 evaluations at offset `0x44`).
* `badInput`: an input whose `tmp` region overlaps a live evaluation; `gen` refuses it.

## Main statements
* `exInput_supported`, `badInput_gen`.
* `exRun_normal`, `exRun_reject`, `exRun_not_normal`: the lowering theorem used on the generated
  code of `exInput` with concrete calldata: a normal run exists when every evaluation is below
  `r`, a reverting run exists when one is not, and then no normal run exists.

## Proof strategy
`lowering` turns each statement about Yul runs into a statement about `Prog.run` (the meaning),
which the kernel evaluates (`decide +kernel`, kernel reduction; not `native_decide`).

## Assumptions
None.

## References
SPEC §9 (lowering), §13.1 (axioms), §13.5 (execution tests).
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- A supported input: 4 evaluations read from calldata offset `0x44` into `evals` at `0x200`;
    `tmp` at `0x400` and `out` at `0x300` are disjoint from it. -/
def exInput : Input := ⟨4, 0x44, 0x200, 0x400, 0x300⟩

/-- An unsupported input: `tmp` at `0x260` is `evals[3]`, the last evaluation, which the
    program still reads after writing `tmp`. -/
def badInput : Input := ⟨4, 0x44, 0x200, 0x260, 0x300⟩

/-- `exInput` satisfies `Supported`, so `coverage` applies to it. -/
theorem exInput_supported : Supported exInput := by
  unfold Supported Input.boundsOK; decide +kernel

/-- `badInput` passes the size checks; it is refused only for its layout. -/
theorem badInput_bounds : badInput.boundsOK := by unfold Input.boundsOK; decide +kernel

/-- The generator refuses `badInput` with `layoutUnsafe`: `Prog.wf` sees that the `arith` block
    writing `tmp[0]` destroys `evals[3]`, which the next block reads. -/
theorem badInput_gen : gen badInput = .error .layoutUnsafe := by
  unfold gen
  rw [dif_pos badInput_bounds, if_neg]
  decide +kernel

/-- Calldata for `exInput`: `0x44` zero bytes, then the evaluations 1, 2, 3, 4. -/
def exCalldata : List UInt8 :=
  List.replicate 0x44 0 ++ word32 1 ++ word32 2 ++ word32 3 ++ word32 4

/-- The start state of the end-to-end runs. -/
def exSt : EvmState := { EvmState.init with env := { calldata := exCalldata } }

/-- **Non-vacuity, accepting.** With `r = 7` every evaluation is canonical and the generated
    code has a normal run. Obtained from the existence half of `lowering`. -/
theorem exRun_normal (O : Oracles) (funs : FunEnv (YD O)) (A : Artifacts)
    (h : gen exInput = .ok A) :
    ∃ V' st', ExecStmts (YD O) funs [("r", 7), ("proof_cptr", BitVec.ofNat 256 0x44)] exSt
      A.code V' st' .normal := by
  refine (lowering h O funs exSt rfl 7 .normal).2 ?_
  obtain ⟨_, _, rfl⟩ := gen_ok h
  show _ = (Prog.run _ _ exInput.prog).outcome
  decide +kernel

/-- **Non-vacuity, rejecting.** With `r = 3` the third evaluation (3) is not canonical: a run
    ending in a halt exists. -/
theorem exRun_reject (O : Oracles) (funs : FunEnv (YD O)) (A : Artifacts)
    (h : gen exInput = .ok A) :
    ∃ V' st', ExecStmts (YD O) funs [("r", 3), ("proof_cptr", BitVec.ofNat 256 0x44)] exSt
      A.code V' st' .halt := by
  refine (lowering h O funs exSt rfl 3 .halt).2 ?_
  obtain ⟨_, _, rfl⟩ := gen_ok h
  show _ = (Prog.run _ _ exInput.prog).outcome
  decide +kernel

/-- **The all-runs direction used negatively.** With `r = 3` no run of the generated code ends
    normally. -/
theorem exRun_not_normal (O : Oracles) (funs : FunEnv (YD O)) (A : Artifacts)
    (h : gen exInput = .ok A) :
    ¬ ∃ V' st', ExecStmts (YD O) funs [("r", 3), ("proof_cptr", BitVec.ofNat 256 0x44)] exSt
      A.code V' st' .normal := by
  intro hex
  have ho := (lowering h O funs exSt rfl 3 .normal).1 hex
  obtain ⟨_, _, rfl⟩ := gen_ok h
  revert ho
  show ¬ (_ = (Prog.run _ _ exInput.prog).outcome)
  decide +kernel

end Proto

#print axioms Proto.Triple.of_wp
#print axioms Proto.Triple.for_cons
#print axioms Proto.Triple.append
#print axioms Proto.Triple.of_exists
#print axioms Proto.rep_after
#print axioms Proto.FExpr.wpVal
#print axioms Proto.arith_holds
#print axioms Proto.check_holds
#print axioms Proto.readEvals_holds
#print axioms Proto.readEvals_exec_pass
#print axioms Proto.readEvals_exec_reject
#print axioms Proto.Prog.holds
#print axioms Proto.goodProg_wf
#print axioms Proto.badProg_not_wf
#print axioms Proto.lowering
#print axioms Proto.coverage
#print axioms Proto.readEvalsCst_toAst
#print axioms Proto.readEvalsCst_print
#print axioms Proto.exRun_normal
#print axioms Proto.exRun_reject
#print axioms Proto.exRun_not_normal
#print axioms Proto.badInput_gen
#print axioms Proto.WExpr.wpVal
#print axioms Proto.Straight.triple
#print axioms Proto.Straight.holds
#print axioms Proto.Triple.loop
#print axioms Proto.Loop.triple
#print axioms Proto.checkK_holds
#print axioms Proto.arithK_holds
#print axioms Proto.readEvalsK_facts
#print axioms Proto.readEvalsK_triple
#print axioms Proto.checkK_needs
#print axioms Proto.AC.sound
#print axioms Proto.AC.soundL
#print axioms Proto.AC.holds_of_check
#print axioms Proto.AC.allRuns
#print axioms Proto.AC.someRun
#print axioms Proto.AC.rejects_iff
#print axioms Proto.AC.ends_iff
#print axioms Proto.AC.sound_forN
#print axioms Proto.AC.sound_call
#print axioms Proto.AC.checkA_ok
#print axioms Proto.AC.arithA_code
#print axioms Proto.AC.readEvalsA_ok
#print axioms Proto.AC.readEvalsA_sound
#print axioms Proto.AC.readOT_ok
#print axioms Proto.AC.opaqueDemo_sound
#print axioms Proto.AC.excIR_ok
#print axioms Proto.AC.excerpt_sound
#print axioms Proto.AC.excF_ok
#print axioms Proto.AC.holds_ordinary
#print axioms Proto.AC.holds_mayFail
#print axioms Proto.AC.sound_callFlag
#print axioms Proto.AC.sound_callRevert
#print axioms Proto.AC.sites_local
#print axioms Proto.AC.mono_semL
#print axioms Proto.AC.failure_monotone_of_check
#print axioms Proto.AC.excA_erase
#print axioms Proto.AC.excA_ok
#print axioms Proto.AC.excA_sites
#print axioms Proto.AC.excA_ordinary
#print axioms Proto.AC.excA_mayFail
#print axioms Proto.AC.excA_monotone
#print axioms Proto.AC.excB_erase
#print axioms Proto.AC.excB_ok
#print axioms Proto.AC.excB_ordinary
#print axioms Proto.AC.excB_mayFail
#print axioms Proto.AC.excC_erase
#print axioms Proto.AC.excC_ok
#print axioms Proto.AC.excC_ordinary
#print axioms Proto.AC.excC_mayFail
