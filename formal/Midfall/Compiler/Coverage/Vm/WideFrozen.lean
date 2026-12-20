import Midfall.Compiler.Coverage.Vm.WideJoint

/-! Distinguish the old body used by ValidW from the exact program that the checked source parser sees. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] wideG1 wideG2
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

open Midfall.Lowering.GenAst (emitHelpers emitAccumulatorHelpers emitSlicesM)
open Source (Body)

def beginsValidation : Body → Bool
  | .funDef n _ _ _ :: _ => n == "validate_public_accumulator"
  | _ => false

/-- In an accumulator build the active generator emits the missing
validation function immediately before the two assembly locals. -/
theorem carried_prefix {pv : PlanView} {m : Model} {tail : Body} {i : Nat}
    {l : Vm.Plan} :
    (Accumulator.rawHelpers l i ++ (mainLocals ++ tail)) ≠
    emitAccumulatorHelpers ++ (mainLocals ++ emitSlicesM pv (partialCtxOfVerifier m)) := by
  intro he
  simp only [Accumulator.rawHelpers,List.append_assoc] at he
  have hc := List.append_cancel_left he
  have hm := congrArg beginsValidation hc
  change true = false at hm
  contradiction

/-- Without an accumulator, the first checked block after the locals
begins with the point-range length check. The legacy body immediately
begins the VK code-size and hash check. -/
def firstLt : Body → Bool
  | .block (.cond (.builtin .lt _) _ :: _) :: _ => true
  | _ => false

theorem plain_prefix (pv : PlanView) (m : Model) (tail : Body) :
    PointCheck.body pv ++ tail ≠ emitSlicesM pv (partialCtxOfVerifier m) := by
  intro h
  have e := congrArg firstLt h
  change true = false at e
  contradiction

theorem different (gi : Backend.Input) (b : Solidity.Bundle) (z : Decider.Variant) :
    let R := renderOf gi b.base.output
    Decider.rawMain gi b z ≠ mainAsmRaw R.pv R.model := by
  intro R he
  unfold Decider.rawMain Decider.rawFunctions mainAsmRaw at he
  dsimp only at he
  simp only [List.append_assoc] at he
  have h := List.append_cancel_left (List.append_cancel_left he)
  cases eq : gi.cfg.accumulator with
  | none =>
    change (renderOf gi b.base.output).cfg.accumulator = none at eq
    rw [eq] at h
    exact plain_prefix R.pv R.model _ (List.append_cancel_left (List.append_cancel_left h))
  | some enc =>
    change (renderOf gi b.base.output).cfg.accumulator = some enc at eq
    rw [eq] at h
    exact carried_prefix (pv := R.pv) (m := R.model) (l := R.plan) (i := enc.offset) h

theorem parsed_different (h : Decider.Built fuel gi t job v) :
    Decider.Shell.verifier t.pin job.files.verifier = some v ∧
    v.second = Decider.rawMain gi job.bundle job.variant ∧
    v.second ≠ mainAsmRaw (job.render gi).pv (job.render gi).model := by
  refine ⟨h.parsed.2,h.source.two,?_⟩
  rw [h.source.two]
  exact different gi job.bundle job.variant

#assert_axioms carried_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms plain_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms different [propext, Classical.choice, Quot.sound] native []
#assert_axioms parsed_different [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
