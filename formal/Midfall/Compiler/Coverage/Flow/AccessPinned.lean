import Midfall.Compiler.Coverage.Flow.AccessCallBody
import Midfall.Compiler.Coverage.Flow.AccessLinear
import Midfall.Compiler.Coverage.External.Arrange

/-! External call and common linearization after the pinned verifier’s inverse guards. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

open YulSemantics (hoist)
open Syntax.Access Permissions

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

variable {ext : QuotientExternal} {pin : Evaluator.Pin}

theorem Assembly.callerAccess (h : Assembly q (.external pin) gi b cs cfg B)
    (hb : Coverage.External.Bounds (Coverage.External.here q gi b cs B) B.base.output.out.plan ext)
    (hf : Fails key fs) (he : "quotientEvaluator" ∈ keys xs) (heap : Heap) :
    Runs key boundary fs xs heap (Evaluator.caller B.base.output.out.plan ext (some pin))
      (Keep xs) 172 := by
  have hp := h.planned
  have hw := Coverage.External.ports hb hp.origin h.sorted h.simple hp.edge_cap
  have hl : boundary ≤ (Evaluator.ports B.base.output.out.plan ext).output := by
    change 4096 ≤ B.base.output.out.plan.memory.quotientReturnMptr
    rw [hp.origin.scratch.qreturn]
  exact ClosingAccess.caller (ClosingAccess.callSpace hw hl (h.sorted.trans h.simple)) hf he

theorem Assembly.pinnedAccess (h : Assembly q (.external pin) gi b cs cfg B)
    (hb : Coverage.External.Bounds (Coverage.External.here q gi b cs B) B.base.output.out.plan ext)
    (hf : Fails key fs) (he : "quotientEvaluator" ∈ keys xs) (hr : "r" ∈ keys xs) (heap : Heap) :
    Runs key boundary fs xs heap
      (Evaluator.caller B.base.output.out.plan ext (some pin) ++ Evaluator.linear B.base.output)
      (Same xs) 1600000 := by
  apply Runs.keeping (h.callerAccess hb hf he heap) (n := 132) _ (by decide)
    (by change 1 + 132 ≤ 1600000; decide)
  exact fun k => h.linearAccessSmall hr k

#assert_axioms Assembly.callerAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pinnedAccess [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
