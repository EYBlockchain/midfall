import Midfall.Compiler.Coverage.SyntaxStageMeasured
import Midfall.Compiler.Coverage.SyntaxCtorProgram
import Midfall.Compiler.Coverage.Flow.AccessAligned
import Midfall.Compiler.Coverage.Flow.AccessBudget

/-! Check the generated whole program with the actual entry locals and first memory instruction. -/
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
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)


def initialVars (v : Decider.Variant) : Vars :=
  if v.pin.isSome then Evaluator.splitVars else [("vk",.key)]

theorem initialVars_ok (v : Decider.Variant) :
    get (initialVars v) "vk" = some .key ∧ wantsPin v (initialVars v) := by
  unfold initialVars wantsPin
  split
  · exact ⟨rfl,fun _ => List.mem_cons_self⟩
  · exact ⟨rfl,fun h => False.elim (‹¬_› h)⟩

theorem Assembly.programAccess (h : Assembly q t gi b cs cfg B)
    (hc : routineCheck gi B (Decider.program gi B v) = true) (hp : PcsReceipt gi B out bs)
    (hn : AllowedNumerator B v (Decider.program gi B v))
    (hf : traceDepth q gi b B + 147 ≤ fuel) :
    analyze (image B) boundary fuel (initialVars v) (Decider.program gi B v) = true := by
  obtain ⟨hv,hq⟩ := initialVars_ok v
  have hh : Runs (image B) boundary (funs (Decider.program gi B v)) (initialVars v) []
      (Decider.program gi B v) Stops fuel := by
    refine Runs.append (h.preloadAccess (h.ready hc) hv).preserves
      (m := traceDepth q gi b B+3) ?_ ?_ ?_
    · rintro ys k ⟨hy,hk⟩
      exact h.afterKeyAccess hc hp hn hy (fun he => hk _ (hq he))
    · have := h.startBound
      unfold traceDepth weightDepth at hf
      omega
    · have := beforeLength gi B
      change (beforeRows gi B).length + (traceDepth q gi b B+3) ≤ fuel
      omega
  exact (hh fuel le_rfl).ok

theorem Assembly.firstAccess (h : Assembly q t gi b cs cfg B) :
    YulSemantics.SyntaxEq.stmtsBeq ((Decider.program gi B v).take 1) [spillGuard] = true := by
  have hh : (renderOf gi B.base.output).pv.memory.transcriptMptr = boundary :=
    h.planned.origin.addresses.transcript
  have hfirst : (Decider.program gi B v).take 1 = [spillGuard] := by
    change (Decider.memoryGuard (renderOf gi B.base.output) ++ _ ++ _ ++ _ ++ _ ++ _).take 1 = _
    rw [Keys.first_line hh]
    rfl
  exact Eq.trans (congrArg (fun body => YulSemantics.SyntaxEq.stmtsBeq body [spillGuard]) hfirst)
    (by decide +kernel)

theorem constructorGuard (l : Constructor.Layout) :
    YulSemantics.SyntaxEq.stmtsBeq ((Constructor.program l).take 1) [spillGuard] = true := by
  kernel_rfl

def measured (q : DeciderRequest.Input) (gi : DeciderRequest.Model) (b : Nat) (B : Bundle) :=
  max ((Syntax.Smoke.size B.base.output.out.model).words+180) (traceDepth q gi b B+147)

#assert_axioms initialVars_ok [propext] native []
#assert_axioms Assembly.programAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.firstAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorGuard [propext, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
