import Midfall.Compiler.Coverage.SyntaxStageTail

/-! A measured budget for all remaining blocks after verification-key loading. -/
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


def weightDepth (q : DeciderRequest.Input) (gi : DeciderRequest.Model) (b : Nat) (B : Bundle) :=
  q.instances + b + pcsDepth gi B + 1600512

def traceDepth (q : DeciderRequest.Input) (gi : DeciderRequest.Model) (b : Nat) (B : Bundle) :=
  5 * Flow.flowFuel q.key q.instances + weightDepth q gi b B

theorem Assembly.traceSize (h : Assembly q t gi b cs cfg B) :
    (staging q gi b cs B).cost ≤ Flow.flowFuel q.key q.instances ∧
    ((renderOf gi B.base.output).slice .transcriptParser).length ≤ Flow.flowFuel q.key q.instances := by
  obtain ⟨_,_,hr⟩ := h.planned.fit.run false Flow.mismatch
  have he : (staging q gi b cs B).cost ≤ Flow.flowFuel q.key q.instances :=
    Flow.fuel_of h.planned.initial _ h.planned.points
  rw [h.rows]
  exact ⟨he,(Flow.size (hr _ le_rfl)).le.trans he⟩

theorem Assembly.afterRowsAccess (h : Assembly q t gi b cs cfg B)
    (hr : Ready (image B) B whole) (hp : PcsReceipt gi B out bs)
    (hn : AllowedNumerator B v whole) (hh : ongoing B xs heap) (hq : wantsPin v xs) :
    Runs (image B) boundary (funs whole) xs heap
      (afterRows gi B v) Stops (weightDepth q gi b B) := by
  refine Runs.append (h.weightsAccess hr hh).preserves (m := 1600002+pcsDepth gi B) ?_ ?_ ?_
  · rintro ys k ⟨hy,hk⟩
    exact h.postAccess hr hp hn hy (fun he => hk _ (hq he))
  · change max q.instances 1 + (staging q gi b cs B).s.rotation.natAbs + 308 ≤ _
    unfold staging weightDepth
    rw [Flow.site_rotation]
    omega
  · rw [h.weightBound.2]
    unfold weightDepth
    omega

theorem Assembly.parsingAccess (h : Assembly q t gi b cs cfg B)
    (hr : Ready (image B) B whole) (hp : PcsReceipt gi B out bs)
    (hn : AllowedNumerator B v whole) (hh : ongoing B xs heap) (hq : wantsPin v xs) :
    Runs (image B) boundary (funs whole) xs heap
      (parsing gi B v) Stops (traceDepth q gi b B) := by
  have hu := h.traceSize
  refine Runs.append (h.rowsAccess hr hh).preserves (m := weightDepth q gi b B) ?_ ?_ ?_
  · rintro ys k ⟨hy,hk⟩
    exact h.afterRowsAccess hr hp hn hy (fun he => hk _ (hq he))
  · unfold Trace.budget traceDepth weightDepth
    omega
  · unfold traceDepth
    omega

theorem Assembly.afterKeyAccess (h : Assembly q t gi b cs cfg B)
    (hc : routineCheck gi B whole = true) (hp : PcsReceipt gi B out bs)
    (hn : AllowedNumerator B v whole) (hh : ongoing B xs heap) (hq : wantsPin v xs) :
    Runs (image B) boundary (funs whole) xs heap
      (afterKey gi B v) Stops (traceDepth q gi b B+3) := by
  refine Runs.append (h.carryAccess hc hh).preserves (m := traceDepth q gi b B) ?_ ?_ ?_
  · rintro ys k ⟨hy,hk⟩
    exact h.parsingAccess (h.ready hc) hp hn hy (fun he => hk _ (hq he))
  · unfold traceDepth weightDepth
    omega
  · have := carryLength gi B
    omega

#assert_axioms Assembly.traceSize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.afterRowsAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.parsingAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.afterKeyAccess [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
