import Midfall.Compiler.Coverage.Flow.PcsSimPublished
import Midfall.Compiler.Coverage.Flow.PcsSimAccess

/-! Connect the native symbolic checks directly to the production body used by the verifier assembler. -/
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

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

/-- All receipts concern the same plan, the same binding, the same generated blocks,
and the exact inlined production slice. -/
structure PcsReceipt (gi : DeciderRequest.Model) (B : Bundle)
    (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping) : Prop where
  opening : Opening.check gi.vk B.base.output B.reads ((renderOf gi B.base.output).slice .pcs) = true
  carried : Accumulator.pcsCheck gi.vk B.base.output B.reads ((renderOf gi B.base.output).slice .pcs) = true
  pcs : Syntax.Pcs.Gives B.base.output.out.model.pcsComputations (viewOf gi B.base)
  emitted : emitPcsFromPlan (viewOf gi B.base) =
    [.block ((Flow.PcsSim.code B.base.output.out.plan out bs).map YulSemantics.Stmt.block)]
  typed : ∀ x ∈ Flow.PcsSim.code B.base.output.out.plan out bs,
    Syntax.Typing.region 62 Syntax.Typing.common Syntax.Typing.main x = true
  memory : ∀ x ∈ Flow.PcsSim.code B.base.output.out.plan out bs,
    Syntax.Access.Pcs (Inline.inlineContractConstants (constTableOf B.base.output.out.model) x)
  permitted : Flow.PcsSim.Permitted ((renderOf gi B.base.output).slice .pcs)

theorem PcsReceipt.markers (h : PcsReceipt gi B out bs) : Ending.Markers gi B :=
  fun _ => h.carried

theorem PcsReceipt.regions (h : PcsReceipt gi B out bs) :
    ∃ blocks : List Source.Body, emitPcsFromPlan (viewOf gi B.base) =
        [.block (blocks.map YulSemantics.Stmt.block)] ∧
      ∀ x ∈ blocks, Syntax.Typing.region 62 Syntax.Typing.common Syntax.Typing.main x = true :=
  ⟨_,h.emitted,h.typed⟩

theorem Assembly.pcs (h : Assembly q t gi b cs cfg B) (hs : Payload.Sites gi.vk b cs)
    (hp : Pcs.Planned B.base.output.out.plan.meta_ B.base.output.out.plan.data out bs)
    (hm : memoryRequirements B.base.output.out.plan.meta_ B.base.output.out.plan.data =
      .ok B.base.output.out.plan.memory.pcs) :
    PcsReceipt gi B out bs := by
  have hf := h.pcsSpecs hs
  obtain ⟨pro,pr⟩ := hf.prepared (δ := gi.E.delta) hp
  obtain ⟨hr,hg⟩ := h.pcsInputs
  have hw := Flow.PcsSim.geometry h.frame hp h.realized.reserve.syntax_ok hm h.realized.short
  have ha : Flow.PcsSim.Assembly gi.vk gi.cfg.numInstances b cs (Pcs.needed (schedule gi.vk b cs))
      cfg B.base.output out bs gi.E.delta pro (constTableOf B.base.output.out.model) :=
    ⟨hf,hp,pr,hw,hr,hg⟩
  obtain ⟨h₁,h₂,h₃⟩ := ha.checked (hf.seated.weights _ hf.evals)
  refine ⟨?_,?_,h.pcsText hs hp,h.pcsEmitted hp,hf.pcsTyped hp true,h₃,?_⟩
  · rw [h.pcsReads,h.pcsSlice hp]
    exact h₁
  · rw [h.pcsReads,h.pcsSlice hp]
    exact h₂
  · rw [h.pcsSlice hp]
    exact ha.permitted

theorem Assembly.pcsPlan (h : Assembly q t gi b cs cfg B) :
    ∃ out bs, Pcs.Planned B.base.output.out.plan.meta_ B.base.output.out.plan.data out bs := by
  have ha := h.frame
  have hd : B.base.output.out.plan.data.dummyEvalWords = [] := by rw [ha.allocated]; rfl
  rw [ha.origin.metadata]
  exact Pcs.sizing ha.initial ha.available hd

#assert_axioms PcsReceipt.markers [propext, Classical.choice, Quot.sound] native []
#assert_axioms PcsReceipt.regions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsPlan [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
