import Midfall.Compiler.Coverage.Flow.PcsSimComplete
import Midfall.Compiler.Coverage.Assembly
import Midfall.Compiler.Coverage.SyntaxSupply

/-! Obtain the PCS constants, gas literals and resolved binding from the actual verifier assembly. -/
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

theorem Flow.PcsSim.gas {pv : PlanView} {m : Model} {extra : Source.Table}
    (p : Solidity.Parameters pv m extra) (ht : m.templateConstants = templateConstantsDefault) :
    Flow.PcsSim.PairInputs.Gas (constTableOf m) := by
  constructor
  · refine Eq.trans (Flow.get_shared (v := m.templateConstants.gas.g1msmOnePair) p
      (by decide +kernel) (by kernel_rfl)) ?_
    rw [ht]; rfl
  · refine Eq.trans (Flow.get_shared (v := m.templateConstants.gas.g1add) p
      (by decide +kernel) (by kernel_rfl)) ?_
    rw [ht]; rfl

theorem Assembly.pcsInputs (h : Assembly q t gi b cs cfg B) :
    Flow.PcsSim.Literals (constTableOf B.base.output.out.model) B.base.output.out.plan ∧
    Flow.PcsSim.PairInputs.Gas (constTableOf B.base.output.out.model) := by
  have hp := h.published
  have ha := Syntax.assembly (Flow.built h.plan.lowered)
  have hs : Syntax.Typing.Supply Syntax.Typing.common (constTableOf B.base.output.out.model) := by
    rw [←hp.anchors.table]
    exact Syntax.Typing.public_names hp.printable (Syntax.Typing.artifact _)
  exact ⟨Flow.PcsSim.literals rfl h.frame.addrs.vk ha.header hp.params hs,
    Flow.PcsSim.gas hp.params ha.template⟩

theorem Assembly.pcsReads (h : Assembly q t gi b cs cfg B) :
    B.reads = Flow.Bind.binding gi.vk (schedule gi.vk b cs) B.base.output.out.plan gi.E.delta := by
  have hf := h.frame.toAssembler
  exact Option.some.inj (h.plan.resolved.symm.trans (hf.seated.binds _ hf.evals hf.origin hf.fit))

theorem Assembly.pcsSpecs (h : Assembly q t gi b cs cfg B) (hs : Payload.Sites gi.vk b cs) :
    Flow.PcsProof.Specs gi.vk gi.cfg.numInstances b cs (Pcs.needed (schedule gi.vk b cs))
      cfg B.base.output.out.plan :=
  ⟨h.frame,hs.distinct⟩

#assert_axioms Flow.PcsSim.gas [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsInputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsReads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsSpecs [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
