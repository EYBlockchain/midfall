import Midfall.Compiler.Coverage.Flow.PcsSimChecks

/-! Uniform symbolic PCS execution and access coverage, for both source quotient implementations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances
open YulSemantics.EVM
open Coverage.Syntax

attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace PcsProof

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

noncomputable section

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {cs : Source.Table} {v : Key} {n a k : Nat} {chunks : Array Nat}
    {cfg : VerifierMemoryLayoutConfig} {o : CertOut} {δ : Fr r}

/-- Checking the real generated PCS body and its accumulator frame is total. No premise
asks for successful symbolic execution or a proof supplied by the generator. -/
theorem Specs.checked (h : Specs v n a chunks k cfg o.out.plan)
    (hp : Pcs.Planned o.out.plan.meta_ o.out.plan.data out bs)
    (hm : memoryRequirements o.out.plan.meta_ o.out.plan.data = .ok o.out.plan.memory.pcs)
    (hc : Syntax.Reserve cfg) (hl : o.out.plan.vk.len < 2^96)
    (hw : Weights.check v o.out.plan (Bind.binding v (schedule v a chunks) o.out.plan δ) = true)
    (hr : PcsSim.Literals cs o.out.plan) (hg : PcsSim.PairInputs.Gas cs) :
    let l := o.out.plan
    let b := Bind.binding v (schedule v a chunks) l δ
    let blocks := PcsCode.blocks l.meta_ l.data l.memory out bs true
    let body := Inline.inlineContractConstants cs [.block (blocks.map YulSemantics.Stmt.block)]
    Opening.check v o b body = true ∧ Accumulator.pcsCheck v o b body = true ∧
    ∀ x ∈ blocks, Syntax.Access.Pcs (Inline.inlineContractConstants cs x) := by
  obtain ⟨pro,hp'⟩ := h.prepared (δ := δ) hp
  have ha : PcsSim.Assembly v n a chunks k cfg o out bs δ pro cs :=
    ⟨h,hp,hp',PcsSim.geometry h.toFrame hp hc hm hl,hr,hg⟩
  exact ha.checked hw

#assert_axioms Specs.checked [propext, Classical.choice, Quot.sound] native []
end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow

