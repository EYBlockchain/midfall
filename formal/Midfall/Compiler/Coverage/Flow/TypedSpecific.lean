import Midfall.Compiler.Coverage.Flow.TypedPlanned
import Midfall.Compiler.Coverage.SyntaxStageLayout

/-! Validate the concrete output and prove that its key carries all indexed gate coefficients. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 350000

noncomputable section

namespace Flow.TypedPlan

open Generator.QuotientBlocks Generator.QuotientFold Generator.PlanNew
open Generator.QuotientEvaluator
open Qvm.Emit.Check
open Pcs (needed)
open Direct (Gates Families Build)
open Release

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {c : Codegen.Target} {x : Pinned.Request}
  {b n k u : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {v : Key} {i : Vk.Inputs} {s : Streams} {δ : FrR} {f : FieldCtx FrR}
  {m : VerifierMemoryLayout} {a : ConstraintSystemMeta} {vk : Halo2VerifyingKey}
  {gs : Gates} {d : Direct.Layout} {db : Build} {l : Vm.Plan} {o : Direct.Product}
  {parts : QuotientIdentityParts} {fs : Families} {recd : FoldRecord}
  {pcs : PcsMemoryRequirements} {gc : GeneratorConfig} {fp : H256}
  {jobs : List (List String)} {enc : Option Generator.AccumulatorEncoding}

theorem layoutEq (s : Streams) (n : Nat) (vk : Halo2VerifyingKey)
    (cfg : VerifierMemoryLayoutConfig) (db : Build) :
    let l := plan s n vk cfg (some db)
    layout s n vk cfg = Direct.layoutOf (Vm.frame l) l.memory (pn l.vkMptr + 32*31) 0 := by
  have he : pn ((Qvm.Emit.Check.start s n).add 31) = pn (Qvm.Emit.Check.start s n) + 32*31 := by
    rw [Qvm.Emit.Check.start,Flow.offset_add,Flow.pn_offset,Flow.pn_offset,Nat.mul_comm 31]
  rw [layout,he]
  rfl

theorem carries (i : Vk.Inputs) (gs : Gates) :
    let vk := Vk.direct i (Direct.table gs)
    1 + 32 * (31 + vk.quotientConstWords) ≤ vk.runtimeBytes.size := by
  dsimp only
  rw [Halo2VerifyingKey.runtimeBytes_size,Halo2VerifyingKey.len]
  simp only [Vk.direct,List.length_append,List.length_map,Vk.header_length]
  omega

theorem specific (hg : Direct.Generated gi o) (hf : Relative.Frame gi b cs cfg o.result)
    (hr : Payload.Realized gi b cs cfg o.result)
    (hp : o.result.out.plan.vkMptr = Qvm.Emit.Check.start (schedule gi.vk b cs) gi.cfg.numInstances)
    (hk : o.result.out.plan.vk = Vk.direct (buildOf gi b cs) (Direct.table o.build.gs))
    (hl : o.build.layout = Direct.layoutOf (Vm.frame o.result.out.plan)
      o.result.out.plan.memory (pn o.result.out.plan.vkMptr + 32*31) 0)
    (hc : cfg.quotientStateWords = 2 + o.build.layout.count)
    (hn : o.result.out.plan.meta_.protocol.quotient.gates = o.build.gs.length)
    (hm : Qvm.Artifact.Built o.result.out.plan (.direct o.build.render) jobs
      o.result.out.model) : Direct.Specific o := by
  have hh : o.build.gs.length ≤ o.build.layout.count := by
    rw [←hn,hg.plan.count,QuotientIdentityPlan.total]
    omega
  obtain ⟨hw,hy,hd⟩ := layoutCheckTyped hg hf hr hp hk hl hc hh
  refine ⟨hw.valid,hy,hd,hn,hm.direct,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hm.program]; rfl
  · rw [hm.external]; rfl
  · rw [hk]; rfl
  · rw [hk]; rfl
  · rw [hk]; rfl
  · rw [hl,hk]; rfl
  · rw [hk]; exact carries _ _
  · rw [hk]; exact Vk.direct_carried _ _

#assert_axioms layoutEq [propext, Classical.choice, Quot.sound] native []
#assert_axioms carries [propext, Classical.choice, Quot.sound] native []
#assert_axioms specific [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
