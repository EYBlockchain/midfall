import Midfall.Compiler.Coverage.Flow.AccessKeyQvm
import Midfall.Compiler.Coverage.Flow.AccessKeyDirect

/-! All three lowering paths emit safe verification key labels and headers. -/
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

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}


namespace Flow.KeyEmission

open Syntax (Comment)
open Syntax.Key (Named Comments named_append)
open Generator.QuotientFold Generator.QuotientBlocks Generator.PlanNew
variable {i : Vk.Inputs} {v u : Halo2VerifyingKey}
    {env : VkBuildEnv QuotientProgramPlan} {codecs : VkPointCodecs G₁z G2fold}
    {n k : Nat} {s : String} {xs ys : Vk.Constants} {xs' : List Word256}
    {f : Features} {st st' : VkReservationState} {gs : Direct.Gates}
    {m : ConstraintSystemMeta} {l : Vm.Plan} {gc : GeneratorConfig}
    {o : CertOut} {typed : Bool} {db : Direct.Build}

theorem lowered {ar : Solidity.Artifact} (h : Decider.Lowered gi ar) :
    Extra ar.output.out.plan.vk := by
  cases h with
  | @qvm o g =>
    change Extra o.out.plan.vk
    cases g with
    | relative g =>
      obtain ⟨_,_,_,_,hv,hc,_,hp⟩ := g.lowering
      rw [hp.key]
      exact relative (base hv) hc
    | original g =>
      obtain ⟨_,w,_,hv,_,ha⟩ := generate_spec g
      have hk : o.out.plan.vk = w := plan_vk_of_generateAll ha
      rw [hk]
      exact original hv
  | direct g _ _ =>
    obtain ⟨_,_,hv,_⟩ := g.key
    exact direct hv

#assert_axioms lowered [propext, Classical.choice, Quot.sound] native []
end Flow.KeyEmission
end

end Midfall.CheckedGenerator.Coverage
