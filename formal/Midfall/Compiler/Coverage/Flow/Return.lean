import Midfall.Compiler.Coverage.Flow.Survive
import Midfall.Compiler.Coverage.SyntaxAssembly
import Midfall.Compiler.Decider.Read

/-! Account for the returned quotient scalar and selector frame in the external QVM mode. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Solidity (Bundle)
open DeciderRequest (Input)

variable {R : Render r G₁z G2fold G₁z} {z : Site} {cfg : VerifierMemoryLayoutConfig}
  {fuel : Nat} {b : Bundle} {gi : DeciderRequest.Model} {q : Input} {t : Decider.Target}
  {a k : Nat} {cs : Array Nat}

open PlanNew (pn)

open Midfall.Generator.QuotientFold
open Solidity (Artifact)

variable {l : Vm.Plan} {ext : QuotientExternal}

theorem external_length (h : l.quotientExternalFrame = .ok ext) :
    ext.outputLen = 64 + l.sortedSimple.length * 32 := by
  unfold LoweringPlan.quotientExternalFrame quotientExternalFrame at h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  cases h
  rfl

theorem external_frame {blocks : Vm.Plan → Bool → QuotientComputationBlocks} {tr ex : Bool}
    {render : QuotientRendering}
    (h : LoweringPlan.quotientRendering blocks l tr ex = .ok render)
    (he : render.intoTemplateParts.1 = some ext) :
    l.quotientExternalFrame = .ok ext := by
  unfold LoweringPlan.quotientRendering at h
  split at h
  · obtain ⟨_,hf,h⟩ := Certified.cert_except_bind_ok h
    cases h
    cases he
    exact hf
  · split at h
    · cases h
      cases he
    · obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
      cases h
      cases he

theorem return_safe {o : CertOut} (ho : Origin z o.out.plan cfg) (hb : Built gi o)
    (hs : o.out.plan.sortedSimple.length ≤ z.s.simple) :
    Middle.returnEnd o ≤ z.v := by
  unfold Middle.returnEnd
  split
  · exact Nat.zero_le _
  · rename_i ext he
    obtain ⟨_,hr,hm⟩ := (Syntax.assembly hb).rendering
    have hn := external_length (external_frame hr (hm.external.symm.trans he))
    rw [hn,ho.scratch.qreturn,Site.v,WirePlan.top]
    omega

#assert_axioms return_safe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
