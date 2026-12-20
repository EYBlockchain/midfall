import Midfall.Compiler.Coverage.External.Total
import Midfall.Compiler.Coverage.SyntaxStageDirect
import Midfall.Compiler.Coverage.SyntaxStagePinned
import Midfall.Compiler.Coverage.Flow.AccessKeyParsed

/-! A selected code path passes the executable decider on the reconstructed files. -/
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


def job (gi : DeciderRequest.Model) (B : Bundle) (v : Decider.Variant) : Decider.Build :=
  ⟨B,v,v.files gi B⟩

theorem Assembly.checkedCompile (h : Assembly q t gi b cs cfg B)
    (hp : PcsReceipt gi B out bs) (he : Emitted gi B v)
    (hs : Decider.select B t = some v)
    (hv : Decider.evaluate fuel gi B v = true)
    (hf : measured q gi b B ≤ fuel) :
    Decider.compile fuel gi t B = some (job gi B v) := by
  obtain ⟨hi,hst,hr⟩ := h.inspection hp h.keyParsed he hf
  have ok : Decider.validate fuel gi B v (v.files gi B) = true := by
    simp only [Decider.validate,hv,hst,hr,hi,Bool.and_self]
  simp only [Decider.compile,hs,Option.bind_eq_bind,Option.bind_some,ok,ite_true]
  rfl

theorem Assembly.attempted {rel : Bool} (h : Assembly q t gi b cs cfg B)
    (ha : Advertised t q) (hl : Decider.plan gi t.mode rel = some B)
    (hp : PcsReceipt gi B out bs) (he : Emitted gi B v)
    (hs : Decider.select B t = some v)
    (hv : Decider.evaluate fuel gi B v = true)
    (hf : measured q gi b B ≤ fuel) :
    Decider.attempt fuel gi t rel = some (job gi B v) := by
  have hc := h.checkedCompile hp he hs hv hf
  simp only [Decider.attempt,ha.admitted h.denotes,hl,Option.bind_eq_bind,
    Option.bind_some,ite_true,hc]

#assert_axioms Assembly.checkedCompile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.attempted [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
