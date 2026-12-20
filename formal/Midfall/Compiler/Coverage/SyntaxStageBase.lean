import Midfall.Compiler.Coverage.SyntaxStageQvm

/-! The disclosed basis and its canonical point recover the original inline model, with the original ABI boundary. -/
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

open Direct (Write)
variable {o : Direct.Product} {family : Source.Body} {d : Direct.Build}
  {g : Optimized.Emit.Generated} {opts : Optimized.Options}

variable {x : Release.Pinned.Request} {c : Codegen.Target} {m : Solidity.Mode}
  {rel : Bool} {ar : Release.Artifact}

/-- Re-express a full disclosed input with the corresponding canonical public point. -/
def sourceInput (x : Release.Pinned.Request) : DeciderRequest.Input :=
  ⟨x.key,x.instances,none,x.tag,
    some (x.basis,⟨(g2foldFrame x.sG2).1,Ceremony.readG2_point x.sG2⟩)⟩

theorem sourceDenotes (x : Release.Pinned.Request) (ht : t.pin = none) :
    (sourceInput x).Denotes t x.input := by
  cases t with
  | external => contradiction
  | qvm | direct | optimized => exact ⟨x.sG2,rfl,rfl⟩

theorem sourceAdvertised (h : BaseAdvertised c x)
    (hl : Legal t) : Advertised t (sourceInput x) := by
  exact ⟨h.circuit,⟨x.sG2,rfl,h.setup⟩,by simp [Suffix,sourceInput],hl⟩

theorem abiRelease (gi : DeciderRequest.Model) (B : Bundle) (hf : 26 ≤ fuel) :
    analyze none boundary fuel [] (Decider.abi (renderOf gi B.base.output)) = true := by
  let R := renderOf gi B.base.output
  have hh : Runs none boundary [[]] [] [] (Decider.abi R) (Keep []) 26 :=
    Exec.one (Exec.reject (abi_guard R.pv.proofLayout.proofEnd).single
      (fun _ => pfx_error _ (by decide))) (by decide)
  exact (hh fuel hf).ok

#assert_axioms sourceDenotes [propext, Classical.choice, Quot.sound] native []
#assert_axioms sourceAdvertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms abiRelease [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
