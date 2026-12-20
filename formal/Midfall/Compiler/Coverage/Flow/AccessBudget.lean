import Midfall.Compiler.Coverage.Flow.AccessBudgetWhole

/-! Derive a constant depth bound from the admissible PCS inputs before running the permission checker. -/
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

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}

theorem Assembly.pcsBudgetSmall (h : Assembly q t gi b cs cfg B)
    (hs : Payload.Sites gi.vk b cs) :
    4096 + Syntax.Budget.count 64 ((renderOf gi B.base.output).slice .pcs) ≤ 2^36 := by
  obtain ⟨z,bs,hp⟩ := h.pcsPlan
  have hh := h.pcsSpecs hs
  rw [h.pcsSlice hp]
  exact Flow.PcsBudget.total h.pcsInputs.1.supply (hh.ready hp)
    (fun _ hx => hh.small hp hx) (hh.pcsTyped hp true)

theorem Assembly.pcsBudget (h : Assembly q t gi b cs cfg B)
    (hs : Payload.Sites gi.vk b cs) :
    4096 + Syntax.Budget.count 64 ((renderOf gi B.base.output).slice .pcs) ≤ 2^48 :=
  (h.pcsBudgetSmall hs).trans (by decide)

theorem Assembly.pcsAccess (h : Assembly q t gi b cs cfg B) (hs : Payload.Sites gi.vk b cs)
    (he : Syntax.Access.External key fs) (hx : "success" ∈ keys xs) (hr : "r" ∈ keys xs)
    (heap : Heap) :
    Runs key boundary fs xs heap ((renderOf gi B.base.output).slice .pcs) (Same xs) (2^36) := by
  obtain ⟨_,_,hp⟩ := h.pcsTotal hs
  exact (hp.permitted he hx hr heap).cost (h.pcsBudgetSmall hs)

#assert_axioms Assembly.pcsBudgetSmall [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsBudget [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.pcsAccess [propext, Classical.choice, Quot.sound] native []
end

end Midfall.CheckedGenerator.Coverage
