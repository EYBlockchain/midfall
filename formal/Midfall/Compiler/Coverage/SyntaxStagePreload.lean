import Midfall.Compiler.Coverage.SyntaxStageRoutines

/-! Discharge the shared key-loading and optional accumulator paths. -/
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


def funs (whole : Source.Body) : Funs := [hoist evm whole]

def image (B : Bundle) : Option (List UInt8) :=
  some B.base.output.out.plan.vk.runtimeBytes.data.toList

def beforeRows (gi : DeciderRequest.Model) (B : Bundle) :=
  let R := renderOf gi B.base.output
  preload R (functions R)

def startCost (gi : DeciderRequest.Model) (B : Bundle) :=
  let R := renderOf gi B.base.output
  (functions R).length+(PointCheck.plan R.pv).prefixG1Count+256

theorem Assembly.preloadAccess (h : Assembly q t gi b cs cfg B)
    (hr : Ready (image B) B whole) (hv : get xs "vk" = some .key) :
    Runs (image B) boundary (funs whole) xs heap (beforeRows gi B)
      (ongoing B) (startCost gi B) := by
  let R := renderOf gi B.base.output
  have hk : Accumulator.KeyFacts R B.base.extra :=
    ⟨h.plan.constants,h.plan.positions,h.plan.key,h.plan.env.domainN.2,h.plan.wire⟩
  exact Keys.preload_ok hk h.vk_floor h.planned.origin.addresses.transcript
    h.pointShape (header_locals R) hr.external hv

theorem Assembly.carryAccess (h : Assembly q t gi b cs cfg B)
    (hc : routineCheck gi B whole = true) (hh : ongoing B xs heap) :
    Runs key boundary (funs whole) xs heap (carryCode (renderOf gi B.base.output))
      (ongoing B) 20000 := by
  have hr := h.ready (key := key) hc
  change Runs _ _ _ _ _ (if gi.cfg.accumulator.isSome then Accumulator.guardCode else []) _ _
  rcases h.accepted.form with he|he
  · rw [he]
    exact (Runs.nil hh).cost (by decide)
  · obtain ⟨i,he,hn,_⟩ := he.acc
    have hq : i+12 = (staging q gi b cs B).n := by rw [hn,h.denotes.fields.2.1]; rfl
    have hl := Ending.acc_fit h.planned.origin h.planned.edge_cap h.planned.fit hq
    simp only [routineCheck,he,Bool.and_eq_true] at hc
    rw [he]
    exact Permission.Carry.permissions hc.1.1.1.2 hr.fails hh.1 hh.2 hl h.vk_floor

#assert_axioms Assembly.preloadAccess [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.carryAccess [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
