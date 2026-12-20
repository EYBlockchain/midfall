import Midfall.Compiler.Coverage.SyntaxStagePreload
import Midfall.Compiler.Coverage.SyntaxStageRows

/-! Input-derived upper bounds for the prefix, both loops and their top-level lengths. -/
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


open Syntax.Access.Trace (budget)

theorem inlineLength (table : Source.Table) (body : Source.Body) :
    (Inline.inlineContractConstants table body).length = body.length :=
  Backend.Lex.inline_length 63 table [] body

theorem functionsLength (gi : DeciderRequest.Model) (B : Bundle) :
    (functions (renderOf gi B.base.output)).length ≤ 128 := by
  let R := renderOf gi B.base.output
  change (functions R).length ≤ 128
  simp only [functions,inlineLength,Decider.rawFunctions]
  cases R.cfg.accumulator <;> apply of_decide_eq_true <;> kernel_rfl

theorem beforeLength (gi : DeciderRequest.Model) (B : Bundle) :
    (beforeRows gi B).length ≤ 144 := by
  let R := renderOf gi B.base.output
  change (preload R (functions R)).length ≤ 144
  simp only [preload,Accumulator.keyBlock,List.length_append,inlineLength]
  have hf : (functions R).length ≤ 128 := functionsLength gi B
  have ht : (Accumulator.rawKey R.pv).length = 1 := by kernel_rfl
  have hp : LoweringV3.pfxTail.length ≤ 12 := by decide
  have hg : (Decider.memoryGuard R).length = 1 := rfl
  have hb : (PointCheck.body R.pv).length = 1 := rfl
  omega

theorem carryLength (gi : DeciderRequest.Model) (B : Bundle) :
    (carryCode (renderOf gi B.base.output)).length ≤ 3 := by
  simp only [carryCode]
  split <;> decide

theorem Assembly.startBound (h : Assembly q t gi b cs cfg B) :
    startCost gi B ≤ 65536 := by
  have ht := h.planned.taken h.denotes h.plan
  have hh := h.planned.initial.commitments
  have hf := functionsLength gi B
  simp only [startCost,PointCheck.plan,ht.offsets,Flow.Site.prefix_eq,Flow.site,Flow.ofInput]
  omega

theorem Assembly.traceBound (h : Assembly q t gi b cs cfg B) :
    budget (staging q gi b cs B).cost ≤ 2^35 ∧
    ((renderOf gi B.base.output).slice .transcriptParser).length ≤ 2^33 := by
  obtain ⟨_,_,hr⟩ := h.planned.fit.run false Flow.mismatch
  have hn := Flow.size (hr _ le_rfl)
  have he : (staging q gi b cs B).cost ≤ Flow.flowFuel q.key q.instances :=
    Flow.fuel_of h.planned.initial _ h.planned.points
  have hi := h.planned.initial.key.instances
  rw [h.rows]
  unfold Flow.flowFuel at he
  unfold budget staging at *
  omega

theorem Assembly.weightBound (h : Assembly q t gi b cs cfg B) :
    let R := renderOf gi B.base.output
    ((staging q gi b cs B).weights R.pv.k).count+308 ≤ 2^34 ∧
    (Weights.closed R.consts R.pv).length = 3 := by
  have hs : Syntax.Small (staging q gi b cs B) :=
    Syntax.small h.planned.initial h.planned.points h.realized.short
  let R := renderOf gi B.base.output
  have hw : Weights.closed R.consts R.pv =
      ((staging q gi b cs B).weights R.pv.k).code R.consts :=
    (h.planned.hits h.plan).weights (h.planned.taken h.denotes h.plan)
  refine ⟨?_,?_⟩
  · have := hs.count
    have := hs.rotation
    change max (staging q gi b cs B).n 1 + (staging q gi b cs B).s.rotation.natAbs+308 ≤ _
    omega
  · rw [hw]
    rfl

#assert_axioms inlineLength [propext, Quot.sound] native []
#assert_axioms functionsLength [propext, Classical.choice, Quot.sound] native []
#assert_axioms beforeLength [propext, Classical.choice, Quot.sound] native []
#assert_axioms carryLength [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.startBound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.traceBound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.weightBound [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
