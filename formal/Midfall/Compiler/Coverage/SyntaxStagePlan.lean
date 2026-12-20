import Midfall.Compiler.Coverage.SyntaxStageBase
import Midfall.Compiler.Coverage.SyntaxStageLayout

/-! Produce a parse and complete Direct plan from an emitted typed product, without assuming planner success. -/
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

open Midfall.Generator.QuotientFold (sortedNats)

theorem parseTyped (hg : Direct.Generated gi o) (hf : Relative.Frame gi b cs cfg o.result)
    (hr : Payload.Realized gi b cs cfg o.result) (ho : Direct.Specific o)
    (ht : TypedDirect gi.vk.cs gi.E.delta o.result.out.plan o.build) :
    ∃ family, Direct.parse o.build = some family := by
  obtain ⟨B,hb,he⟩ := hf.toAssembler.assemble (gi := gi) (ar := .qvm o.result)
  obtain ⟨hraw,hrd⟩ := Decider.assembled hb
  have hd := hrd.resolved
  rw [he] at hd
  have hc : Direct.Structured.bindings gi.vk gi.E.delta o.result.out.plan = some B.reads := hd
  have hu := Qvm.ready_relative hf.initial o.result.out.plan.vk o.result.out.plan.memory 0
  have hs := Qvm.stream_of_direct hf.initial hu hg.gates
  have heq : o.result.out.plan.sortedSimple = Qvm.columns gi.vk := by
    have hu : (schedule gi.vk b cs).selectors.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    rw [hf.sorted,sortedNats,List.mergeSort_eq_self (· ≤ ·) (hu.imp (fun e => le_of_lt e))]
    rfl
  have hw := Writes.storage_reserved hf.initial hf.origin hf.allocated hc hf.length
    hf.points hf.capacity hr.reserve.state hr.reserve.stack
  have hi := ht.image hg ho hw
  have hv := Writes.suitable hf.initial (l := o.result.out.plan)
    (by rw [hf.origin.metadata]; rfl) hc hrd.structured
  have hh : o.build.layout.count = o.build.gs.length + B.pieces.terms.size :=
    hg.plan.count.trans (hv.length.trans (congrArg (· + B.pieces.terms.size) ho.2.2.2.1))
  have hl := ht.text hf.initial.key.domain.wf.csDegreeMatches hc hrd.structured
  exact ⟨_,(hi.parsed hc hs heq hv hh hl).parse⟩

theorem planTyped (hd : q.Denotes t gi) (hm : t.mode = .direct)
    (hc : Decider.Accepted gi) (hs : Payload.Sites gi.vk b cs)
    (hn : Payload.Space gi.cfg.numInstances) (hw : Payload.Ground gi)
    (hg : Direct.generate gi true = .ok o)
    (hr : Payload.Realized gi b cs cfg o.result)
    (hf : Relative.Frame gi b cs cfg o.result) (ho : Direct.Specific o) :
    ∃ B, Assembly q t gi b cs cfg B ∧ Decider.plan gi .direct true = some B ∧
      ∃ family, B.base = .direct o family := by
  obtain ⟨family,hp⟩ := parseTyped (Direct.generated hg) hf hr ho (TypedDirect.generated hg)
  have hl : Decider.lower gi .direct true = some (.direct o family) := by
    simp only [Decider.lower,hg,Except.toOption,hp,Option.bind_eq_bind,Option.bind_some,
      decide_eq_true ho,ite_true]
  have hx := hr.fits hw hc hf.initial hn hs (Decider.lowered hl).2
  obtain ⟨B,hb,he⟩ := hf.toAssembler.assemble (gi := gi) (ar := .direct o family)
  have ht : Decider.plan gi .direct true = some B :=
    Option.bind_eq_some_iff.mpr ⟨_,hl,Option.bind_eq_some_iff.mpr
      ⟨_,hb,ite_eq_left hx⟩⟩
  refine ⟨B,⟨hd,hc,?_,?_,?_⟩,ht,family,he⟩
  · rw [hm]; exact Decider.planned ht
  · rw [he]; exact hr
  · rw [he]; exact hf

#assert_axioms parseTyped [propext, Classical.choice, Quot.sound] native []
#assert_axioms planTyped [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
