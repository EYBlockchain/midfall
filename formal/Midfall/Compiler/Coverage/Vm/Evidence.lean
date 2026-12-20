import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Arity
import Midfall.Compiler.Coverage.Vm.Reads

/-! Assembly proof for the arithmetic QVM. It validates the same packet check and schedule as the optimising compiler. The frame may be relocated while preserving the bytecode, with the independent addressed check against actual native bindings. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}


open Midfall.CheckedGenerator.Direct.Structured (Bindings bindings)
open Midfall.CheckedGenerator.Vm.Execution (Addressed)

structure Evidence (v : Key) (f : Vm.Frame) (rows : Gates)
    (parts : QuotientIdentityParts) : Prop where
  emitted : Stream v f rows
  ready : Ready v f
  linked : Linked f rows parts
  exact : Exact f.meta_ parts

theorem evidence (h : Initial v n b cs) (hk : f.meta_ = (schedule v b cs).metadata.setNumPointSets k)
    (hs : Ready v f)
    (hp : Diagnostics.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts) :
    ∃ rows, Evidence v f rows parts := by
  obtain ⟨rows,hr⟩ := stream h hs
  have hc := Trace.counts hp
  rw [hk] at hc
  refine ⟨rows,hr,hs,Trace.linked hr ?_ ?_ hp,?_⟩
  · rw [hk]; exact Trace.bounded h k
  · rw [hk]; exact Trace.families hc
  · rw [hk]; exact exact_of hc

theorem Evidence.compile (h : Evidence v f rows parts)
    (hp : Diagnostics.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts) :
    compile (frFieldCtx δ) v.cs f.meta_ f.data =
      .ok (choice f.meta_ parts,build (choice f.meta_ parts)) :=
  compile_ok h.linked.families hp

theorem Evidence.checked (h : Evidence v f rows parts)
    (hq : z.plan = choice f.meta_ parts) (hb : z.build = build z.plan) :
    Vm.checkStream f rows z = true :=
  check_stream (assembled h.emitted h.linked h.ready h.exact hq hb) hb

theorem Evidence.bounds (h : Evidence v f rows parts)
    (hq : z.plan = choice f.meta_ parts) (hb : z.build = build z.plan) :
    z.build.consts.length ≤ 32768 ∧ z.build.maxStack ≤ 128 ∧
      z.build.bytes.size ≤ 197122 ∧ PackedProgramCodec.wordLenForBytes z.build.bytes.size ≤ 6161 ∧
      z.plan.selectorFold.maxPower ≤ 833 := by
  have hx := assembled h.emitted h.linked h.ready h.exact hq hb
  have hz := size_bound h.emitted h.linked h.exact hx hq hb
  refine ⟨?_,?_,hz,?_,?_⟩
  · rw [hb,hq]; exact pool_bound h.emitted h.linked h.exact
  · rw [hb,hq]; exact stack_bound h.emitted h.linked h.exact
  · rw [PackedProgramCodec.wordLenForBytes,show Generator.wordBytes = 32 from rfl]
    omega
  · rw [hq]; exact h.linked.sizes.power

theorem stream_congr {g : Vm.Frame} (hd : f.data = g.data)
    (hs : f.meta_.simpleSelectorCols = g.meta_.simpleSelectorCols)
    (hi : f.meta_.numCommittedInstances = g.meta_.numCommittedInstances) :
    Vm.checkStream f rows z = Vm.checkStream g rows z := by
  have henv : f.env = g.env := by rw [DataQuotientExpressionEnv.env,
    DataQuotientExpressionEnv.env,hd,hs,hi]
  have hm : Vm.resolveMem f = Vm.resolveMem g := by
    funext u
    have hq : Vm.lookup f u = Vm.lookup g u := by cases u <;> simp only [Vm.lookup,henv]
    rw [Vm.resolveMem,hq]; rfl
  have he : Vm.alloc f = Vm.alloc g := by funext u; rw [Vm.alloc,hm]; rfl
  have hc : Vm.Packet.check f rows z = Vm.Packet.check g rows z := by
    funext p
    simp only [Vm.Packet.check,Vm.checkRow,Vm.resolved,Vm.footprint,hm,he]
  rw [Vm.checkStream,hc]; rfl

theorem Evidence.validate (h : Evidence v f rows parts) (hi : Initial v n b cs)
    (hz : l.quotient = some z) (hq : z.plan = choice f.meta_ parts) (hb : z.build = build z.plan)
    (hl : l.meta_.protocol = (schedule v b cs).plan)
    (hf : f.meta_.protocol = (schedule v b cs).plan)
    (hd : l.data = f.data) (hs : l.meta_.simpleSelectorCols = f.meta_.simpleSelectorCols)
    (hn : l.meta_.numCommittedInstances = f.meta_.numCommittedInstances)
    (hc : l.sortedSimple = z.plan.sortedSimple)
    (hp : z.program.selectorMaxPower = z.plan.selectorFold.maxPower)
    (hu : z.program.selectorTailUpdates = selectorTailUpdates z.plan.selectorFold)
    (hk : Vm.pinned l.vk z = true) : Vm.validate v l = true := by
  have hm : Vm.checkStream (Vm.frame l) rows z = true :=
    (stream_congr hd hs hn).trans (h.checked hq hb)
  have ht : Vm.schedule l rows z = true := by
    rw [hq] at hc hp hu
    exact h.linked.schedule (hq.trans (package_eq ..).symm) (by rw [hl,hf]) hc hp hu
  simp only [Vm.validate,hz,h.emitted.direct,hk,hm,ht,arities hi hl,Bool.true_and]

theorem Evidence.addressed (h : Evidence v f rows parts) (hi : Initial v n b cs)
    {a : Vm.Plan} {B : Bindings} (hr : Relocated v a l) (hb : bindings v δ a = some B) :
    Addressed l B rows :=
  hr.addressed hb h.emitted.direct hi

end Emit

end Qvm

#assert_axioms Qvm.Emit.evidence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Evidence.compile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Evidence.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Evidence.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.stream_congr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Evidence.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Evidence.addressed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

