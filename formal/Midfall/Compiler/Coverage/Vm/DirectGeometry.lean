import Midfall.Compiler.Coverage.Vm.DirectPrepared

/-! Relate the parsed Direct family entries to the actual emitted callbacks, including the native Horner count and optimizer input. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Release Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Solidity.Bundle}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Direct (Write Build)
open Direct.Structured (Bindings Output bindings)
open Syntax.Access (OptimizerInput)
open Source (Body)
open Optimized.Emit (Generated)
open Midfall.Generator.QuotientFold (sortedNats)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {o : Direct.Product} {db : Build} {fs : Body} {v : Key} {n fuel : Nat}
  {l : Vm.Plan} {D : Bindings} {O : Output} {δ : FrR} {f : Vm.Frame}
  {opts : Optimized.Options} {g : Generated}

theorem Assembly.direct_stream (h : Assembly q t gi b cs cfg B)
    (ho : B.base = .direct o fs) :
    ∃ f, Qvm.Stream gi.vk f o.build.gs := by
  have hg := (h.direct_lowered ho).1
  have hr := Qvm.ready_relative h.frame.initial o.result.out.plan.vk
    o.result.out.plan.memory 0
  exact ⟨_,Qvm.stream_of_direct h.frame.initial hr hg.gates⟩

theorem Assembly.direct_terms (h : Assembly q t gi b cs cfg B)
    (ho : B.base = .direct o fs) :
    o.build.layout.count = o.build.gs.length + B.pieces.terms.size ∧
      o.build.layout.count ≤ 32768 := by
  obtain ⟨hg,_,hs⟩ := h.direct_lowered ho
  have hn := h.writes_suitable.length
  have ht := h.direct_count
  rw [ho] at hn ht
  have he : o.result.out.plan.meta_.protocol.quotient.gates = o.build.gs.length :=
    hs.2.2.2.1
  rw [hg.plan.count]
  exact ⟨hn.trans (congrArg (· + B.pieces.terms.size) he),ht.trans (by decide)⟩

structure DirectInputs (B : Solidity.Bundle) (o : Direct.Product) (fs : Body) : Prop where
  base : B.base = .direct o fs
  geometry : Tuned.Script.Geometry B.base.output.out.plan o.build B.reads B.pieces fs
  family : fs = (Callback.weighted o.build.layout B.pieces.terms.toList).map Write.emit

theorem Assembly.direct_inputs (h : Assembly q t gi b cs cfg B)
    (ho : B.base = .direct o fs)
    (hi : Writes.Image B.base.output.out.plan B.reads o.build)
    (hl : o.build.families.lines =
      (Callback.weighted o.build.layout B.pieces.terms.toList).map Write.text) :
    DirectInputs B o fs := by
  obtain ⟨f,ht⟩ := h.direct_stream ho
  obtain ⟨hn,hh⟩ := h.direct_terms ho
  have hc := h.direct_columns
  have hr := h.plan.resolved
  have hs := h.writes_suitable
  have hp := hi.parsed hr ht hc hs hn hl
  have he := Option.some.inj ((h.direct_lowered ho).2.1.symm.trans hp.parse)
  exact ⟨ho,⟨hi,hi.supported hr ht hc hs hn,
    hi.optimizer h.frame.initial hr ht hc hs hn hh he⟩,he⟩

#assert_axioms Assembly.direct_stream [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.direct_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.direct_inputs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
