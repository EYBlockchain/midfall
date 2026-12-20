import Midfall.Compiler.Coverage.Flow.SelectorGates

/-! The common post-lowering assembler succeeds for every admissible planned layout. -/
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

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
open Solidity (Bundle Artifact)
open QuotientFold (sortedNats)

structure Assembler (v : Key) (n a : Nat) (cs : Array Nat) (k : Nat)
    (cfg : VerifierMemoryLayoutConfig) (l : Vm.Plan) : Prop where
  initial : Initial v n a cs
  points : k ≤ 2000
  capacity : l.vk.len < 2^200
  origin : Origin (ofInput v n a cs k l.vk.len) l cfg
  allocated : l.data = Allocation.result (schedule v a cs) l.vk l.memory
  sorted : l.sortedSimple = sortedNats (schedule v a cs).selectors
  native : NativeSchedule.check v l.proofLayout = true
  header : 31 ≤ l.vk.constants.length

namespace Assembler
variable {l : Vm.Plan} {n a k : Nat} {v : Key} {cs : Array Nat}
  {cfg : VerifierMemoryLayoutConfig} {gi : DeciderRequest.Model} {ar : Artifact}
  {q : DeciderRequest.Input} {t : Decider.Target}

theorem seated (h : Assembler v n a cs k cfg l) : Bind.Seated v n a cs k l :=
  ⟨h.initial,Bind.located h.origin,h.origin.metadata,h.allocated⟩

theorem fit (h : Assembler v n a cs k cfg l) : (ofInput v n a cs k l.vk.len).Fits :=
  fits_of h.initial h.points h.capacity

theorem evals (h : Assembler v n a cs k cfg l) :
    NativeSchedule.evalCount v = (schedule v a cs).evals.length := by
  have hc := h.native
  rw [h.origin.offsets] at hc
  exact (shape_of h.initial hc).evals

theorem length (h : Assembler v n a cs k cfg l) :
    l.sortedSimple.length = v.cs.numSimpleSelectors := by
  rw [h.sorted,sortedNats,List.length_mergeSort]
  exact h.initial.key.queries.selectors.symm

theorem minimum (h : Assembler v n a cs k cfg l) : 160 ≤ l.vk.len := by
  have hh := h.header
  unfold Halo2VerifyingKey.len
  omega

theorem assemble (h : Assembler gi.vk gi.cfg.numInstances a cs k cfg ar.output.out.plan) :
    ∃ b, Decider.assemble gi ar = some b ∧ b.base = ar := by
  let B := Bind.binding gi.vk (schedule gi.vk a cs) ar.output.out.plan gi.E.delta
  have hb : Direct.Structured.bindings gi.vk gi.E.delta ar.output.out.plan = some B :=
    h.seated.binds _ h.evals h.origin h.fit
  obtain ⟨O,hc,hg⟩ := h.seated.compile gi.E.delta h.evals h.origin h.fit
  obtain ⟨rows,hr,_⟩ := gate_coverage h.initial.key.terms
  change Direct.Structured.compile gi.vk B.input = .ok O at hc
  change Direct.Structured.guardValid B O = true at hg
  have hw : Weights.check gi.vk ar.output.out.plan B = true := h.seated.weights _ h.evals
  have hp : PointCheck.check (Solidity.viewOf gi ar) = true :=
    Site.pointCheck h.fit rfl h.origin.offsets h.origin.addresses.vk h.minimum
  have hs : Solidity.Suitable gi ⟨ar,B,O,rows⟩ :=
    ⟨Selectors.labels h.initial.key _ _ hr h.sorted,hw,h.initial.key.instances,hp⟩
  refine ⟨⟨ar,B,O,rows⟩,?_,rfl⟩
  simp only [Decider.assemble,hb,Option.bind_eq_bind,Option.bind_some,hc,Except.toOption,
    hr,hg,decide_eq_true hs,Bool.and_self,↓reduceIte]

theorem ready (h : Assembler q.key q.instances a cs k cfg ar.output.out.plan)
    (hd : q.Denotes t gi) :
    ∃ b, Decider.assemble gi ar = some b ∧ b.base = ar ∧ Planned q a cs k cfg b := by
  have h' : Assembler gi.vk gi.cfg.numInstances a cs k cfg ar.output.out.plan := by
    rw [hd.fields.1,hd.fields.2.1]; exact h
  obtain ⟨b,hb,he⟩ := h'.assemble
  refine ⟨b,hb,he,h.initial,h.points,?_,?_⟩
  · rw [he]; exact h.capacity
  · unfold site; rw [he]; exact h.origin

#assert_axioms ready [propext, Classical.choice, Quot.sound] native []

end Assembler

end Midfall.CheckedGenerator.Coverage.Flow
