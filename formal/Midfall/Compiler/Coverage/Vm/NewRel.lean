import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Run

/-! The relative QVM branch returns a validated plan, with its physical query frame identified exactly. No existence of a VM program or its validation is assumed. -/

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

namespace Check

open Midfall.Generator.QuotientValidator

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {parts : QuotientIdentityParts} {q : QuotientProgramPlan} {z : PlannedQuotient}
  {x y : Halo2VerifyingKey} {p : Ptr} {m memory : VerifierMemoryLayout} {dat : Data}
  {model : QuotientOperandModel} {a : ConstraintSystemMeta}
  {n j k b : Nat} {cs : Array Nat} {δ : FrR}
variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {proof : ProofCalldataLayout} {pcs : PcsMemoryRequirements}
  {l : Vm.Plan} {prog : QuotientProgram} {ptr : Nat} {slots : QuotientStateSlots}


variable {s : Streams} {t u : Nat} {enc : Option Midfall.Generator.AccumulatorEncoding}

def finished (s : Streams) (n : Nat) (w : Arithmetic.Candidate) (t u : Nat)
    (pcs : PcsMemoryRequirements) (z : PlannedQuotient) :=
  completed w (metadata s) (actual s n w.key) (start s n)
    (placed s n w t u pcs) z (proofAt s) pcs

structure Executed (v : Key) (s : Streams) (n : Nat) (w : Arithmetic.Candidate)
    (t u : Nat) (pcs : PcsMemoryRequirements) (z : PlannedQuotient) (l : Vm.Plan) : Prop where
  bound : u ≤ 320
  limited : Pcs.Limited pcs
  result : l = finished s n w t u pcs z
  selected : Selected w l z
  shared : Shared l
  lowered : ∃ model, Lowered w l.meta_ l.data l.vkMptr l.memory model z
  invariants : l.validateGeneratorInvariants = .ok (.ok ())
  assigned : l.data = Allocation.result s l.vk l.memory
  sorted : l.sortedSimple = sortedNats s.selectors
  relative : Arithmetic.packetPlan v l = Arithmetic.relative l
  validated : Vm.validate v (Arithmetic.packetPlan v l) = true

theorem newRel (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : Before (schedule i.vk b cs) i.numInstances w enc t)
    (hp : ∃ out, Diagnostics.parts (frFieldCtx δ) i.vk.cs (metadata (schedule i.vk b cs))
      (actual (schedule i.vk b cs) i.numInstances w.key) = .ok out) :
    let s := schedule i.vk b cs
    ∃ l u pcs z, Arithmetic.newRel w Features.solidity (frFieldCtx δ) i.vk.cs s.metadata
        i.numInstances enc w.key = .ok l ∧
      Executed i.vk s i.numInstances w t u pcs z l := by
  let s := schedule i.vk b cs
  let n := i.numInstances
  obtain ⟨out,hout⟩ := hp
  obtain ⟨ha,_⟩ := reserve hi h
  obtain ⟨pcs,hr,hl⟩ := sized hi h
  obtain ⟨u,hs,hu⟩ := Callback.scratch hi (Pcs.needed s) (actual s n w.key)
    (frFieldCtx δ) w.plan
  have hm := Layout.memory (env := envOf (frFieldCtx δ) i.vk.cs) s n (Pcs.needed s)
    (offset s n) w.key (config w t u pcs) rfl
  obtain ⟨model,z,hz⟩ := lower (a := metadata s) (k := Pcs.needed s)
    hi h rfl (physical s n w t u pcs) (room s n w t u pcs)
  let l := finished s n w t u pcs z
  have hshared : Shared l :=
    ⟨hi.validated,hb.memory u hu pcs hl,hb.coverage u hu pcs hl,hr⟩
  have hv := hz.invariants h hshared
  have hc := columns h hout
  have hsel : Selected w l z := hz.selected _ _
  obtain ⟨heq,hval⟩ := h.packet hi (k := Pcs.needed s) rfl hsel
  refine ⟨l,u,pcs,z,?_,hu,hl,rfl,hsel,hshared,⟨model,hz⟩,hv,data_eq ..,?_,heq,hval⟩
  · exact run_plan (v := i.vk) (s := s) hz ha (offsets s) hs hr hb.terms hm hv
      h.key_ok.2.2.2 hout hc
  · rw [hsel.simple,hc,(Trace.counts hout).columns]; rfl

theorem Executed.addressed {B : Direct.Structured.Bindings}
    (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : Direct.Structured.bindings i.vk δ l = some B)
    (hg : Direct.compileGates i.vk.cs i.vk.cs.gates.toList = some rows) :
    Vm.Execution.Addressed (Arithmetic.packetPlan i.vk l) B rows := by
  let s := schedule i.vk b cs
  refine h.addressed hi (x := l.vk) (k := Pcs.needed s) ?_ he.selected ?_ hb hg
  · unfold Vm.frame
    rw [he.assigned,he.result]
    rfl
  · rw [he.result]
    exact (physical s i.numInstances _ t u pcs).located

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.newRel [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.addressed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

