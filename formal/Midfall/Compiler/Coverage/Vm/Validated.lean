import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Rebase

/-! The physical plan produced by the template has a complete virtual packet certificate. Every referenced memory key resolves to the same layout cell as the real binding. -/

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

variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {y : Halo2VerifyingKey} {m' : VerifierMemoryLayout}
  {B : Direct.Structured.Bindings}

open Midfall.CheckedGenerator.Direct.Structured (bindings)
open Midfall.CheckedGenerator.Vm.Execution (Addressed)
open Vk.Relative (Located)

structure Selected (w : Arithmetic.Candidate) (l : Vm.Plan) (z : PlannedQuotient) : Prop where
  quotient : l.quotient = some z
  key : l.vk = w.key
  simple : l.sortedSimple = w.plan.sortedSimple
  plan : z.plan = w.plan
  build : z.build = w.build
  len : z.program.len = w.build.bytes.size
  power : z.program.selectorMaxPower = w.plan.selectorFold.maxPower
  tails : z.program.selectorTailUpdates = selectorTailUpdates w.plan.selectorFold

theorem Prepared.validate (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hi : Initial i.vk i.numInstances b cs)
    (hm : l.meta_ = (schedule i.vk b cs).metadata.setNumPointSets k)
    (hs : Selected w l z) : Vm.validate i.vk (Arithmetic.relative l) = true := by
  obtain ⟨rows,he⟩ := rebase hi hm h
  have hq : z.plan = choice (Vm.frame (Arithmetic.relative l)).meta_ parts := by
    rw [hs.plan,h.plan,h.frame,relative_frame hi hm]
    rfl
  have hk : Vm.pinned l.vk z = true := by
    rw [hs.key,h.key]
    exact Vk.pinned i (enough w.build) z (by rw [hs.build]; rfl) (by rw [hs.build]; rfl)
      (by rw [hs.build]; exact hs.len)
  have hp : (Arithmetic.relative l).meta_.protocol = (schedule i.vk b cs).plan := by
    change l.meta_.protocol = _
    rw [hm]
    rfl
  refine he.validate (l := Arithmetic.relative l) hi hs.quotient hq ?_ hp hp rfl rfl rfl ?_ ?_ ?_ hk
  · rw [hs.build,hs.plan,h.build]
  · rw [hs.plan]; exact hs.simple
  · rw [hs.plan]; exact hs.power
  · rw [hs.plan]; exact hs.tails

theorem Prepared.packet (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hi : Initial i.vk i.numInstances b cs)
    (hm : l.meta_ = (schedule i.vk b cs).metadata.setNumPointSets k)
    (hs : Selected w l z) :
    Arithmetic.packetPlan i.vk l = Arithmetic.relative l ∧
      Vm.validate i.vk (Arithmetic.packetPlan i.vk l) = true := by
  have he := h.validate hi hm hs
  exact ⟨Arithmetic.relative_plan he,by rw [Arithmetic.relative_plan he]; exact he⟩

theorem Prepared.addressed (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hi : Initial i.vk i.numInstances b cs)
    (hm : Vm.frame l = input (schedule i.vk b cs) x l.memory k)
    (hs : Selected w l z) (hl : Located l.memory)
    (hb : bindings i.vk δ l = some B) (hd : Direct.compileGates i.vk.cs
      i.vk.cs.gates.toList = some rows) :
    Addressed (Arithmetic.packetPlan i.vk l) B rows := by
  have ht : l.meta_ = (schedule i.vk b cs).metadata.setNumPointSets k :=
    congrArg DataQuotientExpressionEnv.meta_ hm
  rw [(h.packet hi ht hs).1]
  exact (relative hi hm (relative_frame hi ht) rfl hl).addressed hb hd hi

theorem Prepared.length_bound (h : Prepared i δ s parts w)
    (hc : Circuit i.vk i.numInstances) : w.key.len ≤ 1271328 := by
  obtain ⟨hk,hs,_⟩ := h.key_ok
  have hm := (hk.length_bounds hs hc).2
  have hx := h.bounds.constants
  have hy := h.bounds.packed
  omega

theorem Prepared.small (h : Prepared i δ s parts w) (hc : Circuit i.vk i.numInstances) :
    w.key.len < 2^200 := (h.length_bound hc).trans_lt (by decide)

end Emit

end Qvm

#assert_axioms Qvm.Emit.Prepared.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Prepared.packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Prepared.addressed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Prepared.length_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Prepared.small [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
