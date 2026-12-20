import Midfall.Compiler.Coverage.Vm.RuntimeProof

/-! Connect the original relative planner, packet tags and typed callbacks to the runtime script and workspace. -/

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


variable {gi : DeciderRequest.Model} {fp : H256}
  {jobs : List (List String)} {blocks : QuotientComputationBlocks} {out : CertOut}

open Direct.Structured (Bindings Output bindings)
variable {B : Bindings} {O : Output}

open Interpret (Script Contents Region Access Board Host Complete)
open Vm.Execution (Addressed Covered nativeRows)
open Midfall.Generator (partialCtxOfVerifier)
open Evaluator (compactModel)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem Executed.board (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs) (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : bindings i.vk δ l = some B) {c : Vm.Execution.Context}
    (ha : Access l z B c) :
    Board l z B c := by
  have hw := he.storage hi h hb
  refine ⟨he.addresses hi h,by rw [he.selected.plan]; exact hw,ha,contents h he.selected,?_,?_,?_⟩
  · have hm : StackRoom l.memory w.build := by
      rw [he.result]
      exact room ..
    obtain ⟨k,hk,hb⟩ := hm
    have := hw.stack
    rw [Interpret.wordAt,he.selected.build]
    omega
  · rw [he.sorted,sortedNats,List.length_mergeSort]
    exact column_bound hi
  · rw [he.selected.power]
    exact h.bounds.power

theorem Executed.script (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs) (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : bindings i.vk δ l = some B) (ho : Direct.Structured.compile i.vk B.input = .ok O) :
    ∃ rows, Script i.vk l z (Vm.frame (Arithmetic.relative l)) B O rows parts ∧
      Addressed (Arithmetic.packetPlan i.vk l) B rows ∧ Covered l (nativeRows B.input rows O) := by
  have hm : l.meta_ = metadata (schedule i.vk b cs) := by rw [he.result]; rfl
  unfold metadata at hm
  obtain ⟨rows,hr⟩ := rebase hi hm h
  have hq : z.plan = choice (Vm.frame (Arithmetic.relative l)).meta_ parts := by
    rw [he.selected.plan,h.plan,h.frame,relative_frame hi hm]
    rfl
  have hd : z.build = build z.plan := by rw [he.selected.build,he.selected.plan,h.build]
  have hc : l.sortedSimple = parts.sortedSimple := by
    rw [he.selected.simple,h.plan]; rfl
  have hu := he.addressed hi h hb hr.emitted.direct
  obtain ⟨hp,hw⟩ := actual_code hr hq hd (contents h he.selected)
  refine ⟨rows,⟨hq,hd,hc,hr,?_,?_,hp,hw⟩,hu,covered hr hc B O⟩
  · rw [he.relative] at hu
    exact operand_list hi hm hr hu
  · exact callback_bounds (l := l) hi (by rw [hm]; rfl) hr.linked.counts (he.suitable hi hb ho)

theorem Executed.run (he : Executed i.vk (schedule i.vk b cs) i.numInstances w t u pcs z l)
    (hi : Initial i.vk i.numInstances b cs) (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : bindings i.vk δ l = some B) (ho : Direct.Structured.compile i.vk B.input = .ok O)
    {c : Vm.Execution.Context} {table : Source.Table} (ha : Access l z B c)
    (hc : Interpret.Constants l table) (ctx : PartialCtx) :
    ∃ rows ws, Direct.compileGates i.vk.cs i.vk.cs.gates.toList = some rows ∧
      Addressed (Arithmetic.packetPlan i.vk l) B rows ∧ Covered l (nativeRows B.input rows O) ∧
      Vm.Execution.Safe l B ws ∧ Vm.Execution.checkResults l (nativeRows B.input rows O) ws = true ∧
      Interpret.Exec c ⟨[],[]⟩
        (.stmts (Interpret.body l ctx z.program (Syntax.Qvm.replies l O) table))
        ⟨[],ws⟩ (z.program.len+1024) := by
  obtain ⟨rows,hs,hu,hw⟩ := he.script hi h hb ho
  obtain ⟨ys,hy,hv,hr⟩ := hs.full ⟨he.board hi h hb ha,hc⟩ ctx
  exact ⟨rows,ys,hs.evidence.emitted.direct,hu,hw,hy,hv,hr⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Executed.board [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.script [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Executed.run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
