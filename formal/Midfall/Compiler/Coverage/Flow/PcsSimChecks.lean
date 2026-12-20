import Midfall.Compiler.Coverage.Flow.PcsSimExecute
import Midfall.Compiler.Coverage.Flow.PcsAddresses

/-! The two independent checkers both succeed, including the rerun with accumulator markers. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open PlanNew (pn)
open Permissions (boundary)
open Opening (Context wordAt unitPoint Point Row)
open Pcs.Render (rotations powerCount)
open PcsProof (atPlan Specs Frame)
open Vm.Execution (selectorSlot resultSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

noncomputable section

variable {l : Vm.Plan} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {cs : Source.Table} {ctx : Context} {s t u : State}
    {v : Key} {n a k i j p q m : Nat} {chunks : Array Nat}
    {cfg : VerifierMemoryLayoutConfig} {z : Site} {o : CertOut}
    {δ : Fr r} {pro : Opening.Program}
    {α β γ : Opening.Heap} {P Q : Point} {rows : List Row}
    {es : List CommitmentEntry} {c : CommitmentEntry} {wd : Generator.Word}
    {rs : List Int} {r' : Int}


open PcsProof (model evalAddr scalar)
open Opening (slots)
open PairInputs (pi generator)
open Layout (atOffset)

variable {tail : Opening.Heap} {xs : List Nat} {f : Nat → Opening.Cell}

open PcsProof (Prepared)

attribute [local instance] Pcs.ecTest Pcs.ecLaw
open Fused (setup)
variable {y : Vm.Term} {col : EcPoint}

variable (h : Assembly v n a chunks k cfg o out bs δ pro cs)
include h in
theorem Assembly.checked
    (hw : Weights.check v o.out.plan (Bind.binding v (schedule v a chunks) o.out.plan δ) = true) :
    Opening.check v o (Bind.binding v (schedule v a chunks) o.out.plan δ)
      (body cs o.out.plan out bs) = true ∧
    Accumulator.pcsCheck v o (Bind.binding v (schedule v a chunks) o.out.plan δ)
      (body cs o.out.plan out bs) = true ∧
    ∀ x ∈ code o.out.plan out bs, Access.Pcs (Inline.inlineContractConstants cs x) := by
  obtain ⟨perm,final,guards,run,_,valid⟩ := h.execute []
  obtain ⟨_,final',guards',run',keep,_⟩ := h.execute (Accumulator.markers o.out.plan)
  have retained := retain h.specs.toFrame h.geometry keep
  have generated := h.prepared.generated
  have addresses := PcsProof.addresses h.specs.toAssembler hw
  simp only [startHeap,List.append_nil,model] at run run'
  unfold model at generated
  refine ⟨?_,?_,perm⟩
  · simp only [Opening.check,hw,decide_eq_true addresses,generated,h.prepared.accepted,
      h.prepared.checked,Opening.Program.test,run,valid,Bool.true_and]
  · simp only [Accumulator.pcsCheck,generated,run',retained]

#assert_axioms Assembly.checked [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

