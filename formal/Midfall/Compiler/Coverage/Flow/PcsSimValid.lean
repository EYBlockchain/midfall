import Midfall.Compiler.Coverage.Flow.PcsSimMiddle

/-! Prove the two emitted pairing arguments and the full ordered guard list pass the opening program checker. -/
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
theorem Assembly.commitments :
    pro.joint.commitments =
      (Fused.assigned o.out.plan (powerCount bs) bs).toArray := by
  have he : Fused.groupPoint o.out.plan (powerCount bs) =
      PcsProof.combination o.out.plan (Opening.linPoint v o) (Opening.weights 2 (powerCount bs))
        ∘ List.map PcsProof.content := by
    funext es
    rw [Fused.groupPoint,linear h.specs.toFrame]
    rfl
  simp only [h.prepared.matrix,PcsProof.groupJoint,PcsProof.joint,PcsProof.fields,
    List.map_map,Fused.assigned,he]

include h in
theorem Assembly.rhs :
    pro.rhs v o.out.plan = PairInputs.right o.out.plan
      (Opening.vTerm bs.length (pro.f v o.out.plan)) (Fused.target o.out.plan (powerCount bs) bs) := by
  have he := h.specs.sets.trans (sizes h.specs.toFrame h.planned).2.symm
  rw [Opening.Program.rhs,h.commitments,he]
  rfl

include h in
theorem Assembly.valid
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o t.heap)
    (hg : t.guards = Opening.guards (pro.rows v o.out.plan) (Opening.x3At o.out.plan))
    (ho : PairInputs.Output o.out.plan (Opening.vTerm bs.length (pro.f v o.out.plan)) P s t)
    (he : Opening.samePoint P (Fused.target o.out.plan (powerCount bs) bs) = true) :
    pro.valid v o.out.plan t.heap t.guards = true := by
  have hl := ho.left
  have hr := ho.right
  unfold PairInputs.lhs PairInputs.pi at hl
  unfold PairInputs.rhs at hr
  rw [Opening.Program.valid,hl,hr]
  simp only [hg,decide_true,Fused.compare_refl,h.rhs,PairInputs.compare_right he,
    Opening.kept,hi.g2,hi.negG2,Bool.true_and]

#assert_axioms Assembly.commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.rhs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.valid [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

