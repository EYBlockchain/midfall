import Midfall.Compiler.Coverage.Flow.PcsSimInitial

/-! Discharge the two evaluation load cases from actual spill addresses and the named quotient-evaluation slot. -/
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
theorem number_slot {D : Nat} :
    slot cs D (ptrExpr (atOffset p)) = ylit p := by
  have he : ptrExpr (atOffset p) = ylit p := by
    change valueExpr (.integer (Int.ofNat p)) = _
    simp [valueExpr]
  rw [he]
  cases D <;> rfl

theorem concrete_slot {D : Nat} :
    slot cs D (ptrExpr (concrete p).base) = ylit p := number_slot

theorem numeric_eval :
    evalAddr l (Generator.Word.fromPtr (atOffset p)) = p := by
  unfold evalAddr
  have he : Direct.wordAddress (Generator.Word.fromPtr (atOffset p)) = some p := by
    change (if 0 ≤ (p : Int) then some (p : Int).toNat else none) = _
    simp
  rw [he]; rfl

theorem result_eval : evalAddr l PcsProof.qWord = resultSlot l := rfl

theorem scalar_at (h : Frame v n a chunks k cfg o.out.plan)
    (hp : evalAddr o.out.plan wd ∈ Opening.scalarInputs v o)
    (hn : evalAddr o.out.plan wd ≠ pn o.out.plan.memory.instanceEvalMptr) :
    scalar o.out.plan wd = Opening.wordAt (evalAddr o.out.plan wd) := by
  let p := evalAddr o.out.plan wd
  obtain ⟨hl,hu⟩ := PcsProof.scalar_ptr h.toAssembler p hp
  have he : (p : Fr r).val = p := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt hu]
  have hw : (p : Fr r) ≠ 0 := by
    intro hz
    rw [hz,ZMod.val_zero] at he
    omega
  rw [scalar,PcsProof.value,Opening.language,ite_eq_right hn,Opening.scalarAt,
    ite_eq_right hw,he]
  rfl

theorem cell_input (h : Frame v n a chunks k cfg o.out.plan)
    (hc : Literals cs o.out.plan)
    (hw : PcsProof.CellAt v o.out.plan wd) :
    evalAddr o.out.plan wd ∈ Opening.scalarInputs v o ∧
    evalAddr o.out.plan wd ≠ pn o.out.plan.memory.instanceEvalMptr ∧
    wd.ptr.loc = .memory ∧ ∀ D, 0 < D →
      slot cs D (ptrExpr wd.ptr) = ylit (evalAddr o.out.plan wd) := by
  rcases hw with rfl|⟨p,hp,rfl⟩
  · rw [result_eval]
    refine ⟨by simp [Opening.scalarInputs],?_,rfl,fun _ hd => at_number hd hc.quotientEval⟩
    rw [resultSlot,h.addrs.quotientEval,h.addrs.instanceEval,pn_offset,pn_offset]
    omega
  · rw [numeric_eval]
    exact ⟨List.mem_append_right _ hp,PcsProof.far h.toAssembler p hp,rfl,
      fun _ _ => number_slot⟩

theorem cell (h : Specs v n a chunks k cfg o.out.plan) (hc : Literals cs o.out.plan)
    (hi : Inputs z v o α) (hp : Pcs.Planned o.out.plan.meta_ o.out.plan.data out bs)
    (he : c ∈ out.commitments) (hw : wd ∈ c.evals) :
    Live z (evalAddr o.out.plan wd) 32 ∧ Evaluations.Cell cs o.out.plan α wd := by
  obtain ⟨hm,hn,hl,hr⟩ := cell_input h.toFrame hc (h.cell hp he hw)
  obtain ⟨ha,hb,hx⟩ := hi.words _ hm
  exact ⟨ha,hl,hr,hb,by rw [scalar_at h.toFrame hm hn]; exact hx⟩

#assert_axioms number_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms concrete_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms numeric_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms scalar_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms cell_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms cell [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
