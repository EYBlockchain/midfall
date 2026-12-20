import Midfall.Compiler.Coverage.Flow.PcsSimContext

/-! Match the native split quotient and selector terms to every component of the generated linearization. -/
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
theorem selector_order (h : Frame v n a chunks k cfg l) :
    l.meta_.simpleSelectorCols = l.sortedSimple ∧ l.sortedSimple.Nodup := by
  have ho : (schedule v a chunks).selectors.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  rw [h.sorted,QuotientFold.sortedNats,List.mergeSort_eq_self (· ≤ ·)
    (ho.imp (fun h => le_of_lt h)),h.origin.metadata]
  exact ⟨rfl,ho.nodup⟩

theorem selector_index (h : Frame v n a chunks k cfg l)
    (he : (j,i) ∈ enumIdx l.meta_.simpleSelectorCols) :
    i ∈ l.sortedSimple ∧ selectorSlot l i = Fused.sel l j := by
  rw [(selector_order h).1] at he
  have hs : l.sortedSimple[j]? = some i := PcsProof.index_zip he
  obtain ⟨hj,hi⟩ := List.getElem?_eq_some_iff.mp hs
  refine ⟨List.mem_iff_getElem?.mpr ⟨j,hs⟩,?_⟩
  rw [selectorSlot,←hi,(selector_order h).2.idxOf_getElem,Nat.mul_comm 32 j]
  rfl

theorem split_addr (h : Frame v n a chunks k cfg o.out.plan) :
    Fused.splitAddr o.out.plan = Opening.splitSlot o := by
  rw [Fused.splitAddr,Opening.splitSlot,Source.quotientSlot,h.addrs.quotient,pn_offset]
  exact (pn_offset _).symm

theorem linear (h : Frame v n a chunks k cfg o.out.plan) :
    Fused.linear o.out.plan = Opening.linPoint v o := by
  have hl : Fused.limb o.out.plan = Opening.limb o := by
    funext j
    rw [Fused.limb,Opening.limb,Fused.limbTerm,Fused.residue,Fused.splitTerm,split_addr h]
    rfl
  rw [Fused.linear,Opening.linPoint,Opening.linear,(selector_order h).1,hl,quotient_size h,h.origin.metadata]
  rfl

theorem limb_site (h : Frame v n a chunks k cfg l)
    (hi : i < l.meta_.numQuotients) :
    PointSite (atPlan v n a chunks k l) l (Fused.limbAddr l i) := by
  let z := atPlan v n a chunks k l
  rw [h.origin.metadata] at hi
  change i < z.s.quotient at hi
  refine .inr (.inr (.inr (.inr ?_)))
  rw [Fused.limbAddr,h.addrs.quotientLimbComms,pn_offset]
  have hu : freePoints z.s+i < z.s.commitments.length := by
    rw [z.s.length_commitments]
    unfold freePoints
    omega
  convert slot_mem (q := z.a) hu using 1
  change z.a+128*z.s.adv+128*z.s.chunks.length+128*z.s.sets+128*z.s.chunks.sum+
    128*z.s.chunks.length+128*z.s.trash+128*i = z.a+128*(freePoints z.s+i)
  unfold freePoints
  omega

#assert_axioms selector_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms selector_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms split_addr [propext, Classical.choice, Quot.sound] native []
#assert_axioms linear [propext, Classical.choice, Quot.sound] native []
#assert_axioms limb_site [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
