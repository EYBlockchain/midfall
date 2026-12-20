import Midfall.Compiler.Coverage.Flow.PcsSimCounts

/-! Identify the precise set of point addresses used to initialize the native verifier's symbolic heap. -/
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
def PointSite (z : Site) (l : Vm.Plan) (p : Nat) :=
  p = generator l ∨ p = pn l.memory.fComMptr ∨ p = pi l ∨
    p ∈ slots (Opening.fixedBase l) (z.s.fixed + z.s.columns.length) ∨
    p ∈ slots z.a z.s.commitments.length

theorem point_image (h : Frame v n a chunks k cfg l) :
    p ∈ Opening.pointInputs v l (model v (schedule v a chunks) l δ) ↔
      PointSite (atPlan v n a chunks k l) l p := by
  let z := atPlan v n a chunks k l
  have ha : Opening.adviceSlots l = slots z.a (schedule v a chunks).adv := by
    rw [Opening.adviceSlots,PcsProof.advice_indices h.toAssembler,h.addrs.adviceComms,pn_offset]
    rfl
  change _ ↔ p = generator l ∨ p = pn l.memory.fComMptr ∨ p = pi l ∨
    p ∈ slots (Opening.fixedBase l)
      ((schedule v a chunks).fixed + (schedule v a chunks).columns.length) ∨
    p ∈ slots z.a (schedule v a chunks).commitments.length
  rw [Opening.pointInputs,ha,Opening.sigmaBase,fixed_size h,permutation_size h,
    z_size h,lookup_size h,helper_size h,trash_size h,quotient_size h,
    h.addrs.permZComms,h.addrs.lookupMComms,h.addrs.lookupHelperComms,h.addrs.lookupZComms,
    h.addrs.trashcanComms,h.addrs.quotientLimbComms,(schedule v a chunks).length_commitments]
  simp only [pn_offset,Opening.slots_add,Nat.mul_add,Nat.add_assoc,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false,generator,pi,z]
  apply iff_of_eq
  ac_rfl

theorem slot_location (h : p ∈ slots q n) :
    q ≤ p ∧ p+128 ≤ q+128*n := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  omega

theorem slot_mem (hi : i < n) : q+128*i ∈ slots q n :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

#assert_axioms point_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms slot_location [propext, Classical.choice, Quot.sound] native []
#assert_axioms slot_mem [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

