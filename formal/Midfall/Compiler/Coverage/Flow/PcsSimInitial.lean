import Midfall.Compiler.Coverage.Flow.PcsSimSeed

/-! Every initial scalar and commitment can be read at its intended address, also when the accumulator appends markers. -/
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

variable {tail : Opening.Heap} {cell : Opening.Cell} {xs : List Nat} {f : Nat → Opening.Cell}
structure Inputs (z : Site) (v : Key) (o : CertOut) (α : Opening.Heap) : Prop where
  words : ∀ p ∈ Opening.scalarInputs v o, Live z p 32 ∧ InputWord α p
  points : ∀ p, PointSite z o.out.plan p → Live z p 128 ∧ InputPoint α p
  ptr : Opening.load α (Interpolation.ptr o.out.plan) =
    some (.lit (tag o.out.plan.proofLayout.qEvalCptr))
  g2 : α.lookup (Opening.header o.out.plan .g2Base) = some (.keep 256)
  negG2 : α.lookup (Opening.header o.out.plan .negSG2Base) = some (.keep 256)

theorem Inputs.keep (h : Inputs z v o α) (hg : Geometry z o.out.plan out bs)
    (hw : Keeps z α β) : Inputs z v o β :=
  ⟨fun p hp => let ha := h.words p hp; ⟨ha.1,hw.word ha.1 ha.2⟩,
   fun p hp => let ha := h.points p hp; ⟨ha.1,hw.point ha.1 ha.2⟩,
   (hw hg.qPtr (by decide)).load h.ptr,
   hw hg.g2.1 (by decide) _ rfl h.g2,hw hg.g2.2 (by decide) _ rfl h.negG2⟩

theorem scalar_start (h : Frame v n a chunks k cfg o.out.plan)
    (hg : Geometry (atPlan v n a chunks k o.out.plan) o.out.plan out bs)
    (hp : p ∈ Opening.scalarInputs v o) :
    Live (atPlan v n a chunks k o.out.plan) p 32 ∧ InputWord (startHeap v o a chunks δ tail) p := by
  have hh := scalar_band h hp
  have hl := hh.live hg
  refine ⟨hl,hl.safe hg,?_⟩
  rw [Opening.load,startHeap_eq,List.lookup_append,List.lookup_append,List.lookup_append,
    start_miss hg (hh.normal hg),entry_hit hp]
  rfl

theorem point_start (h : Frame v n a chunks k cfg o.out.plan)
    (hg : Geometry (atPlan v n a chunks k o.out.plan) o.out.plan out bs)
    (hp : PointSite (atPlan v n a chunks k o.out.plan) o.out.plan p) :
    Live (atPlan v n a chunks k o.out.plan) p 128 ∧ InputPoint (startHeap v o a chunks δ tail) p := by
  have hh := point_band h hp
  have hl := hh.live hg
  have hn : p ∉ Opening.scalarInputs v o := fun hm => hh.exclusive hg (scalar_band h hm)
  refine ⟨hl,hl.safe hg,?_⟩
  rw [Opening.pointAt,startHeap_eq,List.lookup_append,List.lookup_append,List.lookup_append,
    start_miss hg (hh.normal hg),entry_miss hn,entry_hit ((point_image (δ := δ) h).mpr hp)]
  rfl

theorem inputs (h : Frame v n a chunks k cfg o.out.plan)
    (hg : Geometry (atPlan v n a chunks k o.out.plan) o.out.plan out bs) :
    Inputs (atPlan v n a chunks k o.out.plan) v o (startHeap v o a chunks δ tail) := by
  let z := atPlan v n a chunks k o.out.plan
  let l := o.out.plan
  have he : Opening.header l .g2Base = z.v+480 := by
    rw [Opening.header,hg.addrs.vk,pn_offset]; rfl
  have hf : Opening.header l .negSG2Base = z.v+736 := by
    rw [Opening.header,hg.addrs.vk,pn_offset]; rfl
  have hp : Interpolation.ptr l = z.t+6432 := by rw [Interpolation.ptr,hg.addrs.qEvalCptr,pn_offset]
  have ht : z.v+992 ≤ z.t := hg.theta
  have hm : Interpolation.ptr l ≠ Opening.header l .g2Base := by omega
  have hn : Interpolation.ptr l ≠ Opening.header l .negSG2Base := by omega
  have hq : Opening.header l .negSG2Base ≠ Opening.header l .g2Base := by omega
  refine ⟨fun _ => scalar_start h hg,fun _ => point_start h hg,?_,start_hit ?_,start_hit ?_⟩
  · have hh : (startCells l).lookup (Interpolation.ptr l) =
        some (.word (.lit (tag l.proofLayout.qEvalCptr))) := by
      simp [startCells,List.lookup_cons,beq_eq_false_iff_ne.mpr hm,beq_eq_false_iff_ne.mpr hn]
    rw [Opening.load,start_hit hh]
  · simp [startCells]
  · change (startCells l).lookup (Opening.header l .negSG2Base) = _
    simp [startCells,List.lookup_cons,beq_eq_false_iff_ne.mpr hq]

#assert_axioms Inputs.keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms scalar_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms inputs [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
