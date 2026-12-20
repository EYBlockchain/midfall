import Midfall.Compiler.Coverage.Flow.PcsSimCell
import Midfall.Compiler.Coverage.Flow.PcsSimMarkers

/-! The planner and native prover supply the same mask tables and query calldata indexes. -/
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
theorem sizes (h : Frame v n a chunks k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs) :
    out.pointSets.length = k ∧ bs.length = k := by
  rw [hp.groups.size,hp.count,h.origin.metadata]
  exact ⟨rfl,rfl⟩

theorem context_masks (h : Frame v n a chunks k cfg o.out.plan)
    (hp : Pcs.Planned o.out.plan.meta_ o.out.plan.data out bs)
    (hw : Prepared v o (schedule v a chunks) δ out bs pro) :
    Masked (pro.ctx v o.out.plan) (Opening.x1At o.out.plan) 2 (powerCount bs) ∧
    Masked (pro.ctx v o.out.plan) (Opening.x4At o.out.plan) 3 bs.length := by
  apply mask_key
  · rw [Opening.Program.ctx,hw.width,h.sets,(sizes h hp).2]
    rfl
  · rw [h.addrs.x1,h.addrs.x4,pn_offset,pn_offset]
    omega

theorem context_queries (h : Frame v n a chunks k cfg l)
    (hp : Pcs.Planned l.meta_ l.data out bs) :
    Fused.Queries (pro.ctx v l) l bs.length := by
  rw [(sizes h hp).2]
  constructor
  · intro j hj
    let x := ofInput v n a chunks k l.vk.len
    have hu : x.q + 32*k + 128 + 32 + 32*x.n < 2^256 := h.fit.abi
    rw [h.origin.offsets,Site.q_eq]
    change x.q+j*32 < 2^256
    omega
  · intro j hj
    rw [show j*wordBytes = 32*j from Nat.mul_comm j 32]
    apply Interpolation.calldata _ hj
    rw [Opening.Program.ctx,h.sets]

#assert_axioms sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms context_masks [propext, Classical.choice, Quot.sound] native []
#assert_axioms context_queries [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

