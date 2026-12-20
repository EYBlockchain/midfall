import Midfall.Compiler.Coverage.Flow.PcsSimContext

/-! Resolve grouped commitments to concrete memory, the identity, or the native linear combination. -/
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
theorem point_source (hg : Geometry z o.out.plan out bs) (hi : Inputs z v o s.heap)
    (hp : PointSite z o.out.plan p) :
    Fused.PointSource (setup cs ctx o.out.plan bs y s) p := by
  obtain ⟨hl,ha⟩ := hi.points _ hp
  exact ⟨ha,hl.above hg.final.ge⟩

theorem word_source (hg : Geometry z o.out.plan out bs) (hi : Inputs z v o s.heap)
    (hp : p ∈ Opening.scalarInputs v o) :
    Fused.WordSource (setup cs ctx o.out.plan bs y s) p := by
  obtain ⟨hl,ha⟩ := hi.words _ hp
  exact ⟨ha,hl.above hg.final.ge⟩

theorem ranges (hp : col ∈ PcsProof.pointRanges z.s l z.a) :
    ∃ p, col = concrete p ∧ PointSite z l p := by
  rcases List.mem_append.mp hp with hf|ha
  · obtain ⟨j,hj,hc⟩ := PcsProof.pointNumber hf
    exact ⟨_,hc,.inr (.inr (.inr (.inl (slot_mem hj))))⟩
  · obtain ⟨j,hj,hc⟩ := PcsProof.pointNumber ha
    have hu : j < z.s.commitments.length := by
      rw [z.s.length_commitments]
      unfold freePoints at hj
      omega
    exact ⟨_,hc,.inr (.inr (.inr (.inr (slot_mem hu))))⟩

theorem tag_id (h : Frame v n a chunks k cfg l) : Fused.source l g1Identity = [] := by
  have ha : Pcs.address l.data (some (.instance_ 0 0)) = some g1Identity := by
    rw [Pcs.address,h.available.identity]
    rfl
  rw [Fused.source,PcsProof.tagged,PcsProof.retag h.available.separated ha]
  rfl

theorem tag_lin (h : Frame v n a chunks k cfg l) :
    Fused.source l (linearizationComm l.data) = Fused.linear l := by
  have ha : Pcs.address l.data none = some (linearizationComm l.data) := rfl
  rw [Fused.source,PcsProof.tagged,PcsProof.retag h.available.separated ha]
  rfl

theorem tag_point (hp : p ≠ 0) (hn : concrete p ≠ linearizationComm l.data)
    (ha : Pcs.address l.data (PcsProof.tag l.data (concrete p)) = some (concrete p)) :
    Fused.source l (concrete p) = unitPoint p := by
  rw [Fused.source,PcsProof.tagged]
  cases hx : PcsProof.tag l.data (concrete p) with
  | none =>
    rw [hx] at ha
    exact (hn (Option.some.inj ha.symm)).elim
  | some i =>
    have he : PcsProof.base (concrete p) = p := pn_offset p
    rw [PcsProof.comm,Opening.pointOf,he,ite_eq_right hp]

theorem sources (h : Specs v n a chunks k cfg o.out.plan)
    (hp : Pcs.Planned o.out.plan.meta_ o.out.plan.data out bs)
    (hg : Geometry (atPlan v n a chunks k o.out.plan) o.out.plan out bs)
    (hi : Inputs (atPlan v n a chunks k o.out.plan) v o s.heap)
    (he : es ∈ bs) (hc : c ∈ es) :
    Fused.sourceOf (setup cs ctx o.out.plan bs y s) c.comm := by
  let l := o.out.plan
  have hm := PcsProof.grouped_mem hp.groups hp.indexed he hc
  change Fused.sourceOf (setup cs ctx l bs y s) c.comm
  unfold Fused.sourceOf
  by_cases h₁ : c.comm = g1Identity
  · rw [ite_eq_left ((Pcs.ec_true ..).mpr h₁),h₁]
    exact tag_id h.toFrame
  rw [ite_eq_right (mt (Pcs.ec_true ..).mp h₁)]
  by_cases h₂ : c.comm = linearizationComm l.data
  · erw [ite_eq_left ((Pcs.ec_true ..).mpr h₂),h₂]
    exact tag_lin h.toFrame
  erw [ite_eq_right (mt (Pcs.ec_true ..).mp h₂)]
  have hu := h.pointSites.mem_iff.mpr (h.entry_mem hp hm)
  have heq : symbolic "QUOTIENT_MPTR" = linearizationComm l.data := by
    show _ = linearizationComm o.out.plan.data
    rw [h.allocated]
    rfl
  rcases List.mem_cons.mp hu with hu|hu
  · exact (h₁ hu).elim
  rcases List.mem_cons.mp hu with hu|hu
  · exact (h₂ (hu.trans heq)).elim
  obtain ⟨p,hc,hp'⟩ := ranges (z := atPlan v n a chunks k o.out.plan) hu
  have ha := h.stream.addresses _ (h.originates hp c hm).1
  rw [hc] at ha h₂ ⊢
  have hl := (hi.points _ hp').1.1
  have hw := hg.start
  exact ⟨p,tag_point (by omega) h₂ ha,concrete_slot,point_source hg hi hp'⟩

#assert_axioms sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms word_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms ranges [propext, Classical.choice, Quot.sound] native []
#assert_axioms tag_id [propext, Classical.choice, Quot.sound] native []
#assert_axioms tag_lin [propext, Classical.choice, Quot.sound] native []
#assert_axioms tag_point [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
