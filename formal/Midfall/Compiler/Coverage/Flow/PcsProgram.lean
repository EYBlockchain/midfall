import Midfall.Compiler.Coverage.Flow.PcsValid
import Midfall.Compiler.Coverage.Pcs.Render

/-! Coverage of the symbolic PCS compiler up to symbolic execution, for both quotient implementations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section


open Opening (Bucket Buckets)
variable {bs bs' : List (List CommitmentEntry)} {es : List CommitmentEntry} {e₀ : CommitmentEntry}
    {init : List (List CommitmentEntry)} {srcSets out : Generator.IntermediateSets}
    {ps : List (List Int)} {ord m : List Nat}

open Vm.Execution (plus times)
open Opening (Point)
variable {lin : Point} {weights : List Vm.Term} {cols : List ColumnData}

open Pcs.Render (powerCount)
variable (δ : Fr r)

def groupJoint (v : Key) (o : CertOut) (out : Generator.IntermediateSets)
    (bs : List (List CommitmentEntry)) :=
  joint v o.out.plan (Opening.linPoint v o) (Opening.weights 2 (powerCount bs)) bs out.pointSets

structure Prepared (v : Key) (o : CertOut) (s : Streams) (δ : Fr r)
    (out : Generator.IntermediateSets) (bs : List (List CommitmentEntry)) (p : Opening.Program) : Prop where
  generated : Opening.generate v o (model v s o.out.plan δ) = some p
  accepted : Opening.rejectedAtZero p.qs = true
  checked : p.joint.valid (Opening.nSets o.out.plan) = true
  matrix : p.joint = groupJoint v o out bs
  width : p.width = powerCount bs

theorem Specs.reindexed (h : Specs v n a cs k cfg l)
    (hp : Pcs.Planned l.meta_ l.data out bs)
    (ha : Aligned (runRows (schedule v a cs) l) srcSets) : Reindex srcSets out :=
  sort_matches ha.indexed.bounded ((h.compilerPartition ha).symm.trans hp.generated)

theorem build_native (v : Key) (o : CertOut) (qs : List Generator.Query)
    (hi : Pcs.Indexed n srcSets)
    (hs : Reindex srcSets out) (hg : Pcs.Groups out bs) :
    let q := unsorted v o.out.plan qs srcSets
    let b := Opening.buckets q.1 q.2.size
    Opening.most b = powerCount bs ∧
    Opening.build (Opening.linPoint v o) (Opening.weights 2 (Opening.most b)) b q.2 =
      some (groupJoint v o out bs) := by
  obtain ⟨bs',hb',hg'⟩ := Pcs.buckets hi.bounded
  intro q b
  have he : b = table o.out.plan qs bs' := by
    dsimp only [b,q,unsorted]
    rw [List.size_toArray,List.length_map]
    exact native_buckets _ _ hi.bounded hb'
  have hw : Opening.most b = powerCount bs := by
    rw [he,most]
    exact hs.maximum hg' hg
  refine ⟨hw,?_⟩
  rw [hw,he]
  exact hs.build hi hg' hg v o.out.plan qs _ _

theorem Specs.prepared (h : Specs v n a cs k cfg o.out.plan)
    (hp : Pcs.Planned o.out.plan.meta_ o.out.plan.data out bs) :
    ∃ p, Prepared v o (schedule v a cs) δ out bs p := by
  let s := schedule v a cs
  let l := o.out.plan
  obtain ⟨src,ha⟩ := h.stream.align
  have hs := h.reindexed hp ha
  obtain ⟨hw,he⟩ := build_native v o _ ha.indexed hs hp.groups
  let uns := unsorted v l (runRows s l) src
  let p : Opening.Program := ⟨raw v s l,uns.1,uns.2,groupJoint v o out bs⟩
  refine ⟨p,?_,h.rejected,h.valid ha hs hp.indexed hp.groups _ _,rfl,hw⟩
  have hc : (Opening.image v l (model v s l δ)).queries = .ok (raw v s l) := h.queries δ
  dsimp only [s,l] at hc
  simp only [Opening.generate,hc,Except.toOption,Option.bind_eq_bind,Option.bind_some,
    h.nativePartition ha]
  rw [he]
  rfl

#assert_axioms Specs.prepared [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
