import Midfall.Compiler.Coverage.Flow.PcsProgram

/-! Recover precisely the multiplication trace for every used rotation. -/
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

variable {rot₀ : Int} {rotList : List Int}

theorem slot_rotation (s : Streams) (x : PcsQuerySource) :
    (ref s x).2 = x.rotation s.rotation := by
  cases x with
  | permutationZ _ k => cases k <;> rfl
  | _ => rfl

def active (s : Streams) := s.pcs.map fun x => (ref s x).2

theorem Frame.used (h : Frame v n a cs k cfg l) :
    (Opening.rotations v.cs l).map Rotation.int = active (schedule v a cs) := by
  rw [Opening.rotations,h.origin.metadata,List.map_map]
  exact List.map_congr_left fun x _ => (slot_rotation (schedule v a cs) x).symm

theorem Frame.support (h : Frame v n a cs k cfg l) :
    (active (schedule v a cs)).Perm ((Pcs.references v a cs).map Prod.snd) := by
  rw [← Pcs.logical_order h.initial,Pcs.order,List.map_map]
  exact (Pcs.ZData.perm _).symm.map _

theorem pick (hm : Matches qs ps)
    (hw : rotList ∈ ps) (ht : rot₀ ∈ rotList) : rot₀ ∈ rot qs := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  obtain ⟨a,ha⟩ := (Pcs.catalog _).all (k := i) (hm.size ▸ hi)
  obtain ⟨_,hr,hg⟩ := hm.get _ ha
  rw [List.getElem?_eq_getElem hi] at hg
  rw [Option.some.inj hg] at ht
  obtain ⟨_,_,hp⟩ := Pcs.pair_mem_right hr ht
  exact (Pcs.first_mem _ _).mp (List.mem_of_getElem? hp)

theorem Frame.rotationOrder (h : Frame v n a cs k cfg l) :
    rot (runRows (schedule v a cs) l) = (Pcs.references v a cs).map Prod.snd := by
  rw [← Pcs.logical_order h.initial]
  simp only [Pcs.order,rot,runRows,List.map_map]
  exact List.map_congr_left fun _ hm =>
    (h.available.links _ ((Pcs.ZData.perm _).mem_iff.mp hm)).rot

theorem Specs.active_rotation (h : Specs v n a cs k cfg l)
    (hp : Pcs.Planned l.meta_ l.data out bs)
    (hw : rotList ∈ out.pointSets) (ht : rot₀ ∈ rotList) :
    rot₀ ∈ active (schedule v a cs) := by
  obtain ⟨z,ha⟩ := h.stream.align
  have hx := pick ha.tables ((h.reindexed hp ha).points.perm.mem_iff.mpr hw) ht
  rw [h.rotationOrder] at hx
  exact h.support.mem_iff.mpr hx

theorem Specs.rotation (h : Specs v n a cs k cfg l)
    (hm : rot₀ ∈ active (schedule v a cs)) :
    Opening.rotation v l (Pcs.point v rot₀) = Opening.rotate l (.value rot₀) := by
  have hp (q : Rotation) : v.domain.rotateOmega 1 q = Pcs.point v q.int := (point_rot v q).symm
  have hu := hm
  rw [← h.used] at hu
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
  unfold Opening.rotation
  cases he : (Opening.rotations v.cs l).find? (fun x => v.domain.rotateOmega 1 x == Pcs.point v q.int) with
  | none => exact (List.find?_eq_none.mp he q hq (beq_iff_eq.mpr (hp q))).elim
  | some a =>
    have hz := List.mem_of_find?_eq_some he
    have ha : a.int ∈ active (schedule v _ cs) := h.used ▸
      List.mem_map_of_mem (f := Rotation.int) hz
    have hs := List.find?_some he
    have hh := h.distinct _ (h.support.mem_iff.mp ha) _ (h.support.mem_iff.mp hm)
      ((hp a).symm.trans (eq_of_beq hs))
    simp only [Opening.rotate,hh]
    rfl

#assert_axioms Specs.rotation [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
