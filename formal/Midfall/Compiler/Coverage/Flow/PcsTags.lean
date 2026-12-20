import Midfall.Compiler.Coverage.Flow.PcsWidth

/-! Injective key recovery for commitment memory, restricted to the query stream. -/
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


open Pcs (site firsts pos keys rows row rot onKey)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
noncomputable section

/-- Used only in the simulation relation. The checked compiler reads the tag
    directly from the query it received. -/
def tag (d : Data) (p : EcPoint) : Pcs.Slot :=
  Function.invFun (Pcs.address d) (some p)

def tagged (d : Data) (p : EcPoint) := comm (tag d p) p

def back (v : Key) (l : Vm.Plan) (q : Generator.Query) : Opening.Query Nat :=
  native v l (tag l.data q.comm) q

def runRows (s : Streams) (l : Vm.Plan) := (Pcs.ZData.permuted s).map (go s l.data)

theorem retag {x : Pcs.Slot} (h : (commitments d).Nodup) (hx : Pcs.address d x = some c) :
    tag d c = x := by
  apply Pcs.injective h _ hx
  exact Function.invFun_eq (f := Pcs.address d) ⟨x,hx⟩

theorem Frame.converted (h : Frame v n a cs k cfg l) :
    let s := schedule v a cs
    (raw v s l).toList = (runRows s l).map (back v l) := by
  intro s
  unfold raw runRows
  rw [List.map_map]
  apply List.map_congr_left
  intro z hz
  rw [Function.comp_apply,back,retag h.available.separated
    (h.available.links z ((Pcs.ZData.perm s).mem_iff.mp hz)).ptr]
  rfl

structure Stream (v : Key) (l : Vm.Plan) (qs : List Generator.Query) : Prop where
  unique : Pcs.Unique qs
  points : Pcs.Scan.Distinct (rot qs) (Pcs.point v)
  addresses : ∀ c ∈ keys qs, Pcs.address l.data (tag l.data c) = some c

theorem Specs.stream (h : Specs v n a cs k cfg l) : Stream v l (runRows (schedule v a cs) l) := by
  let s := schedule v a cs
  have ha := h.available
  constructor
  · exact ((((Pcs.ZData.perm s).map (go s l.data)).map Pcs.site).nodup_iff).mpr
      (ha.single h.form.unique)
  · have hr : rot (runRows s l) = (Pcs.references v a cs).map Prod.snd := by
      rw [← Pcs.logical_order h.initial]
      simp only [Pcs.order,rot,runRows,List.map_map]
      exact List.map_congr_left fun _ hm => (ha.links _ ((Pcs.ZData.perm s).mem_iff.mp hm)).rot
    rw [hr]
    exact h.distinct
  · intro c hc
    rw [keys,runRows,List.map_map] at hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    have he := (ha.links z ((Pcs.ZData.perm s).mem_iff.mp hz)).ptr
    dsimp only [Function.comp_def]
    rw [retag ha.separated he]
    exact he

theorem Stream.beq (h : Stream v l qs) (hc : c ∈ keys qs) (hc' : c' ∈ keys qs) :
    Opening.slotEq (tagged l.data c) (tagged l.data c') = (c == c') := by
  rw [Opening.slotEq,tagged,tagged,key_comm,key_comm]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  refine ⟨fun he => ?_,congrArg _⟩
  have ha := h.addresses c hc
  rw [he,h.addresses c' hc'] at ha
  exact (Option.some.inj ha).symm

#assert_axioms Specs.stream [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
