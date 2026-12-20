import Midfall.Compiler.Coverage.Flow.PcsTags

/-! Recover the commitment and point index of a single native first-pass update. -/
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


def pts (v : Key) (qs : List Generator.Query) := (firsts (rot qs)).map (Pcs.point v)

def emptyCD (d : Data) (b : Pcs.Row) : Opening.Data Nat :=
  ⟨Opening.sourceLabel (tagged d b.1),tagged d b.1,0,b.2.1.toArray,#[]⟩

theorem Stream.find (h : Stream v l qs) (hpre : pre ⊆ qs) (hu : u ∈ qs) :
    (pts v pre).findIdx? (fun z => z == (back v l u).point) =
      (firsts (rot pre)).findIdx? (fun z => z == u.rotation) := by
  rw [pts,List.findIdx?_map]
  apply findIdx?_congr
  intro x hx
  have hx' : x ∈ rot qs := List.map_subset _ hpre ((Pcs.first_mem _ _).mp hx)
  apply Bool.eq_iff_iff.mpr
  dsimp only [Function.comp_def,back,native]
  rw [beq_iff_eq,beq_iff_eq]
  exact ⟨h.points x hx' u.rotation (List.mem_map_of_mem hu),congrArg _⟩

theorem Stream.locate (h : Stream v l qs) (hpre : pre ⊆ qs) (hu : u ∈ qs) :
    NativeSchedule.locate (pts v pre) (back v l u).point =
      (pos (rot pre) u.rotation,pts v (pre ++ [u])) := by
  rw [NativeSchedule.locate,h.find hpre hu]
  have he := Pcs.located pre u
  cases hg : (firsts (rot pre)).findIdx? (fun z => z == u.rotation) <;>
    simp only [hg,Prod.mk.injEq] at he <;>
    rw [pts,pts,← he.1,← he.2]
  simp [back,native]

theorem Stream.seek (h : Stream v l qs) (hpre : pre ⊆ qs) (hu : u ∈ qs) :
    ((rows pre).map (emptyCD l.data)).findIdx?
      (fun cd => slotEq cd.commitment (back v l u).commitment) =
      (firsts (keys pre)).findIdx? (fun z => z == u.comm) := by
  rw [rows,List.map_map,List.findIdx?_map]
  apply findIdx?_congr
  intro x hx
  exact h.beq (List.map_subset _ hpre ((Pcs.first_mem _ _).mp hx)) (List.mem_map_of_mem hu)

theorem rowAt (d : Data) (hc : c ∈ keys qs) :
    listAt ((rows qs).map (emptyCD d)) (pos (keys qs) c) = some (emptyCD d (row qs c)) := by
  rw [rows,List.map_map,listAt_eq_getElem _ _ (by rw [List.length_map]; exact Pcs.pos_lt hc),
    List.getElem_map,show (firsts (keys qs))[pos (keys qs) c]'(Pcs.pos_lt hc) = c from
      List.getElem_idxOf (Pcs.pos_lt hc)]
  rfl

theorem replace_eq_set {α : Type} (xs : List α) (x : α) (hi : i < xs.length) :
    listReplaceAt xs i x = xs.set i x := by
  rw [listReplaceAt_eq_take_append_drop _ _ _ hi,List.set_eq_take_append_cons_drop,ite_eq_left hi,
    List.append_assoc]
  rfl

#assert_axioms Stream.seek [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
