import Midfall.Compiler.Coverage.Pcs.Indexed
import Midfall.Compiler.Coverage.Flow.PcsSecond

/-! Total and matching lookups in both commitment catalogs. -/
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


def slotNo (rs : List Pcs.Row) (b : Pcs.Row) : Nat :=
  (btreeMapGet (Pcs.build rs) (Pcs.key b)).getD 0

theorem Stream.indexed (h : Stream v l qs) (hb : b ∈ rows qs) :
    btreeMapGet (Pcs.build (rows qs)) (Pcs.key b) = some (slotNo (rows qs) b) ∧
    (Pcs.key b,slotNo (rows qs) b) ∈ numbering (rows qs) := by
  have hx := Pcs.fits h.unique
  have hg := (Pcs.table (t := []) (rows qs) ⟨by simp⟩ hx.bounded).2.2
  have hm := (hg (Pcs.key b)).mpr (Or.inl (List.mem_map_of_mem hb))
  obtain ⟨p,hp,hk⟩ := List.mem_map.mp hm
  have he : btreeMapGet (Pcs.build (rows qs)) (Pcs.key b) = some p.2 :=
    hk ▸ (Pcs.catalog _).one hp
  simp only [slotNo,he,Option.getD_some,true_and]
  rw [← hk]
  exact ((numbered _).same p).mpr hp

theorem unique_find {α : Type} {xs : List α} {p : α → Bool} {x : α}
    (hx : x ∈ xs) (hp : p x) (h : ∀ y ∈ xs, p y → y = x) : xs.find? p = some x := by
  cases hg : xs.find? p with
  | none => exact (List.find?_eq_none.mp hg x hx hp).elim
  | some y => exact congrArg some (h y (List.mem_of_find?_eq_some hg) (List.find?_some hg))

theorem Stream.number (h : Stream v l qs) (hb : b ∈ rows qs) :
    (numbering (rows qs)).find? (fun p => p.1 == Pcs.key b) =
      some (Pcs.key b,slotNo (rows qs) b) := by
  have hm := (h.indexed hb).2
  refine unique_find hm ?_ ?_
  · exact BEq.rfl
  intro p hp he
  exact Pcs.injective_on (Pcs.catalog _).primary (((numbered _).same p).mp hp)
    (((numbered _).same _).mp hm) (eq_of_beq he)

theorem has_row (hu : u ∈ qs) : row qs u.comm ∈ rows qs :=
  List.mem_map_of_mem ((Pcs.first_mem _ _).mpr (List.mem_map_of_mem hu))

theorem in_row (hu : u ∈ qs) : pos (rot qs) u.rotation ∈ Pcs.key (row qs u.comm) :=
  (tree_mem _ _).mpr (List.mem_map_of_mem (Pcs.onKey_mem.mpr ⟨hu,rfl⟩))

theorem Stream.recorded (h : Stream v l qs) (hu : u ∈ qs) :
    ((rows qs).map (record l.data)).find? (fun e => slotEq e.1 (back v l u).commitment) =
    some (record l.data (row qs u.comm)) := by
  refine unique_find (List.mem_map_of_mem (has_row hu)) ?_ ?_
  · exact BEq.rfl
  intro x hx he
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have hh := h.beq ((Pcs.first_mem _ _).mp hc) (List.mem_map_of_mem hu)
  change slotEq (tagged l.data c) (tagged l.data u.comm) = true at he
  rw [hh,beq_iff_eq] at he
  rw [he]

theorem Stream.point (h : Stream v l qs) (hu : u ∈ qs) :
    (pts v qs).findIdx? (fun z => z == (back v l u).point) = some (pos (rot qs) u.rotation) :=
  (h.find (List.Subset.refl _) hu).trans (Pcs.pos_find (List.mem_map_of_mem hu))

theorem index_at {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α} (hx : x ∈ xs) :
    xs.findIdx? (fun z => z == x) = some (xs.idxOf x) :=
  List.findIdx?_eq_some_of_exists ⟨x,hx,BEq.rfl⟩

#assert_axioms Stream.recorded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stream.number [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
