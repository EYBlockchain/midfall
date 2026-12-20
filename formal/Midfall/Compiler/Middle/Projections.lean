import Midfall.Compiler.Middle.Rows

/-! The two projections of each typed row sequence agree exactly with
the target slots and the actual native events, preserving order within
each commitment group and across transcript squeezes. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

open Midfall.CheckedGenerator.Parser (Row Slot Event Dimensions Saved advice products lookups trash helperGroup)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {p q n : Nat}


theorem point_slots (p : Nat) (qs : List G) :
    (pointRows p qs).map Row.slot = Parser.pointSlots p qs.length := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => rw [pointRows,List.map_cons,ih,List.length_cons,Parser.pointSlots]; rfl

theorem point_events (p : Nat) (qs : List G) :
    (pointRows p qs).map Row.event = qs.map Event.point := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => rw [pointRows,List.map_cons,ih]; rfl

theorem field_slots {f : Nat → FrR → Row G} {g : Nat → Slot}
    (he : ∀ p z, (f p z).slot = g p) (p : Nat) (zs : List FrR) :
    (fieldRows f p zs).map Row.slot = Parser.fieldSlots g p zs.length := by
  induction zs generalizing p with
  | nil => rfl
  | cons z zs ih => rw [fieldRows,List.map_cons,he,ih,List.length_cons,Parser.fieldSlots]

theorem field_events {f : Nat → FrR → Row G}
    (he : ∀ p z, (f p z).event = .scalar z) (p : Nat) (zs : List FrR) :
    (fieldRows f p zs).map Row.event = zs.map Event.scalar := by
  induction zs generalizing p with
  | nil => rfl
  | cons z zs ih => rw [fieldRows,List.map_cons,he,ih]; rfl

theorem group_slots (a b : Nat) (vs : List (Logup.Committed G)) :
    (groupRows a b vs).map Row.slot =
      Parser.groupSlots a b (vs.map (·.helperPolys.size)) := by
  induction vs generalizing a b with
  | nil => rfl
  | cons v vs ih =>
    rw [groupRows,List.map_append,point_slots,Array.length_toList,List.map_cons,ih,
      List.map_cons,Parser.groupSlots]
    rfl

theorem group_events (a b : Nat) (vs : List (Logup.Committed G)) :
    (groupRows a b vs).map Row.event = (vs.flatMap helperGroup).map Event.point := by
  induction vs generalizing a b with
  | nil => rfl
  | cons v vs ih =>
    simp only [groupRows,List.map_append,point_events,List.map_cons,ih,List.flatMap_cons,
      helperGroup,List.append_assoc,List.cons_append,List.nil_append]
    rfl

theorem rows_slots (hd : Dimensions vk l.proofLayout.qEvals.itemCount x) :
    (rows vk l x).map Row.slot = Parser.slots vk l := by
  have he := field_slots (f := Row.eval (G := G)) (g := Slot.eval) (fun _ _ => rfl)
  have hq := field_slots (f := Row.qeval (G := G)) (g := Slot.qeval) (fun _ _ => rfl)
  simp only [rows,traceRows,algebraRows,tailRows,List.map_append,List.map_cons,List.map_nil,
    point_slots,he,hq,group_slots,List.length_map,Array.length_toList,hd.adv,hd.mult,hd.perm,
    hd.groups,hd.trashcans,hd.limbs,hd.eval,hd.sets]
  rfl

theorem rows_events (vk : VerifyingKey FrR G) (l : Vm.Plan) (x : SnapXcript r G) :
    (rows vk l x).map Row.event = Parser.events vk x := by
  have he := field_events (f := Row.eval (G := G)) (fun _ _ => rfl)
  have hq := field_events (f := Row.qeval (G := G)) (fun _ _ => rfl)
  simp only [rows,traceRows,algebraRows,tailRows,List.map_append,List.map_cons,List.map_nil,
    point_events,he,hq,group_events]
  rfl

#assert_axioms rows_slots [propext, Classical.choice, Quot.sound] native []
#assert_axioms rows_events [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

