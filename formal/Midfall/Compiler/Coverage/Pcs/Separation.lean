import Midfall.Compiler.Coverage.Pcs.Shadow

/-! Exact role of the zero challenge in the native point-set width checker. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
open NativeSchedule (Entry Grouping scan locate)
namespace Scan
variable {F : Type} [BEq F] [LawfulBEq F] {xs : List (Entry F)} {y : Entry F} {c : Slot}

variable {zs : List Ref} {g : Int → F} {s : Streams}
open NativeSchedule (scale)

omit [BEq F] [LawfulBEq F] in
theorem repeat_slot [MulZeroOneClass F] (g : Int → F) :
    ((zs.map (convert g)).map (scale 0)).Nodup ↔ (zs.map Prod.fst).Nodup := by
  have he : (zs.map (convert g)).map (scale 0) =
      (zs.map Prod.fst).map (fun c => (c,(0 : F))) := by
    simp [List.map_map,Function.comp_def,convert,scale,NativeSchedule.mapPoint]
  rw [he]
  exact ⟨List.Nodup.of_map _,fun h => h.map (fun {_ _} he => Prod.mk.inj he |>.1)⟩

theorem width_iff [Field F] (g : Int → F)
    (h : Distinct ((order s).map Prod.snd) g) (hf : Form s) :
    NativeSchedule.width? ((order s).map (convert g)) = some (needed s) ↔
      ¬((order s).map Prod.fst).Nodup := by
  rw [NativeSchedule.width?]
  have he : NativeSchedule.count (((order s).map (convert g)).map (scale 0)) = none ↔
      ¬((order s).map Prod.fst).Nodup := by rw [count_none,repeat_slot]
  rw [← he]
  cases hz : NativeSchedule.count (((order s).map (convert g)).map (scale 0)) <;>
    simp [count_map h hf.ordered,needed]

end Scan

end Pcs


#assert_axioms Pcs.Scan.repeat_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.width_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
