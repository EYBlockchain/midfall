import Midfall.Compiler.Coverage.Pcs.ScanStep

/-! Native set count from logical references when signed rotations denote distinct field points. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
open NativeSchedule (Entry Grouping scan locate)
namespace Scan
variable {F : Type} [BEq F] [LawfulBEq F] {xs : List (Entry F)} {y : Entry F} {c : Slot}

open Midfall.LoweringV3 (addKeyFind foldl_addKeyFind_map foldl_addKeyFind_length_eq_btreeMap
  natSort_eq_btreeSetFromList_of_nodup findIdx?_congr)

def index (xs : List (Entry F)) :=
  (firsts (used xs)).map fun c => btreeSetFromList natCmp (hits xs c)

theorem count_nonempty (h : xs.Nodup) : NativeSchedule.count xs =
    some ((index xs).foldl btreeMapEntryOrInsert []).length := by
  have hr : scan xs [] [] = some (groups xs) := by simpa [scan] using replay h []
  unfold NativeSchedule.count
  rw [hr,Option.map_some,foldl_addKeyFind_map,foldl_addKeyFind_length_eq_btreeMap]
  have he : (groups xs).map (fun g => natSort g.2.toList) = index xs := by
    rw [groups,List.map_map,index]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_def,grp,List.toList_toArray]
    exact natSort_eq_btreeSetFromList_of_nodup _ (entries h _)
  rw [he]

theorem count_none : NativeSchedule.count xs = none ↔ ¬xs.Nodup := by
  constructor
  · intro he h
    rw [count_nonempty h] at he
    contradiction
  · intro h
    have hr : scan xs [] [] = none := by simpa using repeat_fails h []
    rw [NativeSchedule.count,hr]; rfl

def Distinct (ys : List Int) (g : Int → F) : Prop :=
  ∀ x ∈ ys, ∀ y ∈ ys, g x = g y → x = y

variable {ys : List Int} {g : Int → F} {zs : List Ref}

theorem first_map (h : Distinct ys g) : firsts (ys.map g) = (firsts ys).map g := by
  have he := project (xs := ys) (f := g) (g := id) id g
    (fun x hx y hy => ⟨h x hx y hy,congrArg g⟩) (fun _ _ => rfl)
  simpa using he

theorem pos_map (h : Distinct ys g) {x : Int} (hx : x ∈ ys) :
    pos (ys.map g) (g x) = pos ys x := by
  apply Option.some.inj
  rw [← pos_find (List.mem_map_of_mem hx),← pos_find hx,first_map h,List.findIdx?_map]
  apply findIdx?_congr
  intro y hy
  exact Bool.eq_iff_iff.mpr (by
    simp only [Function.comp_def,beq_iff_eq]
    exact ⟨h y ((first_mem _ _).mp hy) x hx,congrArg g⟩)

def convert (g : Int → F) (z : Ref) : Entry F := (z.1,g z.2)

theorem hit_map (h : Distinct (zs.map Prod.snd) g) (c : Slot) :
    hits (zs.map (convert g)) c = indices zs c := by
  have hr : (zs.map (convert g)).map Prod.snd = (zs.map Prod.snd).map g := by
    rw [List.map_map,List.map_map]; rfl
  rw [hits,hr,select,List.filter_map,List.map_map,indices]
  apply List.map_congr_left
  intro a ha
  exact pos_map h (List.mem_map_of_mem (List.mem_filter.mp ha).1)

theorem count_map (h : Distinct (zs.map Prod.snd) g) (hd : zs.Nodup) :
    NativeSchedule.count (zs.map (convert g)) = some ((masks zs).foldl btreeMapEntryOrInsert []).length := by
  have hn : (zs.map (convert g)).Nodup := by
    apply List.Nodup.map_on _ hd
    intro x hx y hy he
    have e₁ := congrArg Prod.fst he
    have e₂ := congrArg Prod.snd he
    exact Prod.ext e₁ (h _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy) e₂)
  have he : index (zs.map (convert g)) = masks zs := by
    rw [index,used,List.map_map,masks]
    apply List.map_congr_left
    intro c _
    exact congrArg _ (hit_map h c)
  rw [count_nonempty hn,he]

end Scan

end Pcs


#assert_axioms Pcs.Scan.count_nonempty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.count_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.first_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.pos_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.hit_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.count_map [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
