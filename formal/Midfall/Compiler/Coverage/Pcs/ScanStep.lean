import Midfall.Compiler.Coverage.Pcs.ScanState

/-! Native shadow grouping accepts exactly prefixes without duplicate openings. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
open NativeSchedule (Entry Grouping scan locate)
namespace Scan
variable {F : Type} [BEq F] [LawfulBEq F] {xs : List (Entry F)} {y : Entry F} {c : Slot}

theorem add (h : y.1 ∉ used xs) : groups (xs ++ [y]) = groups xs ++ [(y.1,#[point xs y])] := by
  have he : (firsts (used xs)).map (grp (xs ++ [y])) = groups xs := by
    apply List.map_congr_left
    intro c hc
    have hn : y.1 ≠ c := fun h₀ => h (h₀.symm ▸ (first_mem _ _).mp hc)
    rw [grp,grp,next,ite_eq_right (mt eq_of_beq hn)]
  have hk : used (xs ++ [y]) = used xs ++ [y.1] := by simp [used]
  rw [groups,hk,new h,List.map_append,he,List.map_singleton,grp,next,ite_eq_left BEq.rfl,empty h]
  rfl

theorem replace (h : y.1 ∈ used xs) :
    groups (xs ++ [y]) = listReplaceAt (groups xs) (pos (used xs) y.1)
      (y.1,(grp xs y.1).2.push (point xs y)) := by
  have hk : used (xs ++ [y]) = used xs ++ [y.1] := by simp [used]
  have hi : pos (used xs) y.1 < (groups xs).length := by
    rw [groups,List.length_map]; exact pos_lt h
  have hg : listReplaceAt (groups xs) (pos (used xs) y.1) = fun v =>
      (groups xs).set (pos (used xs) y.1) v := by
    funext v
    rw [Midfall.LoweringV3.listReplaceAt_eq_take_append_drop _ _ _ hi,
      List.set_eq_take_append_cons_drop,ite_eq_left hi,List.append_assoc]
    rfl
  rw [hg,groups,hk,old h,set_of_one (grp xs) (grp (xs ++ [y])) h]
  · have hh : grp (xs ++ [y]) y.1 = (y.1,(grp xs y.1).2.push (point xs y)) := by
      simp [grp,next]
    rw [hh]; rfl
  · intro c _ hc
    rw [grp,grp,next,ite_eq_right (mt eq_of_beq hc)]

theorem step (xs tail : List (Entry F)) (y : Entry F) :
    scan (y::tail) (pts xs) (groups xs) =
      (if y ∈ xs then none else scan tail (pts (xs ++ [y])) (groups (xs ++ [y]))) := by
  rw [scan,pos_ok,find_ok]
  by_cases h : y.1 ∈ used xs
  · simp only [pos_find h,group_at h,replace h]
    have hm : (grp xs y.1).2.toList.contains (point xs y) = true ↔ y ∈ xs := by
      rw [List.contains_iff_mem,grp,List.toList_toArray,collision]
    simp only [hm]
    rfl
  · have hy : y ∉ xs := fun hy => h (List.mem_map_of_mem hy)
    rw [(pos_absent h).1,ite_eq_right hy,add h]

theorem replay (h : xs.Nodup) (tail : List (Entry F)) :
    scan (xs ++ tail) [] [] = scan tail (pts xs) (groups xs) := by
  induction xs using List.reverseRecOn generalizing tail with
  | nil => rfl
  | append_singleton xs y ih =>
    rw [List.nodup_append] at h
    have hn : y ∉ xs := fun hy => h.2.2 y hy y List.mem_cons_self rfl
    rw [List.append_assoc,List.singleton_append,ih h.1,step,ite_eq_right hn]

theorem repeat_fails (h : ¬xs.Nodup) (tail : List (Entry F)) : scan (xs ++ tail) [] [] = none := by
  induction xs using List.reverseRecOn generalizing tail with
  | nil => exact (h List.nodup_nil).elim
  | append_singleton xs y ih =>
    rw [List.append_assoc,List.singleton_append]
    by_cases hd : xs.Nodup
    · have hm : y ∈ xs := by
        by_contra hy
        exact h (List.nodup_append.mpr ⟨hd,List.nodup_singleton _,
          fun x hx z hz he => hy ((he.trans (List.mem_singleton.mp hz)) ▸ hx)⟩)
      rw [replay hd,step,ite_eq_left hm]
    · exact ih hd _

end Scan

end Pcs


#assert_axioms Pcs.Scan.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.replace [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.repeat_fails [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
