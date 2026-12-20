import Midfall.Compiler.Coverage.Pcs.Reservation

/-! Native grouping state characterized by a prefix of logical queries. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
open NativeSchedule (Entry Grouping scan locate)
namespace Scan
variable {F : Type} [BEq F] [LawfulBEq F] {xs : List (Entry F)} {y : Entry F} {c : Slot}

def pts (xs : List (Entry F)) := firsts (xs.map Prod.snd)
def used (xs : List (Entry F)) := xs.map Prod.fst
def select (xs : List (Entry F)) (c : Slot) := xs.filter fun x => x.1 == c
def hits (xs : List (Entry F)) (c : Slot) :=
  (select xs c).map fun q => pos (xs.map Prod.snd) q.2
def grp (xs : List (Entry F)) (c : Slot) : Grouping := (c, (hits xs c).toArray)
def groups (xs : List (Entry F)) := (firsts (used xs)).map (grp xs)
def point (xs : List (Entry F)) (y : Entry F) := pos (xs.map Prod.snd) y.2

omit [BEq F] [LawfulBEq F] in
theorem chosen {z : Entry F} : z ∈ select xs c ↔ z ∈ xs ∧ z.1 = c := by simp [select]

omit [LawfulBEq F] in
theorem empty (h : c ∉ used xs) : hits xs c = [] := by
  have he : select xs c = [] :=
    List.filter_eq_nil_iff.mpr fun q hq eq => h (List.mem_map.mpr ⟨q,hq,eq_of_beq eq⟩)
  rw [hits,he]; rfl

theorem next (xs : List (Entry F)) (y : Entry F) (c : Slot) :
    hits (xs ++ [y]) c =
      if y.1 == c then hits xs c ++ [point xs y] else hits xs c := by
  have h₁ : (select xs c).map (fun z => pos (xs.map Prod.snd ++ [y.2]) z.2) = hits xs c :=
    List.map_congr_left fun _ hz => pos_keep (List.mem_map_of_mem (chosen.mp hz).1) _
  have h₂ : select (xs ++ [y]) c = select xs c ++ (if y.1 == c then [y] else []) := by
    simp [select,List.filter_cons]
  conv_lhs => rw [hits,h₂,List.map_append,List.map_append,List.map_singleton,h₁]
  split <;> simp only [point,List.map_singleton,pos_push,List.map_nil,List.append_nil]

theorem pos_ok (xs : List (Entry F)) (y : Entry F) :
    locate (pts xs) y.2 = (point xs y,pts (xs ++ [y])) := by
  rw [pts,pts,List.map_append,List.map_singleton,point,locate]
  by_cases h : y.2 ∈ xs.map Prod.snd
  · rw [old h,pos_find h]
  · rw [new h,(pos_absent h).1,(pos_absent h).2]

omit [LawfulBEq F] in
theorem find_ok (xs : List (Entry F)) (c : Slot) :
    ((groups xs).findIdx? fun u => u.1 == c) = ((firsts (used xs)).findIdx? fun x => x == c) := by
  rw [groups,List.findIdx?_map]
  rfl

omit [LawfulBEq F] in
theorem group_at (h : c ∈ used xs) :
    listAt (groups xs) (pos (used xs) c) = some (grp xs c) := by
  rw [groups,Midfall.LoweringV3.listAt_eq_getElem _ _ (by rw [List.length_map]; exact pos_lt h),
    List.getElem_map]
  have he : (firsts (used xs))[pos (used xs) c]'(pos_lt h) = c := List.getElem_idxOf (pos_lt h)
  rw [he]

theorem collision : point xs y ∈ hits xs y.1 ↔ y ∈ xs := by
  constructor
  · intro hm
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hm
    obtain ⟨hx,hc⟩ := chosen.mp hx
    have ht : x.2 ∈ xs.map Prod.snd := List.mem_map_of_mem hx
    have hl : point xs y < (pts xs).length := he ▸ pos_lt ht
    have hu := (first_mem _ _).mp (List.idxOf_lt_length_iff.mp hl)
    have hxy : x = y := Prod.ext hc (pos_inj ht hu he)
    exact hxy ▸ hx
  · intro hm
    exact List.mem_map.mpr ⟨y,chosen.mpr ⟨hm,rfl⟩,rfl⟩

theorem entries (h : xs.Nodup) (c : Slot) : (hits xs c).Nodup := by
  apply List.Nodup.map_on _ (List.filter_sublist.nodup h)
  intro a ha b hb he
  obtain ⟨ha,ea⟩ := chosen.mp ha
  obtain ⟨hb,eb⟩ := chosen.mp hb
  exact Prod.ext (ea.trans eb.symm) (pos_inj (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) he)

end Scan

end Pcs


#assert_axioms Pcs.Scan.chosen [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.pos_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.find_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.group_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.collision [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Scan.entries [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
