import Midfall.Compiler.Coverage.Pcs.First
import Midfall.Compiler.Coverage.Pcs.Sort

/-! Canonical ordered rows for the KZG first pass. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw
variable {qs : List Query} {q : Query} {c : EcPoint}

def site (q : Query) := (q.comm,q.rotation)
def Unique (qs : List Query) := (qs.map site).Nodup
def rot (qs : List Query) := qs.map Query.rotation
def keys (qs : List Query) := qs.map Query.comm
def onKey (qs : List Query) (c : EcPoint) := qs.filter fun q => q.comm == c
def row (qs : List Query) (c : EcPoint) : Row :=
  (c,(onKey qs c).map (fun q => pos (rot qs) q.rotation),(onKey qs c).map Query.eval)
def rows (qs : List Query) := (firsts (keys qs)).map (row qs)

theorem onKey_mem {p : Query} : p ∈ onKey qs c ↔ p ∈ qs ∧ p.comm = c := by simp [onKey]

theorem nd_map {α β : Type} {xs : List α} {f : α → β}
    (h : (xs.map f).Nodup) (p : α → Bool) :
    ((xs.filter p).map f).Nodup := (List.filter_sublist.map f).nodup h

theorem sub_inj {α β γ : Type} {xs : List α} {f : α → β}
    (g : α → γ) (h : (xs.map f).Nodup) (he : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → f a = f b) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h ⊢
    simp only [List.forall_mem_cons] at he
    refine ⟨?_,ih h.2 (fun a ha => (he.2 a ha).2)⟩
    rintro hm
    obtain ⟨y,hy,hy'⟩ := List.mem_map.mp hm
    exact h.1 (List.mem_map.mpr ⟨y,hy,(he.2 y hy).1 hy'⟩)

theorem row_nd (h : Unique qs) (c : EcPoint) : (row qs c).2.1.Nodup := by
  refine sub_inj (xs := onKey qs c) (fun p => pos (rot qs) p.rotation) (nd_map h _) ?_
  intro x hx y hy he
  obtain ⟨hx,ex⟩ := onKey_mem.mp hx
  obtain ⟨hy,ey⟩ := onKey_mem.mp hy
  exact Prod.ext (ex.trans ey.symm) (pos_inj (xs := rot qs) (a := x.rotation) (b := y.rotation)
    (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) he)

theorem fits (h : Unique qs) : Fits (rows qs) (firsts (rot qs)) := by
  constructor
  · intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    simp [row]
  · intro r hr
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact row_nd h c
  · intro r hr i hi
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact pos_lt (List.mem_map_of_mem (onKey_mem.mp hp).1)

theorem row_push (qs : List Query) (q : Query) (c : EcPoint) :
    row (qs ++ [q]) c =
    if q.comm == c then (c,(row qs c).2.1 ++ [pos (rot qs) q.rotation],(row qs c).2.2 ++ [q.eval])
    else row qs c := by
  have h : (onKey qs c).map (fun p => pos (rot qs ++ [q.rotation]) p.rotation) = (row qs c).2.1 :=
    List.map_congr_left fun _ hp => pos_keep (List.mem_map_of_mem (onKey_mem.mp hp).1) _
  have he : onKey (qs ++ [q]) c = onKey qs c ++ (if q.comm == c then [q] else []) := by
    simp [onKey,List.filter_cons]
  unfold row at h ⊢
  rw [he]
  have hr : rot (qs ++ [q]) = rot qs ++ [q.rotation] := by simp [rot]
  split <;> simp only [hr,List.map_append,List.map_cons,List.map_nil,h,pos_push,List.append_nil]

theorem missing (h : c ∉ keys qs) : row qs c = (c,[],[]) := by
  have h₀ : onKey qs c = [] := List.filter_eq_nil_iff.mpr
    (fun p hp he => h (List.mem_map.mpr ⟨p,hp,eq_of_beq he⟩))
  simp [row,h₀]

theorem fresh_index (h : site q ∉ qs.map site) : pos (rot qs) q.rotation ∉ (row qs q.comm).2.1 := by
  intro hi
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hi
  obtain ⟨hp,hec⟩ := onKey_mem.mp hp
  have hm : p.rotation ∈ rot qs := List.mem_map_of_mem hp
  have hl : pos (rot qs) q.rotation < (firsts (rot qs)).length := he ▸ pos_lt hm
  have hm' := (first_mem _ _).mp (List.idxOf_lt_length_iff.mp hl)
  exact h (List.mem_map.mpr ⟨p,hp,Prod.ext hec (pos_inj hm hm' he)⟩)

end Pcs


#assert_axioms Pcs.onKey_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.nd_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.sub_inj [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.row_nd [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.row_push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.missing [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.fresh_index [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
