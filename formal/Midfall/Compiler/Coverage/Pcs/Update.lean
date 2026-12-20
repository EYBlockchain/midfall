import Midfall.Compiler.Coverage.Pcs.Rows

/-! Appending a query changes exactly one commitment row. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw
variable {qs : List Query} {q : Query} {c : EcPoint}

theorem set_of_one {α β : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (f g : α → β) (hx : x ∈ xs) (h : ∀ a ∈ xs, x ≠ a → g a = f a) :
    (firsts xs).map g = ((firsts xs).map f).set (pos xs x) (g x) := by
  have hi := pos_lt hx
  have he : (firsts xs)[pos xs x] = x := List.getElem_idxOf hi
  refine List.ext_getElem (by simp) ?_
  intro j hj hj'
  have hj₀ : j < (firsts xs).length := by simpa using hj
  rw [List.getElem_map,List.getElem_set]
  split
  next e =>
    subst j
    rw [he]
  next e =>
    rw [List.getElem_map]
    refine h _ ((first_mem _ _).mp (List.getElem_mem hj₀)) ?_
    intro hx'
    exact e ((List.Nodup.getElem_inj_iff (first_nd xs)).mp (he.trans hx'))

theorem row_unchanged (hn : q.comm ≠ c) : row (qs ++ [q]) c = row qs c := by
  rw [row_push,ite_eq_right (mt eq_of_beq hn)]

def extended (qs : List Query) (q : Query) : Row :=
  (q.comm,(row qs q.comm).2.1 ++ [pos (rot qs) q.rotation],(row qs q.comm).2.2 ++ [q.eval])

theorem rows_old (h : q.comm ∈ keys qs) :
    rows (qs ++ [q]) = (rows qs).set (pos (keys qs) q.comm) (extended qs q) := by
  have hk : keys (qs ++ [q]) = keys qs ++ [q.comm] := by simp [keys]
  unfold rows
  rw [hk,old h,set_of_one (row qs) (row (qs ++ [q])) h (fun _ _ => row_unchanged)]
  rw [row_push qs q q.comm,ite_eq_left (BEq.rfl)]
  rfl

theorem rows_new (h : q.comm ∉ keys qs) :
    rows (qs ++ [q]) = rows qs ++ [(q.comm,[pos (rot qs) q.rotation],[q.eval])] := by
  have hk : keys (qs ++ [q]) = keys qs ++ [q.comm] := by simp [keys]
  have he : (firsts (keys qs)).map (row (qs ++ [q])) = rows qs :=
    List.map_congr_left fun c hc => row_unchanged (by
      intro hx; exact h (hx.symm ▸ (first_mem _ _).mp hc))
  unfold rows at *
  rw [hk,new h,List.map_append,he,List.map_singleton,row_push,missing h,ite_eq_left BEq.rfl]
  rfl

theorem seek (qs : List Query) (c : EcPoint) :
    ((rows qs).findIdx? (fun (x,_,_) => ecPointBeq x c)) =
    ((firsts (keys qs)).findIdx? (fun x => x == c)) := by
  rw [rows,List.findIdx?_map]
  rfl

theorem current (h : c ∈ keys qs) :
    (rows qs)[pos (keys qs) c]? = some (row qs c) := by
  rw [rows,List.getElem?_map,List.getElem?_eq_getElem (pos_lt h)]
  have he : (firsts (keys qs))[pos (keys qs) c]'(pos_lt h) = c := List.getElem_idxOf (pos_lt h)
  rw [he]; rfl

theorem located (qs : List Query) (q : Query) :
    (match (firsts (rot qs)).findIdx? fun p => p == q.rotation with
     | some i => (firsts (rot qs),i)
     | none => (firsts (rot qs) ++ [q.rotation],(firsts (rot qs)).length)) =
     (firsts (rot (qs ++ [q])),pos (rot qs) q.rotation) := by
  have hr : rot (qs ++ [q]) = rot qs ++ [q.rotation] := by simp [rot]
  rw [hr]
  by_cases h : q.rotation ∈ rot qs
  · rw [old h,pos_find h]
  · rw [new h,(pos_absent h).1,(pos_absent h).2]

end Pcs


#assert_axioms Pcs.set_of_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.row_unchanged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.rows_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.rows_new [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.seek [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.current [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.located [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
