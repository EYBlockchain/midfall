import Midfall.Compiler.Coverage.Pcs.Unique

/-! Compute the physical width solely from native logical slots and their signed rotations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}


theorem project {α β γ δ : Type} [BEq β] [LawfulBEq β] [BEq γ] [LawfulBEq γ]
    {xs : List α} (u : β → δ) (v : γ → δ) {f : α → β} {g : α → γ}
    (same : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y ↔ g x = g y)
    (align : ∀ x ∈ xs, u (f x) = v (g x)) :
    (firsts (xs.map f)).map u = (firsts (xs.map g)).map v := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs q ih =>
    have hq : q ∈ xs ++ [q] := List.mem_append_right _ List.mem_cons_self
    have hs (x : α) (hx : x ∈ xs) := List.mem_append_left [q] hx
    have hm : f q ∈ xs.map f ↔ g q ∈ xs.map g := by
      simp only [List.mem_map]
      exact exists_congr fun x => and_congr_right fun hx => same x (hs x hx) q hq
    have hp := ih (fun x hx y hy => same x (hs x hx) y (hs y hy)) (fun x hx => align x (hs x hx))
    simp only [List.map_append,List.map_singleton,first_push]
    by_cases hf : f q ∈ xs.map f
    · rw [ite_eq_left hf,ite_eq_left (hm.mp hf),hp]
    · rw [ite_eq_right hf,ite_eq_right (mt hm.mpr hf),List.map_append,List.map_append,
        List.map_singleton,List.map_singleton,hp,align q hq]

def order (s : Streams) := (ZData.permuted s).map (ref s)

def indices (xs : List Ref) (k : Slot) :=
  (xs.filter fun q => q.1 == k).map fun q => pos (xs.map Prod.snd) q.2

def mask (xs : List Ref) (k : Slot) := btreeSetFromList natCmp (indices xs k)

def masks (xs : List Ref) := (firsts (xs.map Prod.fst)).map (mask xs)

def needed (s : Streams) := ((masks (order s)).foldl btreeMapEntryOrInsert []).length

theorem tags_equal (h : Available s d) {x y : PcsQuerySource}
    (hx : x ∈ ZData.permuted s) (hy : y ∈ ZData.permuted s) :
    (go s d x).comm = (go s d y).comm ↔ (ref s x).1 = (ref s y).1 := by
  have ha := (h.links x ((ZData.perm s).mem_iff.mp hx)).ptr
  have hb := (h.links y ((ZData.perm s).mem_iff.mp hy)).ptr
  constructor
  · intro he
    exact injective h.separated (ha.trans (congrArg some he)) hb
  · intro he
    rw [he] at ha
    exact Option.some.inj (ha.symm.trans hb)

theorem aligned_key (h : Available s d) {x : PcsQuerySource} (hx : x ∈ ZData.permuted s) :
    key (row ((ZData.permuted s).map (go s d)) (go s d x).comm) = mask (order s) (ref s x).1 := by
  have hr : rot ((ZData.permuted s).map (go s d)) = (order s).map Prod.snd := by
    simp only [order,rot,List.map_map]
    exact List.map_congr_left fun _ hm => (h.links _ ((ZData.perm s).mem_iff.mp hm)).rot
  have hc : ((ZData.permuted s).filter fun a => (go s d a).comm == (go s d x).comm) =
      ((ZData.permuted s).filter fun a => (ref s a).1 == (ref s x).1) :=
    List.filter_congr fun a ha => Bool.eq_iff_iff.mpr (by simp [tags_equal h ha hx])
  unfold key row mask indices onKey
  rw [hr]
  unfold order
  simp only [List.filter_map,List.map_map,Function.comp_def,hc]
  apply congrArg (btreeSetFromList natCmp)
  apply List.map_congr_left
  intro y hy
  rw [(h.links _ ((ZData.perm s).mem_iff.mp (List.mem_filter.mp hy).1)).rot]

theorem projection (h : Available s d) :
    width ((ZData.permuted s).map (go s d)) = needed s := by
  have he : (rows ((ZData.permuted s).map (go s d))).map key = masks (order s) := by
    rw [rows,keys,List.map_map,List.map_map,masks]
    unfold order
    rw [List.map_map]
    exact project _ _ (fun _ hx _ hy => tags_equal h hx hy) (fun _ => aligned_key h)
  rw [width,needed,← he]
  exact congrArg List.length (Midfall.LoweringV3.foldl_btreeMap_map _ [])

end Pcs


#assert_axioms Pcs.project [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.tags_equal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.aligned_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.projection [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
