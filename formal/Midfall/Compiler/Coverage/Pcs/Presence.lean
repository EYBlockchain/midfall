import Midfall.Compiler.Coverage.Pcs.Ref

/-! Total slot lookup, including sigma zip order and both lookup helper tables. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}

open Allocation
variable {vk : Key} {n i j b : Nat} {cs : Array Nat}
  {m : VerifierMemoryLayout} {v : Halo2VerifyingKey}
  {q : QueryKey} {g : Nat → Allocation.Cell} {ys : List Nat}


theorem bound {α : Type} {xs : List α} (h : i < xs.length) : ∃ x, xs[i]? = some x :=
  ⟨_,List.getElem?_eq_getElem h⟩

theorem found {α : Type} [BEq α] [LawfulBEq α] {a : α} {xs : List α}
    (h : a ∈ xs) (g : Nat → Allocation.Cell) (b : Nat) :
    ∃ x, hashMapGet (assign g b xs) a = some x := by
  have hm : a ∈ (assign g b xs).map Prod.fst := by rw [domain]; exact h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  rw [hashMapGet]
  cases he : (assign g b xs).find? fun y => y.1 == p.1 with
  | none => exact (List.find?_eq_none.mp he p hp (by simp)).elim
  | some y => exact ⟨_,rfl⟩

theorem sigma_point {α β : Type} [BEq α] [LawfulBEq α] {a : α} {xs : List α} {bs : List β}
    (h : a ∈ xs) (hl : xs.length = bs.length) :
    ∃ y, hashMapGet (xs.zip bs) a = some y ∧ ((xs.zip bs).map Prod.snd)[xs.idxOf a]? = some y := by
  induction xs generalizing bs with
  | nil => simp at h
  | cons x xs ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      by_cases he : x = a
      · subst x
        exact ⟨b,by simp [hashMapGet],by simp⟩
      · have ht : a ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm he)
        obtain ⟨y,h₁,h₂⟩ := ih ht (by simpa using hl)
        refine ⟨y,?_,?_⟩
        · simpa [hashMapGet,List.find?_cons,he] using h₁
        · simpa [List.idxOf_cons,he,Ne.symm he] using h₂

theorem helpers (cs : List Nat) (p : Ptr) :
    (helperPoints cs p).map List.length = cs := by
  suffices ∀ a : Ptr × List (List EcPoint),
      (cs.foldl (fun st n =>
        (st.1.add (g1WordsCount * n),st.2 ++ [points st.1 n])) a).2.map List.length =
        a.2.map List.length ++ cs from this (p,[])
  intro a
  induction cs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp [points,takeIter]

theorem l_widths (cs : List Nat) (g : Nat → Allocation.Cell) (b : Nat) :
    (results g b cs).map (fun t => t.2.1.length) = cs := by
  induction cs generalizing b with
  | nil => rfl
  | cons x xs ih => simp [results,lookupAt,Allocation.span,ih]

theorem index_map {α β : Type} {xs : List α} {f : α → β} {x : β}
    (h : (xs.map f)[i]? = some x) : ∃ a, xs[i]? = some a ∧ f a = x := by
  rw [List.getElem?_map] at h
  exact Option.map_eq_some_iff.mp h

theorem indexed_at (h : (i,j) ∈ s.indexed) : s.chunks[i]? = some j := by
  unfold Streams.indexed at h
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp h
  rw [List.getElem_zip,List.getElem_range] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact List.getElem?_eq_getElem _

end Pcs


#assert_axioms Pcs.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.found [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.sigma_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.l_widths [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.index_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.indexed_at [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
