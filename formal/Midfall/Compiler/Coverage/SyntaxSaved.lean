import Midfall.Compiler.Coverage.SyntaxWordLoop

/-! Preserve the exact copied key, including unaligned bytecode words, across disjoint writes. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

variable {cell : Cell}

def payload (p n : Nat) : Cell := ⟨p,.copied 1 n⟩

def Away (cell : Cell) (p n : Nat) := cell.pos + cell.size ≤ p ∨ p+n ≤ cell.pos

structure Saved (cell : Cell) (h : Heap) : Prop where
  mem : cell ∈ h
  apart : ∀ t ∈ h, t = cell ∨ Away cell t.pos t.size

theorem Saved.copy (h : Heap) (p n : Nat) :
    Saved (payload p n) (copyKey h p 1 n) := by
  refine ⟨List.mem_cons_self,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl | hf
  · exact .inl rfl
  · exact .inr (of_decide_eq_true (List.mem_filter.mp hf).2).symm

theorem Saved.forget (hs : Saved cell h) (ha : Away cell p n) :
    Saved cell (Permissions.forget h p n) :=
  ⟨List.mem_filter.mpr ⟨hs.mem,decide_eq_true ha⟩,
    fun t ht => hs.apart t (List.mem_filter.mp ht).1⟩

theorem Saved.store (hs : Saved cell h) (ha : Away cell p 32) (v : Value) :
    Saved cell (Permissions.store h p v) := by
  have hf := hs.forget ha
  cases v with
  | unknown | key => exact hf
  | number v =>
    refine ⟨List.mem_cons_of_mem _ hf.mem,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inr ha
    · exact hf.apart _ ht

theorem Saved.meet (hh : Saved cell h) (hk : Saved cell k) :
    Saved cell (Permissions.meet h k) :=
  ⟨List.mem_filter.mpr ⟨hh.mem,decide_eq_true hk.mem⟩,
    fun t ht => hh.apart t (List.mem_filter.mp ht).1⟩

theorem Saved.read (hs : Saved cell h) (hc : cell.Covers p) :
    Permissions.read key h p = .number (cell.value key p) := by
  have hx : (h.find? (fun c => decide (c.Covers p))).isSome = true := by
    exact List.find?_isSome.mpr ⟨cell,hs.mem,decide_eq_true hc⟩
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hx
  have htc : t.Covers p := by
    have ht' := List.find?_some ht
    exact of_decide_eq_true ht'
  have he : t = cell := by
    rcases hs.apart t (List.mem_of_find?_eq_some ht) with he | ha
    · exact he
    · unfold Away at ha
      unfold Cell.Covers at hc htc
      omega
  rw [Permissions.read,ht,he]

#assert_axioms Saved.copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms Saved.forget [propext, Classical.choice, Quot.sound] native []
#assert_axioms Saved.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Saved.meet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Saved.read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
