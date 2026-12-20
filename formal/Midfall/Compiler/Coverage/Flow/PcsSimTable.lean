import Midfall.Compiler.Coverage.Flow.PcsSimVars

/-! Exact permissions for the source-address table survive later, disjoint writes. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

variable {tab : Table}

def Fresh (tab : Table) (p : Nat) : Prop :=
  ∀ i v, (i,v) ∈ tab → i+32 ≤ p ∨ p+32 ≤ i

theorem filter_find {α : Type} {l : List α} {f g : α → Bool} {x : α}
    (h : l.find? f = some x) (hg : g x = true) :
    (l.filter g).find? f = some x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.find?_cons] at h
    by_cases ha : f a = true
    · rw [ha] at h
      cases h
      simp only [List.filter_cons,hg,ite_true,List.find?_cons,ha]
    · have ha' : f a = false := by simpa using ha
      rw [ha'] at h
      rw [List.filter_cons]
      split
      · rw [List.find?_cons,ha']
        exact ih h
      exact ih h

theorem Tracks.store (ht : Tracks amb tab h) (hf : Fresh tab p) :
    Tracks amb ((p,q)::tab) (Permissions.store h p (.number (tag q))) := by
  intro i v hi
  rw [Permissions.store,List.find?_cons]
  rcases List.mem_cons.mp hi with hi|hi
  · cases hi
    simp [Permissions.Cell.Covers,Permissions.Cell.size]
  · have hd := hf i v hi
    have he : ¬(Permissions.Cell.mk p (.word (tag q))).Covers i := by
      simp only [Permissions.Cell.Covers,Permissions.Cell.size]
      omega
    rw [decide_eq_false he]
    exact filter_find (ht _ _ hi) (decide_eq_true hd)

theorem store_table {tab' : Table} (ht : Tracks amb tab h)
    (hw : ∀ v₀, v.Agrees v₀ → tab' = [] ∨ ∃ q, v₀ = .number (tag q) ∧
      tab' = (p,q)::tab ∧ Fresh tab p) (hv : v.Agrees v₀) :
    Tracks amb tab' (Permissions.store h p v₀) := by
  rcases hw _ hv with rfl|⟨q,rfl,rfl,hf⟩
  · intro _ _ h; cases h
  · exact ht.store hf

#assert_axioms Tracks.store [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
