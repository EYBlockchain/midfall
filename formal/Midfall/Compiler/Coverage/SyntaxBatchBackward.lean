import Midfall.Compiler.Coverage.SyntaxBatchBack
import Midfall.Compiler.Coverage.SyntaxBatchBegin

/-! The reverse loop returns the pointers to the first two input words. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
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

open Weights.Batch (beginBody forward forwardTest forwardBody bridgeBody stores
  invertBody backward backwardTest backwardBody endBody)
open Early
variable {cell : Cell} {count gasN : Nat} {suc gp last modVal : Value} {single : Body}


def Recovered (cell : Cell) (p q count : Nat) (suc modVal last : Value)
    (ys : Vars) (k : Heap) : Prop :=
  ys = back p q count 0 suc modVal last ∧ Saved cell k

theorem reverse_loop (hf : Fits cell p q count) (hs : Saved cell h)
    (hi : i ≤ count) (hd : i+60 ≤ d) :
    Iter key boundary fs (back p q count i suc modVal last) h backwardTest [] backwardBody
      (Recovered cell p q count suc modVal last) (d+1) := by
  have hh := hf.high
  induction i generalizing d h with
  | zero =>
    exact Iter.done (in_order (n := 2)
      (.var (v := .number (word (p+32))) rfl (by decide))
      (.var (v := .number (word (p+32))) rfl (by decide))
      (by decide) le_rfl (by omega) (by omega)) ⟨rfl,hs⟩
  | succ i ih =>
    cases d with
    | zero => omega
    | succ d =>
      have ht : Atom key boundary fs (back p q count (i+1) suc modVal last) h
          backwardTest (.number 1) (d+1) := by
        have hl : p+32 < p+32*(i+2) := by omega
        have he := Atom.lt (n := 2) (key := key) (lim := boundary) (fs := fs)
          (xs := back p q count (i+1) suc modVal last) (h := h)
          (Atom.var (x := "second_mptr") (v := .number (word (p+32))) rfl (by decide))
          (Atom.var (x := "mptr") (v := .number (word (p+32*(i+2)))) rfl (by decide))
          (by decide) (by omega) (by omega) (d := d+1) (by omega)
        rw [ite_eq_left hl] at he
        exact he
      apply Iter.step ht (by decide) ((unwind hf hi).cost (by omega))
        (localPost := Exact (back p q count i suc modVal last) (forget h (p+32*(i+2)) 32))
      · rintro _ _ ⟨rfl,rfl⟩
        apply Exec.cost (d := 2) _ (by omega)
        apply Exec.block (Runs.nil (post := Exact _ _) ⟨rfl,rfl⟩)
        rintro _ _ ⟨rfl,rfl⟩
        rw [restore,Nat.sub_self,List.drop_zero]
        exact ⟨rfl,rfl⟩
      · rintro _ _ ⟨rfl,rfl⟩
        exact ih (hs.forget (hf.input (i := i+2) (by omega)).2.2) (by omega) (by omega)

theorem backward_run (hf : Fits cell p q count) (hs : Saved cell h) :
    Exec key boundary fs (back p q count count suc modVal last) h backward
      (Recovered cell p q count suc modVal last) (count+62) := by
  apply Exec.loop (localPost := Recovered cell p q count suc modVal last)
    ((Runs.nil (post := Exact _ _) ⟨rfl,rfl⟩).cost (by omega))
  · rintro _ _ ⟨rfl,rfl⟩
    exact reverse_loop hf hs le_rfl le_rfl
  · rintro _ _ ⟨rfl,hh⟩
    exact ⟨rfl,hh⟩

#assert_axioms reverse_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms backward_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
