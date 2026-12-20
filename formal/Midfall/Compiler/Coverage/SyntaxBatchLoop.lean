import Midfall.Compiler.Coverage.SyntaxBatchForward

/-! The entire forward pass has a depth bounded by the number of input words. -/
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


theorem traverse (hf : Fits cell p q count) (hs : Saved cell h)
    (hi : i+j=count) (hd : j+98 ≤ d) :
    Loop cell key fs (walk p q count i suc modVal gp) h forwardTest [] forwardBody
      (At cell p q count count suc modVal) (d+1) := by
  induction j generalizing i d gp h with
  | zero =>
    rw [show i = count by omega]
    apply Loop.done _ ⟨⟨gp,rfl⟩,hs⟩
    have hc := compare (i := count) (gp := gp) (suc := suc) (modVal := modVal)
      (fs := fs) (key := key) (h := h) hf le_rfl
    rw [ite_eq_right (lt_irrefl _)] at hc
    exact hc.cost (by omega)
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      have hlt : i < count := by omega
      have hc := compare (gp := gp) (suc := suc) (modVal := modVal)
        (fs := fs) (key := key) (h := h) hf hlt.le
      rw [ite_eq_left hlt] at hc
      apply Loop.step (hc.cost (by omega)) (by omega)
        ((step hf hlt hs).weaken (fun _ _ h' => h') (by omega))
      rintro _ _ ⟨⟨_,rfl⟩,hs⟩
      exact ih hs (by omega) (by omega)

theorem forward_run (hf : Fits cell p q count) (hs : Saved cell h) :
    Act cell key fs (walk p q count 0 suc modVal gp) h forward
      (At cell p q count count suc modVal) (count+100) := by
  apply Act.loop (by omega) (traverse (i := 0) (j := count) hf hs (by omega) le_rfl)
  rintro _ _ ⟨⟨gp',rfl⟩,hk⟩
  exact ⟨⟨gp',rfl⟩,hk⟩

#assert_axioms traverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms forward_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
