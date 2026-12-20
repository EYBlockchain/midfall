import Midfall.Compiler.Coverage.SyntaxBatchBody

/-! Recover both batch outputs after any valid normal or early return. -/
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


structure Book (fs : Funs) : Prop where
  target : ∃ single gasN parent, Resolves fs "batch_invert" (Weights.Batch.decl single gasN) parent

theorem Book.push (hb : Book fs) : Book ([]::fs) := by
  obtain ⟨single,gasN,parent,hr⟩ := hb.target
  exact ⟨single,gasN,parent,hr.push⟩

theorem Book.checked (hc : Decider.Routine.batchCheck single gasN b = true) :
    Book [YulSemantics.hoist evm b] :=
  ⟨_,_,_,Resolves.checked hc⟩

def Output (cell : Cell) (vs : Values) (k : Heap) : Prop :=
  (∃ ret bad, vs = [ret,bad]) ∧ Saved cell k

theorem invoke (hf : Fits cell p q count) (hs : Saved cell h) (hb : Book fs)
    (hd : count + 201 ≤ d) :
    Finishes (applyFun (engine key boundary d) fs "batch_invert"
      [suc,.number (word p),.number (word (p+32*(count+2))),.number (word q),modVal] h)
      (Output cell) := by
  obtain ⟨single,gasN,parent,hr⟩ := hb.target
  have he : Act cell key parent (params p q count suc modVal (.number 0) (.number 0))
      h (.block (Weights.Batch.body single (num gasN))) (fun _ k => Saved cell k) (count+201) :=
    Act.block (body hf hs) (fun _ _ h' => h')
  have hf' := (he d hd).recover ["ret","precompile_failed"]
  rw [applyFun,hr]
  apply Finishes.weaken hf'
  rintro vs k ⟨hl,hh⟩
  have hn : vs.length = 2 := hl
  obtain ⟨ret,bad,hvs⟩ := List.length_eq_two.mp hn
  exact ⟨⟨ret,bad,hvs⟩,hh⟩

#assert_axioms Book.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms invoke [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
