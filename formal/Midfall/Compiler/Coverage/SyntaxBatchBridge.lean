import Midfall.Compiler.Coverage.SyntaxBatchLoop

/-! Bridge from the forward products into the six-word modular exponentiation frame. -/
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


def loaded (p q count : Nat) (suc modVal last : Value) :=
  ("x_last",last)::walk p q count count suc modVal .unknown

theorem bridge (hf : Fits cell p q count) (hs : Saved cell h) (hd : 40 ≤ d)
    (hb : ∀ last, Steps cell key fs (loaded p q count suc modVal last) h b post d) :
    Steps cell key fs (walk p q count count suc modVal gp) h
      (bridgeBody ++ b) post (d+4) := by
  obtain ⟨hl,hu,_⟩ := hf.input (i := count+1) le_rfl
  let addr := p+32*(count+1)
  apply thenExec (Exec.introOne (Atom.wordLoad (n := 2)
    (.var (v := .number (word addr)) rfl (by decide)) hl hu (by decide) (by omega)))
  apply Act.thenExact (Act.reject hs (Free.one (n := 8) rfl
    (Free.two (n := 2) rfl (Atom.var (v := read key h addr) rfl (by decide)).free
      (Atom.var (v := modVal) rfl (by decide)).free (by decide) (by decide))
      (by decide) (by omega)) (by omega))
  apply thenExec (Exec.setOne (Free.modular (.inl rfl) (n := 2)
    (Atom.var (v := gp) rfl (by decide)).free (Atom.var (v := read key h addr) rfl (by decide)).free
    (Atom.var (v := modVal) rfl (by decide)).free (by decide) (by omega)))
  apply Act.thenExact ((Act.reject hs (Free.one (n := 2) (d := 28) rfl
    (Atom.var (v := .unknown) rfl (by decide)).free (by decide) (by decide)) (by decide)).weaken
      (fun _ _ h' => h') (by omega))
  exact hb _

theorem write (hf : Fits cell p q count) (hs : Saved cell h) (hd : 12 ≤ d)
    (i : Nat) (hi : i ≤ 160) (he : Free key boundary fs (loaded p q count suc modVal last) h e 8)
    (hb : ∀ k, Saved cell k → Steps cell key fs (loaded p q count suc modVal last) k b post d) :
    Steps cell key fs (loaded p q count suc modVal last) h
      (.exprStmt (.builtin .mstore [.builtin .add [.var "gp_mptr",num i],e]) :: b) post
      (d+1) := by
  obtain ⟨hl,hu,ha⟩ := hf.scratch (i := count) le_rfl
  obtain ⟨v,hv⟩ := he
  cases d with
  | zero => omega
  | succ d =>
    apply thenExec (Exec.store
      (Atom.plus (n := 2) (.var (v := .number (word (q+32*count))) rfl (by decide))
        (.num i (by decide)) (by decide) (by decide)) hv
      (by omega) (by omega) (by decide) (by omega))
    exact hb _ (hs.store (ha.sub (by omega) (by omega)) _)

#assert_axioms bridge [propext, Classical.choice, Quot.sound] native []
#assert_axioms write [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
