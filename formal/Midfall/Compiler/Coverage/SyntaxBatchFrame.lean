import Midfall.Compiler.Coverage.SyntaxBatchBridge

/-! Analyze all six frame writes and the exact batch static call. -/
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


theorem fill (hf : Fits cell p q count) (hs : Saved cell h) (hd : 12 ≤ d)
    (hb : ∀ k, Saved cell k → Steps cell key fs (loaded p q count suc modVal last) k b post d) :
    Steps cell key fs (loaded p q count suc modVal last) h (stores ++ b) post (d+6) := by
  apply write hf hs (by omega) 0 (by decide) (Atom.num 32 (by decide)).free
  intro k hk
  apply write hf hk (by omega) 32 (by decide) (Atom.num 32 (by decide)).free
  intro k hk
  apply write hf hk (by omega) 64 (by decide) (Atom.num 32 (by decide)).free
  intro k hk
  apply write hf hk (by omega) 96 (by decide)
    (Atom.var (x := "gp") (v := .unknown) rfl (by decide)).free
  intro k hk
  apply write hf hk (by omega) 128 (by decide)
    (Free.two (n := 2) rfl (Atom.var (x := "r") (v := modVal) rfl (by decide)).free
      (Atom.num 2 (by decide)).free (by decide) (by decide))
  intro k hk
  exact write hf hk hd 160 (by decide)
    (Atom.var (x := "r") (v := modVal) rfl (by decide)).free hb

def tail (p q count i : Nat) (suc modVal last : Value) :=
  [("x_last",last),("mptr",Value.number (word (p+32*(i+1)))),("gp",.unknown),
    ("gp_mptr",.number (word (q+32*i-32))),("count_bytes",.number (word (32*(count+2))))] ++
    params p q count suc modVal .unknown .unknown

def back (p q count i : Nat) (suc modVal last : Value) :=
  [("second_mptr",Value.number (word (p+32))),("first_mptr",.number (word p)),
    ("all_inv",.unknown)] ++ tail p q count i suc modVal last

def request (gasN : Nat) : E :=
  .builtin .staticcall [num gasN,num 5,.var "gp_mptr",num 192,.var "gp_mptr",num 32]

theorem call (hf : Fits cell p q count) :
    Exec key boundary fs (loaded p q count suc modVal last) h
      (.assign ["ret"] (request gasN))
      (Exact (Permissions.set (loaded p q count suc modVal last) "ret" .unknown)
        (forget h (q+32*count) 32)) 24 := by
  obtain ⟨hl,hu,_⟩ := hf.scratch (i := count) le_rfl
  have hr : Range boundary (q+32*count) 192 := .inr (.inr ⟨hl,hu⟩)
  have hc : Range boundary (q+32*count) 32 := .inr (.inr ⟨hl,by omega⟩)
  apply Exec.assign (Eval.staticcall (Atom.num gasN (n := 2) (by decide)) (.num _ (by decide))
    (.var (v := .number (word (q+32*count))) rfl (by decide)) (.num _ (by decide))
    (.var (v := .number (word (q+32*count))) rfl (by decide)) (.num _ (by decide))
    (by decide) (word_range hr (by omega) (by decide))
    (word_range hc (by omega) (by decide)) (by decide))
  rintro _ _ ⟨rfl,rfl⟩
  rw [word_nat (show q+32*count < 2^256 by omega)]
  exact ⟨rfl,rfl⟩

#assert_axioms fill [propext, Classical.choice, Quot.sound] native []
#assert_axioms call [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
