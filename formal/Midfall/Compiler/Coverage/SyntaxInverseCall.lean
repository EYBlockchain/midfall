import Midfall.Compiler.Coverage.SyntaxInverseFrame

/-! The modular-exponentiation call yields an unknown word and preserves the protected region. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Inverse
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

open Midfall.Lowering.GenAst (modexpFrameStores)
open Midfall.Generator (templateConstantsDefault)
open Midfall.LoweringV3.ScalarInvSummary (scalarBodyLit)
variable {P : Heap → Prop} {gasN selN selP : Nat} {parent : Funs}


def ask (gasN : Nat) : E :=
  .builtin .staticcall [num gasN,num 5,.var "p",num 192,.var "p",num 32]

def abort (err : Nat) : Body := [.exprStmt (.call "fail" [num err])]

def finish (gasN selP : Nat) : Body :=
  [.cond (.builtin .iszero [ask gasN]) (abort selP),
   .cond (.builtin .iszero [.builtin .eq [.builtin .returndatasize [],num 32]]) (abort selP),
   .assign ["inv"] (.builtin .mload [.var "p"])]

def reply (p : Nat) (v : Value) : Vars :=
  [("p",.number (word p)),("x",v),("inv",.unknown)]

theorem call (hf : Frame P p 192) :
    Eval key boundary fs (ready p v) h (ask gasN)
      (fun vs k => Single vs k ∧ k = forget h p 32) 16 := by
  have hp := hf.low
  have hu := hf.high
  have h₁ := word_range (p := p) (q := 192) (lim := boundary) (.inr (.inr ⟨hp,hu⟩))
    (by omega) (by decide)
  have h₂ := word_range (p := p) (q := 32) (lim := boundary) (.inr (.inr ⟨hp,by omega⟩))
    (by omega) (by decide)
  refine Eval.weaken
    (Eval.staticcall (Atom.num gasN (n := 2) (by decide)) (.num 5 (by decide))
      (.var (v := .number (word p)) rfl (by decide)) (.num 192 (by decide))
      (.var (v := .number (word p)) rfl (by decide)) (.num 32 (by decide)) (by decide)
      h₁ h₂ (d := 16) (by decide)) ?_ le_rfl
  rintro _ _ ⟨rfl,rfl⟩
  rw [word_nat (show p < 2^256 by omega)]
  exact ⟨⟨_,rfl⟩,rfl⟩

theorem finish_run (hf : Frame P p 192) (hh : P h) (ff : Fails key fs) :
    Runs key boundary fs (ready p v) h (finish gasN selP)
      (fun ys k => ys = reply p v ∧ P k) 48 := by
  have hc : Eval key boundary fs (ready p v) h (.builtin .iszero [ask gasN])
      (fun vs k => Single vs k ∧ k = forget h p 32) 46 :=
    (Eval.oneWith rfl (call hf) (by decide)).cost (by decide)
  apply Exec.cons (Exec.rejectWith hc (fun _ _ => ff.block _ (by decide)))
  rintro _ _ ⟨rfl,rfl⟩
  apply Exec.thenExact (ff.cond _ ((size_check 32).cost (by decide)) (by decide))
  have ha : Atom key boundary fs (ready p v) (forget h p 32)
      (.builtin .mload [.var "p"]) .unknown 44 := by
    have hh := Atom.load (key := key) (fs := fs) (xs := ready p v) (h := forget h p 32)
      (Atom.var (x := "p") (v := .number (word p)) (n := 2) rfl (by decide))
      (by decide) (.inr (word_address hf.low (by have := hf.high; omega))) (d := 44) (by decide)
    rwa [word_nat (show p < 2^256 by have := hf.high; omega),read_after_call] at hh
  apply Exec.thenExact (Exec.setOne ha)
  exact (Runs.nil ⟨rfl,hf.forget (by omega) (by omega) hh⟩).cost (by decide)

#assert_axioms call [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Inverse
