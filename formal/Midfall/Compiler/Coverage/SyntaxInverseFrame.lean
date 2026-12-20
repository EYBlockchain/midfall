import Midfall.Compiler.Coverage.SyntaxRangeFrame

/-! Exact bounds for the six modular-exponentiation frame writes. -/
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


def initial (v : Value) : Vars := [("x",v),("inv",.number 0)]

def ready (p : Nat) (v : Value) := ("p",.number (word p)) :: initial v

def writes (a : Nat) : Body :=
  modexpFrameStores "p" (.var "x") (num a) templateConstantsDefault

theorem atOffset (i : Nat) :
    Atom key boundary fs (ready p v) h (.builtin .add [.var "p",num i])
      (.number (word (p+i))) 8 :=
  Atom.plus (n := 2) (.var (v := .number (word p)) rfl (by decide)) (.num _ (by decide))
    (by decide) (by decide)

theorem write (hf : Frame P p 192) (hh : P h) (i : Nat) (hi : i ≤ 160)
    (he : Free key boundary fs (ready p v) h e 8)
    (hb : ∀ k, P k → Runs key boundary fs (ready p v) k b post (d+1))
    (hd : 11 ≤ d) :
    Runs key boundary fs (ready p v) h
      (.exprStmt (.builtin .mstore [.builtin .add [.var "p",num i],e]) :: b) post (d+2) :=
  Exec.thenStore (atOffset i) he (by have := hf.low; omega)
    (by have := hf.high; omega) (by decide) hd
    (fun u => hb _ (hf.store (by omega) (by omega) hh u))

theorem frame (hf : Frame P p 192) (hh : P h) (q : Nat) :
    Runs key boundary fs (ready p v) h (writes q)
      (fun ys k => ys = ready p v ∧ P k) 32 := by
  refine write (d := 30) hf hh 0 (by decide) (Atom.num 32 (by decide)).free
    (fun k hk => ?_) (by decide)
  refine write (d := 29) hf hk 32 (by decide) (Atom.num 32 (by decide)).free
    (fun k hk => ?_) (by decide)
  refine write (d := 28) hf hk 64 (by decide) (Atom.num 32 (by decide)).free
    (fun k hk => ?_) (by decide)
  refine write (d := 27) hf hk 96 (by decide)
    (Atom.var (x := "x") (v := v) rfl (by decide)).free (fun k hk => ?_) (by decide)
  refine write (d := 26) hf hk 128 (by decide)
    (Free.two (n := 2) rfl (Atom.num q (by decide)).free (Atom.num 2 (by decide)).free
      (by decide) (by decide)) (fun k hk => ?_) (by decide)
  refine write (d := 25) hf hk 160 (by decide) (Atom.num q (by decide)).free
    (fun k hk => ?_) (by decide)
  exact (Runs.nil ⟨rfl,hk⟩).cost (by decide)

#assert_axioms atOffset [propext, Classical.choice, Quot.sound] native []
#assert_axioms write [propext, Classical.choice, Quot.sound] native []
#assert_axioms frame [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Inverse
