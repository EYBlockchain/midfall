import Midfall.Compiler.Coverage.SyntaxTraceCalls

/-! Every uncompressed point coordinate check is a pure expression. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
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

open Midfall.Assumptions (r)
open Midfall.LoweringV3.TranscriptRows
open Vm.Execution (Code)
variable {σ τ ρ : Parser.Vars} {atom atom' : Parser.Atom} {value : Parser.Val}
  {tm fuel : Nat} {cell : Cell} {env : Funs} {code : Code}
  {res : Parser.Result} {events : List Parser.Effect} {es : List E}

variable {buf src dst : U256} {parent : Funs}


variable {y : String}

def pointVars (buf src ret : U256) : Vars :=
  [("buf_len",.number buf),("cptr",.number src),("ret",.number ret)]

def highs : Vars :=
  [("y_hi",.unknown),("x_hi",.unknown),("y_lo",.unknown),
    ("y_hi_word",.unknown),("x_lo",.unknown),("x_hi_word",.unknown)]

theorem calldata (ha : Atom key boundary fs xs h a v 8) (hd : 10 ≤ d) :
    Atom key boundary fs xs h (.builtin .calldataload [a]) .unknown d :=
  ha.unary (by decide) rfl hd

theorem coordinate (hh : get xs "cptr" = some (.number src)) (i : Nat) (hd : 10 ≤ d) :
    Atom key boundary fs xs h (.builtin .calldataload [.builtin .add [.var "cptr",num i]])
      .unknown d :=
  calldata (Atom.binary (n := 2) (v := .number (src+word i)) (.var hh (by decide))
    (.num i (by decide)) (by decide) rfl (by decide)) hd

theorem high_zero (hh : get xs x = some .unknown) (hd : 8 ≤ d) :
    Free key boundary fs xs h (.builtin .shr [num 128,.var x]) d :=
  Free.two (n := 2) rfl (Atom.num 128 (by decide)).free
    (Atom.var hh (by decide)).free (by decide) (by omega)

theorem high_bits (hh : get xs x = some .unknown) (hd : 8 ≤ d) :
    Atom key boundary fs xs h
      (.builtin .and [.var x,num 0xffffffffffffffffffffffffffffffff]) .unknown d :=
  Atom.binary (n := 2) (.var hh (by decide)) (.num _ (by decide)) (by decide) rfl (by omega)

theorem canonical (hh : get xs x = some .unknown) (hl : get xs y = some .unknown) (hd : 22 ≤ d) :
    Free key boundary fs xs h (.builtin .iszero [.builtin .or [
      .builtin .lt [.var x,num Parser.hi],
      .builtin .and [.builtin .eq [.var x,num Parser.hi],
        .builtin .iszero [.builtin .gt [.var y,num Parser.lo]]]]]) d :=
  Free.one (n := 20) rfl (Free.two (n := 16) rfl
    (Free.two (n := 2) rfl (Atom.var hh (by decide)).free
      (Atom.num _ (by decide)).free (by decide) (by decide))
    (Free.two (n := 12) rfl
      (Free.two (n := 2) rfl (Atom.var hh (by decide)).free
        (Atom.num _ (by decide)).free (by decide) (by decide))
      (Free.one (n := 8) rfl (Free.two (n := 2) rfl (Atom.var hl (by decide)).free
        (Atom.num _ (by decide)).free (by decide) (by decide)) (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by omega)

#assert_axioms calldata [propext, Classical.choice, Quot.sound] native []
#assert_axioms coordinate [propext, Classical.choice, Quot.sound] native []
#assert_axioms high_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms high_bits [propext, Classical.choice, Quot.sound] native []
#assert_axioms canonical [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
