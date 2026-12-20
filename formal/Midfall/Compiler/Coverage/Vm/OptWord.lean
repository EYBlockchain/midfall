import Midfall.Compiler.Coverage.Vm.OptEval
import Midfall.Compiler.Coverage.Vm.NatWord

/-! Arithmetic on machine words and comparisons for the bounded optimized loops. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned.Script

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR)
open YulSemantics.EVM (U256 Op evm)
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus
  unary binary ternary read arguments plus times effect update popScope restore)
open Direct (num word Build Layout Tree Write)
open Direct.Structured (Bindings Output)
open Formal (form scalar)
open Optimized (Stack run step one evaluate testWord localValue bindOne assignOne discard invoke
  initial outputs find scopeFind)
open Interpret (Represents)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {c : Optimized.Context} {sc inner : Stack} {s t u v : Machine}
  {d k n p : Nat} {a b e : Expr} {x y z w : Value} {f : Op} {q : U256}
  {i : String} {vs : Locals} {xs ys ws : Cells}
  {j : Stmt} {body pre post tail : Block} {code : Code} {r' : Vm.Term}
  {α β γ : Coeff} {B : Bindings} {O : Output} {db : Build} {L : Layout}

open Interpret (nat_word add sub ult)
open YulSemantics.EVM (b2w)
variable {ix iy : Nat}

namespace Eval

theorem cast (h : Eval c sc s e x d) (he : x = y) : Eval c sc s e y d := he ▸ h

theorem imm (ix : Nat) (hd : 1 ≤ d) : Eval c sc s (num ix) (.lit (word ix)) d :=
  (literal _).mono hd

theorem var (h : localValue s.vars i = some x) (hd : 1 ≤ d) :
    Eval c sc s (.var i) x d := (at_local h).mono hd

theorem loadNat (h : Eval c sc s e (.lit (word ix)) d) (hi : ix < 2^256)
    (hr : read c.fields c.fixed s.writes ix = some x) :
    Eval c sc s (.builtin .mload [e]) x (d+1) :=
  load h (by rw [nat_word hi]; exact hr)

theorem arith (f : Vm.Execution.Arithmetic) {p q r : U256}
    (ha : Eval c sc s a (.lit p) d) (hb : Eval c sc s b (.lit q) d)
    (he : f.word p q = r) :
    Eval c sc s (.builtin f.encode [a,b]) (.lit r) (d+1) :=
  (concrete f ha hb).cast (congrArg Value.lit he)

theorem addNat (ha : Eval c sc s a (.lit (word ix)) d) (hb : Eval c sc s b (.lit (word iy)) d) :
    Eval c sc s (.builtin .add [a,b]) (.lit (word (ix+iy))) (d+1) :=
  arith .add ha hb (add _ _)

theorem subtract (ha : Eval c sc s a (.lit (word (ix+iy))) d) (hb : Eval c sc s b (.lit (word iy)) d) :
    Eval c sc s (.builtin .sub [a,b]) (.lit (word ix)) (d+1) :=
  arith .sub ha hb (sub _ _)

theorem less (ha : Eval c sc s a (.lit (word ix)) d) (hb : Eval c sc s b (.lit (word iy)) d)
    (hlt : ix < iy) (hh : iy < 2^256) :
    Eval c sc s (.builtin .lt [a,b]) (.lit 1) (d+1) :=
  arith .lt ha hb ((ult (hlt.trans hh) hh).trans (ite_eq_left hlt))

theorem lessOff (ha : Eval c sc s a (.lit (word ix)) d) (hb : Eval c sc s b (.lit (word ix)) d) :
    Eval c sc s (.builtin .lt [a,b]) (.lit 0) (d+1) := by
  refine arith .lt ha hb ?_
  simp [Vm.Execution.Arithmetic.word,b2w,BitVec.ult_iff_toNat_lt]


end Eval

#assert_axioms Eval.cast [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.imm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.var [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.loadNat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.arith [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.addNat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.subtract [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.less [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.lessOff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
