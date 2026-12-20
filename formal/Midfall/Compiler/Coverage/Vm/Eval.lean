import Midfall.Compiler.Coverage.Vm.Sparse
import Midfall.Compiler.VmExecution.Run

/-! A compositional success calculus for the actual symbolic interpreter. Bounds are upper bounds on the recursion depth, so each result admits arbitrary surplus fuel. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}


def Eval (c : Context) (s : Machine) (e : Expr) (x : Value) (d : Nat) : Prop :=
  ∀ n, d ≤ n → evaluate c s n e = some x

namespace Eval

theorem mono (h : Eval c s e x d) (hd : d ≤ k) : Eval c s e x k :=
  fun n hn => h n (hd.trans hn)

theorem literal (p : Nat) : Eval c s (num p) (.lit (word p)) 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ => rfl

theorem at_local (h : get i s.vars = some x) : Eval c s (.var i) x 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ => exact h

theorem first (h : unary c.fields c.fixed s.writes f x = some w) (ha : Eval c s a x d) :
    Eval c s (.builtin f [a]) w (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [Vm.Execution.evaluate]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[x],?_,h⟩
    simp only [arguments,ha n (by omega)]
    rfl

theorem second (h : binary f x y = some w) (ha : Eval c s a x d) (hb : Eval c s b y d) :
    Eval c s (.builtin f [a,b]) w (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [Vm.Execution.evaluate]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[x,y],?_,h⟩
    simp only [arguments,ha n (by omega),hb n (by omega)]
    rfl

theorem third (h : ternary f x y z = some w)
    (ha : Eval c s a x d) (hb : Eval c s b y d) (he : Eval c s e z d) :
    Eval c s (.builtin f [a,b,e]) w (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [Vm.Execution.evaluate]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[x,y,z],?_,h⟩
    simp only [arguments,ha n (by omega),hb n (by omega),he n (by omega)]
    rfl

theorem load (ha : Eval c s a (.lit q) d)
    (hr : read c.fields c.fixed s.writes q.toNat = some x) :
    Eval c s (.builtin .mload [a]) x (d+1) :=
  first (x := .lit q) hr ha

theorem cell (hp : p < 2^256) (hr : read c.fields c.fixed s.writes p = some x) :
    Eval c s (.builtin .mload [num p]) x 2 := by
  apply load (literal p)
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp]
  exact hr

theorem addmod (ha : Eval c s a x d) (hb : Eval c s b y d)
    (he : Eval c s e (.lit modulus) d) :
    Eval c s (.builtin .addmod [a,b,e]) (.field (plus x.reduce y.reduce)) (d+1) :=
  third rfl ha hb he

theorem mulmod (ha : Eval c s a x d) (hb : Eval c s b y d)
    (he : Eval c s e (.lit modulus) d) :
    Eval c s (.builtin .mulmod [a,b,e]) (.field (times x.reduce y.reduce)) (d+1) :=
  third rfl ha hb he

theorem concrete (op : Vm.Execution.Arithmetic) {p q : U256}
    (ha : Eval c s a (.lit p) d) (hb : Eval c s b (.lit q) d) :
    Eval c s (.builtin op.encode [a,b]) (.lit (op.word p q)) (d+1) := by
  apply second _ ha hb
  cases op <;> rfl

theorem iszero (ha : Eval c s a (.lit q) d) :
    Eval c s (.builtin .iszero [a]) (.lit (YulSemantics.EVM.b2w (q = 0))) (d+1) :=
  first rfl ha

end Eval

#assert_axioms Eval.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.at_local [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.first [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.second [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.third [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.addmod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.mulmod [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.iszero [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

