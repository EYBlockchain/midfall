import Midfall.Compiler.Coverage.Vm.OptTranslation

/-! Expression evaluation with explicit lexical scopes and independent evaluator and function-call fuel. -/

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

def Eval (c : Optimized.Context) (sc : Stack) (s : Machine) (e : Expr) (x : Value) (d : Nat) : Prop :=
  ∀ n, d ≤ n → ∀ m, n ≤ m → evaluate c (run c m) sc s n e = some x

namespace Eval

theorem mono (h : Eval c sc s e x d) (hd : d ≤ k) : Eval c sc s e x k :=
  fun n hn => h n (hd.trans hn)

theorem literal (p : Nat) : Eval c sc s (num p) (.lit (word p)) 1 := by
  intro n hn m hm
  cases n with
  | zero => omega
  | succ => rfl

theorem at_local (h : localValue s.vars i = some x) : Eval c sc s (.var i) x 1 := by
  intro n hn m hm
  cases n with
  | zero => omega
  | succ => exact h

theorem first (h : unary c.fields c.fixed s.writes f x = some w) (ha : Eval c sc s a x d) :
    Eval c sc s (.builtin f [a]) w (d+1) := by
  intro n hn m hm
  cases n with
  | zero => omega
  | succ n =>
    rw [Optimized.evaluate]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[x],?_,h⟩
    simp only [arguments,ha n (by omega) m (by omega)]
    rfl

theorem second (h : binary f x y = some w) (ha : Eval c sc s a x d) (hb : Eval c sc s b y d) :
    Eval c sc s (.builtin f [a,b]) w (d+1) := by
  intro n hn m hm
  cases n with
  | zero => omega
  | succ n =>
    rw [Optimized.evaluate]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[x,y],?_,h⟩
    simp only [arguments,ha n (by omega) m (by omega),hb n (by omega) m (by omega)]
    rfl

theorem third (h : ternary f x y z = some w)
    (ha : Eval c sc s a x d) (hb : Eval c sc s b y d) (he : Eval c sc s e z d) :
    Eval c sc s (.builtin f [a,b,e]) w (d+1) := by
  intro n hn m hm
  cases n with
  | zero => omega
  | succ n =>
    rw [Optimized.evaluate]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[x,y,z],?_,h⟩
    simp only [arguments,ha n (by omega) m (by omega),hb n (by omega) m (by omega),he n (by omega) m (by omega)]
    rfl

theorem load (ha : Eval c sc s a (.lit q) d)
    (hr : read c.fields c.fixed s.writes q.toNat = some x) :
    Eval c sc s (.builtin .mload [a]) x (d+1) :=
  first (x := .lit q) hr ha

theorem cell (hp : p < 2^256) (hr : read c.fields c.fixed s.writes p = some x) :
    Eval c sc s (.builtin .mload [num p]) x 2 := by
  apply load (literal p)
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp]
  exact hr

theorem addmod (ha : Eval c sc s a x d) (hb : Eval c sc s b y d)
    (he : Eval c sc s e (.lit modulus) d) :
    Eval c sc s (.builtin .addmod [a,b,e]) (.field (plus x.reduce y.reduce)) (d+1) :=
  third rfl ha hb he

theorem mulmod (ha : Eval c sc s a x d) (hb : Eval c sc s b y d)
    (he : Eval c sc s e (.lit modulus) d) :
    Eval c sc s (.builtin .mulmod [a,b,e]) (.field (Vm.Execution.times x.reduce y.reduce)) (d+1) :=
  third rfl ha hb he

theorem concrete (op : Vm.Execution.Arithmetic) {p q : U256}
    (ha : Eval c sc s a (.lit p) d) (hb : Eval c sc s b (.lit q) d) :
    Eval c sc s (.builtin op.encode [a,b]) (.lit (op.word p q)) (d+1) := by
  apply second _ ha hb
  cases op <;> rfl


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

end Midfall.CheckedGenerator.Coverage.Tuned.Script
