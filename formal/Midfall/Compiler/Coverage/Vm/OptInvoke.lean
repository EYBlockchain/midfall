import Midfall.Compiler.Coverage.Vm.OptControl
import Midfall.Compiler.Coverage.Vm.OptWord

/-! Nested procedure calls resolve lexical declarations, consume actual argument values and return the callee write log. Calls used as expressions preserve the log. -/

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

open YulSemantics (FDecl)
variable {args : List Expr} {vals results : List Value} {fn : String} {decl : FDecl evm}

def Args (c : Optimized.Context) (sc : Stack) (s : Machine)
    (args : List Expr) (vals : List Value) (d : Nat) : Prop :=
  ∀ n, d ≤ n → ∀ m, n ≤ m → arguments (evaluate c (run c m) sc s n) args = some vals

theorem Args.nil : Args c sc s [] [] d := fun _ _ _ _ => rfl

theorem Args.cons (h : Eval c sc s e x d) (ht : Args c sc s args vals d) :
    Args c sc s (e :: args) (x :: vals) d := by
  intro n hn m hm
  rw [arguments,h n hn m hm,ht n hn m hm]
  rfl

theorem Args.mono (h : Args c sc s args vals d) (hd : d ≤ k) : Args c sc s args vals k :=
  fun n hn => h n (hd.trans hn)

def Call (c : Optimized.Context) (sc : Stack) (xs : Cells) (fn : String)
    (vals results : List Value) (ys : Cells) (d : Nat) : Prop :=
  ∀ n, d ≤ n → invoke (run c n) sc xs fn vals = some (results,ys)

theorem Call.of_block (hf : find sc fn = some (decl,inner))
    (hl : vals.length = decl.params.length)
    (hr : Exec c inner ⟨initial decl vals,xs⟩ (.stmt (.block decl.body)) t d)
    (ho : outputs decl t.vars = results) :
    Call c sc xs fn vals results t.writes d := by
  intro n hn
  rw [invoke,hf]
  simp only [bind,Option.bind,ite_eq_left hl,hr n hn,ho]

theorem Call.mono (h : Call c sc xs fn vals results ys d) (hd : d ≤ k) :
    Call c sc xs fn vals results ys k := fun n hn => h n (hd.trans hn)

theorem Eval.call (ha : Args c sc s args vals d)
    (hc : Call c sc s.writes fn vals [x] s.writes d) :
    Eval c sc s (.call fn args) x (d+1) := by
  intro n hn m hm
  cases n with
  | zero => omega
  | succ n =>
    rw [Optimized.evaluate,ha n (by omega) m (by omega)]
    simp only [bind,Option.bind,hc m (by omega),Optimized.pureResult,ite_true]

theorem Exec.call (ha : Args c sc s args vals d)
    (hc : Call c sc s.writes fn vals [] ys d) :
    Exec c sc s (.stmt (.exprStmt (.call fn args))) ⟨s.vars,ys⟩ (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [run,step,one,Optimized.discard,ha n (by omega) n le_rfl]
    simp only [bind,Option.bind,hc n (by omega)]

#assert_axioms Args.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Args.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Args.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Call.of_block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Call.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.call [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.call [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
