import Midfall.Compiler.Coverage.Vm.OptSteps

/-! Block and loop rules preserve lexical scopes. Iterations consume one recursive step plus the maximum cost of the test and body. -/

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

theorem Eval.test (h : Eval c sc s e (.lit q) d) (hn : d ≤ n) :
    testWord c (run c n) sc s n e = some q := by
  rw [testWord,h _ hn n le_rfl]
  rfl

namespace Exec

theorem declaration (name : String) (params returns : List String) (b : Block) :
    Exec c sc s (.stmt (.funDef name params returns b)) s 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ => rfl

theorem scope (h : Exec c (body :: sc) s (.stmts body) t d) :
    Exec c sc s (.stmt (.block body)) (popScope s t) (d+1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [run,step,one,h n (by omega)]
    rfl

theorem same (h : Exec c (body :: sc) s (.stmts body) t d)
    (hl : t.vars.length = s.vars.length) : Exec c sc s (.stmt (.block body)) t (d+1) := by
  have he : popScope s t = t := by simp [popScope,restore,hl]
  exact he ▸ h.scope

theorem endLoop (h : Eval c sc s e (.lit 0) d) (post body : Block) :
    Exec c sc s (.loop e post body) s (d+1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [run,step,h.test (by omega)]
    rfl

theorem iterate (h : Eval c sc s e (.lit q) d) (hq : q ≠ 0)
    (hb : Exec c sc s (.stmt (.block body)) t d)
    (hp : Exec c sc t (.stmt (.block post)) u d)
    (hr : Exec c sc u (.loop e post body) v d) :
    Exec c sc s (.loop e post body) v (d+1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    have hn : d ≤ n := by omega
    rw [run,step,h.test hn]
    simp only [bind,Option.bind,ite_eq_right hq,hb n hn,hp n hn,hr n hn]

theorem loop (hp : Exec c (pre :: sc) s (.stmts pre) t d)
    (hr : Exec c (pre :: sc) t (.loop e post body) u k) :
    Exec c sc s (.stmt (.forLoop pre e post body)) (popScope s u) (max d k + 1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [run,step,one,hp n (by omega)]
    simp only [bind,Option.bind,hr n (by omega)]
    rfl


end Exec

#assert_axioms Eval.test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.declaration [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.endLoop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.iterate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.loop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
