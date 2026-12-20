import Midfall.Compiler.Coverage.Vm.Steps

/-! Success rules for scoping, switch dispatch and all concrete loop iterations, including the final condition test. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

variable {j : Stmt} {body pre post tail : Block} {code : Code} {r' : Vm.Term}

variable {v : Machine} {cases' : List (YulSemantics.Literal × Block)}
  {fallback : Option Block}

theorem Eval.test (h : Eval c s e (.lit q) d) (hn : d ≤ n) :
    testWord c s n e = some q := by
  rw [testWord,h _ hn]
  rfl

namespace Exec

theorem declaration (name : String) (params returns : List String) (b : Block) :
    Exec c s (.stmt (.funDef name params returns b)) s 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ => rfl

theorem scope (h : Exec c s (.stmts body) t d) (hn : Pow.nonshadow body = true) :
    Exec c s (.stmt (.block body)) (popScope s t) (d+1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,one,block,ite_eq_left hn,h n (by omega)]
    rfl

theorem same (h : Exec c s (.stmts body) t d) (hn : Pow.nonshadow body = true)
    (hl : t.vars.length = s.vars.length) : Exec c s (.stmt (.block body)) t (d+1) := by
  have he : popScope s t = t := by simp [popScope,restore,hl]
  exact he ▸ h.scope hn

theorem skip (h : Eval c s e (.lit 0) d) (body : Block) :
    Exec c s (.stmt (.cond e body)) s (d+1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,one,conditional,h.test (by omega)]
    rfl

theorem branch (h : Eval c s e (.lit q) d) (hq : q ≠ 0)
    (ht : Exec c s (.stmt (.block body)) t k) :
    Exec c s (.stmt (.cond e body)) t (max d k + 1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,one,conditional,h.test (by omega)]
    simp only [bind,Option.bind,ite_eq_right hq]
    exact ht n (by omega)

theorem casesOf (h : Eval c s e (.lit q) d)
    (hb : YulSemantics.selectSwitch YulSemantics.EVM.evm q cases' fallback = body)
    (ht : Exec c s (.stmt (.block body)) t k) :
    Exec c s (.stmt (.switch e cases' fallback)) t (max d k + 1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,one,dispatch,h.test (by omega)]
    simp only [bind,Option.bind,hb]
    exact ht n (by omega)

theorem endLoop (h : Eval c s e (.lit 0) d) (post body : Block) :
    Exec c s (.loop e post body) s (d+1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,iteration,h.test (by omega)]
    rfl

theorem iterate (h : Eval c s e (.lit q) d) (hq : q ≠ 0)
    (hb : Exec c s (.stmt (.block body)) t d)
    (hp : Exec c t (.stmt (.block post)) u d)
    (hr : Exec c u (.loop e post body) v d) :
    Exec c s (.loop e post body) v (d+1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    have hn : d ≤ n := by omega
    rw [execute,step,iteration,h.test hn]
    simp only [bind,Option.bind,ite_eq_right hq,hb n hn,hp n hn,hr n hn]

theorem loop (hp : Exec c s (.stmts pre) t d) (hn : Pow.nonshadow pre = true)
    (hr : Exec c t (.loop e post body) u k) :
    Exec c s (.stmt (.forLoop pre e post body)) (popScope s u) (max d k + 1) := by
  intro n hl
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,one,start,ite_eq_left hn,hp n (by omega)]
    simp only [bind,Option.bind,hr n (by omega)]
    rfl

end Exec

#assert_axioms Eval.test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.declaration [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.skip [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.branch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.casesOf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.endLoop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.iterate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.loop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

