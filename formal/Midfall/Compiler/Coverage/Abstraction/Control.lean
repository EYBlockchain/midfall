import Midfall.Compiler.Coverage.Abstraction.Atomic

/-! Replay hoisting, scope exits, both conditional arms, jump tables, and all loop iterations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

namespace Abstraction

open Midfall.Yul Midfall.Assumptions
open YulSemantics (hoist lookupFun selectSwitch)
open YulSemantics.EVM
open Vm.Execution (Code Machine Context Engine Expr Stmt Block Opcode Value Locals Cells)
open Evaluator (Window)
open Permissions (Funs Vars)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {d n k p : Nat} {a : Window} {c : Context} {s t u : Machine}
  {x y z v : Value} {xs ys : Locals} {fs : Funs} {w : U256}
  {e : Expr} {es : List Expr} {vs : List Value} {j : Stmt} {b : Block} {op : Opcode}
  {h : Cells} {floor : Nat}

open Evaluator.Replay (execute)
open Vm.Execution (arguments popScope)
variable {go : Engine} {code : Code} {name : String}

open Evaluator.Replay (enter branch select loopStart iteration)
variable {body post pre : Block} {arms : List (YulSemantics.Literal × Block)}
  {fb : Option Block}

theorem scope (ih : Rule floor a c d go) (hf : Ready c fs)
    (hr : Vm.Execution.block go s b = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.stmt (.block b)) t := by
  unfold Vm.Execution.block at hr
  split at hr
  · rename_i hn
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨hs,run⟩ := ih (hf.extend hn) hu ht
    apply next hs
    intro n hn
    change enter (execute floor a n) fs (locals s.vars) b = _
    have h := run n (by omega)
    rw [Abstraction.run] at h
    rw [enter,h,Option.map_some,restore]; rfl
  · contradiction

theorem branch_ok (hi : Inputs floor a c) (ih : Rule floor a c d go) (hf : Ready c fs)
    (hr : Vm.Execution.conditional c go s d e b = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.stmt (.cond e b)) t := by
  obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hr
  split at rest
  · subst w; cases rest
    apply next ht
    intro n hn
    change branch (execute floor a n) fs (locals s.vars) e b = _
    rw [branch,test hi ht hf hw (by omega)]
    rfl
  · rename_i hne
    obtain ⟨hs,h⟩ := ih hf rest ht
    apply next hs
    intro n hn
    change branch (execute floor a n) fs (locals s.vars) e b = _
    rw [branch,test hi hs hf hw (by omega)]
    simp only [bind,Option.bind,ite_eq_right hne]
    exact h n (by omega)

theorem dispatch (hi : Inputs floor a c) (ih : Rule floor a c d go) (hf : Ready c fs)
    (hr : Vm.Execution.dispatch c go s d e arms fb = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.stmt (.switch e arms fb)) t := by
  obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨hs,h⟩ := ih hf rest ht
  apply next hs
  intro n hn
  change select (execute floor a n) fs (locals s.vars) e arms fb = _
  rw [select,test hi hs hf hw (by omega)]
  exact h n (by omega)

theorem begin_loop (ih : Rule floor a c d go) (hf : Ready c fs)
    (hr : Vm.Execution.start go s pre e post body = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.stmt (.forLoop pre e post body)) t := by
  unfold Vm.Execution.start at hr
  split at hr
  · rename_i hpre
    obtain ⟨m,hm,rest⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨hw,hl⟩ := ih (hf.extend hpre) hu ht
    obtain ⟨hs,hi⟩ := ih (hf.extend hpre) hm hw
    apply next hs
    intro n hn
    change loopStart (execute floor a n) fs (locals s.vars) pre e post body = _
    have hi' := hi n (by omega)
    have hl' := hl n (by omega)
    change (execute floor a n).stmts (hoist evm pre :: fs) (locals s.vars) pre =
      some (locals m.vars) at hi'
    change (execute floor a n).loop (hoist evm pre :: fs) (locals m.vars) e post body =
      some (locals u.vars) at hl'
    rw [loopStart,hi']
    simp only [bind,Option.bind,hl',Option.map_some,restore]
    rfl
  · contradiction

theorem repeat_loop (hi : Inputs floor a c) (ih : Rule floor a c d go) (hf : Ready c fs)
    (hr : Vm.Execution.iteration c go s d e post body = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.loop e post body) t := by
  obtain ⟨w,hw,rest⟩ := Option.bind_eq_some_iff.mp hr
  split at rest
  · subst w; cases rest
    apply next ht
    intro n hn
    change iteration (execute floor a n) fs (locals s.vars) e post body = _
    rw [iteration,test hi ht hf hw (by omega)]; rfl
  · rename_i hne
    obtain ⟨x,hx,r1⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨y,hy,hz⟩ := Option.bind_eq_some_iff.mp r1
    obtain ⟨wy,h3⟩ := ih hf hz ht
    obtain ⟨wx,h2⟩ := ih hf hy wy
    obtain ⟨hs,h1⟩ := ih hf hx wx
    apply next hs
    intro n hn
    change iteration (execute floor a n) fs (locals s.vars) e post body = _
    rw [iteration,test hi hs hf hw (by omega)]
    have he1 := h1 n (by omega)
    have he2 := h2 n (by omega)
    rw [run] at he1 he2
    simp only [bind,Option.bind,ite_eq_right hne,he1,he2]
    exact h3 n (by omega)

end Abstraction


#assert_axioms Abstraction.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.branch_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.begin_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.repeat_loop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
