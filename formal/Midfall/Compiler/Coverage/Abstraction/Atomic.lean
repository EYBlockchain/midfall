import Midfall.Compiler.Coverage.Abstraction.Expr

/-! Replay single statements while propagating checked memory writes backwards across the trace. -/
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

def run (r : Evaluator.Replay.Engine) (fs : Funs) (s : Machine) : Code → Option Vars
  | .stmt j => r.stmt fs (locals s.vars) j
  | .stmts b => r.stmts fs (locals s.vars) b
  | .loop e post body => r.loop fs (locals s.vars) e post body
  | _ => none

def Pass (floor : Nat) (a : Window) (d : Nat) (fs : Funs)
    (s : Machine) (code : Code) (t : Machine) : Prop :=
  Writes floor a s.writes ∧ ∀ n, cost d ≤ n →
    run (execute floor a n) fs s code = some (locals t.vars)

def Rule (floor : Nat) (a : Window) (c : Context) (d : Nat) (go : Engine) : Prop :=
  ∀ {s t : Machine} {code : Code} {fs : Funs}, Ready c fs → go s code = some t →
    Writes floor a t.writes → Pass floor a d fs s code t

theorem next {d : Nat} (hs : Writes floor a s.writes)
    (h : ∀ n, cost d + 7 ≤ n →
      run (execute floor a (n+1)) fs s code = some (locals t.vars)) :
    Pass floor a (d+1) fs s code t := by
  refine ⟨hs,?_⟩
  rintro (_|n) hn
  · unfold cost at hn; omega
  · exact h n (by unfold cost at *; omega)

theorem local_bind {e : Option Expr} (hi : Inputs floor a c) (hf : Ready c fs)
    (hr : Vm.Execution.bindVar c s d name e = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.stmt (.letDecl [name] e)) t := by
  cases e with
  | none =>
    cases hr
    exact next ht (fun _ _ => rfl)
  | some e =>
    rw [Vm.Execution.bindVar] at hr
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hr
    apply next (s := s) ht
    intro n hn
    change ((execute floor a n).expr fs (locals s.vars) e).map (fun v => (name,v)::locals s.vars) =
      some ((name,erase v)::locals s.vars)
    rw [expr hi (s := s) ht hf d hv (by omega)]
    rfl

theorem assign (hi : Inputs floor a c) (hf : Ready c fs)
    (hr : Vm.Execution.assignVar c s d name e = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.stmt (.assign [name] e)) t := by
  obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp h
  apply next (s := s) ht
  intro n hn
  change ((execute floor a n).expr fs (locals s.vars) e).map
    (fun x => Permissions.set (locals s.vars) name x) = some (locals ys)
  rw [expr hi (s := s) ht hf d hv (by omega),Option.map_some,put hy]

theorem effect (h : Vm.Execution.effect s op vs = some t) (ht : Writes floor a t.writes) :
    Writes floor a s.writes ∧ t.vars = s.vars ∧ vs.length ≤ 2 ∧
      Evaluator.Replay.write floor a op (vs.map erase) = true := by
  unfold Vm.Execution.effect at h
  split at h
  · split at h
    · subst op; cases h; exact ⟨ht,rfl,by simp,rfl⟩
    · contradiction
  · obtain ⟨p,hp,g₁⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,g⟩ := Option.bind_eq_some_iff.mp g₁
    split at g
    · rename_i hg
      obtain ⟨rfl,_⟩ := hg
      obtain rfl := concrete hp
      cases g
      have hh := ht (p.toNat,x) (List.mem_cons_self ..)
      refine ⟨fun e he => ht e (List.mem_cons_of_mem _ he),rfl,by simp,?_⟩
      rw [List.map_cons,List.map_cons,List.map_nil,erase,Evaluator.Replay.write]
      exact decide_eq_true ⟨rfl,hh⟩
    · contradiction
  · contradiction

theorem discard (hi : Inputs floor a c) (hf : Ready c fs)
    (hr : Vm.Execution.discard c s d e = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.stmt (.exprStmt e)) t := by
  unfold Vm.Execution.discard at hr
  split at hr
  · rename_i op es
    obtain ⟨vs,ha,hm⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨hs,hv,hn,hw⟩ := effect hm ht
    apply next hs
    intro n hn'
    change Evaluator.Replay.effect floor a (execute floor a n) fs (locals s.vars) (.builtin op es) = _
    rw [Evaluator.Replay.effect,args (expr hi hs hf d) ha (by omega),hv]
    simp only [hw,bind,Option.bind,guard,↓reduceIte]; rfl
  · contradiction

end Abstraction


#assert_axioms Abstraction.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.local_bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.discard [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
