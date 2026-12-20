import Midfall.Compiler.Coverage.Abstraction.Read
import Midfall.Compiler.Coverage.Abstraction.Power

/-! Expression replay preserves every control decision with an explicit depth bound. -/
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
open Vm.Execution (evaluate arguments testWord)

def cost (d : Nat) := 8*d+32

def ExprRule (floor : Nat) (a : Window) (c : Context) (s : Machine) (fs : Funs) (d : Nat) : Prop :=
  ∀ {e : Expr} {x : Value} {n : Nat}, evaluate c s d e = some x → cost d ≤ n →
    (execute floor a n).expr fs (locals s.vars) e = some (erase x)

theorem args (he : ExprRule floor a c s fs d)
    (h : arguments (evaluate c s d) es = some vs) (hn : cost d + vs.length ≤ n) :
    (execute floor a n).args fs (locals s.vars) es = some (vs.map erase) := by
  induction es generalizing n vs with
  | nil =>
    cases h
    cases n
    · unfold cost at hn; omega
    · rfl
  | cons e es ih =>
    rw [arguments] at h
    obtain ⟨ws,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      change Evaluator.Replay.arguments (execute floor a n) fs (locals s.vars) (e::es) = _
      rw [Evaluator.Replay.arguments,ih hw (by omega),he hv (by omega)]; rfl

theorem expr (hi : Inputs floor a c) (hs : Writes floor a s.writes) (hf : Ready c fs)
    (d : Nat) : ExprRule floor a c s fs d := by
  induction d with
  | zero => intro e x n h; cases h
  | succ d ih =>
    intro e x n h hn
    have bound : cost d + 8 ≤ n := by unfold cost at *; omega
    cases n with
    | zero => omega
    | succ n =>
      change Evaluator.Replay.expression floor a (execute floor a n) fs (locals s.vars) e = _
      cases e with
      | lit l => cases h; rfl
      | var name => exact get h
      | builtin op args' =>
        rw [Vm.Execution.evaluate] at h
        obtain ⟨vs,hv,hb⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hlen,hb'⟩ := supply hi hs hb
        rw [Evaluator.Replay.expression,args ih hv (by omega),Option.bind_some,hb']
      | call f es =>
        rw [Vm.Execution.evaluate] at h
        obtain ⟨vs,hv,hh⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨hlen,hc⟩ := call a floor hf hh (n := n) (by unfold cost at bound; omega)
        rw [Evaluator.Replay.expression,args ih hv (by omega),Option.bind_some,hc]

theorem test (hi : Inputs floor a c) (hs : Writes floor a s.writes) (hf : Ready c fs)
    (h : testWord c s d e = some w) (hn : cost d ≤ n) :
    Evaluator.Replay.condition (execute floor a n) fs (locals s.vars) e = some w := by
  obtain ⟨x,hx,hw⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := concrete hw
  rw [Evaluator.Replay.condition,expr hi hs hf d hx hn]
  rfl

end Abstraction


#assert_axioms Abstraction.args [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.expr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.test [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
