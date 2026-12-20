import Midfall.Compiler.Coverage.Abstraction.Control

/-! A field program with a public control path replays on the evaluator without any field assumptions. -/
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

theorem step (hi : Inputs floor a c) (ih : Rule floor a c d go) (hf : Ready c fs)
    (hr : Vm.Execution.one c go s d j = some t) (ht : Writes floor a t.writes) :
    Pass floor a (d+1) fs s (.stmt j) t := by
  unfold Vm.Execution.one at hr
  split at hr
  · cases hr; exact next ht (fun _ _ => rfl)
  · exact scope ih hf hr ht
  · exact local_bind hi hf hr ht
  · exact assign hi hf hr ht
  · exact discard hi hf hr ht
  · exact branch_ok hi ih hf hr ht
  · exact dispatch hi ih hf hr ht
  · exact begin_loop ih hf hr ht
  · contradiction

theorem advance (hi : Inputs floor a c) (ih : Rule floor a c d go) :
    Rule floor a c (d+1) (Vm.Execution.step c go d) := by
  intro s t code fs hf hr ht
  unfold Vm.Execution.step at hr
  split at hr
  · exact step hi ih hf hr ht
  · cases hr; exact next ht (fun _ _ => rfl)
  · rename_i j b
    obtain ⟨m,hm,hb⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨hu,h2⟩ := ih hf hb ht
    obtain ⟨hs,h1⟩ := ih hf hm hu
    apply next hs
    intro n hn
    have h := h1 n (by omega)
    change (execute floor a n).stmt fs (locals s.vars) j = some (locals m.vars) at h
    change Evaluator.Replay.sequence (execute floor a n) fs (locals s.vars) (j::b) = _
    rw [Evaluator.Replay.sequence,h]
    exact h2 n (by omega)
  · exact repeat_loop hi ih hf hr ht
  · contradiction

theorem execute_rule (hi : Inputs floor a c) (d : Nat) :
    Rule floor a c d (Vm.Execution.execute c d) := by
  induction d with
  | zero => intro _ _ _ _ _ hr; cases hr
  | succ d ih => exact advance hi ih

/-- A shadow run supplies a sufficient public replay budget, independently
of every assumption about canonical field inputs. -/
theorem replay {ports : Evaluator.Ports}
    (hi : Inputs ports.output a c) (hf : c.usePow = Vm.Execution.Pow.present b)
    (hw : Writes ports.output a h)
    (hr : Vm.Execution.execute c d ⟨[],[]⟩ (.stmts b) = some ⟨[],h⟩)
    (hn : cost d ≤ n) :
    Evaluator.Replay.check ports.output n a (Evaluator.fallback ports a b) b = true := by
  have ok := execute_rule hi d (Ready.full (a := a) (d := ports) hf) hr hw
  have res := ok.2 n hn
  change (execute ports.output a n).stmts [hoist evm (Evaluator.fallback ports a b)]
    Evaluator.Replay.locals b = some Evaluator.Replay.locals at res
  rw [Evaluator.Replay.check,res]
  rfl

end Abstraction


#assert_axioms Abstraction.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.advance [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.execute_rule [propext, Classical.choice, Quot.sound] native []
#assert_axioms Abstraction.replay [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
