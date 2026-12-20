import Midfall.Compiler.Coverage.Vm.PermissionExpressions

/-! Permission proof invariant for a generated quotient execution. The retained write log supplies a backwards memory bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Permission

open Midfall Midfall.Yul
open YulSemantics.EVM
open Permissions
open Syntax.Access (Saved Away Finishes Same Runs payload next_done)
open Midfall.CheckedGenerator.Vm

variable {key : Option (List UInt8)} {fs : Funs} {base xs ys : Vars} {h k : Heap}
  {cell : Cell} {ctx : Execution.Context} {σ τ μ : Execution.Machine}
  {vs : Values} {v u : Value} {a b c : Execution.Value} {w : U256}
  {ls ms : Execution.Locals} {x : String} {e : Execution.Expr}
  {n m p fuel : Nat} {body : Execution.Block} {ws : Execution.Cells}
  {op : Execution.Opcode} {as : List Execution.Value} {es : List Execution.Expr}
  {code : Execution.Code} {go : Execution.Engine} {stmt : Execution.Stmt}

def inspect (key : Option (List UInt8)) (n : Nat) (fs : Funs) (xs : Vars) (h : Heap) :
    Execution.Code → Result Vars
  | .stmt s => (engine key boundary n).stmt fs xs h s
  | .stmts b => (engine key boundary n).stmts fs xs h b
  | .loop e p b => (engine key boundary n).loop fs xs h e p b
  | _ => none

structure Entry (key : Option (List UInt8)) (cell : Cell) (ctx : Execution.Context)
    (base : Vars) (fs : Funs) (xs : Vars) (h : Heap) (σ : Execution.Machine) : Prop where
  ready : Ready key cell ctx
  mod : Permissions.get base "r" = some (.number Execution.modulus)
  pow : Available ctx.usePow fs
  saved : Saved cell h
  tracks : Tracks base σ.vars xs

def Sim (key : Option (List UInt8)) (cell : Cell) (ctx : Execution.Context)
    (fuel : Nat) (σ τ : Execution.Machine) (code : Execution.Code) : Prop :=
  Guard cell τ.writes → Guard cell σ.writes ∧
    ∀ {base fs xs h n}, Entry key cell ctx base fs xs h σ → 8 * fuel + 128 ≤ n →
      ∃ ys k, inspect key n fs xs h code = done ys k ∧ Saved cell k ∧ Tracks base τ.vars ys

def Preserved (key : Option (List UInt8)) (cell : Cell) (ctx : Execution.Context)
    (fuel : Nat) (go : Execution.Engine) : Prop :=
  ∀ {σ τ code}, go σ code = some τ → Sim key cell ctx fuel σ τ code

theorem Entry.eval (s : Entry key cell ctx base fs xs h σ) (g : Guard cell σ.writes) :
    Evaluates key fs xs h ctx σ fuel :=
  evaluate s.ready s.saved g s.tracks s.pow s.mod

theorem Entry.extend (s : Entry key cell ctx base fs xs h σ)
    (hn : Execution.Pow.nonshadow body = true) :
    Entry key cell ctx base (YulSemantics.hoist evm body :: fs) xs h σ :=
  {s with pow := s.pow.extend hn}

theorem Entry.resume (s : Entry key cell ctx base fs xs h σ)
    (hs : Saved cell k) (t : Tracks base τ.vars ys) :
    Entry key cell ctx base fs ys k τ :=
  {s with saved := hs, tracks := t}

#assert_axioms Entry.eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Entry.extend [propext, Classical.choice, Quot.sound] native []
#assert_axioms Entry.resume [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission
