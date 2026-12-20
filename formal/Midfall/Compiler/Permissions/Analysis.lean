import Midfall.Compiler.Permissions.Arguments
import Midfall.Compiler.Permissions.Expressions
import Midfall.Compiler.Permissions.Statements
import Midfall.Compiler.Permissions.Loops

/-! A certificate for all executions, regardless of oracle determinism or success. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM

variable {key : Option (List UInt8)} {address : U256} {s t : EvmState}
  {heap a b : Heap} {p n : Nat}

variable {xs ys : Vars} {V W : List (Ident × U256)} {vs : Values} {ws : List U256}
  {v : Value} {w : U256} {ns : List Ident} {x : Ident}
variable {α β : Type} {r : Flow Values} {u t' : Flow Vars} {o : Outcome}
variable {c : ExternalCalls} {g : ExternalGas} {lim floor : Nat} {res : BuiltinResult U256 EvmState}
variable {prev : Engine} {fs : Funs} {e : Expr Op} {es : List (Expr Op)} {st : Stmt Op}
  {bdy post init : Block Op} {code : Code Op} {run : EResult (Dialect c g)}
variable {budget : Nat}

/-- Soundness is universal in both the original call/gas relations and
the execution. In particular, the budget is never a runtime assumption. -/
theorem sound (lt : floor ≤ lim) : Sound c g floor key (engine key lim budget) := by
  induction budget with
  | zero => exact blocked_sound
  | succ _ ih =>
    exact ⟨expr_sound ih lt,args_sound ih,stmt_sound ih,stmts_sound ih,loop_sound ih⟩

def Safe (c : ExternalCalls) (g : ExternalGas) (floor : Nat) (V : RealVars)
    (s : EvmState) (b : Block Op) : Prop :=
  ∀ {W t o},
    ExecStmts (Dialect c g) [YulSemantics.hoist (Dialect c g) b] V s b W t o →
    ExecStmts (guarded c g floor) [YulSemantics.hoist (guarded c g floor) b] V s b W t o

theorem analyze_sound (ok : analyze key lim budget xs bdy = true) (lt : floor ≤ lim)
    (hv : Binds address xs V) (hs : Valid key address [] s) : Safe c g floor V s bdy := by
  intro W t o ev
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ok
  have e : [YulSemantics.hoist (Dialect c g) bdy] =
      liftF (core c g) [YulSemantics.hoist evm bdy] := (lift_block _ _ []).symm
  rw [e] at ev
  have h := ((sound (c := c) (g := g) lt).stmts hv hs hu ev).1
  rw [lift_block] at h
  exact h

theorem empty (ok : analyze none lim budget [] bdy = true) (lt : floor ≤ lim)
    (s : EvmState) : Safe c g floor [] s bdy :=
  analyze_sound ok lt (address := 0) .nil
    ⟨fun _ h => by contradiction,fun _ h => by contradiction⟩

theorem immutable {payload : List UInt8}
    (ok : analyze (some payload) lim budget [("vk",.key)] bdy = true)
    (lt : floor ≤ lim) (h : s.env.extCodeOf address = payload) :
    Safe c g floor [("vk",address)] s bdy :=
  analyze_sound ok lt (address := address) (V := [("vk",address)]) (.cons ⟨rfl,rfl⟩ .nil)
    ⟨fun _ e => h.trans (Option.some.inj e),fun _ e => by contradiction⟩


#assert_axioms sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms analyze_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms immutable [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
