import Midfall.Compiler.Evaluator.Rigid
import Midfall.Compiler.Evaluator.Total
import Midfall.Compiler.Permissions.Analysis

/-! An arbitrary open oracle cannot alter the closed evaluator's trace.
This also justifies every memory-safe access in every open run. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}

variable {b : Body} {src : Bytes} {c : ExternalCalls} {g : ExternalGas}
  {xs : List (Ident × U256)} {o : Outcome} {bs : List UInt8}



variable {ys : List (Ident × U256)} {c' : ExternalCalls} {g' : ExternalGas}

theorem Trace.raw (h : Trace d a b s xs t) :
    ExecStmts evm [hoist evm (fallback d a b)] [] s (fallback d a b) xs t .halt := by
  obtain ⟨floor,_,_,_,run⟩ := h
  exact Lift.stmts (i := localOps floor) (j := evm.Builtin) (Lift.closed floor) run

theorem Trace.unique (h : Trace d a b s xs t)
    (other : ExecStmts (Dialect c g) [hoist (Dialect c g) (fallback d a b)]
      [] s (fallback d a b) ys u o) :
    xs = ys ∧ t = u ∧ Outcome.halt = o :=
  Lift.same h.raw other

theorem Trace.named_iff (h : Trace d a b s xs t) (bound : Bound src (fallback d a b)) :
    Named c g src s ys u o ↔ ys = xs ∧ u = t ∧ o = .halt := by
  constructor
  · intro other
    obtain ⟨rfl,rfl,rfl⟩ := h.unique (bound.named.mp other)
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact h.named bound c g

theorem Safe.every (h : Safe d a b) (bound : Bound src (fallback d a b))
    (run : Named c g src s xs t o) : o = .halt ∧ Trace d a b s xs t := by
  obtain ⟨_,_,trace⟩ := h.total s
  obtain ⟨rfl,rfl,rfl⟩ := (trace.named_iff bound).mp run
  exact ⟨rfl,trace⟩

theorem Safe.oracle (h : Safe d a b) (bound : Bound src (fallback d a b)) :
    Named c g src s xs t o ↔ Named c' g' src s xs t o := by
  obtain ⟨_,_,trace⟩ := h.total s
  rw [trace.named_iff bound,trace.named_iff bound]

theorem Safe.permissions (h : Safe d a b) (c : ExternalCalls) (g : ExternalGas) (s : EvmState) :
    Permissions.Safe c g (free s) [] s (fallback d a b) := by
  intro W t o run
  obtain ⟨_,_,trace⟩ := h.total s
  obtain ⟨rfl,rfl,rfl⟩ := trace.unique run
  exact trace.allowed c g

#assert_axioms Trace.raw [propext, Quot.sound] native []
#assert_axioms Trace.unique [propext, Quot.sound] native []
#assert_axioms Trace.named_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Safe.every [propext, Classical.choice, Quot.sound] native []
#assert_axioms Safe.oracle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Safe.permissions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

