import Midfall.Compiler.Scope.Builtin
import Midfall.Compiler.Scope.Frames
import Midfall.Compiler.Scope.Simulation

/-!
Arity safety connects checked expression types to runtime results.
Builtin and helper invocation requirements follow from a completed
argument run. None of these results assumes termination or a successful
external call.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

variable {f : FunEnv (machine L c gas)} {V W : VEnv (machine L c gas)}
  {start final : EvmState} {out : Outcome} {vars : Names}
  {es ts : List E} {vs : List U256} {op : YulSemantics.EVM.Op} {fn : String} {δ : Ctx}

theorem args_length (he : EvalArgs (machine L c gas) f V start es (.vals vs final)) :
    vs.length = es.length := by
  induction es generalizing vs final with
  | nil => cases he;rfl
  | cons e es ih =>
    cases he with
    | argsCons tail _ => exact congrArg Nat.succ (ih tail)

theorem Read.outputs (h : Read γ k e t) (hf : signatures f = γ.functions)
    (he : EvalExpr (machine L c gas) f V start t (.vals vs final)) : vs.length = k := by
  cases h with
  | literal _ => cases he;rfl
  | «variable» _ _ => cases he;rfl
  | constant _ _ _ => cases he;rfl
  | builtin ha _ _ =>
    cases he with
    | builtinOk _ hb => exact (Builtin.actual (c := c) (gas := gas) ha hb).2.1
  | call _ ha _ _ =>
    cases he with
    | callOk _ hl _ _ _ =>
      rw [← hf,← lookup_signature,hl] at ha
      rw [List.length_map]
      exact (Prod.mk.inj (Option.some.inj ha)).2

theorem Resolved.builtin_enabled (h : Resolved cs vars a b)
    (site : ReadSite ((Ctx.root cs vars).enter a) a δ k (.builtin op es))
    (size : es.length = ts.length)
    (he : EvalArgs (machine L c gas) f V start ts (.vals vs final)) :
    (∃ r, (Bridge.Dialect c gas).Builtin op vs final r) ↔ Builtin.Response c gas op vs final := by
  rw [Builtin.enabled_iff gas (h.operation site).2]
  exact and_iff_right ((args_length he).trans size.symm)

theorem Resolved.helper_ready (h : Resolved cs vars a b)
    (site : ReadSite ((Ctx.root cs vars).enter a) a δ k (.call fn es))
    (hf : signatures f = δ.functions)
    (size : es.length = ts.length)
    (he : EvalArgs (machine L c gas) f V start ts (.vals vs final)) :
    ∃ d scope, lookupFun f fn = some (d,scope) ∧ vs.length = d.params.length ∧
      d.rets.length = k ∧
      (d.params.zip vs ++ bindZeros (machine L c gas) d.rets).map Prod.fst =
        d.params ++ d.rets := by
  obtain ⟨d,scope,hl,hp,hr⟩ := (h.helper site hf).2.1
  have heq := (args_length he).trans (size.symm.trans hp.symm)
  exact ⟨d,scope,hl,heq,hr,function_entry (machine L c gas) (vs := vs) (ps := d.params) d.rets heq⟩

#assert_axioms args_length [propext, Quot.sound] native []
#assert_axioms Read.outputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.builtin_enabled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolved.helper_ready [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

