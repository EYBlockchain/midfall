import Midfall.Compiler.Transcript.Atomic

/-! A scalar failure always reaches the real fail helper. Statically true
cursor conditions are discharged independently of the verifier input. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}
variable {tm : Nat} {buf ptr v : U256} {es : List Expr}
variable {ρ : Result} {e : Expr} {fuel : Nat} {op : Opcode} {code : Code}
  {init body post : Block}

theorem zero_test {w : U256} (he : EvalExpr (Dialect c gas) funs V s e (.vals [w] t)) :
    EvalExpr (Dialect c gas) funs V s (.builtin .iszero [e]) (.vals [b2w (w = 0)] t) :=
  Step.builtinOk (Step.argsCons Step.argsNil he) rfl

theorem false_branch {w : U256}
    (he : EvalExpr (Dialect c gas) funs V s e (.vals [w] t)) (hne : w ≠ 0) :
    ExecStmt (Dialect c gas) funs V s (.cond (.builtin .iszero [e]) body) V t .normal := by
  refine Step.ifFalse (zero_test he) ?_
  rw [decide_eq_false hne]
  rfl

theorem true_branch (hf : HasFail funs)
    (he : EvalExpr (Dialect c gas) funs V s e (.vals [0] t)) :
    ExecStmt (Dialect c gas) funs V s (.cond (.builtin .iszero [e]) badScalar)
      V (Solidity.reject t scalarErr) .halt := by
  refine Step.ifTrue (zero_test he) (show (1 : U256) ≠ 0 by decide) ?_
  refine Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore])
  exact Sequence.cons (fail_call _ t (hf.push rfl) V scalarErr)

theorem flag_clean (cd : Bytes) (ps : List Nat) : Clean cd [.check ps] ↔ FieldWords cd ps := by
  simp [Clean,guards]

theorem guard_sound (hf : Routines tm funs) (env : Env cd s)
    (h : guardStep σ fuel e body = some ρ) :
    Executed cd s funs V σ ρ (.stmt (.cond (.builtin .iszero [e]) body)) := by
  obtain ⟨v,he,hg⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,st⟩ := eval_sound (funs := funs) (V := V) fuel env he
  unfold guardAt at hg
  split at hg
  · rename_i ps
    split at hg
    · rename_i hb
      have := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ hb
      subst body
      cases hg
      change EvalExpr (Dialect c gas) funs (bindings cd V σ) s e (.vals [if FieldWords cd ps then (1 : U256) else 0] t) at ht
      by_cases good : FieldWords cd ps
      · rw [ite_eq_left good] at ht
        exact .inl ⟨(flag_clean _ _).mpr good,t,false_branch ht (show (1 : U256) ≠ 0 by decide),st⟩
      · rw [ite_eq_right good] at ht
        exact .inr ⟨fun h => good ((flag_clean _ _).mp h),_,_,_,true_branch hf.fail ht,rfl⟩
    contradiction
  · split at hg
    · rename_i hn
      cases hg
      exact plain_ok (false_branch ht hn) st
    contradiction
  contradiction

#assert_axioms true_branch [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
