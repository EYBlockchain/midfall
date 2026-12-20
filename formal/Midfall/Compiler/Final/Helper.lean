import Midfall.Compiler.Final.Answer

/-!
Run the function body and its call site. Success returns a single word
one and the assignment leaves the caller's locals unchanged. A false
equation propagates an exceptional return before that assignment.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Final

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open Midfall.LoweringV2.Blocks

variable {product : PairingProduct} {g : ExternalGas}
  {f : FunEnv (Dialect (callsOf product) g)}
  {V : VEnv (Dialect (callsOf product) g)}
  {s : EvmState} {l : Layout} {bit : Bool}

theorem run_helper_body (h : l.Fits) (hf : Solidity.HasFail f)
    (hv : pairingValidInput (input l s) = true) (ha : product (input l s) = bit) :
    ExecStmts (Dialect (callsOf product) g) f (params l 0) s (helper l)
      (locals l (b2w bit)) (result l s bit) (outcome bit) := by
  rw [helper_split]
  exact Sequence.append (run_init f l s) (Sequence.append (run_moves f s h)
    (Step.seqCons (run_static f h hv ha) (run_tail h hf s bit)))

theorem run_helper (h : l.Fits) (hf : Solidity.HasFail f)
    (hv : pairingValidInput (input l s) = true) (ha : product (input l s) = bit) :
    ExecStmt (Dialect (callsOf product) g) f (params l 0) s (.block (helper l))
      (params l (b2w bit)) (result l s bit) (outcome bit) := by
  exact Sequence.scope (run_helper_body h (hf.push rfl) hv ha) rfl

theorem run_args (f : FunEnv (Dialect (callsOf product) g)) (l : Layout) (s : EvmState)
    (hs : VEnv.get V "success" = some 1) :
    EvalArgs (Dialect (callsOf product) g) f V s [.var "success",num l.rhs,num l.lhs]
      (.vals [1,word l.rhs,word l.lhs] s) :=
  Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ l.lhs))
    (number_eval _ _ _ l.rhs)) (Step.var hs)

private theorem write_same {D : YulSemantics.Dialect} {V : VEnv D}
    {name : String} {value : D.Value} (h : VEnv.get V name = some value) :
    VEnv.setMany V [name] [value] = V := by
  change VEnv.set V name value = V
  induction V with
  | nil => rfl
  | cons pair V ih =>
    obtain ⟨key,v⟩ := pair
    by_cases same : key = name
    · subst key
      simp [VEnv.get] at h
      simp [VEnv.set,h]
    · rw [VEnv.set, ite_eq_right same]
      apply congrArg (List.cons _)
      apply ih
      simpa [VEnv.get,same] using h

theorem run_assign (h : l.Fits) (hf : Routines l f) (hs : VEnv.get V "success" = some 1)
    (hv : pairingValidInput (input l s) = true) (ha : product (input l s) = bit) :
    ExecStmt (Dialect (callsOf product) g) f V s (.assign ["success"] (invoke l)) V
      (result l s bit) (outcome bit) := by
  have args := run_args f l s hs
  have body := run_helper h hf.fail hv ha
  cases bit with
  | true =>
    have invoked : EvalExpr (Dialect (callsOf product) g) f V s (invoke l)
        (.vals [1] (result l s true)) :=
      Step.callOk args hf.pairing rfl body (Or.inl rfl)
    have he := Step.assignVal (vars := ["success"]) invoked rfl
    rw [write_same hs] at he
    exact he
  | false =>
    have invoked : EvalExpr (Dialect (callsOf product) g) f V s (invoke l)
        (.halt (result l s false)) :=
      Step.callHalt args hf.pairing rfl body
    exact Step.assignHalt invoked

theorem run_pairing (h : l.Fits) (hf : Routines l f) (hs : VEnv.get V "success" = some 1)
    (hv : pairingValidInput (input l s) = true) (ha : product (input l s) = bit) :
    ExecStmts (Dialect (callsOf product) g) f V s (pairing l) V
      (result l s bit) (outcome bit) :=
  Step.seqCons (flag_ok hs _) (Sequence.cons (run_assign h hf hs hv ha))

#assert_axioms run_helper [propext, Quot.sound] native []
#assert_axioms run_pairing [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Final
