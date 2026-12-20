import Midfall.Compiler.Opening.ScalarFrame
import Midfall.Compiler.Fail

/-!
Constructive call semantics for the actual closed scalar helper. Canonical
Fr inputs pass the comparison guard. Zero takes the fail call and every
other input returns the Fr inverse, with a 192-byte scratch footprint.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)


open Midfall.LoweringV3
open Direct (word num number_eval)
open YulSemantics (lookupFun hoist)

variable {c : ExternalCalls} {gas : ExternalGas} {V : VEnv (Dialect c gas)}
  {f : FunEnv (Dialect c gas)} {s : EvmState} {p : Nat}


open Vm.Execution (r_bound)
open ScalarInvSummary (scalarBodyLit)

def inverseDecl (p gasN selN selP : Nat) : FDecl (Dialect c gas) :=
  ⟨["x"],["inv"],scalarBodyLit p r gasN selN selP⟩

def HasInverse (f : FunEnv (Dialect c gas)) (p : Nat) : Prop :=
  p+192 < 2^256 ∧ ∃ parent gasN selN selP,
    lookupFun f "scalar_inv" = some (inverseDecl p gasN selN selP,parent) ∧
    Solidity.HasFail parent

theorem HasInverse.push (h : HasInverse f p) {code : Block}
    (he : hoist (Dialect c gas) code = []) : HasInverse (hoist (Dialect c gas) code :: f) p := by
  rw [he]
  exact h

theorem guard_skipped {e : Expr} {t : EvmState} {v : U256}
    (he : EvalExpr (Dialect c gas) f V s e (.vals [v] t))
    (hv : v ≠ 0) (body : Block) :
    ExecStmt (Dialect c gas) f V s (.cond (.builtin .iszero [e]) body) V t .normal := by
  refine Step.ifFalse (Step.builtinOk (Step.argsCons Step.argsNil he)
    (LoweringV2.pfxOkIszero _)) ?_
  change b2w (decide (v = 0)) = 0
  rw [decide_eq_false hv]
  rfl

theorem frWord_ne_zero {x : Fr r} (hx : x ≠ 0) : frWord x ≠ 0 := by
  intro h
  apply hx
  rw [← natCast_frWord_toNat r_bound x, h]
  simp

theorem guard_canonical {x : Fr r} (hx : VEnv.get V "x" = some (frWord x))
    {e : Expr} (hr : EvalExpr (Dialect c gas) f V s e (.vals [word r] s))
    (body : Block) :
    ExecStmt (Dialect c gas) f V s
      (.cond (.builtin .iszero [.builtin .lt [.var "x",e]]) body) V s .normal := by
  have hv : (frWord x).ult (word r) = true := by
    rw [BitVec.ult_iff_toNat_lt,word_val r_bound]
    exact frWord_toNat_lt r_bound x
  have he : EvalExpr (Dialect c gas) f V s (.builtin .lt [.var "x",e])
      (.vals [b2w ((frWord x).ult (word r))] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hr) (Step.var hx)) rfl
  rw [hv] at he
  exact guard_skipped he (by decide) _

theorem returndata_eq {k : Nat} (h : s.returndata.length = k) :
    EvalExpr (Dialect c gas) f V s
      (.builtin .eq [.builtin .returndatasize [],num k]) (.vals [1] s) := by
  have hs : EvalExpr (Dialect c gas) f V s (.builtin .returndatasize [])
      (.vals [word s.returndata.length] s) := Step.builtinOk Step.argsNil rfl
  rw [h] at hs
  have he : EvalExpr (Dialect c gas) f V s
      (.builtin .eq [.builtin .returndatasize [],num k])
      (.vals [b2w (decide (word k = word k))] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval f V s k))
    hs) (LoweringV2.pfxOkEq ..)
  rw [decide_eq_true (show word k = word k from rfl)] at he
  exact he

def inverseEnd (s : EvmState) (p : Nat) (x : Fr r) : EvmState :=
  touchMemory (inverseState s p x) p 32

theorem inverse_read {x : Fr r} (hp : VEnv.get V "p" = some (word p)) (hb : p+192 < 2^256) :
    EvalExpr (Dialect c gas) f V (inverseState s p x) (.builtin .mload [.var "p"])
      (.vals [frWord x⁻¹] (inverseEnd s p x)) := by
  have he := LoweringV2.pfxOkMload (c := c) (g := gas) (st := inverseState s p x) (word p)
  rw [word_val (n := p) (by omega),inverseState_word] at he
  exact Step.builtinOk (Step.argsCons Step.argsNil (Step.var hp)) he

theorem inverseEnd_frame (s : EvmState) (p : Nat) (x : Fr r) :
    Frame s (inverseEnd s p x) :=
  (inverseState_frame s p x).trans ⟨Yul.Bridge.WorldEq.refl _, rfl, rfl⟩

theorem inverseEnd_outside (s : EvmState) (p : Nat) (x : Fr r) :
    Outside s (inverseEnd s p x) p 192 := inverseState_outside s p x


def invVars (x : Fr r) : VEnv (Dialect c gas) := [("x",frWord x),("inv",0)]
def invOut (x : Fr r) : VEnv (Dialect c gas) := [("x",frWord x),("inv",frWord x⁻¹)]

variable {product : PairingProduct}
  {env : FunEnv (Dialect (callsOf product) gas)} {x : Fr r}

theorem inverse_exec (gasN selN selP : Nat) (hb : p+192 < 2^256) (hx : x ≠ 0) :
    ExecStmts (Dialect (callsOf product) gas) env (invVars x) s
      (scalarBodyLit p r gasN selN selP)
      (("p",word p)::invOut x) (inverseEnd s p x) .normal := by
  let V : VEnv (Dialect (callsOf product) gas) := ("p",word p)::invVars x
  have hp : VEnv.get V "p" = some (word p) := rfl
  have hxs : VEnv.get V "x" = some (frWord x) := rfl
  have hx0 : VEnv.get (invVars (c := callsOf product) (gas := gas) x) "x" = some (frWord x) := rfl
  unfold scalarBodyLit
  refine Sequence.append (W := V) (t := frameState s p (frWord x)) ?_ ?_
  · refine Sequence.append (W := V) (t := s) ?_ ?_
    · exact Step.seqCons (guard_canonical hx0 (number_eval _ _ _ _) _)
        (Step.seqCons (guard_skipped (Step.var hx0) (frWord_ne_zero hx) _)
        (Step.seqCons (Step.letVal (number_eval _ _ _ p) rfl) Step.seqNil))
    · exact frame_stores hp hb (fun _ => Step.var hxs) (fun _ => number_eval _ _ _ _)
  · exact Step.seqCons (guard_skipped (inverse_staticcall gasN hp hb hx) (by change (1 : U256) ≠ 0; decide) _)
      (Step.seqCons (guard_skipped (returndata_eq (inverseState_size s p x)) (by change (1 : U256) ≠ 0; decide) _)
      (Step.seqCons (Step.assignVal (inverse_read hp hb) rfl) Step.seqNil))

theorem inverse_zero (p gasN selN selP : Nat) (hf : Solidity.HasFail f) :
    ExecStmts (Dialect c gas) f (invVars 0) s (scalarBodyLit p r gasN selN selP)
      (invVars 0) (Solidity.reject s selN) .halt := by
  have hx0 : VEnv.get (invVars (c := c) (gas := gas) 0) "x" = some (frWord (0 : Fr r)) := rfl
  refine Step.seqCons (guard_canonical hx0 (number_eval _ _ _ _) _) (Step.seqStop ?_ (by decide))
  refine Step.ifTrue (Step.builtinOk (Step.argsCons Step.argsNil (Step.var hx0))
    (LoweringV2.pfxOkIszero _)) ?_ ?_
  · change b2w (decide (frWord (0 : Fr r) = 0)) ≠ 0
    rw [show frWord (0 : Fr r) = 0 by rw [frWord,ZMod.val_zero]; rfl]
    decide
  · exact Step.block (Sequence.cons (Solidity.fail_call _ _ (hf.push rfl) _ _))


variable {args : List Expr} {W : VEnv (Dialect (callsOf product) gas)} {t : EvmState}

theorem inverse_call (hi : HasInverse env p)
    (ha : EvalArgs (Dialect (callsOf product) gas) env W s args (.vals [frWord x] t))
    (hx : x ≠ 0) :
    EvalExpr (Dialect (callsOf product) gas) env W s (.call "scalar_inv" args)
      (.vals [frWord x⁻¹] (inverseEnd t p x)) := by
  obtain ⟨hb,parent,gn,sn,sp,hl,_⟩ := hi
  exact Step.callOk ha hl rfl
    (Step.block (inverse_exec gn sn sp hb hx)) (.inl rfl)

theorem inverse_call_zero (hi : HasInverse env p)
    (ha : EvalArgs (Dialect (callsOf product) gas) env W s args (.vals [frWord (0 : Fr r)] t)) :
    ∃ u bs, EvalExpr (Dialect (callsOf product) gas) env W s (.call "scalar_inv" args)
      (.halt u) ∧ u.halted = some (.revert,bs) := by
  obtain ⟨_,parent,gn,sn,sp,hl,hf⟩ := hi
  refine ⟨Solidity.reject t sn,_,?_,rfl⟩
  exact Step.callHalt ha hl rfl (Step.block (inverse_zero p gn sn sp (hf.push rfl)))

#assert_axioms inverse_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms inverse_call_zero [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
