import Midfall.Compiler.Weights.BatchForward

/-! The genuine EVM staticcall at address 5. The input product is nonzero,
so its honest result is a canonical field inverse and all helper guards
pass. Only the six EIP-198 words can be modified here. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

namespace Batch

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {s : EvmState} {a b p q e : Nat} {x y z gp last total : FrR}

open Opening (inverseState inverseEnd frameState)

variable {P : PairingProduct} {env : FunEnv (Dialect (callsOf P) gas)}

theorem end_inverse {V : VEnv (Dialect c gas)} (hr : V.get "ret" = some 1)
    (hlen : s.returndata.length = 32) :
    Eval f V s (yop .and [yvar "ret", yop .eq [yop .returndatasize [], ylit 32]]) 1 s :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (Opening.returndata_eq hlen))
    (Step.var hr)) (LoweringV2.pfxOkAnd 1 1)

theorem invert_exec (gasN : Nat) (hq : q + 192 < 2^256) (hq0 : 32 ≤ q) (hn : total ≠ 0) :
    Run env (middle a e b p q last total) (frameState s q (frWord total)) (invertBody (ylit gasN))
      (back a e b p (q-32) last total total⁻¹) (inverseEnd s q total) := by
  unfold invertBody
  refine Step.seqCons (assign _ (Opening.inverse_staticcall (ptr := "gp_mptr") gasN rfl hq hn)) ?_
  refine Step.seqCons (assign _ (end_inverse rfl (Opening.inverseState_size s q total))) ?_
  have hz : Eval env (middle a e b p q last total) (inverseState s q total)
      (yop .iszero [yvar "ret"]) 0 (inverseState s q total) :=
    Step.builtinOk (Step.argsCons Step.argsNil (Step.var (x := "ret") (v := (1 : U256)) rfl)) (LoweringV2.pfxOkIszero 1)
  refine Step.seqCons (assign _ hz) ?_
  refine Step.seqCons (Step.ifFalse hz rfl) ?_
  refine Step.seqCons (declare _ (deref (Step.var rfl) (by omega)
    (Opening.inverseState_word s q total))) ?_
  refine Step.seqCons (declare _ (Step.var (v := word a) rfl)) ?_
  refine Step.seqCons (declare _ (add (p := a) (Step.var rfl) (number_eval _ _ _ 32))) ?_
  exact Step.seqCons (assign _ (sub (p := q) (Step.var rfl) (number_eval _ _ _ 32)
    hq0 (by omega))) Step.seqNil

theorem bridge_inverse (gasN : Nat) (hq : q+192 < 2^256) (hq0 : 32 ≤ q)
    (hp : p < 2^256) (hx : heap s p = frWord x) (hn : gp*x ≠ 0) :
    Run env (going a e b p q gp) s (bridgeBody ++ stores ++ invertBody (ylit gasN))
      (back a e b p (q-32) x (gp*x) (gp*x)⁻¹)
      (inverseEnd (touchMemory s p 32) q (gp*x)) := by
  refine Sequence.append ?_ (invert_exec gasN hq hq0 hn)
  refine Sequence.append (bridge hp hx hn) ?_
  exact Opening.frame_stores (ptr := "gp_mptr") rfl hq (fun _ => Step.var rfl) (fun _ => Step.var rfl)

theorem bridge_writes (s : EvmState) (p q : Nat) (x : FrR) :
    Writes s (inverseEnd (touchMemory s p 32) q x) q (q+192) :=
  (Writes.touch s q (q+192) p).trans
    ⟨Opening.inverseEnd_frame _ _ _, Opening.inverseEnd_outside _ _ _⟩

theorem recover_right (h : x ≠ 0) (y : FrR) : (x*y)⁻¹*x = y⁻¹ := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ h, mul_one]

theorem recover_left (h : y ≠ 0) (x : FrR) : (x*y)⁻¹*y = x⁻¹ := by
  rw [mul_comm x y, recover_right h]

def popState (s : EvmState) (p q : Nat) (x : FrR) :=
  store (touchMemory (touchMemory s q 32) p 32) p (frWord x⁻¹)

theorem pop (hp : p < 2^256) (hq : q < 2^256) (hl : 32 ≤ p) (hm : 32 ≤ q)
    (hx : heap s p = frWord x) (hg : heap s q = frWord gp) (hgp : gp ≠ 0) (hne : x ≠ 0) :
    One f (back a e b p q last total (gp*x)⁻¹) s (.block backwardBody)
      (back a e b (p-32) (q-32) last total gp⁻¹) (popState s p q x) := by
  refine Sequence.scope (W := ("inv",frWord x⁻¹)::back a e b (p-32) (q-32) last total gp⁻¹) ?_ rfl
  unfold backwardBody
  refine Step.seqCons (declare _ (times (x := (gp*x)⁻¹) (y := gp) rfl (Step.var rfl)
    (deref (Step.var rfl) hq hg))) ?_
  rw [recover_right hgp]
  refine Step.seqCons (assign _ (times (x := (gp*x)⁻¹) (y := x) rfl (Step.var rfl)
    (deref (Step.var rfl) hp hx))) ?_
  rw [recover_left hne]
  refine Step.seqCons (put (Step.var rfl) hp (Step.var (v := frWord x⁻¹) rfl)) ?_
  refine Step.seqCons (assign _ (sub (p := p) (Step.var rfl) (number_eval _ _ _ 32) hl hp)) ?_
  exact Step.seqCons (assign _ (sub (p := q) (Step.var rfl) (number_eval _ _ _ 32) hm hq)) Step.seqNil

theorem pop_writes (s : EvmState) (p q : Nat) (x : FrR) :
    Writes s (popState s p q x) p (p+32) :=
  (Writes.touch s p (p+32) q).trans ((Writes.touch _ _ _ p).trans (Writes.put ..))

def finishState (s : EvmState) (a : Nat) (x y : FrR) :=
  store (store (touchMemory (touchMemory s (a+32) 32) a 32) a (frWord x⁻¹)) (a+32) (frWord y⁻¹)

theorem finish_exec (hb : a+32 < 2^256) (hx : heap s a = frWord x) (hy : heap s (a+32) = frWord y)
    (hn : x ≠ 0) (hm : y ≠ 0) :
    Run f (back a e b (a+32) q last total (x*y)⁻¹) s endBody
      (("inv_second",frWord y⁻¹)::("inv_first",frWord x⁻¹)::back a e b (a+32) q last total (x*y)⁻¹)
      (finishState s a x y) := by
  unfold endBody
  refine Step.seqCons (declare _ (times (x := (x*y)⁻¹) (y := y) rfl (Step.var rfl)
    (deref (Step.var rfl) hb hy))) ?_
  rw [recover_left hm]
  refine Step.seqCons (declare _ (times (x := (x*y)⁻¹) (y := x) rfl (Step.var rfl)
    (deref (Step.var rfl) (by omega) hx))) ?_
  rw [recover_right hn]
  refine Step.seqCons (put (p := a) (Step.var rfl) (by omega) (Step.var (v := frWord x⁻¹) rfl)) ?_
  refine Step.seqCons (put (Step.var rfl) hb (Step.var (v := frWord y⁻¹) rfl)) ?_
  exact Step.seqNil

#assert_axioms bridge_inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms pop [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_exec [propext, Classical.choice, Quot.sound] native []

end Batch

end Midfall.CheckedGenerator.Weights

