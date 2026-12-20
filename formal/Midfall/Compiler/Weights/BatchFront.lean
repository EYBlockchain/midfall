import Midfall.Compiler.Weights.BatchCode

/-! Progress for the generated helper's nonempty, multi-word path,
including the zero, reversed-range, single-word and canonicality guards. -/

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

theorem skip_single {V : VEnv (Dialect c gas)} (single : Body) {n : Nat}
    (hn : 32 < n) (hb : n < 2^256) (hc : V.get "count_bytes" = some (word n)) :
    One f V s (yif (yop .eq [yvar "count_bytes",ylit 32]) single) V s := by
  have hne : word n ≠ word 32 := by
    intro h
    have he := congrArg BitVec.toNat h
    rw [Opening.word_val hb, Opening.word_val (by decide : 32 < 2^256)] at he
    omega
  have he : Eval f V s (yop .eq [yvar "count_bytes",ylit 32]) (b2w (decide (word n = word 32))) s :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ _))
      (Step.var hc)) (LoweringV2.pfxOkEq _ _)
  rw [decide_eq_false hne] at he
  exact Step.ifFalse he rfl

theorem front (single : Body) (h : a + 32 < e) (hb : e < 2^256)
    (hx : heap s a = frWord x) :
    Run f (entry a e b 0) s (beginBody single)
      (going a e b (a+32) b x) (touchMemory s a 32) := by
  have hn : word (e-a) ≠ 0 :=
    LoweringV3.BatchInvert.ofNat_ne_zero_of_pos (by omega) (by omega)
  unfold beginBody
  refine Step.seqCons (assign _ (Step.var (v := (1 : U256)) rfl)) ?_
  refine Step.seqCons (Opening.guard_skipped (Step.var (v := (1 : U256)) rfl)
    (by decide) _) ?_
  refine Step.seqCons (Step.ifFalse (lt_false (p := e) (q := a)
    (Step.var rfl) (Step.var rfl) (by omega) hb) rfl) ?_
  refine Step.seqCons (declare _ (sub (p := e) (q := a)
    (Step.var rfl) (Step.var rfl) (by omega) hb)) ?_
  refine Step.seqCons (Opening.guard_skipped (Step.var rfl) hn _) ?_
  refine Step.seqCons (skip_single _ (n := e-a) (by omega) (by omega) rfl) ?_
  refine Step.seqCons (declare _ (Step.var (v := word b) rfl)) ?_
  refine Step.seqCons (declare _ (deref (Step.var rfl) (by omega) hx)) ?_
  refine Step.seqCons (guard (x := x) rfl rfl _) ?_
  exact Step.seqCons (declare _ (add (p := a) (Step.var rfl) (number_eval _ _ _ 32))) Step.seqNil

theorem bridge (hp : p < 2^256) (hx : heap s p = frWord x) (hne : gp*x ≠ 0) :
    Run f (going a e b p q gp) s bridgeBody
      (middle a e b p q x (gp*x)) (touchMemory s p 32) := by
  unfold bridgeBody
  refine Step.seqCons (declare _ (deref (Step.var rfl) hp hx)) ?_
  refine Step.seqCons (guard (x := x) rfl rfl _) ?_
  refine Step.seqCons (assign _ (times (x := gp) (y := x) rfl (Step.var rfl) (Step.var rfl))) ?_
  exact Step.seqCons (Opening.guard_skipped (Step.var rfl) (Opening.frWord_ne_zero hne) _) Step.seqNil

theorem push (hp : p < 2^256) (hq : q < 2^256) (hx : heap s p = frWord x) :
    One f (going a e b p q gp) s (.block forwardBody)
      (going a e b (p+32) (q+32) (gp*x)) (store (touchMemory s p 32) q (frWord (gp*x))) := by
  refine Sequence.scope (W := ("x",frWord x)::going a e b (p+32) (q+32) (gp*x)) ?_ rfl
  unfold forwardBody
  refine Step.seqCons (declare _ (deref (Step.var rfl) hp hx)) ?_
  refine Step.seqCons (guard (x := x) rfl rfl _) ?_
  refine Step.seqCons (assign _ (times (x := gp) (y := x) rfl (Step.var rfl) (Step.var rfl))) ?_
  refine Step.seqCons (put (Step.var rfl) hq (Step.var (v := frWord (gp*x)) rfl)) ?_
  refine Step.seqCons (assign _ (add (p := p) (Step.var rfl) (number_eval _ _ _ 32))) ?_
  exact Step.seqCons (assign _ (add (p := q) (Step.var rfl) (number_eval _ _ _ 32))) Step.seqNil

#assert_axioms front [propext, Classical.choice, Quot.sound] native []
#assert_axioms bridge [propext, Classical.choice, Quot.sound] native []
#assert_axioms push [propext, Classical.choice, Quot.sound] native []

end Batch

end Midfall.CheckedGenerator.Weights

